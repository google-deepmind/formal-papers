module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Krätzel's Integral Function, Sharp Integrability, and Parameter Specializations

Complex-order and real-order Krätzel functions `Z_ρ^ν(x)`, defined as improper Lebesgue integrals
`∫ y in (0, ∞), y^(ν - 1) * exp (-(y^ρ + x / y))`, together with their reciprocal-variable
representation, sharp integrability domain for `0 < x` (and explicit divergence outside that
domain), strict positivity and strict antitonicity on `(0, ∞)`, and exact closed-form evaluations
at `x = 0`, `ρ = 0`, and `ρ = -1` in terms of Euler's Gamma function.

## Main declarations

* `Complex.kratzel`, `Complex.kratzel_def`, `Complex.KratzelIntegrable`,
  `Complex.kratzelIntegrable_def`, `Real.kratzel`, `Real.kratzel_def`, `Real.KratzelIntegrable`,
  `Real.kratzelIntegrable_def`, `Complex.kratzelIntegrable_iff_real`, `Complex.kratzel_ofReal`,
  `Real.kratzel_eq_re_complex`, `Real.measurable_kratzel_uncurry`, `Real.measurable_kratzel`,
  `Complex.measurable_kratzel_uncurry`, `Complex.measurable_kratzel`: complex and real Krätzel
  integrals, integrability predicates, real-complex compatibility, and measurability.
* `Complex.kratzel_eq_integral_inv`, `Real.kratzel_eq_integral_inv`,
  `Complex.kratzelIntegrable_iff_inv`, `Real.kratzelIntegrable_iff_inv`,
  `Complex.kratzelIntegrable_iff_of_pos`, `Real.kratzelIntegrable_iff_of_pos`,
  `Real.lintegral_kratzel_eq_top_of_nonpos_of_nonneg`: reciprocal integral symmetry (`y = t⁻¹`)
  and sharp integrability characterization (`0 < ρ ∨ Re(ν) < 0`) for `0 < x`.
* `Real.kratzel_nonneg`, `Real.kratzel_pos`, `Real.kratzel_pos_of_pos`,
  `Real.kratzel_anti_of_integrable`, `Real.kratzel_strictAnti_of_integrable`: nonnegativity,
  strict positivity, and monotonicity / strict antitonicity in `x`.
* `Complex.kratzelIntegrable_zero`, `Complex.kratzel_zero`, `Real.kratzelIntegrable_zero`,
  `Real.kratzel_zero`, `Complex.kratzel_zero_left`, `Real.kratzel_zero_left`,
  `Complex.kratzelIntegrable_neg_one_left`, `Complex.kratzel_neg_one_left`,
  `Real.kratzelIntegrable_neg_one_left`, `Real.kratzel_neg_one_left`,
  `Real.kratzel_neg_one_neg_one_zero`, `Real.not_kratzelIntegrable_zero_zero_one`: exact Gamma
  evaluations at `x = 0`, `ρ = 0`, and `ρ = -1`, plus concrete positive and negative witnesses.

## References

* Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, Milan Stehlík, *Mixed Poisson process
  with Stacy mixing variable -- Working version*, arXiv:2303.10226 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal

/-! ### Complex and real Krätzel functions and real-complex compatibility -/

namespace Complex

/-- Complex-order Krätzel function
`Z_ρ^ν(x) = ∫ y in Ioi 0, (y : ℂ)^(ν - 1) * exp (-(y^ρ + x / y))` for `ρ, x : ℝ` and `ν : ℂ`. -/
@[pp_nodot]
def kratzel (ρ : ℝ) (ν : ℂ) (x : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (ν - 1) * ↑(Real.exp (-(y ^ ρ + x / y)))

/-- Unfolds `Complex.kratzel` to its defining improper Lebesgue integral on `(0, ∞)`. -/
theorem kratzel_def (ρ : ℝ) (ν : ℂ) (x : ℝ) :
    kratzel ρ ν x =
      ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (ν - 1) * ↑(Real.exp (-(y ^ ρ + x / y))) := by rfl

/-- Integrability predicate for the complex Krätzel integrand at `(ρ, ν, x)` on `(0, ∞)`. -/
@[pp_nodot]
def KratzelIntegrable (ρ : ℝ) (ν : ℂ) (x : ℝ) : Prop :=
  IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (ν - 1) * ↑(Real.exp (-(y ^ ρ + x / y)))) (Ioi 0)

/-- Unfolds `Complex.KratzelIntegrable` to `IntegrableOn` on `(0, ∞)`. -/
theorem kratzelIntegrable_def (ρ : ℝ) (ν : ℂ) (x : ℝ) :
    KratzelIntegrable ρ ν x ↔
      IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (ν - 1) * ↑(Real.exp (-(y ^ ρ + x / y)))) (Ioi 0) := by
  rfl

/-- Joint measurability of `(ρ, ν, x) ↦ Complex.kratzel ρ ν x`. -/
@[fun_prop]
theorem measurable_kratzel_uncurry :
    Measurable (fun p : ℝ × ℂ × ℝ ↦ kratzel p.1 p.2.1 p.2.2) := by
  have hm : Measurable (fun q : (ℝ × ℂ × ℝ) × ℝ ↦
      (q.2 : ℂ) ^ (q.1.2.1 - 1) * ↑(Real.exp (-(q.2 ^ q.1.1 + q.1.2.2 / q.2)))) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `x ↦ Complex.kratzel ρ ν x` for fixed `ρ : ℝ` and `ν : ℂ`. -/
@[fun_prop]
theorem measurable_kratzel (ρ : ℝ) (ν : ℂ) : Measurable (kratzel ρ ν) :=
  measurable_kratzel_uncurry.comp (by fun_prop : Measurable fun x : ℝ ↦ (ρ, ν, x))

end Complex

namespace Real

/-- Real-order Krätzel function
`Z_ρ^ν(x) = ∫ y in Ioi 0, y^(ν - 1) * exp (-(y^ρ + x / y))` for `ρ, ν, x : ℝ`. -/
@[pp_nodot]
def kratzel (ρ ν x : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * exp (-(y ^ ρ + x / y))

/-- Unfolds `Real.kratzel` to its defining improper Lebesgue integral on `(0, ∞)`. -/
theorem kratzel_def (ρ ν x : ℝ) :
    kratzel ρ ν x = ∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * exp (-(y ^ ρ + x / y)) := by rfl

/-- Integrability predicate for the real Krätzel integrand at `(ρ, ν, x)` on `(0, ∞)`. -/
@[pp_nodot]
def KratzelIntegrable (ρ ν x : ℝ) : Prop :=
  IntegrableOn (fun y : ℝ ↦ y ^ (ν - 1) * exp (-(y ^ ρ + x / y))) (Ioi 0)

/-- Unfolds `Real.KratzelIntegrable` to `IntegrableOn` on `(0, ∞)`. -/
theorem kratzelIntegrable_def (ρ ν x : ℝ) :
    KratzelIntegrable ρ ν x ↔
      IntegrableOn (fun y : ℝ ↦ y ^ (ν - 1) * exp (-(y ^ ρ + x / y))) (Ioi 0) := by rfl

/-- Joint measurability of `(ρ, ν, x) ↦ Real.kratzel ρ ν x`. -/
@[fun_prop]
theorem measurable_kratzel_uncurry :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ kratzel p.1 p.2.1 p.2.2) := by
  have hm : Measurable (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
      q.2 ^ (q.1.2.1 - 1) * exp (-(q.2 ^ q.1.1 + q.1.2.2 / q.2))) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `x ↦ Real.kratzel ρ ν x` for fixed `ρ, ν : ℝ`. -/
@[fun_prop]
theorem measurable_kratzel (ρ ν : ℝ) : Measurable (kratzel ρ ν) :=
  measurable_kratzel_uncurry.comp (by fun_prop : Measurable fun x : ℝ ↦ (ρ, ν, x))

end Real

namespace Complex

/-- Complex Krätzel integrability at `(ρ, ν, x)` is equivalent to real Krätzel integrability at
`(ρ, ν.re, x)`. -/
@[simp, grind =]
theorem kratzelIntegrable_iff_real (ρ : ℝ) (ν : ℂ) (x : ℝ) :
    KratzelIntegrable ρ ν x ↔ Real.KratzelIntegrable ρ ν.re x := by
  rw [kratzelIntegrable_def, Real.kratzelIntegrable_def]
  have hmc : AEStronglyMeasurable
      (fun y : ℝ ↦ (y : ℂ) ^ (ν - 1) * ↑(Real.exp (-(y ^ ρ + x / y))))
      (volume.restrict (Ioi 0)) :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  have hmr : AEStronglyMeasurable
      (fun y : ℝ ↦ y ^ (ν.re - 1) * Real.exp (-(y ^ ρ + x / y)))
      (volume.restrict (Ioi 0)) :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  rw [IntegrableOn, ← integrable_norm_iff hmc, IntegrableOn, ← integrable_norm_iff hmr]
  refine integrableOn_congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hy, sub_re, one_re, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos hy _) (Real.exp_pos _))]

/-- For real order `ν : ℝ`, `Complex.kratzel ρ (ν : ℂ) x` coincides with `(Real.kratzel ρ ν x : ℂ)`.
-/
@[simp, grind =]
theorem kratzel_ofReal (ρ ν x : ℝ) :
    kratzel ρ (ν : ℂ) x = (Real.kratzel ρ ν x : ℂ) := by
  rw [kratzel_def, Real.kratzel_def]
  refine (setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_).trans integral_ofReal
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_cpow hy.le, ← ofReal_mul]
  rfl

end Complex

namespace Real

/-- The real Krätzel function equals the real part of the complex Krätzel function at `(ν : ℂ)`. -/
theorem kratzel_eq_re_complex (ρ ν x : ℝ) :
    kratzel ρ ν x = (Complex.kratzel ρ (ν : ℂ) x).re := by
  rw [Complex.kratzel_ofReal, Complex.ofReal_re]

end Real

/-! ### Reciprocal integral representation (`y = t⁻¹`) -/

private lemma ofReal_rpow_cpow {t : ℝ} (ht : 0 < t) (p : ℝ) (w : ℂ) :
    ((t ^ p : ℝ) : ℂ) ^ w = (t : ℂ) ^ ((p : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht p).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.ofReal_log (Real.rpow_pos_of_pos ht p).le, ← Complex.ofReal_log ht.le,
    Real.log_rpow ht, Complex.ofReal_mul]
  ring_nf

private lemma complex_inv_integrand_eq (ρ : ℝ) (ν : ℂ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) •
        (((t ^ (-1 : ℝ) : ℝ) : ℂ) ^ (ν - 1) *
          ↑(Real.exp (-((t ^ (-1 : ℝ)) ^ ρ + x / t ^ (-1 : ℝ))))) =
      (t : ℂ) ^ (-ν - 1) * ↑(Real.exp (-(t ^ (-ρ) + t * x))) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hexp : (t ^ (-1 : ℝ)) ^ ρ + x / t ^ (-1 : ℝ) = t ^ (-ρ) + t * x := by
    rw [← Real.rpow_mul ht.le, neg_one_mul, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
  rw [abs_neg, abs_one, one_mul, hexp, Complex.real_smul, Complex.ofReal_cpow ht.le,
    ofReal_rpow_cpow ht (-1) (ν - 1), ← mul_assoc, ← Complex.cpow_add _ _ ht0]
  congr 2
  push_cast
  ring

private lemma real_inv_integrand_eq (ρ ν x : ℝ) {t : ℝ} (ht : 0 < t) :
    (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) •
        ((t ^ (-1 : ℝ)) ^ (ν - 1) * Real.exp (-((t ^ (-1 : ℝ)) ^ ρ + x / t ^ (-1 : ℝ)))) =
      t ^ (-ν - 1) * Real.exp (-(t ^ (-ρ) + t * x)) := by
  have hexp : (t ^ (-1 : ℝ)) ^ ρ + x / t ^ (-1 : ℝ) = t ^ (-ρ) + t * x := by
    rw [← Real.rpow_mul ht.le, neg_one_mul, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
  rw [abs_neg, abs_one, one_mul, smul_eq_mul, hexp, ← Real.rpow_mul ht.le, ← mul_assoc,
    ← Real.rpow_add ht]
  congr 2
  ring

namespace Complex

/-- Reciprocal integral representation `Z_ρ^ν(x) = ∫ t in Ioi 0, t^(-ν - 1) * exp (-(t^(-ρ) + t x))`
obtained via `y = t⁻¹` on `(0, ∞)`. -/
theorem kratzel_eq_integral_inv (ρ : ℝ) (ν : ℂ) (x : ℝ) :
    kratzel ρ ν x =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ν - 1) * ↑(Real.exp (-(t ^ (-ρ) + t * x))) := by
  rw [kratzel_def, ← integral_comp_rpow_Ioi _ (p := -1) (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ complex_inv_integrand_eq ρ ν x ht

/-- Equivalence of complex Krätzel integrability with integrability of the reciprocal integral
under `y = t⁻¹` on `(0, ∞)`. -/
theorem kratzelIntegrable_iff_inv (ρ : ℝ) (ν : ℂ) (x : ℝ) :
    KratzelIntegrable ρ ν x ↔
      IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * ↑(Real.exp (-(t ^ (-ρ) + t * x)))) (Ioi 0) := by
  rw [kratzelIntegrable_def, ← integrableOn_Ioi_comp_rpow_iff _ (p := -1) (by norm_num)]
  exact integrableOn_congr_fun (fun t ht ↦ complex_inv_integrand_eq ρ ν x ht) measurableSet_Ioi

end Complex

namespace Real

/-- Reciprocal integral representation `Z_ρ^ν(x) = ∫ t in Ioi 0, t^(-ν - 1) * exp (-(t^(-ρ) + t x))`
obtained via `y = t⁻¹` on `(0, ∞)`. -/
theorem kratzel_eq_integral_inv (ρ ν x : ℝ) :
    kratzel ρ ν x = ∫ t in Ioi (0 : ℝ), t ^ (-ν - 1) * exp (-(t ^ (-ρ) + t * x)) := by
  rw [kratzel_def, ← integral_comp_rpow_Ioi _ (p := -1) (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ real_inv_integrand_eq ρ ν x ht

/-- Equivalence of real Krätzel integrability with integrability of the reciprocal integral
under `y = t⁻¹` on `(0, ∞)`. -/
theorem kratzelIntegrable_iff_inv (ρ ν x : ℝ) :
    KratzelIntegrable ρ ν x ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (-ν - 1) * exp (-(t ^ (-ρ) + t * x))) (Ioi 0) := by
  rw [kratzelIntegrable_def, ← integrableOn_Ioi_comp_rpow_iff _ (p := -1) (by norm_num)]
  exact integrableOn_congr_fun (fun t ht ↦ real_inv_integrand_eq ρ ν x ht) measurableSet_Ioi

/-! ### Sharp integrability on `(0, ∞)` for `0 < x` -/

private lemma integrableOn_Ioi_one_rpow_mul_exp_neg_mul_rpow (s : ℝ) {p b : ℝ} (hp : 0 < p)
    (hb : 0 < b) :
    IntegrableOn (fun y : ℝ ↦ y ^ s * exp (-b * y ^ p)) (Ioi 1) := by
  have hm : -1 < max s 0 := lt_of_lt_of_le neg_one_lt_zero (le_max_right s 0)
  have hmaj : IntegrableOn (fun y : ℝ ↦ y ^ max s 0 * exp (-b * y ^ p)) (Ioi 1) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hm hp hb).mono_set (Ioi_subset_Ioi zero_le_one)
  refine hmaj.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
  · refine ContinuousOn.mul (continuousOn_of_forall_continuousAt fun y (hy : 1 < y) ↦
      continuousAt_rpow_const _ _ (Or.inl (zero_lt_one.trans hy).ne')) (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [norm_eq_abs, abs_of_pos (mul_pos (rpow_pos_of_pos hy0 s) (exp_pos _))]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hy.le (le_max_left s 0)) (exp_pos _).le

private lemma kratzel_integrableOn_Ioi_one_of_pos_or_neg {ρ ν x : ℝ} (hx : 0 < x)
    (h : 0 < ρ ∨ ν < 0) :
    IntegrableOn (fun y : ℝ ↦ y ^ (ν - 1) * exp (-(y ^ ρ + x / y))) (Ioi 1) := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ y ^ (ν - 1) * exp (-(y ^ ρ + x / y)))
      (volume.restrict (Ioi 1)) :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  rcases h with hρ | hν
  · refine (integrableOn_Ioi_one_rpow_mul_exp_neg_mul_rpow (ν - 1) hρ zero_lt_one).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [norm_eq_abs, abs_of_pos (mul_pos (rpow_pos_of_pos hy0 _) (exp_pos _))]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_pos_of_pos hy0 _).le
    have hxy : 0 ≤ x / y := div_nonneg hx.le hy0.le
    linarith
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith : ν - 1 < -1) zero_lt_one).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [norm_eq_abs, abs_of_pos (mul_pos (rpow_pos_of_pos hy0 _) (exp_pos _))]
    refine mul_le_of_le_one_right (rpow_pos_of_pos hy0 _).le (exp_le_one_iff.mpr ?_)
    have h1 : 0 ≤ y ^ ρ := rpow_nonneg hy0.le ρ
    have h2 : 0 ≤ x / y := div_nonneg hx.le hy0.le
    linarith

private lemma kratzel_integrableOn_Ioc_zero_one {ρ ν x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y : ℝ ↦ y ^ (ν - 1) * exp (-(y ^ ρ + x / y))) (Ioc 0 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have himg : (fun t : ℝ ↦ t ^ (-1 : ℝ)) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext y
    simp only [mem_image, mem_Ioi, mem_Ioo]
    refine ⟨?_, fun ⟨hy0, hy1⟩ ↦ ⟨y⁻¹, one_lt_inv₀ hy0 |>.mpr hy1, ?_⟩⟩
    · rintro ⟨t, ht, rfl⟩
      rw [rpow_neg_one]
      exact ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩
    · rw [rpow_neg_one, inv_inv]
  have hderiv : ∀ t ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ u ^ (-1 : ℝ)) ((-1 : ℝ) * t ^ ((-1 : ℝ) - 1)) (Ioi 1) t :=
    fun t (ht : 1 < t) ↦
      (hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans ht).ne')).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi 1) := by
    intro a _ b _ hab
    simpa [rpow_neg_one] using hab
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hcongr : IntegrableOn
      (fun t : ℝ ↦ t ^ (-ν - 1) * exp (-(t ^ (-ρ) + t * x))) (Ioi 1) ↔
      IntegrableOn (fun t : ℝ ↦ |(-1 : ℝ) * t ^ ((-1 : ℝ) - 1)| •
        ((t ^ (-1 : ℝ)) ^ (ν - 1) * exp (-((t ^ (-1 : ℝ)) ^ ρ + x / t ^ (-1 : ℝ))))) (Ioi 1) := by
    refine integrableOn_congr_fun (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [abs_mul, abs_of_nonneg (rpow_nonneg ht0.le _)]
    exact (real_inv_integrand_eq ρ ν x ht0).symm
  rw [← hcongr]
  refine (integrableOn_Ioi_one_rpow_mul_exp_neg_mul_rpow (-ν - 1) one_pos hx).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [norm_eq_abs, abs_of_pos (mul_pos (rpow_pos_of_pos ht0 _) (exp_pos _)), rpow_one]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_pos_of_pos ht0 _).le
  have htr : 0 ≤ t ^ (-ρ) := rpow_nonneg ht0.le (-ρ)
  linarith

/-- Explicit divergence: when `0 < x`, `ρ ≤ 0`, and `0 ≤ ν`, the lower Lebesgue integral of the
Krätzel integrand on `(0, ∞)` is `⊤`. -/
theorem lintegral_kratzel_eq_top_of_nonpos_of_nonneg {ρ ν x : ℝ} (hx : 0 < x) (hρ : ρ ≤ 0)
    (hν : 0 ≤ ν) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (ν - 1) * exp (-(y ^ ρ + x / y))) = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (ν - 1) * exp (-(y ^ ρ + x / y))) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have hfin : HasFiniteIntegral (fun y : ℝ ↦ y ^ (ν - 1) * exp (-(y ^ ρ + x / y)))
      (volume.restrict (Ioi 0)) := by
    rw [hasFiniteIntegral_iff_eNorm]
    refine ( setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_ ).trans_lt hlt
    exact Real.eNorm_eq_ofReal (mul_pos (rpow_pos_of_pos hy _) (exp_pos _)).le
  have hint0 : IntegrableOn (fun y : ℝ ↦ y ^ (ν - 1) * exp (-(y ^ ρ + x / y))) (Ioi 0) :=
    ⟨(by fun_prop : Measurable _).aestronglyMeasurable, hfin⟩
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (ν - 1) * exp (-(y ^ ρ + x / y))) (Ioi 1) :=
    hint0.mono_set (Ioi_subset_Ioi zero_le_one)
  have hinv_mul : IntegrableOn (fun y : ℝ ↦ exp (-(1 + x)) * y⁻¹) (Ioi 1) := by
    refine hint.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (inv_pos.mpr hy0))]
    have hyρ : y ^ ρ ≤ 1 := by
      simpa using rpow_le_rpow_of_exponent_le hy.le hρ
    have hxy : x / y ≤ x := div_le_self hx.le hy.le
    have hexp : exp (-(1 + x)) ≤ exp (-(y ^ ρ + x / y)) := exp_le_exp.mpr (by linarith)
    have hyν : y⁻¹ ≤ y ^ (ν - 1) := by
      rw [← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le hy.le (by linarith)
    calc exp (-(1 + x)) * y⁻¹
        ≤ exp (-(y ^ ρ + x / y)) * y ^ (ν - 1) :=
          mul_le_mul hexp hyν (inv_pos.mpr hy0).le (exp_pos _).le
      _ = y ^ (ν - 1) * exp (-(y ^ ρ + x / y)) := mul_comm _ _
  have hinv : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioi (1 : ℝ)) := by
    rw [IntegrableOn]
    simpa [inv_mul_cancel_left₀ (exp_pos (-(1 + x))).ne'] using
      hinv_mul.const_mul (exp (-(1 + x)))⁻¹
  exact not_integrableOn_Ioi_inv hinv

/-- Sharp integrability characterization for `0 < x`: `Real.KratzelIntegrable ρ ν x` holds if and
only if `0 < ρ ∨ ν < 0`. -/
@[simp, grind =]
theorem kratzelIntegrable_iff_of_pos {ρ ν x : ℝ} (hx : 0 < x) :
    KratzelIntegrable ρ ν x ↔ 0 < ρ ∨ ν < 0 := by
  refine ⟨fun hint ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hnot
    obtain ⟨hρ, hν⟩ := hnot
    have htop := lintegral_kratzel_eq_top_of_nonpos_of_nonneg hx hρ hν
    have hlt : ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (y ^ (ν - 1) * exp (-(y ^ ρ + x / y))) < ⊤ := by
      refine (setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_).trans_lt hint.2
      exact (Real.eNorm_eq_ofReal (mul_pos (rpow_pos_of_pos hy _) (exp_pos _)).le).symm
    exact hlt.ne htop
  · rw [kratzelIntegrable_def, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (kratzel_integrableOn_Ioc_zero_one hx).union
      (kratzel_integrableOn_Ioi_one_of_pos_or_neg hx h)

end Real

namespace Complex

/-- Sharp integrability characterization for `0 < x`: `Complex.KratzelIntegrable ρ ν x` holds if
and only if `0 < ρ ∨ ν.re < 0`. -/
@[grind =]
theorem kratzelIntegrable_iff_of_pos {ρ x : ℝ} {ν : ℂ} (hx : 0 < x) :
    KratzelIntegrable ρ ν x ↔ 0 < ρ ∨ ν.re < 0 := by
  rw [kratzelIntegrable_iff_real, Real.kratzelIntegrable_iff_of_pos hx]

end Complex

/-! ### Positivity and monotonicity of `Real.kratzel` -/

namespace Real

/-- The real Krätzel integral is nonnegative for all parameter values `ρ, ν, x : ℝ`. -/
theorem kratzel_nonneg (ρ ν x : ℝ) : 0 ≤ kratzel ρ ν x := by
  rw [kratzel_def]
  exact setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦
    (mul_pos (rpow_pos_of_pos hy _) (exp_pos _)).le

/-- Whenever `Real.KratzelIntegrable ρ ν x` holds, `0 < Real.kratzel ρ ν x`. -/
theorem kratzel_pos {ρ ν x : ℝ} (h : KratzelIntegrable ρ ν x) : 0 < kratzel ρ ν x := by
  rw [kratzel_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hinter :
        (Function.support fun y : ℝ ↦ y ^ (ν - 1) * exp (-(y ^ ρ + x / y))) ∩ Ioi 0 = Ioi 0 := by
      ext y
      simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
      exact fun hy ↦ (mul_pos (rpow_pos_of_pos hy _) (exp_pos _)).ne'
    rw [hinter]
    simp
  · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun y (hy : 0 < y) ↦
      (mul_pos (rpow_pos_of_pos hy _) (exp_pos _)).le
  · exact h

/-- For `0 < x` and `0 < ρ ∨ ν < 0`, `0 < Real.kratzel ρ ν x`. -/
theorem kratzel_pos_of_pos {ρ ν x : ℝ} (hx : 0 < x) (h : 0 < ρ ∨ ν < 0) :
    0 < kratzel ρ ν x :=
  kratzel_pos ((kratzelIntegrable_iff_of_pos hx).mpr h)

/-- Pointwise antitonicity in `x`: if the real Krätzel integrand is integrable at `x₁` and `x₂`
and `x₁ ≤ x₂`, then `Real.kratzel ρ ν x₂ ≤ Real.kratzel ρ ν x₁`. -/
theorem kratzel_anti_of_integrable {ρ ν x₁ x₂ : ℝ} (h₁ : KratzelIntegrable ρ ν x₁)
    (h₂ : KratzelIntegrable ρ ν x₂) (hx : x₁ ≤ x₂) :
    kratzel ρ ν x₂ ≤ kratzel ρ ν x₁ := by
  rw [kratzel_def, kratzel_def]
  refine setIntegral_mono_on h₂ h₁ measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_pos_of_pos hy _).le
  have hdiv : x₁ / y ≤ x₂ / y := div_le_div_of_nonneg_right hx hy.le
  linarith

/-- Strict antitonicity in `x`: if the real Krätzel integrand is integrable at `x₁` and `x₂` and
`x₁ < x₂`, then `Real.kratzel ρ ν x₂ < Real.kratzel ρ ν x₁`. -/
theorem kratzel_strictAnti_of_integrable {ρ ν x₁ x₂ : ℝ} (h₁ : KratzelIntegrable ρ ν x₁)
    (h₂ : KratzelIntegrable ρ ν x₂) (hx : x₁ < x₂) :
    kratzel ρ ν x₂ < kratzel ρ ν x₁ := by
  rw [← sub_pos, kratzel_def, kratzel_def, ← integral_sub h₁ h₂,
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have hinter :
        (Function.support fun y : ℝ ↦
          y ^ (ν - 1) * exp (-(y ^ ρ + x₁ / y)) -
            y ^ (ν - 1) * exp (-(y ^ ρ + x₂ / y))) ∩ Ioi 0 = Ioi 0 := by
      ext y
      simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
      intro hy
      rw [ ← mul_sub]
      refine mul_ne_zero (rpow_pos_of_pos hy _).ne' (sub_pos.mpr (exp_lt_exp.mpr ?_)).ne'
      have hdiv : x₁ / y < x₂ / y := div_lt_div_of_pos_right hx hy
      linarith
    rw [hinter]
    simp
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun y (hy : 0 < y) ↦ ?_
    dsimp only
    rw [← mul_sub]
    refine mul_nonneg (rpow_pos_of_pos hy _).le (sub_nonneg.mpr (exp_le_exp.mpr ?_))
    have hdiv : x₁ / y ≤ x₂ / y := div_le_div_of_nonneg_right hx.le hy.le
    linarith
  · exact h₁.sub h₂

end Real

/-! ### Closed-form evaluations at `x = 0`, `ρ = 0`, and `ρ = -1` -/

private lemma complex_zero_arg_integrand_eq {ρ : ℝ} (hρ : ρ ≠ 0) (ν : ℂ) {u : ℝ} (hu : 0 < u) :
    u ^ (1 / ρ - 1) •
        (((u ^ (1 / ρ) : ℝ) : ℂ) ^ (ν - 1) * ↑(Real.exp (-((u ^ (1 / ρ)) ^ ρ + 0 / u ^ (1 / ρ))))) =
      ↑(Real.exp (-u)) * (u : ℂ) ^ (ν / ρ - 1) := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hexp : (u ^ (1 / ρ)) ^ ρ + 0 / u ^ (1 / ρ) = u := by
    rw [zero_div, add_zero, ← Real.rpow_mul hu.le, one_div_mul_cancel hρ, Real.rpow_one]
  rw [hexp, Complex.real_smul, Complex.ofReal_cpow hu.le, ofReal_rpow_cpow hu (1 / ρ) (ν - 1),
    ← mul_assoc, ← Complex.cpow_add _ _ hu0, mul_comm]
  congr 2
  push_cast
  field_simp [hρc]
  ring

private lemma complex_integral_cpow_mul_exp_neg_div {a : ℝ} {ν : ℂ} (ha : 0 < a) (hν : ν.re < 0) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (ν - 1) * ↑(Real.exp (-(a / y)))) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (ν - 1) * ↑(Real.exp (-(a / y)))) =
        (a : ℂ) ^ ν * Complex.Gamma (-ν) := by
  have hν_pos : 0 < (-ν).re := by simp [hν]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-ν - 1) * ↑(Real.exp (-(t * a)))
  let g : ℝ → ℂ := fun u ↦ ↑(Real.exp (-u)) * (u : ℂ) ^ (-ν - 1)
  have hg_int : IntegrableOn g (Ioi 0) := Complex.GammaIntegral_convergent hν_pos
  have hf_eq : EqOn f (fun t ↦ (a : ℂ) ^ (ν + 1) * g (a * t)) (Ioi 0) := by
    intro t (ht : 0 < t)
    dsimp only [f, g]
    have ha_cancel : (a : ℂ) ^ (ν + 1) * (a : ℂ) ^ (-ν - 1) = 1 := by
      rw [← Complex.cpow_add _ _ ha0, show ν + 1 + (-ν - 1) = 0 by ring, Complex.cpow_zero]
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow ha.le, mul_comm t a]
    linear_combination -↑(Real.exp (-(a * t))) * (t : ℂ) ^ (-ν - 1) * ha_cancel
  have hf_int : IntegrableOn f (Ioi 0) := by
    have hscaled : IntegrableOn (fun t ↦ (a : ℂ) ^ (ν + 1) * g (a * t)) (Ioi 0) :=
      ((integrableOn_Ioi_comp_mul_left_iff g 0 ha).mpr (by simpa using hg_int)).const_mul
        ((a : ℂ) ^ (ν + 1))
    exact hscaled.congr_fun (fun t ht ↦ (hf_eq ht).symm) measurableSet_Ioi
  have hinv_eq : ∀ t ∈ Ioi (0 : ℝ),
      (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) •
          (((t ^ (-1 : ℝ) : ℝ) : ℂ) ^ (ν - 1) * ↑(Real.exp (-(a / t ^ (-1 : ℝ))))) = f t := by
    intro t (ht : 0 < t)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [abs_neg, abs_one, one_mul, Real.rpow_neg_one (x := t), div_inv_eq_mul, mul_comm a t,
      ← Real.rpow_neg_one (x := t), Complex.real_smul, Complex.ofReal_cpow ht.le,
      ofReal_rpow_cpow ht (-1) (ν - 1), ← mul_assoc, ← Complex.cpow_add _ _ ht0]
    dsimp only [f]
    congr 2
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_Ioi_comp_rpow_iff _ (p := -1) (by norm_num)]
    exact hf_int.congr_fun (fun t ht ↦ (hinv_eq t ht).symm) measurableSet_Ioi
  · rw [← integral_comp_rpow_Ioi _ (p := -1) (by norm_num),
      setIntegral_congr_fun measurableSet_Ioi hinv_eq,
      setIntegral_congr_fun measurableSet_Ioi hf_eq, integral_const_mul,
      integral_comp_mul_left_Ioi g 0 ha, mul_zero, Complex.real_smul,
      ← mul_assoc, Complex.ofReal_inv, ← Complex.cpow_neg_one,
      ← Complex.cpow_add _ _ ha0, show ν + 1 + -1 = ν by ring,
      Complex.Gamma_eq_integral hν_pos, Complex.GammaIntegral]

namespace Complex

/-- At `x = 0`, the complex Krätzel integrand is integrable whenever `ρ ≠ 0` and
`0 < ν.re / ρ`. -/
theorem kratzelIntegrable_zero {ρ : ℝ} {ν : ℂ} (hρ : ρ ≠ 0) (h : 0 < ν.re / ρ) :
    KratzelIntegrable ρ ν 0 := by
  rw [kratzelIntegrable_def, ← integrableOn_Ioi_comp_rpow_iff' _ (one_div_ne_zero hρ)]
  have hre : 0 < (ν / (ρ : ℂ)).re := by rwa [div_ofReal_re]
  exact (GammaIntegral_convergent hre).congr_fun
    (fun u hu ↦ (complex_zero_arg_integrand_eq hρ ν hu).symm) measurableSet_Ioi

/-- Origin evaluation: for `ρ ≠ 0` and `0 < ν.re / ρ`,
`Complex.kratzel ρ ν 0 = |ρ|⁻¹ * Complex.Gamma (ν / ρ)`. -/
theorem kratzel_zero {ρ : ℝ} {ν : ℂ} (hρ : ρ ≠ 0) (h : 0 < ν.re / ρ) :
    kratzel ρ ν 0 = (↑|ρ|)⁻¹ * Gamma (ν / ρ) := by
  rw [kratzel_def, ← integral_comp_rpow_Ioi _ (one_div_ne_zero hρ)]
  have hcongr : ∫ u in Ioi (0 : ℝ), (|1 / ρ| * u ^ (1 / ρ - 1)) •
        (((u ^ (1 / ρ) : ℝ) : ℂ) ^ (ν - 1) *
          ↑(Real.exp (-((u ^ (1 / ρ)) ^ ρ + 0 / u ^ (1 / ρ))))) =
      (|ρ|⁻¹ : ℝ) • ∫ u in Ioi (0 : ℝ), ↑(Real.exp (-u)) * (u : ℂ) ^ (ν / ρ - 1) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [abs_one_div, one_div (a := |ρ|), mul_smul, complex_zero_arg_integrand_eq hρ ν hu]
  have hre : 0 < (ν / (ρ : ℂ)).re := by rwa [div_ofReal_re]
  rw [hcongr, Gamma_eq_integral hre, GammaIntegral, real_smul, ofReal_inv]

/-- Evaluation at `ρ = 0`: for `0 < x` and `ν.re < 0`,
`Complex.kratzel 0 ν x = (x : ℂ) ^ ν / Complex.exp 1 * Complex.Gamma (-ν)`. -/
theorem kratzel_zero_left {ν : ℂ} {x : ℝ} (hx : 0 < x) (hν : ν.re < 0) :
    kratzel 0 ν x = (x : ℂ) ^ ν / exp 1 * Gamma (-ν) := by
  rw [kratzel_def]
  have hcongr : ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (ν - 1) * ↑(Real.exp (-(y ^ (0 : ℝ) + x / y))) =
      (exp 1)⁻¹ * ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (ν - 1) * ↑(Real.exp (-(x / y))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [Real.rpow_zero, neg_add, Real.exp_add, Real.exp_neg, ofReal_mul, ofReal_inv, ofReal_exp,
      ofReal_one]
    ring
  rw [hcongr, (complex_integral_cpow_mul_exp_neg_div hx hν).2]
  ring

/-- At `ρ = -1`, the complex Krätzel integrand is integrable for `-1 < x` and `ν.re < 0`. -/
theorem kratzelIntegrable_neg_one_left {ν : ℂ} {x : ℝ} (hx : -1 < x) (hν : ν.re < 0) :
    KratzelIntegrable (-1) ν x := by
  rw [kratzelIntegrable_def]
  refine (complex_integral_cpow_mul_exp_neg_div (by linarith : 0 < 1 + x) hν).1.congr_fun
    (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_neg_one]
  congr 3
  ring

/-- Evaluation at `ρ = -1`: for `-1 < x` and `ν.re < 0`,
`Complex.kratzel (-1) ν x = ((1 + x : ℝ) : ℂ) ^ ν * Complex.Gamma (-ν)`. -/
theorem kratzel_neg_one_left {ν : ℂ} {x : ℝ} (hx : -1 < x) (hν : ν.re < 0) :
    kratzel (-1) ν x = ((1 + x : ℝ) : ℂ) ^ ν * Gamma (-ν) := by
  rw [kratzel_def, ← (complex_integral_cpow_mul_exp_neg_div (by linarith : 0 < 1 + x) hν).2]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [Real.rpow_neg_one]
  congr 3
  ring

end Complex

namespace Real

/-- At `x = 0`, the real Krätzel integrand is integrable whenever `0 < ρ * ν`. -/
theorem kratzelIntegrable_zero {ρ ν : ℝ} (h : 0 < ρ * ν) : KratzelIntegrable ρ ν 0 := by
  have hρ : ρ ≠ 0 := fun h0 ↦ by simp [h0] at h
  have hdiv : 0 < ν / ρ := by
    have hq : 0 < (ρ * ν) / (ρ * ρ) := div_pos h (mul_self_pos.mpr hρ)
    rwa [mul_div_mul_left ν ρ hρ] at hq
  simpa using Complex.kratzelIntegrable_zero (ν := (ν : ℂ)) hρ (by simpa using hdiv)

/-- Origin evaluation: for `0 < ρ * ν`, `Real.kratzel ρ ν 0 = |ρ|⁻¹ * Real.Gamma (ν / ρ)`. -/
theorem kratzel_zero {ρ ν : ℝ} (h : 0 < ρ * ν) :
    kratzel ρ ν 0 = |ρ|⁻¹ * Gamma (ν / ρ) := by
  have hρ : ρ ≠ 0 := fun h0 ↦ by simp [h0] at h
  have hdiv : 0 < ν / ρ := by
    have hq : 0 < (ρ * ν) / (ρ * ρ) := div_pos h (mul_self_pos.mpr hρ)
    rwa [mul_div_mul_left ν ρ hρ] at hq
  rw [← Complex.ofReal_inj, ← Complex.kratzel_ofReal,
    Complex.kratzel_zero hρ (by simpa using hdiv), Complex.ofReal_mul, Complex.ofReal_inv,
    ← Complex.Gamma_ofReal, Complex.ofReal_div]

/-- Evaluation at `ρ = 0`: for `0 < x` and `ν < 0`,
`Real.kratzel 0 ν x = x ^ ν / Real.exp 1 * Real.Gamma (-ν)`. -/
theorem kratzel_zero_left {ν x : ℝ} (hx : 0 < x) (hν : ν < 0) :
    kratzel 0 ν x = x ^ ν / exp 1 * Gamma (-ν) := by
  rw [← Complex.ofReal_inj, ← Complex.kratzel_ofReal,
    Complex.kratzel_zero_left hx (by simpa using hν), Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_cpow hx.le, Complex.ofReal_exp, Complex.ofReal_one, ← Complex.Gamma_ofReal,
    Complex.ofReal_neg]

/-- At `ρ = -1`, the real Krätzel integrand is integrable for `-1 < x` and `ν < 0`. -/
theorem kratzelIntegrable_neg_one_left {ν x : ℝ} (hx : -1 < x) (hν : ν < 0) :
    KratzelIntegrable (-1) ν x := by
  simpa using Complex.kratzelIntegrable_neg_one_left (ν := (ν : ℂ)) hx (by simpa using hν)

/-- Evaluation at `ρ = -1`: for `-1 < x` and `ν < 0`,
`Real.kratzel (-1) ν x = (1 + x) ^ ν * Real.Gamma (-ν)`. -/
theorem kratzel_neg_one_left {ν x : ℝ} (hx : -1 < x) (hν : ν < 0) :
    kratzel (-1) ν x = (1 + x) ^ ν * Gamma (-ν) := by
  rw [← Complex.ofReal_inj, ← Complex.kratzel_ofReal,
    Complex.kratzel_neg_one_left hx (by simpa using hν), Complex.ofReal_mul,
    Complex.ofReal_cpow (by linarith : 0 ≤ 1 + x), ← Complex.Gamma_ofReal, Complex.ofReal_neg]

/-! ### Concrete positive and negative benchmark witnesses -/

/-- Concrete evaluation benchmark: `Real.kratzel (-1) (-1) 0 = 1`. -/
theorem kratzel_neg_one_neg_one_zero : kratzel (-1) (-1) 0 = 1 := by
  rw [kratzel_neg_one_left neg_one_lt_zero neg_one_lt_zero, add_zero, one_rpow, neg_neg,
    Gamma_one, mul_one]

/-- Concrete non-integrability benchmark: `¬ Real.KratzelIntegrable 0 0 1`. -/
theorem not_kratzelIntegrable_zero_zero_one : ¬ KratzelIntegrable 0 0 1 := by
  simp

end Real

end
