/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.InformationTheory.FisherInformation.Score.Basic

/-!
# Closed-Form Squared Hellinger Distance Between Univariate Normal Distributions

Evaluates the intrinsic squared Hellinger distance `InformationTheory.sqHellingerDist` between
two non-degenerate univariate Gaussian measures `ProbabilityTheory.gaussianReal μ₁ v₁` and
`ProbabilityTheory.gaussianReal μ₂ v₂` in closed form, together with specializations to
zero-mean, equal-variance, and unit-variance reciprocal pairs.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `InformationTheory.sqHellingerDist_gaussianReal`: closed-form formula for
  `sqHellingerDist (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂)` when `v₁ ≠ 0` and `v₂ ≠ 0`.
* `InformationTheory.sqHellingerDist_gaussianReal_zero_mean`: specialization to `μ₁ = μ₂ = 0`.
* `InformationTheory.sqHellingerDist_gaussianReal_same_var`: specialization to `v₁ = v₂ = v`.
* `InformationTheory.sqHellingerDist_gaussianReal_unit_inv`: variance-inversion symmetry
  between `v` and `v⁻¹` relative to unit variance.

## References

* L. Le Cam, *Asymptotic Methods in Statistical Decision Theory* (1986), Springer-Verlag,
  doi:10.1007/978-1-4612-4946-7.
* A. W. van der Vaart, *Asymptotic Statistics* (1998), Cambridge University Press,
  doi:10.1017/cbo9780511802256.
* S. Kakutani, *On Equivalence of Infinite Product Measures*, *Annals of Mathematics* (1948),
  doi:10.2307/1969123.
* I. Sason and S. Verdú, *$f$-Divergence Inequalities*, *IEEE Transactions on Information
  Theory* (2016), doi:10.1109/tit.2016.2603151.
* Martin Tveten, *Which principal components are most sensitive to distributional changes?*,
  arXiv:1905.06318 (2019) (source licensed under CC BY 4.0).

## Tags

Hellinger distance, univariate Gaussian, normal distribution, closed form
-/

public section

namespace InformationTheory

open MeasureTheory ProbabilityTheory NNReal

private lemma ae_toReal_rnDeriv_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    (fun x ↦ ((gaussianReal μ v).rnDeriv volume x).toReal) =ᵐ[volume] gaussianPDFReal μ v := by
  filter_upwards [rnDeriv_gaussianReal μ v] with x hx
  rw [hx, toReal_gaussianPDF]

private lemma sqrt_gaussianPDFReal_mul (μ₁ μ₂ : ℝ) {v₁ v₂ v' : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hv'_coe : (v' : ℝ) = 2 * (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂)) (x : ℝ) :
    Real.sqrt (gaussianPDFReal μ₁ v₁ x * gaussianPDFReal μ₂ v₂ x) =
      (Real.sqrt (2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)) *
        Real.exp (-((μ₁ - μ₂) ^ 2 / (4 * ((v₁ : ℝ) + v₂))))) *
      gaussianPDFReal (((v₂ : ℝ) * μ₁ + (v₁ : ℝ) * μ₂) / ((v₁ : ℝ) + v₂)) v' x := by
  have hu₁ : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hu₂ : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hsum : (0 : ℝ) < (v₁ : ℝ) + v₂ := add_pos hu₁ hu₂
  have hprod : (0 : ℝ) < (v₁ : ℝ) * v₂ := mul_pos hu₁ hu₂
  set μ' : ℝ := ((v₂ : ℝ) * μ₁ + (v₁ : ℝ) * μ₂) / ((v₁ : ℝ) + v₂)
  set C : ℝ := Real.sqrt (2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)) *
    Real.exp (-((μ₁ - μ₂) ^ 2 / (4 * ((v₁ : ℝ) + v₂))))
  have hLHS_nn : 0 ≤ Real.sqrt (gaussianPDFReal μ₁ v₁ x * gaussianPDFReal μ₂ v₂ x) :=
    Real.sqrt_nonneg _
  have hRHS_nn : 0 ≤ C * gaussianPDFReal μ' v' x :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (gaussianPDFReal_nonneg μ' v' x)
  refine (sq_eq_sq₀ hLHS_nn hRHS_nn).mp ?_
  rw [Real.sq_sqrt (mul_nonneg (gaussianPDFReal_nonneg μ₁ v₁ x) (gaussianPDFReal_nonneg μ₂ v₂ x)),
    mul_pow]
  have hC2 : C ^ 2 = (2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)) *
      Real.exp (-((μ₁ - μ₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂)))) := by
    dsimp only [C]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
    congr 2
    field_simp
    ring
  rw [hC2]
  simp only [gaussianPDFReal_def, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (v' : ℝ)),
    ← Real.exp_natCast_mul]
  -- Step 1: Complete the square in the Gaussian exponent.
  have hexp :
      Real.exp (-(x - μ₁) ^ 2 / (2 * (v₁ : ℝ))) * Real.exp (-(x - μ₂) ^ 2 / (2 * (v₂ : ℝ))) =
        Real.exp (-((μ₁ - μ₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂)))) *
          Real.exp ((2 : ℕ) * (-(x - μ') ^ 2 / (2 * (v' : ℝ)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [μ']
    rw [hv'_coe]
    field_simp
    ring
  -- Step 2: Match the normalizing prefactors.
  have hpref :
      (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ =
        (2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)) *
          (2 * Real.pi * (v' : ℝ))⁻¹ := by
    rw [hv'_coe, ← mul_inv, ← Real.sqrt_mul (by positivity)]
    have h1 : (2 * Real.pi * (v₁ : ℝ)) * (2 * Real.pi * (v₂ : ℝ)) =
        (2 * Real.pi) ^ 2 * ((v₁ : ℝ) * v₂) := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsqrt_sq : Real.sqrt ((v₁ : ℝ) * v₂) ^ 2 = (v₁ : ℝ) * v₂ := Real.sq_sqrt hprod.le
    have hmul : (2 * Real.pi * Real.sqrt ((v₁ : ℝ) * v₂)) *
        ((2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)) *
          (2 * Real.pi * (2 * (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂)))⁻¹) = 1 := by
      field_simp
      linarith [hsqrt_sq]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  calc
    (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * Real.exp (-(x - μ₁) ^ 2 / (2 * (v₁ : ℝ))) *
        ((Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ * Real.exp (-(x - μ₂) ^ 2 / (2 * (v₂ : ℝ))))
      = ((Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹) *
          (Real.exp (-(x - μ₁) ^ 2 / (2 * (v₁ : ℝ))) *
            Real.exp (-(x - μ₂) ^ 2 / (2 * (v₂ : ℝ)))) := by ring
    _ = ((2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)) * (2 * Real.pi * (v' : ℝ))⁻¹) *
          (Real.exp (-((μ₁ - μ₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂)))) *
            Real.exp ((2 : ℕ) * (-(x - μ') ^ 2 / (2 * (v' : ℝ))))) := by
          rw [hpref, hexp]
    _ = 2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂) *
          Real.exp (-((μ₁ - μ₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂)))) *
          ((2 * Real.pi * (v' : ℝ))⁻¹ *
            Real.exp ((2 : ℕ) * (-(x - μ') ^ 2 / (2 * (v' : ℝ))))) := by ring

/-- Closed-form squared Hellinger distance between two non-degenerate univariate Gaussian
distributions `gaussianReal μ₁ v₁` and `gaussianReal μ₂ v₂`. -/
theorem sqHellingerDist_gaussianReal (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    sqHellingerDist (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) =
      1 - Real.sqrt (2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)) *
        Real.exp (-((μ₁ - μ₂) ^ 2 / (4 * ((v₁ : ℝ) + v₂)))) := by
  have hu₁ : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hu₂ : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  -- Step 1: Express the squared Hellinger integral in terms of the Gaussian densities.
  rw [sqHellingerDist_eq_integral_of_ac
    (gaussianReal_absolutelyContinuous μ₁ hv₁) (gaussianReal_absolutelyContinuous μ₂ hv₂)]
  have h_congr :
      (fun x ↦ (√(((gaussianReal μ₁ v₁).rnDeriv volume x).toReal) -
        √(((gaussianReal μ₂ v₂).rnDeriv volume x).toReal)) ^ 2) =ᵐ[volume]
      (fun x ↦ gaussianPDFReal μ₁ v₁ x + gaussianPDFReal μ₂ v₂ x -
        2 * Real.sqrt (gaussianPDFReal μ₁ v₁ x * gaussianPDFReal μ₂ v₂ x)) := by
    filter_upwards [ae_toReal_rnDeriv_gaussianReal μ₁ v₁,
      ae_toReal_rnDeriv_gaussianReal μ₂ v₂] with x hx1 hx2
    rw [hx1, hx2, Real.sqrt_mul (gaussianPDFReal_nonneg μ₁ v₁ x)]
    have hs1 : √(gaussianPDFReal μ₁ v₁ x) ^ 2 = gaussianPDFReal μ₁ v₁ x :=
      Real.sq_sqrt (gaussianPDFReal_nonneg μ₁ v₁ x)
    have hs2 : √(gaussianPDFReal μ₂ v₂ x) ^ 2 = gaussianPDFReal μ₂ v₂ x :=
      Real.sq_sqrt (gaussianPDFReal_nonneg μ₂ v₂ x)
    linarith [show (√(gaussianPDFReal μ₁ v₁ x) - √(gaussianPDFReal μ₂ v₂ x)) ^ 2 =
      √(gaussianPDFReal μ₁ v₁ x) ^ 2 + √(gaussianPDFReal μ₂ v₂ x) ^ 2 -
        2 * (√(gaussianPDFReal μ₁ v₁ x) * √(gaussianPDFReal μ₂ v₂ x)) by ring]
  rw [integral_congr_ae h_congr]
  -- Step 2: Rewrite the geometric-mean integrand as a scaled Gaussian density `N(μ', v')`.
  let μ' : ℝ := ((v₂ : ℝ) * μ₁ + (v₁ : ℝ) * μ₂) / ((v₁ : ℝ) + v₂)
  let v' : ℝ≥0 := Real.toNNReal (2 * (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂))
  let C : ℝ := Real.sqrt (2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)) *
    Real.exp (-((μ₁ - μ₂) ^ 2 / (4 * ((v₁ : ℝ) + v₂))))
  have hv'_coe : (v' : ℝ) = 2 * (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂) :=
    Real.coe_toNNReal _ (by positivity)
  have hv' : v' ≠ 0 := by
    have : 0 < 2 * (v₁ : ℝ) * v₂ / ((v₁ : ℝ) + v₂) := by positivity
    exact (Real.toNNReal_pos.mpr this).ne'
  have h_pt : ∀ x, 2 * Real.sqrt (gaussianPDFReal μ₁ v₁ x * gaussianPDFReal μ₂ v₂ x) =
      2 * C * gaussianPDFReal μ' v' x := fun x ↦ by
    rw [sqrt_gaussianPDFReal_mul μ₁ μ₂ hv₁ hv₂ hv'_coe x]
    dsimp only [C, μ']
    ring
  simp_rw [h_pt]
  -- Step 3: Integrate each Gaussian density to 1.
  have hint1 : Integrable (gaussianPDFReal μ₁ v₁) volume := integrable_gaussianPDFReal μ₁ v₁
  have hint2 : Integrable (gaussianPDFReal μ₂ v₂) volume := integrable_gaussianPDFReal μ₂ v₂
  have hint3 : Integrable (fun x ↦ 2 * C * gaussianPDFReal μ' v' x) volume := by
    simpa [mul_assoc] using (integrable_gaussianPDFReal μ' v').const_mul (2 * C)
  rw [integral_sub (f := fun a ↦ gaussianPDFReal μ₁ v₁ a + gaussianPDFReal μ₂ v₂ a)
    (g := fun a ↦ 2 * C * gaussianPDFReal μ' v' a) (hint1.add hint2) hint3,
    integral_add hint1 hint2, integral_const_mul (2 * C) (gaussianPDFReal μ' v'),
    integral_gaussianPDFReal_eq_one μ₁ hv₁, integral_gaussianPDFReal_eq_one μ₂ hv₂,
    integral_gaussianPDFReal_eq_one μ' hv']
  ring

/-- Closed-form squared Hellinger distance between two zero-mean univariate Gaussian
distributions `gaussianReal 0 v₁` and `gaussianReal 0 v₂` with positive variances `v₁, v₂`. -/
theorem sqHellingerDist_gaussianReal_zero_mean {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    sqHellingerDist (gaussianReal 0 v₁) (gaussianReal 0 v₂) =
      1 - Real.sqrt (2 * Real.sqrt ((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)) := by
  rw [sqHellingerDist_gaussianReal 0 0 hv₁ hv₂]
  norm_num

/-- Closed-form squared Hellinger distance between two univariate Gaussian distributions
with the same positive variance `v` and means `μ₁, μ₂`. -/
theorem sqHellingerDist_gaussianReal_same_var (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    sqHellingerDist (gaussianReal μ₁ v) (gaussianReal μ₂ v) =
      1 - Real.exp (-((μ₁ - μ₂) ^ 2 / (8 * (v : ℝ)))) := by
  have hu : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [sqHellingerDist_gaussianReal μ₁ μ₂ hv hv]
  have h1 : 2 * Real.sqrt ((v : ℝ) * v) / ((v : ℝ) + v) = 1 := by
    rw [Real.sqrt_mul_self hu.le]
    field_simp
    ring
  have h2 : 4 * ((v : ℝ) + v) = 8 * (v : ℝ) := by ring
  rw [h1, Real.sqrt_one, one_mul, h2]

/-- Variance-inversion symmetry of the squared Hellinger distance around unit variance:
for any mean `μ` and positive variance `v`, `N(μ, 1)` is equidistant in Hellinger distance
from `N(μ, v)` and `N(μ, v⁻¹)`. -/
theorem sqHellingerDist_gaussianReal_unit_inv (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    sqHellingerDist (gaussianReal μ 1) (gaussianReal μ v) =
      sqHellingerDist (gaussianReal μ 1) (gaussianReal μ v⁻¹) := by
  have hu : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvinv : v⁻¹ ≠ 0 := inv_ne_zero hv
  rw [sqHellingerDist_gaussianReal μ μ one_ne_zero hv,
    sqHellingerDist_gaussianReal μ μ one_ne_zero hvinv]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one,
    NNReal.coe_one, one_mul, NNReal.coe_inv]
  congr 2
  have hsqrt_inv : Real.sqrt ((v : ℝ)⁻¹) = (Real.sqrt (v : ℝ))⁻¹ := Real.sqrt_inv (v : ℝ)
  rw [hsqrt_inv]
  have hs_ne : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hsq : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt hu.le
  field_simp
  nlinarith [hsq]

end InformationTheory
