module

public import PaperLib.Probability.KacRiceOneDim.FirstMoment
public import PaperLib.Probability.KacRiceOneDim.LevelBulinskaya
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# One-Dimensional Arbitrary-Level Kac–Rice First-Moment Formula

One-dimensional Kac–Rice first-moment formulas at an arbitrary threshold level `u : ℝ` under `C¹`
sample-path and `C²` covariance regularity (standard Lean axioms):
1. **Level-`u` 1-jet Kac–Rice densities**: `upcrossingDensity1`, `downcrossingDensity1`, and
   `levelCrossingDensity1` defined via the bivariate 1-jet Gaussian density, with `_def` unfolding
   lemmas, nonnegativity, additive decomposition `levelCrossingDensity1_eq_add`, sign-reversal
   symmetry `downcrossingDensity1_eq_upcrossingDensity1_neg`, stationary/uncorrelated closed forms
   when `r10 r s s = 0`, and the zero-level bridge `levelCrossingDensity1_zero_eq_kacRiceDensity1`.
2. **`C¹` 1-jet Gaussianity and continuity**: `hasGaussianLaw_and_covMatrix_pair_deriv_c1` for `C¹`
   sample paths and `C²` covariance, plus continuity of `upcrossingDensity1`,
   `downcrossingDensity1`, and `levelCrossingDensity1` on `[a, b]`.
3. **Arbitrary-level first-moment 1D Kac–Rice theorems**: `lintegral_ncard_upcrossing_Icc_eq`,
   `integrable_ncard_upcrossing_Icc`, `integral_ncard_upcrossing_Icc_eq`, and
   `integral_ncard_upcrossing_Ioc_eq`, together with the corresponding downcrossing and total
   level-crossing theorems, proved via `C¹` Bulinskaya stabilization and uniform Gaussian-tail
   convergence of bivariate finite-difference densities.
4. **Non-vacuity witness**: `exists_integral_ncard_upcrossing_cos_witness` on the stationary cosine
   wave at nonzero level `u = 1` over `[0, 2π]`.

## Main declarations

- `ProbabilityTheory`: `upcrossingDensity1`, `downcrossingDensity1`, `levelCrossingDensity1`,
  `upcrossingDensity1_def`, `downcrossingDensity1_def`, `levelCrossingDensity1_def`,
  `upcrossingDensity1_nonneg`, `downcrossingDensity1_nonneg`, `levelCrossingDensity1_nonneg`,
  `levelCrossingDensity1_eq_add`, `downcrossingDensity1_eq_upcrossingDensity1_neg`,
  `upcrossingDensity1_eq_of_r10_eq_zero`, `downcrossingDensity1_eq_of_r10_eq_zero`,
  `levelCrossingDensity1_eq_of_r10_eq_zero`, `levelCrossingDensity1_zero_eq_kacRiceDensity1`,
  `hasGaussianLaw_and_covMatrix_pair_deriv_c1`, `continuousOn_upcrossingDensity1`,
  `continuousOn_downcrossingDensity1`, `continuousOn_levelCrossingDensity1`,
  `lintegral_ncard_upcrossing_Icc_eq`, `integrable_ncard_upcrossing_Icc`,
  `integral_ncard_upcrossing_Icc_eq`, `integral_ncard_upcrossing_Ioc_eq`,
  `lintegral_ncard_downcrossing_Icc_eq`, `integrable_ncard_downcrossing_Icc`,
  `integral_ncard_downcrossing_Icc_eq`, `integral_ncard_downcrossing_Ioc_eq`,
  `lintegral_ncard_levelSet_Icc_eq`, `integrable_ncard_levelSet_Icc`,
  `integral_ncard_levelSet_Icc_eq`, `integral_ncard_levelSet_Ioc_eq`,
  `exists_integral_ncard_upcrossing_cos_witness`

## References

* Shivang Rawat, Flaviano Morone, David J. Heeger, Stefano Martiniani, *Exact Variance and Fano
  Factor for Arbitrary Level Crossings in Stationary Gaussian Processes*, arXiv:2605.25278
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Elementwise

namespace ProbabilityTheory

/-! ### Level-`u` 1-Jet Kac–Rice Densities -/

section LevelDensities

variable (r : ℝ → ℝ → ℝ) (u s : ℝ)

/-- Canonical 1D upcrossing Kac–Rice density at level `u` and time `s`:
`∫ y in (0, ∞), y * p_{kacCovPair r s}(u, y)`. -/
def upcrossingDensity1 : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ),
    y * TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovPair r s) (WithLp.toLp 2 ![u, y])

/-- Canonical 1D downcrossing Kac–Rice density at level `u` and time `s`:
`∫ y in (-∞, 0), (-y) * p_{kacCovPair r s}(u, y)`. -/
def downcrossingDensity1 : ℝ :=
  ∫ y in Set.Iio (0 : ℝ),
    (-y) * TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovPair r s)
      (WithLp.toLp 2 ![u, y])

/-- Canonical 1D total level-`u` crossing Kac–Rice density at time `s`:
`∫ y : ℝ, |y| * p_{kacCovPair r s}(u, y)`. -/
def levelCrossingDensity1 : ℝ :=
  ∫ y : ℝ,
    |y| * TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovPair r s) (WithLp.toLp 2 ![u, y])

/-- Unfolding equation for `upcrossingDensity1`. -/
@[simp] theorem upcrossingDensity1_def :
    upcrossingDensity1 r u s = ∫ y in Set.Ioi (0 : ℝ),
      y * TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovPair r s)
        (WithLp.toLp 2 ![u, y]) := rfl

/-- Unfolding equation for `downcrossingDensity1`. -/
@[simp] theorem downcrossingDensity1_def :
    downcrossingDensity1 r u s = ∫ y in Set.Iio (0 : ℝ),
      (-y) * TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovPair r s)
        (WithLp.toLp 2 ![u, y]) := rfl

/-- Unfolding equation for `levelCrossingDensity1`. -/
@[simp] theorem levelCrossingDensity1_def :
    levelCrossingDensity1 r u s = ∫ y : ℝ,
      |y| * TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovPair r s)
        (WithLp.toLp 2 ![u, y]) := rfl

/-- Nonnegativity of `upcrossingDensity1`. -/
theorem upcrossingDensity1_nonneg : 0 ≤ upcrossingDensity1 r u s :=
  setIntegral_nonneg measurableSet_Ioi fun _ hy ↦ mul_nonneg (le_of_lt hy)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (kacCovPair r s) _)

/-- Nonnegativity of `downcrossingDensity1`. -/
theorem downcrossingDensity1_nonneg : 0 ≤ downcrossingDensity1 r u s :=
  setIntegral_nonneg measurableSet_Iio fun _ hy ↦ mul_nonneg (neg_nonneg.2 (le_of_lt hy))
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (kacCovPair r s) _)

/-- Nonnegativity of `levelCrossingDensity1`. -/
theorem levelCrossingDensity1_nonneg : 0 ≤ levelCrossingDensity1 r u s :=
  integral_nonneg fun y ↦ mul_nonneg (abs_nonneg y)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (kacCovPair r s) _)

private lemma posDef_kacCovPair_of_pos {r : ℝ → ℝ → ℝ} {s : ℝ} (hr : 0 < r s s)
    (hdet : 0 < (kacCovPair r s).det) : (kacCovPair r s).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (kacCovPair_transpose r s) fun x hx ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, kacCovPair_zero_zero,
    kacCovPair_zero_one, kacCovPair_one_zero, kacCovPair_one_one]
  rw [show x 0 * (r s s * x 0 + r10 r s s * x 1) + x 1 * (r10 r s s * x 0 + r11 r s s * x 1) =
      r s s * (x 0 + r10 r s s / r s s * x 1) ^ 2 +
        ((kacCovPair r s).det / r s s) * x 1 ^ 2 by
    rw [det_kacCovPair]; field_simp [hr.ne']; ring]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
    simpa [hx1] using mul_pos hr (sq_pos_of_ne_zero hx0)
  · linarith [show 0 ≤ r s s * (x 0 + r10 r s s / r s s * x 1) ^ 2 by positivity,
      mul_pos (div_pos hdet hr) (sq_pos_of_ne_zero hx1)]

private lemma exp_neg_quad_bound_1d {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (u : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ y : ℝ,
      |y| * TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 ![u, y]) ≤
        C * Real.exp (-c * y ^ 2) := by
  obtain ⟨c₀, _, hc₀_pos, _, hq_lo⟩ := TauCeti.exists_uniform_quadratic_bounds
    (fun _ : Unit ↦ M⁻¹) continuous_const (fun _ ↦ hM.inv)
  have hquad : ∀ y : ℝ, c₀ * y ^ 2 ≤
      ⟪WithLp.toLp 2 ![u, y], M⁻¹.toEuclideanLin (WithLp.toLp 2 ![u, y])⟫ := fun y ↦ by
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, y]
    have h := (hq_lo () w).1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin, dotProduct_comm]
    rw [Matrix.toQuadraticForm'_apply] at h
    have hy_norm : y ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hy_norm hc₀_pos.le).trans h
  let C_det : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * M.det ^ (-(1 : ℝ) / 2)
  have hC_det : 0 < C_det := by have := hM.det_pos; positivity
  let c : ℝ := c₀ / 4
  let K : ℝ := max 1 (2 / (c₀ / 2))
  have hK_pos : 0 < K := by positivity
  refine ⟨C_det * K, c, mul_pos hC_det hK_pos, by positivity, fun y ↦ ?_⟩
  have h1d : |y| ≤ K * Real.exp (c * y ^ 2) := by
    by_cases hy : |y| ≤ 1
    · exact hy.trans ((le_max_left _ _).trans
        (le_mul_of_one_le_right hK_pos.le (Real.one_le_exp (by positivity))))
    · calc |y| ≤ |y| * |y| := le_mul_of_one_le_left (abs_nonneg y) (lt_of_not_ge hy).le
        _ = (2 / (c₀ / 2)) * (c * y ^ 2) := by
            rw [← sq, sq_abs]; dsimp [c]; field_simp [hc₀_pos.ne']; ring
        _ ≤ K * Real.exp (c * y ^ 2) :=
          mul_le_mul (le_max_right _ _) ((le_add_of_nonneg_right zero_le_one).trans
            (Real.add_one_le_exp _)) (by positivity) hK_pos.le
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only; rw [sub_zero]
  have hexp := Real.exp_le_exp.2 (by linarith [hquad y] :
    -⟪WithLp.toLp 2 ![u, y], M⁻¹.toEuclideanLin (WithLp.toLp 2 ![u, y])⟫ / 2 ≤ -(c₀ / 2) * y ^ 2)
  calc |y| * (C_det *
        Real.exp (-⟪WithLp.toLp 2 ![u, y], M⁻¹.toEuclideanLin (WithLp.toLp 2 ![u, y])⟫ / 2))
      ≤ (K * Real.exp (c * y ^ 2)) * (C_det * Real.exp (-(c₀ / 2) * y ^ 2)) :=
        mul_le_mul h1d (mul_le_mul_of_nonneg_left hexp hC_det.le) (by positivity) (by positivity)
    _ = C_det * K * Real.exp (-c * y ^ 2) := by
        rw [mul_mul_mul_comm, ← Real.exp_add, mul_comm K C_det,
          show c * y ^ 2 + -(c₀ / 2) * y ^ 2 = -c * y ^ 2 by dsimp [c]; ring]

private lemma integrable_abs_mul_pdf_slice {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (u : ℝ) :
    Integrable (fun y : ℝ ↦
      |y| * TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 ![u, y])) := by
  obtain ⟨C, c, _, hc_pos, hle⟩ := exp_neg_quad_bound_1d hM u
  have hvec : Continuous fun y : ℝ ↦ WithLp.toLp 2 ![u, y] :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  refine ((integrable_exp_neg_mul_sq hc_pos).const_mul C).mono'
    (((continuous_abs.measurable).mul
      ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 M).comp
        hvec.measurable)).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg y)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M _))]
  exact hle y

/-- Additive decomposition `levelCrossingDensity1 = upcrossingDensity1 + downcrossingDensity1`
whenever `kacCovPair r s` is positive definite. -/
theorem levelCrossingDensity1_eq_add {r : ℝ → ℝ → ℝ} {u s : ℝ} (hpos : (kacCovPair r s).PosDef) :
    levelCrossingDensity1 r u s = upcrossingDensity1 r u s + downcrossingDensity1 r u s := by
  let f : ℝ → ℝ := fun y ↦
    |y| * TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovPair r s) (WithLp.toLp 2 ![u, y])
  have hf_int : Integrable f volume := integrable_abs_mul_pdf_slice hpos u
  have hIic : (∫ y in Set.Iic (0 : ℝ), f y) = downcrossingDensity1 r u s := by
    rw [integral_Iic_eq_integral_Iio, downcrossingDensity1_def]
    exact setIntegral_congr_fun measurableSet_Iio fun y hy ↦ by dsimp only [f]; rw [abs_of_neg hy]
  have hIoi : (∫ y in Set.Ioi (0 : ℝ), f y) = upcrossingDensity1 r u s := by
    rw [upcrossingDensity1_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by dsimp only [f]; rw [abs_of_pos hy]
  rw [levelCrossingDensity1_def, show (fun y : ℝ ↦
      |y| * TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovPair r s)
        (WithLp.toLp 2 ![u, y])) = f from rfl,
    ← intervalIntegral.integral_Iic_add_Ioi hf_int.integrableOn hf_int.integrableOn,
    hIic, hIoi, add_comm]

/-- Sign-reversal symmetry `downcrossingDensity1 r u s = upcrossingDensity1 r (-u) s`. -/
theorem downcrossingDensity1_eq_upcrossingDensity1_neg {r : ℝ → ℝ → ℝ} {u s : ℝ} :
    downcrossingDensity1 r u s = upcrossingDensity1 r (-u) s := by
  let M := kacCovPair r s
  have hsymm_pdf : ∀ y : ℝ,
      TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 ![u, -y]) =
        TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 ![-u, y]) := fun y ↦ by
    have hvec : WithLp.toLp 2 ![u, -y] = -WithLp.toLp 2 ![-u, y] := by
      ext i; fin_cases i <;> simp
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    rw [sub_zero, sub_zero, hvec, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [downcrossingDensity1_def, ← integral_Iic_eq_integral_Iio,
    show (0 : ℝ) = -0 from neg_zero.symm, ← integral_comp_neg_Ioi (0 : ℝ) (fun y ↦
      (-y) * TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 ![u, y])),
    upcrossingDensity1_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [neg_neg, hsymm_pdf]

private lemma integral_Ioi_mul_exp_neg_div (a : ℝ) (ha : 0 < a) :
    (∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-(y ^ 2) / (2 * a))) = a := by
  let F : ℝ → ℝ := fun y ↦ -a * Real.exp (-(y ^ 2) / (2 * a))
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (y * Real.exp (-(y ^ 2) / (2 * a))) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / (2 * a)) (-y / a) y := by
      convert ((hasDerivAt_pow 2 y).neg).div_const (2 * a) using 1; field_simp [ha.ne']; ring
    convert h1.exp.const_mul (-a) using 1; field_simp [ha.ne']
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsq := ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
      (neg_lt_zero.2 (by positivity : 0 < (2 * a)⁻¹))).congr'
      (Eventually.of_forall fun y ↦ by dsimp; ring :
        (fun y : ℝ ↦ -(2 * a)⁻¹ * y ^ 2) =ᶠ[atTop] fun y ↦ -(y ^ 2) / (2 * a))
    simpa [F] using (Real.tendsto_exp_atBot.comp hsq).const_mul (-a)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (Continuous.continuousAt (by fun_prop)).continuousWithinAt
    hderiv (fun y hy ↦ mul_nonneg hy.le (Real.exp_nonneg _)) htend]
  simp [F]

private lemma pdf_kacCovPair_of_r10_eq_zero {r : ℝ → ℝ → ℝ} {s : ℝ}
    (hr10 : r10 r s s = 0) (hr : 0 < r s s) (hr11 : 0 < r11 r s s) (u y : ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovPair r s) (WithLp.toLp 2 ![u, y]) =
      (2 * Real.pi * √(r s s * r11 r s s))⁻¹ *
        Real.exp (-(u ^ 2) / (2 * r s s)) * Real.exp (-(y ^ 2) / (2 * r11 r s s)) := by
  have hdet : (kacCovPair r s).det = r s s * r11 r s s := by rw [det_kacCovPair, hr10]; ring
  have hdet_pos : 0 < (kacCovPair r s).det := by rw [hdet]; exact mul_pos hr hr11
  have hinv : (kacCovPair r s)⁻¹ = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (r s s)⁻¹ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (r11 r s s)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr10, hr.ne', hr11.ne']
  have hquad : ⟪WithLp.toLp 2 ![u, y],
      (kacCovPair r s)⁻¹.toEuclideanLin (WithLp.toLp 2 ![u, y])⟫ =
      u ^ 2 / r s s + y ^ 2 / r11 r s s := by
    rw [hinv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
      dotProduct_comm]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, div_eq_mul_inv]; ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [sub_zero, hquad, show -(Fintype.card (Fin 2) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
    show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hdet_pos.le,
    ← Real.sqrt_eq_rpow, hdet, ← mul_inv,
    show -(u ^ 2 / r s s + y ^ 2 / r11 r s s) / 2 =
      -(u ^ 2) / (2 * r s s) + -(y ^ 2) / (2 * r11 r s s) by ring, Real.exp_add]
  ring

/-- Closed-form specialization of `upcrossingDensity1` when `r10 r s s = 0` (e.g., stationary
processes): `(2π)⁻¹ √(r11(s, s) / r(s, s)) exp(-u² / (2 r(s, s)))`. -/
theorem upcrossingDensity1_eq_of_r10_eq_zero {r : ℝ → ℝ → ℝ} {u s : ℝ}
    (hr10 : r10 r s s = 0) (hr : 0 < r s s) (hr11 : 0 < r11 r s s) :
    upcrossingDensity1 r u s =
      (2 * Real.pi)⁻¹ * √(r11 r s s / r s s) * Real.exp (-(u ^ 2) / (2 * r s s)) := by
  rw [upcrossingDensity1_def]; simp_rw [pdf_kacCovPair_of_r10_eq_zero hr10 hr hr11 u]
  rw [show (fun y : ℝ ↦ y * ((2 * Real.pi * √(r s s * r11 r s s))⁻¹ *
      Real.exp (-(u ^ 2) / (2 * r s s)) * Real.exp (-(y ^ 2) / (2 * r11 r s s)))) =
      fun y ↦ ((2 * Real.pi * √(r s s * r11 r s s))⁻¹ * Real.exp (-(u ^ 2) / (2 * r s s))) *
        (y * Real.exp (-(y ^ 2) / (2 * r11 r s s))) by ext y; ring,
    integral_const_mul, integral_Ioi_mul_exp_neg_div (r11 r s s) hr11,
    Real.sqrt_mul hr.le, Real.sqrt_div hr11.le, mul_inv, mul_inv]
  nth_rw 2 [(Real.mul_self_sqrt hr11.le).symm]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.2 hr).ne', (Real.sqrt_pos.2 hr11).ne']

/-- Closed-form specialization of `downcrossingDensity1` when `r10 r s s = 0`:
`(2π)⁻¹ √(r11(s, s) / r(s, s)) exp(-u² / (2 r(s, s)))`. -/
theorem downcrossingDensity1_eq_of_r10_eq_zero {r : ℝ → ℝ → ℝ} {u s : ℝ}
    (hr10 : r10 r s s = 0) (hr : 0 < r s s) (hr11 : 0 < r11 r s s) :
    downcrossingDensity1 r u s =
      (2 * Real.pi)⁻¹ * √(r11 r s s / r s s) * Real.exp (-(u ^ 2) / (2 * r s s)) := by
  rw [downcrossingDensity1_eq_upcrossingDensity1_neg,
    upcrossingDensity1_eq_of_r10_eq_zero hr10 hr hr11, neg_sq]

/-- Closed-form specialization of `levelCrossingDensity1` when `r10 r s s = 0`:
`π⁻¹ √(r11(s, s) / r(s, s)) exp(-u² / (2 r(s, s)))`. -/
theorem levelCrossingDensity1_eq_of_r10_eq_zero {r : ℝ → ℝ → ℝ} {u s : ℝ}
    (hr10 : r10 r s s = 0) (hr : 0 < r s s) (hr11 : 0 < r11 r s s) :
    levelCrossingDensity1 r u s =
      Real.pi⁻¹ * √(r11 r s s / r s s) * Real.exp (-(u ^ 2) / (2 * r s s)) := by
  have hdet : 0 < (kacCovPair r s).det := by
    rw [det_kacCovPair, hr10, sq, zero_mul, sub_zero]; exact mul_pos hr hr11
  rw [levelCrossingDensity1_eq_add (posDef_kacCovPair_of_pos hr hdet),
    upcrossingDensity1_eq_of_r10_eq_zero hr10 hr hr11,
    downcrossingDensity1_eq_of_r10_eq_zero hr10 hr hr11]; ring

/-- Zero-level bridge: `levelCrossingDensity1 r 0 s = kacRiceDensity1 r s` whenever `0 < r s s`
and `0 < det (kacCovPair r s)`. -/
theorem levelCrossingDensity1_zero_eq_kacRiceDensity1 {r : ℝ → ℝ → ℝ} {s : ℝ}
    (hr : 0 < r s s) (hdet : 0 < (kacCovPair r s).det) :
    levelCrossingDensity1 r 0 s = kacRiceDensity1 r s := by
  let M := kacCovPair r s
  have hM_inv : M⁻¹ = (M.det)⁻¹ • Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => r11 r s s | 0, 1 => -r10 r s s | 1, 0 => -r10 r s s | 1, 1 => r s s := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hquad0 : ∀ y : ℝ,
      ⟪WithLp.toLp 2 ![0, y], M⁻¹.toEuclideanLin (WithLp.toLp 2 ![0, y])⟫ =
        y ^ 2 / kacCondVar r s := fun y ↦ by
    rw [hM_inv, map_smul, LinearMap.smul_apply, real_inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin, dotProduct_comm]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, kacCondVar_eq_det_div hr.ne',
      div_eq_mul_inv]; ring
  have hpt : ∀ y : ℝ,
      |y| * TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 ![0, y]) =
        (2 * Real.pi * √(M.det))⁻¹ *
          (|y| * Real.exp (-(y ^ 2) / (2 * kacCondVar r s))) := fun y ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    rw [sub_zero, hquad0 y, show -(Fintype.card (Fin 2) : ℝ) / 2 = -1 by norm_num,
      Real.rpow_neg_one, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hdet.le,
      ← Real.sqrt_eq_rpow, ← mul_inv,
      show -(y ^ 2 / kacCondVar r s) / 2 = -(y ^ 2) / (2 * kacCondVar r s) by ring]; ring
  rw [levelCrossingDensity1_def, kacRiceDensity1_def,
    show (fun y : ℝ ↦ |y| * TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovPair r s)
      (WithLp.toLp 2 ![0, y])) = fun y ↦
      (2 * Real.pi * √(M.det))⁻¹ * (|y| * Real.exp (-(y ^ 2) / (2 * kacCondVar r s))) from
    funext hpt, integral_const_mul]

end LevelDensities

/-! ### `C¹` 1-Jet Gaussianity and Continuity of Level-`u` Densities -/

section ContinuityAndC1Jet

private lemma differentiable_sq_pos_part_c1 :
    Differentiable ℝ (fun x : ℝ ↦ (max 0 x) ^ 2) := by
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_ |>.differentiableAt
    filter_upwards [gt_mem_nhds hx] with y hy; simp [max_eq_left hy.le]
  · refine HasDerivAt.differentiableAt (f' := 0) (hasDerivAt_iff_tendsto_slope.2 ?_)
    have habs0 : Tendsto (fun y : ℝ ↦ |y|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using
        ((continuous_abs (G := ℝ)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun y ↦ ?_) habs0
    simp only [slope_def_field, max_self, zero_pow two_ne_zero, sub_zero, Real.norm_eq_abs,
      abs_div, abs_pow]
    by_cases hy : 0 ≤ y
    · rw [max_eq_right hy, abs_of_nonneg hy, sq]; exact div_le_of_le_mul₀ hy hy le_rfl
    · rw [max_eq_left (le_of_not_ge hy), abs_zero, zero_pow two_ne_zero, zero_div]
      exact abs_nonneg y
  · refine (hasDerivAt_pow 2 x).congr_of_eventuallyEq ?_ |>.differentiableAt
    filter_upwards [lt_mem_nhds hx] with y hy; simp [max_eq_right hy.le]

/-- Joint Gaussianity and exact 1-jet covariance `kacCovPair r t` for a centered Gaussian process
with `C¹` sample paths on an open set `U` and `C²` covariance `r` on `U ×ˢ U`. -/
theorem hasGaussianLaw_and_covMatrix_pair_deriv_c1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ → Ω → ℝ} {r : ℝ → ℝ → ℝ}
    {U : Set ℝ} (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U)) {t : ℝ} (ht : t ∈ U) :
    HasGaussianLaw (fun ω ↦ ![Y t ω, deriv (Y · ω) t]) P ∧
      TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 ![Y t ω, deriv (Y · ω) t]) =
        kacCovPair r t := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hr_symm : ∀ u v, r u v = r v u := fun u v ↦ by simp_rw [hr, mul_comm]
  obtain ⟨_, hd01, hd11, _, _, _, _, _⟩ :=
    hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hU t ht
  let δ := r₀ / 3; have hδ_pos : 0 < δ := by positivity
  let χ : ℝ → ℝ := fun u ↦ (max 0 (1 - ((u - t) / (2 * δ)) ^ 2)) ^ 2
  have hχ_diff : Differentiable ℝ χ := differentiable_sq_pos_part_c1.comp (by fun_prop)
  have hχ_zero_of_ge : ∀ u, 2 * δ ≤ |u - t| → χ u = 0 := fun u hu ↦ by
    have h2δ : 0 < 2 * δ := by positivity
    have h1 : 1 ≤ |(u - t) / (2 * δ)| := by
      rw [abs_div, abs_of_pos h2δ]; exact (one_le_div h2δ).2 hu
    have hge : 1 ≤ ((u - t) / (2 * δ)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ zero_le_one h1 2
    simp [χ, max_eq_left (by linarith : 1 - ((u - t) / (2 * δ)) ^ 2 ≤ 0)]
  let Yχ : ℝ → Ω → ℝ := fun u ω ↦ χ u * Y u ω
  have hYχ_gp : IsGaussianProcess Yχ P := ⟨fun I ↦ by
    let L0 : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun x u := χ u.val * x u, map_add' _ _ := by ext u; simp [mul_add]
        map_smul' _ _ := by ext u; simp [mul_left_comm] }
    exact (hY.hasGaussianLaw I).map L0.toContinuousLinearMap⟩
  have hYχ_mean : ∀ u, ∫ ω, Yχ u ω ∂P = 0 := fun u ↦ by simp [Yχ, integral_const_mul, hmean]
  have hcont_abs : Continuous fun v : ℝ ↦ |v - t| := by fun_prop
  have hYχ_diff : ∀ ω, Differentiable ℝ (Yχ · ω) := fun ω u ↦ by
    by_cases hu : |u - t| < 3 * δ
    · have hu_mem : u ∈ U := hr₀_sub (by
        rw [Metric.mem_ball, Real.dist_eq]; linarith [show 3 * δ = r₀ by dsimp [δ]; ring])
      exact (hχ_diff u).mul
        (((hpath ω).contDiffAt (hU.mem_nhds hu_mem)).differentiableAt one_ne_zero)
    · refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_ |>.differentiableAt
      filter_upwards [(isOpen_lt continuous_const hcont_abs).mem_nhds
        (by linarith [not_lt.1 hu] : 2 * δ < |u - t|)] with v hv
      simp [Yχ, hχ_zero_of_ge v hv.le]
  have hχ_deriv : HasDerivAt χ 0 t := by
    have hχ_eq : χ =ᶠ[𝓝 t] fun u ↦ (1 - ((u - t) / (2 * δ)) ^ 2) ^ 2 := by
      filter_upwards [(isOpen_lt hcont_abs continuous_const).mem_nhds
        (by simp [hδ_pos] : |t - t| < 2 * δ)] with v hv
      have hle : ((v - t) / (2 * δ)) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos (by positivity : 0 < 2 * δ)]
        exact (div_le_one (by positivity)).2 hv.le
      simp [χ, max_eq_right (by linarith : 0 ≤ 1 - ((v - t) / (2 * δ)) ^ 2)]
    have hsub : HasDerivAt (fun u : ℝ ↦ (u - t) / (2 * δ)) ((2 * δ)⁻¹) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const t).div_const (2 * δ)
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - ((u - t) / (2 * δ)) ^ 2) 0 t := by
      convert (hsub.pow 2).const_sub 1 using 1; simp
    exact (by convert h1.pow 2 using 1; simp :
      HasDerivAt (fun u ↦ (1 - ((u - t) / (2 * δ)) ^ 2) ^ 2) 0 t).congr_of_eventuallyEq hχ_eq
  have hχ_t : χ t = 1 := by simp [χ]
  have hderiv_eq : ∀ ω, deriv (Yχ · ω) t = deriv (Y · ω) t := fun ω ↦ by
    have hdY := ((hpath ω).contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero
    have hmul := (hχ_deriv.mul hdY.hasDerivAt).deriv
    change deriv (Yχ · ω) t = 0 * Y t ω + χ t * deriv (Y · ω) t at hmul; simpa [hχ_t] using hmul
  have heq_pi : (fun ω ↦ ![Y t ω, deriv (Y · ω) t]) = fun ω ↦ ![Yχ t ω, deriv (Yχ · ω) t] := by
    ext ω i; fin_cases i <;> simp [Yχ, hχ_t, hderiv_eq]
  refine ⟨heq_pi ▸ hYχ_gp.hasGaussianLaw_pair_deriv_pi hYχ_mean hYχ_diff t, ?_⟩
  let X : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![Yχ t ω, deriv (Yχ · ω) t]
  rw [show (fun ω ↦ WithLp.toLp 2 ![Y t ω, deriv (Y · ω) t]) = X from
    funext fun ω ↦ congrArg (WithLp.toLp 2) (congrFun heq_pi ω)]
  have hX := (hYχ_gp.hasGaussianLaw_pair_deriv_pi hYχ_mean hYχ_diff t).toLp_pi 2
  have hm_dYχ := hYχ_gp.integral_deriv_eq_zero hYχ_mean (fun ω ↦ hYχ_diff ω t)
  let rχ : ℝ → ℝ → ℝ := fun u v ↦ χ u * χ v * r u v
  have hrχ : ∀ u v, rχ u v = ∫ ω, Yχ u ω * Yχ v ω ∂P := fun u v ↦ by
    rw [show (fun ω ↦ Yχ u ω * Yχ v ω) = fun ω ↦ (χ u * χ v) * (Y u ω * Y v ω) by
      ext ω; simp [Yχ]; ring, integral_const_mul, ← hr u v]
  let rχ01 : ℝ → ℝ → ℝ := fun u v ↦ χ u * (deriv χ v * r u v + χ v * r01 r u v)
  have hrχ01 : ∀ u, HasDerivAt (fun v ↦ rχ u v) (rχ01 u t) t := fun u ↦ by
    by_cases hu : |u - t| < 3 * δ
    · have hu_mem : u ∈ U := hr₀_sub (by
        rw [Metric.mem_ball, Real.dist_eq]; linarith [show 3 * δ = r₀ by dsimp [δ]; ring])
      simpa [rχ, rχ01, hχ_deriv.deriv, hχ_t, mul_assoc] using
        (hχ_deriv.mul (hd01 u hu_mem t ht)).const_mul (χ u)
    · simpa [rχ, rχ01, hχ_zero_of_ge u (by linarith [not_lt.1 hu])] using
        hasDerivAt_const t (0 : ℝ)
  have hrχ11 : HasDerivAt (fun u ↦ rχ01 u t) (r11 r t t) t := by
    rw [show (fun u ↦ rχ01 u t) = χ * fun u ↦ r01 r u t by ext u; simp [rχ01, hχ_deriv.deriv, hχ_t]]
    convert hχ_deriv.mul (hd11 t ht t ht) using 1; simp [hχ_t]
  have hmap_apply : ∀ i j : Fin 2, TauCeti.covMatrix (P.map X) i j =
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := fun i j ↦ by
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hX.aemeasurable]; rfl
  have hc00 : TauCeti.covMatrix (P.map X) 0 0 = r t t := by
    rw [hmap_apply 0 0]; change cov[Yχ t, Yχ t; P] = r t t
    rw [covariance_eq_sub (hYχ_gp.hasGaussianLaw_eval t).memLp_two
      (hYχ_gp.hasGaussianLaw_eval t).memLp_two, hYχ_mean t, mul_zero, sub_zero]
    change ∫ ω, Yχ t ω * Yχ t ω ∂P = r t t; rw [← hrχ t t]; simp [rχ, hχ_t]
  have hc01 : TauCeti.covMatrix (P.map X) 0 1 = r10 r t t := by
    rw [hmap_apply 0 1]; change cov[Yχ t, fun ω ↦ deriv (Yχ · ω) t; P] = r10 r t t
    rw [covariance_eq_sub (hYχ_gp.hasGaussianLaw_eval t).memLp_two
      (hYχ_gp.hasGaussianLaw_deriv hYχ_mean hYχ_diff t).memLp_two, hYχ_mean t, hm_dYχ,
      mul_zero, sub_zero]
    change ∫ ω, Yχ t ω * deriv (Yχ · ω) t ∂P = r10 r t t
    rw [hYχ_gp.integral_mul_deriv_eq hYχ_mean (fun ω ↦ hYχ_diff ω t) (hrχ t) (hrχ01 t)]
    simp [rχ01, hχ_deriv.deriv, hχ_t, r10_eq_r01_of_symm hr_symm t t]
  have hc10 : TauCeti.covMatrix (P.map X) 1 0 = r10 r t t := by
    rw [TauCeti.covMatrix_apply_comm, hc01]
  have hc11 : TauCeti.covMatrix (P.map X) 1 1 = r11 r t t := by
    rw [hmap_apply 1 1]
    change cov[fun ω ↦ deriv (Yχ · ω) t, fun ω ↦ deriv (Yχ · ω) t; P] = r11 r t t
    rw [covariance_eq_sub (hYχ_gp.hasGaussianLaw_deriv hYχ_mean hYχ_diff t).memLp_two
      (hYχ_gp.hasGaussianLaw_deriv hYχ_mean hYχ_diff t).memLp_two, hm_dYχ, mul_zero, sub_zero]
    exact hYχ_gp.integral_deriv_mul_deriv_eq hYχ_mean (fun ω ↦ hYχ_diff ω t)
      (fun ω ↦ hYχ_diff ω t) hrχ hrχ01 hrχ11
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private def upcrossKernel (u : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ) : ℝ :=
  ∫ d in Set.Ioi (0 : ℝ), d * ∫ v in Set.Ioo (0 : ℝ) 1,
    TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 ![u - h * d * v, d])

private lemma upcrossKernel_zero_eq (u : ℝ) {r : ℝ → ℝ → ℝ} {s : ℝ} :
    upcrossKernel u (kacCovPair r s) 0 = upcrossingDensity1 r u s := by
  rw [upcrossKernel, upcrossingDensity1_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun d _ ↦ ?_
  simp_rw [show ∀ v : ℝ, WithLp.toLp 2 ![u - 0 * d * v, d] = WithLp.toLp 2 ![u, d] from
    fun _ ↦ by ext i; fin_cases i <;> simp, setIntegral_const, Measure.real_def,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]

private lemma upcrossKernel_pdf_le {M₀ M : Matrix (Fin 2) (Fin 2) ℝ} (hd₀ : 0 < M₀.det)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hq_M₀ : ∀ w : EuclideanSpace ℝ (Fin 2), c₀ * ‖w‖ ^ 2 ≤ ⟪w, M₀⁻¹.toEuclideanLin w⟫)
    (hd_lo : M₀.det / 2 < M.det)
    (hnorm_op : ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖ < c₀ / 2) (x d : ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 ![x, d]) ≤
      (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) *
        (M₀.det / 2) ^ (-(1 : ℝ) / 2) * Real.exp (-(c₀ / 4) * d ^ 2) := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, d]
  have hw_norm : d ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hdiff_le : |⟪w, (M⁻¹ - M₀⁻¹).toEuclideanLin w⟫| ≤ (c₀ / 2) * ‖w‖ ^ 2 :=
    calc |⟪w, (M⁻¹ - M₀⁻¹).toEuclideanLin w⟫|
        ≤ ‖w‖ * ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap w‖ := abs_real_inner_le_norm w _
      _ ≤ ‖w‖ * (‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg w)
      _ ≤ (c₀ / 2) * ‖w‖ ^ 2 := by
          rw [← mul_assoc, mul_comm ‖w‖ _, mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_right hnorm_op.le (sq_nonneg _)
  have hq_M : (c₀ / 2) * d ^ 2 ≤ ⟪w, M⁻¹.toEuclideanLin w⟫ := by
    rw [show ⟪w, M⁻¹.toEuclideanLin w⟫ =
        ⟪w, M₀⁻¹.toEuclideanLin w⟫ + ⟪w, (M⁻¹ - M₀⁻¹).toEuclideanLin w⟫ by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right]; ring]
    linarith [hq_M₀ w, (abs_le.1 hdiff_le).1,
      mul_le_mul_of_nonneg_left hw_norm (half_pos hc₀_pos).le]
  have hdet_rpow : M.det ^ (-(1 : ℝ) / 2) ≤ (M₀.det / 2) ^ (-(1 : ℝ) / 2) := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by linarith),
      Real.rpow_neg (half_pos hd₀).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hd₀) _)
      (Real.rpow_le_rpow (half_pos hd₀).le hd_lo.le (by norm_num))
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only; rw [sub_zero]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hdet_rpow (by positivity))
    (Real.exp_le_exp.2 (by linarith)) (by positivity) (by positivity)

private lemma integrable_Ioi_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun d : ℝ ↦ d * Real.exp (-a * d ^ 2)) (Set.Ioi 0) volume := by
  let F : ℝ → ℝ := fun d ↦ -(2 * a)⁻¹ * Real.exp (-a * d ^ 2)
  refine integrableOn_Ioi_deriv_of_nonneg (g := F) (l := 0)
    ((by fun_prop : Continuous F).continuousAt.continuousWithinAt)
    (fun d _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -a * x ^ 2) (-2 * a * d) d := by
        convert (hasDerivAt_pow 2 d).const_mul (-a) using 1; ring
      convert h1.exp.const_mul (-(2 * a)⁻¹) using 1; field_simp [ha.ne'])
    (fun d hd ↦ mul_nonneg (le_of_lt hd) (Real.exp_nonneg _)) ?_
  simpa [F] using (Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 ha))).const_mul
    (-(2 * a)⁻¹)

private lemma continuousAt_upcrossKernel (u : ℝ) {e₀ : Matrix (Fin 2) (Fin 2) ℝ × ℝ}
    (hpos : e₀.1.PosDef) :
    ContinuousAt (fun e : Matrix (Fin 2) (Fin 2) ℝ × ℝ ↦ upcrossKernel u e.1 e.2) e₀ := by
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))
  let M₀ := e₀.1
  obtain ⟨c₀, _, hc₀_pos, _, hq_lo⟩ := TauCeti.exists_uniform_quadratic_bounds
    (fun _ : Unit ↦ M₀⁻¹) continuous_const (fun _ ↦ hpos.inv)
  have hquad_M₀ : ∀ w : EuclideanSpace ℝ (Fin 2), c₀ * ‖w‖ ^ 2 ≤ ⟪w, M₀⁻¹.toEuclideanLin w⟫ :=
    fun w ↦ by
      have h := (hq_lo () w).1
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
        dotProduct_comm]
      rwa [Matrix.toQuadraticForm'_apply] at h
  have hcinv : ContinuousAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M⁻¹) M₀ :=
    continuousAt_matrix_inv M₀ (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hpos.det_pos.ne')
  let toCLM : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    { toFun M := M.toEuclideanLin.toContinuousLinearMap
      map_add' _ _ := by ext x; simp [map_add]
      map_smul' _ _ := by ext x; simp [map_smul] }
  have hclin := toCLM.continuous_of_finiteDimensional.continuousAt.comp hcinv
  have hcdet : ContinuousAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det) M₀ :=
    continuous_id.matrix_det.continuousAt
  let C_det : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) *
    (M₀.det / 2) ^ (-(1 : ℝ) / 2)
  have hev_M : ∀ᶠ M in 𝓝 M₀, M₀.det / 2 < M.det ∧
      ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖ < c₀ / 2 := by
    have h1 := hcdet.eventually (lt_mem_nhds (half_lt_self hpos.det_pos))
    have h2 : Tendsto (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
        ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖) (𝓝 M₀) (𝓝 0) := by
      have ht := (hclin.sub
        (continuousAt_const (y := (M₀⁻¹).toEuclideanLin.toContinuousLinearMap))).norm.tendsto
      change Tendsto (fun x : Matrix (Fin 2) (Fin 2) ℝ ↦
        ‖x⁻¹.toEuclideanLin.toContinuousLinearMap -
          M₀⁻¹.toEuclideanLin.toContinuousLinearMap‖) (𝓝 M₀)
        (𝓝 ‖M₀⁻¹.toEuclideanLin.toContinuousLinearMap -
          M₀⁻¹.toEuclideanLin.toContinuousLinearMap‖) at ht
      rw [sub_self, norm_zero] at ht
      exact ht.congr fun M ↦ by simp [map_sub]
    exact h1.and (h2.eventually (gt_mem_nhds (half_pos hc₀_pos)))
  have hev := continuous_fst.continuousAt.eventually hev_M
  let J1 : Set ℝ := Set.Ioo (0 : ℝ) 1
  have hJ1_vol : (volume J1).toReal = 1 := by
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  let vecOf : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun h d v ↦ WithLp.toLp 2 ![u - h * d * v, d]
  have hvec_cont : Continuous fun p : ℝ × ℝ × ℝ ↦ vecOf p.1 p.2.1 p.2.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const.sub ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
        (continuous_snd.comp continuous_snd))
    · exact continuous_fst.comp continuous_snd
  refine MeasureTheory.continuousAt_of_dominated ?_ ?_
    ((integrable_Ioi_mul_exp_neg_sq (a := c₀ / 4) (by positivity)).const_mul C_det)
    (Eventually.of_forall fun d ↦ ?_)
  · exact Eventually.of_forall fun e ↦ (continuous_id.stronglyMeasurable.mul
      (((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 e.1).comp
        (hvec_cont.comp (continuous_const.prodMk
          continuous_id)).measurable).stronglyMeasurable.integral_prod_right'
        )).aestronglyMeasurable.restrict
  · refine hev.mono fun e ⟨hd_lo, hnorm_op⟩ ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
    rw [Real.norm_of_nonneg (mul_nonneg hd.le
      (integral_nonneg fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 e.1 _))]
    have hle := norm_setIntegral_le_of_norm_le_const (C := C_det * Real.exp (-(c₀ / 4) * d ^ 2))
      (by rw [Real.volume_Ioo]; simp : volume J1 < ⊤)
      (f := fun v ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 e.1 (vecOf e.2 d v))
      fun v _ ↦ by
        rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 e.1 _)]
        exact upcrossKernel_pdf_le hpos.det_pos hc₀_pos hquad_M₀ hd_lo hnorm_op _ d
    rw [Measure.real_def, hJ1_vol, mul_one] at hle
    calc d * ∫ v in J1, TauCeti.Probability.multivariateGaussianPDFReal 0 e.1 (vecOf e.2 d v)
        ≤ d * (C_det * Real.exp (-(c₀ / 4) * d ^ 2)) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hle)) hd.le
      _ = C_det * (d * Real.exp (-(c₀ / 4) * d ^ 2)) := by ring
  · refine continuousAt_const.mul (MeasureTheory.continuousAt_of_dominated
      (Eventually.of_forall fun e ↦
        ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 e.1).comp
          (hvec_cont.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))).measurable).aestronglyMeasurable.restrict)
      (hev.mono fun e ⟨hd_lo, hnorm_op⟩ ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 e.1 _)]
        exact upcrossKernel_pdf_le hpos.det_pos hc₀_pos hquad_M₀ hd_lo hnorm_op _ d)
      (integrableOn_const (by rw [Real.volume_Ioo]; simp))
      (Eventually.of_forall fun v ↦ ?_))
    have hw_cont : ContinuousAt
        (fun e : Matrix (Fin 2) (Fin 2) ℝ × ℝ ↦ vecOf e.2 d v) e₀ :=
      (hvec_cont.comp
        (continuous_snd.prodMk (continuous_const.prodMk continuous_const))).continuousAt
    have hq_cont : ContinuousAt (fun e : Matrix (Fin 2) (Fin 2) ℝ × ℝ ↦
        ⟪vecOf e.2 d v, e.1⁻¹.toEuclideanLin (vecOf e.2 d v)⟫) e₀ :=
      hw_cont.inner ((ContinuousAt.comp (g := fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
        M⁻¹.toEuclideanLin.toContinuousLinearMap) (f := Prod.fst)
          hclin continuous_fst.continuousAt).clm_apply hw_cont)
    rw [show (fun e : Matrix (Fin 2) (Fin 2) ℝ × ℝ ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 e.1 (vecOf e.2 d v)) =
        fun e ↦ (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) *
          e.1.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪vecOf e.2 d v, e.1⁻¹.toEuclideanLin (vecOf e.2 d v)⟫ / 2) by
      ext e; simp [TauCeti.Probability.multivariateGaussianPDFReal_def]]
    exact (continuousAt_const.mul ((ContinuousAt.comp (g := Matrix.det) (f := Prod.fst) hcdet
      continuous_fst.continuousAt).rpow_const (Or.inl hpos.det_pos.ne'))).mul
      (Real.continuous_exp.continuousAt.comp (hq_cont.neg.div_const 2))

private lemma continuousOn_kacCovPair {U : Set ℝ} (hU : IsOpen U) {r : ℝ → ℝ → ℝ}
    (hr_symm : ∀ s t, r s t = r t s) (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U)) :
    ContinuousOn (fun s ↦ kacCovPair r s) U := by
  obtain ⟨_, _, _, _, hcr, hcr10, _, hcr11⟩ :=
    hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact hcr.comp (continuous_id.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hs, hs⟩
  · exact hcr10.comp (continuous_id.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hs, hs⟩
  · exact hcr10.comp (continuous_id.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hs, hs⟩
  · exact hcr11.comp (continuous_id.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hs, hs⟩

/-- Continuity of `s ↦ upcrossingDensity1 r u s` on `[a, b]` for a symmetric `C²` covariance
kernel `r` on `U ×ˢ U` (`U ⊇ [a, b]`) with `0 < r(s, s)` and `0 < det (kacCovPair r s)` on
`[a, b]`. -/
theorem continuousOn_upcrossingDensity1 {a b u : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s s)
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ContinuousOn (fun s ↦ upcrossingDensity1 r u s) (Set.Icc a b) := by
  let g₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ × ℝ := fun s ↦ (kacCovPair r s, 0)
  have hg₀ : ContinuousOn g₀ (Set.Icc a b) :=
    ((continuousOn_kacCovPair hU hr_symm hcov_reg).mono hab_U).prodMk continuousOn_const
  exact ContinuousOn.congr (f := fun s ↦ upcrossKernel u (g₀ s).1 (g₀ s).2)
    (fun s hs ↦ (continuousAt_upcrossKernel u
      (posDef_kacCovPair_of_pos (hr_pos s hs) (hdet s hs))).comp_continuousWithinAt (hg₀ s hs))
    fun s _ ↦ (upcrossKernel_zero_eq u).symm

/-- Continuity of `s ↦ downcrossingDensity1 r u s` on `[a, b]`. -/
theorem continuousOn_downcrossingDensity1 {a b u : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s s)
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ContinuousOn (fun s ↦ downcrossingDensity1 r u s) (Set.Icc a b) :=
  (continuousOn_upcrossingDensity1 hU hab_U hr_symm hcov_reg hr_pos hdet).congr fun _ _ ↦
    downcrossingDensity1_eq_upcrossingDensity1_neg

/-- Continuity of `s ↦ levelCrossingDensity1 r u s` on `[a, b]`. -/
theorem continuousOn_levelCrossingDensity1 {a b u : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s s)
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ContinuousOn (fun s ↦ levelCrossingDensity1 r u s) (Set.Icc a b) :=
  ((continuousOn_upcrossingDensity1 hU hab_U hr_symm hcov_reg hr_pos hdet).add
    (continuousOn_downcrossingDensity1 hU hab_U hr_symm hcov_reg hr_pos hdet)).congr fun s hs ↦
      levelCrossingDensity1_eq_add (posDef_kacCovPair_of_pos (hr_pos s hs) (hdet s hs))

end ContinuityAndC1Jet

/-! ### Arbitrary-Level First-Moment 1D Kac–Rice Theorems under `C¹` Sample Paths -/

section LevelFirstMoment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ → Ω → ℝ}
  {r : ℝ → ℝ → ℝ} {U : Set ℝ}

private lemma pow_two_step_lt_c1 {L δ : ℝ} (hL : 0 < L) {N p : ℕ} (hp : N ≤ p)
    (hN : (1 / 2 : ℝ) ^ N < δ / L) : L / (2 ^ p : ℝ) < δ :=
  (div_le_div_of_nonneg_left hL.le (by positivity : (0 : ℝ) < 2 ^ N)
    (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hp)).trans_lt
    (by simpa [one_div_pow, div_eq_mul_inv] using
      (mul_lt_mul_of_pos_left hN hL).trans_eq (mul_div_cancel₀ δ hL.ne'))

private lemma tendsto_dyadic_riemann_sum_1d_c1 {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {q : ℕ → ℕ → ℝ}
    (hq : ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ k < 2 ^ p, |q p k - g (Real.dyadicGridPoint a b p k)| < ε) :
    Tendsto (fun p : ℕ ↦ ∑ k ∈ Finset.range (2 ^ p), ((b - a) / (2 ^ p : ℝ)) * q p k)
      atTop (𝓝 (∫ s in a..b, g s)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hba : 0 < b - a := sub_pos.2 hab
  let ε₁ := ε / (2 * (b - a)); have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε₁ hε₁
  obtain ⟨p₀, hp₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hba) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨p₁, hp₁⟩ := hq ε₁ hε₁
  refine ⟨max p₀ p₁, fun p hp ↦ ?_⟩
  let h : ℝ := (b - a) / (2 ^ p : ℝ); have hh_pos : 0 < h := div_pos hba (by positivity)
  have hh_lt : h < δ := pow_two_step_lt_c1 hba ((le_max_left _ _).trans hp) hp₀
  have hint_sub : ∀ k < 2 ^ p, IntervalIntegrable g volume
      (Real.dyadicGridPoint a b p k) (Real.dyadicGridPoint a b p (k + 1)) := fun k hk ↦
    (hg.mono (by
      rw [Set.uIcc_of_le (Real.dyadicGridPoint_strictMono hab p (Nat.lt_succ_self k)).le]
      exact Set.Icc_subset_Icc (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).2)).intervalIntegrable
  have hsum_int : ∫ s in a..b, g s = ∑ k ∈ Finset.range (2 ^ p),
      ∫ s in (Real.dyadicGridPoint a b p k)..(Real.dyadicGridPoint a b p (k + 1)), g s := by
    have hs := intervalIntegral.sum_integral_adjacent_intervals (n := 2 ^ p) hint_sub
    rw [Real.dyadicGridPoint_zero, Real.dyadicGridPoint_pow_two] at hs; exact hs.symm
  rw [Real.dist_eq, hsum_int, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (2 ^ p), |h * q p k -
      ∫ s in (Real.dyadicGridPoint a b p k)..(Real.dyadicGridPoint a b p (k + 1)), g s| <
        2 * h * ε₁ := fun k hk ↦ by
    have hk_lt : k < 2 ^ p := Finset.mem_range.1 hk
    let tk := Real.dyadicGridPoint a b p k; let tk1 := Real.dyadicGridPoint a b p (k + 1)
    have htk_sub : tk1 - tk = h := Real.dyadicGridPoint_sub a b p k
    have hdiff_int : |∫ s in tk..tk1, (g tk - g s)| ≤ h * ε₁ := by
      have hle_tk := (Real.dyadicGridPoint_strictMono hab p (Nat.lt_succ_self k)).le
      rw [intervalIntegral.integral_of_le hle_tk, ← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := ε₁)
        (by rw [Real.volume_Ioc, htk_sub]; exact ENNReal.ofReal_lt_top) fun s hs ↦ ?_).trans_eq ?_
      · exact (huc tk (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)) s
          ⟨(Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).1.trans hs.1.le,
            hs.2.trans (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).2⟩
          (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1]), neg_sub]
              linarith [hs.2, htk_sub, hh_lt])).le
      · rw [Real.volume_real_Ioc, htk_sub, max_eq_left hh_pos.le, mul_comm]
    have hsub_int : h * g tk - ∫ s in tk..tk1, g s = ∫ s in tk..tk1, (g tk - g s) := by
      rw [show h * g tk = ∫ _ in tk..tk1, g tk by
        rw [intervalIntegral.integral_const, smul_eq_mul, htk_sub],
        ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k hk_lt)]
    have hq_err := mul_lt_mul_of_pos_left (hp₁ p ((le_max_right _ _).trans hp) k hk_lt) hh_pos
    have htri : |h * q p k - ∫ s in tk..tk1, g s| ≤
        h * |q p k - g tk| + |∫ s in tk..tk1, (g tk - g s)| :=
      calc |h * q p k - ∫ s in tk..tk1, g s|
          = |h * (q p k - g tk) + (h * g tk - ∫ s in tk..tk1, g s)| := by ring_nf
        _ ≤ |h * (q p k - g tk)| + |h * g tk - ∫ s in tk..tk1, g s| := abs_add_le _ _
        _ = h * |q p k - g tk| + |∫ s in tk..tk1, (g tk - g s)| := by
            rw [abs_mul, abs_of_pos hh_pos, hsub_int]
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt
    ((Finset.sum_lt_sum_of_nonempty (by simp) hterm).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  dsimp [h, ε₁]; field_simp [hba.ne', (by positivity : (2 : ℝ) ^ p ≠ 0)]

private lemma integrable_multivariateGaussianPDFReal_zero_2d
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 M) volume := by
  refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 M).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm,
    show (fun x ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal 0 M x‖ₑ) =
      TauCeti.Probability.multivariateGaussianPDF 0 M by
      ext x; rw [TauCeti.Probability.multivariateGaussianPDF_def,
        Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M x)],
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity hM 0]
  exact measure_lt_top _ _

private def pairDiffVec {Ω : Type*} (Y : ℝ → Ω → ℝ) (s h : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Y s ω, h⁻¹ * (Y (s + h) ω - Y s ω)]

private lemma hasGaussianLaw_and_mean_pairDiffVec (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (s h : ℝ) :
    HasGaussianLaw (pairDiffVec Y s h) P ∧
      (∀ i : Fin 2, ∫ ω, pairDiffVec Y s h ω i ∂P = 0) ∧
      ∫ ω, pairDiffVec Y s h ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let I2 : Finset ℝ := {s, s + h}
  let L2 : (I2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun f := WithLp.toLp 2
        ![f ⟨s, by simp [I2]⟩, h⁻¹ * (f ⟨s + h, by simp [I2]⟩ - f ⟨s, by simp [I2]⟩)]
      map_add' _ _ := by ext i; fin_cases i <;> simp [PiLp.add_apply]; ring
      map_smul' _ _ := by ext i; fin_cases i <;> simp [PiLp.smul_apply]; ring }
  have hgW : HasGaussianLaw (pairDiffVec Y s h) P := by
    rw [show pairDiffVec Y s h = L2.toContinuousLinearMap ∘ (fun ω ↦ I2.restrict (Y · ω)) by
      ext ω i; fin_cases i <;> simp [pairDiffVec, L2]]
    exact (hY.hasGaussianLaw I2).map L2.toContinuousLinearMap
  have hm_coord : ∀ i : Fin 2, ∫ ω, pairDiffVec Y s h ω i ∂P = 0 := fun i ↦ by
    fin_cases i
    · exact hmean s
    · change ∫ ω, h⁻¹ * (Y (s + h) ω - Y s ω) ∂P = 0
      rw [integral_const_mul, integral_sub (hY.hasGaussianLaw_eval _).integrable
        (hY.hasGaussianLaw_eval _).integrable, hmean, hmean, sub_self, mul_zero]
  refine ⟨hgW, hm_coord, ?_⟩
  ext i
  exact (ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) hgW.integrable).symm.trans
    (hm_coord i)

private lemma integral_upcross_1d (u : ℝ) {h : ℝ} (hh : 0 < h) (d : ℝ) (g : ℝ → ℝ) :
    (∫ x : ℝ, (if x < u ∧ u < x + h * d then (1 : ℝ) else 0) * g x) =
      if 0 < d then h * d * ∫ v in Set.Ioo (0 : ℝ) 1, g (u - h * d * v) else 0 := by
  by_cases hd : 0 < d
  · rw [ite_eq_left_iff.2 fun hn ↦ absurd hd hn]
    let c : ℝ := -(h * d)
    have hc_ne : c ≠ 0 := neg_ne_zero.2 (mul_pos hh hd).ne'
    let f : ℝ → ℝ := fun x ↦ (if x < u ∧ u < x + h * d then (1 : ℝ) else 0) * g x
    have hcomp := Measure.integral_comp_inv_mul_left (fun v ↦ f (u + v)) c⁻¹
    rw [inv_inv, smul_eq_mul, integral_add_left_eq_self f u] at hcomp
    have hmul : (∫ x : ℝ, f x) = |c| * ∫ v : ℝ, f (u + c * v) := by
      rw [hcomp, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ hc_ne, abs_one, one_mul]
    rw [hmul, show |c| = h * d by rw [abs_neg, abs_of_pos (mul_pos hh hd)],
      ← integral_indicator measurableSet_Ioo]
    congr 1; apply integral_congr_ae; refine Eventually.of_forall fun v ↦ ?_
    have hiff : (u + c * v < u ∧ u < u + c * v + h * d) ↔ v ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [c]; rw [Set.mem_Ioo]; have hhd : 0 < h * d := mul_pos hh hd
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(mul_pos_iff_of_pos_left hhd).1 (by linarith),
        (mul_lt_iff_lt_one_right hhd).1 (by linarith)⟩,
        fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
    by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hv]; dsimp only [f, c]
      rw [ite_eq_left_iff.2 fun hn ↦ absurd (hiff.2 hv) hn, one_mul]; congr 1; ring
    · rw [Set.indicator_of_notMem hv]; dsimp only [f]
      rw [ite_eq_right_iff.2 fun hp ↦ absurd (hiff.1 hp) hv, zero_mul]
  · rw [ite_eq_right_iff.2 fun hp ↦ absurd hp hd]
    have h0 : ∀ x : ℝ, (if x < u ∧ u < x + h * d then (1 : ℝ) else 0) = 0 := fun x ↦
      ite_eq_right_iff.2 fun ⟨hx1, hx2⟩ ↦ by
        linarith [mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.1 hd)]
    simp_rw [h0, zero_mul, integral_zero]

private lemma measure_pair_upcross_eq_upcrossKernel (u : ℝ) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) {s h : ℝ} (hh : 0 < h)
    (hM : (TauCeti.covMatrix (P.map (pairDiffVec Y s h))).PosDef) :
    h⁻¹ * (P {ω | Y s ω < u ∧ u < Y (s + h) ω}).toReal =
      upcrossKernel u (TauCeti.covMatrix (P.map (pairDiffVec Y s h))) h := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let W := pairDiffVec Y s h
  let M := TauCeti.covMatrix (P.map W)
  obtain ⟨hW_gauss, _, hW_mean⟩ := hasGaussianLaw_and_mean_pairDiffVec hY hmean s h
  have hlaw : P.map W = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 M) := by
    have hl := (hasLaw_multivariateGaussian_of_hasGaussianLaw hW_gauss).map_eq
    rwa [hW_mean, TauCeti.Probability.multivariateGaussian_eq_withDensity hM 0] at hl
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {w | w 0 < u ∧ u < w 0 + h * w 1}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet.inter
      (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).add
        (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))).measurableSet
  have hpre : W ⁻¹' A = {ω | Y s ω < u ∧ u < Y (s + h) ω} := by
    ext ω; simp [W, pairDiffVec, A, mul_inv_cancel_left₀ hh.ne']
  have hprob_int : (P {ω | Y s ω < u ∧ u < Y (s + h) ω}).toReal =
      ∫ w : EuclideanSpace ℝ (Fin 2),
        A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M) w := by
    rw [← hpre, ← Measure.map_apply_of_aemeasurable hW_gauss.aemeasurable hA_meas, hlaw,
      withDensity_apply _ hA_meas, ← lintegral_indicator hA_meas,
      show A.indicator (TauCeti.Probability.multivariateGaussianPDF 0 M) = fun w ↦ ENNReal.ofReal
          (A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M) w) by
        ext w; by_cases hw : w ∈ A <;> simp [hw, TauCeti.Probability.multivariateGaussianPDF_def],
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_multivariateGaussianPDFReal_zero_2d hM).indicator hA_meas)
        (Eventually.of_forall fun w ↦ Set.indicator_nonneg
          (fun _ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M _) w),
      ENNReal.toReal_ofReal (integral_nonneg fun w ↦ Set.indicator_nonneg
        (fun _ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M _) w)]
  rw [hprob_int]
  let e2 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.prodComm.trans ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm)).trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp2 : MeasurePreserving e2 volume volume :=
    ((by rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap :
      MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) volume volume).trans
      ((volume_preserving_finTwoArrow ℝ).symm _)).trans (PiLp.volume_preserving_toLp (Fin 2))
  have he2_apply : ∀ (d x : ℝ), e2 (d, x) = WithLp.toLp 2 ![x, d] := fun d x ↦ by
    ext i; fin_cases i <;> rfl
  rw [← hmp2.integral_comp', Measure.volume_eq_prod ℝ ℝ, integral_prod _ (by
    rw [← Measure.volume_eq_prod]
    exact hmp2.integrable_comp_of_integrable
      ((integrable_multivariateGaussianPDFReal_zero_2d hM).indicator hA_meas))]
  let ind1 : ℝ → ℝ → ℝ := fun d x ↦ if x < u ∧ u < x + h * d then 1 else 0
  have hslice : ∀ d : ℝ, (∫ x : ℝ, A.indicator
      (TauCeti.Probability.multivariateGaussianPDFReal 0 M) (e2 (d, x))) =
      if 0 < d then h * d * ∫ v in Set.Ioo (0 : ℝ) 1,
        TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 ![u - h * d * v, d])
      else 0 := fun d ↦ by
    rw [show (fun x : ℝ ↦ A.indicator
        (TauCeti.Probability.multivariateGaussianPDFReal 0 M) (e2 (d, x))) =
        fun x ↦ ind1 d x * TauCeti.Probability.multivariateGaussianPDFReal 0 M
          (WithLp.toLp 2 ![x, d]) by
      ext x; rw [he2_apply]
      by_cases hx : WithLp.toLp 2 ![x, d] ∈ A
      · have hx' : x < u ∧ u < x + h * d := hx
        rw [Set.indicator_of_mem hx]; dsimp only [ind1]
        rw [ite_eq_left_iff.2 fun hn ↦ absurd hx' hn, one_mul]
      · have hnot : ¬ (x < u ∧ u < x + h * d) := hx
        rw [Set.indicator_of_notMem hx]; dsimp only [ind1]
        rw [ite_eq_right_iff.2 fun hp ↦ absurd hp hnot, zero_mul]]
    exact integral_upcross_1d u hh d _
  simp_rw [hslice]
  have hIoi_eq : (∫ d : ℝ,
      if 0 < d then h * d * ∫ v in Set.Ioo (0 : ℝ) 1,
        TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 ![u - h * d * v, d])
      else 0) =
      ∫ d in Set.Ioi (0 : ℝ), h * (d * ∫ v in Set.Ioo (0 : ℝ) 1,
        TauCeti.Probability.multivariateGaussianPDFReal 0 M
          (WithLp.toLp 2 ![u - h * d * v, d])) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
      (f := fun d ↦ if 0 < d then h * d * ∫ v in Set.Ioo (0 : ℝ) 1,
        TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 ![u - h * d * v, d])
      else 0)
      fun d hd ↦ ite_eq_right_iff.2 fun hpos ↦ absurd hpos hd]
    exact setIntegral_congr_fun measurableSet_Ioi fun d (hd : 0 < d) ↦ by
      rw [ite_eq_left_iff.2 fun hn ↦ absurd hd hn, mul_assoc]
  rw [hIoi_eq, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]; rfl

private lemma norm_covMatrix_pairDiffVec_sub_lt {a b : ℝ} (hab : a ≤ b)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Icc a b, ∀ h : ℝ, h ≠ 0 → |h| < δ →
      ‖TauCeti.covMatrix (P.map (pairDiffVec Y s h)) - kacCovPair r s‖ < ε := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hr_symm : ∀ u v, r u v = r v u := fun u v ↦ by simp_rw [hr, mul_comm]
  obtain ⟨δ, hδ_pos, hdq⟩ := exists_uniform_diff_quotients_c2 hab hU hab_U hr_symm hcov_reg ε hε
  refine ⟨δ, hδ_pos, fun s hs h hh_ne hh ↦ ?_⟩
  obtain ⟨hgW, hm_coord, _⟩ := hasGaussianLaw_and_mean_pairDiffVec hY hmean s h
  have hcov_entry : ∀ i j : Fin 2, TauCeti.covMatrix (P.map (pairDiffVec Y s h)) i j =
      ∫ ω, pairDiffVec Y s h ω i * pairDiffVec Y s h ω j ∂P := fun i j ↦ by
    have hm := fun k : Fin 2 ↦ by
      simpa using hgW.memLp_two.continuousLinearMap_comp
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hgW.aemeasurable]
    change cov[fun ω ↦ pairDiffVec Y s h ω i, fun ω ↦ pairDiffVec Y s h ω j; P] = _
    rw [covariance_eq_sub (hm i) (hm j), hm_coord i, hm_coord j, mul_zero, sub_zero]; rfl
  have hint_mul : ∀ u v, Integrable (fun ω ↦ Y u ω * Y v ω) P := fun u v ↦
    (hY.hasGaussianLaw_eval u).memLp_two.integrable_mul (hY.hasGaussianLaw_eval v).memLp_two
  have hdiff_r : ∫ ω, Y s ω * (h⁻¹ * (Y (s + h) ω - Y s ω)) ∂P = h⁻¹ * (r s (s + h) - r s s) := by
    rw [show (fun ω ↦ Y s ω * (h⁻¹ * (Y (s + h) ω - Y s ω))) =
        fun ω ↦ h⁻¹ * (Y s ω * Y (s + h) ω - Y s ω * Y s ω) by ext ω; ring,
      integral_const_mul, integral_sub (hint_mul s (s + h)) (hint_mul s s), ← hr, ← hr]
  have hdiff_2 : ∫ ω, (h⁻¹ * (Y (s + h) ω - Y s ω)) * (h⁻¹ * (Y (s + h) ω - Y s ω)) ∂P =
      (h * h)⁻¹ * (r (s + h) (s + h) - r (s + h) s - r s (s + h) + r s s) := by
    rw [show (fun ω ↦ (h⁻¹ * (Y (s + h) ω - Y s ω)) * (h⁻¹ * (Y (s + h) ω - Y s ω))) =
        fun ω ↦ (h * h)⁻¹ * ((Y (s + h) ω * Y (s + h) ω - Y (s + h) ω * Y s ω) -
          (Y s ω * Y (s + h) ω - Y s ω * Y s ω)) by ext ω; ring,
      integral_const_mul,
      integral_sub (f := fun ω ↦ Y (s + h) ω * Y (s + h) ω - Y (s + h) ω * Y s ω)
        (g := fun ω ↦ Y s ω * Y (s + h) ω - Y s ω * Y s ω)
        ((hint_mul (s + h) (s + h)).sub (hint_mul (s + h) s))
        ((hint_mul s (s + h)).sub (hint_mul s s)),
      integral_sub (hint_mul (s + h) (s + h)) (hint_mul (s + h) s),
      integral_sub (hint_mul s (s + h)) (hint_mul s s), ← hr, ← hr, ← hr, ← hr]; ring
  obtain ⟨_, _, _, hd01, hd11⟩ := hdq s hs s hs h h hh_ne hh_ne hh hh
  rw [← r10_eq_r01_of_symm hr_symm s s] at hd01
  rw [Matrix.norm_lt_iff hε]; intro i j; rw [Matrix.sub_apply, hcov_entry i j, Real.norm_eq_abs]
  fin_cases i <;> fin_cases j <;> simp only [pairDiffVec, PiLp.toLp_apply]
  · change |∫ ω, Y s ω * Y s ω ∂P - r s s| < ε; rw [← hr s s, sub_self, abs_zero]; exact hε
  · change |∫ ω, Y s ω * (h⁻¹ * (Y (s + h) ω - Y s ω)) ∂P - r10 r s s| < ε; rwa [hdiff_r]
  · change |∫ ω, (h⁻¹ * (Y (s + h) ω - Y s ω)) * Y s ω ∂P - r10 r s s| < ε
    rw [show (fun ω ↦ (h⁻¹ * (Y (s + h) ω - Y s ω)) * Y s ω) =
      fun ω ↦ Y s ω * (h⁻¹ * (Y (s + h) ω - Y s ω)) by ext ω; ring, hdiff_r]; exact hd01
  · change |∫ ω, (h⁻¹ * (Y (s + h) ω - Y s ω)) * (h⁻¹ * (Y (s + h) ω - Y s ω)) ∂P - r11 r s s| < ε
    rwa [hdiff_2]

private lemma unif_comp_closed_open_c1 {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) {S V : Set E} (hS : IsClosed S)
    (hV : IsOpen V) {Φ : E → ℝ} (hΦ : ContinuousOn Φ (S ∩ V)) {g₀ : X → E}
    (hg₀ : ContinuousOn g₀ K) (hmaps₀ : ∀ x ∈ K, g₀ x ∈ S ∧ g₀ x ∈ V)
    {g : ℕ → X → E} (hgS : ∀ n, ∀ x ∈ K, g n x ∈ S)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K, dist (g n x) (g₀ x) < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K, g n x ∈ V ∧ |Φ (g n x) - Φ (g₀ x)| < ε := by
  have himg := hK.image_of_continuousOn hg₀
  have hsub_V : g₀ '' K ⊆ V := by rintro _ ⟨x, hx, rfl⟩; exact (hmaps₀ x hx).2
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := himg.exists_cthickening_subset_open hV hsub_V
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 ((himg.cthickening.inter_right
    hS).uniformContinuousOn_of_continuous (hΦ.mono fun _ hy ↦ ⟨hy.2, hr₀_sub hy.1⟩)) ε hε
  obtain ⟨N, hN⟩ := hg (min r₀ δ) (lt_min hr₀_pos hδ_pos)
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  have hd := hN n hn x hx
  have hmem_n : g n x ∈ Metric.cthickening r₀ (g₀ '' K) ∩ S :=
    ⟨Metric.mem_cthickening_of_dist_le (g n x) (g₀ x) r₀ (g₀ '' K) ⟨x, hx, rfl⟩
      (hd.le.trans (min_le_left _ _)), hgS n x hx⟩
  have hmem_0 : g₀ x ∈ Metric.cthickening r₀ (g₀ '' K) ∩ S :=
    ⟨Metric.self_subset_cthickening _ (Set.mem_image_of_mem g₀ hx), (hmaps₀ x hx).1⟩
  exact ⟨hr₀_sub hmem_n.1, by
    simpa [Real.dist_eq] using hδ _ hmem_n _ hmem_0 (hd.trans_le (min_le_right _ _))⟩

private lemma pos_diag_of_det_kacCovPair_pos_c1 {r : ℝ → ℝ → ℝ}
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) {s : ℝ}
    (hdet : 0 < (kacCovPair r s).det) : 0 < r s s :=
  lt_of_le_of_ne (by rw [hr s s]; exact integral_nonneg fun ω ↦ mul_self_nonneg (Y s ω)) fun h0 ↦ by
    rw [det_kacCovPair, ← h0, zero_mul, zero_sub] at hdet; linarith [sq_nonneg (r10 r s s)]

private lemma exists_var_lower_bound_c1 {a b : ℝ} (hab : a ≤ b) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P)
    (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ Var[Y t; P] := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hvar_eq : ∀ t, Var[Y t; P] = r t t := fun t ↦ by
    rw [variance_eq_sub (hY.hasGaussianLaw_eval t).memLp_two, hmean t, zero_pow two_ne_zero,
      sub_zero, hr t t]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ sq (Y t ω))
  obtain ⟨_, _, _, _, hcr, _, _, _⟩ := hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab⟩⟩
    (hcr.comp (continuous_id.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hab_U hs, hab_U hs⟩)
  exact ⟨r t₀ t₀, pos_diag_of_det_kacCovPair_pos_c1 hr (hdet t₀ ht₀),
    fun t ht ↦ by rw [hvar_eq t]; exact hmin ht⟩

private lemma ae_ne_level_left_endpoint_c1 {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P)
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∀ᵐ ω ∂P, Y a ω ≠ u := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hvar_a : 0 < Var[Y a; P] := by
    rw [variance_eq_sub (hY.hasGaussianLaw_eval a).memLp_two, hmean a, zero_pow two_ne_zero,
      sub_zero, show ∫ ω, (Y a ^ 2) ω ∂P = r a a by
        rw [hr a a]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ sq (Y a ω))]
    exact pos_diag_of_det_kacCovPair_pos_c1 hr (hdet a ⟨le_rfl, hab⟩)
  exact (ae_ne_level_countable u (Set.countable_singleton a) (fun _ _ ↦ hY.hasGaussianLaw_eval a)
    (fun _ _ ↦ hvar_a)).mono fun ω hω ↦ hω a rfl

private lemma tendsto_pair_upcross_upcrossingDensity1 {a b u : ℝ} (hab_lt : a < b)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ k < 2 ^ p,
      |((b - a) / (2 ^ p : ℝ))⁻¹ *
          (P {ω | Y (Real.dyadicGridPoint a b p k) ω < u ∧
            u < Y (Real.dyadicGridPoint a b p (k + 1)) ω}).toReal -
        upcrossingDensity1 r u (Real.dyadicGridPoint a b p k)| < ε := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hab := hab_lt.le
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s s :=
    fun s hs ↦ pos_diag_of_det_kacCovPair_pos_c1 hr (hdet s hs)
  let E_param := Matrix (Fin 2) (Fin 2) ℝ × ℝ
  let S_closed : Set E_param := {e | e.1.IsHermitian}
  let V_open : Set E_param := {e | ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ e.1 *ᵥ x)}
  have hS_closed : IsClosed S_closed :=
    isClosed_eq continuous_fst.matrix_conjTranspose continuous_fst
  have hV_open : IsOpen V_open :=
    (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin 2) (𝕜 := ℝ)).preimage continuous_fst
  have hΦ_cont : ContinuousOn (fun e : E_param ↦ upcrossKernel u e.1 e.2) (S_closed ∩ V_open) :=
    fun e ⟨hH, hV⟩ ↦ (continuousAt_upcrossKernel u
      (Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ hV x hx)).continuousWithinAt
  let step : ℕ → ℝ := fun p ↦ (b - a) / (2 ^ p : ℝ)
  let g₀ : ℝ → E_param := fun s ↦ (kacCovPair r s, 0)
  let g_seq : ℕ → ℝ → E_param := fun p s ↦
    (TauCeti.covMatrix (P.map (pairDiffVec Y s (step p))), step p)
  have hgS : ∀ p, ∀ s ∈ Set.Icc a b, g_seq p s ∈ S_closed := fun p s _ ↦ by
    have : IsGaussian (P.map (pairDiffVec Y s (step p))) :=
      (hasGaussianLaw_and_mean_pairDiffVec hY hmean s (step p)).1.isGaussian_map
    exact (TauCeti.posSemidef_covMatrix _ IsGaussian.memLp_two_id).isHermitian
  have hg_unif : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ s ∈ Set.Icc a b, dist (g_seq p s) (g₀ s) < ε := by
    intro ε hε
    obtain ⟨δ_dq, hδ_dq_pos, hdq⟩ :=
      norm_covMatrix_pairDiffVec_sub_lt hab hY hmean hr hU hab_U hcov_reg hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (lt_min hδ_dq_pos hε) (sub_pos.2 hab_lt))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun p hp s hs ↦ ?_⟩
    have hh_pos : 0 < step p := div_pos (sub_pos.2 hab_lt) (by positivity)
    have hh_lt : step p < min δ_dq ε := pow_two_step_lt_c1 (sub_pos.2 hab_lt) hp hN
    have hm_err := hdq s hs (step p) hh_pos.ne'
      (by rw [abs_of_pos hh_pos]; exact hh_lt.trans_le (min_le_left _ _))
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [g_seq, g₀, dist_eq_norm] using hm_err,
      by simpa [g_seq, g₀, Real.dist_eq, abs_of_pos hh_pos] using
        hh_lt.trans_le (min_le_right _ _)⟩
  intro ε hε
  obtain ⟨p₁, hp₁⟩ := unif_comp_closed_open_c1 isCompact_Icc hS_closed hV_open hΦ_cont
    (((continuousOn_kacCovPair hU hr_symm hcov_reg).mono hab_U).prodMk continuousOn_const)
    (fun s hs ↦ ⟨(posDef_kacCovPair_of_pos (hr_pos s hs) (hdet s hs)).isHermitian,
      fun v hv ↦ (posDef_kacCovPair_of_pos (hr_pos s hs) (hdet s hs)).re_dotProduct_pos hv⟩)
    hgS hg_unif ε hε
  refine ⟨p₁, fun p hp k hk_lt ↦ ?_⟩
  let s := Real.dyadicGridPoint a b p k
  have hs_icc : s ∈ Set.Icc a b := Real.dyadicGridPoint_mem_Icc hab p (by omega)
  obtain ⟨hV_mem, herr⟩ := hp₁ p hp s hs_icc
  have hM_pos : (TauCeti.covMatrix (P.map (pairDiffVec Y s (step p)))).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos (hgS p s hs_icc) fun v hv ↦ hV_mem v hv
  rw [show Real.dyadicGridPoint a b p (k + 1) = s + step p by
      linarith [Real.dyadicGridPoint_sub a b p k],
    measure_pair_upcross_eq_upcrossKernel u hY hmean
      (div_pos (sub_pos.2 hab_lt) (by positivity)) hM_pos, ← upcrossKernel_zero_eq u]
  exact herr

/-- **Arbitrary-level upcrossing 1D Kac–Rice Tonelli identity under `C¹` sample paths**:
for a centered `C¹` Gaussian process `Y` on an open neighborhood `U ⊇ [a, b]` (`a ≤ b`) with `C²`
covariance `r` on `U ×ˢ U` and `0 < det (kacCovPair r s)` on `[a, b]`, the `ℝ≥0∞` expectation of
the strict upcrossing count of level `u` on `[a, b]` equals
`ENNReal.ofReal (∫ s in a..b, upcrossingDensity1 r u s)`. -/
theorem lintegral_ncard_upcrossing_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∫⁻ ω, (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ≥0∞) ∂P =
      ENNReal.ofReal (∫ s in a..b, upcrossingDensity1 r u s) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s s :=
    fun s hs ↦ pos_diag_of_det_kacCovPair_pos_c1 hr (hdet s hs)
  have hgauss : ∀ t ∈ Set.Icc a b, HasGaussianLaw (Y t) P := fun t _ ↦ hY.hasGaussianLaw_eval t
  have hvar := exists_var_lower_bound_c1 hab hY hmean hr hU hab_U hcov_reg hdet
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp only [intervalIntegral.integral_same, ENNReal.ofReal_zero]
    have hae := ae_no_tangential_and_ne_level_countable_Icc le_rfl u hU hab_U hpath hgauss hvar
      (Set.countable_singleton a) (by simp)
    rw [lintegral_congr_ae (hae.mono fun ω hω ↦ by
      rw [show {t ∈ Set.Icc a a | Y t ω = u ∧ 0 < deriv (Y · ω) t} = ∅ from
        Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ hω.2 t (by simpa using ht.1) ht.2.1,
        Set.ncard_empty, Nat.cast_zero]), lintegral_zero]
  have hcont_d1 := continuousOn_upcrossingDensity1 (u := u) hU hab_U hr_symm hcov_reg hr_pos hdet
  let D : Set ℝ := ⋃ p : ℕ, (fun k ↦ Real.dyadicGridPoint a b p k) '' {k | k ≤ 2 ^ p}
  have hD_cnt : D.Countable :=
    Set.countable_iUnion fun p ↦ ((Set.finite_le_nat (2 ^ p)).countable).image _
  have hD_sub : D ⊆ Set.Icc a b := Set.iUnion_subset fun p ↦ by
    rintro _ ⟨k, hk, rfl⟩; exact Real.dyadicGridPoint_mem_Icc hab p hk
  have hae := ae_no_tangential_and_ne_level_countable_Icc hab u hU hab_U hpath hgauss hvar
    hD_cnt hD_sub
  let S_nat : ℕ → Ω → ℝ≥0∞ := fun p ω ↦ (Real.dyadicUpcrossings a b p u (Y · ω) : ℝ≥0∞)
  have hS_tend : ∀ᵐ ω ∂P, Tendsto (fun p ↦ S_nat p ω) atTop
      (𝓝 (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ≥0∞)) :=
    hae.mono fun ω ⟨hndz, hgrid⟩ ↦ by
      obtain ⟨p₀, hp₀⟩ := Real.eventually_dyadicUpcrossings_eq_ncard hab_lt
        ((hpath ω).continuousOn.mono hab_U) hndz
        fun p k hk ↦ hgrid _ (Set.mem_iUnion.2 ⟨p, k, hk, rfl⟩)
      exact tendsto_const_nhds.congr'
        (eventually_atTop.2 ⟨p₀, fun p hp ↦ by simp only [S_nat, hp₀ p hp]⟩)
  have hmct := lintegral_tendsto_of_tendsto_of_monotone
    (fun p ↦ (by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ≥0∞)).comp_aemeasurable
      (aemeasurable_dyadicUpcrossings a b p u fun k _ ↦ hY.aemeasurable _))
    (hae.mono fun ω ⟨_, hgrid⟩ ↦ monotone_nat_of_le_succ fun p ↦ Nat.cast_le.2
      (Real.dyadicUpcrossings_mono a b u (Y · ω)
        (fun q k hk ↦ hgrid _ (Set.mem_iUnion.2 ⟨q, k, hk, rfl⟩)) (Nat.le_succ p)))
    hS_tend
  let step : ℕ → ℝ := fun p ↦ (b - a) / (2 ^ p : ℝ)
  have hlint_eq : ∀ p, ∫⁻ ω, S_nat p ω ∂P = ENNReal.ofReal (∑ k ∈ Finset.range (2 ^ p), step p *
      ((step p)⁻¹ * (P {ω | Y (Real.dyadicGridPoint a b p k) ω < u ∧
        u < Y (Real.dyadicGridPoint a b p (k + 1)) ω}).toReal)) := fun p ↦ by
    have hstep_pos : 0 < step p := div_pos (sub_pos.2 hab_lt) (by positivity)
    let E : ℕ → Set Ω := fun k ↦
      {ω | Y (Real.dyadicGridPoint a b p k) ω < u ∧ u < Y (Real.dyadicGridPoint a b p (k + 1)) ω}
    have hE_null : ∀ k, NullMeasurableSet (E k) P := fun k ↦
      ((hY.aemeasurable _).nullMeasurable measurableSet_Iio).inter
        ((hY.aemeasurable _).nullMeasurable measurableSet_Ioi)
    simp_rw [show ∀ ω, S_nat p ω = ∑ k ∈ Finset.range (2 ^ p),
        (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω from fun ω ↦ by
      simp only [S_nat, Real.dyadicUpcrossings_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : ω ∈ E k
      · rw [Set.indicator_of_mem hk]; simp [show Y _ ω < u ∧ u < Y _ ω from hk]
      · rw [Set.indicator_of_notMem hk]; simp [show ¬ (Y _ ω < u ∧ u < Y _ ω) from hk]]
    rw [lintegral_finsetSum' _ fun k _ ↦ aemeasurable_const.indicator₀ (hE_null k),
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg hstep_pos.le (mul_nonneg (inv_nonneg.2 hstep_pos.le) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lintegral_indicator₀ (hE_null k), setLIntegral_one]
    change P (E k) = ENNReal.ofReal (step p * ((step p)⁻¹ * (P (E k)).toReal))
    rw [← mul_assoc, mul_inv_cancel₀ hstep_pos.ne', one_mul,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact tendsto_nhds_unique hmct
    (((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_dyadic_riemann_sum_1d_c1 hab_lt hcont_d1
        (tendsto_pair_upcross_upcrossingDensity1 hab_lt hY hmean hr hU hab_U hcov_reg
          hdet))).congr fun p ↦ (hlint_eq p).symm)

private lemma integrable_and_integral_of_lintegral_nat {N : Ω → ℕ} {rhs : ℝ}
    (hmeas : AEMeasurable N P) (hrhs : 0 ≤ rhs)
    (hlint : ∫⁻ ω, (N ω : ℝ≥0∞) ∂P = ENNReal.ofReal rhs) :
    Integrable (fun ω ↦ (N ω : ℝ)) P ∧ ∫ ω, (N ω : ℝ) ∂P = rhs := by
  have hint : Integrable (fun ω ↦ (N ω : ℝ)) P := ⟨((by fun_prop :
    Measurable fun n : ℕ ↦ (n : ℝ)).comp_aemeasurable hmeas).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]
      simp_rw [show ∀ ω, ‖(N ω : ℝ)‖ₑ = (N ω : ℝ≥0∞) from fun _ ↦ by simp]
      rw [hlint]; exact ENNReal.ofReal_lt_top⟩
  have hcongr := congrArg ENNReal.toReal (show ENNReal.ofReal (∫ ω, (N ω : ℝ) ∂P) =
      ENNReal.ofReal rhs by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
      ← hlint]; exact lintegral_congr fun _ ↦ ENNReal.ofReal_natCast _)
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    ENNReal.toReal_ofReal hrhs] at hcongr
  exact ⟨hint, hcongr⟩

/-- **Arbitrary-level upcrossing integrability**: under `C¹` sample paths and `C²` covariance,
`ω ↦ (Set.ncard {t ∈ [a, b] | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ)` is `P`-integrable. -/
theorem integrable_ncard_upcrossing_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    Integrable
      (fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ)) P :=
  (integrable_and_integral_of_lintegral_nat
    (aemeasurable_ncard_upcrossing_Icc hab u hU hab_U hpath (fun t _ ↦ hY.hasGaussianLaw_eval t)
      (exists_var_lower_bound_c1 hab hY hmean hr hU hab_U hcov_reg hdet))
    (intervalIntegral.integral_nonneg hab fun s _ ↦ upcrossingDensity1_nonneg r u s)
    (lintegral_ncard_upcrossing_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet)).1

/-- **Arbitrary-level upcrossing 1D Kac–Rice theorem on `[a, b]`**:
`∫ ω, (Set.ncard {t ∈ [a, b] | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ) ∂P =
  ∫ s in a..b, upcrossingDensity1 r u s`. -/
theorem integral_ncard_upcrossing_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∫ ω, (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ) ∂P =
      ∫ s in a..b, upcrossingDensity1 r u s :=
  (integrable_and_integral_of_lintegral_nat
    (aemeasurable_ncard_upcrossing_Icc hab u hU hab_U hpath (fun t _ ↦ hY.hasGaussianLaw_eval t)
      (exists_var_lower_bound_c1 hab hY hmean hr hU hab_U hcov_reg hdet))
    (intervalIntegral.integral_nonneg hab fun s _ ↦ upcrossingDensity1_nonneg r u s)
    (lintegral_ncard_upcrossing_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet)).2

/-- **Arbitrary-level upcrossing 1D Kac–Rice theorem on `(a, b]`**: since `P {ω | Y a ω = u} = 0`,
the half-open count on `(a, b]` has the same expectation as on `[a, b]`. -/
theorem integral_ncard_upcrossing_Ioc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ) ∂P =
      ∫ s in a..b, upcrossingDensity1 r u s := by
  rw [integral_congr_ae ((ae_ne_level_left_endpoint_c1 hab u hY hmean hr hdet).mono
    fun ω hω ↦ by rw [Real.ncard_upcrossing_Ioc_eq_Icc hω])]
  exact integral_ncard_upcrossing_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet

/-- **Arbitrary-level downcrossing 1D Kac–Rice Tonelli identity**: derived by sign-reversal symmetry
`Y ↦ -Y`, `u ↦ -u`. -/
theorem lintegral_ncard_downcrossing_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∫⁻ ω, (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ deriv (Y · ω) t < 0} : ℝ≥0∞) ∂P =
      ENNReal.ofReal (∫ s in a..b, downcrossingDensity1 r u s) := by
  let Z : ℝ → Ω → ℝ := fun t ω ↦ -Y t ω
  have hZ : IsGaussianProcess Z P := ⟨fun I ↦ by
    let L : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun x t := -x t, map_add' _ _ := by ext t; simp; ring
        map_smul' _ _ := by ext t; simp }
    exact (hY.hasGaussianLaw I).map L.toContinuousLinearMap⟩
  have hmain := lintegral_ncard_upcrossing_Icc_eq hab (-u) hZ
    (fun t ↦ by simp [Z, integral_neg, hmean t]) (fun s t ↦ by simp [Z, hr s t]) hU hab_U
    (fun ω ↦ (hpath ω).neg) hcov_reg hdet
  simp_rw [show ∀ ω, {t ∈ Set.Icc a b | Z t ω = -u ∧ 0 < deriv (Z · ω) t} =
    {t ∈ Set.Icc a b | Y t ω = u ∧ deriv (Y · ω) t < 0} from fun ω ↦ by
      ext t; simp [Z, deriv.fun_neg]] at hmain
  rw [hmain]; congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦
    downcrossingDensity1_eq_upcrossingDensity1_neg.symm

/-- **Arbitrary-level downcrossing integrability**. -/
theorem integrable_ncard_downcrossing_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    Integrable
      (fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ deriv (Y · ω) t < 0} : ℝ)) P :=
  (integrable_and_integral_of_lintegral_nat
    (aemeasurable_ncard_downcrossing_Icc hab u hU hab_U hpath (fun t _ ↦ hY.hasGaussianLaw_eval t)
      (exists_var_lower_bound_c1 hab hY hmean hr hU hab_U hcov_reg hdet))
    (intervalIntegral.integral_nonneg hab fun s _ ↦ downcrossingDensity1_nonneg r u s)
    (lintegral_ncard_downcrossing_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet)).1

/-- **Arbitrary-level downcrossing 1D Kac–Rice theorem on `[a, b]`**. -/
theorem integral_ncard_downcrossing_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∫ ω, (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ deriv (Y · ω) t < 0} : ℝ) ∂P =
      ∫ s in a..b, downcrossingDensity1 r u s :=
  (integrable_and_integral_of_lintegral_nat
    (aemeasurable_ncard_downcrossing_Icc hab u hU hab_U hpath (fun t _ ↦ hY.hasGaussianLaw_eval t)
      (exists_var_lower_bound_c1 hab hY hmean hr hU hab_U hcov_reg hdet))
    (intervalIntegral.integral_nonneg hab fun s _ ↦ downcrossingDensity1_nonneg r u s)
    (lintegral_ncard_downcrossing_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet)).2

/-- **Arbitrary-level downcrossing 1D Kac–Rice theorem on `(a, b]`**. -/
theorem integral_ncard_downcrossing_Ioc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc a b | Y t ω = u ∧ deriv (Y · ω) t < 0} : ℝ) ∂P =
      ∫ s in a..b, downcrossingDensity1 r u s := by
  rw [integral_congr_ae ((ae_ne_level_left_endpoint_c1 hab u hY hmean hr hdet).mono
    fun ω hω ↦ by rw [Real.ncard_downcrossing_Ioc_eq_Icc hω])]
  exact integral_ncard_downcrossing_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet

/-- **Arbitrary-level total crossing 1D Kac–Rice Tonelli identity**. -/
theorem lintegral_ncard_levelSet_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∫⁻ ω, (Set.ncard {t ∈ Set.Icc a b | Y t ω = u} : ℝ≥0∞) ∂P =
      ENNReal.ofReal (∫ s in a..b, levelCrossingDensity1 r u s) := by
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s s :=
    fun s hs ↦ pos_diag_of_det_kacCovPair_pos_c1 hr (hdet s hs)
  have hvar := exists_var_lower_bound_c1 hab hY hmean hr hU hab_U hcov_reg hdet
  have hae := ae_no_tangential_crossing_Icc hab u hU hab_U hpath
    (fun t _ ↦ hY.hasGaussianLaw_eval t) hvar
  have hmeas_up : AEMeasurable
      (fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ≥0∞)) P :=
    (by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ≥0∞)).comp_aemeasurable
      (aemeasurable_ncard_upcrossing_Icc hab u hU hab_U hpath
        (fun t _ ↦ hY.hasGaussianLaw_eval t) hvar)
  rw [lintegral_congr_ae (hae.mono fun ω hω ↦ by
        rw [Real.ncard_levelSet_eq_upcrossing_add_downcrossing
          ((hpath ω).continuousOn.mono hab_U) hω, Nat.cast_add]),
    lintegral_add_left' hmeas_up,
    lintegral_ncard_upcrossing_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet,
    lintegral_ncard_downcrossing_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet,
    ← ENNReal.ofReal_add
      (intervalIntegral.integral_nonneg hab fun s _ ↦ upcrossingDensity1_nonneg r u s)
      (intervalIntegral.integral_nonneg hab fun s _ ↦ downcrossingDensity1_nonneg r u s),
    ← intervalIntegral.integral_add
      ((continuousOn_upcrossingDensity1 (u := u) hU hab_U hr_symm hcov_reg hr_pos hdet).mono
        (by rw [Set.uIcc_of_le hab])).intervalIntegrable
      ((continuousOn_downcrossingDensity1 (u := u) hU hab_U hr_symm hcov_reg hr_pos hdet).mono
        (by rw [Set.uIcc_of_le hab])).intervalIntegrable]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hab] at hs
  exact (levelCrossingDensity1_eq_add (posDef_kacCovPair_of_pos (hr_pos s hs) (hdet s hs))).symm

/-- **Arbitrary-level total crossing integrability**. -/
theorem integrable_ncard_levelSet_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    Integrable (fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = u} : ℝ)) P :=
  (integrable_and_integral_of_lintegral_nat
    (aemeasurable_ncard_levelSet_Icc hab u hU hab_U hpath (fun t _ ↦ hY.hasGaussianLaw_eval t)
      (exists_var_lower_bound_c1 hab hY hmean hr hU hab_U hcov_reg hdet))
    (intervalIntegral.integral_nonneg hab fun s _ ↦ levelCrossingDensity1_nonneg r u s)
    (lintegral_ncard_levelSet_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet)).1

/-- **Arbitrary-level total crossing 1D Kac–Rice theorem on `[a, b]`**. -/
theorem integral_ncard_levelSet_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∫ ω, (Set.ncard {t ∈ Set.Icc a b | Y t ω = u} : ℝ) ∂P =
      ∫ s in a..b, levelCrossingDensity1 r u s :=
  (integrable_and_integral_of_lintegral_nat
    (aemeasurable_ncard_levelSet_Icc hab u hU hab_U hpath (fun t _ ↦ hY.hasGaussianLaw_eval t)
      (exists_var_lower_bound_c1 hab hY hmean hr hU hab_U hcov_reg hdet))
    (intervalIntegral.integral_nonneg hab fun s _ ↦ levelCrossingDensity1_nonneg r u s)
    (lintegral_ncard_levelSet_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet)).2

/-- **Arbitrary-level total crossing 1D Kac–Rice theorem on `(a, b]`**. -/
theorem integral_ncard_levelSet_Ioc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc a b | Y t ω = u} : ℝ) ∂P =
      ∫ s in a..b, levelCrossingDensity1 r u s := by
  rw [integral_congr_ae ((ae_ne_level_left_endpoint_c1 hab u hY hmean hr hdet).mono
    fun ω hω ↦ by rw [Real.ncard_levelSet_Ioc_eq_Icc hω])]
  exact integral_ncard_levelSet_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet

end LevelFirstMoment

/-! ### Non-Vacuity Witness at Nonzero Level -/

/-- Concrete non-vacuity witness for `integral_ncard_upcrossing_Icc_eq` and
`integral_ncard_upcrossing_Ioc_eq` at nonzero level `u = 1` on `[0, 2π]`. -/
theorem exists_integral_ncard_upcrossing_cos_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (Y : ℝ → Ω → ℝ)
      (r : ℝ → ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsGaussianProcess Y P ∧ (∀ t, ∫ ω, Y t ω ∂P = 0) ∧
        (∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < (kacCovPair r s).det) ∧
        (∫ s in (0 : ℝ)..(2 * Real.pi), upcrossingDensity1 r 1 s) = Real.exp (-1 / 2) ∧
        (∫ ω, (Set.ncard {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
            Y t ω = 1 ∧ 0 < deriv (Y · ω) t} : ℝ) ∂P) = Real.exp (-1 / 2) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
  let Y : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t ω ↦ ⟪φ t, ω⟫
  let r : ℝ → ℝ → ℝ := fun s t ↦ Real.cos (s - t)
  obtain ⟨hgp, hmean, hinner⟩ := isGaussianProcess_inner_stdGaussian φ
  have hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) :=
    fun s t ↦ by
      rw [← hinner s t]; simp [φ, PiLp.inner_apply, Fin.sum_univ_two, r, Real.cos_sub, mul_comm]
  have hr10_s : ∀ s, r10 r s s = 0 := fun s ↦ by
    have hd : HasDerivAt (fun u ↦ Real.cos (u - s)) (-Real.sin (s - s)) s := by
      simpa using ((hasDerivAt_id s).sub_const s).cos
    rw [r10_def]; change deriv (fun u ↦ Real.cos (u - s)) s = 0
    rw [hd.deriv, sub_self, Real.sin_zero, neg_zero]
  have hr11_s : ∀ s, r11 r s s = 1 := fun s ↦ by
    have hd01 : ∀ u, deriv (fun v ↦ Real.cos (u - v)) s = Real.sin (u - s) := fun u ↦ by
      simpa using (((hasDerivAt_const s u).sub (hasDerivAt_id s)).cos).deriv
    rw [r11_def]; change deriv (fun u ↦ deriv (fun v ↦ Real.cos (u - v)) s) s = 1
    simp_rw [hd01]
    have hd2 : HasDerivAt (fun u ↦ Real.sin (u - s)) (Real.cos (s - s)) s := by
      simpa using ((hasDerivAt_id s).sub_const s).sin
    rw [hd2.deriv, sub_self, Real.cos_zero]
  have hdet : ∀ s, (kacCovPair r s).det = 1 := fun s ↦ by
    rw [det_kacCovPair, hr10_s, hr11_s]; simp [r]
  have hd_val : ∀ s, upcrossingDensity1 r 1 s = (2 * Real.pi)⁻¹ * Real.exp (-1 / 2) := fun s ↦ by
    have hrs : r s s = 1 := by simp [r]
    rw [upcrossingDensity1_eq_of_r10_eq_zero (hr10_s s) (by simp [hrs]) (by simp [hr11_s]),
      hrs, hr11_s]; norm_num
  have hint_d : (∫ s in (0 : ℝ)..(2 * Real.pi), upcrossingDensity1 r 1 s) = Real.exp (-1 / 2) := by
    simp_rw [hd_val]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
  have hpath : ∀ ω : EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 (Y · ω) Set.univ := fun ω ↦ by
    rw [show (Y · ω) = fun t ↦ ω.ofLp 0 * Real.cos t + ω.ofLp 1 * Real.sin t by
      ext t; simp [Y, φ, PiLp.inner_apply, Fin.sum_univ_two]]
    exact ContDiff.contDiffOn (by fun_prop)
  have hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (Set.univ ×ˢ Set.univ) := by
    rw [show Function.uncurry r = fun p : ℝ × ℝ ↦ Real.cos (p.1 - p.2) by ext ⟨s, t⟩; rfl]
    exact ContDiff.contDiffOn (by fun_prop)
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance,
    stdGaussian (EuclideanSpace ℝ (Fin 2)), Y, r, inferInstance, hgp, hmean, hr,
    fun s _ ↦ by rw [hdet]; exact one_pos, hint_d, ?_⟩
  rw [integral_ncard_upcrossing_Icc_eq (by positivity : (0 : ℝ) ≤ 2 * Real.pi) 1 hgp hmean hr
    isOpen_univ (Set.subset_univ _) hpath hcov_reg (fun s _ ↦ by rw [hdet]; exact one_pos),
    hint_d]
end ProbabilityTheory
end
