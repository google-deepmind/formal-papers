module

public import PaperLib.Probability.KacRiceOneDim.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.LowDimension
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# One-Dimensional Kac–Rice First-Moment Density and Expectation Formula

standard Lean axioms Layer 3 formalization of the canonical one-dimensional first-moment
Kac–Rice jet density,
Sheppard's orthant sign-change formula, and the first-moment 1D Kac–Rice theorem for centered
Gaussian processes on compact intervals:
1. **1-jet covariance and first-moment Kac–Rice density**: partial derivatives `r10`, `r01`, `r11`,
   the `2 × 2` 1-jet covariance matrix `kacCovPair`, conditional variance `kacCondVar`, and the
   canonical 1D first-moment Kac–Rice density `kacRiceDensity1`, together with `kacRiceDensity1_eq`.
2. **Sheppard's formula and the first-moment Kac–Rice theorem**: exact orthant sign-change
   probability `P {ω | X ω * Z ω < 0} = arccos ρ / π` (`measure_mul_lt_zero_of_hasGaussianLaw`),
   the Tonelli expectation identity (`lintegral_ncard_zeroSet_Icc_eq`), `L¹` integrability
   (`integrable_ncard_zeroSet_Icc`), the Bochner expectation formula
   (`integral_ncard_zeroSet_Icc_eq`), and the stationary cosine witness
   (`exists_integral_ncard_zeroSet_cos_witness`).

## Main declarations

- `ProbabilityTheory`: `r10`, `r01`, `r11`, `kacCovPair`, `kacCondVar`, `kacRiceDensity1`,
  `kacRiceDensity1_eq`, `measure_mul_lt_zero_of_hasGaussianLaw`,
  `hasDerivAt_and_continuousOn_r10_r01_r11`, `exists_uniform_diff_quotients_c2`,
  `continuousOn_kacRiceDensity1`, `ae_no_double_zero_and_ne_zero_countable_Icc`,
  `aemeasurable_dyadicSignChanges`, `aemeasurable_ncard_zeroSet_Icc`,
  `lintegral_ncard_zeroSet_Icc_eq`, `integrable_ncard_zeroSet_Icc`,
  `integral_ncard_zeroSet_Icc_eq`, `isGaussianProcess_inner_stdGaussian`,
  `exists_integral_ncard_zeroSet_cos_witness`

## References

* Louis Gass, *Variance of the number of zeros of dependent Gaussian trigonometric polynomials*,
  arXiv:2103.08002 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### Covariance Kernel Partial Derivatives, 1-Jet Matrix, and First-Moment Density -/

section JetDefinitions

variable (r : ℝ → ℝ → ℝ) (s t : ℝ)

/-- First partial derivative `∂₁ r(s, t)` of a covariance kernel `r` at `(s, t)`. -/
def r10 : ℝ := deriv (fun u ↦ r u t) s

/-- Second partial derivative `∂₂ r(s, t)` of a covariance kernel `r` at `(s, t)`. -/
def r01 : ℝ := deriv (fun v ↦ r s v) t

/-- Mixed second partial derivative `∂₁ ∂₂ r(s, t)` of a covariance kernel `r` at `(s, t)`. -/
def r11 : ℝ := deriv (fun u ↦ deriv (fun v ↦ r u v) t) s

/-- Unfolding equation for `r10`. -/
theorem r10_def : r10 r s t = deriv (fun u ↦ r u t) s := rfl

/-- Unfolding equation for `r01`. -/
theorem r01_def : r01 r s t = deriv (fun v ↦ r s v) t := rfl

/-- Unfolding equation for `r11`. -/
theorem r11_def : r11 r s t = deriv (fun u ↦ deriv (fun v ↦ r u v) t) s := rfl

/-- For a symmetric kernel `r`, `r10 r s t = r01 r t s`. -/
theorem r10_eq_r01_of_symm {r : ℝ → ℝ → ℝ} (hr : ∀ u v, r u v = r v u) (s t : ℝ) :
    r10 r s t = r01 r t s := by simp only [r10_def, r01_def, hr _ t]

/-- The `2 × 2` covariance matrix `Ω(s)` of the 1-jet `(Y(s), Y'(s))`. -/
def kacCovPair : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => r s s | 0, 1 => r10 r s s | 1, 0 => r10 r s s | 1, 1 => r11 r s s

/-- Unfolding equation for `kacCovPair`. -/
theorem kacCovPair_def :
    kacCovPair r s = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => r s s | 0, 1 => r10 r s s | 1, 0 => r10 r s s | 1, 1 => r11 r s s := rfl

@[simp, grind =] theorem kacCovPair_zero_zero : kacCovPair r s 0 0 = r s s := rfl

@[simp, grind =] theorem kacCovPair_zero_one : kacCovPair r s 0 1 = r10 r s s := rfl

@[simp, grind =] theorem kacCovPair_one_zero : kacCovPair r s 1 0 = r10 r s s := rfl

@[simp, grind =] theorem kacCovPair_one_one : kacCovPair r s 1 1 = r11 r s s := rfl

/-- Symmetry of `kacCovPair`. -/
@[simp, grind =] theorem kacCovPair_transpose : (kacCovPair r s)ᵀ = kacCovPair r s := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit `2 × 2` determinant of `kacCovPair`. -/
theorem det_kacCovPair : (kacCovPair r s).det = r s s * r11 r s s - r10 r s s ^ 2 := by
  rw [Matrix.det_fin_two]; simp [sq]

/-- Scalar Schur complement `ω(s) = r₁₁(s, s) - r₁₀(s, s)² / r(s, s)`. -/
def kacCondVar : ℝ := r11 r s s - r10 r s s ^ 2 / r s s

/-- Unfolding equation for `kacCondVar`. -/
theorem kacCondVar_def : kacCondVar r s = r11 r s s - r10 r s s ^ 2 / r s s := rfl

/-- Expression of `kacCondVar` as `det Ω(s) / r(s, s)` when `r(s, s) ≠ 0`. -/
theorem kacCondVar_eq_det_div {r : ℝ → ℝ → ℝ} {s : ℝ} (hr : r s s ≠ 0) :
    kacCondVar r s = (kacCovPair r s).det / r s s := by
  rw [kacCondVar_def, det_kacCovPair]; field_simp

/-- Strict positivity of `kacCondVar` when `0 < r(s, s)` and `0 < det Ω(s)`. -/
theorem kacCondVar_pos {r : ℝ → ℝ → ℝ} {s : ℝ} (hr : 0 < r s s)
    (hdet : 0 < (kacCovPair r s).det) : 0 < kacCondVar r s := by
  rw [kacCondVar_eq_det_div hr.ne']; exact div_pos hdet hr

/-- Canonical 1D first-moment Kac–Rice density
`ρ₁(s) = (2π √(det Ω(s)))⁻¹ ∫ |y| exp(-y² / (2 ω(s))) dy`. -/
def kacRiceDensity1 : ℝ :=
  (2 * Real.pi * √((kacCovPair r s).det))⁻¹ *
    ∫ y : ℝ, |y| * Real.exp (-(y ^ 2) / (2 * kacCondVar r s))

/-- Unfolding equation for `kacRiceDensity1`. -/
theorem kacRiceDensity1_def :
    kacRiceDensity1 r s = (2 * Real.pi * √((kacCovPair r s).det))⁻¹ *
      ∫ y : ℝ, |y| * Real.exp (-(y ^ 2) / (2 * kacCondVar r s)) := rfl

/-- Nonnegativity of `kacRiceDensity1` for every kernel `r` and point `s`. -/
theorem kacRiceDensity1_nonneg : 0 ≤ kacRiceDensity1 r s := by
  rw [kacRiceDensity1_def]
  exact mul_nonneg (inv_nonneg.2 (by positivity))
    (integral_nonneg fun y ↦ mul_nonneg (abs_nonneg y) (Real.exp_nonneg _))

/-- Explicit closed form `kacRiceDensity1 r s = √(det Ω(s)) / (π * r(s, s))` when `0 < r(s, s)`
and `0 < det Ω(s)`. -/
theorem kacRiceDensity1_eq {r : ℝ → ℝ → ℝ} {s : ℝ} (hr : 0 < r s s)
    (hdet : 0 < (kacCovPair r s).det) :
    kacRiceDensity1 r s = √((kacCovPair r s).det) / (Real.pi * r s s) := by
  have hω : 0 < kacCondVar r s := kacCondVar_pos hr hdet
  let v : ℝ≥0 := (kacCondVar r s).toNNReal
  have hv_coe : (v : ℝ) = kacCondVar r s := Real.coe_toNNReal _ hω.le
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, NNReal.coe_zero] at hv_coe; linarith
  have habs := TauCeti.Probability.integral_abs_gaussianReal v
  rw [integral_gaussianReal_eq_integral_smul hv_ne] at habs
  have hint : (∫ y : ℝ, |y| * Real.exp (-(y ^ 2) / (2 * kacCondVar r s))) =
      2 * kacCondVar r s := by
    have hpdf : (fun y : ℝ ↦ gaussianPDFReal 0 v y • |y|) = fun y : ℝ ↦
        (√(2 * Real.pi * kacCondVar r s))⁻¹ *
          (|y| * Real.exp (-(y ^ 2) / (2 * kacCondVar r s))) :=
      funext fun y ↦ by simp only [gaussianPDFReal, smul_eq_mul, sub_zero, hv_coe]; ring
    rw [hpdf, integral_const_mul] at habs
    have hs_pos : 0 < √(2 * Real.pi * kacCondVar r s) := Real.sqrt_pos.2 (by positivity)
    have hmul := congrArg (√(2 * Real.pi * kacCondVar r s) * ·) habs
    rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
    rw [hmul, ← Real.sqrt_mul (by positivity), hv_coe, show 2 * Real.pi * kacCondVar r s *
      (2 * kacCondVar r s / Real.pi) = (2 * kacCondVar r s) ^ 2 by field_simp [Real.pi_ne_zero],
      Real.sqrt_sq (by positivity)]
  rw [kacRiceDensity1_def, hint, kacCondVar_eq_det_div hr.ne']
  nth_rw 2 [← Real.sq_sqrt hdet.le]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.2 hdet).ne', hr.ne']

end JetDefinitions

/-! ### Sheppard's Formula for Centered Bivariate Gaussians -/

private lemma angular_indicator_cos_mul_cos_sub {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      ({θ : ℝ | Real.cos θ * Real.cos (θ - φ) < 0}).indicator
        (fun _ ↦ (1 : ℝ)) θ) = 2 * φ := by
  let S : Set ℝ := {θ : ℝ | Real.cos θ * Real.cos (θ - φ) < 0}
  let g : ℝ → ℝ := S.indicator fun _ ↦ (1 : ℝ)
  have hS_meas : MeasurableSet S := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hg_int : ∀ c d : ℝ, IntervalIntegrable g volume c d := fun c d ↦ by
    rw [intervalIntegrable_iff, Set.uIoc]
    refine (integrableOn_const (μ := volume)
      (hs := (measure_Ioc_lt_top (μ := volume) (a := min c d) (b := max c d)).ne)
      (C := (1 : ℝ))).mono' (measurable_const.indicator hS_meas).aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ ?_)
    by_cases h : θ ∈ S <;> simp [g, h]
  have hg_pi : ∀ θ, g (θ + Real.pi) = g θ := fun θ ↦ by
    have hmem : θ + Real.pi ∈ S ↔ θ ∈ S := by
      simp only [S, Set.mem_ofPred_eq, Real.cos_add_pi,
        show θ + Real.pi - φ = (θ - φ) + Real.pi by ring, neg_mul_neg]
    by_cases h : θ ∈ S
    · simp only [g, Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h]
    · simp only [g, Set.indicator_of_notMem (mt hmem.1 h), Set.indicator_of_notMem h]
  have hg_sub_pi : ∀ θ, g (θ - Real.pi) = g θ := fun θ ↦ by
    simpa [sub_add_cancel] using (hg_pi (θ - Real.pi)).symm
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hsplit1 : (∫ θ in (-Real.pi)..Real.pi, g θ) =
      (∫ θ in (-Real.pi)..(-(Real.pi / 2)), g θ) +
        (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g θ) +
        (∫ θ in (Real.pi / 2)..Real.pi, g θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_int (-Real.pi) (-(Real.pi / 2))) (hg_int (-(Real.pi / 2)) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hg_int (-(Real.pi / 2)) (Real.pi / 2)) (hg_int (Real.pi / 2) Real.pi)]
    ring
  have hleft :
      (∫ θ in (-Real.pi)..(-(Real.pi / 2)), g θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
    simpa [hg_sub_pi, show (0 : ℝ) - Real.pi = -Real.pi by ring,
      show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring] using
      (intervalIntegral.integral_comp_sub_right g Real.pi (a := 0) (b := Real.pi / 2)).symm
  have hright : (∫ θ in (Real.pi / 2)..Real.pi, g θ) = ∫ θ in (-(Real.pi / 2))..0, g θ := by
    simpa [hg_pi, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] using
      (intervalIntegral.integral_comp_add_right g Real.pi (a := -(Real.pi / 2)) (b := 0)).symm
  have hcomb : (∫ θ in (-Real.pi)..Real.pi, g θ) =
      2 * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g θ := by
    rw [hsplit1, hleft, hright]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hg_int (-(Real.pi / 2)) 0) (hg_int 0 (Real.pi / 2))]
  rw [hcomb, ← intervalIntegral.integral_add_adjacent_intervals
    (hg_int (-(Real.pi / 2)) (φ - Real.pi / 2)) (hg_int (φ - Real.pi / 2) (Real.pi / 2))]
  have hI1 : (∫ θ in (-(Real.pi / 2))..(φ - Real.pi / 2), g θ) = φ := by
    rw [intervalIntegral.integral_of_le (by linarith [hφ.1]), integral_Ioc_eq_integral_Ioo]
    have heq1 : Set.EqOn g (fun _ ↦ (1 : ℝ)) (Set.Ioo (-(Real.pi / 2)) (φ - Real.pi / 2)) :=
      fun θ hθ ↦ Set.indicator_of_mem (mul_neg_of_pos_of_neg
        (Real.cos_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [hφ.2])⟩)
        (by rw [show θ - φ = (θ - φ + Real.pi) - Real.pi by ring, Real.cos_sub_pi]
            exact neg_lt_zero.2 (Real.cos_pos_of_mem_Ioo
              ⟨by linarith [hθ.1, hφ.2], by linarith [hθ.2]⟩))) _
    rw [setIntegral_congr_fun measurableSet_Ioo heq1, setIntegral_const, Real.volume_real_Ioo,
      max_eq_left (by linarith [hφ.1]), smul_eq_mul, mul_one]; ring
  have hI2 : (∫ θ in (φ - Real.pi / 2)..(Real.pi / 2), g θ) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [hφ.2]), integral_Ioc_eq_integral_Ioo]
    have heq2 : Set.EqOn g (fun _ ↦ (0 : ℝ)) (Set.Ioo (φ - Real.pi / 2) (Real.pi / 2)) :=
      fun θ hθ ↦ Set.indicator_of_notMem (not_lt.2 (mul_pos
        (Real.cos_pos_of_mem_Ioo
          ⟨(by linarith [hφ.1] : -(Real.pi / 2) < φ - Real.pi / 2).trans hθ.1, hθ.2⟩)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, hφ.1]⟩)).le) _
    rw [setIntegral_congr_fun measurableSet_Ioo heq2, setIntegral_const, smul_zero]
  rw [hI1, hI2, add_zero]

private lemma radial_integral_mul_exp_neg_sq_div_two :
    (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 2) / 2)) = 1 := by
  let F : ℝ → ℝ := fun r ↦ -Real.exp (-(r ^ 2) / 2)
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (r * Real.exp (-(r ^ 2) / 2)) r := fun r _ ↦ by
    have hp := ((hasDerivAt_pow 2 r).neg).div_const (2 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-r) r := by convert hp using 1; ring
    convert h1.exp.neg using 1; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ ↦ -(r ^ 2) / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (n := 2) two_ne_zero).atTop_div_const two_pos)).congr fun r ↦ by
          dsimp; ring
    simpa [F] using (Real.tendsto_exp_atBot.comp hsq).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (Continuous.continuousAt (by fun_prop)).continuousWithinAt
    hderiv (fun r hr ↦ mul_nonneg hr.le (Real.exp_nonneg _)) htend]
  norm_num [F]

/-- **Sheppard's formula** for a centered bivariate Gaussian vector `(X, Z)`: if `u = E[X²] > 0`,
`v = E[Z²] > 0`, `w = E[X Z]`, and `|w / √(u * v)| < 1`, then
`P {ω | X ω * Z ω < 0} = ENNReal.ofReal (Real.arccos (w / √(u * v)) / Real.pi)`. -/
theorem measure_mul_lt_zero_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Z : Ω → ℝ}
    (hXZ : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![X ω, Z ω]) P)
    (hmX : ∫ ω, X ω ∂P = 0) (hmZ : ∫ ω, Z ω ∂P = 0)
    {u v w : ℝ} (hu : u = ∫ ω, X ω ^ 2 ∂P) (hv : v = ∫ ω, Z ω ^ 2 ∂P)
    (hw : w = ∫ ω, X ω * Z ω ∂P) (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hρ : |w / √(u * v)| < 1) :
    P {ω | X ω * Z ω < 0} = ENNReal.ofReal (Real.arccos (w / √(u * v)) / Real.pi) := by
  have : IsProbabilityMeasure P := hXZ.isProbabilityMeasure
  let V : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![X ω, Z ω]
  have hlaw := hasLaw_multivariateGaussian_of_hasGaussianLaw hXZ
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun x := x 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun x := x 1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hX_g : HasGaussianLaw X P := hXZ.map_fun π₀
  have hZ_g : HasGaussianLaw Z P := hXZ.map_fun π₁
  have hm0 : ∫ ω, V ω ∂P = 0 := by
    ext i; rw [eval_integral_piLp (f := V) (μ := P) fun j ↦
      (hXZ.memLp_two.eval_piLp j).integrable one_le_two]
    fin_cases i <;> simp [V, hmX, hmZ]
  have hS_apply : ∀ i j : Fin 2, TauCeti.covMatrix (P.map V) i j =
      cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P] := fun i j ↦ by
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hXZ.aemeasurable]; rfl
  have hS00 : TauCeti.covMatrix (P.map V) 0 0 = u := by
    rw [hS_apply 0 0]; change cov[X, X; P] = u
    rw [covariance_eq_sub hX_g.memLp_two hX_g.memLp_two, hmX, mul_zero, sub_zero, hu]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ (sq (X ω)).symm)
  have hS11 : TauCeti.covMatrix (P.map V) 1 1 = v := by
    rw [hS_apply 1 1]; change cov[Z, Z; P] = v
    rw [covariance_eq_sub hZ_g.memLp_two hZ_g.memLp_two, hmZ, mul_zero, sub_zero, hv]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ (sq (Z ω)).symm)
  have hS01 : TauCeti.covMatrix (P.map V) 0 1 = w := by
    rw [hS_apply 0 1]; change cov[X, Z; P] = w
    rw [covariance_eq_sub hX_g.memLp_two hZ_g.memLp_two, hmX, zero_mul, sub_zero, hw]; rfl
  have hS10 : TauCeti.covMatrix (P.map V) 1 0 = w := by rw [TauCeti.covMatrix_apply_comm, hS01]
  let ρ := w / √(u * v)
  have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
  have hρ_sq : ρ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).2 hρ
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => √u | 0, 1 => 0 | 1, 0 => √v * ρ | 1, 1 => √v * √(1 - ρ ^ 2)
  have hLLT : L * 1 * Lᵀ = TauCeti.covMatrix (P.map V) := by
    rw [Matrix.mul_one]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, L, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, hS00, hS01, hS10, hS11]
    · simp [Real.mul_self_sqrt hu_pos.le]
    · simp only [zero_mul, add_zero]; dsimp [ρ]
      rw [← mul_assoc, ← Real.sqrt_mul hu_pos.le,
        mul_div_cancel₀ _ (Real.sqrt_pos.2 huv_pos).ne']
    · simp only [mul_zero, add_zero]; dsimp [ρ]
      rw [mul_assoc, mul_comm ρ √u, ← mul_assoc, ← Real.sqrt_mul hv_pos.le, mul_comm v u,
        mul_div_cancel₀ _ (Real.sqrt_pos.2 huv_pos).ne']
    · calc √v * ρ * (√v * ρ) + √v * √(1 - ρ ^ 2) * (√v * √(1 - ρ ^ 2))
          = (√v) ^ 2 * (ρ ^ 2 + (√(1 - ρ ^ 2)) ^ 2) := by ring
        _ = v := by rw [Real.sq_sqrt hv_pos.le, Real.sq_sqrt (by linarith)]; ring
  have hmap_S : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map L.toEuclideanLin = P.map V := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one L 0
    rw [map_zero, add_zero, hLLT, multivariateGaussian_zero_one] at h
    rw [hlaw.map_eq, hm0]; simpa only [add_zero] using h
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 * p 1 < 0}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous) continuous_const).measurableSet
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 * (ρ * z 0 + √(1 - ρ ^ 2) * z 1) < 0}
  have hB_meas : MeasurableSet B := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hpre : L.toEuclideanLin ⁻¹' A = B := by
    ext z; simp only [Set.mem_preimage, A, B, Set.mem_ofPred_eq]
    have h0 : (L.toEuclideanLin z) 0 = √u * z 0 := by
      simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (L.toEuclideanLin z) 1 = √v * (ρ * z 0 + √(1 - ρ ^ 2) * z 1) := by
      simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hc_pos : 0 < √u * √v := mul_pos (Real.sqrt_pos.2 hu_pos) (Real.sqrt_pos.2 hv_pos)
    rw [h0, h1, show √u * z 0 * (√v * (ρ * z 0 + √(1 - ρ ^ 2) * z 1)) =
      (√u * √v) * (z 0 * (ρ * z 0 + √(1 - ρ ^ 2) * z 1)) by ring]
    exact ⟨fun h ↦ ((mul_neg_iff.1 h).resolve_right fun h' ↦ not_lt.2 hc_pos.le h'.1).2,
      fun h ↦ mul_neg_of_pos_of_neg hc_pos h⟩
  have hP_eq : P {ω | X ω * Z ω < 0} = (P.map V) A :=
    (Measure.map_apply_of_aemeasurable hXZ.aemeasurable hA_meas).symm
  rw [hP_eq, ← hmap_S, Measure.map_apply (by fun_prop) hA_meas, hpre,
    ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  have htoReal : (stdGaussian (EuclideanSpace ℝ (Fin 2)) B).toReal =
      ∫ z, B.indicator (fun _ ↦ (1 : ℝ)) z ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
    rw [integral_indicator_const (1 : ℝ) hB_meas, smul_eq_mul, mul_one, Measure.real_def]
  rw [htoReal, TauCeti.Probability.stdGaussian_eq_withDensity]
  simp only [Fintype.card_fin, Nat.cast_ofNat, show (-(2 : ℝ) / 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2))).toReal •
        B.indicator (fun _ ↦ (1 : ℝ)) z) =
      fun z ↦ (2 * Real.pi)⁻¹ *
        (B.indicator (fun _ ↦ (1 : ℝ)) z * Real.exp (-‖z‖ ^ 2 / 2)) :=
    funext fun z ↦ by rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  rw [hsmul, integral_const_mul]
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  rw [← he_mp.integral_comp', ← integral_comp_polarCoord_symm, polarCoord_target]
  let φ : ℝ := Real.arccos ρ
  have hρ_lt : -1 < ρ ∧ ρ < 1 := abs_lt.1 hρ
  have hφ_mem : φ ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.2 hρ_lt.2, Real.arccos_lt_pi.2 hρ_lt.1⟩
  have heq_polar : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (B.indicator (fun _ ↦ (1 : ℝ)) (e (polarCoord.symm p)) *
        Real.exp (-‖e (polarCoord.symm p)‖ ^ 2 / 2)))
      (fun p : ℝ × ℝ ↦ (p.1 * Real.exp (-(p.1 ^ 2) / 2)) *
        ({θ : ℝ | Real.cos θ * Real.cos (θ - φ) < 0}).indicator (fun _ ↦ (1 : ℝ)) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩; dsimp at hr ⊢
    have h0 : (e (polarCoord.symm (r, θ))) 0 = r * Real.cos θ := rfl
    have h1 : (e (polarCoord.symm (r, θ))) 1 = r * Real.sin θ := rfl
    have hnorm : ‖e (polarCoord.symm (r, θ))‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h0, h1]
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hmem : e (polarCoord.symm (r, θ)) ∈ B ↔ Real.cos θ * Real.cos (θ - φ) < 0 := by
      simp only [B, Set.mem_ofPred_eq, h0, h1]
      have htrig :
          (r * Real.cos θ) * (ρ * (r * Real.cos θ) + √(1 - ρ ^ 2) * (r * Real.sin θ)) =
            r ^ 2 * (Real.cos θ * Real.cos (θ - φ)) := by
        rw [Real.cos_sub, Real.cos_arccos hρ_lt.1.le hρ_lt.2.le, Real.sin_arccos]; ring
      rw [htrig]; exact ⟨fun h ↦ ((mul_neg_iff.1 h).resolve_right
        fun h' ↦ not_lt.2 (pow_pos hr 2).le h'.1).2, mul_neg_of_pos_of_neg (pow_pos hr 2)⟩
    rw [hnorm]
    by_cases hm : Real.cos θ * Real.cos (θ - φ) < 0
    · rw [Set.indicator_of_mem (hmem.2 hm), Set.indicator_of_mem hm]; ring
    · rw [Set.indicator_of_notMem (mt hmem.1 hm), Set.indicator_of_notMem hm]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) heq_polar,
    Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (f := fun r ↦ r * Real.exp (-(r ^ 2) / 2))
      (g := ({θ : ℝ | Real.cos θ * Real.cos (θ - φ) < 0}).indicator (fun _ ↦ (1 : ℝ))),
    radial_integral_mul_exp_neg_sq_div_two, angular_indicator_cos_mul_cos_sub hφ_mem]
  dsimp [φ, ρ]; field_simp [Real.pi_ne_zero]

/-! ### Localized `C²` Regularity and First-Moment 1D Kac–Rice Formula -/

private lemma differentiable_sq_pos_part : Differentiable ℝ (fun x : ℝ ↦ (max 0 x) ^ 2) := by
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

/-- Differentiability, Schwarz symmetry `r11 r t s = r11 r s t`, and joint continuity of `r`,
`r10 r`, `r01 r`, and `r11 r` on `U ×ˢ U` for a symmetric `C²` covariance kernel `r`. -/
theorem hasDerivAt_and_continuousOn_r10_r01_r11 {r : ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U)) :
    (∀ s ∈ U, ∀ t ∈ U, HasDerivAt (fun u ↦ r u t) (r10 r s t) s) ∧
      (∀ s ∈ U, ∀ t ∈ U, HasDerivAt (fun v ↦ r s v) (r01 r s t) t) ∧
      (∀ s ∈ U, ∀ t ∈ U, HasDerivAt (fun u ↦ r01 r u t) (r11 r s t) s) ∧
      (∀ s ∈ U, ∀ t ∈ U, r11 r t s = r11 r s t) ∧
      ContinuousOn (Function.uncurry r) (U ×ˢ U) ∧
      ContinuousOn (Function.uncurry (r10 r)) (U ×ˢ U) ∧
      ContinuousOn (Function.uncurry (r01 r)) (U ×ˢ U) ∧
      ContinuousOn (Function.uncurry (r11 r)) (U ×ˢ U) := by
  let F : ℝ × ℝ → ℝ := Function.uncurry r
  have hUU : IsOpen (U ×ˢ U) := hU.prod hU
  have hF_at : ∀ p ∈ U ×ˢ U, ContDiffAt ℝ 2 F p :=
    fun p hp ↦ hcov_reg.contDiffAt (hUU.mem_nhds hp)
  let g : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fderiv ℝ F
  have hg_cd : ContDiffOn ℝ 1 g (U ×ˢ U) := hcov_reg.fderiv_of_isOpen hUU (by norm_num)
  have hinj1 : ∀ s t : ℝ, HasDerivAt (fun u ↦ (u, t)) (1, 0) s := fun s t ↦
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hinj2 : ∀ s t : ℝ, HasDerivAt (fun v ↦ (s, v)) (0, 1) t := fun s t ↦
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hf_at : ∀ s ∈ U, ∀ t ∈ U, HasFDerivAt F (g (s, t)) (s, t) := fun s hs t ht ↦
    ((hF_at (s, t) ⟨hs, ht⟩).differentiableAt (by norm_num)).hasFDerivAt
  have hr10_eq : ∀ s ∈ U, ∀ t ∈ U, HasDerivAt (fun u ↦ r u t) (g (s, t) (1, 0)) s :=
    fun s hs t ht ↦ by exact HasFDerivAt.comp_hasDerivAt s (hf_at s hs t ht) (hinj1 s t)
  have hr01_eq : ∀ s ∈ U, ∀ t ∈ U, HasDerivAt (fun v ↦ r s v) (g (s, t) (0, 1)) t :=
    fun s hs t ht ↦ by exact HasFDerivAt.comp_hasDerivAt t (hf_at s hs t ht) (hinj2 s t)
  have hr10_val : ∀ s ∈ U, ∀ t ∈ U, r10 r s t = g (s, t) (1, 0) :=
    fun s hs t ht ↦ by rw [r10_def]; exact (hr10_eq s hs t ht).deriv
  have hr01_val : ∀ s ∈ U, ∀ t ∈ U, r01 r s t = g (s, t) (0, 1) :=
    fun s hs t ht ↦ by rw [r01_def]; exact (hr01_eq s hs t ht).deriv
  have hg_at : ∀ s ∈ U, ∀ t ∈ U, HasFDerivAt g (fderiv ℝ g (s, t)) (s, t) :=
    fun s hs t ht ↦
      ((hg_cd.contDiffAt (hUU.mem_nhds ⟨hs, ht⟩)).differentiableAt one_ne_zero).hasFDerivAt
  have hr11_eq : ∀ s ∈ U, ∀ t ∈ U,
      HasDerivAt (fun u ↦ r01 r u t) (fderiv ℝ g (s, t) (1, 0) (0, 1)) s := fun s hs t ht ↦ by
    have heval := (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp
      (s, t) (hg_at s hs t ht)
    refine (HasFDerivAt.comp_hasDerivAt s heval (hinj1 s t)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hs] with u hu using hr01_val u hu t ht
  have hr11_val : ∀ s ∈ U, ∀ t ∈ U, r11 r s t = fderiv ℝ g (s, t) (1, 0) (0, 1) :=
    fun s hs t ht ↦ by rw [r11_def]; simp_rw [← r01_def]; exact (hr11_eq s hs t ht).deriv
  have hschwarz : ∀ s ∈ U, ∀ t ∈ U, r11 r t s = r11 r s t := fun s hs t ht ↦ by
    have heval := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp
      (s, t) (hg_at s hs t ht)
    have hev : (fun v ↦ r01 r v s) =ᶠ[𝓝 t] fun v ↦ g (s, v) (1, 0) := by
      filter_upwards [hU.mem_nhds ht] with v hv
      rw [← r10_eq_r01_of_symm hr_symm s v, hr10_val s hs v hv]
    have hts := ((HasFDerivAt.comp_hasDerivAt t heval (hinj2 s t)).congr_of_eventuallyEq hev).deriv
    have hsymm := (hF_at (s, t) ⟨hs, ht⟩).isSymmSndFDerivAt (n := 2)
      (by rw [minSmoothness_of_isRCLikeNormedField])
    rw [r11_def]; simp_rw [← r01_def]; rw [hts, hr11_val s hs t ht]; exact hsymm.eq (0, 1) (1, 0)
  have hcont_g : ContinuousOn g (U ×ˢ U) := hg_cd.continuousOn
  have hcont_dg : ContinuousOn (fderiv ℝ g) (U ×ˢ U) :=
    hg_cd.continuousOn_fderiv_of_isOpen hUU le_rfl
  have hc10 : ContinuousOn (fun p : ℝ × ℝ ↦ g p (1, 0)) (U ×ˢ U) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp_continuousOn hcont_g
  have hc01 : ContinuousOn (fun p : ℝ × ℝ ↦ g p (0, 1)) (U ×ˢ U) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp_continuousOn hcont_g
  have hc11 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0) (0, 1)) (U ×ˢ U) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ)
        ((1, 0) : ℝ × ℝ)).continuous.comp_continuousOn hcont_dg)
  exact ⟨fun s hs t ht ↦ hr10_val s hs t ht ▸ hr10_eq s hs t ht,
    fun s hs t ht ↦ hr01_val s hs t ht ▸ hr01_eq s hs t ht,
    fun s hs t ht ↦ hr11_val s hs t ht ▸ hr11_eq s hs t ht,
    hschwarz, hcov_reg.continuousOn,
    hc10.congr (fun p hp ↦ hr10_val p.1 hp.1 p.2 hp.2),
    hc01.congr (fun p hp ↦ hr01_val p.1 hp.1 p.2 hp.2),
    hc11.congr (fun p hp ↦ hr11_val p.1 hp.1 p.2 hp.2)⟩

private lemma hasGaussianLaw_and_covMatrix_pair_deriv_of_isOpen
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ → Ω → ℝ} {r : ℝ → ℝ → ℝ}
    {U : Set ℝ} (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U)) {t : ℝ} (ht : t ∈ U) :
    HasGaussianLaw (fun ω ↦ ![Y t ω, deriv (Y · ω) t]) P ∧
      TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 ![Y t ω, deriv (Y · ω) t]) =
        kacCovPair r t := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hr_symm : ∀ u v, r u v = r v u := fun u v ↦ by simp_rw [hr, mul_comm]
  obtain ⟨_, hd01, hd11, _, _, _, _, _⟩ :=
    hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hU t ht
  let δ := r₀ / 3
  have hδ_pos : 0 < δ := by positivity
  let χ : ℝ → ℝ := fun u ↦ (max 0 (1 - ((u - t) / (2 * δ)) ^ 2)) ^ 2
  have hχ_diff : Differentiable ℝ χ := differentiable_sq_pos_part.comp (by fun_prop)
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
  have hYχ_mean : ∀ u, ∫ ω, Yχ u ω ∂P = 0 := fun u ↦ by
    simp [Yχ, integral_const_mul, hmean]
  have hcont_abs : Continuous fun v : ℝ ↦ |v - t| := by fun_prop
  have hYχ_diff : ∀ ω, Differentiable ℝ (Yχ · ω) := fun ω u ↦ by
    by_cases hu : |u - t| < 3 * δ
    · have hu_mem : u ∈ U := hr₀_sub (by
        rw [Metric.mem_ball, Real.dist_eq]; linarith [show 3 * δ = r₀ by dsimp [δ]; ring])
      exact (hχ_diff u).mul
        (((hpath ω).contDiffAt (hU.mem_nhds hu_mem)).differentiableAt (by norm_num))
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
    have hdY := ((hpath ω).contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
    have hmul := (hχ_deriv.mul hdY.hasDerivAt).deriv
    change deriv (Yχ · ω) t = 0 * Y t ω + χ t * deriv (Y · ω) t at hmul
    simpa [hχ_t] using hmul
  have heq_pi :
      (fun ω ↦ ![Y t ω, deriv (Y · ω) t]) = fun ω ↦ ![Yχ t ω, deriv (Yχ · ω) t] := by
    ext ω i; fin_cases i <;> simp [Yχ, hχ_t, hderiv_eq]
  refine ⟨heq_pi ▸ hYχ_gp.hasGaussianLaw_pair_deriv_pi hYχ_mean hYχ_diff t, ?_⟩
  let X : Ω → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ WithLp.toLp 2 ![Yχ t ω, deriv (Yχ · ω) t]
  rw [show (fun ω ↦ WithLp.toLp 2 ![Y t ω, deriv (Y · ω) t]) = X from
    funext fun ω ↦ congrArg (WithLp.toLp 2) (congrFun heq_pi ω)]
  have hX : HasGaussianLaw X P :=
    (hYχ_gp.hasGaussianLaw_pair_deriv_pi hYχ_mean hYχ_diff t).toLp_pi 2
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
    rw [show (fun u ↦ rχ01 u t) = χ * fun u ↦ r01 r u t by
      ext u; simp [rχ01, hχ_deriv.deriv, hχ_t]]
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
  have hc11 : TauCeti.covMatrix (P.map X) 1 1 = r11 r t t := by
    rw [hmap_apply 1 1]
    change cov[fun ω ↦ deriv (Yχ · ω) t, fun ω ↦ deriv (Yχ · ω) t; P] = r11 r t t
    rw [covariance_eq_sub (hYχ_gp.hasGaussianLaw_deriv hYχ_mean hYχ_diff t).memLp_two
      (hYχ_gp.hasGaussianLaw_deriv hYχ_mean hYχ_diff t).memLp_two, hm_dYχ, mul_zero, sub_zero]
    exact hYχ_gp.integral_deriv_mul_deriv_eq hYχ_mean (fun ω ↦ hYχ_diff ω t)
      (fun ω ↦ hYχ_diff ω t) hrχ hrχ01 hrχ11
  have hc10 : TauCeti.covMatrix (P.map X) 1 0 = r10 r t t := by
    rw [TauCeti.covMatrix_apply_comm, hc01]
  ext i j; fin_cases i <;> fin_cases j
  · exact hc00
  · exact hc01
  · exact hc10
  · exact hc11

private lemma exists_closed_neighborhood_subset {a b : ℝ} (hab : a ≤ b) {U : Set ℝ}
    (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U) :
    ∃ δ > 0, Set.Icc (a - δ) (b + δ) ⊆ U := by
  obtain ⟨δ, hδ_pos, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hU hab_U
  refine ⟨δ / 2, half_pos hδ_pos, fun x hx ↦ hsub (Metric.mem_thickening_iff.2 ?_)⟩
  by_cases hxa : x < a
  · exact ⟨a, Set.left_mem_Icc.2 hab,
      by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hx.1]⟩
  · by_cases hxb : b < x
    · exact ⟨b, Set.right_mem_Icc.2 hab,
        by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hx.2]⟩
    · exact ⟨x, ⟨not_lt.1 hxa, not_lt.1 hxb⟩, by simp [hδ_pos]⟩

/-- Uniform convergence on `[a, b] × [a, b]` of first and mixed second difference quotients of a
symmetric `C²` covariance kernel `r` to `r10`, `r01`, and `r11`. -/
theorem exists_uniform_diff_quotients_c2 {a b : ℝ} (hab : a ≤ b) {U : Set ℝ}
    (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ}
    (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U)) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ h₁ h₂ : ℝ,
      h₁ ≠ 0 → h₂ ≠ 0 → |h₁| < δ → |h₂| < δ →
        |r (s + h₁) t - r s t| < ε ∧
        |r s (t + h₂) - r s t| < ε ∧
        |h₁⁻¹ * (r (s + h₁) t - r s t) - r10 r s t| < ε ∧
        |h₂⁻¹ * (r s (t + h₂) - r s t) - r01 r s t| < ε ∧
        |(h₁ * h₂)⁻¹ * (r (s + h₁) (t + h₂) - r (s + h₁) t - r s (t + h₂) + r s t) -
          r11 r s t| < ε := by
  obtain ⟨hd10, hd01, hd11, _, hcr, hcr10, hcr01, hcr11⟩ :=
    hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  obtain ⟨δ₀, hδ₀_pos, hJ_sub⟩ := exists_closed_neighborhood_subset hab hU hab_U
  let J := Set.Icc (a - δ₀) (b + δ₀)
  have hJJ_comp : IsCompact (J ×ˢ J) := isCompact_Icc.prod isCompact_Icc
  have hJJ_sub : J ×ˢ J ⊆ U ×ˢ U := Set.prod_mono hJ_sub hJ_sub
  intro ε hε
  obtain ⟨δ_r, hδ_r, hur⟩ := Metric.uniformContinuousOn_iff.1
    (hJJ_comp.uniformContinuousOn_of_continuous (hcr.mono hJJ_sub)) ε hε
  obtain ⟨δ_10, hδ_10, hu10⟩ := Metric.uniformContinuousOn_iff.1
    (hJJ_comp.uniformContinuousOn_of_continuous (hcr10.mono hJJ_sub)) ε hε
  obtain ⟨δ_01, hδ_01, hu01⟩ := Metric.uniformContinuousOn_iff.1
    (hJJ_comp.uniformContinuousOn_of_continuous (hcr01.mono hJJ_sub)) ε hε
  obtain ⟨δ_11, hδ_11, hu11⟩ := Metric.uniformContinuousOn_iff.1
    (hJJ_comp.uniformContinuousOn_of_continuous (hcr11.mono hJJ_sub)) ε hε
  let δ := min δ₀ (min (min δ_r δ_10) (min δ_01 δ_11))
  refine ⟨δ, by positivity, fun s hs t ht h₁ h₂ hh₁_ne hh₂_ne hh₁ hh₂ ↦ ?_⟩
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  have hδ_ler : δ ≤ δ_r := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le10 : δ ≤ δ_10 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_le01 : δ ≤ δ_01 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le11 : δ ≤ δ_11 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsJ : s ∈ J := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have htJ : t ∈ J := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hshJ : s + h₁ ∈ J := ⟨by linarith [hs.1, (abs_lt.1 (hh₁.trans_le hδ_le0)).1],
    by linarith [hs.2, (abs_lt.1 (hh₁.trans_le hδ_le0)).2]⟩
  have hthJ : t + h₂ ∈ J := ⟨by linarith [ht.1, (abs_lt.1 (hh₂.trans_le hδ_le0)).1],
    by linarith [ht.2, (abs_lt.1 (hh₂.trans_le hδ_le0)).2]⟩
  have huIcc : ∀ {u h : ℝ}, u ∈ J → u + h ∈ J →
      ∀ x ∈ Set.uIcc u (u + h), x ∈ J ∧ |x - u| ≤ |h| :=
    fun {u h} hu huh x hx ↦ by
      rcases Set.mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨by linarith [hu.1], by linarith [huh.2]⟩,
          abs_le.2 ⟨by linarith [le_abs_self h], by linarith [le_abs_self h]⟩⟩
      · exact ⟨⟨by linarith [huh.1], by linarith [hu.2]⟩,
          abs_le.2 ⟨by linarith [neg_le_abs h], by linarith [neg_le_abs h]⟩⟩
  have mvt_1d : ∀ (g g' : ℝ → ℝ) (x y : ℝ), x ≠ y →
      (∀ z ∈ Set.uIcc x y, HasDerivAt g (g' z) z) →
      ∃ c ∈ Set.uIcc x y, (y - x)⁻¹ * (g y - g x) = g' c := fun g g' x y hne hdg ↦ by
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g g' hxy
        (fun z hz ↦ (hdg z (by rwa [Set.uIcc_of_le hxy.le])).continuousAt.continuousWithinAt)
        (fun z hz ↦ hdg z (Set.Ioo_subset_Icc_self.trans (Set.uIcc_of_le hxy.le).symm.subset hz))
      exact ⟨c, Set.Ioo_subset_Icc_self.trans (Set.uIcc_of_le hxy.le).symm.subset hc,
        by rw [hceq, div_eq_inv_mul]⟩
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g g' hyx
        (fun z hz ↦ (hdg z (by rwa [Set.uIcc_of_ge hyx.le])).continuousAt.continuousWithinAt)
        (fun z hz ↦ hdg z (Set.Ioo_subset_Icc_self.trans (Set.uIcc_of_ge hyx.le).symm.subset hz))
      refine ⟨c, Set.Ioo_subset_Icc_self.trans (Set.uIcc_of_ge hyx.le).symm.subset hc, ?_⟩
      rw [hceq]; field_simp [sub_ne_zero.2 hne, sub_ne_zero.2 hne.symm]; ring
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ :=
    mvt_1d (fun u ↦ r u t) (fun u ↦ r10 r u t) s (s + h₁)
      (by intro h; exact hh₁_ne (by linarith))
      (fun z hz ↦ hd10 z (hJ_sub (huIcc hsJ hshJ z hz).1) t (hJ_sub htJ))
  obtain ⟨η₁, hη₁_mem, hη₁_eq⟩ :=
    mvt_1d (fun v ↦ r s v) (fun v ↦ r01 r s v) t (t + h₂)
      (by intro h; exact hh₂_ne (by linarith))
      (fun z hz ↦ hd01 s (hJ_sub hsJ) z (hJ_sub (huIcc htJ hthJ z hz).1))
  obtain ⟨η₂, hη₂_mem, hη₂_eq⟩ := mvt_1d (fun v ↦ r (s + h₁) v - r s v)
    (fun v ↦ r01 r (s + h₁) v - r01 r s v) t (t + h₂)
    (by intro h; exact hh₂_ne (by linarith))
    (fun z hz ↦ (hd01 (s + h₁) (hJ_sub hshJ) z (hJ_sub (huIcc htJ hthJ z hz).1)).sub
      (hd01 s (hJ_sub hsJ) z (hJ_sub (huIcc htJ hthJ z hz).1)))
  have hη₂J := huIcc htJ hthJ η₂ hη₂_mem
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ :=
    mvt_1d (fun u ↦ r01 r u η₂) (fun u ↦ r11 r u η₂) s (s + h₁)
      (by intro h; exact hh₁_ne (by linarith))
      (fun z hz ↦ hd11 z (hJ_sub (huIcc hsJ hshJ z hz).1) η₂ (hJ_sub hη₂J.1))
  have hξ₁J := huIcc hsJ hshJ ξ₁ hξ₁_mem
  have hη₁J := huIcc htJ hthJ η₁ hη₁_mem
  have hξ₂J := huIcc hsJ hshJ ξ₂ hξ₂_mem
  simp only [add_sub_cancel_left] at hξ₁_eq hη₁_eq hη₂_eq hξ₂_eq
  have hmix :
      (h₁ * h₂)⁻¹ * (r (s + h₁) (t + h₂) - r (s + h₁) t - r s (t + h₂) + r s t) =
        r11 r ξ₂ η₂ := by
    calc (h₁ * h₂)⁻¹ * (r (s + h₁) (t + h₂) - r (s + h₁) t - r s (t + h₂) + r s t)
        = h₁⁻¹ * (h₂⁻¹ * ((r (s + h₁) (t + h₂) - r s (t + h₂)) -
            (r (s + h₁) t - r s t))) := by ring
      _ = h₁⁻¹ * (r01 r (s + h₁) η₂ - r01 r s η₂) := by rw [hη₂_eq]
      _ = r11 r ξ₂ η₂ := hξ₂_eq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Function.uncurry, Real.dist_eq] using
      hur (s + h₁, t) ⟨hshJ, htJ⟩ (s, t) ⟨hsJ, htJ⟩ (by simp [Prod.dist_eq, hh₁.trans_le hδ_ler])
  · simpa [Function.uncurry, Real.dist_eq] using
      hur (s, t + h₂) ⟨hsJ, hthJ⟩ (s, t) ⟨hsJ, htJ⟩ (by simp [Prod.dist_eq, hh₂.trans_le hδ_ler])
  · rw [hξ₁_eq]
    simpa [Function.uncurry, Real.dist_eq] using
      hu10 (ξ₁, t) ⟨hξ₁J.1, htJ⟩ (s, t) ⟨hsJ, htJ⟩
        (by simp [Prod.dist_eq, Real.dist_eq, hξ₁J.2.trans_lt (hh₁.trans_le hδ_le10)])
  · rw [hη₁_eq]
    simpa [Function.uncurry, Real.dist_eq] using
      hu01 (s, η₁) ⟨hsJ, hη₁J.1⟩ (s, t) ⟨hsJ, htJ⟩
        (by simp [Prod.dist_eq, Real.dist_eq, hη₁J.2.trans_lt (hh₂.trans_le hδ_le01)])
  · rw [hmix]
    simpa [Function.uncurry, Real.dist_eq] using
      hu11 (ξ₂, η₂) ⟨hξ₂J.1, hη₂J.1⟩ (s, t) ⟨hsJ, htJ⟩
        (by simp [Prod.dist_eq, Real.dist_eq, hξ₂J.2.trans_lt (hh₁.trans_le hδ_le11),
          hη₂J.2.trans_lt (hh₂.trans_le hδ_le11)])

private lemma unif_comp_closed_open {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) {S V : Set E} (hS : IsClosed S)
    (hV : IsOpen V) {Φ : E → ℝ} (hΦ : ContinuousOn Φ (S ∩ V)) {g₀ : X → E}
    (hg₀ : ContinuousOn g₀ K) (hmaps₀ : ∀ x ∈ K, g₀ x ∈ S ∧ g₀ x ∈ V)
    {g : ℕ → X → E} (hgS : ∀ n, ∀ x ∈ K, g n x ∈ S)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K, dist (g n x) (g₀ x) < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K, g n x ∈ V ∧ |Φ (g n x) - Φ (g₀ x)| < ε := by
  have himg : IsCompact (g₀ '' K) := hK.image_of_continuousOn hg₀
  have hsub_V : g₀ '' K ⊆ V := by rintro _ ⟨x, hx, rfl⟩; exact (hmaps₀ x hx).2
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := himg.exists_cthickening_subset_open hV hsub_V
  let C : Set E := Metric.cthickening r₀ (g₀ '' K) ∩ S
  have huc := Metric.uniformContinuousOn_iff.1 ((himg.cthickening.inter_right
    hS).uniformContinuousOn_of_continuous (hΦ.mono fun y hy ↦ ⟨hy.2, hr₀_sub hy.1⟩))
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  obtain ⟨N, hN⟩ := hg (min r₀ δ) (lt_min hr₀_pos hδ_pos)
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  have hd := hN n hn x hx
  have hmem_n : g n x ∈ C :=
    ⟨Metric.mem_cthickening_of_dist_le (g n x) (g₀ x) r₀ (g₀ '' K) ⟨x, hx, rfl⟩
      (hd.le.trans (min_le_left _ _)), hgS n x hx⟩
  have hmem_0 : g₀ x ∈ C :=
    ⟨Metric.self_subset_cthickening _ ⟨x, hx, rfl⟩, (hmaps₀ x hx).1⟩
  exact ⟨hr₀_sub hmem_n.1, by
    simpa [Real.dist_eq] using hδ _ hmem_n _ hmem_0 (hd.trans_le (min_le_right _ _))⟩

private lemma pos_diag_of_det_kacCovPair_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} {r : ℝ → ℝ → ℝ}
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) {s : ℝ}
    (hdet : 0 < (kacCovPair r s).det) : 0 < r s s := by
  have hr_nn : 0 ≤ r s s := by
    rw [hr s s]; exact integral_nonneg fun ω ↦ mul_self_nonneg (Y s ω)
  refine lt_of_le_of_ne hr_nn fun h0 ↦ ?_
  rw [det_kacCovPair, ← h0, zero_mul, zero_sub] at hdet; linarith [sq_nonneg (r10 r s s)]

/-- Continuity of `kacRiceDensity1 r` and `s ↦ (kacCovPair r s).det` on `[a, b]` for a symmetric
`C²` covariance kernel with `0 < r(s, s)` and `0 < det (kacCovPair r s)` on `[a, b]`. -/
theorem continuousOn_kacRiceDensity1 {a b : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s s)
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ContinuousOn (kacRiceDensity1 r) (Set.Icc a b) ∧
      ContinuousOn (fun s ↦ (kacCovPair r s).det) (Set.Icc a b) := by
  obtain ⟨_, _, _, _, hcr, hcr10, _, hcr11⟩ :=
    hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  have hdiag : Set.MapsTo (fun s : ℝ ↦ (s, s)) (Set.Icc a b) (U ×ˢ U) :=
    fun s hs ↦ ⟨hab_U hs, hab_U hs⟩
  have hcr_d : ContinuousOn (fun s ↦ r s s) (Set.Icc a b) :=
    hcr.comp (continuous_id.prodMk continuous_id).continuousOn hdiag
  have hcr10_d : ContinuousOn (fun s ↦ r10 r s s) (Set.Icc a b) :=
    hcr10.comp (continuous_id.prodMk continuous_id).continuousOn hdiag
  have hcr11_d : ContinuousOn (fun s ↦ r11 r s s) (Set.Icc a b) :=
    hcr11.comp (continuous_id.prodMk continuous_id).continuousOn hdiag
  have hcdet : ContinuousOn (fun s ↦ (kacCovPair r s).det) (Set.Icc a b) :=
    ((hcr_d.mul hcr11_d).sub (hcr10_d.pow 2)).congr fun s _ ↦ det_kacCovPair r s
  exact ⟨((Real.continuous_sqrt.comp_continuousOn hcdet).div (continuousOn_const.mul hcr_d)
    fun s hs ↦ mul_ne_zero Real.pi_ne_zero (hr_pos s hs).ne').congr
    fun s hs ↦ kacRiceDensity1_eq (hr_pos s hs) (hdet s hs), hcdet⟩

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ → Ω → ℝ}
  {r : ℝ → ℝ → ℝ} {U : Set ℝ}

/-- Almost surely under `P`, a centered `C²` Gaussian process on `U ⊇ [a, b]` with nondegenerate
1-jet covariance `0 < det (kacCovPair r s)` has no tangential zeros on `[a, b]` and vanishes at no
point of a given countable subset `D ⊆ [a, b]`. -/
theorem ae_no_double_zero_and_ne_zero_countable_Icc {a b : ℝ} (hab : a ≤ b)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) {D : Set ℝ} (hD_cnt : D.Countable)
    (hD_sub : D ⊆ Set.Icc a b) :
    ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc a b, Y t ω = 0 → deriv (Y · ω) t ≠ 0) ∧ (∀ t ∈ D, Y t ω ≠ 0) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s s :=
    fun s hs ↦ pos_diag_of_det_kacCovPair_pos hr (hdet s hs)
  have hcdet := (continuousOn_kacRiceDensity1 hU hab_U hr_symm hcov_reg hr_pos hdet).2
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.2 hab⟩ hcdet
  have hpair := fun t (ht : t ∈ Set.Icc a b) ↦
    hasGaussianLaw_and_covMatrix_pair_deriv_of_isOpen hY hmean hr hU hpath hcov_reg (hab_U ht)
  have hndz := ae_no_double_zero_Icc hab (fun ω ↦ (hpath ω).mono hab_U)
    (fun t ht ↦ (hpair t ht).1) ⟨(kacCovPair r s₀).det, hdet s₀ hs₀_mem, fun t ht ↦ by
      rw [(hpair t ht).2]; exact hs₀_min ht⟩
  have hvar : ∀ t ∈ D, 0 < Var[Y t; P] := fun t ht ↦ by
    rw [variance_eq_sub (hY.hasGaussianLaw_eval t).memLp_two, hmean t, zero_pow two_ne_zero,
      sub_zero, show ∫ ω, (Y t ^ 2) ω ∂P = r t t by
        rw [hr t t]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ sq (Y t ω))]
    exact hr_pos t (hD_sub ht)
  exact hndz.and (ae_ne_zero_countable hD_cnt (fun t _ ↦ hY.hasGaussianLaw_eval t) hvar)

/-- `P`-a.e. measurability of the level-`p` dyadic sign-change count `dyadicSignChanges a b p`. -/
theorem aemeasurable_dyadicSignChanges (hY : IsGaussianProcess Y P) (a b : ℝ) (p : ℕ) :
    AEMeasurable (fun ω ↦ dyadicSignChanges a b p (Y · ω)) P := by
  simp only [dyadicSignChanges_def]
  exact Finset.aemeasurable_fun_sum (Finset.range (2 ^ p)) fun k _ ↦
    (measurable_const.piecewise measurableSet_Iio measurable_const).comp_aemeasurable
      ((hY.aemeasurable (dyadicGridPoint a b p k)).mul
        (hY.aemeasurable (dyadicGridPoint a b p (k + 1))))

/-- `P`-a.e. measurability of the zero count `ω ↦ Set.ncard {t ∈ [a, b] | Y t ω = 0}`. -/
theorem aemeasurable_ncard_zeroSet_Icc {a b : ℝ} (hab : a ≤ b) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    AEMeasurable (fun ω ↦ Set.ncard {t ∈ Set.Icc a b | Y t ω = 0}) P := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hae := ae_no_double_zero_and_ne_zero_countable_Icc le_rfl hY hmean hr hU hab_U hpath
      hcov_reg hdet (Set.countable_singleton a) (by simp)
    refine aemeasurable_const (b := (0 : ℕ)).congr (hae.mono fun ω hω ↦ ?_)
    have hemp : {t ∈ Set.Icc a a | Y t ω = 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ hω.2 t (by simpa using ht.1) ht.2
    dsimp only; rw [hemp, Set.ncard_empty]
  · let D : Set ℝ := ⋃ p : ℕ, (fun k ↦ dyadicGridPoint a b p k) '' {k | k ≤ 2 ^ p}
    have hD_cnt : D.Countable :=
      Set.countable_iUnion fun p ↦ ((Set.finite_le_nat (2 ^ p)).countable).image _
    have hD_sub : D ⊆ Set.Icc a b := Set.iUnion_subset fun p ↦ by
      rintro _ ⟨k, hk, rfl⟩; exact dyadicGridPoint_mem_Icc hab p hk
    have hae := ae_no_double_zero_and_ne_zero_countable_Icc hab hY hmean hr hU hab_U hpath
      hcov_reg hdet hD_cnt hD_sub
    refine aemeasurable_of_tendsto_metrizable_ae atTop
      (fun p ↦ aemeasurable_dyadicSignChanges hY a b p) (hae.mono fun ω ⟨hndz, hgrid⟩ ↦ ?_)
    obtain ⟨p₀, hp₀⟩ := eventually_dyadicSignChanges_eq_ncard hab_lt
      ((hpath ω).continuousOn.mono hab_U) hndz
      fun p k hk ↦ hgrid _ (Set.mem_iUnion.2 ⟨p, k, hk, rfl⟩)
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨p₀, fun p hp ↦ (hp₀ p hp).symm⟩)

private lemma pow_two_step_lt {L δ : ℝ} (hL : 0 < L) {N p : ℕ} (hp : N ≤ p)
    (hN : (1 / 2 : ℝ) ^ N < δ / L) : L / (2 ^ p : ℝ) < δ := by
  have hpow : (2 ^ N : ℝ) ≤ (2 ^ p : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hp
  have h1 := div_le_div_of_nonneg_left hL.le (by positivity : (0 : ℝ) < 2 ^ N) hpow
  have hm := (mul_lt_mul_of_pos_left hN hL).trans_eq (mul_div_cancel₀ δ hL.ne')
  exact h1.trans_lt (by simpa [one_div_pow, div_eq_mul_inv] using hm)

private lemma tendsto_dyadic_riemann_sum_1d {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {q : ℕ → ℕ → ℝ}
    (hq : ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ k < 2 ^ p, |q p k - g (dyadicGridPoint a b p k)| < ε) :
    Tendsto (fun p : ℕ ↦ ∑ k ∈ Finset.range (2 ^ p), ((b - a) / (2 ^ p : ℝ)) * q p k)
      atTop (𝓝 (∫ s in a..b, g s)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hba : 0 < b - a := sub_pos.2 hab
  let ε₁ := ε / (2 * (b - a))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε₁ hε₁
  obtain ⟨p₀, hp₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hba) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨p₁, hp₁⟩ := hq ε₁ hε₁
  refine ⟨max p₀ p₁, fun p hp ↦ ?_⟩
  let h : ℝ := (b - a) / (2 ^ p : ℝ)
  have hh_pos : 0 < h := div_pos hba (by positivity)
  have hh_lt : h < δ := pow_two_step_lt hba ((le_max_left _ _).trans hp) hp₀
  have hint_sub : ∀ k < 2 ^ p,
      IntervalIntegrable g volume (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1)) :=
    fun k hk ↦ (hg.mono (by
      rw [Set.uIcc_of_le (dyadicGridPoint_strictMono hab p (Nat.lt_succ_self k)).le]
      exact Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (dyadicGridPoint_mem_Icc hab.le p (by omega)).2)).intervalIntegrable
  have hsum_int : ∫ s in a..b, g s = ∑ k ∈ Finset.range (2 ^ p),
      ∫ s in (dyadicGridPoint a b p k)..(dyadicGridPoint a b p (k + 1)), g s := by
    have hs := intervalIntegral.sum_integral_adjacent_intervals (n := 2 ^ p) hint_sub
    rw [dyadicGridPoint_zero, dyadicGridPoint_pow_two] at hs; exact hs.symm
  rw [Real.dist_eq, hsum_int, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (2 ^ p),
      |h * q p k - ∫ s in (dyadicGridPoint a b p k)..(dyadicGridPoint a b p (k + 1)), g s| <
        2 * h * ε₁ := fun k hk ↦ by
    have hk_lt : k < 2 ^ p := Finset.mem_range.1 hk
    let tk := dyadicGridPoint a b p k
    let tk1 := dyadicGridPoint a b p (k + 1)
    have htk_le : tk ≤ tk1 := (dyadicGridPoint_strictMono hab p (Nat.lt_succ_self k)).le
    have htk_sub : tk1 - tk = h := dyadicGridPoint_sub a b p k
    have hdiff_int : |∫ s in tk..tk1, (g tk - g s)| ≤ h * ε₁ := by
      rw [intervalIntegral.integral_of_le htk_le, ← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := ε₁)
        (by rw [Real.volume_Ioc, htk_sub]; exact ENNReal.ofReal_lt_top) fun s hs ↦ ?_).trans_eq ?_
      · exact (huc tk (dyadicGridPoint_mem_Icc hab.le p (by omega)) s
          ⟨(dyadicGridPoint_mem_Icc hab.le p (by omega)).1.trans hs.1.le,
            hs.2.trans (dyadicGridPoint_mem_Icc hab.le p (by omega)).2⟩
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

private lemma tendsto_sheppard_diffQuotient_kacRiceDensity1 {a b : ℝ} (hab_lt : a < b)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ k < 2 ^ p,
      |((b - a) / (2 ^ p : ℝ))⁻¹ *
          (P {ω | Y (dyadicGridPoint a b p k) ω *
            Y (dyadicGridPoint a b p (k + 1)) ω < 0}).toReal -
        kacRiceDensity1 r (dyadicGridPoint a b p k)| < ε := by
  have hab := hab_lt.le
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s s :=
    fun s hs ↦ pos_diag_of_det_kacCovPair_pos hr (hdet s hs)
  have hcont_det := (continuousOn_kacRiceDensity1 hU hab_U hr_symm hcov_reg hr_pos hdet).2
  obtain ⟨_, _, _, _, hcr, hcr10, _, _⟩ :=
    hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  let step : ℕ → ℝ := fun p ↦ (b - a) / (2 ^ p : ℝ)
  let sincInv : ℝ → ℝ := fun θ ↦ if θ = 0 then 1 else θ / Real.sin θ
  have hsinc_cont : ContinuousOn sincInv (Set.Icc 0 (Real.pi / 2)) := by
    intro θ hθ
    by_cases h0 : θ = 0
    · subst h0
      have hd := hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_sin 0)
      rw [Real.cos_zero] at hd
      have hinv : Tendsto (fun x : ℝ ↦ x / Real.sin x) (𝓝[≠] 0) (𝓝 1) := by
        simpa [one_div] using (hd.congr fun x ↦ by simp [slope_def_field] :
          Tendsto (fun x ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1)).inv₀ one_ne_zero
      refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε ↦ ?_)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hinv ε hε
      refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [sincInv, hx0, hε]
      · simpa [sincInv, hx0] using hδ hx0 hx
    · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
        (lt_of_le_of_ne hθ.1 (Ne.symm h0)) (hθ.2.trans_lt (half_lt_self Real.pi_pos))
      have hev : sincInv =ᶠ[𝓝 θ] fun x ↦ x / Real.sin x := by
        filter_upwards [eventually_ne_nhds h0] with x hx; simp [sincInv, hx]
      exact ((continuousAt_id.div Real.continuous_sin.continuousAt
        hsin_pos.ne').congr_of_eventuallyEq hev).continuousWithinAt
  let V : Set (ℝ × ℝ × ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2.1 ∧ 0 < z.2.2.2}
  have hV_open : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      ((isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter
        (isOpen_lt continuous_const (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  let Φ : ℝ × ℝ × ℝ × ℝ → ℝ := fun z ↦
    sincInv (Real.arccos (z.2.1 / √(z.2.2.1 * z.2.2.2))) *
      (√z.1 / (Real.pi * √(z.2.2.1 * z.2.2.2)))
  have hΦ_cont : ContinuousOn Φ (Set.univ ∩ V) := by
    rw [Set.univ_inter]
    have huv_pos : ∀ z ∈ V, 0 < z.2.2.1 * z.2.2.2 := fun z hz ↦ mul_pos hz.2.2.1 hz.2.2.2
    have hsq_cont : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ ↦ √(z.2.2.1 * z.2.2.2)) V :=
      (Real.continuous_sqrt.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousOn
    have hθ_cont : ContinuousOn
        (fun z : ℝ × ℝ × ℝ × ℝ ↦ Real.arccos (z.2.1 / √(z.2.2.1 * z.2.2.2))) V :=
      Real.continuous_arccos.comp_continuousOn
        ((continuous_fst.comp continuous_snd).continuousOn.div hsq_cont
          fun z hz ↦ (Real.sqrt_pos.2 (huv_pos z hz)).ne')
    exact (hsinc_cont.comp hθ_cont fun z hz ↦
      ⟨Real.arccos_nonneg _, (Real.arccos_lt_pi_div_two.2
        (div_pos hz.2.1 (Real.sqrt_pos.2 (huv_pos z hz)))).le⟩).mul
      ((Real.continuous_sqrt.comp continuous_fst).continuousOn.div
        (continuousOn_const.mul hsq_cont) fun z hz ↦
          mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 (huv_pos z hz)).ne')
  let g₀ : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ ((kacCovPair r t).det, r t t, r t t, r t t)
  have hdiag : Set.MapsTo (fun s : ℝ ↦ (s, s)) (Set.Icc a b) (U ×ˢ U) :=
    fun s hs ↦ ⟨hab_U hs, hab_U hs⟩
  have hcr_d : ContinuousOn (fun s ↦ r s s) (Set.Icc a b) :=
    hcr.comp (continuous_id.prodMk continuous_id).continuousOn hdiag
  let D_step : ℕ → ℝ → ℝ := fun p t ↦
    r t t * ((step p * step p)⁻¹ *
      (r (t + step p) (t + step p) - r (t + step p) t - r t (t + step p) + r t t)) -
      ((step p)⁻¹ * (r t (t + step p) - r t t)) ^ 2
  let g_seq : ℕ → ℝ → ℝ × ℝ × ℝ × ℝ := fun p t ↦
    (D_step p t, r t (t + step p), r t t, r (t + step p) (t + step p))
  obtain ⟨M_r, hM_r⟩ := isCompact_Icc.exists_bound_of_continuousOn hcr_d
  obtain ⟨M_10, hM_10⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcr10.comp (continuous_id.prodMk continuous_id).continuousOn hdiag)
  obtain ⟨δ₀, hδ₀_pos, hJ_sub⟩ := exists_closed_neighborhood_subset hab hU hab_U
  let J := Set.Icc (a - δ₀) (b + δ₀)
  have hur_J := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hcr.mono (Set.prod_mono hJ_sub hJ_sub)))
  have hg_unif : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ t ∈ Set.Icc a b, dist (g_seq p t) (g₀ t) < ε := by
    intro ε hε
    let C_lip := max M_r 0 + 2 * max M_10 0 + 2
    have hC_pos : 0 < C_lip := by positivity
    let ε₁ := min 1 (ε / (2 * C_lip))
    obtain ⟨δ_dq, hδ_dq_pos, hdq⟩ := exists_uniform_diff_quotients_c2 hab hU hab_U hr_symm hcov_reg
      ε₁ (by positivity)
    obtain ⟨δ_r, hδ_r_pos, hur⟩ := hur_J (ε / 2) (half_pos hε)
    let δ_all := min δ₀ (min δ_dq δ_r)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (by positivity : 0 < δ_all)
      (sub_pos.2 hab_lt)) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun p hp t ht ↦ ?_⟩
    have hh_pos : 0 < step p := div_pos (sub_pos.2 hab_lt) (by positivity)
    have hh_lt : step p < δ_all := pow_two_step_lt (sub_pos.2 hab_lt) hp hN
    have hh_abs_dq : |step p| < δ_dq := by
      rw [abs_of_pos hh_pos]; exact hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨_, _, _, hd01, hd11⟩ :=
      hdq t ht t ht (step p) (step p) hh_pos.ne' hh_pos.ne' hh_abs_dq hh_abs_dq
    rw [← r10_eq_r01_of_symm hr_symm t t] at hd01
    have htJ : t ∈ J := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hthJ : t + step p ∈ J := ⟨by linarith [ht.1],
      by linarith [ht.2, hh_lt.trans_le (min_le_left _ _)]⟩
    have hh_r : step p < δ_r := hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hd_sh : dist (t, t + step p) (t, t) < δ_r := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos,
        max_eq_right hh_pos.le]; exact hh_r
    have hd_hh : dist (t + step p, t + step p) (t, t) < δ_r := by
      rw [Prod.dist_eq, max_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]; exact hh_r
    have hw_err : |r t (t + step p) - r t t| < ε / 2 := by
      simpa [Function.uncurry, Real.dist_eq] using hur (t, t + step p) ⟨htJ, hthJ⟩ (t, t) ⟨htJ, htJ⟩
        hd_sh
    have hv_err : |r (t + step p) (t + step p) - r t t| < ε / 2 := by
      simpa [Function.uncurry, Real.dist_eq] using
        hur (t + step p, t + step p) ⟨hthJ, hthJ⟩ (t, t) ⟨htJ, htJ⟩ hd_hh
    have hD_err : |D_step p t - (kacCovPair r t).det| < ε := by
      rw [det_kacCovPair]
      set d01 := (step p)⁻¹ * (r t (t + step p) - r t t)
      set d11 := (step p * step p)⁻¹ *
        (r (t + step p) (t + step p) - r (t + step p) t - r t (t + step p) + r t t)
      have hsplit : D_step p t - (r t t * r11 r t t - r10 r t t ^ 2) =
          r t t * (d11 - r11 r t t) - (d01 - r10 r t t) * (d01 + r10 r t t) := by
        dsimp [D_step]; ring
      have hr_le : |r t t| ≤ max M_r 0 :=
        (Real.norm_eq_abs (r t t) ▸ hM_r t ht).trans (le_max_left _ _)
      have h10_le : |r10 r t t| ≤ max M_10 0 :=
        (Real.norm_eq_abs (r10 r t t) ▸ hM_10 t ht).trans (le_max_left _ _)
      have hd01_sum : |d01 + r10 r t t| ≤ 2 * max M_10 0 + 1 := by
        have htri := abs_add_le (d01 - r10 r t t) (2 * r10 r t t)
        rw [show d01 - r10 r t t + 2 * r10 r t t = d01 + r10 r t t by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
        linarith [min_le_left 1 (ε / (2 * C_lip))]
      have h1 : |r t t * (d11 - r11 r t t)| ≤ max M_r 0 * ε₁ := by
        rw [abs_mul]; exact mul_le_mul hr_le hd11.le (abs_nonneg _) (le_max_right _ _)
      have h2 : |(d01 - r10 r t t) * (d01 + r10 r t t)| ≤ ε₁ * (2 * max M_10 0 + 1) := by
        rw [abs_mul]; exact mul_le_mul hd01.le hd01_sum (abs_nonneg _) (by positivity)
      have hC_eq : C_lip * ε₁ = max M_r 0 * ε₁ + ε₁ * (2 * max M_10 0 + 1) + ε₁ := by
        dsimp [C_lip]; ring
      have hsum_le : |D_step p t - (r t t * r11 r t t - r10 r t t ^ 2)| ≤ C_lip * ε₁ := by
        rw [hsplit, hC_eq]
        linarith [abs_sub (r t t * (d11 - r11 r t t)) ((d01 - r10 r t t) * (d01 + r10 r t t)),
          h1, h2, (by positivity : 0 < ε₁)]
      have hC_ε₁ : C_lip * ε₁ ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq
          (by field_simp [hC_pos.ne'])
      linarith
    simp only [g_seq, g₀, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, max_lt_iff]
    exact ⟨hD_err, hw_err.trans (half_lt_self hε), hε, hv_err.trans (half_lt_self hε)⟩
  have hcomp_unif := unif_comp_closed_open isCompact_Icc isClosed_univ hV_open hΦ_cont
    (hcont_det.prodMk (hcr_d.prodMk (hcr_d.prodMk hcr_d)))
    (fun t ht ↦ ⟨trivial, hdet t ht, hr_pos t ht, hr_pos t ht, hr_pos t ht⟩)
    (fun _ _ _ ↦ trivial) hg_unif
  intro ε hε
  obtain ⟨p₁, hp₁⟩ := hcomp_unif ε hε
  refine ⟨p₁, fun p hp k hk_lt ↦ ?_⟩
  let t := dyadicGridPoint a b p k
  let h := step p
  have hh_pos : 0 < h := div_pos (sub_pos.2 hab_lt) (by positivity)
  have ht_icc : t ∈ Set.Icc a b := dyadicGridPoint_mem_Icc hab p (by omega)
  have hth_eq : dyadicGridPoint a b p (k + 1) = t + h := by linarith [dyadicGridPoint_sub a b p k]
  obtain ⟨⟨hD_pos, hw_pos, hu_pos, hv_pos⟩, hΦ_err⟩ := hp₁ p hp t ht_icc
  change 0 < D_step p t at hD_pos; change 0 < r t (t + h) at hw_pos
  change 0 < r t t at hu_pos; change 0 < r (t + h) (t + h) at hv_pos
  have huv_pos : 0 < r t t * r (t + h) (t + h) := mul_pos hu_pos hv_pos
  have halg : r t t * r (t + h) (t + h) - r t (t + h) ^ 2 = h ^ 2 * D_step p t := by
    change r t t * r (t + h) (t + h) - r t (t + h) ^ 2 = h ^ 2 *
      (r t t * ((h * h)⁻¹ * (r (t + h) (t + h) - r (t + h) t - r t (t + h) + r t t)) -
        (h⁻¹ * (r t (t + h) - r t t)) ^ 2)
    rw [hr_symm (t + h) t]; field_simp [hh_pos.ne']; ring
  let ρ := r t (t + h) / √(r t t * r (t + h) (t + h))
  have hρ_pos : 0 < ρ := div_pos hw_pos (Real.sqrt_pos.2 huv_pos)
  have h1_sub_ρ2 : 1 - ρ ^ 2 = h ^ 2 * D_step p t / (r t t * r (t + h) (t + h)) := by
    dsimp [ρ]; rw [div_pow, Real.sq_sqrt huv_pos.le, one_sub_div huv_pos.ne', halg]
  have hρ_lt1 : ρ < 1 := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1
    (by linarith [div_pos (mul_pos (sq_pos_of_pos hh_pos) hD_pos) huv_pos, h1_sub_ρ2]))).2
  have hshep : P {ω | Y t ω * Y (t + h) ω < 0} = ENNReal.ofReal (Real.arccos ρ / Real.pi) := by
    let I_pair : Finset ℝ := {t, t + h}
    let L_pair : (I_pair → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun f := WithLp.toLp 2 ![f ⟨t, by simp [I_pair]⟩, f ⟨t + h, by simp [I_pair]⟩]
        map_add' _ _ := by ext i; fin_cases i <;> rfl
        map_smul' _ _ := by ext i; fin_cases i <;> rfl }
    have hg_pair : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![Y t ω, Y (t + h) ω]) P := by
      simpa [Function.comp_def, L_pair] using
        (hY.hasGaussianLaw I_pair).map L_pair.toContinuousLinearMap
    exact measure_mul_lt_zero_of_hasGaussianLaw hg_pair (hmean t) (hmean (t + h))
      (by rw [hr t t]; congr 1 with ω; simp [sq])
      (by rw [hr (t + h) (t + h)]; congr 1 with ω; simp [sq])
      (hr t (t + h)) hu_pos hv_pos (by rw [abs_of_pos hρ_pos]; exact hρ_lt1)
  have hq_eq : h⁻¹ * (P {ω | Y t ω * Y (dyadicGridPoint a b p (k + 1)) ω < 0}).toReal =
      Φ (g_seq p t) := by
    change h⁻¹ * (P {ω | Y t ω * Y (dyadicGridPoint a b p (k + 1)) ω < 0}).toReal =
      sincInv (Real.arccos ρ) * (√(D_step p t) / (Real.pi * √(r t t * r (t + h) (t + h))))
    rw [hth_eq, hshep, ENNReal.toReal_ofReal (div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le)]
    have hsin_eq : Real.sin (Real.arccos ρ) =
        h * √(D_step p t) / √(r t t * r (t + h) (t + h)) := by
      rw [Real.sin_arccos, h1_sub_ρ2, Real.sqrt_div (by positivity),
        Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh_pos.le]
    dsimp only [sincInv]
    rw [ite_eq_right_iff.2 fun h0 ↦ absurd h0 (Real.arccos_pos.2 hρ_lt1).ne', hsin_eq]
    field_simp [hh_pos.ne', Real.pi_ne_zero, (Real.sqrt_pos.2 hD_pos).ne',
      (Real.sqrt_pos.2 huv_pos).ne']
  have hΦ0 : Φ (g₀ t) = kacRiceDensity1 r t := by
    change sincInv (Real.arccos (r t t / √(r t t * r t t))) *
      (√((kacCovPair r t).det) / (Real.pi * √(r t t * r t t))) = kacRiceDensity1 r t
    rw [Real.sqrt_mul_self hu_pos.le, div_self hu_pos.ne', Real.arccos_one,
      show sincInv 0 = 1 by simp [sincInv], one_mul, kacRiceDensity1_eq hu_pos (hdet t ht_icc)]
  rwa [hq_eq, ← hΦ0]

/-- **First-moment 1D Kac–Rice Tonelli identity**: for a centered `C²` Gaussian process `Y` on an
open neighborhood `U ⊇ [a, b]` (`a ≤ b`) with `0 < det (kacCovPair r s)` on `[a, b]`, the `ℝ≥0∞`
expectation of the zero count on `[a, b]` equals
`ENNReal.ofReal (∫ s in a..b, kacRiceDensity1 r s)`. -/
theorem lintegral_ncard_zeroSet_Icc_eq {a b : ℝ} (hab : a ≤ b) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∫⁻ ω, (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ≥0∞) ∂P =
      ENNReal.ofReal (∫ s in a..b, kacRiceDensity1 r s) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp only [intervalIntegral.integral_same, ENNReal.ofReal_zero]
    have hae := ae_no_double_zero_and_ne_zero_countable_Icc le_rfl hY hmean hr hU hab_U hpath
      hcov_reg hdet (Set.countable_singleton a) (by simp)
    rw [lintegral_congr_ae (hae.mono fun ω hω ↦ ?_), lintegral_zero]
    have hemp : {t ∈ Set.Icc a a | Y t ω = 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ hω.2 t (by simpa using ht.1) ht.2
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s s :=
    fun s hs ↦ pos_diag_of_det_kacCovPair_pos hr (hdet s hs)
  have hcont_k1 := (continuousOn_kacRiceDensity1 hU hab_U hr_symm hcov_reg hr_pos hdet).1
  let D : Set ℝ := ⋃ p : ℕ, (fun k ↦ dyadicGridPoint a b p k) '' {k | k ≤ 2 ^ p}
  have hD_cnt : D.Countable :=
    Set.countable_iUnion fun p ↦ ((Set.finite_le_nat (2 ^ p)).countable).image _
  have hD_sub : D ⊆ Set.Icc a b := Set.iUnion_subset fun p ↦ by
    rintro _ ⟨k, hk, rfl⟩; exact dyadicGridPoint_mem_Icc hab p hk
  have hae := ae_no_double_zero_and_ne_zero_countable_Icc hab hY hmean hr hU hab_U hpath
    hcov_reg hdet hD_cnt hD_sub
  let S_nat : ℕ → Ω → ℝ≥0∞ := fun p ω ↦ (dyadicSignChanges a b p (Y · ω) : ℝ≥0∞)
  have hS_meas : ∀ p, AEMeasurable (S_nat p) P := fun p ↦
    (by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ≥0∞)).comp_aemeasurable
      (aemeasurable_dyadicSignChanges hY a b p)
  have hS_mono : ∀ᵐ ω ∂P, Monotone fun p ↦ S_nat p ω := hae.mono fun ω ⟨_, hgrid⟩ ↦
    monotone_nat_of_le_succ fun p ↦ Nat.cast_le.2
      (dyadicSignChanges_mono a b p (Y · ω)
        fun q k hk ↦ hgrid _ (Set.mem_iUnion.2 ⟨q, k, hk, rfl⟩))
  have hS_tend : ∀ᵐ ω ∂P, Tendsto (fun p ↦ S_nat p ω) atTop
      (𝓝 (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ≥0∞)) := hae.mono fun ω ⟨hndz, hgrid⟩ ↦ by
    obtain ⟨p₀, hp₀⟩ := eventually_dyadicSignChanges_eq_ncard hab_lt
      ((hpath ω).continuousOn.mono hab_U) hndz
      fun p k hk ↦ hgrid _ (Set.mem_iUnion.2 ⟨p, k, hk, rfl⟩)
    exact tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨p₀, fun p hp ↦ by simp [S_nat, hp₀ p hp]⟩)
  have hmct := lintegral_tendsto_of_tendsto_of_monotone hS_meas hS_mono hS_tend
  let step : ℕ → ℝ := fun p ↦ (b - a) / (2 ^ p : ℝ)
  let q : ℕ → ℕ → ℝ := fun p k ↦ (step p)⁻¹ *
    (P {ω | Y (dyadicGridPoint a b p k) ω * Y (dyadicGridPoint a b p (k + 1)) ω < 0}).toReal
  have hlint_eq : ∀ p, ∫⁻ ω, S_nat p ω ∂P =
      ENNReal.ofReal (∑ k ∈ Finset.range (2 ^ p), step p * q p k) := fun p ↦ by
    have hstep_pos : 0 < step p := div_pos (sub_pos.2 hab_lt) (by positivity)
    have hterm_meas : ∀ k, AEMeasurable
        (fun ω ↦ if Y (dyadicGridPoint a b p k) ω * Y (dyadicGridPoint a b p (k + 1)) ω < 0
          then (1 : ℝ≥0∞) else 0) P := fun k ↦
      (measurable_const.piecewise measurableSet_Iio measurable_const).comp_aemeasurable
        ((hY.aemeasurable (dyadicGridPoint a b p k)).mul
          (hY.aemeasurable (dyadicGridPoint a b p (k + 1))))
    have hpt : ∀ ω, S_nat p ω = ∑ k ∈ Finset.range (2 ^ p),
        if Y (dyadicGridPoint a b p k) ω * Y (dyadicGridPoint a b p (k + 1)) ω < 0
          then (1 : ℝ≥0∞) else 0 := fun ω ↦ by
      simp only [S_nat, dyadicSignChanges_def, Nat.cast_sum]; congr 1 with k; split_ifs <;> simp
    simp_rw [hpt]; rw [lintegral_finsetSum' _ fun k _ ↦ hterm_meas k]
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg hstep_pos.le (mul_nonneg (inv_nonneg.2 hstep_pos.le) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (∫⁻ ω, if Y (dyadicGridPoint a b p k) ω * Y (dyadicGridPoint a b p (k + 1)) ω < 0
      then (1 : ℝ≥0∞) else 0 ∂P) = ENNReal.ofReal (step p * ((step p)⁻¹ * _))
    rw [← mul_assoc, mul_inv_cancel₀ hstep_pos.ne', one_mul,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
    let E : Set Ω :=
      {ω | Y (dyadicGridPoint a b p k) ω * Y (dyadicGridPoint a b p (k + 1)) ω < 0}
    have hE_null : NullMeasurableSet E P :=
      ((hY.aemeasurable (dyadicGridPoint a b p k)).mul
        (hY.aemeasurable (dyadicGridPoint a b p (k + 1)))).nullMeasurable measurableSet_Iio
    rw [show (fun ω ↦ if Y (dyadicGridPoint a b p k) ω * Y (dyadicGridPoint a b p (k + 1)) ω < 0
          then (1 : ℝ≥0∞) else 0) = E.indicator (fun _ ↦ 1) by
        ext ω
        by_cases h : Y (dyadicGridPoint a b p k) ω * Y (dyadicGridPoint a b p (k + 1)) ω < 0
        · rw [Set.indicator_of_mem h]; simp [h]
        · rw [Set.indicator_of_notMem h]; simp [h],
      lintegral_indicator₀ hE_null, setLIntegral_one]
  exact tendsto_nhds_unique hmct
    (((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_dyadic_riemann_sum_1d hab_lt hcont_k1
        (tendsto_sheppard_diffQuotient_kacRiceDensity1 hab_lt hY hmean hr hU hab_U hcov_reg
          hdet))).congr fun p ↦ (hlint_eq p).symm)

/-- **First-moment 1D Kac–Rice integrability**: under the hypotheses of
`lintegral_ncard_zeroSet_Icc_eq`, the zero count `ω ↦ (Set.ncard {t ∈ [a, b] | Y t ω = 0} : ℝ)`
is `P`-integrable. -/
theorem integrable_ncard_zeroSet_Icc {a b : ℝ} (hab : a ≤ b) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    Integrable (fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ)) P := by
  refine ⟨((by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ)).comp_aemeasurable
    (aemeasurable_ncard_zeroSet_Icc hab hY hmean hr hU hab_U hpath hcov_reg
      hdet)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [show ∀ ω, ‖(Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ)‖ₑ =
    (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ≥0∞) from fun _ ↦ by simp]
  rw [lintegral_ncard_zeroSet_Icc_eq hab hY hmean hr hU hab_U hpath hcov_reg hdet]
  exact ENNReal.ofReal_lt_top

/-- **First-moment 1D Kac–Rice theorem**: for a centered `C²` Gaussian process `Y` on an open
neighborhood `U ⊇ [a, b]` (`a ≤ b`) with `0 < det (kacCovPair r s)` on `[a, b]`,
`∫ ω, (Set.ncard {t ∈ [a, b] | Y t ω = 0} : ℝ) ∂P = ∫ s in a..b, kacRiceDensity1 r s`. -/
theorem integral_ncard_zeroSet_Icc_eq {a b : ℝ} (hab : a ≤ b) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∫ ω, (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ) ∂P = ∫ s in a..b, kacRiceDensity1 r s := by
  have hint := integrable_ncard_zeroSet_Icc hab hY hmean hr hU hab_U hpath hcov_reg hdet
  have hofReal : ENNReal.ofReal (∫ ω, (Set.ncard {t ∈ Set.Icc a b | Y t ω = 0} : ℝ) ∂P) =
      ENNReal.ofReal (∫ s in a..b, kacRiceDensity1 r s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
      ← lintegral_ncard_zeroSet_Icc_eq hab hY hmean hr hU hab_U hpath hcov_reg hdet]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_natCast _
  have hcongr := congrArg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab fun s _ ↦
      kacRiceDensity1_nonneg r s)] at hcongr

end Moments

/-- For any finite-dimensional real inner product space `E` and curve `φ : ℝ → E`, the linear
process `Y t ω = ⟪φ t, ω⟫` under `stdGaussian E` is a centered Gaussian process with covariance
`∫ ω, ⟪φ s, ω⟫ * ⟪φ t, ω⟫ ∂stdGaussian E = ⟪φ s, φ t⟫`. -/
theorem isGaussianProcess_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : ℝ → E) :
    IsGaussianProcess (fun t ω ↦ ⟪φ t, ω⟫) (stdGaussian E) ∧
      (∀ t, ∫ ω, ⟪φ t, ω⟫ ∂stdGaussian E = 0) ∧
      (∀ s t, ⟪φ s, φ t⟫ = ∫ ω, ⟪φ s, ω⟫ * ⟪φ t, ω⟫ ∂stdGaussian E) := by
  have hgp : IsGaussianProcess (fun t ω ↦ ⟪φ t, ω⟫) (stdGaussian E) :=
    ⟨fun I ↦ IsGaussian.hasGaussianLaw_id.map
      (ContinuousLinearMap.pi fun t : I ↦ innerSL ℝ (φ t.val))⟩
  have hmean : ∀ t, ∫ ω, ⟪φ t, ω⟫ ∂stdGaussian E = 0 :=
    fun t ↦ integral_strongDual_stdGaussian (innerSL ℝ (φ t))
  refine ⟨hgp, hmean, fun s t ↦ ?_⟩
  have hcov := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id (φ s) (φ t)
  simpa [covarianceBilin_stdGaussian, integral_id_stdGaussian, innerSL_apply_apply ℝ] using hcov

/-- Concrete non-vacuity witness for `integral_ncard_zeroSet_Icc_eq`: the stationary cosine wave
`Y t ω = ω 0 * cos t + ω 1 * sin t` under `stdGaussian (EuclideanSpace ℝ (Fin 2))` satisfies all
hypotheses on `[0, π]` with `kacRiceDensity1 r s = π⁻¹` and expected zero count equal to `1`. -/
theorem exists_integral_ncard_zeroSet_cos_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (Y : ℝ → Ω → ℝ)
      (r : ℝ → ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsGaussianProcess Y P ∧ (∀ t, ∫ ω, Y t ω ∂P = 0) ∧
        (∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) ∧
        (∀ s ∈ Set.Icc 0 Real.pi, 0 < (kacCovPair r s).det) ∧
        (∫ s in (0 : ℝ)..Real.pi, kacRiceDensity1 r s) = 1 ∧
        (∫ ω, (Set.ncard {t ∈ Set.Icc 0 Real.pi | Y t ω = 0} : ℝ) ∂P) = 1 := by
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
      have hd : HasDerivAt (fun v ↦ Real.cos (u - v)) (Real.sin (u - s)) s := by
        simpa using ((hasDerivAt_const s u).sub (hasDerivAt_id s)).cos
      exact hd.deriv
    have hd2 : HasDerivAt (fun u ↦ Real.sin (u - s)) (Real.cos (s - s)) s := by
      simpa using ((hasDerivAt_id s).sub_const s).sin
    rw [r11_def]; change deriv (fun u ↦ deriv (fun v ↦ Real.cos (u - v)) s) s = 1
    simp_rw [hd01]; rw [hd2.deriv, sub_self, Real.cos_zero]
  have hdet : ∀ s, (kacCovPair r s).det = 1 := fun s ↦ by
    rw [det_kacCovPair, hr10_s, hr11_s]; simp [r]
  have hk1 : ∀ s, kacRiceDensity1 r s = Real.pi⁻¹ := fun s ↦ by
    have hrs : 0 < r s s := by simp [r]
    rw [kacRiceDensity1_eq hrs (by rw [hdet]; exact one_pos), hdet]; simp [r]
  have hint_k1 : (∫ s in (0 : ℝ)..Real.pi, kacRiceDensity1 r s) = 1 := by
    simp_rw [hk1]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_inv_cancel₀ Real.pi_ne_zero]
  have hpath : ∀ ω : EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 2 (Y · ω) Set.univ := fun ω ↦ by
    have heq : (Y · ω) = fun t ↦ ω.ofLp 0 * Real.cos t + ω.ofLp 1 * Real.sin t := by
      ext t; simp [Y, φ, PiLp.inner_apply, Fin.sum_univ_two]
    rw [heq]; exact ContDiff.contDiffOn (by fun_prop)
  have hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (Set.univ ×ˢ Set.univ) := by
    have heq : Function.uncurry r = fun p : ℝ × ℝ ↦ Real.cos (p.1 - p.2) := by ext ⟨s, t⟩; rfl
    rw [heq]; exact ContDiff.contDiffOn (by fun_prop)
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance,
    stdGaussian (EuclideanSpace ℝ (Fin 2)), Y, r, inferInstance, hgp, hmean, hr,
    fun s _ ↦ by rw [hdet]; exact one_pos, hint_k1, ?_⟩
  rw [integral_ncard_zeroSet_Icc_eq Real.pi_pos.le hgp hmean hr isOpen_univ (Set.subset_univ _)
    hpath hcov_reg (fun s _ ↦ by rw [hdet]; exact one_pos), hint_k1]

end ProbabilityTheory

end
