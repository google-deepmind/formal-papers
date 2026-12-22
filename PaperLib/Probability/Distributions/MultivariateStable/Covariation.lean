module

public import PaperLib.Probability.Distributions.MultivariateStable.SymmetricStable

import PaperLib.Analysis.SpecialFunctions.RieszMellin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Covariation Theory for Multivariate Symmetric $\alpha$-Stable Random Vectors

This module develops covariation theory under standard Lean axioms for multivariate symmetric
$\alpha$-stable ($S\alpha S$) random vectors with stability index $\alpha \in (1, 2]$. It
establishes second-difference bounds for $x \mapsto |x|^\alpha$, defines spectral covariation,
the empirical scale power, covariation, normalized covariation, and the covariation norm, and
proves the three-way equivalence between spectral covariation, the directional derivative of the
spectral scale exponent, and the fractional-moment ratio for all $q \in [1, \alpha)$.

## Main definitions

- `PaperLib.ProbabilityTheory.spectralCovariation`,
  `PaperLib.ProbabilityTheory.stableScalePow`,
  `PaperLib.ProbabilityTheory.covariation`,
  `PaperLib.ProbabilityTheory.normCovariation`,
  `PaperLib.ProbabilityTheory.covariationNorm`: spectral covariation, scale power, covariation,
  normalized covariation, and covariation norm.

## Main results

- `PaperLib.ProbabilityTheory.abs_add_add_abs_sub_sub_two_abs_nonneg`,
  `PaperLib.ProbabilityTheory.abs_add_add_abs_sub_sub_two_abs_le_of_two_mul_lt`,
  `PaperLib.ProbabilityTheory.abs_add_add_abs_sub_sub_two_abs_le`: symmetric second-difference
  bounds for $x \mapsto |x|^\alpha$ with $\alpha \in (1, 2)$.
- `PaperLib.ProbabilityTheory.hasDerivAt_spectralScaleExponent_add`,
  `PaperLib.ProbabilityTheory.hasDerivAt_spectralScaleExponent_add_one`,
  `PaperLib.ProbabilityTheory.integral_mul_sin_eq_spectralCovariation`,
  `PaperLib.ProbabilityTheory.IsMultivariateSAS.integrable_inner_mul_signedPower`,
  `PaperLib.ProbabilityTheory.IsMultivariateSAS.integral_abs_inner_rpow_pos`,
  `PaperLib.ProbabilityTheory.spectralCovariation_eq_moment_ratio`,
  `PaperLib.ProbabilityTheory.covariation_eq_spectralCovariation`,
  `PaperLib.ProbabilityTheory.normCovariation_eq_spectralCovariation_div`,
  `PaperLib.ProbabilityTheory.covariationNorm_eq_spectralScaleExponent`: three-way equivalence
  between spectral, derivative, and fractional-moment covariations.

## References

- G. Samorodnitsky and M. S. Taqqu, *Stable Non-Gaussian Random Processes*, Chapman & Hall/CRC,
  2017. DOI: 10.1201/9780203738818.
- G. Miller, *Properties of Certain Symmetric Stable Distributions*, J. Multivariate Anal. 8
  (1978), 346–360. DOI: 10.1016/0047-259x(78)90058-1.
- S. J. Press, *Multivariate Stable Distributions*, J. Multivariate Anal. 2 (1972), 444–462.
  DOI: 10.1016/0047-259x(72)90038-3.
* Prashant Giri, Aleksandra Grzesiek, Wojciech Żuławiński, S. Sundar, Agnieszka Wyłomańska, *The
  modified Yule-Walker method for multidimensional infinite-variance periodic autoregressive
  model of order 1*, arXiv:2308.11293 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

private lemma signedPower_one_left (a : ℝ) : signedPower 1 a = 1 := by
  rw [signedPower_def]; simp [Real.sign_one]

private lemma signedPower_neg_one_left (a : ℝ) : signedPower (-1) a = -1 := by
  rw [signedPower_def]; simp [Real.sign_neg]

/-! ### Symmetric Second-Difference Bounds -/

section SecondDifference

/-- For `1 ≤ α`, the symmetric second difference of `t ↦ |t| ^ α` is nonnegative. -/
theorem abs_add_add_abs_sub_sub_two_abs_nonneg {α : ℝ} (hα : 1 ≤ α) (x y : ℝ) :
    0 ≤ |x + y| ^ α + |x - y| ^ α - 2 * |x| ^ α := by
  have hα0 : 0 ≤ α := by linarith
  have htri : |x| ≤ (1 / 2 : ℝ) * |x + y| + (1 / 2 : ℝ) * |x - y| := by
    have h2 : 2 * |x| ≤ |x + y| + |x - y| := by
      calc 2 * |x| = |2 * x| := by rw [abs_mul, abs_two]
        _ = |(x + y) + (x - y)| := by ring_nf
        _ ≤ |x + y| + |x - y| := abs_add_le _ _
    linarith
  have hpow := Real.rpow_le_rpow (abs_nonneg x) htri hα0
  have hconv : ((1 / 2 : ℝ) * |x + y| + (1 / 2 : ℝ) * |x - y|) ^ α ≤
      (1 / 2 : ℝ) * |x + y| ^ α + (1 / 2 : ℝ) * |x - y| ^ α := by
    simpa [smul_eq_mul] using (convexOn_rpow hα).2 (mem_Ici.mpr (abs_nonneg (x + y)))
      (mem_Ici.mpr (abs_nonneg (x - y))) (by norm_num) (by norm_num) (by norm_num)
  linarith [hpow.trans hconv]

private lemma abs_add_add_abs_sub_eq_abs_abs {α x y : ℝ} (hxy : 2 * |y| < |x|) :
    |x + y| ^ α + |x - y| ^ α = (|x| + |y|) ^ α + (|x| - |y|) ^ α := by
  have hy_lt : |y| < |x| := by linarith [abs_nonneg y]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith [abs_of_nonneg hx, abs_of_nonneg hy])]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy] at hy_lt ⊢
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring_nf
  · rw [abs_of_nonpos hx, abs_of_nonneg hy] at hy_lt ⊢
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring_nf
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at hy_lt ⊢
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring_nf

/-- Sharp quadratic second-difference bound for `t ↦ |t| ^ α` when `1 < α < 2` and
`2 * |y| < |x|`. -/
theorem abs_add_add_abs_sub_sub_two_abs_le_of_two_mul_lt {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {x y : ℝ} (hxy : 2 * |y| < |x|) :
    |x + y| ^ α + |x - y| ^ α - 2 * |x| ^ α ≤
      α * (α - 1) * 2 ^ (2 - α) * |x| ^ (α - 2) * |y| ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp; linarith
  let a : ℝ := |x|
  let b : ℝ := |y|
  have hb_pos : 0 < b := abs_pos.mpr hy
  have ha_pos : 0 < a := by dsimp [a, b] at *; linarith
  have ha2_pos : 0 < a / 2 := half_pos ha_pos
  rw [abs_add_add_abs_sub_eq_abs_abs hxy]
  let φ : ℝ → ℝ := fun t ↦ (a + t * b) ^ α + (a - t * b) ^ α
  let φ' : ℝ → ℝ := fun t ↦ α * b * ((a + t * b) ^ (α - 1) - (a - t * b) ^ (α - 1))
  let φ'' : ℝ → ℝ := fun t ↦
    α * (α - 1) * b ^ 2 * ((a + t * b) ^ (α - 2) + (a - t * b) ^ (α - 2))
  have hplus_ge : ∀ t ∈ Icc (0 : ℝ) 1, a / 2 < a + t * b := fun t ht ↦ by
    nlinarith [mul_nonneg ht.1 hb_pos.le]
  have hminus_ge : ∀ t ∈ Icc (0 : ℝ) 1, a / 2 < a - t * b := fun t ht ↦ by
    have : t * b ≤ b := mul_le_of_le_one_left hb_pos.le ht.2
    change 2 * b < a at hxy; linarith
  have hderiv1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (a + s * b) ^ α)
        (α * (a + t * b) ^ (α - 1) * b) t :=
      ((((hasDerivAt_id t).mul_const b).const_add a).rpow_const (p := α)
        (Or.inl (ha2_pos.trans (hplus_ge t ht)).ne')).congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (a - s * b) ^ α)
        (α * (a - t * b) ^ (α - 1) * (-b)) t :=
      ((((hasDerivAt_id t).mul_const b).const_sub a).rpow_const (p := α)
        (Or.inl (ha2_pos.trans (hminus_ge t ht)).ne')).congr_deriv (by simp; ring)
    convert h1.add h2 using 1
    dsimp [φ']; ring
  have hderiv2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (a + s * b) ^ (α - 1))
        ((α - 1) * (a + t * b) ^ (α - 2) * b) t := by
      refine ((((hasDerivAt_id t).mul_const b).const_add a).rpow_const (p := α - 1)
        (Or.inl (ha2_pos.trans (hplus_ge t ht)).ne')).congr_deriv ?_
      simp [show α - 1 - 1 = α - 2 by ring]; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (a - s * b) ^ (α - 1))
        ((α - 1) * (a - t * b) ^ (α - 2) * (-b)) t := by
      refine ((((hasDerivAt_id t).mul_const b).const_sub a).rpow_const (p := α - 1)
        (Or.inl (ha2_pos.trans (hminus_ge t ht)).ne')).congr_deriv ?_
      simp [show α - 1 - 1 = α - 2 by ring]; ring
    convert (h1.sub h2).const_mul (α * b) using 1
    dsimp [φ'']; ring
  let M : ℝ := 2 * α * (α - 1) * (a / 2) ^ (α - 2) * b ^ 2
  have hφ'_le : ∀ t ∈ Icc (0 : ℝ) 1, φ' t ≤ M * t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [φ']
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ' φ'' ht_pos
      (fun s hs ↦ (hderiv2 s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv2 s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    have hc_le : φ'' c ≤ M := by
      have hp : (a + c * b) ^ (α - 2) ≤ (a / 2) ^ (α - 2) :=
        Real.rpow_le_rpow_of_nonpos ha2_pos
          (hplus_ge c ⟨hc.1.le, hc.2.le.trans ht.2⟩).le (by linarith)
      have hm : (a - c * b) ^ (α - 2) ≤ (a / 2) ^ (α - 2) :=
        Real.rpow_le_rpow_of_nonpos ha2_pos
          (hminus_ge c ⟨hc.1.le, hc.2.le.trans ht.2⟩).le (by linarith)
      have hbc : 0 ≤ α * (α - 1) * b ^ 2 := by positivity
      dsimp [φ'', M]; nlinarith
    have hφ'0 : φ' 0 = 0 := by simp [φ']
    rw [hφ'0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hslope
    nlinarith
  let ψ : ℝ → ℝ := fun t ↦ φ t - (M / 2) * t ^ 2
  have hψ_anti : AntitoneOn ψ (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hderiv1 t ht).continuousAt.continuousWithinAt.sub
        (continuous_const.mul (continuous_pow 2)).continuousWithinAt)
      (fun t ht ↦ by
        have hq : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2) (M * t) t :=
          ((hasDerivAt_pow 2 t).const_mul (M / 2)).congr_deriv (by ring)
        exact ((hderiv1 t (interior_subset ht)).sub hq).hasDerivWithinAt.mono interior_subset)
      (fun t ht ↦ sub_nonpos.mpr (hφ'_le t (interior_subset ht)))
  have hle : ψ 1 ≤ ψ 0 := hψ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hM_half : M / 2 = α * (α - 1) * 2 ^ (2 - α) * a ^ (α - 2) * b ^ 2 := by
    have hhalf : (a / 2) ^ (α - 2) = 2 ^ (2 - α) * a ^ (α - 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow ha_pos.le (inv_nonneg.mpr two_pos.le),
        Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_sub, mul_comm]
    dsimp [M]; rw [hhalf]; ring
  have hψ1 : ψ 1 = (a + b) ^ α + (a - b) ^ α - M / 2 := by simp [ψ, φ]
  have hψ0 : ψ 0 = 2 * a ^ α := by simp [ψ, φ]; ring
  rw [hψ1, hψ0, hM_half] at hle
  simpa [a, b] using show (a + b) ^ α + (a - b) ^ α - 2 * a ^ α ≤
    α * (α - 1) * 2 ^ (2 - α) * a ^ (α - 2) * b ^ 2 by linarith

/-- Global uniform second-difference bound for `t ↦ |t| ^ α` when `1 < α < 2`. -/
theorem abs_add_add_abs_sub_sub_two_abs_le {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (x y : ℝ) :
    |x + y| ^ α + |x - y| ^ α - 2 * |x| ^ α ≤ 2 * 3 ^ α * |y| ^ α := by
  have hα0 : 0 ≤ α := by linarith
  by_cases hxy : |x| ≤ 2 * |y|
  · have hp := Real.rpow_le_rpow (abs_nonneg _)
      ((abs_add_le x y).trans (show |x| + |y| ≤ 3 * |y| by linarith)) hα0
    have hm := Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub x y).trans (show |x| + |y| ≤ 3 * |y| by linarith)) hα0
    rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at hp hm
    linarith [Real.rpow_nonneg (abs_nonneg x) α]
  · push Not at hxy
    rcases eq_or_ne y 0 with rfl | hy
    · simp [Real.zero_rpow (by linarith : α ≠ 0)]
      linarith [Real.rpow_nonneg (abs_nonneg x) α]
    have hy_pos : 0 < |y| := abs_pos.mpr hy
    have hq := abs_add_add_abs_sub_sub_two_abs_le_of_two_mul_lt hα1 hα2 hxy
    have hpow_le := Real.rpow_le_rpow_of_nonpos (by positivity) hxy.le (by linarith : α - 2 ≤ 0)
    have h2 : (2 : ℝ) ^ (2 - α) * 2 ^ (α - 2) = 1 := by
      rw [← Real.rpow_add two_pos, show (2 - α) + (α - 2) = 0 by ring, Real.rpow_zero]
    have hy2 : |y| ^ (α - 2) * |y| ^ 2 = |y| ^ α := by
      rw [← Real.rpow_natCast |y| 2, ← Real.rpow_add hy_pos]; ring_nf
    have hstep : α * (α - 1) * 2 ^ (2 - α) * |x| ^ (α - 2) * |y| ^ 2 ≤
        α * (α - 1) * |y| ^ α := by
      calc α * (α - 1) * 2 ^ (2 - α) * |x| ^ (α - 2) * |y| ^ 2
          ≤ α * (α - 1) * 2 ^ (2 - α) * (2 * |y|) ^ (α - 2) * |y| ^ 2 := by gcongr
        _ = α * (α - 1) * ((2 : ℝ) ^ (2 - α) * 2 ^ (α - 2)) *
              (|y| ^ (α - 2) * |y| ^ 2) := by rw [Real.mul_rpow two_pos.le hy_pos.le]; ring
        _ = α * (α - 1) * |y| ^ α := by rw [h2, hy2, mul_one]
    have h3 : (1 : ℝ) ≤ 3 ^ α := Real.one_le_rpow (by norm_num) hα0
    exact hq.trans (hstep.trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (Real.rpow_nonneg hy_pos.le _)))

end SecondDifference

/-! ### Spectral Covariation, Scale Power, Covariation, and Covariation Norm -/

section Definitions

variable {ι : Type*} [Fintype ι]

/-- Spectral covariation of directions `u` and `v` with respect to a spectral measure `Γ` on
the Euclidean unit sphere: `∫ s, ⟪u, s.1⟫ * signedPower ⟪v, s.1⟫ (α - 1) ∂Γ`. -/
def spectralCovariation (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1))
    (u v : EuclideanSpace ℝ ι) : ℝ :=
  ∫ s, ⟪u, s.val⟫ * signedPower ⟪v, s.val⟫ (α - 1) ∂Γ

/-- Definitional expansion of `PaperLib.ProbabilityTheory.spectralCovariation`. -/
theorem spectralCovariation_def (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1))
    (u v : EuclideanSpace ℝ ι) :
    spectralCovariation α Γ u v = ∫ s, ⟪u, s.val⟫ * signedPower ⟪v, s.val⟫ (α - 1) ∂Γ := by rfl

/-- For `1 ≤ α` and finite `Γ`, the spectral covariation integrand is `Γ`-integrable. -/
theorem integrable_spectralCovariation {α : ℝ} (hα : 1 ≤ α)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) [IsFiniteMeasure Γ]
    (u v : EuclideanSpace ℝ ι) :
    Integrable (fun s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      ⟪u, s.val⟫ * signedPower ⟪v, s.val⟫ (α - 1)) Γ := by
  have hmeas : AEStronglyMeasurable (fun s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      ⟪u, s.val⟫ * signedPower ⟪v, s.val⟫ (α - 1)) Γ :=
    ((continuous_const.inner continuous_subtypeVal).measurable.mul
      ((measurable_signedPower (α - 1)).comp
        (continuous_const.inner continuous_subtypeVal).measurable)).aestronglyMeasurable
  refine (integrable_const (‖u‖ * ‖v‖ ^ (α - 1))).mono' hmeas (ae_of_all Γ fun s ↦ ?_)
  have hs1 : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (by simpa [hs1] using abs_real_inner_le_norm u s.val)
    ((abs_signedPower_le (sub_nonneg.mpr hα) _).trans (Real.rpow_le_rpow (abs_nonneg _)
      (by simpa [hs1] using abs_real_inner_le_norm v s.val) (sub_nonneg.mpr hα)))
    (abs_nonneg _) (norm_nonneg u)

/-- For `0 < α`, `spectralCovariation α Γ u u = spectralScaleExponent α Γ u`. -/
theorem spectralCovariation_self {α : ℝ} (hα : 0 < α)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) (u : EuclideanSpace ℝ ι) :
    spectralCovariation α Γ u u = spectralScaleExponent α Γ u := by
  rw [spectralCovariation_def, spectralScaleExponent_def]
  exact integral_congr_ae (ae_of_all Γ fun s ↦ mul_signedPower_sub_one hα ⟪u, s.val⟫)

/-- `spectralCovariation` vanishes when the first direction is `0`. -/
@[simp]
theorem spectralCovariation_zero_left (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) (v : EuclideanSpace ℝ ι) :
    spectralCovariation α Γ 0 v = 0 := by simp [spectralCovariation]

/-- `spectralCovariation` vanishes when the second direction is `0`. -/
@[simp]
theorem spectralCovariation_zero_right (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) (u : EuclideanSpace ℝ ι) :
    spectralCovariation α Γ u 0 = 0 := by simp [spectralCovariation]

/-- Additivity of `spectralCovariation` in the first direction when `1 ≤ α` and `Γ` is finite. -/
theorem spectralCovariation_add_left {α : ℝ} (hα : 1 ≤ α)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) [IsFiniteMeasure Γ]
    (u₁ u₂ v : EuclideanSpace ℝ ι) :
    spectralCovariation α Γ (u₁ + u₂) v =
      spectralCovariation α Γ u₁ v + spectralCovariation α Γ u₂ v := by
  rw [spectralCovariation_def, spectralCovariation_def, spectralCovariation_def,
    ← integral_add (integrable_spectralCovariation hα Γ u₁ v)
      (integrable_spectralCovariation hα Γ u₂ v)]
  exact integral_congr_ae (ae_of_all Γ fun s ↦ by dsimp only; rw [inner_add_left]; ring)

/-- Linearity with respect to scalar multiplication in the first direction. -/
theorem spectralCovariation_smul_left (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1))
    (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    spectralCovariation α Γ (c • u) v = c * spectralCovariation α Γ u v := by
  rw [spectralCovariation_def, spectralCovariation_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all Γ fun s ↦ by
    dsimp only; rw [inner_smul_left, RCLike.conj_to_real]; ring)

/-- Signed-power homogeneity in the second direction. -/
theorem spectralCovariation_smul_right (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1))
    (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    spectralCovariation α Γ u (c • v) =
      signedPower c (α - 1) * spectralCovariation α Γ u v := by
  rw [spectralCovariation_def, spectralCovariation_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all Γ fun s ↦ by
    dsimp only; rw [inner_smul_left, RCLike.conj_to_real, signedPower_mul]; ring)

/-- Negating the first direction negates `spectralCovariation`. -/
@[simp]
theorem spectralCovariation_neg_left (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) (u v : EuclideanSpace ℝ ι) :
    spectralCovariation α Γ (-u) v = -spectralCovariation α Γ u v := by
  simpa using spectralCovariation_smul_left α Γ (-1) u v

/-- Negating the second direction negates `spectralCovariation`. -/
@[simp]
theorem spectralCovariation_neg_right (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) (u v : EuclideanSpace ℝ ι) :
    spectralCovariation α Γ u (-v) = -spectralCovariation α Γ u v := by
  have hneg : (-v : EuclideanSpace ℝ ι) = (-1 : ℝ) • v := by simp
  rw [hneg, spectralCovariation_smul_right, signedPower_neg_one_left, neg_one_mul]

end Definitions

section EmpiricalDefinitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The empirical scale power `σ_Y^α = -log (Re E[exp (i Y)])` of a real random variable `Y`. -/
def stableScalePow (P : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  -Real.log ((charFun (P.map Y) 1).re)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.stableScalePow`. -/
theorem stableScalePow_def (P : Measure Ω) (Y : Ω → ℝ) :
    stableScalePow P Y = -Real.log ((charFun (P.map Y) 1).re) := by rfl

/-- `stableScalePow` is invariant under `P`-almost-everywhere equality. -/
theorem stableScalePow_congr_ae {P : Measure Ω} {Y Y' : Ω → ℝ} (hY : Y =ᵐ[P] Y') :
    stableScalePow P Y = stableScalePow P Y' := by
  rw [stableScalePow_def, stableScalePow_def, Measure.map_congr hY]

/-- For a projection `ω ↦ ⟪u, Z ω⟫` of a multivariate `SαS` random vector, `stableScalePow`
equals `spectralScaleExponent α Γ u`. -/
theorem stableScalePow_inner_eq {ι : Type*} [Fintype ι] {P : Measure Ω} {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)} {Z : Ω → EuclideanSpace ℝ ι}
    (h : IsMultivariateSAS P α Γ Z) (u : EuclideanSpace ℝ ι) :
    stableScalePow P (fun ω ↦ ⟪u, Z ω⟫) = spectralScaleExponent α Γ u := by
  rw [stableScalePow_def, h.charFun_inner u 1, Complex.ofReal_re, Real.log_exp]; simp

/-- The covariation of two real random variables `X` and `Y` under `P`, defined via the `q = 1`
signed-moment ratio `((∫ X * sign(Y) dP) * stableScalePow P Y) / (∫ |Y| dP)`. -/
def covariation (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ((∫ ω, X ω * Real.sign (Y ω) ∂P) * stableScalePow P Y) / ∫ ω, |Y ω| ∂P

/-- Definitional expansion of `PaperLib.ProbabilityTheory.covariation`. -/
theorem covariation_def (P : Measure Ω) (X Y : Ω → ℝ) :
    covariation P X Y =
      ((∫ ω, X ω * Real.sign (Y ω) ∂P) * stableScalePow P Y) / ∫ ω, |Y ω| ∂P := by rfl

/-- `covariation` is invariant under `P`-almost-everywhere equality in both arguments. -/
theorem covariation_congr_ae {P : Measure Ω} {X X' Y Y' : Ω → ℝ}
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    covariation P X Y = covariation P X' Y' := by
  rw [covariation_def, covariation_def]
  refine congrArg₂ (· / ·) (congrArg₂ (· * ·) (integral_congr_ae ?_)
    (stableScalePow_congr_ae hY)) (integral_congr_ae ?_)
  · filter_upwards [hX, hY] with ω hx hy; rw [hx, hy]
  · filter_upwards [hY] with ω hy; rw [hy]

/-- The normalized covariation `covariation P X Y / stableScalePow P Y`, equal to `0` when
`stableScalePow P Y = 0`. -/
def normCovariation (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  covariation P X Y / stableScalePow P Y

/-- Definitional expansion of `PaperLib.ProbabilityTheory.normCovariation`. -/
theorem normCovariation_def (P : Measure Ω) (X Y : Ω → ℝ) :
    normCovariation P X Y = covariation P X Y / stableScalePow P Y := by rfl

/-- `normCovariation` is invariant under `P`-almost-everywhere equality in both arguments. -/
theorem normCovariation_congr_ae {P : Measure Ω} {X X' Y Y' : Ω → ℝ}
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    normCovariation P X Y = normCovariation P X' Y' := by
  rw [normCovariation_def, normCovariation_def, covariation_congr_ae hX hY,
    stableScalePow_congr_ae hY]

/-- When `stableScalePow P Y ≠ 0`, `normCovariation P X Y` simplifies to the signed-moment ratio
`(∫ ω, X ω * Real.sign (Y ω) ∂P) / ∫ ω, |Y ω| ∂P`. -/
theorem normCovariation_eq_div_integral_abs {P : Measure Ω} {X Y : Ω → ℝ}
    (hY : stableScalePow P Y ≠ 0) :
    normCovariation P X Y = (∫ ω, X ω * Real.sign (Y ω) ∂P) / ∫ ω, |Y ω| ∂P := by
  rw [normCovariation_def, covariation_def, div_right_comm, mul_div_cancel_right₀ _ hY]

/-- When `stableScalePow P Y = 0`, `normCovariation P X Y = 0`. -/
theorem normCovariation_eq_zero_of_scale_zero {P : Measure Ω} {X Y : Ω → ℝ}
    (hY : stableScalePow P Y = 0) :
    normCovariation P X Y = 0 := by simp [normCovariation, hY]

/-- The covariation norm `(covariation P X X) ^ α⁻¹`. -/
def covariationNorm (α : ℝ) (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  (covariation P X X) ^ α⁻¹

/-- Definitional expansion of `PaperLib.ProbabilityTheory.covariationNorm`. -/
theorem covariationNorm_def (α : ℝ) (P : Measure Ω) (X : Ω → ℝ) :
    covariationNorm α P X = (covariation P X X) ^ α⁻¹ := by rfl

/-- `covariationNorm` is invariant under `P`-almost-everywhere equality. -/
theorem covariationNorm_congr_ae {α : ℝ} {P : Measure Ω} {X X' : Ω → ℝ} (hX : X =ᵐ[P] X') :
    covariationNorm α P X = covariationNorm α P X' := by
  rw [covariationNorm_def, covariationNorm_def, covariation_congr_ae hX hX]

end EmpiricalDefinitions

/-! ### Three-Way Equivalence of Covariation Representations -/

section Equivalence

variable {ι : Type*} [Fintype ι]

private lemma integrable_abs_inner_rpow_of_finite {α : ℝ} (hα : 0 ≤ α)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) [IsFiniteMeasure Γ]
    (θ : EuclideanSpace ℝ ι) :
    Integrable (fun s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ |⟪θ, s.val⟫| ^ α) Γ := by
  have hmeas : AEStronglyMeasurable
      (fun s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ |⟪θ, s.val⟫| ^ α) Γ :=
    (((continuous_const.inner continuous_subtypeVal).abs).rpow_const
      (fun _ ↦ Or.inr hα)).aestronglyMeasurable
  refine (integrable_const (‖θ‖ ^ α)).mono' hmeas (ae_of_all Γ fun s ↦ ?_)
  have hs1 : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _)
    (by simpa [hs1] using abs_real_inner_le_norm θ s.val) hα

/-- Directional derivative of `θ₁ ↦ spectralScaleExponent α Γ (θ₁ • u + θ₂ • v)` at `θ₁ = 0`. -/
theorem hasDerivAt_spectralScaleExponent_add {α : ℝ} (hα : 1 < α)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) [IsFiniteMeasure Γ]
    (u v : EuclideanSpace ℝ ι) (θ₂ : ℝ) :
    HasDerivAt (fun θ₁ : ℝ ↦ spectralScaleExponent α Γ (θ₁ • u + θ₂ • v))
      (α * signedPower θ₂ (α - 1) * spectralCovariation α Γ u v) 0 := by
  let F : ℝ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun θ₁ s ↦
    |⟪θ₁ • u + θ₂ • v, s.val⟫| ^ α
  let F' : ℝ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun θ₁ s ↦
    α * signedPower (θ₁ * ⟪u, s.val⟫ + θ₂ * ⟪v, s.val⟫) (α - 1) * ⟪u, s.val⟫
  let B : ℝ := α * (‖u‖ + |θ₂| * ‖v‖) ^ (α - 1) * ‖u‖
  have hα0 : 0 ≤ α := by linarith
  have hα1 : 0 ≤ α - 1 := sub_nonneg.mpr hα.le
  have h_diff : ∀ᵐ s ∂Γ, ∀ θ₁ ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (F · s) (F' θ₁ s) θ₁ := by
    refine ae_of_all Γ fun s θ₁ _ ↦ ?_
    have hi : HasDerivAt (fun t : ℝ ↦ t * ⟪u, s.val⟫ + θ₂ * ⟪v, s.val⟫) ⟪u, s.val⟫ θ₁ := by
      simpa using ((hasDerivAt_id θ₁).mul_const ⟪u, s.val⟫).add_const (θ₂ * ⟪v, s.val⟫)
    refine ((hasDerivAt_abs_rpow hα _).comp θ₁ hi).congr_of_eventuallyEq ?_ |>.congr_deriv
      (by dsimp [F'])
    exact Eventually.of_forall fun t ↦ by
      dsimp [F]; rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
  have hF_meas : ∀ᶠ θ₁ in 𝓝 (0 : ℝ), AEStronglyMeasurable (F θ₁) Γ :=
    Eventually.of_forall fun _ ↦ (((continuous_const.inner continuous_subtypeVal).abs).rpow_const
      (fun _ ↦ Or.inr hα0)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 0) Γ :=
    (Measurable.mul (Measurable.const_mul ((measurable_signedPower (α - 1)).comp
      (Measurable.add (measurable_const.mul (continuous_const.inner
        continuous_subtypeVal).measurable)
      ((continuous_const.inner continuous_subtypeVal).measurable.const_mul θ₂))) α)
      (continuous_const.inner continuous_subtypeVal).measurable).aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂Γ, ∀ θ₁ ∈ Metric.ball (0 : ℝ) 1, ‖F' θ₁ s‖ ≤ B := by
    refine ae_of_all Γ fun s θ₁ hθ₁ ↦ ?_
    have hs1 : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
    have hθ_abs : |θ₁| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hθ₁
    have hu : |⟪u, s.val⟫| ≤ ‖u‖ := by simpa [hs1] using abs_real_inner_le_norm u s.val
    have hv : |⟪v, s.val⟫| ≤ ‖v‖ := by simpa [hs1] using abs_real_inner_le_norm v s.val
    have hsum : |θ₁ * ⟪u, s.val⟫ + θ₂ * ⟪v, s.val⟫| ≤ ‖u‖ + |θ₂| * ‖v‖ := by
      calc |θ₁ * ⟪u, s.val⟫ + θ₂ * ⟪v, s.val⟫| ≤ |θ₁| * |⟪u, s.val⟫| + |θ₂| * |⟪v, s.val⟫| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 1 * ‖u‖ + |θ₂| * ‖v‖ := by gcongr
        _ = ‖u‖ + |θ₂| * ‖v‖ := by ring
    dsimp [F', B]; simp only [abs_mul, abs_of_nonneg hα0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((abs_signedPower_le hα1 _).trans
      (Real.rpow_le_rpow (abs_nonneg _) hsum hα1)) hα0) hu (abs_nonneg _) (by positivity)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 one_pos)
    hF_meas (integrable_abs_inner_rpow_of_finite hα0 Γ ((0 : ℝ) • u + θ₂ • v)) hF'_meas h_bound
    (integrable_const B) h_diff).2
  simp_rw [spectralScaleExponent_def]
  refine hderiv.congr_deriv ?_
  rw [spectralCovariation_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all Γ fun s ↦ by
    dsimp [F']; rw [zero_mul, zero_add, signedPower_mul]; ring)

/-- Directional derivative of `θ₁ ↦ spectralScaleExponent α Γ (θ₁ • u + v)` at `θ₁ = 0`. -/
theorem hasDerivAt_spectralScaleExponent_add_one {α : ℝ} (hα : 1 < α)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) [IsFiniteMeasure Γ]
    (u v : EuclideanSpace ℝ ι) :
    HasDerivAt (fun θ₁ : ℝ ↦ spectralScaleExponent α Γ (θ₁ • u + v))
      (α * spectralCovariation α Γ u v) 0 := by
  simpa [signedPower_one_left] using hasDerivAt_spectralScaleExponent_add hα Γ u v 1

/-- Characteristic-derivative identity for multivariate `SαS` projections: for `1 < α` and
`0 < t`, `∫ ω, ⟪u, Z ω⟫ * Real.sin (t * ⟪v, Z ω⟫) ∂P =
α * spectralCovariation α Γ u v * t ^ (α - 1) * Real.exp (-(t ^ α * spectralScaleExponent α Γ v))`.
-/
theorem integral_mul_sin_eq_spectralCovariation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u v : EuclideanSpace ℝ ι) {t : ℝ} (ht : 0 < t) :
    ∫ ω, ⟪u, Z ω⟫ * Real.sin (t * ⟪v, Z ω⟫) ∂P =
      α * spectralCovariation α Γ u v * t ^ (α - 1) *
        Real.exp (-(t ^ α * spectralScaleExponent α Γ v)) := by
  let _ := h.isProbabilityMeasure
  let _ := h.isSymmetricSpectralMeasure.isFiniteMeasure
  let X : Ω → ℝ := fun ω ↦ ⟪u, Z ω⟫
  let Y : Ω → ℝ := fun ω ↦ ⟪v, Z ω⟫
  have hX_int : Integrable X P := h.integrable_inner hα u
  have hY_meas : AEMeasurable Y P :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable h.aemeasurable
  let F : ℝ → Ω → ℂ := fun θ₁ ω ↦ Complex.exp (((θ₁ * X ω + t * Y ω : ℝ) : ℂ) * Complex.I)
  let F' : ℝ → Ω → ℂ := fun θ₁ ω ↦
    ((X ω : ℂ) * Complex.I) * Complex.exp (((θ₁ * X ω + t * Y ω : ℝ) : ℂ) * Complex.I)
  have hF_meas : ∀ᶠ θ₁ in 𝓝 (0 : ℝ), AEStronglyMeasurable (F θ₁) P :=
    Eventually.of_forall fun θ₁ ↦ ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).measurable.comp_aemeasurable
      ((hX_int.aemeasurable.const_mul θ₁).add (hY_meas.const_mul t))).aestronglyMeasurable
  have hF_int : Integrable (F 0) P := (integrable_const (1 : ℝ)).mono' hF_meas.self_of_nhds
    (ae_of_all P fun ω ↦ by dsimp [F]; rw [Complex.norm_exp_ofReal_mul_I])
  have hF'_meas : AEStronglyMeasurable (F' 0) P :=
    ((Complex.continuous_ofReal.mul continuous_const).comp_aestronglyMeasurable
      hX_int.aestronglyMeasurable).mul hF_meas.self_of_nhds
  have h_bound : ∀ᵐ ω ∂P, ∀ θ₁ ∈ Metric.ball (0 : ℝ) 1, ‖F' θ₁ ω‖ ≤ |X ω| :=
    ae_of_all P fun ω θ₁ _ ↦ by
      dsimp [F']; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h_diff : ∀ᵐ ω ∂P, ∀ θ₁ ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (F · ω) (F' θ₁ ω) θ₁ :=
    ae_of_all P fun ω θ₁ _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s * X ω + t * Y ω) (X ω) θ₁ := by
        simpa using ((hasDerivAt_id θ₁).mul_const (X ω)).add_const (t * Y ω)
      simpa [F, F', mul_comm] using ((hlin.ofReal_comp).mul_const Complex.I).cexp
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0
    one_pos) hF_meas hF_int hF'_meas h_bound hX_int.abs h_diff).2
  have hF_eq : ∀ θ₁ : ℝ, ((Real.exp (-spectralScaleExponent α Γ (θ₁ • u + t • v)) : ℝ) : ℂ) =
      ∫ ω, F θ₁ ω ∂P := fun θ₁ ↦ by
    rw [← h.charFun_eq (θ₁ • u + t • v), charFun_apply,
      integral_map h.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all P fun ω ↦ by
      dsimp [F, X, Y]; rw [real_inner_comm (θ₁ • u + t • v) (Z ω), inner_add_left,
        inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real])
  have hderiv_spec : HasDerivAt
      (fun θ₁ : ℝ ↦ ((Real.exp (-spectralScaleExponent α Γ (θ₁ • u + t • v)) : ℝ) : ℂ))
      (((-(α * signedPower t (α - 1) * spectralCovariation α Γ u v *
        Real.exp (-spectralScaleExponent α Γ ((0 : ℝ) • u + t • v))) : ℝ) : ℂ)) 0 := by
    have hs := ((hasDerivAt_spectralScaleExponent_add hα Γ u v t).neg).exp
    refine (hs.congr_deriv ?_).ofReal_comp
    change Real.exp (-spectralScaleExponent α Γ ((0 : ℝ) • u + t • v)) *
      -(α * signedPower t (α - 1) * spectralCovariation α Γ u v) = _; ring
  have hderiv_eq :=
    (hderiv_int.congr_of_eventuallyEq (Eventually.of_forall hF_eq)).unique hderiv_spec
  have hF'0_int : Integrable (F' 0) P := (hX_int.abs).mono' hF'_meas (ae_of_all P fun ω ↦ by
    dsimp [F']; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hre := congrArg Complex.re hderiv_eq
  change Complex.reCLM (∫ ω, F' 0 ω ∂P) = _ at hre
  rw [← Complex.reCLM.integral_comp_comm hF'0_int, Complex.ofReal_re] at hre
  have hre_lhs : ∫ ω, Complex.reCLM (F' 0 ω) ∂P = -∫ ω, ⟪u, Z ω⟫ * Real.sin (t * ⟪v, Z ω⟫) ∂P := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp [F', X, Y]; rw [zero_mul, zero_add, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      mul_one]; ring
  rw [hre_lhs, zero_smul, zero_add, spectralScaleExponent_smul, abs_of_pos ht,
    signedPower_of_pos ht] at hre
  linarith

private lemma abs_mul_signedPower_le {q : ℝ} (hq : 1 ≤ q) (x y : ℝ) :
    |x * signedPower y (q - 1)| ≤ |x| ^ q + |y| ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases hq.eq_or_lt with rfl | hq1
  · simp only [sub_self, signedPower_zero_right, Real.rpow_one, abs_mul]
    have hs : |Real.sign y| ≤ 1 := by rcases Real.sign_apply_eq y with h | h | h <;> simp [h]
    nlinarith [abs_nonneg x, abs_nonneg y]
  rw [abs_mul, abs_signedPower_of_pos (sub_pos.mpr hq1)]
  rcases le_total |x| |y| with hxy | hyx
  · rcases eq_or_ne y 0 with rfl | hy0
    · have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hxy) (abs_nonneg _))
      simp [hx0, Real.zero_rpow hq0.ne']
    have hmul := mul_le_mul_of_nonneg_right hxy (Real.rpow_nonneg (abs_nonneg y) (q - 1))
    nth_rw 2 [← Real.rpow_one |y|] at hmul
    rw [← Real.rpow_add (abs_pos.mpr hy0), add_sub_cancel] at hmul
    linarith [Real.rpow_nonneg (abs_nonneg x) q]
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp [Real.zero_rpow hq0.ne', Real.rpow_nonneg (abs_nonneg y) q]
    have hle := Real.rpow_le_rpow (abs_nonneg y) hyx (sub_nonneg.mpr hq)
    have hmul := mul_le_mul_of_nonneg_left hle (abs_nonneg x)
    nth_rw 2 [← Real.rpow_one |x|] at hmul
    rw [← Real.rpow_add (abs_pos.mpr hx0), add_sub_cancel] at hmul
    linarith [Real.rpow_nonneg (abs_nonneg y) q]

/-- For a multivariate `SαS` vector and any `q ∈ [1, α)`, the signed-power product
`ω ↦ ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (q - 1)` is `P`-integrable. -/
theorem IsMultivariateSAS.integrable_inner_mul_signedPower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z)
    (u v : EuclideanSpace ℝ ι) {q : ℝ} (hq : q ∈ Set.Ico 1 α) :
    Integrable (fun ω ↦ ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (q - 1)) P := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq.1
  have hx_int := (h.integrable_abs_rpow_inner_iff u hq_pos).mpr (Or.inr (Or.inr hq.2))
  have hy_int := (h.integrable_abs_rpow_inner_iff v hq_pos).mpr (Or.inr (Or.inr hq.2))
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (q - 1)) P :=
    (((continuous_const.inner continuous_id).measurable.comp_aemeasurable h.aemeasurable).mul
      ((measurable_signedPower (q - 1)).comp_aemeasurable
        ((continuous_const.inner continuous_id).measurable.comp_aemeasurable
          h.aemeasurable))).aestronglyMeasurable
  exact (hx_int.add hy_int).mono' hmeas (ae_of_all P fun ω ↦ abs_mul_signedPower_le hq.1 _ _)

/-- When `0 < spectralScaleExponent α Γ v`, every positive integrable fractional moment
`∫ ω, |⟪v, Z ω⟫| ^ q ∂P` (`0 < q < α`) is strictly positive. -/
theorem IsMultivariateSAS.integral_abs_inner_rpow_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z)
    {v : EuclideanSpace ℝ ι} (hv : 0 < spectralScaleExponent α Γ v)
    {q : ℝ} (hq : 0 < q) (hqα : q < α) :
    0 < ∫ ω, |⟪v, Z ω⟫| ^ q ∂P := by
  have hfor := HasLaw.integral_abs_sub_rpow_stableMeasure
    (h.hasLaw_inner v) h.alpha_mem_Ioc hq hqα
  simp only [sub_zero] at hfor; rw [hfor]
  have hs_pos : 0 < (((spectralScaleExponent α Γ v ^ α⁻¹).toNNReal : ℝ≥0) : ℝ) ^ q :=
    Real.rpow_pos_of_pos
      ((Real.coe_toNNReal _ (Real.rpow_nonneg hv.le _)).symm ▸ Real.rpow_pos_of_pos hv _) q
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < (q + 1) / 2)
  have hG2 := Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one h.alpha_pos).mpr hqα))
  have hG3 := Real.Gamma_pos_of_pos (by linarith [hqα.trans_le h.alpha_le_two] : 0 < 1 - q / 2)
  exact div_pos (mul_pos (mul_pos (mul_pos hs_pos (by positivity)) hG1) hG2)
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hG3)

private lemma integral_mul_signedPower_Ioo_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u v : EuclideanSpace ℝ ι) (hv : 0 < spectralScaleExponent α Γ v)
    {q : ℝ} (hq : q ∈ Set.Ioo 1 α) :
    (2 * Real.rieszFluxConst q)⁻¹ * ∫ ω, ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (q - 1) ∂P =
      spectralCovariation α Γ u v * (spectralScaleExponent α Γ v) ^ (q / α - 1) *
        Real.Gamma (1 - q / α) := by
  let _ := h.isProbabilityMeasure
  let _ := h.isSymmetricSpectralMeasure.isFiniteMeasure
  have hq2 : q < 2 := hq.2.trans_le h.alpha_le_two
  have hq1 : 1 < q := hq.1
  let μ₁ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let g : ℝ → Ω → ℝ := fun t ω ↦ ⟪u, Z ω⟫ * (Real.sin (⟪v, Z ω⟫ * t) / t ^ q)
  have hg_aemeas : AEStronglyMeasurable (Function.uncurry g) (μ₁.prod P) := by
    have hZ : AEMeasurable (fun p : ℝ × Ω ↦ Z p.2) (μ₁.prod P) :=
      h.aemeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ₁)
        (ν := P))
    have hX : AEMeasurable (fun p : ℝ × Ω ↦ ⟪u, Z p.2⟫) (μ₁.prod P) :=
      (continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable.comp_aemeasurable
        hZ
    have hY : AEMeasurable (fun p : ℝ × Ω ↦ ⟪v, Z p.2⟫) (μ₁.prod P) :=
      (continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable.comp_aemeasurable
        hZ
    exact (hX.mul ((Real.continuous_sin.measurable.comp_aemeasurable
      (hY.mul measurable_fst.aemeasurable)).div
      (measurable_fst.aemeasurable.pow_const q))).aestronglyMeasurable
  let A_q : ℝ := ∫ s in Ioi (0 : ℝ), |Real.sin s / s ^ q|
  have hnorm_eq : ∀ ω : Ω,
      ∫ t, ‖g t ω‖ ∂μ₁ = A_q * (|⟪u, Z ω⟫| * |⟪v, Z ω⟫| ^ (q - 1)) := fun ω ↦ by
    let x := ⟪u, Z ω⟫; let y := ⟪v, Z ω⟫
    change ∫ t in Ioi (0 : ℝ), |x * (Real.sin (y * t) / t ^ q)| = A_q * (|x| * |y| ^ (q - 1))
    simp_rw [abs_mul, integral_const_mul]
    rcases eq_or_ne y 0 with hy0 | hy0
    · simp [hy0, Real.zero_rpow (sub_pos.mpr hq1).ne']
    have hy_abs : 0 < |y| := abs_pos.mpr hy0
    have hcomp := integral_comp_mul_left_Ioi (fun s : ℝ ↦ |Real.sin s / s ^ q|) 0 hy_abs
    rw [mul_zero, smul_eq_mul] at hcomp
    have h_abs_eq : ∫ t in Ioi (0 : ℝ), |Real.sin (y * t) / t ^ q| =
        |y| ^ q * ∫ t in Ioi (0 : ℝ), |Real.sin (|y| * t) / (|y| * t) ^ q| := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [mul_rpow hy_abs.le ht.le, abs_div, abs_div,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy_abs.le _) (Real.rpow_nonneg ht.le _)),
        abs_of_nonneg (Real.rpow_nonneg ht.le _)]
      have hyq : |y| ^ q ≠ 0 := (Real.rpow_pos_of_pos hy_abs _).ne'
      have hsin_eq : |Real.sin (y * t)| = |Real.sin (|y| * t)| := by
        rcases hy0.lt_or_gt with hy_neg | hy_pos
        · rw [abs_of_neg hy_neg, neg_mul, Real.sin_neg, abs_neg]
        · rw [abs_of_pos hy_pos]
      rw [hsin_eq]; field_simp [hyq]
    rw [h_abs_eq, hcomp]
    have hpow : |y| ^ q * |y|⁻¹ = |y| ^ (q - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hy_abs]; ring_nf
    calc |x| * (|y| ^ q * (|y|⁻¹ * A_q)) = A_q * (|x| * (|y| ^ q * |y|⁻¹)) := by ring
      _ = A_q * (|x| * |y| ^ (q - 1)) := by rw [hpow]
  have houter_int : Integrable (fun ω ↦ ∫ t, ‖g t ω‖ ∂μ₁) P := by
    have h_xy : Integrable (fun ω ↦ |⟪u, Z ω⟫| * |⟪v, Z ω⟫| ^ (q - 1)) P := by
      simpa [abs_mul, abs_signedPower_of_pos (sub_pos.mpr hq1)] using
        (h.integrable_inner_mul_signedPower u v ⟨hq1.le, hq.2⟩).norm
    rw [show (fun ω ↦ ∫ t, ‖g t ω‖ ∂μ₁) = _ from funext hnorm_eq]
    exact h_xy.const_mul A_q
  have hg_prod_int := (integrable_prod_iff' hg_aemeas).mpr
    ⟨ae_of_all P fun ω ↦ (Real.integrableOn_sin_mul_div_rpow_Ioi hq1 hq2 ⟪v, Z ω⟫).const_mul
      ⟪u, Z ω⟫, houter_int⟩
  have hswap := MeasureTheory.integral_integral_swap hg_prod_int
  have hrhs : (∫ ω, ∫ t, g t ω ∂μ₁ ∂P) =
      (2 * Real.rieszFluxConst q)⁻¹ * ∫ ω, ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (q - 1) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp [g, μ₁]
    rw [integral_const_mul, Real.integral_sin_mul_div_rpow_Ioi_real hq1 hq2, signedPower_def]; ring
  have hlhs : (∫ t, ∫ ω, g t ω ∂P ∂μ₁) =
      spectralCovariation α Γ u v * (spectralScaleExponent α Γ v) ^ (q / α - 1) *
        Real.Gamma (1 - q / α) := by
    have heq_t : EqOn (fun t ↦ ∫ ω, g t ω ∂P) (fun t ↦ α * spectralCovariation α Γ u v *
        (t ^ (α - 1 - q) * Real.exp (-(spectralScaleExponent α Γ v * t ^ α)))) (Ioi 0) := by
      intro t (ht : 0 < t)
      have heq_ω : ∫ ω, g t ω ∂P = (∫ ω, ⟪u, Z ω⟫ * Real.sin (t * ⟪v, Z ω⟫) ∂P) / t ^ q := by
        rw [← integral_div]
        exact integral_congr_ae (ae_of_all P fun ω ↦ by
          dsimp [g]; rw [mul_comm ⟪v, Z ω⟫ t]; ring)
      have hpow : t ^ (α - 1) * (t ^ q)⁻¹ = t ^ (α - 1 - q) := by
        rw [← div_eq_mul_inv]; exact (Real.rpow_sub ht _ _).symm
      dsimp only; rw [heq_ω, integral_mul_sin_eq_spectralCovariation h hα u v ht,
        mul_comm (t ^ α) (spectralScaleExponent α Γ v)]
      calc (α * spectralCovariation α Γ u v * t ^ (α - 1) *
              Real.exp (-(spectralScaleExponent α Γ v * t ^ α))) / t ^ q
          = α * spectralCovariation α Γ u v * ((t ^ (α - 1) * (t ^ q)⁻¹) *
              Real.exp (-(spectralScaleExponent α Γ v * t ^ α))) := by ring
        _ = α * spectralCovariation α Γ u v * (t ^ (α - 1 - q) *
              Real.exp (-(spectralScaleExponent α Γ v * t ^ α))) := by rw [hpow]
    dsimp [μ₁]; rw [setIntegral_congr_fun measurableSet_Ioi heq_t, integral_const_mul]
    have hgamma := integral_rpow_mul_exp_neg_mul_rpow h.alpha_pos
      (by linarith [hq.2] : -1 < α - 1 - q) hv
    simp_rw [neg_mul] at hgamma; rw [hgamma]
    have hα_ne : α ≠ 0 := h.alpha_pos.ne'
    rw [show -((α - 1 - q) + 1) / α = q / α - 1 by field_simp [hα_ne]; ring,
      show (α - 1 - q + 1) / α = 1 - q / α by field_simp [hα_ne]; ring]
    calc α * spectralCovariation α Γ u v *
          (spectralScaleExponent α Γ v ^ (q / α - 1) * (1 / α) * Real.Gamma (1 - q / α))
        = (α * (1 / α)) * spectralCovariation α Γ u v *
            spectralScaleExponent α Γ v ^ (q / α - 1) * Real.Gamma (1 - q / α) := by ring
      _ = spectralCovariation α Γ u v * spectralScaleExponent α Γ v ^ (q / α - 1) *
            Real.Gamma (1 - q / α) := by rw [mul_one_div_cancel hα_ne, one_mul]
  rw [← hrhs, ← hswap, hlhs]

private lemma spectralCovariation_eq_moment_ratio_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u v : EuclideanSpace ℝ ι) (hv : 0 < spectralScaleExponent α Γ v)
    {q : ℝ} (hq : q ∈ Set.Ioo 1 α) :
    spectralCovariation α Γ u v =
      ((∫ ω, ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (q - 1) ∂P) * spectralScaleExponent α Γ v) /
        ∫ ω, |⟪v, Z ω⟫| ^ q ∂P := by
  have hq_pos : 0 < q := zero_lt_one.trans hq.1
  have hmain := integral_mul_signedPower_Ioo_aux h hα u v hv hq
  have hself_raw := integral_mul_signedPower_Ioo_aux h hα v v hv hq
  have hb_pow : spectralScaleExponent α Γ v * spectralScaleExponent α Γ v ^ (q / α - 1) =
      spectralScaleExponent α Γ v ^ (q / α) := by
    nth_rw 1 [← Real.rpow_one (spectralScaleExponent α Γ v)]
    rw [← Real.rpow_add hv, add_sub_cancel]
  have hself : (2 * Real.rieszFluxConst q)⁻¹ * ∫ ω, |⟪v, Z ω⟫| ^ q ∂P =
      spectralScaleExponent α Γ v ^ (q / α) * Real.Gamma (1 - q / α) := by
    have hmul_eq : (fun ω ↦ ⟪v, Z ω⟫ * signedPower ⟪v, Z ω⟫ (q - 1)) = fun ω ↦ |⟪v, Z ω⟫| ^ q :=
      funext fun ω ↦ mul_signedPower_sub_one hq_pos _
    rw [hmul_eq, spectralCovariation_self h.alpha_pos] at hself_raw
    rw [hself_raw, hb_pow]
  have hκ_pos := mul_pos two_pos (Real.rieszFluxConst_pos hq_pos (hq.2.trans_le h.alpha_le_two))
  have hdenom_pos := h.integral_abs_inner_rpow_pos hv hq_pos hq.2
  have hcross : ((∫ ω, ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (q - 1) ∂P) *
      spectralScaleExponent α Γ v) * (2 * Real.rieszFluxConst q)⁻¹ =
      spectralCovariation α Γ u v *
        ((2 * Real.rieszFluxConst q)⁻¹ * ∫ ω, |⟪v, Z ω⟫| ^ q ∂P) := by
    calc ((∫ ω, ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (q - 1) ∂P) * spectralScaleExponent α Γ v) *
          (2 * Real.rieszFluxConst q)⁻¹
        = ((2 * Real.rieszFluxConst q)⁻¹ * ∫ ω, ⟪u, Z ω⟫ *
            signedPower ⟪v, Z ω⟫ (q - 1) ∂P) * spectralScaleExponent α Γ v := by ring
      _ = spectralCovariation α Γ u v *
            ((spectralScaleExponent α Γ v * spectralScaleExponent α Γ v ^ (q / α - 1)) *
              Real.Gamma (1 - q / α)) := by rw [hmain]; ring
      _ = spectralCovariation α Γ u v *
            ((2 * Real.rieszFluxConst q)⁻¹ * ∫ ω, |⟪v, Z ω⟫| ^ q ∂P) := by rw [hb_pow, hself]
  have hmul := congrArg (· * (2 * Real.rieszFluxConst q)) hcross
  rw [mul_assoc, inv_mul_cancel₀ hκ_pos.ne', mul_one, mul_assoc,
    mul_assoc (2 * Real.rieszFluxConst q)⁻¹, mul_comm (∫ ω, |⟪v, Z ω⟫| ^ q ∂P),
    ← mul_assoc (2 * Real.rieszFluxConst q)⁻¹, inv_mul_cancel₀ hκ_pos.ne', one_mul] at hmul
  exact (eq_div_iff hdenom_pos.ne').mpr hmul.symm

/-- **Fractional-moment representation of spectral covariation**: for `1 < α`,
`0 < spectralScaleExponent α Γ v`, and every `q ∈ Set.Ico 1 α`,
`spectralCovariation α Γ u v = ((∫ ω, ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (q - 1) ∂P) *
spectralScaleExponent α Γ v) / ∫ ω, |⟪v, Z ω⟫| ^ q ∂P`. -/
theorem spectralCovariation_eq_moment_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u v : EuclideanSpace ℝ ι) (hv : 0 < spectralScaleExponent α Γ v)
    {q : ℝ} (hq : q ∈ Set.Ico 1 α) :
    spectralCovariation α Γ u v =
      ((∫ ω, ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (q - 1) ∂P) * spectralScaleExponent α Γ v) /
        ∫ ω, |⟪v, Z ω⟫| ^ q ∂P := by
  let _ := h.isProbabilityMeasure
  rcases hq.1.eq_or_lt with rfl | hq1
  · let q₀ : ℝ := (1 + α) / 2
    have hq₀_lt : q₀ < α := by dsimp [q₀]; linarith
    have hq₀_gt : 1 < q₀ := by dsimp [q₀]; linarith
    let qn : ℕ → ℝ := fun n ↦ 1 + (α - 1) / (n + 2 : ℝ)
    have hqn_le_q₀ : ∀ n : ℕ, qn n ≤ q₀ := fun n ↦ by
      have hn : (2 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      have hle := div_le_div_of_nonneg_left (sub_pos.mpr hα).le two_pos hn
      dsimp [qn, q₀]; linarith
    have hqn_mem : ∀ n : ℕ, qn n ∈ Set.Ioo 1 α := fun n ↦
      ⟨by dsimp [qn]; linarith [div_pos (sub_pos.mpr hα) (by positivity : (0 : ℝ) < n + 2)],
        (hqn_le_q₀ n).trans_lt hq₀_lt⟩
    have hqn_tend : Tendsto qn atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (α - 1) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      simpa [qn] using tendsto_const_nhds.add hinv
    have h_eq_n : ∀ n : ℕ, spectralCovariation α Γ u v * ∫ ω, |⟪v, Z ω⟫| ^ qn n ∂P =
        (∫ ω, ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (qn n - 1) ∂P) *
          spectralScaleExponent α Γ v := fun n ↦
      (eq_div_iff (h.integral_abs_inner_rpow_pos hv
        (zero_lt_one.trans (hqn_mem n).1) (hqn_mem n).2).ne').mp
        (spectralCovariation_eq_moment_ratio_Ioo h hα u v hv (hqn_mem n))
    have hZ_Y : AEMeasurable (fun ω ↦ ⟪v, Z ω⟫) P :=
      (continuous_const.inner continuous_id).measurable.comp_aemeasurable h.aemeasurable
    have hZ_X := h.integrable_inner hα u
    have hYq₀ := (h.integrable_abs_rpow_inner_iff v (by linarith)).mpr (Or.inr (Or.inr hq₀_lt))
    have hXq₀ := (h.integrable_abs_rpow_inner_iff u (by linarith)).mpr (Or.inr (Or.inr hq₀_lt))
    have h_den_tend : Tendsto (fun n : ℕ ↦ ∫ ω, |⟪v, Z ω⟫| ^ qn n ∂P) atTop
        (𝓝 (∫ ω, |⟪v, Z ω⟫| ^ (1 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ 1 + |⟪v, Z ω⟫| ^ q₀)
        (fun n ↦ ((continuous_abs.measurable.comp_aemeasurable hZ_Y).pow_const
          (qn n)).aestronglyMeasurable) ((integrable_const (1 : ℝ)).add hYq₀) ?_ ?_
      · refine fun n ↦ ae_of_all P fun ω ↦ ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        rcases le_or_gt |⟪v, Z ω⟫| 1 with hy1 | hy1
        · linarith [Real.rpow_le_one (abs_nonneg _) hy1 (zero_lt_one.trans (hqn_mem n).1).le,
            Real.rpow_nonneg (abs_nonneg ⟪v, Z ω⟫) q₀]
        · linarith [Real.rpow_le_rpow_of_exponent_le hy1.le (hqn_le_q₀ n)]
      · refine ae_of_all P fun ω ↦ ?_
        rcases eq_or_ne ⟪v, Z ω⟫ 0 with h0 | h0
        · simp [h0, Real.zero_rpow (zero_lt_one.trans (hqn_mem _).1).ne']
        · exact (Real.continuousAt_const_rpow (abs_pos.mpr h0).ne').tendsto.comp hqn_tend
    have h_num_tend : Tendsto (fun n : ℕ ↦ ∫ ω, ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ (qn n - 1) ∂P)
        atTop (𝓝 (∫ ω, ⟪u, Z ω⟫ * signedPower ⟪v, Z ω⟫ ((1 : ℝ) - 1) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ |⟪u, Z ω⟫| + |⟪u, Z ω⟫| ^ q₀ + |⟪v, Z ω⟫| ^ q₀)
        (fun n ↦ (hZ_X.aestronglyMeasurable.aemeasurable.mul
          ((measurable_signedPower (qn n - 1)).comp_aemeasurable hZ_Y)).aestronglyMeasurable)
        ((hZ_X.abs.add hXq₀).add hYq₀) ?_ ?_
      · refine fun n ↦ ae_of_all P fun ω ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        rcases le_or_gt |⟪v, Z ω⟫| 1 with hy1 | hy1
        · have hle := (abs_signedPower_le (sub_pos.mpr (hqn_mem n).1).le _).trans
            (Real.rpow_le_one (abs_nonneg _) hy1 (sub_pos.mpr (hqn_mem n).1).le)
          nlinarith [abs_nonneg ⟪u, Z ω⟫, Real.rpow_nonneg (abs_nonneg ⟪u, Z ω⟫) q₀,
            Real.rpow_nonneg (abs_nonneg ⟪v, Z ω⟫) q₀]
        · have hle1 := (abs_signedPower_le (sub_pos.mpr (hqn_mem n).1).le _).trans
            (Real.rpow_le_rpow_of_exponent_le hy1.le
              (show qn n - 1 ≤ q₀ - 1 by linarith [hqn_le_q₀ n]))
          have hmul1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg ⟪u, Z ω⟫)
          have hmul2 : |⟪u, Z ω⟫| * |⟪v, Z ω⟫| ^ (q₀ - 1) ≤
              |⟪u, Z ω⟫| ^ q₀ + |⟪v, Z ω⟫| ^ q₀ := by
            simpa [abs_mul, abs_signedPower_of_pos (sub_pos.mpr hq₀_gt)] using
              abs_mul_signedPower_le hq₀_gt.le ⟪u, Z ω⟫ ⟪v, Z ω⟫
          linarith [abs_nonneg ⟪u, Z ω⟫]
      · refine ae_of_all P fun ω ↦ ?_
        rcases eq_or_ne ⟪v, Z ω⟫ 0 with h0 | h0
        · simp [h0]
        · have hcont : ContinuousAt (fun t : ℝ ↦ |⟪v, Z ω⟫| ^ (t - 1) * Real.sign ⟪v, Z ω⟫) 1 :=
            (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const)
              (Or.inl (abs_pos.mpr h0).ne')).mul continuousAt_const
          have htend : Tendsto (fun n ↦ |⟪v, Z ω⟫| ^ (qn n - 1) * Real.sign ⟪v, Z ω⟫)
              atTop (𝓝 (Real.sign ⟪v, Z ω⟫)) := by
            change Tendsto ((fun t : ℝ ↦ |⟪v, Z ω⟫| ^ (t - 1) * Real.sign ⟪v, Z ω⟫) ∘ qn)
              atTop (𝓝 (Real.sign ⟪v, Z ω⟫))
            simpa [sub_self] using hcont.tendsto.comp hqn_tend
          simpa [signedPower_def] using tendsto_const_nhds.mul htend
    have heq1 := tendsto_nhds_unique ((tendsto_const_nhds.mul h_den_tend).congr fun n ↦ h_eq_n n)
      (h_num_tend.mul tendsto_const_nhds)
    exact (eq_div_iff (h.integral_abs_inner_rpow_pos hv one_pos hα).ne').mpr heq1
  · exact spectralCovariation_eq_moment_ratio_Ioo h hα u v hv ⟨hq1, hq.2⟩

/-- **Equivalence of empirical and spectral covariation**: for every multivariate `SαS` vector
with `1 < α` and all directions `u, v`, `covariation P ⟪u, Z⟫ ⟪v, Z⟫ = spectralCovariation α Γ u v`
(including when `spectralScaleExponent α Γ v = 0`). -/
theorem covariation_eq_spectralCovariation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u v : EuclideanSpace ℝ ι) :
    covariation P (fun ω ↦ ⟪u, Z ω⟫) (fun ω ↦ ⟪v, Z ω⟫) = spectralCovariation α Γ u v := by
  let _ := h.isSymmetricSpectralMeasure.isFiniteMeasure
  rcases (spectralScaleExponent_nonneg α Γ v).eq_or_lt with hv0 | hv_pos
  · have hv0' : spectralScaleExponent α Γ v = 0 := hv0.symm
    have hleft : covariation P (fun ω ↦ ⟪u, Z ω⟫) (fun ω ↦ ⟪v, Z ω⟫) = 0 := by
      rw [covariation_def, stableScalePow_inner_eq h v, hv0', mul_zero, zero_div]
    have hright : spectralCovariation α Γ u v = 0 := by
      rw [spectralScaleExponent_def] at hv0'
      have hae := (integral_eq_zero_iff_of_nonneg (fun s ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (integrable_abs_inner_rpow_of_finite h.alpha_pos.le Γ v)).mp hv0'
      rw [spectralCovariation_def]
      refine integral_eq_zero_of_ae (hae.mono fun s hs ↦ ?_)
      simp [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) h.alpha_pos.ne').mp hs)]
    rw [hleft, hright]
  · have hq := spectralCovariation_eq_moment_ratio h hα u v hv_pos ⟨le_rfl, hα⟩
    rw [covariation_def, stableScalePow_inner_eq h v]
    simpa [Real.rpow_one, sub_self, signedPower_zero_right] using hq.symm

/-- Normalized covariation equals `spectralCovariation α Γ u v / spectralScaleExponent α Γ v`
for every multivariate `SαS` vector with `1 < α`. -/
theorem normCovariation_eq_spectralCovariation_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u v : EuclideanSpace ℝ ι) :
    normCovariation P (fun ω ↦ ⟪u, Z ω⟫) (fun ω ↦ ⟪v, Z ω⟫) =
      spectralCovariation α Γ u v / spectralScaleExponent α Γ v := by
  rw [normCovariation_def, covariation_eq_spectralCovariation h hα u v, stableScalePow_inner_eq h v]

/-- Covariation norm equals `(spectralScaleExponent α Γ u) ^ α⁻¹` for every multivariate `SαS`
vector with `1 < α`. -/
theorem covariationNorm_eq_spectralScaleExponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u : EuclideanSpace ℝ ι) :
    covariationNorm α P (fun ω ↦ ⟪u, Z ω⟫) = (spectralScaleExponent α Γ u) ^ α⁻¹ := by
  rw [covariationNorm_def, covariation_eq_spectralCovariation h hα u u,
    spectralCovariation_self h.alpha_pos]

end Equivalence

end PaperLib.ProbabilityTheory
