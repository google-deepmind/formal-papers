module

public import PaperLib.Probability.StochasticProcess.FractionalBrownian

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Bifractional Brownian Motion: Covariance Kernel, Hölder Paths, and $L^2$ Maximal Inequality

This module develops the theory of bifractional Brownian motion (bifBm) with parameters
`(H, K) ∈ (0, 1] × (0, 1]` (introduced by Houdré and Villa (2003) and studied by Russo and Tudor
(2006)):

1. **Bifractional Brownian covariance kernel (`ProbabilityTheory.bifbmCov`)**:
   defines
   `bifbmCov H K s t = 2 ^ (-K) * ((s ^ (2 * H) + t ^ (2 * H)) ^ K - |t - s| ^ (2 * H * K))`,
   establishes symmetry, diagonal variances `t ^ (2 * H * K)`, boundary vanishing at `0`,
   reduction to `fbmCov H` at `K = 1`, and `(H * K)`-self-similarity `bifbmCov_smul`.
2. **Positive semidefiniteness via Laplace integral and Schur products**:
   for `0 < H ≤ 1` and `0 < K ≤ 1`, proves `IsCovarianceKernel (bifbmCov H K)` by reducing
   `K = 1` to `isCovarianceKernel_fbmCov` and representing `x ^ K` for `0 < K < 1` via the
   Laplace fractional-power integral `∫ u in Ioi 0, (1 - exp (-x * u)) * u ^ (-(1 + K))`, whose
   integrand factors via
   `exp (-u * s ^ (2 * H)) * exp (-u * t ^ (2 * H)) * (exp (2 * u * fbmCov H s t) - 1)`,
   approximated pointwise by Hadamard power partial sums of `fbmCov H`. Also gives sharpness
   witnesses `not_isCovarianceKernel_bifbmCov_two` (`H = 2, K = 1`) and
   `not_isCovarianceKernel_bifbmCov_one_two` (`H = 1, K = 2`).
3. **Bifractional Brownian motion predicate (`ProbabilityTheory.IsBifractionalBrownianMotion`)**:
   packages centered Gaussian processes with covariance `bifbmCov H K` and `P`-almost-surely
   continuous paths, together with marginal and increment Gaussian laws, non-stationary increment
   second moments, the concavity upper bound `integral_sub_sq_le` (`0 < H`, `0 < K ≤ 1`),
   equivalence with `IsFractionalBrownianMotion` at `K = 1`, and stability under continuous
   modification.
4. **Kolmogorov–Chentsov realization**:
   constructs an everywhere-continuous, locally `γ`-Hölder (`0 < γ < H * K`) bifractional
   Brownian motion on the canonical path space `ℝ≥0 → ℝ` for every `0 < H ≤ 1`, `0 < K ≤ 1`,
   along with the negative witness `not_isBifractionalBrownianMotion_zero`.
5. **$L^2$ maximal inequality for `1 / 2 < H * K`**:
   via dyadic chaining on `[0, T]` in `L²(P)`, proves measurability and square-integrability of
   `ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)` together with the scale-invariant bound
   `∫ ω, (sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) ^ 2 ∂P ≤ C * T ^ (2 * H * K)` for a positive
   constant `C` independent of `T`.

## Main declarations

* `ProbabilityTheory.bifbmCov`, `ProbabilityTheory.bifbmCov_def`,
  `ProbabilityTheory.bifbmCov_apply`, `ProbabilityTheory.bifbmCov_symm`,
  `ProbabilityTheory.bifbmCov_self`, `ProbabilityTheory.bifbmCov_zero_left`,
  `ProbabilityTheory.bifbmCov_zero_right`, `ProbabilityTheory.bifbmCov_one_right`,
  `ProbabilityTheory.bifbmCov_one_right_apply`, `ProbabilityTheory.bifbmCov_smul`: bifractional
  Brownian covariance kernel and its algebraic API.
* `ProbabilityTheory.IsCovarianceKernel.mul`, `ProbabilityTheory.IsCovarianceKernel.pow`,
  `ProbabilityTheory.isCovarianceKernel_bifbmCov`,
  `ProbabilityTheory.not_isCovarianceKernel_bifbmCov_two`,
  `ProbabilityTheory.not_isCovarianceKernel_bifbmCov_one_two`: Hadamard closure of covariance
  kernels, positive semidefiniteness of `bifbmCov H K` for `0 < H ≤ 1`, `0 < K ≤ 1`, and
  sharpness counterexamples outside `(0, 1] × (0, 1]`.
* `ProbabilityTheory.IsBifractionalBrownianMotion`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.isProbabilityMeasure`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.aemeasurable`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.integrable_eval`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.memLp_two_eval`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.variance_eval`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.hasLaw_eval`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.eval_zero_ae_eq_zero`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.hasLaw_sub`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.integral_sub_sq`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.integral_sub_sq_le`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.congr`,
  `ProbabilityTheory.isBifractionalBrownianMotion_one_iff_isFractionalBrownianMotion`:
  bifractional Brownian motion predicate, distributional API, increment second-moment upper bound,
  and equivalence with fractional Brownian motion at `K = 1`.
* `ProbabilityTheory.exists_continuous_isBifractionalBrownianMotion`,
  `ProbabilityTheory.not_isBifractionalBrownianMotion_zero`: Kolmogorov–Chentsov existence of an
  everywhere-continuous locally `γ`-Hölder (`0 < γ < H * K`) bifractional Brownian motion on
  `ℝ≥0 → ℝ` and non-tautology witness.
* `ProbabilityTheory.IsBifractionalBrownianMotion.aestronglyMeasurable_sSup_abs_Icc`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.integrable_sSup_abs_Icc_sq`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.integral_sSup_abs_Icc_sq_le`,
  `ProbabilityTheory.IsBifractionalBrownianMotion.exists_integral_sSup_abs_Icc_sq_le`:
  $L^2$ maximal inequality for continuous bifractional Brownian motion with `1 / 2 < H * K`.

## References

* B. L. S. Prakasa Rao, *Nonparametric estimation of linear multiplier for processes driven by a
  bifractional Brownian motion*, arXiv:2406.07889 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Bifractional Brownian covariance kernel -/

section BifbmCovariance

/-- The **bifractional Brownian motion covariance kernel** with parameters `H K : ℝ`:
`bifbmCov H K s t = 2 ^ (-K) * ((s ^ (2 * H) + t ^ (2 * H)) ^ K - |t - s| ^ (2 * H * K))`. -/
noncomputable def bifbmCov (H K : ℝ) (s t : ℝ≥0) : ℝ :=
  (2 : ℝ) ^ (-K) *
    (((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H)) ^ K - |(t : ℝ) - (s : ℝ)| ^ (2 * H * K))

/-- Definitional expansion of `bifbmCov`. -/
theorem bifbmCov_def (H K : ℝ) :
    bifbmCov H K = fun s t : ℝ≥0 ↦
      (2 : ℝ) ^ (-K) *
        (((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H)) ^ K - |(t : ℝ) - (s : ℝ)| ^ (2 * H * K)) :=
  rfl

/-- Pointwise evaluation formula for `bifbmCov`. -/
@[grind =]
theorem bifbmCov_apply (H K : ℝ) (s t : ℝ≥0) :
    bifbmCov H K s t =
      (2 : ℝ) ^ (-K) *
        (((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H)) ^ K - |(t : ℝ) - (s : ℝ)| ^ (2 * H * K)) :=
  rfl

/-- Symmetry of the bifractional Brownian covariance kernel:
`bifbmCov H K s t = bifbmCov H K t s`. -/
theorem bifbmCov_symm (H K : ℝ) (s t : ℝ≥0) : bifbmCov H K s t = bifbmCov H K t s := by
  simp only [bifbmCov_apply, abs_sub_comm, add_comm]

/-- Diagonal value of `bifbmCov H K`: for `H ≠ 0` and `K ≠ 0`,
`bifbmCov H K t t = (t : ℝ) ^ (2 * H * K)`. -/
@[simp]
theorem bifbmCov_self {H K : ℝ} (hH : H ≠ 0) (hK : K ≠ 0) (t : ℝ≥0) :
    bifbmCov H K t t = (t : ℝ) ^ (2 * H * K) := by
  have h2HK : 2 * H * K ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hH) hK
  rw [bifbmCov_apply, sub_self, abs_zero, Real.zero_rpow h2HK, sub_zero]
  rcases eq_or_ne t 0 with rfl | ht
  · have h2H : 2 * H ≠ 0 := mul_ne_zero two_ne_zero hH
    rw [NNReal.coe_zero, Real.zero_rpow h2H, add_zero, Real.zero_rpow hK, mul_zero,
      Real.zero_rpow h2HK]
  · rw [← two_mul ((t : ℝ) ^ (2 * H)), Real.mul_rpow zero_le_two (Real.rpow_nonneg t.coe_nonneg _),
      ← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul,
      ← Real.rpow_mul t.coe_nonneg (2 * H) K]

/-- Left boundary value of `bifbmCov H K`: for `H ≠ 0`, `bifbmCov H K 0 t = 0`. -/
@[simp]
theorem bifbmCov_zero_left {H K : ℝ} (hH : H ≠ 0) (t : ℝ≥0) : bifbmCov H K 0 t = 0 := by
  have h2H : 2 * H ≠ 0 := mul_ne_zero two_ne_zero hH
  rw [bifbmCov_apply, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg,
    Real.zero_rpow h2H, zero_add, ← Real.rpow_mul t.coe_nonneg (2 * H) K, sub_self, mul_zero]

/-- Right boundary value of `bifbmCov H K`: for `H ≠ 0`, `bifbmCov H K s 0 = 0`. -/
@[simp]
theorem bifbmCov_zero_right {H K : ℝ} (hH : H ≠ 0) (s : ℝ≥0) : bifbmCov H K s 0 = 0 := by
  rw [bifbmCov_symm, bifbmCov_zero_left hH]

/-- Pointwise reduction of `bifbmCov H 1` to the fractional Brownian covariance `fbmCov H`. -/
theorem bifbmCov_one_right_apply (H : ℝ) (s t : ℝ≥0) : bifbmCov H 1 s t = fbmCov H s t := by
  rw [bifbmCov_apply, fbmCov_apply, Real.rpow_neg_one, one_div, Real.rpow_one, mul_one]

/-- Reduction of `bifbmCov H 1` to the fractional Brownian covariance kernel `fbmCov H`. -/
@[simp]
theorem bifbmCov_one_right (H : ℝ) : bifbmCov H 1 = fbmCov H :=
  funext fun s ↦ funext fun t ↦ bifbmCov_one_right_apply H s t

/-- Self-similarity of `bifbmCov H K`: for `0 < H`, `0 < K`, and `a s t : ℝ≥0`,
`bifbmCov H K (a * s) (a * t) = (a : ℝ) ^ (2 * H * K) * bifbmCov H K s t`. -/
theorem bifbmCov_smul {H K : ℝ} (hH : 0 < H) (hK : 0 < K) (a s t : ℝ≥0) :
    bifbmCov H K (a * s) (a * t) = (a : ℝ) ^ (2 * H * K) * bifbmCov H K s t := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h2HK : 2 * H * K ≠ 0 := by positivity
    rw [zero_mul, bifbmCov_zero_left hH.ne', NNReal.coe_zero, Real.zero_rpow h2HK, zero_mul]
  · have ha_pos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
    rw [bifbmCov_apply, bifbmCov_apply, NNReal.coe_mul, NNReal.coe_mul,
      Real.mul_rpow ha_pos.le s.coe_nonneg, Real.mul_rpow ha_pos.le t.coe_nonneg,
      ← mul_add, Real.mul_rpow (Real.rpow_nonneg ha_pos.le _) (by positivity),
      ← Real.rpow_mul ha_pos.le (2 * H) K,
      show (a : ℝ) * (t : ℝ) - (a : ℝ) * (s : ℝ) = (a : ℝ) * ((t : ℝ) - (s : ℝ)) by ring,
      abs_mul, abs_of_pos ha_pos, Real.mul_rpow ha_pos.le (abs_nonneg _),
      ← mul_sub, mul_left_comm ((2 : ℝ) ^ (-K))]

end BifbmCovariance

/-! ### Hadamard closure, Laplace representation, and positive semidefiniteness -/

section BifbmPsd

/-- Pointwise (Hadamard) product of two covariance kernels is a covariance kernel. -/
theorem IsCovarianceKernel.mul {T : Type*} {K₁ K₂ : T → T → ℝ}
    (h₁ : IsCovarianceKernel K₁) (h₂ : IsCovarianceKernel K₂) :
    IsCovarianceKernel (fun s t ↦ K₁ s t * K₂ s t) := fun I ↦ by
  have heq : (Matrix.of fun i j : I ↦ K₁ i j * K₂ i j) =
      (Matrix.of fun i j : I ↦ K₁ i j) ⊙ (Matrix.of fun i j : I ↦ K₂ i j) := by
    ext; simp [Matrix.hadamard_apply]
  exact heq ▸ (h₁ I).hadamard (h₂ I)

/-- Every natural-number Hadamard power of a covariance kernel is a covariance kernel. -/
theorem IsCovarianceKernel.pow {T : Type*} {K : T → T → ℝ} (hK : IsCovarianceKernel K) (n : ℕ) :
    IsCovarianceKernel (fun s t ↦ K s t ^ n) := fun I ↦
  (hK I).hadamard_pow n

private noncomputable def laplacePowerIntegrand (K x u : ℝ) : ℝ :=
  (1 - Real.exp (-x * u)) * u ^ (-(1 + K))

private lemma integrableOn_laplacePowerIntegrand {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1)
    {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (laplacePowerIntegrand K x) (Ioi (0 : ℝ)) := by
  have hmeas : Measurable (laplacePowerIntegrand K x) :=
    show Measurable fun u : ℝ ↦ (1 - Real.exp (-x * u)) * u ^ (-(1 + K)) by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae (t := Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm
    have hdom : IntegrableOn (fun u : ℝ ↦ x * u ^ (-K)) (Ioo (0 : ℝ) 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -K) (t := 1) zero_lt_one).mpr
        (by linarith)).const_mul x
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have hle1 : 0 ≤ 1 - Real.exp (-x * u) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have hle2 : 1 - Real.exp (-x * u) ≤ x * u := by
      linarith [Real.add_one_le_exp (-x * u)]
    dsimp only [laplacePowerIntegrand]
    rw [Real.norm_of_nonneg (mul_nonneg hle1 (Real.rpow_nonneg hu0.le _))]
    calc (1 - Real.exp (-x * u)) * u ^ (-(1 + K))
        ≤ (x * u) * u ^ (-(1 + K)) :=
          mul_le_mul_of_nonneg_right hle2 (Real.rpow_nonneg hu0.le _)
      _ = x * (u ^ (1 : ℝ) * u ^ (-(1 + K))) := by rw [Real.rpow_one]; ring
      _ = x * u ^ (-K) := by rw [← Real.rpow_add hu0]; congr 2; ring
  · have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 + K))) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hle1 : 0 ≤ 1 - Real.exp (-x * u) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have hle2 : 1 - Real.exp (-x * u) ≤ 1 := by linarith [Real.exp_pos (-x * u)]
    dsimp only [laplacePowerIntegrand]
    rw [Real.norm_of_nonneg (mul_nonneg hle1 (Real.rpow_nonneg hu0.le _))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle2 (Real.rpow_nonneg hu0.le _)

private lemma laplacePowerWeight_pos {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) :
    0 < ∫ u in Ioi (0 : ℝ), laplacePowerIntegrand K 1 u := by
  have hint : IntegrableOn (laplacePowerIntegrand K 1) (Ioi (0 : ℝ)) :=
    integrableOn_laplacePowerIntegrand hK0 hK1 zero_le_one
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun u hu ↦ zero_lt_one.trans_le hu.1
  have hlow : ∀ u ∈ Icc (1 : ℝ) 2,
      (1 - Real.exp (-1)) * (2 : ℝ) ^ (-(1 + K)) ≤ laplacePowerIntegrand K 1 u := by
    intro u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
    have hexp : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith [hu.1])
    have hpow : (2 : ℝ) ^ (-(1 + K)) ≤ u ^ (-(1 + K)) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_neg hu_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos _)
        (Real.rpow_le_rpow hu_pos.le hu.2 (by linarith))
    dsimp only [laplacePowerIntegrand]
    rw [neg_one_mul]
    exact mul_le_mul (by linarith) hpow (Real.rpow_nonneg zero_le_two _)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hconst_pos : 0 < (1 - Real.exp (-1)) * (2 : ℝ) ^ (-(1 + K)) := by
    have h1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact mul_pos (sub_pos.mpr h1) (Real.rpow_pos_of_pos two_pos _)
  have hIcc : (1 - Real.exp (-1)) * (2 : ℝ) ^ (-(1 + K)) ≤
      ∫ u in Icc (1 : ℝ) 2, laplacePowerIntegrand K 1 u := by
    calc (1 - Real.exp (-1)) * (2 : ℝ) ^ (-(1 + K))
        = ∫ _ in Icc (1 : ℝ) 2, (1 - Real.exp (-1)) * (2 : ℝ) ^ (-(1 + K)) := by
            simp; ring
      _ ≤ ∫ u in Icc (1 : ℝ) 2, laplacePowerIntegrand K 1 u :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (hint.mono_set hsub) measurableSet_Icc hlow
  have hmono : (∫ u in Icc (1 : ℝ) 2, laplacePowerIntegrand K 1 u) ≤
      ∫ u in Ioi (0 : ℝ), laplacePowerIntegrand K 1 u :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])))
          (Real.rpow_nonneg (le_of_lt hu) _))
      (.of_forall hsub)
  exact hconst_pos.trans_le (hIcc.trans hmono)

private lemma laplacePowerIntegrand_scaling {K : ℝ} (hK0 : 0 < K) {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in Ioi (0 : ℝ), laplacePowerIntegrand K x u) =
      (∫ u in Ioi (0 : ℝ), laplacePowerIntegrand K 1 u) * x ^ K := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [laplacePowerIntegrand, Real.zero_rpow hK0.ne']
  · have hscale : EqOn (laplacePowerIntegrand K x)
        (fun u : ℝ ↦ x ^ (1 + K) * laplacePowerIntegrand K 1 (x * u)) (Ioi (0 : ℝ)) :=
      fun u hu ↦ by
        dsimp only [laplacePowerIntegrand]
        rw [Real.mul_rpow hx_pos.le (le_of_lt hu), Real.rpow_neg hx_pos.le, neg_one_mul,
          neg_mul]
        have hx_pow : x ^ (1 + K) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
        field_simp [hx_pow]
    rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi (laplacePowerIntegrand K 1) 0 hx_pos
    rw [mul_zero, smul_eq_mul] at hchg
    rw [hchg, ← mul_assoc, mul_comm (x ^ (1 + K)) x⁻¹, ← Real.rpow_neg_one x,
      ← Real.rpow_add hx_pos, show (-1 : ℝ) + (1 + K) = K by ring, mul_comm]

private lemma laplacePowerIntegrand_sub_eq (H K : ℝ) (s t : ℝ≥0) (u : ℝ) :
    laplacePowerIntegrand K ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H)) u -
        laplacePowerIntegrand K (|(t : ℝ) - (s : ℝ)| ^ (2 * H)) u =
      Real.exp (-u * (s : ℝ) ^ (2 * H)) * Real.exp (-u * (t : ℝ) ^ (2 * H)) *
        (Real.exp (2 * u * fbmCov H s t) - 1) * u ^ (-(1 + K)) := by
  dsimp only [laplacePowerIntegrand]
  have h2fbm : 2 * u * fbmCov H s t =
      u * (s : ℝ) ^ (2 * H) + u * (t : ℝ) ^ (2 * H) - u * |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
    rw [fbmCov_apply]; ring
  rw [← sub_mul]
  congr 1
  rw [mul_sub, ← Real.exp_add, ← Real.exp_add, h2fbm]
  have he1 : -u * (s : ℝ) ^ (2 * H) + -u * (t : ℝ) ^ (2 * H) +
      (u * (s : ℝ) ^ (2 * H) + u * (t : ℝ) ^ (2 * H) -
        u * |(t : ℝ) - (s : ℝ)| ^ (2 * H)) =
      -|(t : ℝ) - (s : ℝ)| ^ (2 * H) * u := by ring
  have he2 : -u * (s : ℝ) ^ (2 * H) + -u * (t : ℝ) ^ (2 * H) =
      -((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H)) * u := by ring
  rw [he1, he2, mul_one]
  ring

private lemma tendsto_partial_exp_sub_one (x : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Ico 1 N, x ^ n / (Nat.factorial n : ℝ))
      atTop (𝓝 (Real.exp x - 1)) := by
  have hsum : HasSum (fun n : ℕ ↦ x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have htend := hsum.tendsto_sum_nat.sub_const (1 : ℝ)
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hsplit : ∑ n ∈ Finset.range N, x ^ n / (Nat.factorial n : ℝ) =
      (1 : ℝ) + ∑ n ∈ Finset.Ico 1 N, x ^ n / (Nat.factorial n : ℝ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
    simp
  linarith

private lemma quadForm_exp_sub_one_fbmCov_nonneg {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {I : Finset ℝ≥0} (d : I → ℝ) {u : ℝ} (hu : 0 < u) :
    0 ≤ ∑ i : I, ∑ j : I, d i * d j * (Real.exp (2 * u * fbmCov H i.val j.val) - 1) := by
  have hpsd_fbm := isCovarianceKernel_fbmCov hH0 hH1 I
  let S : ℕ → ℝ := fun N ↦
    ∑ n ∈ Finset.Ico 1 N, ((2 * u) ^ n / (Nat.factorial n : ℝ)) *
      (∑ i : I, ∑ j : I, d i * d j * (fbmCov H i.val j.val) ^ n)
  have hS_nonneg (N : ℕ) : 0 ≤ S N := by
    refine Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) ?_
    have hquad := (hpsd_fbm.hadamard_pow n).dotProduct_mulVec_nonneg d
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum] at hquad
    refine hquad.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hS_tendsto :
      Tendsto S atTop
        (𝓝 (∑ i : I, ∑ j : I, d i * d j * (Real.exp (2 * u * fbmCov H i.val j.val) - 1))) := by
    have hseq : S = fun N ↦
        ∑ i : I, ∑ j : I, d i * d j *
          ∑ n ∈ Finset.Ico 1 N, (2 * u * fbmCov H i.val j.val) ^ n / (Nat.factorial n : ℝ) := by
      ext N
      dsimp only [S]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_pow]
      ring
    rw [hseq]
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    exact (tendsto_partial_exp_sub_one _).const_mul (d i * d j)
  exact ge_of_tendsto hS_tendsto (.of_forall hS_nonneg)

/-- **Positive semidefiniteness of the bifractional Brownian covariance kernel**:
for all parameters `0 < H ≤ 1` and `0 < K ≤ 1`, `bifbmCov H K` is a positive-semidefinite
covariance kernel on `ℝ≥0`. -/
theorem isCovarianceKernel_bifbmCov {H K : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hK0 : 0 < K) (hK1 : K ≤ 1) : IsCovarianceKernel (bifbmCov H K) := by
  rcases hK1.eq_or_lt with rfl | hK_lt
  · rw [bifbmCov_one_right]; exact isCovarianceKernel_fbmCov hH0 hH1
  · set cK : ℝ := ∫ u in Ioi (0 : ℝ), laplacePowerIntegrand K 1 u
    have hcK_pos : 0 < cK := laplacePowerWeight_pos hK0 hK_lt
    have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K * cK := mul_pos (Real.rpow_pos_of_pos two_pos K) hcK_pos
    intro I
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ by
        simpa only [Matrix.of_apply, star_trivial] using bifbmCov_symm H K j.val i.val) fun c ↦ ?_
    suffices hmul :
        0 ≤ ((2 : ℝ) ^ K * cK) *
          (star c ⬝ᵥ ((Matrix.of fun i j : I ↦ bifbmCov H K i j) *ᵥ c)) from
      nonneg_of_mul_nonneg_right hmul h2K_pos
    have hker (i j : I) :
        (2 : ℝ) ^ K * cK * bifbmCov H K i.val j.val =
          ∫ u in Ioi (0 : ℝ),
            (laplacePowerIntegrand K ((i.val : ℝ) ^ (2 * H) + (j.val : ℝ) ^ (2 * H)) u -
              laplacePowerIntegrand K (|(j.val : ℝ) - (i.val : ℝ)| ^ (2 * H)) u) := by
      have ha : 0 ≤ (i.val : ℝ) ^ (2 * H) + (j.val : ℝ) ^ (2 * H) :=
        add_nonneg (Real.rpow_nonneg i.val.coe_nonneg _) (Real.rpow_nonneg j.val.coe_nonneg _)
      have hd : 0 ≤ |(j.val : ℝ) - (i.val : ℝ)| ^ (2 * H) := Real.rpow_nonneg (abs_nonneg _) _
      have hint1 := integrableOn_laplacePowerIntegrand hK0 hK_lt ha
      have hint2 := integrableOn_laplacePowerIntegrand hK0 hK_lt hd
      have hcK_eq : ∫ u in Ioi (0 : ℝ), laplacePowerIntegrand K 1 u = cK := rfl
      rw [integral_sub hint1 hint2, laplacePowerIntegrand_scaling hK0 ha,
        laplacePowerIntegrand_scaling hK0 hd, hcK_eq, ← Real.rpow_mul (abs_nonneg _) (2 * H) K,
        bifbmCov_apply, mul_comm ((2 : ℝ) ^ K) cK, mul_assoc cK ((2 : ℝ) ^ K),
        ← mul_assoc ((2 : ℝ) ^ K) ((2 : ℝ) ^ (-K)), ← Real.rpow_add two_pos, add_neg_cancel,
        Real.rpow_zero, one_mul]
      ring
    let f (i j : I) (u : ℝ) : ℝ :=
      c i * c j *
        (laplacePowerIntegrand K ((i.val : ℝ) ^ (2 * H) + (j.val : ℝ) ^ (2 * H)) u -
          laplacePowerIntegrand K (|(j.val : ℝ) - (i.val : ℝ)| ^ (2 * H)) u)
    have hf_int (i j : I) : IntegrableOn (f i j) (Ioi (0 : ℝ)) :=
      ((integrableOn_laplacePowerIntegrand hK0 hK_lt
          (add_nonneg (Real.rpow_nonneg i.val.coe_nonneg _)
            (Real.rpow_nonneg j.val.coe_nonneg _))).sub
        (integrableOn_laplacePowerIntegrand hK0 hK_lt
          (Real.rpow_nonneg (abs_nonneg _) _))).const_mul (c i * c j)
    have hsum_eq :
        ((2 : ℝ) ^ K * cK) *
            (star c ⬝ᵥ ((Matrix.of fun i j : I ↦ bifbmCov H K i j) *ᵥ c)) =
          ∫ u in Ioi (0 : ℝ), ∑ i : I, ∑ j : I, f i j u := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf_int i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hf_int i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : ∫ u in Ioi (0 : ℝ), f i j u =
          c i * c j * ((2 : ℝ) ^ K * cK * bifbmCov H K i.val j.val) := by
        simp only [f, integral_const_mul, ← hker i j]
      rw [hterm]; ring
    rw [hsum_eq]
    refine setIntegral_nonneg measurableSet_Ioi fun u hu ↦ ?_
    let d : I → ℝ := fun i ↦ c i * Real.exp (-u * (i.val : ℝ) ^ (2 * H))
    have hquad_eq : ∑ i : I, ∑ j : I, f i j u =
        (∑ i : I, ∑ j : I, d i * d j * (Real.exp (2 * u * fbmCov H i.val j.val) - 1)) *
          u ^ (-(1 + K)) := by
      simp only [f, laplacePowerIntegrand_sub_eq, d]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad_eq]
    exact mul_nonneg (quadForm_exp_sub_one_fbmCov_nonneg hH0 hH1 d hu)
      (Real.rpow_nonneg (le_of_lt hu) _)

/-- **Sharpness witness in `H`**: at `(H, K) = (2, 1)`, `bifbmCov 2 1 = fbmCov 2` is not
positive semidefinite. -/
theorem not_isCovarianceKernel_bifbmCov_two : ¬ IsCovarianceKernel (bifbmCov 2 1) := by
  rw [bifbmCov_one_right]
  exact not_isCovarianceKernel_fbmCov_two

/-- **Sharpness witness in `K`**: at `(H, K) = (1, 2)`, `bifbmCov 1 2` violates the
Cauchy–Schwarz inequality `|K(1, 2)| ^ 2 ≤ K(1, 1) * K(2, 2)` (`36 ≤ 16`) and is not a
covariance kernel. -/
theorem not_isCovarianceKernel_bifbmCov_one_two :
    ¬ IsCovarianceKernel (bifbmCov 1 2) := fun h ↦ by
  have hcs := h.sq_le_mul_diag (1 : ℝ≥0) 2
  have h11 : bifbmCov 1 2 1 1 = 1 := by simp
  have h22 : bifbmCov 1 2 2 2 = 16 := by
    rw [bifbmCov_self one_ne_zero two_ne_zero 2, NNReal.coe_ofNat]; norm_num
  have h12 : bifbmCov 1 2 1 2 = 6 := by
    rw [bifbmCov_apply, NNReal.coe_one, NNReal.coe_ofNat]; norm_num
  rw [h11, h22, h12] at hcs
  norm_num at hcs

end BifbmPsd

/-! ### Bifractional Brownian motion predicate and distributional properties -/

section IsBifractionalBrownianMotionDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real-valued stochastic process `W : ℝ≥0 → Ω → ℝ` on `(Ω, P)` is a
**bifractional Brownian motion** with parameters `H K : ℝ` if it is a centered Gaussian process
with covariance kernel `bifbmCov H K` and `P`-almost surely continuous sample paths. -/
structure IsBifractionalBrownianMotion (H K : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- `W` is a Gaussian stochastic process under `P`. -/
  isGaussianProcess : IsGaussianProcess W P
  /-- `W t` has zero expectation under `P` for every `t : ℝ≥0`. -/
  integral_eval : ∀ t : ℝ≥0, ∫ ω, W t ω ∂P = 0
  /-- The covariance of `W s` and `W t` under `P` equals `bifbmCov H K s t`. -/
  covariance_eval : ∀ s t : ℝ≥0, cov[W s, W t; P] = bifbmCov H K s t
  /-- Sample paths `t ↦ W t ω` are `P`-almost surely continuous on `ℝ≥0`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (W · ω)

namespace IsBifractionalBrownianMotion

variable {H K : ℝ} {W V : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The underlying measure `P` of a bifractional Brownian motion is a probability measure. -/
theorem isProbabilityMeasure (hW : IsBifractionalBrownianMotion H K W P) :
    IsProbabilityMeasure P :=
  hW.isGaussianProcess.isProbabilityMeasure

/-- Each coordinate `W t` of a bifractional Brownian motion is `P`-a.e. measurable. -/
theorem aemeasurable (hW : IsBifractionalBrownianMotion H K W P) (t : ℝ≥0) :
    AEMeasurable (W t) P :=
  hW.isGaussianProcess.aemeasurable t

/-- Each coordinate `W t` of a bifractional Brownian motion is integrable under `P`. -/
theorem integrable_eval (hW : IsBifractionalBrownianMotion H K W P) (t : ℝ≥0) :
    Integrable (W t) P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval t).integrable

/-- Each coordinate `W t` of a bifractional Brownian motion belongs to `L²(P)`. -/
theorem memLp_two_eval (hW : IsBifractionalBrownianMotion H K W P) (t : ℝ≥0) :
    MemLp (W t) 2 P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- The variance of `W t` equals `(t : ℝ) ^ (2 * H * K)` whenever `H ≠ 0` and `K ≠ 0`. -/
theorem variance_eval (hW : IsBifractionalBrownianMotion H K W P)
    (hH : H ≠ 0) (hK : K ≠ 0) (t : ℝ≥0) :
    Var[W t; P] = (t : ℝ) ^ (2 * H * K) := by
  rw [← covariance_self (hW.aemeasurable t), hW.covariance_eval t t, bifbmCov_self hH hK]

/-- Marginal Gaussian law of `W t` for `H ≠ 0`, `K ≠ 0`: `W t ∼ N(0, t ^ (2 * H * K))`. -/
theorem hasLaw_eval (hW : IsBifractionalBrownianMotion H K W P)
    (hH : H ≠ 0) (hK : K ≠ 0) (t : ℝ≥0) :
    HasLaw (W t) (gaussianReal 0 (((t : ℝ) ^ (2 * H * K)).toNNReal)) P where
  aemeasurable := hW.aemeasurable t
  map_eq := by
    rw [(hW.isGaussianProcess.hasGaussianLaw_eval t).map_eq_gaussianReal, hW.integral_eval t,
      hW.variance_eval hH hK t]

/-- For `0 < H` and `0 < K`, a bifractional Brownian motion starts at `0` `P`-almost surely. -/
theorem eval_zero_ae_eq_zero (hW : IsBifractionalBrownianMotion H K W P)
    (hH : 0 < H) (hK : 0 < K) : ∀ᵐ ω ∂P, W 0 ω = 0 := by
  have hlaw := hW.hasLaw_eval hH.ne' hK.ne' 0
  rw [NNReal.coe_zero, Real.zero_rpow (by positivity), Real.toNNReal_zero,
    gaussianReal_zero_var] at hlaw
  exact hlaw.ae_eq_of_dirac

/-- Gaussian law of the increment `W t - W s` (`H ≠ 0`, `K ≠ 0`):
`W t - W s ∼ N(0, t ^ (2 * H * K) + s ^ (2 * H * K) - 2 * bifbmCov H K s t)`. -/
theorem hasLaw_sub (hW : IsBifractionalBrownianMotion H K W P)
    (hH : H ≠ 0) (hK : K ≠ 0) (s t : ℝ≥0) :
    HasLaw (W t - W s)
      (gaussianReal 0
        (((t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K) -
          2 * bifbmCov H K s t).toNNReal)) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hgauss : HasGaussianLaw (W t - W s) P := hW.isGaussianProcess.hasGaussianLaw_sub
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal]
  have hmean : ∫ ω, (W t - W s) ω ∂P = 0 := by
    change ∫ ω, (W t ω - W s ω) ∂P = 0
    rw [integral_sub (hW.integrable_eval t) (hW.integrable_eval s), hW.integral_eval t,
      hW.integral_eval s, sub_self]
  have hvar : Var[W t - W s; P] =
      (t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K) - 2 * bifbmCov H K s t := by
    rw [variance_sub (hW.memLp_two_eval t) (hW.memLp_two_eval s),
      hW.variance_eval hH hK t, hW.variance_eval hH hK s, hW.covariance_eval t s, bifbmCov_symm]
    ring
  rw [hmean, hvar]

/-- Exact increment second moment (`H ≠ 0`, `K ≠ 0`):
`∫ ω, (W t ω - W s ω) ^ 2 ∂P = t ^ (2 * H * K) + s ^ (2 * H * K) - 2 * bifbmCov H K s t`. -/
theorem integral_sub_sq (hW : IsBifractionalBrownianMotion H K W P)
    (hH : H ≠ 0) (hK : K ≠ 0) (s t : ℝ≥0) :
    ∫ ω, (W t ω - W s ω) ^ 2 ∂P =
      (t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K) - 2 * bifbmCov H K s t := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hvar :=
    variance_eq_sub (hW.isGaussianProcess.hasGaussianLaw_sub (s := t) (t := s)).memLp_two
  have hmean : ∫ ω, (W t ω - W s ω) ∂P = 0 := by
    rw [integral_sub (hW.integrable_eval t) (hW.integrable_eval s), hW.integral_eval t,
      hW.integral_eval s, sub_self]
  have hvar_eq : Var[W t - W s; P] =
      (t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K) - 2 * bifbmCov H K s t := by
    rw [variance_sub (hW.memLp_two_eval t) (hW.memLp_two_eval s),
      hW.variance_eval hH hK t, hW.variance_eval hH hK s, hW.covariance_eval t s, bifbmCov_symm]
    ring
  simp only [Pi.pow_apply, Pi.sub_apply] at hvar
  rw [hvar_eq, hmean] at hvar
  linarith

private lemma rpow_add_rpow_le_two_rpow_one_sub {a b K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK0 : 0 ≤ K) (hK1 : K ≤ 1) :
    a ^ K + b ^ K ≤ (2 : ℝ) ^ (1 - K) * (a + b) ^ K := by
  have hconc := (Real.concaveOn_rpow hK0 hK1).2 ha hb
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hmid : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hmid, Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconc
  have h2 : a ^ K + b ^ K ≤ 2 * ((a + b) ^ K / (2 : ℝ) ^ K) := by linarith
  calc a ^ K + b ^ K ≤ 2 * ((a + b) ^ K / (2 : ℝ) ^ K) := h2
    _ = ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-K)) * (a + b) ^ K := by
        rw [Real.rpow_one, Real.rpow_neg zero_le_two, div_eq_mul_inv]; ring
    _ = (2 : ℝ) ^ (1 - K) * (a + b) ^ K := by
        rw [← Real.rpow_add two_pos, sub_eq_add_neg]

private lemma bifbm_increment_var_le {H K : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1)
    (s t : ℝ≥0) :
    (t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K) - 2 * bifbmCov H K s t ≤
      (2 : ℝ) ^ (1 - K) * |(t : ℝ) - (s : ℝ)| ^ (2 * H * K) := by
  have hconc := rpow_add_rpow_le_two_rpow_one_sub
    (Real.rpow_nonneg s.coe_nonneg (2 * H)) (Real.rpow_nonneg t.coe_nonneg (2 * H)) hK0.le hK1
  rw [← Real.rpow_mul s.coe_nonneg (2 * H) K, ← Real.rpow_mul t.coe_nonneg (2 * H) K] at hconc
  have h2sub : 2 * bifbmCov H K s t =
      (2 : ℝ) ^ (1 - K) * ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H)) ^ K -
        (2 : ℝ) ^ (1 - K) * |(t : ℝ) - (s : ℝ)| ^ (2 * H * K) := by
    rw [bifbmCov_apply, show (1 - K : ℝ) = 1 + -K by ring, Real.rpow_add two_pos, Real.rpow_one]
    ring
  rw [h2sub]
  linarith

/-- **Increment second-moment upper bound**: for any bifractional Brownian motion with
`0 < H` and `0 < K ≤ 1`,
`∫ ω, (W t ω - W s ω) ^ 2 ∂P ≤ 2 ^ (1 - K) * |t - s| ^ (2 * H * K)`. -/
theorem integral_sub_sq_le (hW : IsBifractionalBrownianMotion H K W P)
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (s t : ℝ≥0) :
    ∫ ω, (W t ω - W s ω) ^ 2 ∂P ≤ (2 : ℝ) ^ (1 - K) * |(t : ℝ) - (s : ℝ)| ^ (2 * H * K) := by
  rw [hW.integral_sub_sq hH0.ne' hK0.ne' s t]
  exact bifbm_increment_var_le hK0 hK1 s t

private lemma covariance_eq_of_ae_eq {P : Measure Ω} {f₁ f₂ g₁ g₂ : Ω → ℝ}
    (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω hωf hωg
  rw [hωf, hωg]

/-- Any `P`-almost-surely continuous modification of a bifractional Brownian motion is again a
bifractional Brownian motion with the same parameters `(H, K)`. -/
theorem congr (hW : IsBifractionalBrownianMotion H K W P) (hWV : IsModification P W V)
    (hV_cont : ∀ᵐ ω ∂P, Continuous (V · ω)) : IsBifractionalBrownianMotion H K V P where
  isGaussianProcess := hW.isGaussianProcess.congr hWV
  integral_eval t := by rw [← integral_congr_ae (hWV t), hW.integral_eval t]
  covariance_eval s t := by
    rw [← covariance_eq_of_ae_eq (hWV s) (hWV t), hW.covariance_eval s t]
  ae_continuous := hV_cont

end IsBifractionalBrownianMotion

/-- **Equivalence with fractional Brownian motion at `K = 1`**: a process
`W : ℝ≥0 → Ω → ℝ` is a bifractional Brownian motion with parameters `(H, 1)` if and only if
it is a fractional Brownian motion with Hurst parameter `H`. -/
theorem isBifractionalBrownianMotion_one_iff_isFractionalBrownianMotion
    {H : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsBifractionalBrownianMotion H 1 W P ↔ IsFractionalBrownianMotion H W P where
  mp hW :=
    { isGaussianProcess := hW.isGaussianProcess
      integral_eval := hW.integral_eval
      covariance_eval := fun s t ↦ by rw [hW.covariance_eval s t, bifbmCov_one_right_apply]
      ae_continuous := hW.ae_continuous }
  mpr hX :=
    { isGaussianProcess := hX.isGaussianProcess
      integral_eval := hX.integral_eval
      covariance_eval := fun s t ↦ by rw [hX.covariance_eval s t, bifbmCov_one_right_apply]
      ae_continuous := hX.ae_continuous }

end IsBifractionalBrownianMotionDef

/-! ### Canonical Kolmogorov–Chentsov construction and non-vacuity witnesses -/

section CanonicalBifbmExistence

private lemma bifbm_canonical_hasLaw_sub {H K : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hK0 : 0 < K) (hK1 : K ≤ 1) (s t : ℝ≥0) :
    HasLaw (fun ω : ℝ≥0 → ℝ ↦ ω t - ω s)
      (gaussianReal 0
        (((t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K) -
          2 * bifbmCov H K s t).toNNReal))
      (gaussianProcessLaw 0 (bifbmCov H K) (isCovarianceKernel_bifbmCov hH0 hH1 hK0 hK1)) := by
  set hK := isCovarianceKernel_bifbmCov hH0 hH1 hK0 hK1
  set P := gaussianProcessLaw 0 (bifbmCov H K) hK
  have hgp : IsGaussianProcess (fun r (ω : ℝ≥0 → ℝ) ↦ ω r) P :=
    isGaussianProcess_eval_gaussianProcessLaw 0 (bifbmCov H K) hK
  have hgauss : HasGaussianLaw (fun ω : ℝ≥0 → ℝ ↦ ω t - ω s) P :=
    hgp.hasGaussianLaw_fun_sub
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal]
  have hmean : ∫ ω, (ω t - ω s) ∂P = 0 := by
    rw [integral_sub (hgp.hasGaussianLaw_eval t).integrable (hgp.hasGaussianLaw_eval s).integrable,
      integral_eval_gaussianProcessLaw 0 (bifbmCov H K) hK t,
      integral_eval_gaussianProcessLaw 0 (bifbmCov H K) hK s]
    simp
  have hvar : Var[fun ω : ℝ≥0 → ℝ ↦ ω t - ω s; P] =
      (t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K) - 2 * bifbmCov H K s t := by
    change Var[(fun ω : ℝ≥0 → ℝ ↦ ω t) - (fun ω : ℝ≥0 → ℝ ↦ ω s); P] = _
    rw [variance_sub (hgp.hasGaussianLaw_eval t).memLp_two (hgp.hasGaussianLaw_eval s).memLp_two,
      variance_eval_gaussianProcessLaw 0 (bifbmCov H K) hK t,
      variance_eval_gaussianProcessLaw 0 (bifbmCov H K) hK s,
      covariance_eval_gaussianProcessLaw 0 (bifbmCov H K) hK t s,
      bifbmCov_self hH0.ne' hK0.ne' t, bifbmCov_self hH0.ne' hK0.ne' s, bifbmCov_symm]
    ring
  rw [hmean, hvar]

private lemma bifbm_canonical_integral_abs_sub_rpow_le {H K : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hK0 : 0 < K) (hK1 : K ≤ 1) {p : ℝ} (hp : 0 < p) (s t : ℝ≥0) :
    ∫ ω, |ω t - ω s| ^ p
        ∂gaussianProcessLaw 0 (bifbmCov H K) (isCovarianceKernel_bifbmCov hH0 hH1 hK0 hK1) ≤
      stdGaussianAbsMoment p * (2 : ℝ) ^ ((1 - K) * (p / 2)) * dist s t ^ (p * (H * K)) := by
  set v : ℝ≥0 :=
    (((t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K) - 2 * bifbmCov H K s t).toNNReal)
  have hlaw := bifbm_canonical_hasLaw_sub hH0 hH1 hK0 hK1 s t
  have hcomp : ∫ ω, |ω t - ω s| ^ p
        ∂gaussianProcessLaw 0 (bifbmCov H K) (isCovarianceKernel_bifbmCov hH0 hH1 hK0 hK1) =
      ∫ z, |z| ^ p ∂gaussianReal 0 v :=
    hlaw.integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)
  rw [hcomp]
  have hv_le : (v : ℝ) ≤ (2 : ℝ) ^ (1 - K) * dist s t ^ (2 * H * K) := by
    have hvar_eq : Var[fun ω : ℝ≥0 → ℝ ↦ ω t - ω s;
        gaussianProcessLaw 0 (bifbmCov H K) (isCovarianceKernel_bifbmCov hH0 hH1 hK0 hK1)] =
        (t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K) - 2 * bifbmCov H K s t := by
      set hcov := isCovarianceKernel_bifbmCov hH0 hH1 hK0 hK1
      set P := gaussianProcessLaw 0 (bifbmCov H K) hcov
      have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 (bifbmCov H K) hcov
      change Var[(fun ω : ℝ≥0 → ℝ ↦ ω t) - (fun ω : ℝ≥0 → ℝ ↦ ω s); P] = _
      rw [variance_sub (hgp.hasGaussianLaw_eval t).memLp_two
        (hgp.hasGaussianLaw_eval s).memLp_two,
        variance_eval_gaussianProcessLaw 0 (bifbmCov H K) hcov t,
        variance_eval_gaussianProcessLaw 0 (bifbmCov H K) hcov s,
        covariance_eval_gaussianProcessLaw 0 (bifbmCov H K) hcov t s,
        bifbmCov_self hH0.ne' hK0.ne' t, bifbmCov_self hH0.ne' hK0.ne' s, bifbmCov_symm]
      ring
    have hvar_nonneg :
        0 ≤ (t : ℝ) ^ (2 * H * K) + (s : ℝ) ^ (2 * H * K) - 2 * bifbmCov H K s t :=
      hvar_eq ▸ variance_nonneg _ _
    rw [Real.coe_toNNReal _ hvar_nonneg, NNReal.dist_eq, abs_sub_comm]
    exact IsBifractionalBrownianMotion.bifbm_increment_var_le hK0 hK1 s t
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne']
    exact mul_nonneg (mul_nonneg (stdGaussianAbsMoment_nonneg p) (Real.rpow_nonneg zero_le_two _))
      (Real.rpow_nonneg dist_nonneg _)
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) =
        fun x : ℝ ↦ (v : ℝ) ^ (p / 2) * |x| ^ p := funext fun x ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
        (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v),
        show (1 / 2 : ℝ) * p = p / 2 by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm ((v : ℝ) ^ (p / 2))]
    have hv_pow : (v : ℝ) ^ (p / 2) ≤ (2 : ℝ) ^ ((1 - K) * (p / 2)) * dist s t ^ (p * (H * K)) := by
      calc (v : ℝ) ^ (p / 2)
          ≤ ((2 : ℝ) ^ (1 - K) * dist s t ^ (2 * H * K)) ^ (p / 2) :=
            Real.rpow_le_rpow (NNReal.coe_nonneg v) hv_le (by positivity)
        _ = ((2 : ℝ) ^ (1 - K)) ^ (p / 2) * (dist s t ^ (2 * H * K)) ^ (p / 2) :=
            Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg dist_nonneg _)
        _ = (2 : ℝ) ^ ((1 - K) * (p / 2)) * dist s t ^ (p * (H * K)) := by
            rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul dist_nonneg]
            congr 2; ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv_pow (stdGaussianAbsMoment_nonneg p)

private lemma bifbm_canonical_isAEKolmogorovProcess {H K : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hK0 : 0 < K) (hK1 : K ≤ 1) {p : ℝ} (hp : 0 < p) :
    IsAEKolmogorovProcess (fun t (ω : ℝ≥0 → ℝ) ↦ ω t)
      (gaussianProcessLaw 0 (bifbmCov H K) (isCovarianceKernel_bifbmCov hH0 hH1 hK0 hK1))
      p (p * (H * K)) (stdGaussianAbsMoment p * (2 : ℝ) ^ ((1 - K) * (p / 2))).toNNReal := by
  set hK := isCovarianceKernel_bifbmCov hH0 hH1 hK0 hK1
  set P := gaussianProcessLaw 0 (bifbmCov H K) hK
  refine ⟨fun t ω ↦ ω t, IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun t ↦ measurable_pi_apply t) (fun s t ↦ ?_) hp (mul_pos hp (mul_pos hH0 hK0)),
    fun _ ↦ EventuallyEq.rfl⟩
  have hlaw := bifbm_canonical_hasLaw_sub hH0 hH1 hK0 hK1 t s
  have hint_real := dist_comm t s ▸ bifbm_canonical_integral_abs_sub_rpow_le hH0 hH1 hK0 hK1 hp t s
  have hg := hlaw.map_eq ▸
    integrable_abs_rpow_gaussianReal
      (((s : ℝ) ^ (2 * H * K) + (t : ℝ) ^ (2 * H * K) - 2 * bifbmCov H K t s).toNNReal) hp.le
  have hint_X : Integrable (fun ω : ℝ≥0 → ℝ ↦ |ω s - ω t| ^ p) P :=
    (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg
  have hlint := ofReal_integral_eq_lintegral_ofReal hint_X
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  calc ∫⁻ ω, edist (ω s) (ω t) ^ p ∂P
      = ∫⁻ ω, ENNReal.ofReal (|ω s - ω t| ^ p) ∂P := lintegral_congr fun ω ↦ by
          rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    _ = ENNReal.ofReal (∫ ω, |ω s - ω t| ^ p ∂P) := hlint.symm
    _ ≤ ENNReal.ofReal
          (stdGaussianAbsMoment p * (2 : ℝ) ^ ((1 - K) * (p / 2)) * dist s t ^ (p * (H * K))) :=
        ENNReal.ofReal_le_ofReal hint_real
    _ = ((stdGaussianAbsMoment p * (2 : ℝ) ^ ((1 - K) * (p / 2))).toNNReal : ℝ≥0∞) *
          edist s t ^ (p * (H * K)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (stdGaussianAbsMoment_nonneg p)
            (Real.rpow_nonneg zero_le_two _)),
          ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← edist_dist]; rfl

/-- **Existence of everywhere-continuous locally Hölder bifractional Brownian motion**:
for all parameters `0 < H ≤ 1` and `0 < K ≤ 1`, there exist a probability measure `P` on the
`[Nontrivial]` canonical path space `ℝ≥0 → ℝ` and a bifractional Brownian motion
`W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ` under `P` whose sample paths are everywhere continuous on `ℝ≥0` and
everywhere `γ`-Hölder on `Set.Icc 0 T` (hence locally `γ`-Hölder on `ℝ≥0`) for every
`0 < γ < H * K` and `T : ℝ≥0`. -/
theorem exists_continuous_isBifractionalBrownianMotion {H K : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hK0 : 0 < K) (hK1 : K ≤ 1) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsBifractionalBrownianMotion H K W P ∧ (∀ ω, Continuous (W · ω)) ∧
      (∀ (ω : ℝ≥0 → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H * K →
        ∀ T : ℝ≥0, MemHolderOn γ (W · ω) (Icc 0 T)) ∧
      (∀ (ω : ℝ≥0 → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H * K →
        MemHolderLocally γ (W · ω)) := by
  classical
  set hK_cov := isCovarianceKernel_bifbmCov hH0 hH1 hK0 hK1
  set P : Measure (ℝ≥0 → ℝ) := gaussianProcessLaw 0 (bifbmCov H K) hK_cov
  let coord : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t
  have hHK_pos : 0 < H * K := mul_pos hH0 hK0
  have hseq (m : ℕ) : ∃ Wm : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
      IsModification P coord Wm ∧ (∀ ω, Continuous (Wm · ω)) ∧
      (∀ (ω : ℝ≥0 → ℝ) (γ : ℝ≥0),
        0 < (γ : ℝ) → (γ : ℝ) < H * K - (H * K) / ((m : ℝ) + 2) →
        ∀ T : ℝ≥0, MemHolderOn γ (Wm · ω) (Icc 0 T)) := by
    have hpm : 0 < ((m : ℝ) + 2) / (H * K) := div_pos (by positivity) hHK_pos
    have hqm : 1 < ((m : ℝ) + 2) / (H * K) * (H * K) := by
      rw [div_mul_cancel₀ _ hHK_pos.ne']; linarith
    obtain ⟨Wm, hWm_mod, hWm_cont, hWm_hold, _, _⟩ :=
      (bifbm_canonical_isAEKolmogorovProcess hH0 hH1 hK0 hK1 hpm)
        |>.exists_locallyHolder_modification_nnreal hqm
    refine ⟨Wm, hWm_mod, hWm_cont, fun ω γ hγ₀ hγ T ↦ hWm_hold ω γ hγ₀ ?_ T⟩
    have hthresh : (((m : ℝ) + 2) / (H * K) * (H * K) - 1) / (((m : ℝ) + 2) / (H * K)) =
        H * K - (H * K) / ((m : ℝ) + 2) := by
      field_simp [hHK_pos.ne', (by positivity : (0 : ℝ) < (m : ℝ) + 2).ne']
    rwa [hthresh]
  choose Wm hWm_mod hWm_cont hWm_hold using hseq
  let Good : (ℝ≥0 → ℝ) → Prop :=
    fun ω ↦ ∀ m : ℕ, ∀ t : ℝ≥0, Wm 0 t ω = Wm m t ω
  have hind_all : ∀ᵐ ω ∂P, Good ω :=
    ae_all_iff.mpr fun m ↦ ((hWm_mod 0).symm.trans (hWm_mod m)).indistinguishable_of_continuous
      (.of_forall (hWm_cont 0)) (.of_forall (hWm_cont m))
  let W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ if Good ω then Wm 0 t ω else 0
  have hW_mod : IsModification P coord W := isModification_iff.mpr fun t ↦ by
    filter_upwards [hWm_mod 0 t, hind_all] with ω hω0 hgood
    simpa only [W, ite_eq_left hgood] using hω0
  have hW_cont (ω : ℝ≥0 → ℝ) : Continuous (W · ω) := by
    by_cases hgood : Good ω
    · rw [show (W · ω) = (Wm 0 · ω) by ext; simp [W, ite_eq_left hgood]]; exact hWm_cont 0 ω
    · rw [show (W · ω) = fun _ ↦ 0 by ext; simp [W, ite_eq_right hgood]]
      exact continuous_const
  have hW_hold (ω : ℝ≥0 → ℝ) (γ : ℝ≥0)
      (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < H * K) (T : ℝ≥0) :
      MemHolderOn γ (W · ω) (Icc 0 T) := by
    by_cases hgood : Good ω
    · have hgap : 0 < H * K - (γ : ℝ) := sub_pos.mpr hγ
      obtain ⟨m, hm⟩ := exists_nat_gt ((H * K) / (H * K - (γ : ℝ)))
      have hdiv_lt : (H * K) / ((m : ℝ) + 2) < H * K - (γ : ℝ) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
        have hm1 : H * K < (m : ℝ) * (H * K - (γ : ℝ)) := (div_lt_iff₀ hgap).mp hm
        nlinarith
      rw [show (W · ω) = (Wm m · ω) by ext t; simp only [W, ite_eq_left hgood]; exact hgood m t]
      exact hWm_hold m ω γ hγ₀ (by linarith) T
    · rw [show (W · ω) = fun _ ↦ 0 by ext; simp [W, ite_eq_right hgood]]
      exact ⟨0, (HolderWith.const (C := 0)).holderOnWith (Icc 0 T)⟩
  have hW_bifbm : IsBifractionalBrownianMotion H K W P :=
    { isGaussianProcess :=
        (isGaussianProcess_eval_gaussianProcessLaw 0 (bifbmCov H K) hK_cov).congr hW_mod
      integral_eval := fun t ↦ by
        rw [← integral_congr_ae (hW_mod t),
          integral_eval_gaussianProcessLaw 0 (bifbmCov H K) hK_cov t]
        rfl
      covariance_eval := fun s t ↦ by
        rw [← IsBifractionalBrownianMotion.covariance_eq_of_ae_eq (hW_mod s) (hW_mod t),
          covariance_eval_gaussianProcessLaw 0 (bifbmCov H K) hK_cov s t]
      ae_continuous := .of_forall hW_cont }
  exact ⟨P, inferInstance, W, hW_bifbm, hW_cont, hW_hold,
    fun ω γ hγ₀ hγ ↦ memHolderLocally_nnreal_iff.mpr (hW_hold ω γ hγ₀ hγ)⟩

/-- **Non-tautology witness on the `[Nontrivial]` canonical path space `ℝ≥0 → ℝ`**: for any
nonzero parameters `H ≠ 0`, `K ≠ 0` and any probability measure `P` on `ℝ≥0 → ℝ`, the identically
zero process is not a bifractional Brownian motion because `Var[0; P] = 0 ≠ 1 = bifbmCov H K 1 1`.
-/
theorem not_isBifractionalBrownianMotion_zero {H K : ℝ} (hH : H ≠ 0) (hK : K ≠ 0)
    (P : Measure (ℝ≥0 → ℝ)) :
    ¬ IsBifractionalBrownianMotion H K (fun _ _ ↦ (0 : ℝ)) P := fun hW ↦ by
  have hvar := hW.variance_eval hH hK 1
  change Var[(0 : (ℝ≥0 → ℝ) → ℝ); P] = ((1 : ℝ≥0) : ℝ) ^ (2 * H * K) at hvar
  rw [variance_zero, NNReal.coe_one, Real.one_rpow] at hvar
  exact zero_ne_one hvar

end CanonicalBifbmExistence

/-! ### $L^2$ maximal inequality for `1 / 2 < H * K` -/

section MaximalInequality

private noncomputable def dyadicPt (T : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) * (2⁻¹ : ℝ≥0) ^ n * T

private lemma dyadicPt_zero (T : ℝ≥0) (n : ℕ) : dyadicPt T n 0 = 0 := by
  simp [dyadicPt]

private lemma dyadicPt_two_pow (T : ℝ≥0) (n : ℕ) : dyadicPt T n (2 ^ n) = T := by
  simp only [dyadicPt]
  rw [← NNReal.coe_inj]
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]

private lemma dyadicPt_succ_two_mul (T : ℝ≥0) (n k : ℕ) :
    dyadicPt T (n + 1) (2 * k) = dyadicPt T n k := by
  simp only [dyadicPt, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  rw [← NNReal.coe_inj]
  push_cast
  ring

private lemma dyadicPt_mem_Icc (T : ℝ≥0) (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ n) :
    dyadicPt T n k ∈ Icc 0 T := by
  refine ⟨zero_le, ?_⟩
  calc dyadicPt T n k ≤ dyadicPt T n (2 ^ n) := by
        dsimp only [dyadicPt]
        gcongr
    _ = T := dyadicPt_two_pow T n

private lemma dyadicPt_sub_abs (T : ℝ≥0) (n k : ℕ) :
    |(dyadicPt T n (k + 1) : ℝ) - (dyadicPt T n k : ℝ)| = (T : ℝ) * (2⁻¹ : ℝ) ^ n := by
  have hdiff : (dyadicPt T n (k + 1) : ℝ) - (dyadicPt T n k : ℝ) = (T : ℝ) * (2⁻¹ : ℝ) ^ n := by
    simp only [dyadicPt, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_inv,
      NNReal.coe_ofNat]
    push_cast
    ring
  rw [hdiff, abs_of_nonneg (by positivity)]

private lemma exists_dyadicPt_dist_lt (T : ℝ≥0) {t₀ : ℝ≥0} (ht₀ : t₀ ∈ Icc 0 T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ k ≤ 2 ^ N, dist (dyadicPt T N k) t₀ < ε := by
  rcases eq_or_ne T 0 with rfl | hT
  · refine ⟨0, 0, by norm_num, ?_⟩
    have ht0 : t₀ = 0 := le_antisymm ht₀.2 zero_le
    simpa [dyadicPt, ht0] using hε
  · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hT_pos) (by norm_num : (2⁻¹ : ℝ) < 1)
    have hstep_pos : (0 : ℝ) < (T : ℝ) * (2⁻¹ : ℝ) ^ N := by positivity
    have hstep_lt : (T : ℝ) * (2⁻¹ : ℝ) ^ N < ε := (lt_div_iff₀' hT_pos).mp hN
    let k : ℕ := Nat.floor ((t₀ : ℝ) / ((T : ℝ) * (2⁻¹ : ℝ) ^ N))
    have hratio_le : (t₀ : ℝ) / ((T : ℝ) * (2⁻¹ : ℝ) ^ N) ≤ (2 : ℝ) ^ N := by
      rw [div_le_iff₀ hstep_pos]
      calc (t₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht₀.2
        _ = (2 : ℝ) ^ N * ((T : ℝ) * (2⁻¹ : ℝ) ^ N) := by
            rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    have hk_le : k ≤ 2 ^ N := by
      have hk1 : (k : ℝ) ≤ (t₀ : ℝ) / ((T : ℝ) * (2⁻¹ : ℝ) ^ N) :=
        Nat.floor_le (div_nonneg t₀.coe_nonneg hstep_pos.le)
      exact_mod_cast hk1.trans hratio_le
    refine ⟨N, k, hk_le, ?_⟩
    have hk_lo : (k : ℝ) * ((T : ℝ) * (2⁻¹ : ℝ) ^ N) ≤ (t₀ : ℝ) :=
      (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg t₀.coe_nonneg hstep_pos.le))
    have hk_hi : (t₀ : ℝ) < ((k : ℝ) + 1) * ((T : ℝ) * (2⁻¹ : ℝ) ^ N) :=
      (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
    rw [NNReal.dist_eq, show (dyadicPt T N k : ℝ) = (k : ℝ) * ((T : ℝ) * (2⁻¹ : ℝ) ^ N) by
      simp only [dyadicPt, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_inv,
        NNReal.coe_ofNat]; ring]
    rw [abs_of_nonpos (sub_nonpos.mpr hk_lo), neg_sub]
    linarith

private noncomputable def dyadicGridSeq (T : ℝ≥0) (p : ℕ × ℕ) : ℝ≥0 :=
  dyadicPt T p.1 (min p.2 (2 ^ p.1))

private lemma dyadicGridSeq_mem_Icc (T : ℝ≥0) (p : ℕ × ℕ) : dyadicGridSeq T p ∈ Icc 0 T :=
  dyadicPt_mem_Icc T p.1 (min_le_right _ _)

private noncomputable def dyadicMaxStep (W : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin (2 ^ n))).sup' Finset.univ_nonempty
    fun k ↦ |W (dyadicPt T n (k.val + 1)) - W (dyadicPt T n k.val)|

private lemma dyadicMaxStep_nonneg (W : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) : 0 ≤ dyadicMaxStep W T n :=
  le_trans (abs_nonneg _)
    (Finset.le_sup' (fun k : Fin (2 ^ n) ↦ |W (dyadicPt T n (k.val + 1)) - W (dyadicPt T n k.val)|)
      (Finset.mem_univ ⟨0, by positivity⟩))

private lemma abs_sub_dyadicPt_le_sum_dyadicMaxStep (W : ℝ≥0 → ℝ) (T : ℝ≥0) :
    ∀ N m : ℕ, m ≤ 2 ^ N →
      |W (dyadicPt T N m) - W 0| ≤ ∑ n ∈ Finset.range (N + 1), dyadicMaxStep W T n := by
  intro N
  induction N with
  | zero =>
    intro m hm
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · rw [dyadicPt_zero, sub_self, abs_zero, zero_add, Finset.range_one, Finset.sum_singleton]
      exact dyadicMaxStep_nonneg W T 0
    · rw [zero_add, Finset.range_one, Finset.sum_singleton]
      let k0 : Fin (2 ^ 0) := ⟨0, by norm_num⟩
      have hsub := Finset.le_sup'
        (f := fun k : Fin (2 ^ 0) ↦ |W (dyadicPt T 0 (k.val + 1)) - W (dyadicPt T 0 k.val)|)
        (Finset.mem_univ k0)
      change |W (dyadicPt T 0 1) - W (dyadicPt T 0 0)| ≤ dyadicMaxStep W T 0 at hsub
      rwa [dyadicPt_zero] at hsub
  | succ N ih =>
    intro m hm
    rw [Finset.sum_range_succ]
    by_cases heven : m % 2 = 0
    · have hm_eq : m = 2 * (m / 2) := by omega
      have hq_le : m / 2 ≤ 2 ^ N := by rw [pow_succ'] at hm; omega
      rw [hm_eq, dyadicPt_succ_two_mul]
      exact (ih (m / 2) hq_le).trans (le_add_of_nonneg_right (dyadicMaxStep_nonneg W T (N + 1)))
    · let q : ℕ := m / 2
      have hm_eq : m = 2 * q + 1 := by omega
      have hq_lt : 2 * q < 2 ^ (N + 1) := by rw [pow_succ'] at hm ⊢; omega
      have hq_le : q ≤ 2 ^ N := by rw [pow_succ'] at hq_lt; omega
      have hstep : |W (dyadicPt T (N + 1) m) - W (dyadicPt T N q)| ≤
          dyadicMaxStep W T (N + 1) := by
        let kq : Fin (2 ^ (N + 1)) := ⟨2 * q, hq_lt⟩
        have hsub := Finset.le_sup'
          (f := fun k : Fin (2 ^ (N + 1)) ↦
            |W (dyadicPt T (N + 1) (k.val + 1)) - W (dyadicPt T (N + 1) k.val)|)
          (Finset.mem_univ kq)
        change |W (dyadicPt T (N + 1) (2 * q + 1)) - W (dyadicPt T (N + 1) (2 * q))| ≤
          dyadicMaxStep W T (N + 1) at hsub
        rwa [← hm_eq, dyadicPt_succ_two_mul] at hsub
      have htri := abs_sub_le (W (dyadicPt T (N + 1) m)) (W (dyadicPt T N q)) (W 0)
      linarith [ih q hq_le]

private lemma aemeasurable_dyadicMaxStep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, AEMeasurable (W t) P) (T : ℝ≥0) (n : ℕ) :
    AEMeasurable (fun ω ↦ dyadicMaxStep (W · ω) T n) P := by
  let term : Fin (2 ^ n) → Ω → ℝ := fun k ω ↦
    |W (dyadicPt T n (k.val + 1)) ω - W (dyadicPt T n k.val) ω|
  have hterm (k : Fin (2 ^ n)) : AEMeasurable (term k) P :=
    continuous_abs.measurable.comp_aemeasurable
      ((hW (dyadicPt T n (k.val + 1))).sub (hW (dyadicPt T n k.val)))
  have hfold : ∀ s : Finset (Fin (2 ^ n)),
      s.Nonempty → ∃ g : Ω → ℝ, AEMeasurable g P ∧
        ∀ (hs : s.Nonempty) (ω : Ω), g ω = s.sup' hs fun k ↦ term k ω := by
    intro s
    refine Finset.induction_on s (fun h ↦ by simp at h) ?_
    intro a t ha ih _
    by_cases ht : t.Nonempty
    · obtain ⟨g, hg_meas, hg_eq⟩ := ih ht
      refine ⟨fun ω ↦ max (term a ω) (g ω), (hterm a).sup hg_meas, fun hs ω ↦ ?_⟩
      change max (term a ω) (g ω) = (insert a t).sup' hs fun k ↦ term k ω
      rw [hg_eq ht ω, Finset.sup'_insert ht]
    · refine ⟨term a, hterm a, fun hs ω ↦ ?_⟩
      have ht_empty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht_empty
      simp
  obtain ⟨g, hg_meas, hg_eq⟩ := hfold Finset.univ Finset.univ_nonempty
  have heq : (fun ω ↦ dyadicMaxStep (W · ω) T n) = g :=
    funext fun ω ↦ (hg_eq Finset.univ_nonempty ω).symm
  exact heq ▸ hg_meas

namespace IsBifractionalBrownianMotion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma eLpNorm_dyadicMaxStep_le (hW : IsBifractionalBrownianMotion H K W P)
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (T : ℝ≥0) (n : ℕ) :
    eLpNorm (fun ω ↦ dyadicMaxStep (W · ω) T n) 2 P ≤
      ENNReal.ofReal
        (√((2 : ℝ) ^ (1 - K)) * (T : ℝ) ^ (H * K) *
          ((2 : ℝ) ^ (-(H * K - 1 / 2))) ^ n) := by
  let M : Ω → ℝ := fun ω ↦ dyadicMaxStep (W · ω) T n
  have hM_meas : AEStronglyMeasurable M P :=
    (aemeasurable_dyadicMaxStep hW.aemeasurable T n).aestronglyMeasurable
  let g (k : Fin (2 ^ n)) (ω : Ω) : ℝ :=
    (W (dyadicPt T n (k.val + 1)) ω - W (dyadicPt T n k.val) ω) ^ 2
  have hg_int (k : Fin (2 ^ n)) : Integrable (g k) P :=
    ((hW.memLp_two_eval _).sub (hW.memLp_two_eval _)).integrable_sq
  have hM_sq_le (ω : Ω) : (M ω) ^ 2 ≤ ∑ k : Fin (2 ^ n), g k ω := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ :
      Finset (Fin (2 ^ n))).Nonempty)
      fun k ↦ |W (dyadicPt T n (k.val + 1)) ω - W (dyadicPt T n k.val) ω|
    have hsq : (M ω) ^ 2 = g k₀ ω := by
      dsimp only [M, dyadicMaxStep, g]
      rw [hk₀, sq_abs]
    rw [hsq]
    exact Finset.single_le_sum (f := fun k ↦ g k ω) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ k₀)
  have hM_sq_int : Integrable (fun ω ↦ (M ω) ^ 2) P := by
    refine (integrable_finsetSum Finset.univ fun k _ ↦ hg_int k).mono'
      (hM_meas.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hM_sq_le ω
  have hterm_int (k : Fin (2 ^ n)) :
      ∫ ω, g k ω ∂P ≤ (2 : ℝ) ^ (1 - K) * ((T : ℝ) * (2⁻¹ : ℝ) ^ n) ^ (2 * H * K) := by
    simpa only [g, dyadicPt_sub_abs] using
      hW.integral_sub_sq_le hH0 hK0 hK1 (dyadicPt T n k.val) (dyadicPt T n (k.val + 1))
  have hint_M_sq : ∫ ω, (M ω) ^ 2 ∂P ≤
      (√((2 : ℝ) ^ (1 - K)) * (T : ℝ) ^ (H * K) *
        ((2 : ℝ) ^ (-(H * K - 1 / 2))) ^ n) ^ 2 := by
    have hsum_le : ∫ ω, (M ω) ^ 2 ∂P ≤ ∑ k : Fin (2 ^ n), ∫ ω, g k ω ∂P := by
      calc ∫ ω, (M ω) ^ 2 ∂P
          ≤ ∫ ω, ∑ k : Fin (2 ^ n), g k ω ∂P :=
            integral_mono hM_sq_int (integrable_finsetSum _ fun k _ ↦ hg_int k) hM_sq_le
        _ = ∑ k : Fin (2 ^ n), ∫ ω, g k ω ∂P :=
            integral_finsetSum _ fun k _ ↦ hg_int k
    have hbound : ∑ k : Fin (2 ^ n), ∫ ω, g k ω ∂P ≤
        (2 : ℝ) ^ n * ((2 : ℝ) ^ (1 - K) * ((T : ℝ) * (2⁻¹ : ℝ) ^ n) ^ (2 * H * K)) := by
      calc ∑ k : Fin (2 ^ n), ∫ ω, g k ω ∂P
          ≤ ∑ _k : Fin (2 ^ n),
              (2 : ℝ) ^ (1 - K) * ((T : ℝ) * (2⁻¹ : ℝ) ^ n) ^ (2 * H * K) :=
            Finset.sum_le_sum fun k _ ↦ hterm_int k
        _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ (1 - K) * ((T : ℝ) * (2⁻¹ : ℝ) ^ n) ^ (2 * H * K)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    refine hsum_le.trans (hbound.trans_eq ?_)
    have hpow_T : ((T : ℝ) * (2⁻¹ : ℝ) ^ n) ^ (2 * H * K) =
        (T : ℝ) ^ (2 * H * K) * ((2 : ℝ) ^ (-(2 * H * K))) ^ n := by
      rw [Real.mul_rpow T.coe_nonneg (by positivity), ← Real.rpow_natCast (2⁻¹ : ℝ) n,
        ← Real.rpow_mul (by norm_num), show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 * H * K))) n,
        ← Real.rpow_mul zero_le_two]
      congr 2; ring
    have hpow_sq : (((2 : ℝ) ^ (-(H * K - 1 / 2))) ^ n) ^ 2 =
        (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(2 * H * K))) ^ n := by
      rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ _) (n * 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ _) n, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    have hT_sq : ((T : ℝ) ^ (H * K)) ^ 2 = (T : ℝ) ^ (2 * H * K) := by
      rw [← Real.rpow_two ((T : ℝ) ^ (H * K)), ← Real.rpow_mul T.coe_nonneg (H * K) 2]
      congr 1; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.rpow_nonneg zero_le_two _), hT_sq, hpow_T, hpow_sq]
    ring
  have hlint : ∫⁻ ω, ‖M ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, (M ω) ^ 2 ∂P) := by
    have heq : (fun ω ↦ ‖M ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal ((M ω) ^ 2) := funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq, ofReal_integral_eq_lintegral_ofReal hM_sq_int (.of_forall fun ω ↦ sq_nonneg (M ω))]
  have heLp_sq : eLpNorm M 2 P ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, (M ω) ^ 2 ∂P) := by
    rw [← hlint]
    exact eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero hM_meas
  have hrhs_nonneg : 0 ≤ √((2 : ℝ) ^ (1 - K)) * (T : ℝ) ^ (H * K) *
      ((2 : ℝ) ^ (-(H * K - 1 / 2))) ^ n := by positivity
  calc eLpNorm M 2 P
      = (eLpNorm M 2 P ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal ((√((2 : ℝ) ^ (1 - K)) * (T : ℝ) ^ (H * K) *
          ((2 : ℝ) ^ (-(H * K - 1 / 2))) ^ n) ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [heLp_sq]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_M_sq) (by norm_num)
    _ = ENNReal.ofReal (√((2 : ℝ) ^ (1 - K)) * (T : ℝ) ^ (H * K) *
          ((2 : ℝ) ^ (-(H * K - 1 / 2))) ^ n) := by
          rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg hrhs_nonneg (by norm_num),
            ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- For a bifractional Brownian motion `W` on `ℝ≥0` and any horizon `T : ℝ≥0`, the finite-horizon
supremum `ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)` is `P`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_sSup_abs_Icc (hW : IsBifractionalBrownianMotion H K W P) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) P := by
  let Z : Ω → ℝ≥0∞ := fun ω ↦ ⨆ p : ℕ × ℕ, ENNReal.ofReal |W (dyadicGridSeq T p) ω|
  have hZ_meas : AEMeasurable Z P := AEMeasurable.iSup fun p ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (hW.aemeasurable (dyadicGridSeq T p)))
  have hZ_eq : (fun ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) =ᵐ[P] fun ω ↦ (Z ω).toReal := by
    filter_upwards [hW.ae_continuous] with ω hω
    obtain ⟨t₀, ht₀, ht₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ≥0), left_mem_Icc.mpr zero_le⟩ hω.abs.continuousOn
    have hsup_eq : sSup ((fun t ↦ |W t ω|) '' Icc 0 T) = |W t₀ ω| :=
      le_antisymm
        (csSup_le ⟨|W t₀ ω|, ⟨t₀, ht₀, rfl⟩⟩ fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ht₀_max ht)
        (le_csSup ⟨|W t₀ ω|, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ht₀_max ht⟩ ⟨t₀, ht₀, rfl⟩)
    have hZ_val : Z ω = ENNReal.ofReal |W t₀ ω| := by
      refine le_antisymm ?_ ?_
      · exact iSup_le fun p ↦ ENNReal.ofReal_le_ofReal (ht₀_max (dyadicGridSeq_mem_Icc T p))
      · have hseq_le (m : ℕ) : ENNReal.ofReal (|W t₀ ω| - ((m : ℝ) + 1)⁻¹) ≤ Z ω := by
          have hcont_t₀ : ContinuousAt (fun t ↦ |W t ω|) t₀ := hω.abs.continuousAt
          obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_t₀ (((m : ℝ) + 1)⁻¹)
            (by positivity)
          obtain ⟨N, k, hk, hdist⟩ := exists_dyadicPt_dist_lt T ht₀ hδ
          have hval_le : |W t₀ ω| - ((m : ℝ) + 1)⁻¹ ≤ |W (dyadicPt T N k) ω| := by
            have hd := hδ_lt hdist
            rw [Real.dist_eq] at hd
            linarith [(abs_lt.mp hd).1]
          have hgrid : dyadicGridSeq T (N, k) = dyadicPt T N k := by
            simp only [dyadicGridSeq, min_eq_left hk]
          exact (ENNReal.ofReal_le_ofReal hval_le).trans
            (le_iSup_of_le (N, k) (by rw [hgrid]))
        have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (|W t₀ ω| - ((m : ℝ) + 1)⁻¹))
            atTop (𝓝 (ENNReal.ofReal |W t₀ ω|)) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact le_of_tendsto htend (.of_forall hseq_le)
    rw [hsup_eq, hZ_val, ENNReal.toReal_ofReal (abs_nonneg _)]
  exact (ENNReal.measurable_toReal.comp_aemeasurable hZ_meas).aestronglyMeasurable.congr hZ_eq.symm

private lemma sSup_abs_Icc_sq_bound (hW : IsBifractionalBrownianMotion H K W P)
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) P ∧
      Integrable (fun ω ↦ (sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) ^ 2) P ∧
      ∫ ω, (sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) ^ 2 ∂P ≤
        (2 : ℝ) ^ (1 - K) / (1 - (2 : ℝ) ^ (-(H * K - 1 / 2))) ^ 2 *
          (T : ℝ) ^ (2 * H * K) := by
  have hY_meas := hW.aestronglyMeasurable_sSup_abs_Icc T
  let M : ℕ → Ω → ℝ := fun n ω ↦ dyadicMaxStep (W · ω) T n
  have hM_meas (n : ℕ) : AEStronglyMeasurable (M n) P :=
    (aemeasurable_dyadicMaxStep hW.aemeasurable T n).aestronglyMeasurable
  let S_enn : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ∑ n ∈ Finset.range N, ENNReal.ofReal (M n ω)
  let S_inf : Ω → ℝ≥0∞ := fun ω ↦ ⨆ N : ℕ, S_enn N ω
  have hS_enn_meas (N : ℕ) : AEMeasurable (S_enn N) P :=
    Finset.aemeasurable_fun_sum _ fun n _ ↦
      ENNReal.measurable_ofReal.comp_aemeasurable (hM_meas n).aemeasurable
  have hS_mono : ∀ ω, Monotone (fun N ↦ (S_enn N ω) ^ 2) := fun ω i j hij ↦ by
    dsimp only
    gcongr
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)
  have hS_tendsto : ∀ ω, Tendsto (fun N ↦ (S_enn N ω) ^ 2) atTop (𝓝 ((S_inf ω) ^ 2)) :=
    fun ω ↦ by
      have hmono' : Monotone (fun N ↦ S_enn N ω) := fun i j hij ↦
        Finset.sum_le_sum_of_subset (Finset.range_mono hij)
      exact (ENNReal.continuous_pow 2).continuousAt.tendsto.comp (tendsto_atTop_iSup hmono')
  let r : ℝ := (2 : ℝ) ^ (-(H * K - 1 / 2))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let L : ℝ := √((2 : ℝ) ^ (1 - K)) * (T : ℝ) ^ (H * K) / (1 - r)
  have hL0 : 0 ≤ L := by positivity
  have hC_eq : L ^ 2 =
      (2 : ℝ) ^ (1 - K) / (1 - (2 : ℝ) ^ (-(H * K - 1 / 2))) ^ 2 * (T : ℝ) ^ (2 * H * K) := by
    dsimp only [L, r]
    have hT_sq : ((T : ℝ) ^ (H * K)) ^ 2 = (T : ℝ) ^ (2 * H * K) := by
      rw [← Real.rpow_two ((T : ℝ) ^ (H * K)), ← Real.rpow_mul T.coe_nonneg (H * K) 2]
      congr 1; ring
    rw [div_pow, mul_pow, Real.sq_sqrt (Real.rpow_nonneg zero_le_two _), hT_sq]
    ring
  have hS_enn_lint_le (N : ℕ) : ∫⁻ ω, (S_enn N ω) ^ 2 ∂P ≤ ENNReal.ofReal (L ^ 2) := by
    let S_real : Ω → ℝ := fun ω ↦ ∑ n ∈ Finset.range N, M n ω
    have hS_real_meas : AEStronglyMeasurable S_real P :=
      Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hM_meas n
    have hS_enorm (ω : Ω) : ‖S_real ω‖ₑ = S_enn N ω := by
      have hnonneg : 0 ≤ S_real ω :=
        Finset.sum_nonneg fun n _ ↦ dyadicMaxStep_nonneg (W · ω) T n
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnonneg,
        ENNReal.ofReal_sum_of_nonneg fun n _ ↦ dyadicMaxStep_nonneg (W · ω) T n]
    have heLp_S : eLpNorm S_real 2 P ≤ ENNReal.ofReal L := by
      have hS_sum : S_real = ∑ n ∈ Finset.range N, M n := by
        ext ω; simp [S_real]
      calc eLpNorm S_real 2 P
          = eLpNorm (∑ n ∈ Finset.range N, M n) 2 P := by rw [hS_sum]
        _ ≤ ∑ n ∈ Finset.range N, eLpNorm (M n) 2 P := eLpNorm_sum_le one_le_two
        _ ≤ ∑ n ∈ Finset.range N,
              ENNReal.ofReal (√((2 : ℝ) ^ (1 - K)) * (T : ℝ) ^ (H * K) * r ^ n) :=
            Finset.sum_le_sum fun n _ ↦ hW.eLpNorm_dyadicMaxStep_le hH0 hK0 hK1 T n
        _ = ENNReal.ofReal
              (∑ n ∈ Finset.range N, √((2 : ℝ) ^ (1 - K)) * (T : ℝ) ^ (H * K) * r ^ n) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
        _ ≤ ENNReal.ofReal L := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            have hgeom := sum_le_hasSum (Finset.range N) (fun _ _ ↦ pow_nonneg hr0 _)
              (hasSum_geometric_of_lt_one hr0 hr1)
            exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by
              dsimp only [L]; ring)
    have hlint_eq : ∫⁻ ω, (S_enn N ω) ^ 2 ∂P = eLpNorm S_real 2 P ^ (2 : ℝ) := by
      have hpow_eq := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero hS_real_meas
      have hpow_eq' : eLpNorm S_real 2 P ^ (2 : ℝ) = ∫⁻ ω, ‖S_real ω‖ₑ ^ (2 : ℝ) ∂P := by
        simpa using hpow_eq
      rw [hpow_eq']
      refine lintegral_congr fun ω ↦ ?_
      rw [hS_enorm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    rw [hlint_eq]
    calc eLpNorm S_real 2 P ^ (2 : ℝ)
        ≤ (ENNReal.ofReal L) ^ (2 : ℝ) := ENNReal.rpow_le_rpow heLp_S (by norm_num)
      _ = ENNReal.ofReal (L ^ 2) := by
          rw [← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg hL0 (by norm_num)]
  have hS_inf_lint_le : ∫⁻ ω, (S_inf ω) ^ 2 ∂P ≤ ENNReal.ofReal (L ^ 2) := by
    have htend := lintegral_tendsto_of_tendsto_of_monotone
      (fun N ↦ (hS_enn_meas N).pow_const 2) (.of_forall hS_mono) (.of_forall hS_tendsto)
    exact le_of_tendsto htend (.of_forall hS_enn_lint_le)
  let Y : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)
  have hY_ae : ∀ᵐ ω ∂P, 0 ≤ Y ω ∧ ENNReal.ofReal (Y ω) ≤ S_inf ω := by
    filter_upwards [hW.ae_continuous, hW.eval_zero_ae_eq_zero hH0 hK0] with ω hω h0
    obtain ⟨t₀, ht₀, ht₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ≥0), left_mem_Icc.mpr zero_le⟩ hω.abs.continuousOn
    have hsup_eq : Y ω = |W t₀ ω| :=
      le_antisymm
        (csSup_le ⟨|W t₀ ω|, ⟨t₀, ht₀, rfl⟩⟩ fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ht₀_max ht)
        (le_csSup ⟨|W t₀ ω|, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ht₀_max ht⟩ ⟨t₀, ht₀, rfl⟩)
    refine ⟨hsup_eq ▸ abs_nonneg _, ?_⟩
    have hgrid_le (p : ℕ × ℕ) : ENNReal.ofReal |W (dyadicGridSeq T p) ω| ≤ S_inf ω := by
      have hchain : |W (dyadicGridSeq T p) ω| ≤ ∑ n ∈ Finset.range (p.1 + 1), M n ω := by
        have hch := abs_sub_dyadicPt_le_sum_dyadicMaxStep (W · ω) T p.1 (min p.2 (2 ^ p.1))
          (min_le_right _ _)
        simpa only [dyadicGridSeq, h0, sub_zero] using hch
      have hchain_enn :
          ENNReal.ofReal |W (dyadicGridSeq T p) ω| ≤ S_enn (p.1 + 1) ω := by
        refine (ENNReal.ofReal_le_ofReal hchain).trans_eq ?_
        exact ENNReal.ofReal_sum_of_nonneg fun n _ ↦ dyadicMaxStep_nonneg (W · ω) T n
      exact hchain_enn.trans (le_iSup (fun N ↦ S_enn N ω) (p.1 + 1))
    have hseq_le (m : ℕ) : ENNReal.ofReal (|W t₀ ω| - ((m : ℝ) + 1)⁻¹) ≤ S_inf ω := by
      have hcont_t₀ : ContinuousAt (fun t ↦ |W t ω|) t₀ := hω.abs.continuousAt
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_t₀ (((m : ℝ) + 1)⁻¹)
        (by positivity)
      obtain ⟨N, k, hk, hdist⟩ := exists_dyadicPt_dist_lt T ht₀ hδ
      have hval_le : |W t₀ ω| - ((m : ℝ) + 1)⁻¹ ≤ |W (dyadicPt T N k) ω| := by
        have hd := hδ_lt hdist
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]
      have hgrid : dyadicGridSeq T (N, k) = dyadicPt T N k := by
        simp only [dyadicGridSeq, min_eq_left hk]
      exact (ENNReal.ofReal_le_ofReal hval_le).trans (hgrid ▸ hgrid_le (N, k))
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (|W t₀ ω| - ((m : ℝ) + 1)⁻¹))
        atTop (𝓝 (ENNReal.ofReal |W t₀ ω|)) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [hsup_eq]
    exact le_of_tendsto htend (.of_forall hseq_le)
  have hY_sq_lint : ∫⁻ ω, ‖(Y ω) ^ 2‖ₑ ∂P ≤ ENNReal.ofReal (L ^ 2) := by
    have hle_ae : (fun ω ↦ ‖(Y ω) ^ 2‖ₑ) ≤ᵐ[P] fun ω ↦ (S_inf ω) ^ 2 := by
      filter_upwards [hY_ae] with ω ⟨hY0, hY_le⟩
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), sq,
        ENNReal.ofReal_mul hY0, ← sq]
      exact pow_le_pow_left hY_le 2
    exact (lintegral_mono_ae hle_ae).trans hS_inf_lint_le
  have hY_sq_int : Integrable (fun ω ↦ (Y ω) ^ 2) P :=
    ⟨hY_meas.pow 2, hY_sq_lint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hY_meas, hY_sq_int, ?_⟩
  rw [← hC_eq, ← ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)]
  have hlint_eq : ENNReal.ofReal (∫ ω, (Y ω) ^ 2 ∂P) = ∫⁻ ω, ‖(Y ω) ^ 2‖ₑ ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hY_sq_int (.of_forall fun ω ↦ sq_nonneg (Y ω))]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  exact hlint_eq ▸ hY_sq_lint

/-- Square-integrability of `ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)` for any bifractional
Brownian motion with `0 < H`, `0 < K ≤ 1`, and `1 / 2 < H * K`. -/
theorem integrable_sSup_abs_Icc_sq (hW : IsBifractionalBrownianMotion H K W P)
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) (T : ℝ≥0) :
    Integrable (fun ω ↦ (sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) ^ 2) P :=
  (hW.sSup_abs_Icc_sq_bound hH0 hK0 hK1 hHK T).2.1

/-- **$L^2$ maximal inequality (explicit constant)**: for any bifractional Brownian motion `W` with
`0 < H`, `0 < K ≤ 1`, and `1 / 2 < H * K`, and every `T : ℝ≥0`, the pathwise supremum
`ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)` is `P`-a.e. strongly measurable and satisfies
`∫ ω, (sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) ^ 2 ∂P ≤`
`(2 ^ (1 - K) / (1 - 2 ^ (-(H * K - 1 / 2))) ^ 2) * T ^ (2 * H * K)`. -/
theorem integral_sSup_abs_Icc_sq_le (hW : IsBifractionalBrownianMotion H K W P)
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) P ∧
      ∫ ω, (sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) ^ 2 ∂P ≤
        (2 : ℝ) ^ (1 - K) / (1 - (2 : ℝ) ^ (-(H * K - 1 / 2))) ^ 2 *
          (T : ℝ) ^ (2 * H * K) :=
  let h := hW.sSup_abs_Icc_sq_bound hH0 hK0 hK1 hHK T
  ⟨h.1, h.2.2⟩

/-- **$L^2$ maximal inequality (horizon-independent constant)**: for any bifractional Brownian
motion `W` with `0 < H`, `0 < K ≤ 1`, and `1 / 2 < H * K`, there exists `C > 0` independent of
`T` such that for every `T : ℝ≥0`, `ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)` is
`P`-a.e. strongly measurable, square-integrable, and satisfies
`∫ ω, (sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) ^ 2 ∂P ≤ C * T ^ (2 * H * K)`. -/
theorem exists_integral_sSup_abs_Icc_sq_le (hW : IsBifractionalBrownianMotion H K W P)
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) :
    ∃ C > 0, ∀ T : ℝ≥0,
      AEStronglyMeasurable (fun ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) P ∧
        Integrable (fun ω ↦ (sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) ^ 2) P ∧
        ∫ ω, (sSup ((fun t ↦ |W t ω|) '' Icc 0 T)) ^ 2 ∂P ≤ C * (T : ℝ) ^ (2 * H * K) := by
  have hr1 : (2 : ℝ) ^ (-(H * K - 1 / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1r : 0 < 1 - (2 : ℝ) ^ (-(H * K - 1 / 2)) := sub_pos.mpr hr1
  exact ⟨(2 : ℝ) ^ (1 - K) / (1 - (2 : ℝ) ^ (-(H * K - 1 / 2))) ^ 2, by positivity,
    fun T ↦ hW.sSup_abs_Icc_sq_bound hH0 hK0 hK1 hHK T⟩

end IsBifractionalBrownianMotion

end MaximalInequality

end ProbabilityTheory
