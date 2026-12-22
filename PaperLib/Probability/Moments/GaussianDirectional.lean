module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Independence.CondExp

/-!
# Gaussian Norm Cubic Moments and Rank-1 Directional Estimator Bounds

This module develops higher and cubic norm moment bounds for standard Gaussian vectors on
`EuclideanSpace ℝ ι`, unbiasedness and $L^2$/$L^1$ risk bounds for the $K$-sample rank-1
Gaussian directional estimator, and a Fubini disintegration bridge for conditional expectations
under independence with specializations to random target vectors:

1. **Gaussian norm higher and cubic moments**: `memLp_norm_stdGaussian` (`MemLp` for every
   natural exponent `p`), `integrable_norm_pow_stdGaussian`, `integrable_norm_cubed_stdGaussian`,
   `integrable_norm_cubed_of_hasLaw_stdGaussian`, `integral_norm_cubed_sq_le_stdGaussian`
   (`(E[‖u‖³])² ≤ (3 + d)³` via Hölder's inequality and `E[‖u‖⁴] = d² + 2d`), and
   `integral_norm_cubed_le_stdGaussian` (`E[‖u‖³] ≤ (3 + d)^(3/2)`).
2. **Rank-1 Gaussian directional estimator**: `gaussianDirectionalEstimator`
   (`(1 / K) • ∑ k, ⟪v, u k⟫_ℝ • u k`), coordinate evaluation API, single-draw unbiasedness
   `E[⟪v, u⟫_ℝ • u] = v`, fourth-order cross-norm identity `E[⟪v, u⟫_ℝ² ‖u‖²] = (d + 2) ‖v‖²`
   via Isserlis' formula, single-draw $L^2$ error `(d + 1) ‖v‖²`, and $K$-sample i.i.d. $L^2$ and
   $L^1$ bounds (`((d + 1)/K) ‖v‖²`, `√((d + 1)/K) ‖v‖`, `√((3d - 1)/K) ‖v‖` for `d ≥ 1`, and
   exact zero error when `d = 0`), proved both on `Measure.pi` and on general probability spaces.
3. **Conditional expectation bridge for independent random vectors**:
   `condExp_comp_aemeasurable_indep`
   (Fubini disintegration of `μ[f X Y | m]` for `m`-measurable `X` and `a.e.`-measurable `Y`
   independent of `m`), together with `integrable_gaussianDirectionalEstimator`,
   `condExp_gaussianDirectionalEstimator_ae`, and
   `condExp_norm_gaussianDirectionalEstimator_sub_le_ae`.
4. **Variance factor comparison**: comparison between `(d + 1)/K` and `(3d - 1)/K` (equality at
   `d = 1` and strict gap for `d ≥ 2`).

## Main declarations

- `ProbabilityTheory.memLp_norm_stdGaussian`,
  `ProbabilityTheory.integrable_norm_pow_stdGaussian`,
  `ProbabilityTheory.integrable_norm_cubed_stdGaussian`,
  `ProbabilityTheory.integrable_norm_cubed_of_hasLaw_stdGaussian`,
  `ProbabilityTheory.integral_norm_cubed_sq_le_stdGaussian`,
  `ProbabilityTheory.integral_norm_cubed_le_stdGaussian`,
  `ProbabilityTheory.integral_norm_cubed_le_of_hasLaw_stdGaussian`.
- `ProbabilityTheory.gaussianDirectionalEstimator`,
  `ProbabilityTheory.gaussianDirectionalEstimator_def`,
  `ProbabilityTheory.gaussianDirectionalEstimator_apply`,
  `ProbabilityTheory.integral_inner_smul_stdGaussian`,
  `ProbabilityTheory.integral_inner_sq_mul_norm_sq_stdGaussian`,
  `ProbabilityTheory.integral_norm_singleDirectional_sub_sq_stdGaussian`,
  `ProbabilityTheory.integral_gaussianDirectionalEstimator`,
  `ProbabilityTheory.integral_gaussianDirectionalEstimator_pi`,
  `ProbabilityTheory.integral_norm_gaussianDirectionalEstimator_sub_sq`,
  `ProbabilityTheory.integral_norm_gaussianDirectionalEstimator_sub_sq_pi`,
  `ProbabilityTheory.integral_norm_gaussianDirectionalEstimator_sub_le`,
  `ProbabilityTheory.integral_norm_gaussianDirectionalEstimator_sub_le_pi`,
  `ProbabilityTheory.integral_norm_gaussianDirectionalEstimator_sub_le_three_sub_one`,
  `ProbabilityTheory.integral_norm_gaussianDirectionalEstimator_sub_le_three_sub_one_pi`,
  `ProbabilityTheory.integral_norm_gaussianDirectionalEstimator_sub_eq_zero_of_card_eq_zero`.
- `ProbabilityTheory.condExp_comp_aemeasurable_indep`,
  `ProbabilityTheory.integrable_gaussianDirectionalEstimator`,
  `ProbabilityTheory.condExp_gaussianDirectionalEstimator_ae`,
  `ProbabilityTheory.condExp_norm_gaussianDirectionalEstimator_sub_le_ae`.
- `ProbabilityTheory.gaussianDirectional_ratio_eq_of_card_one`,
  `ProbabilityTheory.gaussianDirectional_ratio_lt_of_two_le`.

## References

* Konstantinos E. Nikolakakis, Farzin Haddadpour, Dionysios S. Kalogerias, Amin Karbasi,
  *Black-Box Generalization: Stability of Zeroth-Order Learning*, arXiv:2202.06880 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Matrix WithLp
open scoped BigOperators ENNReal InnerProductSpace Nat NNReal ProbabilityTheory
  RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Gaussian Norm Higher & Cubic Moments -/

section GaussianNormMoments

/-- For every natural exponent `p`, the Euclidean norm `u ↦ ‖u‖` belongs to `L^p` under
`stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem memLp_norm_stdGaussian {ι : Type*} [Fintype ι] (p : ℕ) :
    MemLp (fun u : EuclideanSpace ℝ ι ↦ ‖u‖) p (stdGaussian (EuclideanSpace ℝ ι)) :=
  (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ ι)) (p : ℝ≥0∞)
    (ENNReal.natCast_ne_top p)).norm

/-- For every natural exponent `p`, `u ↦ ‖u‖ ^ p` is integrable under
`stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem integrable_norm_pow_stdGaussian {ι : Type*} [Fintype ι] (p : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ p)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · simpa only [norm_norm] using
      (memLp_norm_stdGaussian (ι := ι) p).integrable_norm_pow hp.ne'

/-- The cubed Euclidean norm `u ↦ ‖u‖ ^ 3` is integrable under
`stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem integrable_norm_cubed_stdGaussian {ι : Type*} [Fintype ι] :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ 3) (stdGaussian (EuclideanSpace ℝ ι)) :=
  integrable_norm_pow_stdGaussian 3

/-- For any random vector `U` with law `stdGaussian (EuclideanSpace ℝ ι)` and any natural `p`,
`ω ↦ ‖U ω‖` belongs to `L^p(μ)`. -/
theorem memLp_norm_of_hasLaw_stdGaussian {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) μ) (p : ℕ) :
    MemLp (fun ω ↦ ‖U ω‖) p μ :=
  hU.memLp_fun_comp (memLp_norm_stdGaussian p)

/-- For any random vector `U` with law `stdGaussian (EuclideanSpace ℝ ι)`, `ω ↦ ‖U ω‖ ^ 3` is
`μ`-integrable. -/
theorem integrable_norm_cubed_of_hasLaw_stdGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) μ) :
    Integrable (fun ω ↦ ‖U ω‖ ^ 3) μ :=
  hU.integrable_fun_comp integrable_norm_cubed_stdGaussian

private lemma memLp_norm_sq_stdGaussian {ι : Type*} [Fintype ι] :
    MemLp (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ 2) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
  refine (memLp_two_iff_integrable_sq_norm
    (continuous_norm.pow 2).aestronglyMeasurable).mpr ?_
  simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), ← pow_mul] using
    integrable_norm_pow_stdGaussian (ι := ι) 4

/-- Squared third-moment bound for the Euclidean norm under `stdGaussian (EuclideanSpace ℝ ι)`:
`(∫ u, ‖u‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 ≤ (3 + (Fintype.card ι : ℝ)) ^ 3`. -/
theorem integral_norm_cubed_sq_le_stdGaussian {ι : Type*} [Fintype ι] :
    (∫ u : EuclideanSpace ℝ ι, ‖u‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 ≤
      (3 + (Fintype.card ι : ℝ)) ^ 3 := by
  set γ : Measure (EuclideanSpace ℝ ι) := stdGaussian (EuclideanSpace ℝ ι)
  have hmem2 : MemLp (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ 2) (ENNReal.ofReal 2) γ := by
    convert memLp_norm_sq_stdGaussian (ι := ι)
    norm_num
  have hmem1 : MemLp (fun u : EuclideanSpace ℝ ι ↦ ‖u‖) (ENNReal.ofReal 2) γ := by
    convert memLp_norm_stdGaussian (ι := ι) 2
    norm_num
  have hpq : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hmem2 hmem1
  have hrew3 : (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ 2 * ‖u‖) = fun u ↦ ‖u‖ ^ 3 := by
    ext u
    ring
  have hrew4 : (fun u : EuclideanSpace ℝ ι ↦ (‖u‖ ^ 2) ^ (2 : ℝ)) = fun u ↦ ‖u‖ ^ 4 := by
    ext u
    rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]
    norm_num
  have hrew2 : (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ (2 : ℝ)) = fun u ↦ ‖u‖ ^ 2 := by
    ext u
    exact Real.rpow_two ‖u‖
  rw [hrew3, hrew4, hrew2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hholder
  have hI_nn : 0 ≤ ∫ u : EuclideanSpace ℝ ι, ‖u‖ ^ 3 ∂γ :=
    integral_nonneg fun _ ↦ by positivity
  have hsq :
      (∫ u : EuclideanSpace ℝ ι, ‖u‖ ^ 3 ∂γ) ^ 2 ≤
        (Real.sqrt (∫ u : EuclideanSpace ℝ ι, ‖u‖ ^ 4 ∂γ) *
          Real.sqrt (∫ u : EuclideanSpace ℝ ι, ‖u‖ ^ 2 ∂γ)) ^ 2 :=
    pow_le_pow_left₀ hI_nn hholder 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity),
    Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity),
    integral_norm_pow_four_stdGaussian, integral_norm_sq_stdGaussian] at hsq
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith

/-- Cubic-moment upper bound for the Euclidean norm under `stdGaussian (EuclideanSpace ℝ ι)`:
`∫ u, ‖u‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι) ≤ (3 + (Fintype.card ι : ℝ)) ^ ((3 : ℝ) / 2)`. -/
theorem integral_norm_cubed_le_stdGaussian {ι : Type*} [Fintype ι] :
    ∫ u : EuclideanSpace ℝ ι, ‖u‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      (3 + (Fintype.card ι : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hd : (0 : ℝ) ≤ 3 + (Fintype.card ι : ℝ) := by positivity
  have hsqrt := Real.sqrt_le_sqrt (integral_norm_cubed_sq_le_stdGaussian (ι := ι))
  rw [Real.sqrt_sq (integral_nonneg fun _ ↦ by positivity)] at hsqrt
  refine hsqrt.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (3 + (Fintype.card ι : ℝ)) 3, ← Real.rpow_mul hd]
  norm_num

/-- Cubic-moment upper bound for any random vector `U` with law `stdGaussian (EuclideanSpace ℝ ι)`:
`∫ ω, ‖U ω‖ ^ 3 ∂μ ≤ (3 + (Fintype.card ι : ℝ)) ^ ((3 : ℝ) / 2)`. -/
theorem integral_norm_cubed_le_of_hasLaw_stdGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) μ) :
    ∫ ω, ‖U ω‖ ^ 3 ∂μ ≤ (3 + (Fintype.card ι : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ 3) := continuous_norm.pow 3
  rw [← Function.comp_def (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ 3) U,
    hU.integral_comp hcont.aestronglyMeasurable]
  exact integral_norm_cubed_le_stdGaussian

end GaussianNormMoments

/-! ### Section 2: Rank-1 Gaussian Directional Estimator -/

section DirectionalEstimator

/-- Rank-1 Gaussian directional estimator of `v : EuclideanSpace ℝ ι` from `K` sample directions
`u : Fin K → EuclideanSpace ℝ ι`: `(1 / (K : ℝ)) • ∑ k : Fin K, ⟪v, u k⟫_ℝ • u k`. -/
@[expose]
def gaussianDirectionalEstimator {ι : Type*} [Fintype ι] {K : ℕ}
    (v : EuclideanSpace ℝ ι) (u : Fin K → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 / (K : ℝ)) • ∑ k : Fin K, ⟪v, u k⟫_ℝ • u k

theorem gaussianDirectionalEstimator_def {ι : Type*} [Fintype ι] {K : ℕ}
    (v : EuclideanSpace ℝ ι) (u : Fin K → EuclideanSpace ℝ ι) :
    gaussianDirectionalEstimator v u = (1 / (K : ℝ)) • ∑ k : Fin K, ⟪v, u k⟫_ℝ • u k := rfl

private lemma piLp_sum_apply {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℝ ι) (i : ι) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, PiLp.add_apply, ih]

@[simp, grind =]
theorem gaussianDirectionalEstimator_apply {ι : Type*} [Fintype ι] {K : ℕ}
    (v : EuclideanSpace ℝ ι) (u : Fin K → EuclideanSpace ℝ ι) (i : ι) :
    gaussianDirectionalEstimator v u i = (1 / (K : ℝ)) * ∑ k : Fin K, ⟪v, u k⟫_ℝ * u k i := by
  simp only [gaussianDirectionalEstimator_def, PiLp.smul_apply, piLp_sum_apply, smul_eq_mul]

@[simp]
theorem gaussianDirectionalEstimator_zero {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (u : Fin 0 → EuclideanSpace ℝ ι) :
    gaussianDirectionalEstimator v u = 0 := by
  simp [gaussianDirectionalEstimator_def]

@[simp]
theorem gaussianDirectionalEstimator_one {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (u : Fin 1 → EuclideanSpace ℝ ι) :
    gaussianDirectionalEstimator v u = ⟪v, u 0⟫_ℝ • u 0 := by
  simp [gaussianDirectionalEstimator_def]

private lemma continuous_gaussianDirectionalEstimator {ι : Type*} [Fintype ι]
    (K : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ ι × (Fin K → EuclideanSpace ℝ ι) ↦
      gaussianDirectionalEstimator p.1 p.2) := by
  simp only [gaussianDirectionalEstimator_def]
  fun_prop

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
    show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  congr 1
  norm_num

private lemma memLp_coord_stdGaussian {ι : Type*} [Fintype ι] (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun u : EuclideanSpace ℝ ι ↦ u i) p (stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa only [EuclideanSpace.coe_proj] using
    IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ ι))
      (EuclideanSpace.proj (𝕜 := ℝ) i) p hp

private lemma integrable_inner_smul_stdGaussian {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ ⟪v, u⟫_ℝ • u)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ ι ↦ ⟪v, u⟫_ℝ • u) := by fun_prop
  have hdom : Integrable (fun u : EuclideanSpace ℝ ι ↦ ‖v‖ * ‖u‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (integrable_norm_pow_stdGaussian (ι := ι) 2).const_mul ‖v‖
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v u) (norm_nonneg u)

private lemma integral_inner_mul_inner_stdGaussian {ι : Type*} [Fintype ι]
    (v w : EuclideanSpace ℝ ι) :
    ∫ u : EuclideanSpace ℝ ι, ⟪v, u⟫_ℝ * ⟪w, u⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪v, w⟫_ℝ := by
  have h := covarianceBilin_apply (μ := stdGaussian (EuclideanSpace ℝ ι))
    IsGaussian.memLp_two_id v w
  simp only [covarianceBilin_stdGaussian, id_eq, integral_id_stdGaussian, sub_zero] at h
  exact h.symm

/-- Single-draw unbiasedness of the rank-1 Gaussian directional estimator:
`∫ u, ⟪v, u⟫_ℝ • u ∂stdGaussian (EuclideanSpace ℝ ι) = v`. -/
theorem integral_inner_smul_stdGaussian {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    ∫ u : EuclideanSpace ℝ ι, ⟪v, u⟫_ℝ • u ∂stdGaussian (EuclideanSpace ℝ ι) = v := by
  refine ext_inner_left ℝ fun w ↦ ?_
  simp_rw [← innerSL_apply_apply ℝ w]
  rw [← (innerSL ℝ w).integral_comp_comm (integrable_inner_smul_stdGaussian v)]
  simp_rw [innerSL_apply_apply, real_inner_smul_right,
    integral_inner_mul_inner_stdGaussian v w, real_inner_comm]

/-- Fourth-order inner-product and norm-squared moment under `stdGaussian (EuclideanSpace ℝ ι)`:
`∫ u, ⟪v, u⟫_ℝ ^ 2 * ‖u‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)` equals
`((Fintype.card ι : ℝ) + 2) * ‖v‖ ^ 2`. -/
theorem integral_inner_sq_mul_norm_sq_stdGaussian {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    ∫ u : EuclideanSpace ℝ ι, ⟪v, u⟫_ℝ ^ 2 * ‖u‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      ((Fintype.card ι : ℝ) + 2) * ‖v‖ ^ 2 := by
  classical
  set γ : Measure (EuclideanSpace ℝ ι) := stdGaussian (EuclideanSpace ℝ ι)
  have htriple := holderTriple_four_four_two
  have hpair (i j : ι) : MemLp (fun u : EuclideanSpace ℝ ι ↦ u i * u j) 2 γ :=
    (memLp_coord_stdGaussian i 4 (by simp)).mul (memLp_coord_stdGaussian j 4 (by simp))
  have hint (p : (ι × ι) × ι) :
      Integrable (fun u : EuclideanSpace ℝ ι ↦
        (v p.1.1 * v p.1.2) * (u p.1.1 * u p.1.2 * u p.2 * u p.2)) γ :=
    (((hpair p.1.1 p.1.2).integrable_mul (hpair p.2 p.2)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)).const_mul _
  have hpt (u : EuclideanSpace ℝ ι) :
      ⟪v, u⟫_ℝ ^ 2 * ‖u‖ ^ 2 =
        ∑ p : (ι × ι) × ι, (v p.1.1 * v p.1.2) * (u p.1.1 * u p.1.2 * u p.2 * u p.2) := by
    calc ⟪v, u⟫_ℝ ^ 2 * ‖u‖ ^ 2
        = ((∑ i : ι, v i * u i) * (∑ j : ι, v j * u j)) * (∑ k : ι, u k * u k) := by
            rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
            simp_rw [RCLike.inner_apply, conj_trivial, mul_comm (u _), sq]
      _ = (∑ i : ι, ∑ j : ι, (v i * u i) * (v j * u j)) * (∑ k : ι, u k * u k) := by
            congr 1
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : ι, ∑ j : ι, ∑ k : ι, (v i * v j) * (u i * u j * u k * u k) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ p : (ι × ι) × ι, (v p.1.1 * v p.1.2) * (u p.1.1 * u p.1.2 * u p.2 * u p.2) := by
            simp only [Fintype.sum_prod_type]
  have hisserlis (i j k : ι) :
      ∫ u : EuclideanSpace ℝ ι, u i * u j * u k * u k ∂γ =
        (1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k k +
          (1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j k +
          (1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j k := by
    dsimp only [γ]
    rw [← multivariateGaussian_zero_one]
    exact TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian
      Matrix.PosSemidef.one i j k k
  simp_rw [hpt, integral_finsetSum _ fun p _ ↦ hint p, integral_const_mul, hisserlis,
    Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  have hnorm_sq : ∑ i : ι, v i * v i = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm
  have hterm1 :
      (∑ i : ι, ∑ j : ι, ∑ k : ι,
        (v i * v j) * ((1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k k)) =
        (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
    simp only [Matrix.one_apply, ↓reduceIte, mul_one, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hnorm_sq]
  have hterm2 :
      (∑ i : ι, ∑ j : ι, ∑ k : ι,
        (v i * v j) * ((1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j k)) = ‖v‖ ^ 2 := by
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hnorm_sq]
  rw [hterm1, hterm2]
  ring

/-- Single-draw $L^2$ error identity for the rank-1 Gaussian directional estimator:
`∫ u, ‖⟪v, u⟫_ℝ • u - v‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)` equals
`((Fintype.card ι : ℝ) + 1) * ‖v‖ ^ 2`. -/
theorem integral_norm_singleDirectional_sub_sq_stdGaussian {ι : Type*}
    [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ∫ u : EuclideanSpace ℝ ι, ‖⟪v, u⟫_ℝ • u - v‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      ((Fintype.card ι : ℝ) + 1) * ‖v‖ ^ 2 := by
  set γ : Measure (EuclideanSpace ℝ ι) := stdGaussian (EuclideanSpace ℝ ι)
  have hpt (u : EuclideanSpace ℝ ι) :
      ‖⟪v, u⟫_ℝ • u - v‖ ^ 2 = (⟪v, u⟫_ℝ ^ 2 * ‖u‖ ^ 2 - 2 * ⟪v, u⟫_ℝ ^ 2) + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_comm u v]
    ring
  have hint1 : Integrable (fun u : EuclideanSpace ℝ ι ↦ ⟪v, u⟫_ℝ ^ 2 * ‖u‖ ^ 2) γ := by
    have hcont : Continuous (fun u : EuclideanSpace ℝ ι ↦ ⟪v, u⟫_ℝ ^ 2 * ‖u‖ ^ 2) := by fun_prop
    refine ((integrable_norm_pow_stdGaussian (ι := ι) 4).const_mul (‖v‖ ^ 2)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hcs : ⟪v, u⟫_ℝ ^ 2 ≤ (‖v‖ * ‖u‖) ^ 2 := by
      rw [← sq_abs ⟪v, u⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v u) 2
    calc ⟪v, u⟫_ℝ ^ 2 * ‖u‖ ^ 2
        ≤ (‖v‖ * ‖u‖) ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
      _ = ‖v‖ ^ 2 * ‖u‖ ^ 4 := by ring
  have hint2 : Integrable (fun u : EuclideanSpace ℝ ι ↦ 2 * ⟪v, u⟫_ℝ ^ 2) γ :=
    (IsGaussian.memLp_dual γ (innerSL ℝ v) 2 (by simp)).integrable_sq.const_mul 2
  have hin2 : ∫ u : EuclideanSpace ℝ ι, ⟪v, u⟫_ℝ ^ 2 ∂γ = ‖v‖ ^ 2 := by
    have h := integral_inner_mul_inner_stdGaussian v v
    simpa only [sq, real_inner_self_eq_norm_sq] using h
  simp_rw [hpt]
  rw [integral_add (f := fun u ↦ ⟪v, u⟫_ℝ ^ 2 * ‖u‖ ^ 2 - 2 * ⟪v, u⟫_ℝ ^ 2)
      (g := fun _ ↦ ‖v‖ ^ 2) (hint1.sub hint2) (integrable_const _),
    integral_sub hint1 hint2, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_inner_sq_mul_norm_sq_stdGaussian, hin2]
  ring

private lemma memLp_two_singleDirectional_sub_stdGaussian {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    MemLp (fun u : EuclideanSpace ℝ ι ↦ ⟪v, u⟫_ℝ • u - v) 2
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ ι ↦ ⟪v, u⟫_ℝ • u - v) := by fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have hdom : Integrable (fun u : EuclideanSpace ℝ ι ↦ 2 * ‖v‖ ^ 2 * ‖u‖ ^ 4 + 2 * ‖v‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    ((integrable_norm_pow_stdGaussian (ι := ι) 4).const_mul (2 * ‖v‖ ^ 2)).add
      (integrable_const _)
  refine hdom.mono' (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsub : ‖⟪v, u⟫_ℝ • u - v‖ ≤ ‖v‖ * ‖u‖ ^ 2 + ‖v‖ := by
    calc ‖⟪v, u⟫_ℝ • u - v‖
        ≤ ‖⟪v, u⟫_ℝ • u‖ + ‖v‖ := norm_sub_le _ _
      _ = |⟪v, u⟫_ℝ| * ‖u‖ + ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖v‖ * ‖u‖) * ‖u‖ + ‖v‖ := by gcongr; exact abs_real_inner_le_norm v u
      _ = ‖v‖ * ‖u‖ ^ 2 + ‖v‖ := by ring
  have hsq : ‖⟪v, u⟫_ℝ • u - v‖ ^ 2 ≤ (‖v‖ * ‖u‖ ^ 2 + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsub 2
  nlinarith [sq_nonneg (‖v‖ * ‖u‖ ^ 2 - ‖v‖)]

private lemma estimator_sub_eq {ι : Type*} [Fintype ι] {K : ℕ}
    (hK : 1 ≤ K) (v : EuclideanSpace ℝ ι) (u : Fin K → EuclideanSpace ℝ ι) :
    gaussianDirectionalEstimator v u - v =
      (1 / (K : ℝ)) • ∑ k : Fin K, (⟪v, u k⟫_ℝ • u k - v) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  symm
  calc (1 / (K : ℝ)) • ∑ k : Fin K, (⟪v, u k⟫_ℝ • u k - v)
      = (1 / (K : ℝ)) • (∑ k : Fin K, ⟪v, u k⟫_ℝ • u k - ∑ _ : Fin K, v) := by
          rw [Finset.sum_sub_distrib]
    _ = (1 / (K : ℝ)) • (∑ k : Fin K, ⟪v, u k⟫_ℝ • u k - (K : ℝ) • v) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    _ = (1 / (K : ℝ)) • ∑ k : Fin K, ⟪v, u k⟫_ℝ • u k - (1 / (K : ℝ)) • ((K : ℝ) • v) :=
          smul_sub _ _ _
    _ = gaussianDirectionalEstimator v u - v := by
          rw [gaussianDirectionalEstimator_def, smul_smul, one_div,
            inv_mul_cancel₀ hK_pos.ne', one_smul]

/-- Unbiasedness of the $K$-sample rank-1 Gaussian directional estimator for `1 ≤ K` on any
probability space when each sample `U k` has law `stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem integral_gaussianDirectionalEstimator
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {K : ℕ} (hK : 1 ≤ K)
    (v : EuclideanSpace ℝ ι) (U : Fin K → Ω → EuclideanSpace ℝ ι)
    (hU_law : ∀ k, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ ι)) μ) :
    ∫ ω, gaussianDirectionalEstimator v (fun k ↦ U k ω) ∂μ = v := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hcont : Continuous (fun u : EuclideanSpace ℝ ι ↦ ⟪v, u⟫_ℝ • u) := by fun_prop
  have hint_k (k : Fin K) : Integrable (fun ω ↦ ⟪v, U k ω⟫_ℝ • U k ω) μ :=
    (hU_law k).integrable_fun_comp (integrable_inner_smul_stdGaussian v)
  have hint_k_eq (k : Fin K) : ∫ ω, ⟪v, U k ω⟫_ℝ • U k ω ∂μ = v := by
    have hk := (hU_law k).integral_comp hcont.aestronglyMeasurable
    simp only [Function.comp_apply] at hk
    rw [hk, integral_inner_smul_stdGaussian]
  have hrew : (fun ω ↦ gaussianDirectionalEstimator v (fun k ↦ U k ω)) =
      fun ω ↦ (1 / (K : ℝ)) • ∑ k : Fin K, ⟪v, U k ω⟫_ℝ • U k ω :=
    funext fun _ ↦ rfl
  rw [hrew, integral_smul, integral_finsetSum _ fun k _ ↦ hint_k k]
  simp_rw [hint_k_eq]
  have hsmul : K • v = (K : ℝ) • v := (Nat.cast_smul_eq_nsmul ℝ K v).symm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsmul,
    smul_smul, one_div, inv_mul_cancel₀ hK_pos.ne', one_smul]

/-- Unbiasedness of the $K$-sample rank-1 Gaussian directional estimator for `1 ≤ K` on the
canonical product space `Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι))`. -/
theorem integral_gaussianDirectionalEstimator_pi
    {ι : Type*} [Fintype ι] {K : ℕ} (hK : 1 ≤ K)
    (v : EuclideanSpace ℝ ι) :
    ∫ u : Fin K → EuclideanSpace ℝ ι, gaussianDirectionalEstimator v u
        ∂Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)) = v := by
  have h := integral_gaussianDirectionalEstimator
    (μ := Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)))
    hK v (fun k u ↦ u k)
    fun k ↦ (measurePreserving_eval (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)) k).hasLaw
  simpa only using h

private lemma memLp_two_gaussianDirectionalEstimator_sub
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {K : ℕ} (hK : 1 ≤ K)
    (v : EuclideanSpace ℝ ι) (U : Fin K → Ω → EuclideanSpace ℝ ι)
    (hU_law : ∀ k, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ ι)) μ) :
    MemLp (fun ω ↦ gaussianDirectionalEstimator v (fun k ↦ U k ω) - v) 2 μ := by
  have hrew : (fun ω ↦ gaussianDirectionalEstimator v (fun k ↦ U k ω) - v) =
      fun ω ↦ (1 / (K : ℝ)) • ∑ k : Fin K, (⟪v, U k ω⟫_ℝ • U k ω - v) :=
    funext fun ω ↦ estimator_sub_eq hK v (fun k ↦ U k ω)
  have hsum : MemLp (fun ω ↦ ∑ k : Fin K, (⟪v, U k ω⟫_ℝ • U k ω - v)) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ ↦
      (hU_law k).memLp_fun_comp (memLp_two_singleDirectional_sub_stdGaussian v)
  rw [hrew]
  exact hsum.const_smul (1 / (K : ℝ))

/-- $L^2$ error identity for the $K$-sample i.i.d. rank-1 Gaussian directional estimator on any
probability space when `1 ≤ K`:
`∫ ω, ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖ ^ 2 ∂μ` equals
`(((Fintype.card ι : ℝ) + 1) / (K : ℝ)) * ‖v‖ ^ 2`. -/
theorem integral_norm_gaussianDirectionalEstimator_sub_sq
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {K : ℕ} (hK : 1 ≤ K)
    (v : EuclideanSpace ℝ ι) (U : Fin K → Ω → EuclideanSpace ℝ ι)
    (hU_indep : iIndepFun U μ)
    (hU_law : ∀ k, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ ι)) μ) :
    ∫ ω, ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖ ^ 2 ∂μ =
      (((Fintype.card ι : ℝ) + 1) / (K : ℝ)) * ‖v‖ ^ 2 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ ⟪v, x⟫_ℝ • x - v
  have hg_cont : Continuous g := by fun_prop
  let Z : Fin K → Ω → EuclideanSpace ℝ ι := fun k ω ↦ g (U k ω)
  have hZ_indep : iIndepFun Z μ :=
    hU_indep.comp (fun _ ↦ g) (fun _ ↦ hg_cont.measurable)
  have hZ_memLp (k : Fin K) : MemLp (Z k) 2 μ :=
    (hU_law k).memLp_fun_comp (memLp_two_singleDirectional_sub_stdGaussian v)
  have hZ_int (k : Fin K) : Integrable (Z k) μ := (hZ_memLp k).integrable one_le_two
  have hZ_mean (k : Fin K) : μ[Z k] = 0 := by
    have hk := (hU_law k).integral_comp hg_cont.aestronglyMeasurable
    simp only [Function.comp_apply] at hk
    have hint_g1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫_ℝ • x)
        (stdGaussian (EuclideanSpace ℝ ι)) := integrable_inner_smul_stdGaussian v
    change ∫ ω, g (U k ω) ∂μ = 0
    rw [hk]
    simp only [g]
    rw [integral_sub hint_g1 (integrable_const v), integral_inner_smul_stdGaussian,
      integral_const, probReal_univ, one_smul, sub_self]
  have hZ_sq (k : Fin K) :
      ∫ ω, ‖Z k ω‖ ^ 2 ∂μ = ((Fintype.card ι : ℝ) + 1) * ‖v‖ ^ 2 := by
    have hk := (hU_law k).integral_comp (hg_cont.norm.pow 2).aestronglyMeasurable
    simp only [Function.comp_apply, Pi.pow_apply] at hk
    change ∫ ω, ‖g (U k ω)‖ ^ 2 ∂μ = _
    rw [hk]
    exact integral_norm_singleDirectional_sub_sq_stdGaussian v
  have hZ_cross (k l : Fin K) :
      ∫ ω, ⟪Z k ω, Z l ω⟫_ℝ ∂μ =
        if k = l then ((Fintype.card ι : ℝ) + 1) * ‖v‖ ^ 2 else 0 := by
    split_ifs with hkl
    · subst hkl
      simp_rw [real_inner_self_eq_norm_sq]
      exact hZ_sq k
    · have hbilin := (hZ_indep.indepFun hkl).integral_bilin (hZ_int k) (hZ_int l) (innerSL ℝ)
      simp_rw [← innerSL_apply_apply ℝ]
      rw [hbilin, hZ_mean k, innerSL_apply_apply, inner_zero_left]
  have hint_pair (p : Fin K × Fin K) : Integrable (fun ω ↦ ⟪Z p.1 ω, Z p.2 ω⟫_ℝ) μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪Z p.1 ω, Z p.2 ω⟫_ℝ) μ :=
      (hZ_memLp p.1).aestronglyMeasurable.inner (hZ_memLp p.2).aestronglyMeasurable
    refine ((hZ_memLp p.1).norm.integrable_mul (hZ_memLp p.2).norm).mono' hmeas
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm (Z p.1 ω) (Z p.2 ω)
  have hpt (ω : Ω) :
      ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖ ^ 2 =
        (1 / (K : ℝ)) ^ 2 * ∑ p : Fin K × Fin K, ⟪Z p.1 ω, Z p.2 ω⟫_ℝ := by
    rw [estimator_sub_eq hK v (fun k ↦ U k ω), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    rw [Fintype.sum_prod_type]
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hint_pair p, Fintype.sum_prod_type]
  simp_rw [hZ_cross, Finset.sum_ite_eq, Finset.mem_univ, reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK_pos.ne']

/-- $L^2$ error identity for the $K$-sample rank-1 Gaussian directional estimator on
`Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι))` when `1 ≤ K`. -/
theorem integral_norm_gaussianDirectionalEstimator_sub_sq_pi
    {ι : Type*} [Fintype ι] {K : ℕ} (hK : 1 ≤ K)
    (v : EuclideanSpace ℝ ι) :
    ∫ u : Fin K → EuclideanSpace ℝ ι, ‖gaussianDirectionalEstimator v u - v‖ ^ 2
        ∂Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)) =
      (((Fintype.card ι : ℝ) + 1) / (K : ℝ)) * ‖v‖ ^ 2 := by
  have h := integral_norm_gaussianDirectionalEstimator_sub_sq
    (μ := Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)))
    hK v (fun k u ↦ u k)
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
    fun k ↦ (measurePreserving_eval (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)) k).hasLaw
  simpa only using h

/-- $L^1$ error upper bound for the $K$-sample i.i.d. rank-1 Gaussian directional estimator on any
probability space when `1 ≤ K`:
`∫ ω, ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖ ∂μ` is at most
`Real.sqrt (((Fintype.card ι : ℝ) + 1) / (K : ℝ)) * ‖v‖`. -/
theorem integral_norm_gaussianDirectionalEstimator_sub_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {K : ℕ} (hK : 1 ≤ K)
    (v : EuclideanSpace ℝ ι) (U : Fin K → Ω → EuclideanSpace ℝ ι)
    (hU_indep : iIndepFun U μ)
    (hU_law : ∀ k, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ ι)) μ) :
    ∫ ω, ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖ ∂μ ≤
      Real.sqrt (((Fintype.card ι : ℝ) + 1) / (K : ℝ)) * ‖v‖ := by
  have hmem : MemLp (fun ω ↦ ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖)
      (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_gaussianDirectionalEstimator_sub hK v U hU_law).norm
  have hpq : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (memLp_const (1 : ℝ)) hmem
  have hrew1 :
      (fun ω ↦ (1 : ℝ) * ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖) =
        fun ω ↦ ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖ := by
    ext ω
    ring
  have hrew2 :
      (fun ω ↦ ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖ ^ (2 : ℝ)) =
        fun ω ↦ ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖ ^ 2 := by
    ext ω
    exact Real.rpow_two _
  rw [hrew1, hrew2] at hholder
  have hconst : (∫ _ : Ω, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = 1 := by
    simp
  rw [hconst, one_mul, ← Real.sqrt_eq_rpow,
    integral_norm_gaussianDirectionalEstimator_sub_sq hK v U hU_indep hU_law,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg v)] at hholder
  exact hholder

/-- $L^1$ error upper bound for the $K$-sample rank-1 Gaussian directional estimator on
`Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι))` when `1 ≤ K`. -/
theorem integral_norm_gaussianDirectionalEstimator_sub_le_pi
    {ι : Type*} [Fintype ι] {K : ℕ} (hK : 1 ≤ K)
    (v : EuclideanSpace ℝ ι) :
    ∫ u : Fin K → EuclideanSpace ℝ ι, ‖gaussianDirectionalEstimator v u - v‖
        ∂Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)) ≤
      Real.sqrt (((Fintype.card ι : ℝ) + 1) / (K : ℝ)) * ‖v‖ := by
  have h := integral_norm_gaussianDirectionalEstimator_sub_le
    (μ := Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)))
    hK v (fun k u ↦ u k)
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
    fun k ↦ (measurePreserving_eval (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)) k).hasLaw
  simpa only using h

/-- Relaxed `(3 * d - 1) / K` $L^1$ error upper bound for the $K$-sample i.i.d. rank-1 Gaussian
directional estimator when `1 ≤ Fintype.card ι` and `1 ≤ K`. -/
theorem integral_norm_gaussianDirectionalEstimator_sub_le_three_sub_one
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {K : ℕ} (hι : 1 ≤ Fintype.card ι) (hK : 1 ≤ K)
    (v : EuclideanSpace ℝ ι) (U : Fin K → Ω → EuclideanSpace ℝ ι)
    (hU_indep : iIndepFun U μ)
    (hU_law : ∀ k, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ ι)) μ) :
    ∫ ω, ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖ ∂μ ≤
      Real.sqrt ((3 * (Fintype.card ι : ℝ) - 1) / (K : ℝ)) * ‖v‖ := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr hι
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hdiv : ((Fintype.card ι : ℝ) + 1) / (K : ℝ) ≤
      (3 * (Fintype.card ι : ℝ) - 1) / (K : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hK_nn
  exact (integral_norm_gaussianDirectionalEstimator_sub_le hK v U hU_indep hU_law).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiv) (norm_nonneg v))

/-- Relaxed `(3 * d - 1) / K` $L^1$ error upper bound on
`Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι))` when `1 ≤ Fintype.card ι` and
`1 ≤ K`. -/
theorem integral_norm_gaussianDirectionalEstimator_sub_le_three_sub_one_pi
    {ι : Type*} [Fintype ι] {K : ℕ} (hι : 1 ≤ Fintype.card ι) (hK : 1 ≤ K)
    (v : EuclideanSpace ℝ ι) :
    ∫ u : Fin K → EuclideanSpace ℝ ι, ‖gaussianDirectionalEstimator v u - v‖
        ∂Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)) ≤
      Real.sqrt ((3 * (Fintype.card ι : ℝ) - 1) / (K : ℝ)) * ‖v‖ := by
  have h := integral_norm_gaussianDirectionalEstimator_sub_le_three_sub_one
    (μ := Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)))
    hι hK v (fun k u ↦ u k)
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
    fun k ↦ (measurePreserving_eval (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)) k).hasLaw
  simpa only using h

/-- Exact vanishing of the $L^1$ estimator error when `Fintype.card ι = 0`. -/
theorem integral_norm_gaussianDirectionalEstimator_sub_eq_zero_of_card_eq_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {K : ℕ} (hι : Fintype.card ι = 0)
    (v : EuclideanSpace ℝ ι) (U : Fin K → Ω → EuclideanSpace ℝ ι) :
    ∫ ω, ‖gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖ ∂μ = 0 := by
  have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
  have hpi : Subsingleton (ι → ℝ) := ⟨fun _ _ ↦ funext fun i ↦ hempty.elim i⟩
  have hsub : Subsingleton (EuclideanSpace ℝ ι) :=
    (WithLp.equiv 2 (ι → ℝ)).injective.subsingleton
  have h0 : ∀ ω, gaussianDirectionalEstimator v (fun k ↦ U k ω) = v :=
    fun ω ↦ @Subsingleton.elim _ hsub _ _
  simp only [h0, sub_self, norm_zero, integral_zero]

/-- Exact vanishing of the $L^1$ estimator error on `Measure.pi` when `Fintype.card ι = 0`. -/
theorem integral_norm_gaussianDirectionalEstimator_sub_pi_eq_zero_of_card_eq_zero
    {ι : Type*} [Fintype ι] {K : ℕ} (hι : Fintype.card ι = 0)
    (v : EuclideanSpace ℝ ι) :
    ∫ u : Fin K → EuclideanSpace ℝ ι, ‖gaussianDirectionalEstimator v u - v‖
        ∂Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  have h := integral_norm_gaussianDirectionalEstimator_sub_eq_zero_of_card_eq_zero
    (μ := Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)))
    hι v (fun k u ↦ u k)
  simpa only using h

end DirectionalEstimator

/-! ### Section 3: Conditional Expectation Bridge for Independent Random Vector `V` -/

section ConditionalExpectationBridge

private lemma indep_comap_of_ae_eq {Ω β : Type*} {m mΩ : MeasurableSpace Ω}
    [mβ : MeasurableSpace β] {μ : Measure Ω} {Y Y' : Ω → β}
    (hindep : Indep m (mβ.comap Y) μ) (hYY' : Y =ᵐ[μ] Y') :
    Indep (mβ.comap Y') m μ := by
  refine (Indep_iff (mβ.comap Y') m μ).2 ?_
  rintro s t ⟨u, hu, rfl⟩ ht
  have hset : (Y' ⁻¹' u : Set Ω) =ᵐ[μ] (Y ⁻¹' u : Set Ω) := by
    filter_upwards [hYY'] with ω hω
    simp [Set.mem_preimage, hω]
  have hinter : ((Y' ⁻¹' u) ∩ t : Set Ω) =ᵐ[μ] (t ∩ (Y ⁻¹' u) : Set Ω) := by
    filter_upwards [hYY'] with ω hω
    simp only [Set.mem_inter_iff, Set.mem_preimage, hω, and_comm]
  rw [measure_congr hset, measure_congr hinter]
  exact ((Indep_iff m (mβ.comap Y) μ).1 hindep t (Y ⁻¹' u) ht ⟨u, hu, rfl⟩).trans
    (mul_comm _ _)

/-- **Fubini disintegration of conditional expectation under independence**: if `m ≤ mΩ`, `X` is
`m`-measurable, `Y` is `μ`-almost everywhere measurable and independent of `m`, `f` is jointly
strongly measurable, and `ω ↦ f (X ω) (Y ω)` is `μ`-integrable, then
`μ[fun ω ↦ f (X ω) (Y ω) | m] =ᵐ[μ] fun ω ↦ ∫ y, f (X ω) y ∂(μ.map Y)`. -/
theorem condExp_comp_aemeasurable_indep
    {Ω α β E : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α] [mβ : MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {X : Ω → α} (hX : Measurable[m] X)
    {Y : Ω → β} (hY : AEMeasurable Y μ)
    (hindep : Indep m (mβ.comap Y) μ)
    {f : α → β → E} (hf : StronglyMeasurable (Function.uncurry f))
    (hint : Integrable (fun ω ↦ f (X ω) (Y ω)) μ) :
    μ[fun ω ↦ f (X ω) (Y ω) | m] =ᵐ[μ] fun ω ↦ ∫ y, f (X ω) y ∂(μ.map Y) := by
  let Y' : Ω → β := hY.mk Y
  have hY' : Measurable Y' := hY.measurable_mk
  have hYY' : Y =ᵐ[μ] Y' := hY.ae_eq_mk
  have hindep' : Indep (mβ.comap Y') m μ := indep_comap_of_ae_eq hindep hYY'
  have hae_fun : (fun ω ↦ f (X ω) (Y ω)) =ᵐ[μ] fun ω ↦ f (X ω) (Y' ω) := by
    filter_upwards [hYY'] with ω hω
    rw [hω]
  have hint' : Integrable (fun ω ↦ f (X ω) (Y' ω)) μ := hint.congr hae_fun
  have hmain := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hX hY' hindep' hf hint'
  have hmap : μ.map Y' = μ.map Y := Measure.map_congr hYY'.symm
  refine (condExp_congr_ae hae_fun).trans (hmain.trans (Eventually.of_forall fun ω ↦ ?_))
  rw [hmap]
  rfl

/-- Integrability of `ω ↦ gaussianDirectionalEstimator (V ω) (fun k ↦ U k ω)` when `V` is
integrable, `(fun ω k ↦ U k ω)` is independent of `V`, and each `U k` has law
`stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem integrable_gaussianDirectionalEstimator
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {K : ℕ}
    {V : Ω → EuclideanSpace ℝ ι} (hV : Integrable V μ)
    {U : Fin K → Ω → EuclideanSpace ℝ ι}
    (hVU : IndepFun V (fun ω k ↦ U k ω) μ)
    (hU_law : ∀ k, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ ι)) μ) :
    Integrable (fun ω ↦ gaussianDirectionalEstimator (V ω) (fun k ↦ U k ω)) μ := by
  have hU_aem : AEMeasurable (fun ω k ↦ U k ω) μ :=
    AEMeasurable.of_eval fun k ↦ (hU_law k).aemeasurable
  have haesm :
      AEStronglyMeasurable (fun ω ↦ gaussianDirectionalEstimator (V ω) (fun k ↦ U k ω)) μ :=
    (continuous_gaussianDirectionalEstimator K).comp_aestronglyMeasurable₂
      hV.aestronglyMeasurable hU_aem.aestronglyMeasurable
  have hint_term (k : Fin K) : Integrable (fun ω ↦ ‖V ω‖ * ‖U k ω‖ ^ 2) μ := by
    have hUk_sq : Integrable (fun ω ↦ ‖U k ω‖ ^ 2) μ :=
      (hU_law k).integrable_fun_comp (integrable_norm_pow_stdGaussian 2)
    have hVUk : IndepFun (fun ω ↦ ‖V ω‖) (fun ω ↦ ‖U k ω‖ ^ 2) μ := by
      have hcomp := hVU.comp measurable_id (measurable_pi_apply k)
      exact hcomp.comp measurable_norm (measurable_norm.pow_const 2)
    exact hVUk.integrable_mul hV.norm hUk_sq
  have hdom : Integrable (fun ω ↦ (1 / (K : ℝ)) * ∑ k : Fin K, ‖V ω‖ * ‖U k ω‖ ^ 2) μ :=
    (integrable_finsetSum _ fun k _ ↦ hint_term k).const_mul (1 / (K : ℝ))
  refine hdom.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [gaussianDirectionalEstimator_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (V ω) (U k ω)) (norm_nonneg (U k ω))

/-- Conditional unbiasedness of the rank-1 Gaussian directional estimator given `mV` when `V` is
`mV`-measurable and integrable, and `U` is an i.i.d. `stdGaussian` family independent of `mV`:
`μ[fun ω ↦ gaussianDirectionalEstimator (V ω) (fun k ↦ U k ω) | mV] =ᵐ[μ] V`. -/
theorem condExp_gaussianDirectionalEstimator_ae
    {Ω ι : Type*} {mV mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {K : ℕ} (hK : 1 ≤ K)
    (hmV : mV ≤ mΩ) {V : Ω → EuclideanSpace ℝ ι} (hV_meas : Measurable[mV] V)
    (hV_int : Integrable V μ) {U : Fin K → Ω → EuclideanSpace ℝ ι}
    (hVU_indep : Indep mV (MeasurableSpace.comap (fun ω k ↦ U k ω) inferInstance) μ)
    (hU_indep : iIndepFun U μ)
    (hU_law : ∀ k, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ ι)) μ) :
    μ[fun ω ↦ gaussianDirectionalEstimator (V ω) (fun k ↦ U k ω) | mV] =ᵐ[μ] V := by
  have hVU_fun : IndepFun V (fun ω k ↦ U k ω) μ :=
    indep_of_indep_of_le_left hVU_indep hV_meas.comap_le
  have hint := integrable_gaussianDirectionalEstimator hV_int hVU_fun hU_law
  have hU_aem : AEMeasurable (fun ω k ↦ U k ω) μ :=
    AEMeasurable.of_eval fun k ↦ (hU_law k).aemeasurable
  have hce := condExp_comp_aemeasurable_indep hmV hV_meas hU_aem hVU_indep
    (continuous_gaussianDirectionalEstimator K).stronglyMeasurable hint
  have hpi : (fun k ↦ μ.map (U k)) = fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι) :=
    funext fun k ↦ (hU_law k).map_eq
  have hmap : μ.map (fun ω k ↦ U k ω) =
      Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [hU_indep.map_fun_eq_pi_map fun k ↦ (hU_law k).aemeasurable, hpi]
  refine hce.trans (Eventually.of_forall fun ω ↦ ?_)
  rw [hmap]
  exact integral_gaussianDirectionalEstimator_pi hK (V ω)

/-- Conditional $L^1$ error bound for the rank-1 Gaussian directional estimator given `mV` when
`1 ≤ Fintype.card ι` and `1 ≤ K`:
`μ[fun ω ↦ ‖gaussianDirectionalEstimator (V ω) (fun k ↦ U k ω) - V ω‖ | mV]` is `μ`-a.e. at most
`fun ω ↦ Real.sqrt ((3 * (Fintype.card ι : ℝ) - 1) / (K : ℝ)) * ‖V ω‖`. -/
theorem condExp_norm_gaussianDirectionalEstimator_sub_le_ae
    {Ω ι : Type*} {mV mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {K : ℕ} (hι : 1 ≤ Fintype.card ι) (hK : 1 ≤ K)
    (hmV : mV ≤ mΩ) {V : Ω → EuclideanSpace ℝ ι} (hV_meas : Measurable[mV] V)
    (hV_int : Integrable V μ) {U : Fin K → Ω → EuclideanSpace ℝ ι}
    (hVU_indep : Indep mV (MeasurableSpace.comap (fun ω k ↦ U k ω) inferInstance) μ)
    (hU_indep : iIndepFun U μ)
    (hU_law : ∀ k, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ ι)) μ) :
    μ[fun ω ↦ ‖gaussianDirectionalEstimator (V ω) (fun k ↦ U k ω) - V ω‖ | mV] ≤ᵐ[μ]
      fun ω ↦ Real.sqrt ((3 * (Fintype.card ι : ℝ) - 1) / (K : ℝ)) * ‖V ω‖ := by
  have hVU_fun : IndepFun V (fun ω k ↦ U k ω) μ :=
    indep_of_indep_of_le_left hVU_indep hV_meas.comap_le
  have hint :
      Integrable (fun ω ↦ ‖gaussianDirectionalEstimator (V ω) (fun k ↦ U k ω) - V ω‖) μ :=
    ((integrable_gaussianDirectionalEstimator hV_int hVU_fun hU_law).sub hV_int).norm
  have hU_aem : AEMeasurable (fun ω k ↦ U k ω) μ :=
    AEMeasurable.of_eval fun k ↦ (hU_law k).aemeasurable
  let f : EuclideanSpace ℝ ι → (Fin K → EuclideanSpace ℝ ι) → ℝ :=
    fun v u ↦ ‖gaussianDirectionalEstimator v u - v‖
  have hcont : Continuous (Function.uncurry f) :=
    ((continuous_gaussianDirectionalEstimator K).sub continuous_fst).norm
  have hce := condExp_comp_aemeasurable_indep hmV hV_meas hU_aem hVU_indep
    hcont.stronglyMeasurable hint
  have hpi : (fun k ↦ μ.map (U k)) = fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι) :=
    funext fun k ↦ (hU_law k).map_eq
  have hmap : μ.map (fun ω k ↦ U k ω) =
      Measure.pi (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [hU_indep.map_fun_eq_pi_map fun k ↦ (hU_law k).aemeasurable, hpi]
  refine hce.mono fun ω hω ↦ ?_
  change μ[fun ω' ↦ f (V ω') (fun k ↦ U k ω') | mV] ω ≤ _
  rw [hω, hmap]
  exact integral_norm_gaussianDirectionalEstimator_sub_le_three_sub_one_pi hι hK (V ω)

end ConditionalExpectationBridge

/-! ### Section 4: Variance Factor Comparisons -/

section VarianceFactorComparisons

/-- At dimension `d = 1`, the `(d + 1) / K` and `(3d - 1) / K` variance factors coincide. -/
theorem gaussianDirectional_ratio_eq_of_card_one {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = 1) (K : ℕ) :
    ((Fintype.card ι : ℝ) + 1) / (K : ℝ) = (3 * (Fintype.card ι : ℝ) - 1) / (K : ℝ) := by
  rw [hι]
  norm_num

/-- For every dimension `d ≥ 2` and sample size `K ≥ 1`, there is a strict gap
`(d + 1) / K < (3d - 1) / K` and `√((d + 1) / K) < √((3d - 1) / K)`. -/
theorem gaussianDirectional_ratio_lt_of_two_le {ι : Type*} [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {K : ℕ} (hK : 1 ≤ K) :
    ((Fintype.card ι : ℝ) + 1) / (K : ℝ) < (3 * (Fintype.card ι : ℝ) - 1) / (K : ℝ) ∧
      Real.sqrt (((Fintype.card ι : ℝ) + 1) / (K : ℝ)) <
        Real.sqrt ((3 * (Fintype.card ι : ℝ) - 1) / (K : ℝ)) := by
  have hd : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hι
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hdiv : ((Fintype.card ι : ℝ) + 1) / (K : ℝ) <
      (3 * (Fintype.card ι : ℝ) - 1) / (K : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hK_pos
  exact ⟨hdiv, Real.sqrt_lt_sqrt (by positivity) hdiv⟩

end VarianceFactorComparisons

end ProbabilityTheory

end
