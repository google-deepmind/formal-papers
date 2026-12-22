/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Exponential Orlicz $\psi_2$/$\psi_1$ Product Calculus and Covariance-Adaptive Sub-Gaussian Vectors

Reusable theory for exponential Orlicz $\psi_2$/$\psi_1$ quadratic and product calculus and
covariance-adaptive sub-Gaussian random vectors in the sense of Koltchinskii–Lounici (2017):

1. **Orlicz $\psi_2$/$\psi_1$ square, product, sum, and moment calculus**: exact square identity
   `‖V^2‖_{ψ_1} = ‖V‖_{ψ_2}^2` (and Vershynin Lemma 5.14 bounds), Young-inequality product bound
   `‖U * V‖_{ψ_1} ≤ ‖U‖_{ψ_2} * ‖V‖_{ψ_2}`, exact $\psi_1$ triangle inequality without a factor
   of $2$ via `MeasureTheory.eLuxemburgNorm_add_le`, finite-sum $\psi_1$ subadditivity, and sharp
   second- and fourth-moment Orlicz bounds (`E[V^2] ≤ ‖V‖_{ψ_2}^2`, `E[W^2] ≤ 2 ‖W‖_{ψ_1}^2`,
   `E[V^4] ≤ 2 ‖V‖_{ψ_2}^4`).
2. **Vector $\psi_\alpha$-norm and covariance-adaptive sub-Gaussian random vectors**:
   `vecPsiOrliczNorm`, `IsSubgaussianCovVec`, covariance-matrix integral bridges for zero-mean
   $L^2$ vectors (`TauCeti.covMatrix`, quadratic form, and trace), and coordinate, squared-norm,
   norm, and fourth-moment bounds in terms of `TauCeti.covMatrix (μ.map X)` and its trace and
   `Matrix.intrinsicDim`.
3. **Nontrivial positive and negative witnesses**: a concrete scaled independent Rademacher vector
   `scaledRademacherVec` on `EuclideanSpace ℝ (Fin 2)` with positive-definite diagonal covariance
   $\mathrm{diag}(1, 4)$ and a Pareto heavy-tailed vector refuting `IsSubgaussianCovVec`.

## Main definitions

* `ProbabilityTheory.vecPsiOrliczNorm`: directional $\psi_\alpha$ Orlicz norm of a random vector
  on `EuclideanSpace ℝ ι`.
* `ProbabilityTheory.IsSubgaussianCovVec`: Koltchinskii–Lounici covariance-adaptive
  $K$-sub-Gaussian random vector predicate.
* `ProbabilityTheory.scaledRademacherVec`: scaled two-dimensional Rademacher vector in
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

* Square, product, sum, and moment calculus:
  `ProbabilityTheory.eOrliczPsiNorm_one_sq_eq_sq_eOrliczPsiNorm_two`,
  `ProbabilityTheory.memOrliczPsi_one_sq_iff_memOrliczPsi_two`,
  `ProbabilityTheory.psiOrliczNorm_one_sq_eq_sq_psiOrliczNorm_two`,
  `ProbabilityTheory.psiOrliczNorm_two_sq_le_one_sq_and_le_two_mul`,
  `ProbabilityTheory.eOrliczPsiNorm_one_mul_le_mul_eOrliczPsiNorm_two`,
  `ProbabilityTheory.memOrliczPsi_one_mul_of_memOrliczPsi_two`,
  `ProbabilityTheory.psiOrliczNorm_one_mul_le_mul_psiOrliczNorm_two`,
  `ProbabilityTheory.eOrliczPsiNorm_one_add_le`, `ProbabilityTheory.memOrliczPsi_one_add`,
  `ProbabilityTheory.psiOrliczNorm_one_add_le`, `ProbabilityTheory.eOrliczPsiNorm_one_sum_le`,
  `ProbabilityTheory.memOrliczPsi_one_sum`, `ProbabilityTheory.psiOrliczNorm_one_sum_le`,
  `ProbabilityTheory.integral_sq_le_of_memOrliczPsi_two`,
  `ProbabilityTheory.integral_sq_le_of_memOrliczPsi_one`,
  `ProbabilityTheory.integral_pow_four_le_of_memOrliczPsi_two`.
* Vector $\psi_\alpha$-norm and covariance bridges:
  `ProbabilityTheory.vecPsiOrliczNorm_def`, `ProbabilityTheory.vecPsiOrliczNorm_nonneg`,
  `ProbabilityTheory.psiOrliczNorm_inner_le_vecPsiOrliczNorm_of_norm_eq_one`,
  `ProbabilityTheory.isSubgaussianCovVec_def`, `ProbabilityTheory.isSubgaussianCovVec_iff`,
  `ProbabilityTheory.covMatrix_map_apply_eq_integral_mul`,
  `ProbabilityTheory.integral_inner_sq_eq_quadForm_covMatrix`,
  `ProbabilityTheory.integral_norm_sq_eq_trace_covMatrix`.
* Sub-Gaussian vector moment and norm bounds:
  `ProbabilityTheory.IsSubgaussianCovVec.vecPsiOrliczNorm_two_le`,
  `ProbabilityTheory.IsSubgaussianCovVec.psiOrliczNorm_two_coord_le`,
  `ProbabilityTheory.IsSubgaussianCovVec.memOrliczPsi_one_norm_sq`,
  `ProbabilityTheory.IsSubgaussianCovVec.psiOrliczNorm_one_norm_sq_le`,
  `ProbabilityTheory.IsSubgaussianCovVec.psiOrliczNorm_one_norm_sq_le_intrinsicDim`,
  `ProbabilityTheory.IsSubgaussianCovVec.memOrliczPsi_two_norm`,
  `ProbabilityTheory.IsSubgaussianCovVec.psiOrliczNorm_two_norm_le`,
  `ProbabilityTheory.IsSubgaussianCovVec.integral_inner_pow_four_le`,
  `ProbabilityTheory.IsSubgaussianCovVec.integral_coord_pow_four_le`,
  `ProbabilityTheory.IsSubgaussianCovVec.integral_coord_sq_mul_sq_le`,
  `ProbabilityTheory.IsSubgaussianCovVec.integral_norm_pow_four_le`.
* Witnesses: `ProbabilityTheory.scaledRademacherVec_def`,
  `ProbabilityTheory.scaledRademacherVec_apply`,
  `ProbabilityTheory.exists_nontrivial_isSubgaussianCovVec_witness`,
  `ProbabilityTheory.exists_nontrivial_not_isSubgaussianCovVec_pareto_witness`.

## References

* V. Koltchinskii and K. Lounici, *Concentration inequalities and moment bounds for sample
  covariance operators*, Bernoulli **23** (2017), no. 1, 110–133, `doi:10.3150/15-bej730`.
* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge Series in Statistical and Probabilistic Mathematics **47**, Cambridge University Press,
  Cambridge, 2018, ISBN 9781108415194, `doi:10.1017/9781108231596`.
* R. Vershynin, *Introduction to the non-asymptotic analysis of random matrices*, in
  *Compressed Sensing*, Cambridge University Press, Cambridge, 2012, 210–268, Lemma 5.14.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer Series in Statistics, Springer, New York, 1996,
  ISBN 0-387-94640-3, `doi:10.1007/978-1-4757-2545-2`.
* D. L. Hanson and F. T. Wright, *A Bound on Tail Probabilities for Quadratic Forms in Independent
  Random Variables*, Ann. Math. Statist. **42** (1971), no. 3, 1079–1083,
  `doi:10.1214/aoms/1177693335`.

## Tags

exponential Orlicz norm, sub-Gaussian vector, sub-exponential, covariance matrix,
intrinsic dimension, Koltchinskii-Lounici
-/

public section

noncomputable section

open Finset Filter MeasureTheory Real WithLp
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Exponential Orlicz $\psi_2$/$\psi_1$ square, product, sum, and moment calculus -/

section OrliczPsiCalculus

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma lintegral_psiOrlicz_two_eq_one_sq (V : Ω → ℝ) (μ : Measure Ω) (c : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|V ω| / (c : ℝ))) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|(V ω) ^ 2| / ((c ^ 2 : ℝ≥0) : ℝ))) ∂μ :=
  lintegral_congr fun ω ↦ by
    congr 1
    simp only [psiOrlicz_def, Real.rpow_two, Real.rpow_one, NNReal.coe_pow, abs_pow, sq_abs,
      div_pow]

/-- Exact extended square identity linking `ψ_1` and `ψ_2`:
`eOrliczPsiNorm 1 (fun ω ↦ (V ω) ^ 2) μ = (eOrliczPsiNorm 2 V μ) ^ 2`. -/
theorem eOrliczPsiNorm_one_sq_eq_sq_eOrliczPsiNorm_two (V : Ω → ℝ) (μ : Measure Ω) :
    eOrliczPsiNorm 1 (fun ω ↦ (V ω) ^ 2) μ = (eOrliczPsiNorm 2 V μ) ^ 2 := by
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.rpow_natCast, Nat.cast_ofNat,
      ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)]
    rw [eOrliczPsiNorm_def 2 V μ]
    refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
    rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two,
      ← ENNReal.coe_pow, eOrliczPsiNorm_def]
    exact iInf₂_le_of_le (c ^ 2) (pow_pos hc 2)
      (iInf_le _ (by rwa [← lintegral_psiOrlicz_two_eq_one_sq]))
  · rw [eOrliczPsiNorm_def]
    refine le_iInf₂ fun d hd ↦ le_iInf fun hint ↦ ?_
    set c : ℝ≥0 := NNReal.sqrt d
    have hc : 0 < c := NNReal.sqrt_pos.mpr hd
    have hcsq : c ^ 2 = d := NNReal.sq_sqrt d
    have hle : eOrliczPsiNorm 2 V μ ≤ (c : ℝ≥0∞) := by
      rw [eOrliczPsiNorm_def]
      exact iInf₂_le_of_le c hc (iInf_le _ (by rwa [lintegral_psiOrlicz_two_eq_one_sq, hcsq]))
    calc (eOrliczPsiNorm 2 V μ) ^ 2 ≤ ((c : ℝ≥0∞) ^ 2) := by gcongr
      _ = (d : ℝ≥0∞) := by rw [← ENNReal.coe_pow, hcsq]

/-- Square characterization of `MemOrliczPsi 2` via `MemOrliczPsi 1`:
`MemOrliczPsi 1 (fun ω ↦ (V ω) ^ 2) μ ↔ MemOrliczPsi 2 V μ`. -/
theorem memOrliczPsi_one_sq_iff_memOrliczPsi_two (V : Ω → ℝ) (μ : Measure Ω) :
    MemOrliczPsi 1 (fun ω ↦ (V ω) ^ 2) μ ↔ MemOrliczPsi 2 V μ := by
  simp only [memOrliczPsi_iff, eOrliczPsiNorm_one_sq_eq_sq_eOrliczPsiNorm_two, ne_eq,
    ENNReal.pow_eq_top_iff, OfNat.ofNat_ne_zero, not_false_eq_true, and_true]

/-- Exact real-valued square identity linking `ψ_1` and `ψ_2`:
`psiOrliczNorm 1 (fun ω ↦ (V ω) ^ 2) μ = (psiOrliczNorm 2 V μ) ^ 2`. -/
theorem psiOrliczNorm_one_sq_eq_sq_psiOrliczNorm_two (V : Ω → ℝ) (μ : Measure Ω) :
    psiOrliczNorm 1 (fun ω ↦ (V ω) ^ 2) μ = (psiOrliczNorm 2 V μ) ^ 2 := by
  rw [psiOrliczNorm_def, psiOrliczNorm_def, eOrliczPsiNorm_one_sq_eq_sq_eOrliczPsiNorm_two,
    ENNReal.toReal_pow]

/-- Vershynin Lemma 5.14 two-sided comparison for `‖V^2‖_{ψ_1}` and `‖V‖_{ψ_2}^2`:
`‖V‖_{ψ_2}^2 ≤ ‖V^2‖_{ψ_1} ≤ 2 * ‖V‖_{ψ_2}^2`. -/
theorem psiOrliczNorm_two_sq_le_one_sq_and_le_two_mul (V : Ω → ℝ) (μ : Measure Ω) :
    (psiOrliczNorm 2 V μ) ^ 2 ≤ psiOrliczNorm 1 (fun ω ↦ (V ω) ^ 2) μ ∧
      psiOrliczNorm 1 (fun ω ↦ (V ω) ^ 2) μ ≤ 2 * (psiOrliczNorm 2 V μ) ^ 2 := by
  rw [psiOrliczNorm_one_sq_eq_sq_psiOrliczNorm_two]
  exact ⟨le_rfl, by nlinarith [sq_nonneg (psiOrliczNorm 2 V μ)]⟩

/-- **Exact triangle inequality for `eOrliczPsiNorm 1`** (with unit constant, no factor of `2`),
inherited from `MeasureTheory.eLuxemburgNorm_add_le` for `MeasureTheory.expYoung`. -/
theorem eOrliczPsiNorm_one_add_le {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) :
    eOrliczPsiNorm 1 (X + Y) μ ≤ eOrliczPsiNorm 1 X μ + eOrliczPsiNorm 1 Y μ := by
  rw [eOrliczPsiNorm_one_eq_eLuxemburgNorm, eOrliczPsiNorm_one_eq_eLuxemburgNorm,
    eOrliczPsiNorm_one_eq_eLuxemburgNorm]
  exact MeasureTheory.eLuxemburgNorm_add_le MeasureTheory.isYoungFunction_expYoung hX hY

/-- Closure of `MemOrliczPsi 1 · μ` under addition of a.e.-strongly-measurable variables. -/
theorem memOrliczPsi_one_add {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hXm : MemOrliczPsi 1 X μ) (hYm : MemOrliczPsi 1 Y μ) :
    MemOrliczPsi 1 (X + Y) μ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hXm, hYm⟩) (eOrliczPsiNorm_one_add_le hX hY)

/-- **Exact triangle inequality for `psiOrliczNorm 1`** (with unit constant, no factor of `2`). -/
theorem psiOrliczNorm_one_add_le {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hXm : MemOrliczPsi 1 X μ) (hYm : MemOrliczPsi 1 Y μ) :
    psiOrliczNorm 1 (X + Y) μ ≤ psiOrliczNorm 1 X μ + psiOrliczNorm 1 Y μ := by
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXm, hYm⟩)
    (eOrliczPsiNorm_one_add_le hX hY)
  rwa [← psiOrliczNorm_def, ENNReal.toReal_add hXm hYm, ← psiOrliczNorm_def,
    ← psiOrliczNorm_def] at hto

/-- Extended finite-sum triangle inequality for `eOrliczPsiNorm 1`. -/
theorem eOrliczPsiNorm_one_sum_le {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} {μ : Measure Ω}
    (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ) :
    eOrliczPsiNorm 1 (fun ω ↦ ∑ i ∈ s, X i ω) μ ≤ ∑ i ∈ s, eOrliczPsiNorm 1 (X i) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (eOrliczPsiNorm_zero zero_lt_one μ).le
  | @insert a s' ha ih =>
    have hXa : AEStronglyMeasurable (X a) μ := hX a (mem_insert_self a s')
    have hXs' : ∀ i ∈ s', AEStronglyMeasurable (X i) μ :=
      fun i hi ↦ hX i (mem_insert_of_mem hi)
    have hsum_m : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s', X i ω) μ :=
      Finset.aestronglyMeasurable_fun_sum s' hXs'
    have hfun : (fun ω ↦ ∑ i ∈ insert a s', X i ω) = X a + fun ω ↦ ∑ i ∈ s', X i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (eOrliczPsiNorm_one_add_le hXa hsum_m).trans (add_le_add_right (ih hXs') _)

/-- Closure of `MemOrliczPsi 1 · μ` under finite sums of a.e.-strongly-measurable variables. -/
theorem memOrliczPsi_one_sum {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} {μ : Measure Ω}
    (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ) (hmem : ∀ i ∈ s, MemOrliczPsi 1 (X i) μ) :
    MemOrliczPsi 1 (fun ω ↦ ∑ i ∈ s, X i ω) μ :=
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr hmem) (eOrliczPsiNorm_one_sum_le s hX)

/-- **Finite-sum triangle inequality for `psiOrliczNorm 1`** (with unit constant). -/
theorem psiOrliczNorm_one_sum_le {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} {μ : Measure Ω}
    (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ) (hmem : ∀ i ∈ s, MemOrliczPsi 1 (X i) μ) :
    psiOrliczNorm 1 (fun ω ↦ ∑ i ∈ s, X i ω) μ ≤ ∑ i ∈ s, psiOrliczNorm 1 (X i) μ := by
  have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hmem) (eOrliczPsiNorm_one_sum_le s hX)
  rw [← psiOrliczNorm_def, ENNReal.toReal_sum hmem] at hto
  exact hto

private lemma ofReal_psiOrlicz_one_mul_le {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    ENNReal.ofReal (psiOrlicz 1 (|u * v| / ((a * b : ℝ≥0) : ℝ))) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (psiOrlicz 2 (|u| / (a : ℝ))) +
        ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (psiOrlicz 2 (|v| / (b : ℝ))) := by
  set x : ℝ := |u| / (a : ℝ)
  set y : ℝ := |v| / (b : ℝ)
  have ha' : (0 : ℝ) < (a : ℝ) := ha
  have hb' : (0 : ℝ) < (b : ℝ) := hb
  have hxy : |u * v| / ((a * b : ℝ≥0) : ℝ) = x * y := by
    dsimp only [x, y]
    rw [abs_mul, NNReal.coe_mul]
    field_simp [ha'.ne', hb'.ne']
  have hyoung : x * y ≤ (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2 := by
    nlinarith [sq_nonneg (x - y)]
  have hconv := convexOn_exp.2 (Set.mem_univ (x ^ 2)) (Set.mem_univ (y ^ 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hreal : psiOrlicz 1 (|u * v| / ((a * b : ℝ≥0) : ℝ)) ≤
      (1 / 2 : ℝ) * psiOrlicz 2 x + (1 / 2 : ℝ) * psiOrlicz 2 y := by
    rw [hxy, psiOrlicz_def, psiOrlicz_def, psiOrlicz_def, Real.rpow_one, Real.rpow_two,
      Real.rpow_two]
    linarith [(Real.exp_le_exp.mpr hyoung).trans hconv]
  have hnn1 : 0 ≤ psiOrlicz 2 x := psiOrlicz_nonneg 2 (by positivity)
  have hnn2 : 0 ≤ psiOrlicz 2 y := psiOrlicz_nonneg 2 (by positivity)
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hnn1) (mul_nonneg (by norm_num) hnn2),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]

/-- **Extended Orlicz product inequality**: `‖U * V‖_{ψ_1} ≤ ‖U‖_{ψ_2} * ‖V‖_{ψ_2}` for
a.e.-strongly-measurable `U, V : Ω → ℝ`. -/
theorem eOrliczPsiNorm_one_mul_le_mul_eOrliczPsiNorm_two {U V : Ω → ℝ} {μ : Measure Ω}
    (hU : AEStronglyMeasurable U μ) (hV : AEStronglyMeasurable V μ) :
    eOrliczPsiNorm 1 (fun ω ↦ U ω * V ω) μ ≤ eOrliczPsiNorm 2 U μ * eOrliczPsiNorm 2 V μ := by
  -- Step 1: Discharge degenerate zero and infinite norm cases.
  rcases eq_or_ne (eOrliczPsiNorm 2 U μ) 0 with hU0 | hU0
  · have hUV0 : (fun ω ↦ U ω * V ω) =ᵐ[μ] 0 :=
      ((eOrliczPsiNorm_eq_zero_iff two_pos hU).mp hU0).mono fun ω hω ↦ by simp [hω]
    rw [eOrliczPsiNorm_congr_ae hUV0, eOrliczPsiNorm_zero zero_lt_one, hU0, zero_mul]
  rcases eq_or_ne (eOrliczPsiNorm 2 V μ) 0 with hV0 | hV0
  · have hUV0 : (fun ω ↦ U ω * V ω) =ᵐ[μ] 0 :=
      ((eOrliczPsiNorm_eq_zero_iff two_pos hV).mp hV0).mono fun ω hω ↦ by simp [hω]
    rw [eOrliczPsiNorm_congr_ae hUV0, eOrliczPsiNorm_zero zero_lt_one, hV0, mul_zero]
  rcases eq_or_ne (eOrliczPsiNorm 2 U μ) ⊤ with hUt | hUt
  · rw [hUt, ENNReal.top_mul hV0]; exact le_top
  rcases eq_or_ne (eOrliczPsiNorm 2 V μ) ⊤ with hVt | hVt
  · rw [hVt, ENNReal.mul_top hU0]; exact le_top
  -- Step 2: Lift finite positive norms and unpack threshold attainment integrals.
  lift eOrliczPsiNorm 2 U μ to ℝ≥0 using hUt with a ha
  lift eOrliczPsiNorm 2 V μ to ℝ≥0 using hVt with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr hU0)
  have hb0 : 0 < b := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr hV0)
  have hUa : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|U ω| / (a : ℝ))) ∂μ ≤ 1 :=
    (eOrliczPsiNorm_le_coe_iff two_pos hU ha0).mp ha.symm.le
  have hVb : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|V ω| / (b : ℝ))) ∂μ ≤ 1 :=
    (eOrliczPsiNorm_le_coe_iff two_pos hV hb0).mp hb.symm.le
  -- Step 3: Integrate the pointwise Young-convexity bound to verify scale `a * b`.
  have hUVm : AEStronglyMeasurable (fun ω ↦ U ω * V ω) μ := hU.mul hV
  rw [← ENNReal.coe_mul, eOrliczPsiNorm_le_coe_iff zero_lt_one hUVm (mul_pos ha0 hb0)]
  have hmU : AEMeasurable
      (fun ω ↦ ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (psiOrlicz 2 (|U ω| / (a : ℝ)))) μ := by
    have h1 : AEMeasurable (fun ω ↦ psiOrlicz 2 (|U ω| / (a : ℝ))) μ := by
      simp_rw [psiOrlicz_def, Real.rpow_two]
      exact (((hU.norm.aemeasurable.div_const (a : ℝ)).pow_const 2).exp).sub_const 1
    exact h1.ennreal_ofReal.const_mul _
  refine (lintegral_mono fun ω ↦ ofReal_psiOrlicz_one_mul_le ha0 hb0 (U ω) (V ω)).trans ?_
  rw [lintegral_add_left' hmU, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (add_le_add (mul_le_mul_of_nonneg_left hUa zero_le)
    (mul_le_mul_of_nonneg_left hVb zero_le)).trans_eq (by
      rw [mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- Products of `MemOrliczPsi 2` a.e.-strongly-measurable variables lie in `MemOrliczPsi 1`. -/
theorem memOrliczPsi_one_mul_of_memOrliczPsi_two {U V : Ω → ℝ} {μ : Measure Ω}
    (hU : AEStronglyMeasurable U μ) (hV : AEStronglyMeasurable V μ)
    (hUm : MemOrliczPsi 2 U μ) (hVm : MemOrliczPsi 2 V μ) :
    MemOrliczPsi 1 (fun ω ↦ U ω * V ω) μ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hUm hVm)
    (eOrliczPsiNorm_one_mul_le_mul_eOrliczPsiNorm_two hU hV)

/-- **Real-valued Orlicz product inequality**: for a.e.-strongly-measurable `U, V ∈ L^{ψ_2}(μ)`,
`psiOrliczNorm 1 (fun ω ↦ U ω * V ω) μ ≤ psiOrliczNorm 2 U μ * psiOrliczNorm 2 V μ`. -/
theorem psiOrliczNorm_one_mul_le_mul_psiOrliczNorm_two {U V : Ω → ℝ} {μ : Measure Ω}
    (hU : AEStronglyMeasurable U μ) (hV : AEStronglyMeasurable V μ)
    (hUm : MemOrliczPsi 2 U μ) (hVm : MemOrliczPsi 2 V μ) :
    psiOrliczNorm 1 (fun ω ↦ U ω * V ω) μ ≤ psiOrliczNorm 2 U μ * psiOrliczNorm 2 V μ := by
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hUm hVm)
    (eOrliczPsiNorm_one_mul_le_mul_eOrliczPsiNorm_two hU hV)
  rwa [← psiOrliczNorm_def, ENNReal.toReal_mul, ← psiOrliczNorm_def, ← psiOrliczNorm_def] at hto

/-- Second-moment bound for `L^{ψ_2}(μ)`: `∫ ω, (V ω) ^ 2 ∂μ ≤ (psiOrliczNorm 2 V μ) ^ 2`. -/
theorem integral_sq_le_of_memOrliczPsi_two {V : Ω → ℝ} {μ : Measure Ω}
    (hV : AEStronglyMeasurable V μ) (hmem : MemOrliczPsi 2 V μ) :
    ∫ ω, (V ω) ^ 2 ∂μ ≤ (psiOrliczNorm 2 V μ) ^ 2 := by
  have hsq_m : AEStronglyMeasurable (fun ω ↦ (V ω) ^ 2) μ :=
    (continuous_pow 2).comp_aestronglyMeasurable hV
  have hsq_mem : MemOrliczPsi 1 (fun ω ↦ (V ω) ^ 2) μ :=
    (memOrliczPsi_one_sq_iff_memOrliczPsi_two V μ).mpr hmem
  have h := integral_abs_le_psiOrliczNorm_one hsq_m hsq_mem
  have habs : (fun ω ↦ |(V ω) ^ 2|) = fun ω ↦ (V ω) ^ 2 :=
    funext fun ω ↦ abs_of_nonneg (sq_nonneg (V ω))
  rw [habs, psiOrliczNorm_one_sq_eq_sq_psiOrliczNorm_two] at h
  exact h

/-- Second-moment bound for `L^{ψ_1}(μ)`: `∫ ω, (W ω) ^ 2 ∂μ ≤ 2 * (psiOrliczNorm 1 W μ) ^ 2`. -/
theorem integral_sq_le_of_memOrliczPsi_one {W : Ω → ℝ} {μ : Measure Ω}
    (hW : AEStronglyMeasurable W μ) (hmem : MemOrliczPsi 1 W μ) :
    ∫ ω, (W ω) ^ 2 ∂μ ≤ 2 * (psiOrliczNorm 1 W μ) ^ 2 := by
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 W μ) with hzero | hpos
  · have hW0 : W =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_one hW).mp
      ((ENNReal.toReal_eq_zero_iff _).mp hzero.symm |>.resolve_right hmem)
    have hsq0 : (fun ω ↦ (W ω) ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      hW0.mono fun _ hω ↦ by simp [hω]
    rw [integral_congr_ae hsq0, integral_zero, ← hzero]; norm_num
  · set s : ℝ := psiOrliczNorm 1 W μ
    have hmod := lintegral_psiOrlicz_div_psiOrliczNorm_le_one zero_lt_one hW hmem hpos
    have hpt : ∀ ω, ENNReal.ofReal ((W ω) ^ 2) ≤
        ENNReal.ofReal (2 * s ^ 2) * ENNReal.ofReal (psiOrlicz 1 (|W ω| / s)) := fun ω ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set u : ℝ := |W ω| / s
      have hu : 0 ≤ u := div_nonneg (abs_nonneg _) hpos.le
      have hquad : u ^ 2 / 2 ≤ Real.exp u - 1 := by
        have h := Real.sum_le_exp_of_nonneg hu 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
        rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial_succ]] at h
        linarith
      have hWeq : (W ω) ^ 2 = s ^ 2 * u ^ 2 := by
        dsimp only [u]; rw [div_pow, sq_abs]; field_simp [hpos.ne']
      rw [psiOrlicz_def, Real.rpow_one, hWeq]
      nlinarith [sq_nonneg s]
    have hlint : ∫⁻ ω, ENNReal.ofReal ((W ω) ^ 2) ∂μ ≤ ENNReal.ofReal (2 * s ^ 2) := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (mul_le_mul_of_nonneg_left hmod zero_le).trans_eq (mul_one _)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((continuous_pow 2).comp_aestronglyMeasurable hW)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

/-- Fourth-moment bound for `L^{ψ_2}(μ)`: `∫ ω, (V ω) ^ 4 ∂μ ≤ 2 * (psiOrliczNorm 2 V μ) ^ 4`. -/
theorem integral_pow_four_le_of_memOrliczPsi_two {V : Ω → ℝ} {μ : Measure Ω}
    (hV : AEStronglyMeasurable V μ) (hmem : MemOrliczPsi 2 V μ) :
    ∫ ω, (V ω) ^ 4 ∂μ ≤ 2 * (psiOrliczNorm 2 V μ) ^ 4 := by
  have hsq_m : AEStronglyMeasurable (fun ω ↦ (V ω) ^ 2) μ :=
    (continuous_pow 2).comp_aestronglyMeasurable hV
  have hsq_mem : MemOrliczPsi 1 (fun ω ↦ (V ω) ^ 2) μ :=
    (memOrliczPsi_one_sq_iff_memOrliczPsi_two V μ).mpr hmem
  have h := integral_sq_le_of_memOrliczPsi_one hsq_m hsq_mem
  rw [psiOrliczNorm_one_sq_eq_sq_psiOrliczNorm_two] at h
  simpa only [← pow_mul] using h

end OrliczPsiCalculus

/-! ### Section 2: Vector $\psi_\alpha$-norm, covariance bridges, and sub-Gaussian random vectors -/

section SubgaussianCovVec

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Directional $\psi_\alpha$ Orlicz norm of a random vector `X : Ω → EuclideanSpace ℝ ι`:
`sSup {r | ∃ u, ‖u‖ = 1 ∧ r = psiOrliczNorm α (fun ω ↦ ⟪X ω, u⟫_ℝ) μ}`. -/
@[expose] def vecPsiOrliczNorm [Fintype ι] (α : ℝ) (X : Ω → EuclideanSpace ℝ ι)
    (μ : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧
    r = psiOrliczNorm α (fun ω ↦ ⟪X ω, u⟫_ℝ) μ}

/-- Definitional expansion of `ProbabilityTheory.vecPsiOrliczNorm`. -/
lemma vecPsiOrliczNorm_def [Fintype ι] (α : ℝ) (X : Ω → EuclideanSpace ℝ ι) (μ : Measure Ω) :
    vecPsiOrliczNorm α X μ =
      sSup {r : ℝ | ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧
        r = psiOrliczNorm α (fun ω ↦ ⟪X ω, u⟫_ℝ) μ} := rfl

/-- Nonnegativity of `ProbabilityTheory.vecPsiOrliczNorm`. -/
theorem vecPsiOrliczNorm_nonneg [Fintype ι] (α : ℝ) (X : Ω → EuclideanSpace ℝ ι)
    (μ : Measure Ω) : 0 ≤ vecPsiOrliczNorm α X μ := by
  rw [vecPsiOrliczNorm_def]
  exact Real.sSup_nonneg fun r ⟨u, _, hu⟩ ↦ hu ▸ psiOrliczNorm_nonneg α _ μ

/-- Evaluation bound for `ProbabilityTheory.vecPsiOrliczNorm` at any unit vector `u` when the
directional norms are uniformly bounded. -/
theorem psiOrliczNorm_inner_le_vecPsiOrliczNorm_of_norm_eq_one [Fintype ι] {α : ℝ}
    {X : Ω → EuclideanSpace ℝ ι} {μ : Measure Ω}
    (hbdd : BddAbove {r : ℝ | ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧
      r = psiOrliczNorm α (fun ω ↦ ⟪X ω, u⟫_ℝ) μ})
    {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    psiOrliczNorm α (fun ω ↦ ⟪X ω, u⟫_ℝ) μ ≤ vecPsiOrliczNorm α X μ :=
  le_csSup hbdd ⟨u, hu, rfl⟩

/-- **Covariance-adaptive sub-Gaussian random vector** (Koltchinskii–Lounici 2017): a centered
square-integrable random vector `X : Ω → EuclideanSpace ℝ ι` whose one-dimensional marginals
satisfy `‖⟪X, u⟫‖_{ψ_2} ≤ K * √(E[⟪X, u⟫^2])` uniformly over all `u ∈ EuclideanSpace ℝ ι`
for a constant `K > 0`. -/
@[expose] def IsSubgaussianCovVec [Fintype ι] (X : Ω → EuclideanSpace ℝ ι) (μ : Measure Ω)
    (K : ℝ) : Prop :=
  0 < K ∧ MemLp X 2 μ ∧ ∫ ω, X ω ∂μ = 0 ∧
    ∀ u : EuclideanSpace ℝ ι,
      MemOrliczPsi 2 (fun ω ↦ ⟪X ω, u⟫_ℝ) μ ∧
        psiOrliczNorm 2 (fun ω ↦ ⟪X ω, u⟫_ℝ) μ ≤ K * Real.sqrt (∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ)

/-- Definitional expansion of `ProbabilityTheory.IsSubgaussianCovVec`. -/
lemma isSubgaussianCovVec_def [Fintype ι] (X : Ω → EuclideanSpace ℝ ι) (μ : Measure Ω) (K : ℝ) :
    IsSubgaussianCovVec X μ K =
      (0 < K ∧ MemLp X 2 μ ∧ ∫ ω, X ω ∂μ = 0 ∧
        ∀ u : EuclideanSpace ℝ ι,
          MemOrliczPsi 2 (fun ω ↦ ⟪X ω, u⟫_ℝ) μ ∧
            psiOrliczNorm 2 (fun ω ↦ ⟪X ω, u⟫_ℝ) μ ≤ K * Real.sqrt (∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ)) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsSubgaussianCovVec`. -/
theorem isSubgaussianCovVec_iff [Fintype ι] {X : Ω → EuclideanSpace ℝ ι} {μ : Measure Ω} {K : ℝ} :
    IsSubgaussianCovVec X μ K ↔
      0 < K ∧ MemLp X 2 μ ∧ ∫ ω, X ω ∂μ = 0 ∧
        ∀ u : EuclideanSpace ℝ ι,
          MemOrliczPsi 2 (fun ω ↦ ⟪X ω, u⟫_ℝ) μ ∧
            psiOrliczNorm 2 (fun ω ↦ ⟪X ω, u⟫_ℝ) μ ≤ K * Real.sqrt (∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ) :=
  Iff.rfl

private lemma memLp_coord_local [Fintype ι] {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 μ) (j : ι) : MemLp (fun ω ↦ X ω j) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hX

private lemma integral_coord_eq_zero [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) (j : ι) :
    ∫ ω, X ω j ∂μ = 0 := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hX.integrable one_le_two)
  simpa only [Function.comp_def, EuclideanSpace.coe_proj, hmean, map_zero] using h

private lemma memLp_inner_local [Fintype ι] {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 μ) (u : EuclideanSpace ℝ ι) : MemLp (fun ω ↦ ⟪X ω, u⟫_ℝ) 2 μ := by
  have h := (innerSL ℝ u).comp_memLp' hX
  simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h

private lemma norm_sq_eq_sum_coord_sq [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ j : ι, x j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma inner_single_one_eq [Fintype ι] [DecidableEq ι] (x : EuclideanSpace ℝ ι) (j : ι) :
    ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x j := by
  simp [EuclideanSpace.inner_single_right]

/-- For a centered square-integrable vector `X` on a probability space, the `(j, k)` entry of
`TauCeti.covMatrix (μ.map X)` equals `∫ ω, X ω j * X ω k ∂μ`. -/
theorem covMatrix_map_apply_eq_integral_mul [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) (j k : ι) :
    TauCeti.covMatrix (μ.map X) j k = ∫ ω, X ω j * X ω k ∂μ := by
  rw [TauCeti.covMatrix_apply]
  have hmap := covariance_map
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable
    hX.aestronglyMeasurable.aemeasurable
  simp only [Function.comp_def, EuclideanSpace.coe_proj] at hmap
  rw [hmap, covariance_eq_sub (memLp_coord_local hX j) (memLp_coord_local hX k),
    integral_coord_eq_zero hX hmean j, integral_coord_eq_zero hX hmean k, mul_zero, sub_zero]
  rfl

private lemma integral_coord_sq_eq_covMatrix_diag [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (j : ι) :
    ∫ ω, (X ω j) ^ 2 ∂μ = TauCeti.covMatrix (μ.map X) j j := by
  rw [covMatrix_map_apply_eq_integral_mul hX hmean j j]
  simp_rw [sq]

private lemma covMatrix_diag_nonneg [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) (j : ι) :
    0 ≤ TauCeti.covMatrix (μ.map X) j j := by
  rw [← integral_coord_sq_eq_covMatrix_diag hX hmean j]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For a centered square-integrable vector `X` on a probability space,
`∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ = ⟪u, (TauCeti.covMatrix (μ.map X)).toEuclideanLin u⟫_ℝ`. -/
theorem integral_inner_sq_eq_quadForm_covMatrix [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (u : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ = ⟪u, (TauCeti.covMatrix (μ.map X)).toEuclideanLin u⟫_ℝ := by
  have hpt : ∀ ω, ⟪X ω, u⟫_ℝ ^ 2 = ∑ j : ι, ∑ k : ι, u j * u k * (X ω j * X ω k) := fun ω ↦ by
    rw [sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ j k : ι, Integrable (fun ω ↦ u j * u k * (X ω j * X ω k)) μ := fun j k ↦
    ((memLp_coord_local hX j).integrable_mul (memLp_coord_local hX k)).const_mul _
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ hint j k]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint j k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, covMatrix_map_apply_eq_integral_mul hX hmean j k]
  ring

/-- For a centered square-integrable vector `X` on a probability space,
`∫ ω, ‖X ω‖ ^ 2 ∂μ = (TauCeti.covMatrix (μ.map X)).trace`. -/
theorem integral_norm_sq_eq_trace_covMatrix [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = (TauCeti.covMatrix (μ.map X)).trace := by
  have hpt : ∀ ω, ‖X ω‖ ^ 2 = ∑ j : ι, X ω j * X ω j := fun ω ↦ by
    rw [norm_sq_eq_sum_coord_sq]
    exact Finset.sum_congr rfl fun j _ ↦ sq (X ω j)
  have hint : ∀ j : ι, Integrable (fun ω ↦ X ω j * X ω j) μ := fun j ↦
    (memLp_coord_local hX j).integrable_mul (memLp_coord_local hX j)
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j, Matrix.trace]
  exact Finset.sum_congr rfl fun j _ ↦ (covMatrix_map_apply_eq_integral_mul hX hmean j j).symm

private lemma trace_covMatrix_nonneg [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    0 ≤ (TauCeti.covMatrix (μ.map X)).trace := by
  rw [← integral_norm_sq_eq_trace_covMatrix hX hmean]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For `X` satisfying `IsSubgaussianCovVec X μ K`, the directional $\psi_2$-norm of every unit
direction is bounded by `K * √‖Σ‖`, so `vecPsiOrliczNorm 2 X μ ≤ K * √‖Σ‖`. -/
theorem IsSubgaussianCovVec.vecPsiOrliczNorm_two_le [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) :
    vecPsiOrliczNorm 2 X μ ≤ K * Real.sqrt ‖TauCeti.covMatrix (μ.map X)‖ := by
  rw [vecPsiOrliczNorm_def]
  refine Real.sSup_le (fun r ⟨u, hu, hr⟩ ↦ ?_) (mul_nonneg hX.1.le (Real.sqrt_nonneg _))
  rw [hr]
  have h1 := (hX.2.2.2 u).2
  rw [integral_inner_sq_eq_quadForm_covMatrix hX.2.1 hX.2.2.1 u] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hX.1.le)
  have hcs := real_inner_le_norm u ((TauCeti.covMatrix (μ.map X)).toEuclideanLin u)
  have hop := (TauCeti.covMatrix (μ.map X)).l2_opNorm_mulVec u
  rw [hu, one_mul] at hcs
  rw [hu, mul_one] at hop
  exact hcs.trans hop

/-- Coordinate-wise `ψ_2` bound for a covariance-adaptive sub-Gaussian vector:
`psiOrliczNorm 2 (fun ω ↦ X ω j) μ ≤ K * √(Σ j j)`. -/
theorem IsSubgaussianCovVec.psiOrliczNorm_two_coord_le [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) (j : ι) :
    psiOrliczNorm 2 (fun ω ↦ X ω j) μ ≤ K * Real.sqrt (TauCeti.covMatrix (μ.map X) j j) := by
  classical
  have hbound := (hX.2.2.2 (EuclideanSpace.single j (1 : ℝ))).2
  simp_rw [inner_single_one_eq] at hbound
  rwa [integral_coord_sq_eq_covMatrix_diag hX.2.1 hX.2.2.1 j] at hbound

private lemma IsSubgaussianCovVec.memOrliczPsi_two_coord [Fintype ι]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) (j : ι) :
    MemOrliczPsi 2 (fun ω ↦ X ω j) μ := by
  classical
  simpa only [inner_single_one_eq] using (hX.2.2.2 (EuclideanSpace.single j (1 : ℝ))).1

/-- Squared Euclidean norm membership in `L^{ψ_1}(μ)` for a covariance-adaptive sub-Gaussian
vector. -/
theorem IsSubgaussianCovVec.memOrliczPsi_one_norm_sq [Fintype ι]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) :
    MemOrliczPsi 1 (fun ω ↦ ‖X ω‖ ^ 2) μ := by
  simp_rw [norm_sq_eq_sum_coord_sq]
  exact memOrliczPsi_one_sum Finset.univ
    (fun j _ ↦ (continuous_pow 2).comp_aestronglyMeasurable
      (memLp_coord_local hX.2.1 j).aestronglyMeasurable)
    (fun j _ ↦ (memOrliczPsi_one_sq_iff_memOrliczPsi_two _ μ).mpr (hX.memOrliczPsi_two_coord j))

/-- Squared Euclidean norm `ψ_1` bound in terms of the covariance trace:
`psiOrliczNorm 1 (fun ω ↦ ‖X ω‖ ^ 2) μ ≤ K ^ 2 * (TauCeti.covMatrix (μ.map X)).trace`. -/
theorem IsSubgaussianCovVec.psiOrliczNorm_one_norm_sq_le [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) :
    psiOrliczNorm 1 (fun ω ↦ ‖X ω‖ ^ 2) μ ≤ K ^ 2 * (TauCeti.covMatrix (μ.map X)).trace := by
  simp_rw [norm_sq_eq_sum_coord_sq]
  have hsum := psiOrliczNorm_one_sum_le Finset.univ (X := fun j ω ↦ (X ω j) ^ 2) (μ := μ)
    (fun j _ ↦ (continuous_pow 2).comp_aestronglyMeasurable
      (memLp_coord_local hX.2.1 j).aestronglyMeasurable)
    (fun j _ ↦ (memOrliczPsi_one_sq_iff_memOrliczPsi_two _ μ).mpr (hX.memOrliczPsi_two_coord j))
  refine hsum.trans ?_
  rw [Matrix.trace, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [psiOrliczNorm_one_sq_eq_sq_psiOrliczNorm_two, Matrix.diag_apply]
  have hnn := covMatrix_diag_nonneg hX.2.1 hX.2.2.1 j
  have hsq : (psiOrliczNorm 2 (fun ω ↦ X ω j) μ) ^ 2 ≤
      (K * Real.sqrt (TauCeti.covMatrix (μ.map X) j j)) ^ 2 :=
    pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 _ μ) (hX.psiOrliczNorm_two_coord_le j) 2
  rwa [mul_pow, Real.sq_sqrt hnn] at hsq

/-- Intrinsic-dimension form of the squared Euclidean norm `ψ_1` bound:
`psiOrliczNorm 1 (fun ω ↦ ‖X ω‖ ^ 2) μ ≤ K ^ 2 * ‖Σ‖ * Σ.intrinsicDim`. -/
theorem IsSubgaussianCovVec.psiOrliczNorm_one_norm_sq_le_intrinsicDim [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) :
    psiOrliczNorm 1 (fun ω ↦ ‖X ω‖ ^ 2) μ ≤
      K ^ 2 * ‖TauCeti.covMatrix (μ.map X)‖ * (TauCeti.covMatrix (μ.map X)).intrinsicDim := by
  set S : Matrix ι ι ℝ := TauCeti.covMatrix (μ.map X)
  have htrace : S.trace = ‖S‖ * S.intrinsicDim := by
    by_cases h0 : S = 0
    · simp [h0]
    · rw [Matrix.intrinsicDim_def, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
  rw [mul_assoc, ← htrace]
  exact hX.psiOrliczNorm_one_norm_sq_le

/-- Euclidean norm membership in `L^{ψ_2}(μ)` for a covariance-adaptive sub-Gaussian vector. -/
theorem IsSubgaussianCovVec.memOrliczPsi_two_norm [Fintype ι]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) :
    MemOrliczPsi 2 (fun ω ↦ ‖X ω‖) μ :=
  (memOrliczPsi_one_sq_iff_memOrliczPsi_two (fun ω ↦ ‖X ω‖) μ).mp hX.memOrliczPsi_one_norm_sq

/-- Euclidean norm `ψ_2` bound in terms of the covariance trace:
`psiOrliczNorm 2 (fun ω ↦ ‖X ω‖) μ ≤ K * √((TauCeti.covMatrix (μ.map X)).trace)`. -/
theorem IsSubgaussianCovVec.psiOrliczNorm_two_norm_le [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) :
    psiOrliczNorm 2 (fun ω ↦ ‖X ω‖) μ ≤ K * Real.sqrt (TauCeti.covMatrix (μ.map X)).trace := by
  have htr := trace_covMatrix_nonneg hX.2.1 hX.2.2.1
  have hsq : (psiOrliczNorm 2 (fun ω ↦ ‖X ω‖) μ) ^ 2 ≤
      (K * Real.sqrt (TauCeti.covMatrix (μ.map X)).trace) ^ 2 := by
    rw [← psiOrliczNorm_one_sq_eq_sq_psiOrliczNorm_two, mul_pow, Real.sq_sqrt htr]
    exact hX.psiOrliczNorm_one_norm_sq_le
  exact le_of_sq_le_sq hsq (mul_nonneg hX.1.le (Real.sqrt_nonneg _))

/-- Directional fourth-moment bound for a covariance-adaptive sub-Gaussian vector:
`∫ ω, ⟪X ω, u⟫_ℝ ^ 4 ∂μ ≤ 2 * K ^ 4 * (∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ) ^ 2`. -/
theorem IsSubgaussianCovVec.integral_inner_pow_four_le [Fintype ι] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {K : ℝ} (hX : IsSubgaussianCovVec X μ K)
    (u : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪X ω, u⟫_ℝ ^ 4 ∂μ ≤ 2 * K ^ 4 * (∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ) ^ 2 := by
  have h4 := integral_pow_four_le_of_memOrliczPsi_two
    (memLp_inner_local hX.2.1 u).aestronglyMeasurable (hX.2.2.2 u).1
  have hnn : 0 ≤ ∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hpow : (psiOrliczNorm 2 (fun ω ↦ ⟪X ω, u⟫_ℝ) μ) ^ 4 ≤
      (K * Real.sqrt (∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ)) ^ 4 :=
    pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 _ μ) (hX.2.2.2 u).2 4
  have hrhs : (K * Real.sqrt (∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ)) ^ 4 =
      K ^ 4 * (∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ) ^ 2 := by
    rw [mul_pow, show (Real.sqrt (∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ)) ^ 4 =
      ((Real.sqrt (∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂μ)) ^ 2) ^ 2 by ring, Real.sq_sqrt hnn]
  rw [hrhs] at hpow
  linarith

/-- Coordinate fourth-moment bound for a covariance-adaptive sub-Gaussian vector:
`∫ ω, (X ω j) ^ 4 ∂μ ≤ 2 * K ^ 4 * (Σ j j) ^ 2`. -/
theorem IsSubgaussianCovVec.integral_coord_pow_four_le [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) (j : ι) :
    ∫ ω, (X ω j) ^ 4 ∂μ ≤ 2 * K ^ 4 * (TauCeti.covMatrix (μ.map X) j j) ^ 2 := by
  classical
  have h := hX.integral_inner_pow_four_le (EuclideanSpace.single j (1 : ℝ))
  simp_rw [inner_single_one_eq] at h
  rwa [integral_coord_sq_eq_covMatrix_diag hX.2.1 hX.2.2.1 j] at h

/-- Cross-coordinate fourth-moment bound for a covariance-adaptive sub-Gaussian vector:
`∫ ω, (X ω j) ^ 2 * (X ω k) ^ 2 ∂μ ≤ 2 * K ^ 4 * Σ j j * Σ k k`. -/
theorem IsSubgaussianCovVec.integral_coord_sq_mul_sq_le [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) (j k : ι) :
    ∫ ω, (X ω j) ^ 2 * (X ω k) ^ 2 ∂μ ≤
      2 * K ^ 4 * TauCeti.covMatrix (μ.map X) j j * TauCeti.covMatrix (μ.map X) k k := by
  have hjm : AEStronglyMeasurable (fun ω ↦ X ω j) μ :=
    (memLp_coord_local hX.2.1 j).aestronglyMeasurable
  have hkm : AEStronglyMeasurable (fun ω ↦ X ω k) μ :=
    (memLp_coord_local hX.2.1 k).aestronglyMeasurable
  have hprod_mem : MemOrliczPsi 1 (fun ω ↦ X ω j * X ω k) μ :=
    memOrliczPsi_one_mul_of_memOrliczPsi_two hjm hkm (hX.memOrliczPsi_two_coord j)
      (hX.memOrliczPsi_two_coord k)
  have hsq := integral_sq_le_of_memOrliczPsi_one (W := fun ω ↦ X ω j * X ω k)
    (hjm.mul hkm) hprod_mem
  have hprod_le := psiOrliczNorm_one_mul_le_mul_psiOrliczNorm_two hjm hkm
    (hX.memOrliczPsi_two_coord j) (hX.memOrliczPsi_two_coord k)
  have hnnj := covMatrix_diag_nonneg hX.2.1 hX.2.2.1 j
  have hnnk := covMatrix_diag_nonneg hX.2.1 hX.2.2.1 k
  have hle_prod : psiOrliczNorm 1 (fun ω ↦ X ω j * X ω k) μ ≤
      K ^ 2 * Real.sqrt (TauCeti.covMatrix (μ.map X) j j) *
        Real.sqrt (TauCeti.covMatrix (μ.map X) k k) :=
    hprod_le.trans <| (mul_le_mul (hX.psiOrliczNorm_two_coord_le j)
      (hX.psiOrliczNorm_two_coord_le k) (psiOrliczNorm_nonneg 2 _ μ)
      (mul_nonneg hX.1.le (Real.sqrt_nonneg _))).trans_eq (by ring)
  have hsq_le : (psiOrliczNorm 1 (fun ω ↦ X ω j * X ω k) μ) ^ 2 ≤
      K ^ 4 * TauCeti.covMatrix (μ.map X) j j * TauCeti.covMatrix (μ.map X) k k :=
    (pow_le_pow_left₀ (psiOrliczNorm_nonneg 1 _ μ) hle_prod 2).trans_eq (by
      calc (K ^ 2 * Real.sqrt (TauCeti.covMatrix (μ.map X) j j) *
              Real.sqrt (TauCeti.covMatrix (μ.map X) k k)) ^ 2
          = K ^ 4 * (Real.sqrt (TauCeti.covMatrix (μ.map X) j j)) ^ 2 *
              (Real.sqrt (TauCeti.covMatrix (μ.map X) k k)) ^ 2 := by ring
        _ = K ^ 4 * TauCeti.covMatrix (μ.map X) j j * TauCeti.covMatrix (μ.map X) k k := by
            rw [Real.sq_sqrt hnnj, Real.sq_sqrt hnnk])
  have hpow : (fun ω ↦ (X ω j * X ω k) ^ 2) = fun ω ↦ (X ω j) ^ 2 * (X ω k) ^ 2 :=
    funext fun ω ↦ mul_pow (X ω j) (X ω k) 2
  rw [hpow] at hsq
  nlinarith

/-- Euclidean-norm fourth-moment bound for a covariance-adaptive sub-Gaussian vector:
`∫ ω, ‖X ω‖ ^ 4 ∂μ ≤ 2 * K ^ 4 * (TauCeti.covMatrix (μ.map X)).trace ^ 2`. -/
theorem IsSubgaussianCovVec.integral_norm_pow_four_le [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) :
    ∫ ω, ‖X ω‖ ^ 4 ∂μ ≤ 2 * K ^ 4 * (TauCeti.covMatrix (μ.map X)).trace ^ 2 := by
  have h4 := integral_pow_four_le_of_memOrliczPsi_two
    hX.2.1.aestronglyMeasurable.norm hX.memOrliczPsi_two_norm
  have htr := trace_covMatrix_nonneg hX.2.1 hX.2.2.1
  have hpow : (psiOrliczNorm 2 (fun ω ↦ ‖X ω‖) μ) ^ 4 ≤
      (K * Real.sqrt (TauCeti.covMatrix (μ.map X)).trace) ^ 4 :=
    pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 _ μ) hX.psiOrliczNorm_two_norm_le 4
  have hrhs : (K * Real.sqrt (TauCeti.covMatrix (μ.map X)).trace) ^ 4 =
      K ^ 4 * (TauCeti.covMatrix (μ.map X)).trace ^ 2 := by
    rw [mul_pow, show (Real.sqrt (TauCeti.covMatrix (μ.map X)).trace) ^ 4 =
      ((Real.sqrt (TauCeti.covMatrix (μ.map X)).trace) ^ 2) ^ 2 by ring, Real.sq_sqrt htr]
  rw [hrhs] at hpow
  linarith

end SubgaussianCovVec

/-! ### Section 3: Nontrivial positive (scaled Rademacher) and negative (Pareto) witnesses -/

section Witnesses

/-- Scaled two-dimensional random vector `(ω₁, ω₂) ↦ (σ₀ ω₁, σ₁ ω₂)` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def scaledRademacherVec (σ : Fin 2 → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![σ 0 * p.1, σ 1 * p.2]

/-- Definitional expansion of `ProbabilityTheory.scaledRademacherVec`. -/
lemma scaledRademacherVec_def (σ : Fin 2 → ℝ) (p : ℝ × ℝ) :
    scaledRademacherVec σ p = WithLp.toLp 2 ![σ 0 * p.1, σ 1 * p.2] := rfl

/-- Coordinate evaluation of `ProbabilityTheory.scaledRademacherVec`. -/
@[simp, grind =]
lemma scaledRademacherVec_apply (σ : Fin 2 → ℝ) (p : ℝ × ℝ) (i : Fin 2) :
    scaledRademacherVec σ p i = ![σ 0 * p.1, σ 1 * p.2] i := rfl

private lemma continuous_scaledRademacherVec (σ : Fin 2 → ℝ) :
    Continuous (scaledRademacherVec σ) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.mul continuous_fst
  · exact continuous_const.mul continuous_snd

private lemma ae_rademacherProd_pm_one :
    ∀ᵐ p : ℝ × ℝ ∂(TauCeti.Probability.rademacherMeasure.prod
        TauCeti.Probability.rademacherMeasure),
      (p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1) := by
  set ν := TauCeti.Probability.rademacherMeasure
  have h1 : ∀ᵐ x ∂ν, x = 1 ∨ x = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (Measure.map_id)
  have hmeas : MeasurableSet {p : ℝ × ℝ | (p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1)} := by
    rw [show {p : ℝ × ℝ | (p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1)} =
        ({(1 : ℝ), -1} : Set ℝ) ×ˢ ({(1 : ℝ), -1} : Set ℝ) by ext p; simp]
    exact ((measurableSet_singleton _).union (measurableSet_singleton _)).prod
      ((measurableSet_singleton _).union (measurableSet_singleton _))
  exact (Measure.ae_prod_iff_ae_ae hmeas).mpr <| h1.mono fun _ hx ↦ h1.mono fun _ hy ↦ ⟨hx, hy⟩

private lemma integral_rademacherProd_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ × ℝ → E} (hf : Continuous f) :
    ∫ p, f p ∂(TauCeti.Probability.rademacherMeasure.prod
        TauCeti.Probability.rademacherMeasure) =
      (1 / 4 : ℝ) • f (-1, -1) + (1 / 4 : ℝ) • f (-1, 1) +
        (1 / 4 : ℝ) • f (1, -1) + (1 / 4 : ℝ) • f (1, 1) := by
  set ν := TauCeti.Probability.rademacherMeasure
  have hbdd : ∀ᵐ p ∂(ν.prod ν),
      ‖f p‖ ≤ max (max ‖f (-1, -1)‖ ‖f (-1, 1)‖) (max ‖f (1, -1)‖ ‖f (1, 1)‖) := by
    filter_upwards [ae_rademacherProd_pm_one] with p hp
    rcases p with ⟨x, y⟩
    dsimp only at hp
    rcases hp with ⟨rfl | rfl, rfl | rfl⟩
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hint : Integrable f (ν.prod ν) := Integrable.of_bound hf.aestronglyMeasurable _ hbdd
  rw [integral_prod f hint]
  simp only [ν, TauCeti.Probability.integral_rademacherMeasure, smul_add, smul_smul]
  norm_num; abel

private lemma lintegral_rademacherProd (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂(TauCeti.Probability.rademacherMeasure.prod
        TauCeti.Probability.rademacherMeasure) =
      (1 / 4 : ℝ≥0∞) * f (-1, -1) + (1 / 4 : ℝ≥0∞) * f (-1, 1) +
        (1 / 4 : ℝ≥0∞) * f (1, -1) + (1 / 4 : ℝ≥0∞) * f (1, 1) := by
  set ν := TauCeti.Probability.rademacherMeasure
  rw [lintegral_prod f hf.aemeasurable]
  have hrad : ∀ g : ℝ → ℝ≥0∞, ∫⁻ x, g x ∂ν = (1 / 2 : ℝ≥0∞) * g (-1) + (1 / 2 : ℝ≥0∞) * g 1 := by
    intro g
    rw [show ν = (1 / 2 : ℝ≥0) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac 1 from
      TauCeti.Probability.rademacherMeasure_eq]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_div two_ne_zero, ENNReal.coe_one,
      ENNReal.coe_ofNat]
  simp_rw [hrad]
  have h14 : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) := by
    rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  simp only [mul_add, ← mul_assoc, h14, add_assoc]

private lemma rademacherProd_orlicz_mod_le_one {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {c : ℝ≥0} (hpt : ∀ a b : ℝ, (a = -1 ∨ a = 1) → (b = -1 ∨ b = 1) →
      ENNReal.ofReal (psiOrlicz 2 (|f (a, b)| / (c : ℝ))) ≤ 1) :
    ∫⁻ p, ENNReal.ofReal (psiOrlicz 2 (|f p| / (c : ℝ)))
      ∂(TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) ≤ 1 := by
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (psiOrlicz 2 (|f p| / (c : ℝ))) := by
    simp_rw [psiOrlicz_def, Real.rpow_two]
    fun_prop
  rw [lintegral_rademacherProd _ hm]
  have hsum_le : (1 / 4 : ℝ≥0∞) * 1 + (1 / 4 : ℝ≥0∞) * 1 +
      (1 / 4 : ℝ≥0∞) * 1 + (1 / 4 : ℝ≥0∞) * 1 = 1 := by
    simp only [mul_one]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hpt (-1) (-1) (Or.inl rfl) (Or.inl rfl)) zero_le)
    (mul_le_mul_of_nonneg_left (hpt (-1) 1 (Or.inl rfl) (Or.inr rfl)) zero_le))
    (mul_le_mul_of_nonneg_left (hpt 1 (-1) (Or.inr rfl) (Or.inl rfl)) zero_le))
    (mul_le_mul_of_nonneg_left (hpt 1 1 (Or.inr rfl) (Or.inr rfl)) zero_le)).trans_eq hsum_le

/-- **Positive nontrivial witness for `IsSubgaussianCovVec`**: on `ℝ × ℝ` with the independent
Rademacher product measure, `scaledRademacherVec ![1, 2]` satisfies
`IsSubgaussianCovVec X μ (Real.sqrt (2 / Real.log 2))` with positive-definite diagonal covariance
`Matrix.diagonal ![1, 4]`, trace `5`, and `intrinsicDim = 5 / 4`. -/
theorem exists_nontrivial_isSubgaussianCovVec_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → EuclideanSpace ℝ (Fin 2)) (K : ℝ),
      IsSubgaussianCovVec X μ K ∧
        TauCeti.covMatrix (μ.map X) = Matrix.diagonal ![(1 : ℝ), 4] ∧
        (TauCeti.covMatrix (μ.map X)).PosDef ∧
        (TauCeti.covMatrix (μ.map X)).trace = 5 ∧
        (TauCeti.covMatrix (μ.map X)).intrinsicDim = 5 / 4 := by
  -- Step 1: Set up the scaled independent Rademacher vector and verify `L^2` and zero mean.
  set ν := TauCeti.Probability.rademacherMeasure
  set μ : Measure (ℝ × ℝ) := ν.prod ν
  set σ : Fin 2 → ℝ := ![1, 2]
  set X : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := scaledRademacherVec σ
  set K : ℝ := Real.sqrt (2 / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hKpos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hXcont : Continuous X := continuous_scaledRademacherVec σ
  have hXmem : MemLp X 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hXcont.aestronglyMeasurable]
    have hbdd : ∀ᵐ p ∂μ, ‖‖X p‖ ^ 2‖ ≤ (5 : ℝ) := by
      filter_upwards [ae_rademacherProd_pm_one] with p hp
      have hnorm : ‖X p‖ ^ 2 = (1 * p.1) ^ 2 + (2 * p.2) ^ 2 := by
        rw [norm_sq_eq_sum_coord_sq, Fin.sum_univ_two]
        simp only [X, σ, scaledRademacherVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      rw [Real.norm_of_nonneg (sq_nonneg _), hnorm]
      rcases hp with ⟨h1 | h1, h2 | h2⟩ <;> rw [h1, h2] <;> norm_num
    exact Integrable.of_bound (hXcont.norm.pow 2).aestronglyMeasurable 5 hbdd
  have hXmean : ∫ p, X p ∂μ = 0 := by
    rw [integral_rademacherProd_of_continuous hXcont]
    ext i; fin_cases i <;> simp [X, σ]
  -- Step 2: Verify the directional `ψ_2` covariance-adaptive sub-Gaussian inequality.
  have hinner_eval : ∀ (u : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ),
      ⟪X p, u⟫_ℝ = u 0 * p.1 + 2 * u 1 * p.2 := fun u p ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [X, σ]; ring
  have hinner_sq : ∀ u : EuclideanSpace ℝ (Fin 2),
      ∫ p, ⟪X p, u⟫_ℝ ^ 2 ∂μ = (u 0) ^ 2 + 4 * (u 1) ^ 2 := fun u ↦ by
    simp_rw [hinner_eval]
    have hcont : Continuous fun p : ℝ × ℝ ↦ (u 0 * p.1 + 2 * u 1 * p.2) ^ 2 := by fun_prop
    rw [integral_rademacherProd_of_continuous hcont]
    simp only [smul_eq_mul]; ring
  have hsubg : IsSubgaussianCovVec X μ K := by
    refine ⟨hKpos, hXmem, hXmean, fun u ↦ ?_⟩
    set s : ℝ := Real.sqrt ((u 0) ^ 2 + 4 * (u 1) ^ 2)
    have hsqrt_eq : Real.sqrt (∫ p, ⟪X p, u⟫_ℝ ^ 2 ∂μ) = s := by
      rw [hinner_sq u]
    rcases eq_or_lt_of_le (Real.sqrt_nonneg ((u 0) ^ 2 + 4 * (u 1) ^ 2)) with hs0 | hs_pos
    · have hu0 : u 0 = 0 ∧ u 1 = 0 := by
        have hsum0 : (u 0) ^ 2 + 4 * (u 1) ^ 2 = 0 := by
          have := congrArg (· ^ 2) hs0.symm
          rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
        exact ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)],
          by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]⟩
      have hzero_fn : (fun p ↦ ⟪X p, u⟫_ℝ) = 0 := funext fun p ↦ by
        rw [hinner_eval, hu0.1, hu0.2]; simp
      have hs_zero : s = 0 := hs0.symm
      rw [hzero_fn, hsqrt_eq, hs_zero, mul_zero]
      exact ⟨by rw [memOrliczPsi_iff, eOrliczPsiNorm_zero two_pos]; exact ENNReal.zero_ne_top,
        by rw [psiOrliczNorm_zero two_pos]⟩
    · set c : ℝ := K * s; have hc_pos : 0 < c := mul_pos hKpos hs_pos
      have hc_sq : c ^ 2 = (2 / Real.log 2) * ((u 0) ^ 2 + 4 * (u 1) ^ 2) := by
        dsimp only [c, K, s]
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hle1 : ∀ a b : ℝ, (a = -1 ∨ a = 1) → (b = -1 ∨ b = 1) →
          ENNReal.ofReal (psiOrlicz 2 (|⟪X (a, b), u⟫_ℝ| / c)) ≤ 1 := fun a b ha hb ↦ by
        have hmax : (|u 0 * a + 2 * u 1 * b| / c) ^ 2 ≤ Real.log 2 := by
          rw [div_pow, sq_abs, div_le_iff₀ (sq_pos_of_pos hc_pos), hc_sq,
            show Real.log 2 * (2 / Real.log 2 * ((u 0) ^ 2 + 4 * (u 1) ^ 2)) =
              2 * ((u 0) ^ 2 + 4 * (u 1) ^ 2) by field_simp [hlog2.ne']]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            nlinarith [sq_nonneg (u 0 - 2 * u 1), sq_nonneg (u 0 + 2 * u 1)]
        rw [← ENNReal.ofReal_one, hinner_eval, psiOrlicz_def, Real.rpow_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp := (Real.exp_le_exp.mpr hmax).trans_eq (Real.exp_log two_pos); linarith
      set cNN : ℝ≥0 := ⟨c, hc_pos.le⟩
      have hcont_inner : Continuous fun p : ℝ × ℝ ↦ ⟪X p, u⟫_ℝ := by
        simp_rw [hinner_eval]; fun_prop
      have hmod := rademacherProd_orlicz_mod_le_one hcont_inner (c := cNN) hle1
      have he_le : eOrliczPsiNorm 2 (fun p ↦ ⟪X p, u⟫_ℝ) μ ≤ (cNN : ℝ≥0∞) :=
        iInf₂_le_of_le cNN (NNReal.coe_pos.mp hc_pos) (iInf_le _ hmod)
      refine ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top he_le, ?_⟩
      rw [hsqrt_eq, psiOrliczNorm_def]
      exact (ENNReal.toReal_mono ENNReal.coe_ne_top he_le).trans_eq rfl
  -- Step 3: Compute `Σ = diag(1, 4)`, positive definiteness, trace, and intrinsic dimension.
  have hcov : TauCeti.covMatrix (μ.map X) = Matrix.diagonal ![(1 : ℝ), 4] := by
    ext j k
    have hcont : Continuous fun p : ℝ × ℝ ↦ X p j * X p k :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hXcont).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hXcont)
    rw [covMatrix_map_apply_eq_integral_mul hXmem hXmean j k,
      integral_rademacherProd_of_continuous hcont]
    fin_cases j <;> fin_cases k <;> simp [X, σ, Matrix.diagonal] <;> norm_num
  have hposdef : (TauCeti.covMatrix (μ.map X)).PosDef := by
    rw [hcov, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have htr : (TauCeti.covMatrix (μ.map X)).trace = 5 := by
    rw [hcov, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hid : (TauCeti.covMatrix (μ.map X)).intrinsicDim = 5 / 4 := by
    rw [Matrix.intrinsicDim_def, htr, hcov, Matrix.l2_opNorm_diagonal]
    have hnorm : ‖(![(1 : ℝ), 4] : Fin 2 → ℝ)‖ = 4 :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> norm_num)
        (by simpa using norm_le_pi_norm (![(1 : ℝ), 4] : Fin 2 → ℝ) (1 : Fin 2))
    rw [hnorm]
  exact ⟨ℝ × ℝ, inferInstance, μ, inferInstance, X, K, hsubg, hcov, hposdef, htr, hid⟩

/-- **Negative nontrivial witness refuting `IsSubgaussianCovVec`**: embedding a centered
$\mathrm{Pareto}(1, 3)$ variable into the first coordinate of `EuclideanSpace ℝ (Fin 2)` yields a
zero-mean square-integrable vector (`MemLp X 2 μ`) that fails `IsSubgaussianCovVec X μ K` for every
`K : ℝ` because its first coordinate fails `MemOrliczPsi 2`. -/
theorem exists_nontrivial_not_isSubgaussianCovVec_pareto_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → EuclideanSpace ℝ (Fin 2)),
      MemLp X 2 μ ∧ ∫ ω, X ω ∂μ = 0 ∧ ∀ K : ℝ, ¬ IsSubgaussianCovVec X μ K := by
  -- Step 1: Embed a centered `Pareto(1, 3)` random variable into `EuclideanSpace ℝ (Fin 2)`.
  set μ : Measure ℝ := paretoMeasure 1 3
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  set m : ℝ := 3 / 2
  have hm : ∫ x : ℝ, x ∂μ = m := by
    rw [TauCeti.Probability.integral_id_paretoMeasure zero_lt_one (by norm_num)]; norm_num [m]
  set X : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x - m, 0]
  -- Step 2: Establish `MemLp X 2 μ` and `∫ x, X x ∂μ = 0`.
  have hXcont : Continuous X := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; · exact continuous_id.sub continuous_const
                              · exact continuous_const)
  have hsub_mem : MemLp (fun x : ℝ ↦ x - m) 2 μ :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr <| by
      simpa [id_eq] using (TauCeti.Probability.integrable_sq_paretoMeasure_iff zero_lt_one
        (by norm_num)).mpr (by norm_num)).sub (memLp_const m)
  have hXmem : MemLp X 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hXcont.aestronglyMeasurable,
      show (fun x ↦ ‖X x‖ ^ 2) = fun x ↦ (x - m) ^ 2 from funext fun x ↦ by
        rw [norm_sq_eq_sum_coord_sq, Fin.sum_univ_two]; simp [X]]
    exact (memLp_two_iff_integrable_sq hsub_mem.aestronglyMeasurable).mp hsub_mem
  have hXmean : ∫ x, X x ∂μ = 0 := by
    have hid_int : Integrable (fun x : ℝ ↦ x) μ :=
      (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one (by norm_num)).mpr
        (by norm_num)
    have hsub_int : ∫ x : ℝ, (x - m) ∂μ = 0 := by
      rw [integral_sub hid_int (integrable_const m), hm, integral_const, probReal_univ, one_smul,
        sub_self]
    ext i
    have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (hXmem.integrable one_le_two)
    change (∫ x, X x ∂μ) i = 0
    rw [show (∫ x, X x ∂μ) i = ∫ x, (X x) i ∂μ by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using hcoord.symm]
    fin_cases i
    · simpa [X] using hsub_int
    · simp [X]
  -- Step 3: Refute `IsSubgaussianCovVec X μ K` via the sharp `r = 3` Pareto moment threshold.
  refine ⟨ℝ, inferInstance, μ, hprob, X, hXmem, hXmean, fun K hsubg ↦ ?_⟩
  have hmem_sub : MemOrliczPsi 2 (fun x ↦ x - m) μ := by
    simpa only [show (fun x ↦ ⟪X x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ) = fun x ↦ x - m from
      funext fun x ↦ by simp [X, EuclideanSpace.inner_single_right]]
      using (hsubg.2.2.2 (EuclideanSpace.single 0 (1 : ℝ))).1
  have hL3 : MemLp (fun x : ℝ ↦ x - m) 3 μ := by
    simpa using hmem_sub.memLp two_pos hsub_mem.aestronglyMeasurable 3
  have hid3 : MemLp (id : ℝ → ℝ) 3 μ := by
    have hadd : MemLp (fun x : ℝ ↦ (x - m) + m) 3 μ := hL3.add (memLp_const m)
    rwa [show (fun x : ℝ ↦ (x - m) + m) = id from funext fun x ↦ sub_add_cancel x m] at hadd
  have hint3 : Integrable (fun x : ℝ ↦ x ^ (3 : ℝ)) μ :=
    (hid3.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr
      ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 3).mono fun x hx ↦ by
        dsimp only [id_eq]; rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; norm_num)
  exact lt_irrefl (3 : ℝ)
    ((TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one (by norm_num) 3).mp hint3)

end Witnesses

end ProbabilityTheory

end
