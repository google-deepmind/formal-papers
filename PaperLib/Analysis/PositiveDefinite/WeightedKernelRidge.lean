module

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Analysis.PositiveDefinite.MercerSequence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted Hilbert-Valued Kernel Ridge Regression and Mercer Spectral Complexity

This module extends `PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge` and
`PaperLib.Analysis.PositiveDefinite.MercerSequence` with:

1. **Nonnegative-weight Hilbert-valued Kernel Ridge Regression** (`RKHS`): weighted sample
   evaluation `RKHS.weightedSampleEvalOp`, weighted empirical KRR objective
   `RKHS.weightedKrrObjective` (Tikhonov reduction and global convexity), weighted empirical
   covariance `RKHS.weightedEmpiricalCovOp` and right-hand side `RKHS.weightedEmpiricalRHS`,
   boundedly invertible weighted resolvent `RKHS.weightedEmpiricalResolvent`, unique global
   minimizer `RKHS.weightedKrrEstimator`, norm optimality bound, and the convex two-ball
   localization principle `RKHS.mem_inter_balls_of_convexOn_boundary`.
2. **Critical dimension, regular eigenvalues, and Mercer kernel complexity** (`RKHS`):
   1-indexed critical dimension `RKHS.criticalDim`, regular eigenvalue sequences
   `RKHS.IsRegularEigenvalues`, Mercer kernel complexity `RKHS.kernelComplexity`, finite-rank and
   polynomial-decay bounds (for both kernel complexity and the spectral trace
   `∑' k, μ k / (μ k + δ ^ 2)`), antitonicity of `r ↦ √(kernelComplexity μ R r) / r`, and Mercer
   ellipsoid localization inequalities.
3. **Examples and counterexamples**: unequal sample weights strictly changing the KRR estimator on
   `EuclideanSpace ℝ (Fin 2)`, geometric and finite-rank regular sequences, sharpness of the
   finite-rank constant `(D - 1 : ℕ) ≤ c`, and a Mercer eigenvalue sequence failing
   `IsRegularEigenvalues` for every `c : ℝ`.

## Main declarations

* `RKHS.weightedSampleEvalOp`, `RKHS.weightedSampleEvalOp_def`, `RKHS.weightedSampleEvalOp_apply`,
  `RKHS.norm_weightedSampleEvalOp_sq`, `RKHS.weightedSampleEvalOp_ones_eq_sampleEvalOp`:
  weighted empirical sample evaluation operator.
* `RKHS.weightedKrrObjective`, `RKHS.weightedKrrObjective_def`,
  `RKHS.weightedKrrObjective_ones_eq_krrObjective`,
  `RKHS.weightedKrrObjective_eq_tikhonovFunctional`, `RKHS.convexOn_weightedKrrObjective`:
  weighted empirical KRR objective, Tikhonov reduction, and convexity.
* `RKHS.weightedEmpiricalCovOp`, `RKHS.weightedEmpiricalCovOp_def`,
  `RKHS.weightedEmpiricalCovOp_apply`, `RKHS.weightedEmpiricalRHS`,
  `RKHS.weightedEmpiricalRHS_def`, `RKHS.adjoint_weightedSampleEvalOp_apply`,
  `RKHS.weightedEmpiricalCovOp_eq_adjoint_comp`, `RKHS.isPositive_weightedEmpiricalCovOp`,
  `RKHS.isSelfAdjoint_weightedEmpiricalCovOp`, `RKHS.inner_weightedEmpiricalCovOp_nonneg`,
  `RKHS.weightedEmpiricalCovOp_ones_eq`, `RKHS.weightedEmpiricalRHS_ones_eq`:
  weighted empirical covariance operator and right-hand side.
* `RKHS.weightedEmpiricalResolvent`, `RKHS.weightedEmpiricalResolvent_def`,
  `RKHS.weightedEmpiricalResolvent_apply`, `RKHS.opNorm_weightedEmpiricalResolvent_symm_le`,
  `RKHS.weightedKrrEstimator`, `RKHS.weightedKrrEstimator_def`,
  `RKHS.weightedKrrEstimator_normal_eq`, `RKHS.eq_weightedKrrEstimator_of_normal_eq`,
  `RKHS.weightedKrrEstimator_eq_tikhonovMinimizer`, `RKHS.isLeast_weightedKrrObjective`,
  `RKHS.weightedKrrObjective_lt_of_ne_weightedKrrEstimator`,
  `RKHS.eq_weightedKrrEstimator_of_isMinOn`, `RKHS.weightedKrrEstimator_ones_eq_krrEstimator`,
  `RKHS.mul_norm_sq_weightedKrrEstimator_le`, `RKHS.mem_inter_balls_of_convexOn_boundary`:
  weighted KRR resolvent, unique global minimizer, norm bound, and convex two-ball localization.
* `RKHS.criticalDim`, `RKHS.criticalDim_def`, `RKHS.criticalDim_eq_dite`,
  `RKHS.criticalDim_eq_find_add_one`, `RKHS.criticalDim_eq_zero_of_not_exists`,
  `RKHS.one_le_criticalDim`, `RKHS.eigenvalue_criticalDim_sub_one_le`,
  `RKHS.lt_eigenvalue_of_lt_criticalDim_sub_one`, `RKHS.antitoneOn_criticalDim`,
  `RKHS.criticalDim_le_rank_add_one`, `RKHS.criticalDim_le_of_poly_decay`:
  critical dimension and its monotonicity, finite-rank, and polynomial-decay bounds.
* `RKHS.IsRegularEigenvalues`, `RKHS.isRegularEigenvalues_def`,
  `RKHS.IsRegularEigenvalues.isMercer`, `RKHS.IsRegularEigenvalues.const_pos`,
  `RKHS.IsRegularEigenvalues.tail_le`, `RKHS.isRegularEigenvalues_of_finiteRank`,
  `RKHS.summable_eigenvalue_div_add`, `RKHS.tsum_eigenvalue_div_add_le_of_regular`:
  regular eigenvalue sequences and spectral trace bounds.
* `RKHS.kernelComplexity`, `RKHS.kernelComplexity_def`, `RKHS.kernelComplexity_nonneg`,
  `RKHS.summable_min_sq_mul`, `RKHS.kernelComplexity_le_tsum_mul_sq`,
  `RKHS.kernelComplexity_le_of_regular`, `RKHS.kernelComplexity_le_of_finiteRank`,
  `RKHS.summable_of_poly_decay`, `RKHS.kernelComplexity_le_of_poly_decay`,
  `RKHS.antitoneOn_sqrt_kernelComplexity_div`,
  `RKHS.tsum_eigenvalue_div_add_le_kernelComplexity_div`, `RKHS.tsum_div_add_le_of_poly_decay`:
  Mercer kernel complexity and direct polynomial-decay effective-dimension trace bounds.
* `RKHS.tsum_sq_div_min_le_of_l2_and_mercer`,
  `RKHS.abs_tsum_mul_le_sqrt_ten_mul_kernelComplexity`:
  Mercer ellipsoid localization inequalities.
* `RKHS.exists_weightedKrrEstimator_ne_krrEstimator_finTwo`,
  `RKHS.isRegularEigenvalues_half_pow`, `RKHS.isRegularEigenvalues_finRank_one`,
  `RKHS.not_isRegularEigenvalues_finRank_two_half`, `RKHS.not_isRegularEigenvalues_harmonic`,
  `RKHS.exists_isMercerEigenvalueSeq_not_isRegularEigenvalues`:
  examples and counterexamples for weighted KRR and regular eigenvalue sequences.

## References

* Cong Ma, Reese Pathak, Martin J. Wainwright, *Optimally tackling covariate shift in RKHS-based
  nonparametric regression*, arXiv:2205.02986 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Topology
open scoped BigOperators InnerProductSpace

namespace RKHS

/-! ### Part A: Weighted Hilbert-Valued Kernel Ridge Regression -/

section WeightedKRRBasic

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X V]

/-- Weighted empirical evaluation operator `S_{w,x} : H →L[ℝ] PiLp 2 (fun _ : Fin n ↦ V)`
sending `f` to `i ↦ (√(w i) / √n) • f (x i)`. -/
def weightedSampleEvalOp {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X) :
    H →L[ℝ] PiLp 2 (fun _ : Fin n ↦ V) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦
      (Real.sqrt (w i) / Real.sqrt (n : ℝ)) • eval H (x i))

/-- Unfolding formula for `RKHS.weightedSampleEvalOp`. -/
theorem weightedSampleEvalOp_def {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X) :
    weightedSampleEvalOp H w x =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin n ↦
          (Real.sqrt (w i) / Real.sqrt (n : ℝ)) • eval H (x i)) := by rfl

variable {H} in
/-- Coordinate evaluation of `RKHS.weightedSampleEvalOp`. -/
@[simp, grind =]
theorem weightedSampleEvalOp_apply {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X) (f : H) (i : Fin n) :
    weightedSampleEvalOp H w x f i = (Real.sqrt (w i) / Real.sqrt (n : ℝ)) • f (x i) := by
  simp [weightedSampleEvalOp_def]

/-- Squared norm of `weightedSampleEvalOp H w x f` equals `(n : ℝ)⁻¹ * ∑ i, w i * ‖f (x i)‖ ^ 2`
when `∀ i, 0 ≤ w i`. -/
theorem norm_weightedSampleEvalOp_sq {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) (f : H) :
    ‖weightedSampleEvalOp H w x f‖ ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, w i * ‖f (x i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedSampleEvalOp_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_pow, div_pow,
    Real.sq_sqrt (hw i), Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-- Unit weights recover `RKHS.sampleEvalOp`. -/
theorem weightedSampleEvalOp_ones_eq_sampleEvalOp {n : ℕ} (x : Fin n → X) :
    weightedSampleEvalOp H (fun _ ↦ 1) x = sampleEvalOp H x := by
  ext f i; simp [one_div]

/-- Weighted empirical KRR objective
`J_{w,x,y,λ}(f) = n⁻¹ * ∑ i, w i * ‖f (x i) - y i‖ ^ 2 + lam * ‖f‖ ^ 2`. -/
def weightedKrrObjective {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X) (y : Fin n → V)
    (lam : ℝ) (f : H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, w i * ‖f (x i) - y i‖ ^ 2 + lam * ‖f‖ ^ 2

/-- Unfolding formula for `RKHS.weightedKrrObjective`. -/
theorem weightedKrrObjective_def {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X) (y : Fin n → V)
    (lam : ℝ) (f : H) :
    weightedKrrObjective H w x y lam f =
      (n : ℝ)⁻¹ * ∑ i : Fin n, w i * ‖f (x i) - y i‖ ^ 2 + lam * ‖f‖ ^ 2 := by rfl

/-- Unit weights recover `RKHS.krrObjective`. -/
theorem weightedKrrObjective_ones_eq_krrObjective {n : ℕ} (x : Fin n → X) (y : Fin n → V)
    (lam : ℝ) (f : H) :
    weightedKrrObjective H (fun _ ↦ 1) x y lam f = krrObjective H x y lam f := by
  simp [weightedKrrObjective_def, krrObjective_def]

/-- When `∀ i, 0 ≤ w i`, `weightedKrrObjective H w x y lam f` equals the Tikhonov functional of
`weightedSampleEvalOp H w x` at the `√(w i) / √n`-scaled target tuple with zero prior. -/
theorem weightedKrrObjective_eq_tikhonovFunctional {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) (y : Fin n → V) (lam : ℝ) (f : H) :
    weightedKrrObjective H w x y lam f =
      (weightedSampleEvalOp H w x).tikhonovFunctional
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
          (fun i : Fin n ↦ (Real.sqrt (w i) / Real.sqrt (n : ℝ)) • y i))
        0 lam f := by
  rw [weightedKrrObjective_def, tikhonovFunctional_def, sub_zero, PiLp.norm_sq_eq_of_L2]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub :
      (weightedSampleEvalOp H w x f -
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
          (fun j : Fin n ↦ (Real.sqrt (w j) / Real.sqrt (n : ℝ)) • y j)) i =
        (Real.sqrt (w i) / Real.sqrt (n : ℝ)) • (f (x i) - y i) := by
    simp [weightedSampleEvalOp_apply, smul_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_pow, div_pow,
    Real.sq_sqrt (hw i), Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

private lemma norm_sq_convex_comb_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : E) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hexp : ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hdiff : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [hexp, norm_sub_sq_real]
    have ha' : a = a * (a + b) := by rw [hab, mul_one]
    have hb' : b = b * (a + b) := by rw [hab, mul_one]
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖u - v‖)]

/-- Global convexity of `weightedKrrObjective H w x y lam` on `Set.univ` for nonnegative weights
`0 ≤ w` and `0 ≤ lam`. -/
theorem convexOn_weightedKrrObjective {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (weightedKrrObjective H w x y lam) := by
  refine ⟨convex_univ, fun f₁ _ f₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, weightedKrrObjective_def]
  have hnorm := norm_sq_convex_comb_le ha hb hab f₁ f₂
  have hsum :
      ∑ i : Fin n, w i * ‖(a • f₁ + b • f₂) (x i) - y i‖ ^ 2 ≤
        a * ∑ i : Fin n, w i * ‖f₁ (x i) - y i‖ ^ 2 +
          b * ∑ i : Fin n, w i * ‖f₂ (x i) - y i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heval : (a • f₁ + b • f₂) (x i) - y i =
        a • (f₁ (x i) - y i) + b • (f₂ (x i) - y i) := by
      have hy : y i = (a + b) • y i := by rw [hab, one_smul]
      rw [coe_add, Pi.add_apply, coe_smul, Pi.smul_apply, coe_smul, Pi.smul_apply,
        smul_sub, smul_sub]
      nth_rw 1 [hy]
      rw [add_smul]; abel
    rw [heval]
    nlinarith [hw i, norm_sq_convex_comb_le ha hb hab (f₁ (x i) - y i) (f₂ (x i) - y i)]
  have hn_inv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  nlinarith

end WeightedKRRBasic

section WeightedKRR

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X V]

private lemma sqrt_div_sqrt_mul_self {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (Real.sqrt a / Real.sqrt (n : ℝ)) * (Real.sqrt a / Real.sqrt (n : ℝ)) = (n : ℝ)⁻¹ * a := by
  rw [← sq, div_pow, Real.sq_sqrt ha, Real.sq_sqrt (Nat.cast_nonneg n), div_eq_inv_mul]

/-- Weighted empirical covariance operator
`T_{w,x} = n⁻¹ • ∑ i, w i • (kerFun H (x i)).comp (eval H (x i)) : H →L[ℝ] H`. -/
def weightedEmpiricalCovOp {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X) : H →L[ℝ] H :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, w i • (kerFun H (x i)).comp (eval H (x i))

/-- Unfolding formula for `RKHS.weightedEmpiricalCovOp`. -/
theorem weightedEmpiricalCovOp_def {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X) :
    weightedEmpiricalCovOp H w x =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, w i • (kerFun H (x i)).comp (eval H (x i)) := by rfl

variable {H} in
/-- Action of `RKHS.weightedEmpiricalCovOp` on `f : H`. -/
@[simp, grind =]
theorem weightedEmpiricalCovOp_apply {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X) (f : H) :
    weightedEmpiricalCovOp H w x f =
      (n : ℝ)⁻¹ • ∑ i : Fin n, w i • kerFun H (x i) (f (x i)) := by
  simp [weightedEmpiricalCovOp_def]

/-- Weighted empirical right-hand side `b_{w,x,y} = n⁻¹ • ∑ i, w i • kerFun H (x i) (y i)`. -/
def weightedEmpiricalRHS {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X) (y : Fin n → V) : H :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, w i • kerFun H (x i) (y i)

/-- Unfolding formula for `RKHS.weightedEmpiricalRHS`. -/
theorem weightedEmpiricalRHS_def {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X) (y : Fin n → V) :
    weightedEmpiricalRHS H w x y =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, w i • kerFun H (x i) (y i) := by rfl

/-- Adjoint of `weightedSampleEvalOp H w x`:
`(weightedSampleEvalOp H w x).adjoint z = ∑ i, (√(w i) / √n) • kerFun H (x i) (z i)`. -/
theorem adjoint_weightedSampleEvalOp_apply {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X)
    (z : PiLp 2 (fun _ : Fin n ↦ V)) :
    (weightedSampleEvalOp H w x).adjoint z =
      ∑ i : Fin n, (Real.sqrt (w i) / Real.sqrt (n : ℝ)) • kerFun H (x i) (z i) := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedSampleEvalOp_apply, real_inner_smul_left, real_inner_smul_right, kerFun_inner]

/-- For `∀ i, 0 ≤ w i`, `weightedEmpiricalCovOp H w x` factors as
`(weightedSampleEvalOp H w x).adjoint.comp (weightedSampleEvalOp H w x)`. -/
theorem weightedEmpiricalCovOp_eq_adjoint_comp {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) :
    weightedEmpiricalCovOp H w x =
      (weightedSampleEvalOp H w x).adjoint.comp (weightedSampleEvalOp H w x) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [weightedEmpiricalCovOp_apply, comp_apply, adjoint_weightedSampleEvalOp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedSampleEvalOp_apply, map_smul, smul_smul, smul_smul, sqrt_div_sqrt_mul_self (hw i) n]

/-- For `∀ i, 0 ≤ w i`, `weightedEmpiricalCovOp H w x` is a positive operator on `H`. -/
theorem isPositive_weightedEmpiricalCovOp {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) : (weightedEmpiricalCovOp H w x).IsPositive := by
  rw [weightedEmpiricalCovOp_eq_adjoint_comp H w hw x]
  exact isPositive_adjoint_comp_self (weightedSampleEvalOp H w x)

/-- For any real weights `w : Fin n → ℝ`, `weightedEmpiricalCovOp H w x` is self-adjoint. -/
theorem isSelfAdjoint_weightedEmpiricalCovOp {n : ℕ} (w : Fin n → ℝ) (x : Fin n → X) :
    IsSelfAdjoint (weightedEmpiricalCovOp H w x) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪weightedEmpiricalCovOp H w x f, g⟫_ℝ = ⟪f, weightedEmpiricalCovOp H w x g⟫_ℝ
  simp only [weightedEmpiricalCovOp_apply, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  calc ⟪kerFun H (x i) (f (x i)), g⟫_ℝ = ⟪f (x i), g (x i)⟫_ℝ := kerFun_inner _ _ _
    _ = ⟪g (x i), f (x i)⟫_ℝ := real_inner_comm _ _
    _ = ⟪kerFun H (x i) (g (x i)), f⟫_ℝ := (kerFun_inner _ _ _).symm
    _ = ⟪f, kerFun H (x i) (g (x i))⟫_ℝ := real_inner_comm _ _

/-- Nonnegativity of the quadratic form `⟪weightedEmpiricalCovOp H w x f, f⟫_ℝ` for `0 ≤ w`. -/
theorem inner_weightedEmpiricalCovOp_nonneg {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) (f : H) : 0 ≤ ⟪weightedEmpiricalCovOp H w x f, f⟫_ℝ := by
  simpa using (isPositive_weightedEmpiricalCovOp H w hw x).re_inner_nonneg_left f

/-- Unit weights recover `RKHS.empiricalCovOp`. -/
theorem weightedEmpiricalCovOp_ones_eq {n : ℕ} (x : Fin n → X) :
    weightedEmpiricalCovOp H (fun _ ↦ 1) x = empiricalCovOp H x := by
  simp [weightedEmpiricalCovOp_def, empiricalCovOp_def]

/-- Unit weights recover `RKHS.empiricalRHS`. -/
theorem weightedEmpiricalRHS_ones_eq {n : ℕ} (x : Fin n → X) (y : Fin n → V) :
    weightedEmpiricalRHS H (fun _ ↦ 1) x y = empiricalRHS H x y := by
  simp [weightedEmpiricalRHS_def, empiricalRHS_def]

private lemma adjoint_weightedSampleEvalOp_scaledTarget {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x : Fin n → X) (y : Fin n → V) :
    (weightedSampleEvalOp H w x).adjoint
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
          (fun i : Fin n ↦ (Real.sqrt (w i) / Real.sqrt (n : ℝ)) • y i)) =
      weightedEmpiricalRHS H w x y := by
  rw [adjoint_weightedSampleEvalOp_apply, weightedEmpiricalRHS_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, map_smul, smul_smul,
    sqrt_div_sqrt_mul_self (hw i) n]

/-- Boundedly invertible weighted empirical resolvent `(T_{w,x} + lam • 1) : H ≃L[ℝ] H`. -/
def weightedEmpiricalResolvent {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → X)
    {lam : ℝ} (hlam : 0 < lam) : H ≃L[ℝ] H :=
  posAddSmulEquiv (weightedEmpiricalCovOp H w x) (isPositive_weightedEmpiricalCovOp H w hw x) hlam

/-- Unfolding formula for `RKHS.weightedEmpiricalResolvent`. -/
theorem weightedEmpiricalResolvent_def {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    weightedEmpiricalResolvent H w hw x hlam =
      posAddSmulEquiv (weightedEmpiricalCovOp H w x)
        (isPositive_weightedEmpiricalCovOp H w hw x) hlam := by rfl

/-- Forward evaluation of `RKHS.weightedEmpiricalResolvent`. -/
@[simp, grind =]
theorem weightedEmpiricalResolvent_apply {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    weightedEmpiricalResolvent H w hw x hlam f = weightedEmpiricalCovOp H w x f + lam • f :=
  posAddSmulEquiv_apply _ _ hlam f

/-- Resolvent operator norm bound: `‖(weightedEmpiricalResolvent H w hw x hlam).symm‖ ≤ lam⁻¹`. -/
theorem opNorm_weightedEmpiricalResolvent_symm_le {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    ‖(weightedEmpiricalResolvent H w hw x hlam).symm.toContinuousLinearMap‖ ≤ lam⁻¹ :=
  opNorm_posAddSmulEquiv_symm_le (weightedEmpiricalCovOp H w x)
    (isPositive_weightedEmpiricalCovOp H w hw x) hlam

/-- Weighted empirical KRR estimator `f̂_{w,x,y,λ} = (T_{w,x} + lam • 1)⁻¹ b_{w,x,y}`. -/
def weightedKrrEstimator {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → X)
    (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) : H :=
  (weightedEmpiricalResolvent H w hw x hlam).symm (weightedEmpiricalRHS H w x y)

/-- Unfolding formula for `RKHS.weightedKrrEstimator`. -/
theorem weightedKrrEstimator_def {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → X)
    (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) :
    weightedKrrEstimator H w hw x y hlam =
      (weightedEmpiricalResolvent H w hw x hlam).symm (weightedEmpiricalRHS H w x y) := by rfl

/-- Normal equation: `weightedEmpiricalCovOp H w x f̂ + lam • f̂ = weightedEmpiricalRHS H w x y`. -/
theorem weightedKrrEstimator_normal_eq {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) :
    weightedEmpiricalCovOp H w x (weightedKrrEstimator H w hw x y hlam) +
        lam • weightedKrrEstimator H w hw x y hlam =
      weightedEmpiricalRHS H w x y := by
  rw [← weightedEmpiricalResolvent_apply H w hw x hlam, weightedKrrEstimator_def,
    (weightedEmpiricalResolvent H w hw x hlam).apply_symm_apply]

/-- Converse of the weighted KRR normal equation. -/
theorem eq_weightedKrrEstimator_of_normal_eq {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) {f : H}
    (hnorm : weightedEmpiricalCovOp H w x f + lam • f = weightedEmpiricalRHS H w x y) :
    f = weightedKrrEstimator H w hw x y hlam := by
  apply (weightedEmpiricalResolvent H w hw x hlam).injective
  rw [weightedKrrEstimator_def, (weightedEmpiricalResolvent H w hw x hlam).apply_symm_apply,
    weightedEmpiricalResolvent_apply]
  exact hnorm

/-- Identification of `weightedKrrEstimator` with `ContinuousLinearMap.tikhonovMinimizer`. -/
theorem weightedKrrEstimator_eq_tikhonovMinimizer {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) :
    weightedKrrEstimator H w hw x y hlam =
      (weightedSampleEvalOp H w x).tikhonovMinimizer hlam
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
          (fun i : Fin n ↦ (Real.sqrt (w i) / Real.sqrt (n : ℝ)) • y i))
        0 := by
  refine (weightedSampleEvalOp H w x).eq_tikhonovMinimizer_of_normal_eq hlam ?_
  rw [smul_zero, add_zero, adjoint_weightedSampleEvalOp_scaledTarget H w hw x y]
  have hnorm := weightedKrrEstimator_normal_eq H w hw x y hlam
  rwa [weightedEmpiricalCovOp_eq_adjoint_comp H w hw x, comp_apply] at hnorm

/-- Global `IsLeast` optimality of `weightedKrrEstimator` for `weightedKrrObjective`. -/
theorem isLeast_weightedKrrObjective {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (weightedKrrObjective H w x y lam))
      (weightedKrrObjective H w x y lam (weightedKrrEstimator H w hw x y hlam)) := by
  let yW := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ V)).symm
    (fun i : Fin n ↦ (Real.sqrt (w i) / Real.sqrt (n : ℝ)) • y i)
  have hfun : weightedKrrObjective H w x y lam =
      (weightedSampleEvalOp H w x).tikhonovFunctional yW 0 lam :=
    funext fun f ↦ weightedKrrObjective_eq_tikhonovFunctional H w hw x y lam f
  rw [hfun, weightedKrrEstimator_eq_tikhonovMinimizer H w hw x y hlam]
  exact (weightedSampleEvalOp H w x).isLeast_tikhonovFunctional hlam yW 0

/-- Strict global optimality: any `f ≠ weightedKrrEstimator H w hw x y hlam` strictly increases
`weightedKrrObjective H w x y lam`. -/
theorem weightedKrrObjective_lt_of_ne_weightedKrrEstimator {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam)
    {f : H} (hf : f ≠ weightedKrrEstimator H w hw x y hlam) :
    weightedKrrObjective H w x y lam (weightedKrrEstimator H w hw x y hlam) <
      weightedKrrObjective H w x y lam f := by
  rw [weightedKrrObjective_eq_tikhonovFunctional H w hw x y lam,
    weightedKrrObjective_eq_tikhonovFunctional H w hw x y lam]
  rw [weightedKrrEstimator_eq_tikhonovMinimizer H w hw x y hlam] at hf ⊢
  exact (weightedSampleEvalOp H w x).tikhonovFunctional_lt_of_ne_tikhonovMinimizer hlam _ 0 hf

/-- Uniqueness of global minimizers of `weightedKrrObjective H w x y lam`. -/
theorem eq_weightedKrrEstimator_of_isMinOn {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) {f : H}
    (hmin : IsMinOn (weightedKrrObjective H w x y lam) Set.univ f) :
    f = weightedKrrEstimator H w hw x y hlam := by
  by_contra hne
  exact (weightedKrrObjective_lt_of_ne_weightedKrrEstimator H w hw x y hlam hne).not_ge
    (hmin (Set.mem_univ _))

/-- Unit weights recover `RKHS.krrEstimator`. -/
theorem weightedKrrEstimator_ones_eq_krrEstimator {n : ℕ} (x : Fin n → X) (y : Fin n → V)
    {lam : ℝ} (hlam : 0 < lam) :
    weightedKrrEstimator H (fun _ ↦ 1) (fun _ ↦ zero_le_one) x y hlam =
      krrEstimator H x y hlam := by
  refine eq_krrEstimator_of_normal_eq H x y hlam ?_
  rw [← weightedEmpiricalCovOp_ones_eq H x, ← weightedEmpiricalRHS_ones_eq H x y]
  exact weightedKrrEstimator_normal_eq H (fun _ ↦ 1) (fun _ ↦ zero_le_one) x y hlam

/-- **Norm optimality bound**: for every reference `f : H`,
`lam * ‖f̂‖ ^ 2 ≤ lam * ‖f‖ ^ 2 + n⁻¹ * ∑ i, w i * ‖f (x i) - y i‖ ^ 2`. -/
theorem mul_norm_sq_weightedKrrEstimator_le {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    lam * ‖weightedKrrEstimator H w hw x y hlam‖ ^ 2 ≤
      lam * ‖f‖ ^ 2 + (n : ℝ)⁻¹ * ∑ i : Fin n, w i * ‖f (x i) - y i‖ ^ 2 := by
  have hmin : weightedKrrObjective H w x y lam (weightedKrrEstimator H w hw x y hlam) ≤
      weightedKrrObjective H w x y lam f :=
    (isLeast_weightedKrrObjective H w hw x y hlam).2 ⟨f, rfl⟩
  rw [weightedKrrObjective_def, weightedKrrObjective_def] at hmin
  have hloss_nn : 0 ≤ (n : ℝ)⁻¹ *
      ∑ i : Fin n, w i * ‖weightedKrrEstimator H w hw x y hlam (x i) - y i‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
  linarith

end WeightedKRR

section TwoBallLocalization

/-- **Convex two-ball localization principle**: if `J : E → ℝ` is convex with global minimizer
`fhat`, `p₁ p₂ : E → ℝ` are positively homogeneous on `[0, ∞)`, `0 < r₁`, `0 < r₂`, and every
boundary point `g` with `p₁ (g - fstar) ≤ r₁`, `p₂ (g - fstar) ≤ r₂`, and
`p₁ (g - fstar) = r₁ ∨ p₂ (g - fstar) = r₂` satisfies `J fstar < J g`, then
`p₁ (fhat - fstar) ≤ r₁ ∧ p₂ (fhat - fstar) ≤ r₂`. -/
theorem mem_inter_balls_of_convexOn_boundary {E : Type*} [AddCommGroup E] [Module ℝ E]
    {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J) {fhat fstar : E} (hmin : ∀ f : E, J fhat ≤ J f)
    {p₁ p₂ : E → ℝ} (hp₁ : ∀ c : ℝ, 0 ≤ c → ∀ v : E, p₁ (c • v) = c * p₁ v)
    (hp₂ : ∀ c : ℝ, 0 ≤ c → ∀ v : E, p₂ (c • v) = c * p₂ v)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hbdry : ∀ g : E, p₁ (g - fstar) ≤ r₁ → p₂ (g - fstar) ≤ r₂ →
      (p₁ (g - fstar) = r₁ ∨ p₂ (g - fstar) = r₂) → J fstar < J g) :
    p₁ (fhat - fstar) ≤ r₁ ∧ p₂ (fhat - fstar) ≤ r₂ := by
  by_contra hnot
  set d := fhat - fstar; set s₁ := p₁ d / r₁; set s₂ := p₂ d / r₂; set s := max s₁ s₂
  have hs_gt : 1 < s := by
    have hor : r₁ < p₁ d ∨ r₂ < p₂ d := by by_contra hle; push Not at hle; exact hnot hle
    rcases hor with h1 | h2
    · exact ((one_lt_div hr₁).mpr h1).trans_le (le_max_left s₁ s₂)
    · exact ((one_lt_div hr₂).mpr h2).trans_le (le_max_right s₁ s₂)
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt
  set t := s⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hs_pos
  have ht_lt : t < 1 := inv_lt_one_of_one_lt₀ hs_gt
  set g := (1 - t) • fstar + t • fhat
  have hg_sub : g - fstar = t • d := by simp only [g, d, sub_smul, one_smul, smul_sub]; abel
  have hp₁_g : p₁ (g - fstar) ≤ r₁ := by
    rw [hg_sub, hp₁ t ht_pos.le d]
    calc t * p₁ d = (s₁ / s) * r₁ := by simp only [t, s₁]; field_simp [hs_pos.ne', hr₁.ne']
      _ ≤ 1 * r₁ := mul_le_mul_of_nonneg_right ((div_le_one hs_pos).mpr (le_max_left s₁ s₂)) hr₁.le
      _ = r₁ := one_mul r₁
  have hp₂_g : p₂ (g - fstar) ≤ r₂ := by
    rw [hg_sub, hp₂ t ht_pos.le d]
    calc t * p₂ d = (s₂ / s) * r₂ := by simp only [t, s₂]; field_simp [hs_pos.ne', hr₂.ne']
      _ ≤ 1 * r₂ := mul_le_mul_of_nonneg_right ((div_le_one hs_pos).mpr (le_max_right s₁ s₂)) hr₂.le
      _ = r₂ := one_mul r₂
  have hmem_bdry : p₁ (g - fstar) = r₁ ∨ p₂ (g - fstar) = r₂ := by
    rcases max_choice s₁ s₂ with h1 | h2
    · left
      have hs1 : s = s₁ := h1
      have hp₁_ne : p₁ d ≠ 0 := by
        intro h0; have : s₁ = 0 := by simp [s₁, h0]
        linarith [hs1 ▸ hs_pos]
      rw [hg_sub, hp₁ t ht_pos.le d, show t = s₁⁻¹ from by rw [← hs1]]
      simp only [s₁]; field_simp [hp₁_ne, hr₁.ne']
    · right
      have hs2 : s = s₂ := h2
      have hp₂_ne : p₂ d ≠ 0 := by
        intro h0; have : s₂ = 0 := by simp [s₂, h0]
        linarith [hs2 ▸ hs_pos]
      rw [hg_sub, hp₂ t ht_pos.le d, show t = s₂⁻¹ from by rw [← hs2]]
      simp only [s₂]; field_simp [hp₂_ne, hr₂.ne']
  have hgt : J fstar < J g := hbdry g hp₁_g hp₂_g hmem_bdry
  have hconv : J g ≤ (1 - t) * J fstar + t * J fhat := by
    simpa only [smul_eq_mul] using
      hJ.2 (Set.mem_univ fstar) (Set.mem_univ fhat) (sub_nonneg.mpr ht_lt.le) ht_pos.le
        (sub_add_cancel 1 t)
  exact hgt.not_ge (by nlinarith [hmin fstar])

end TwoBallLocalization

/-! ### Part B: Critical Dimension, Regular Eigenvalues, and Mercer Kernel Complexity -/

section CriticalDimAndRegularity

private lemma summable_ite_ge {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hf : Summable f) (d : ℕ) :
    Summable (fun k : ℕ ↦ if d ≤ k then f k else 0) :=
  Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hf_nn k; exact le_rfl])
    (fun k ↦ by split_ifs <;> [exact le_rfl; exact hf_nn k]) hf

private lemma tsum_eq_sum_range_add_tsum_ite {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hf : Summable f)
    (d : ℕ) :
    (∑' k : ℕ, f k) = (∑ k ∈ Finset.range d, f k) + ∑' k : ℕ, if d ≤ k then f k else 0 := by
  have hhead : Summable (fun k : ℕ ↦ if k < d then f k else 0) :=
    summable_of_ne_finset_zero (s := Finset.range d) fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [hk]
  have htail := summable_ite_ge hf_nn hf d
  have hsplit : ∀ k : ℕ, f k = (if k < d then f k else 0) + (if d ≤ k then f k else 0) := fun k ↦ by
    by_cases hk : k < d
    · simp [hk, not_le.mpr hk]
    · simp [hk, not_lt.mp hk]
  rw [tsum_congr hsplit, hhead.tsum_add htail]
  congr 1
  rw [tsum_eq_sum (s := Finset.range d) fun k hk ↦ by rw [Finset.mem_range] at hk; simp [hk]]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; simp [hk]

/-- Critical dimension `d(δ) = min {j ≥ 1 | μ (j - 1) ≤ δ ^ 2}` of a 0-indexed sequence
`μ : ℕ → ℝ` at threshold `δ : ℝ` (returning `0` if no `k` satisfies `μ k ≤ δ ^ 2`). -/
def criticalDim (μ : ℕ → ℝ) (δ : ℝ) : ℕ :=
  sInf {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2}

/-- Unfolding formula for `RKHS.criticalDim`. -/
theorem criticalDim_def (μ : ℕ → ℝ) (δ : ℝ) :
    criticalDim μ δ = sInf {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2} := by rfl

/-- `Nat.find` formula for `RKHS.criticalDim`:
`if h : ∃ k, μ k ≤ δ ^ 2 then Nat.find h + 1 else 0`. -/
theorem criticalDim_eq_dite (μ : ℕ → ℝ) (δ : ℝ) [DecidablePred fun k : ℕ ↦ μ k ≤ δ ^ 2]
    [Decidable (∃ k : ℕ, μ k ≤ δ ^ 2)] :
    criticalDim μ δ = if h : ∃ k : ℕ, μ k ≤ δ ^ 2 then Nat.find h + 1 else 0 := by
  rw [criticalDim_def]
  split_ifs with h
  · have hne : {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2}.Nonempty :=
      ⟨Nat.find h + 1, Nat.succ_le_succ (Nat.zero_le _), by simpa using Nat.find_spec h⟩
    have hmem : 1 ≤ sInf {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2} ∧
        μ (sInf {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2} - 1) ≤ δ ^ 2 := Nat.sInf_mem hne
    refine le_antisymm
      (Nat.sInf_le ⟨Nat.succ_le_succ (Nat.zero_le _), by simpa using Nat.find_spec h⟩) ?_
    have hle : Nat.find h ≤ sInf {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2} - 1 :=
      Nat.find_min' h hmem.2
    omega
  · have hemp : {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2} = ∅ := by
      ext j; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨_, hj⟩; exact h ⟨j - 1, hj⟩
    rw [hemp, Nat.sInf_empty]

/-- When `∃ k, μ k ≤ δ ^ 2`, `criticalDim μ δ` equals `Nat.find h + 1`. -/
theorem criticalDim_eq_find_add_one {μ : ℕ → ℝ} {δ : ℝ} [DecidablePred fun k : ℕ ↦ μ k ≤ δ ^ 2]
    (h : ∃ k : ℕ, μ k ≤ δ ^ 2) :
    criticalDim μ δ = Nat.find h + 1 := by
  rw [criticalDim_def]
  have hne : {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2}.Nonempty :=
    ⟨Nat.find h + 1, Nat.succ_le_succ (Nat.zero_le _), by simpa using Nat.find_spec h⟩
  have hmem : 1 ≤ sInf {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2} ∧
      μ (sInf {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2} - 1) ≤ δ ^ 2 := Nat.sInf_mem hne
  refine le_antisymm
    (Nat.sInf_le ⟨Nat.succ_le_succ (Nat.zero_le _), by simpa using Nat.find_spec h⟩) ?_
  have hle : Nat.find h ≤ sInf {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2} - 1 := Nat.find_min' h hmem.2
  omega

/-- When no index `k` satisfies `μ k ≤ δ ^ 2`, `criticalDim μ δ = 0`. -/
theorem criticalDim_eq_zero_of_not_exists {μ : ℕ → ℝ} {δ : ℝ} (h : ¬ ∃ k : ℕ, μ k ≤ δ ^ 2) :
    criticalDim μ δ = 0 := by
  have hemp : {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2} = ∅ := by
    ext j; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨_, hj⟩; exact h ⟨j - 1, hj⟩
  rw [criticalDim_def, hemp, Nat.sInf_empty]

private lemma exists_eigenvalue_le_sq_of_mercer {μ : ℕ → ℝ} (hμ : IsMercerEigenvalueSeq μ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ k : ℕ, μ k ≤ δ ^ 2 := by
  obtain ⟨k, hk⟩ :=
    (hμ.summable.tendsto_atTop_zero.eventually (Iio_mem_nhds (sq_pos_of_pos hδ))).exists
  exact ⟨k, hk.le⟩

/-- For any Mercer eigenvalue sequence `μ` and `0 < δ`, `1 ≤ criticalDim μ δ`. -/
theorem one_le_criticalDim {μ : ℕ → ℝ} (hμ : IsMercerEigenvalueSeq μ) {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ criticalDim μ δ := by
  rw [criticalDim_def]
  obtain ⟨k, hk⟩ := exists_eigenvalue_le_sq_of_mercer hμ hδ
  exact (Nat.sInf_mem (s := {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2})
    ⟨k + 1, Nat.succ_le_succ (Nat.zero_le _), by simpa using hk⟩).1

/-- For any Mercer eigenvalue sequence `μ` and `0 < δ`, `μ (criticalDim μ δ - 1) ≤ δ ^ 2`. -/
theorem eigenvalue_criticalDim_sub_one_le {μ : ℕ → ℝ} (hμ : IsMercerEigenvalueSeq μ)
    {δ : ℝ} (hδ : 0 < δ) : μ (criticalDim μ δ - 1) ≤ δ ^ 2 := by
  rw [criticalDim_def]
  obtain ⟨k, hk⟩ := exists_eigenvalue_le_sq_of_mercer hμ hδ
  exact (Nat.sInf_mem (s := {j : ℕ | 1 ≤ j ∧ μ (j - 1) ≤ δ ^ 2})
    ⟨k + 1, Nat.succ_le_succ (Nat.zero_le _), by simpa using hk⟩).2

/-- Every index strictly below `criticalDim μ δ - 1` has eigenvalue strictly exceeding `δ ^ 2`. -/
theorem lt_eigenvalue_of_lt_criticalDim_sub_one (μ : ℕ → ℝ) (δ : ℝ) {k : ℕ}
    (hk : k < criticalDim μ δ - 1) : δ ^ 2 < μ k := by
  by_contra hle; push Not at hle
  have hmem : criticalDim μ δ ≤ k + 1 := by
    rw [criticalDim_def]
    exact Nat.sInf_le ⟨Nat.succ_le_succ (Nat.zero_le _), by simpa using hle⟩
  omega

/-- For any Mercer eigenvalue sequence `μ`, `δ ↦ criticalDim μ δ` is antitone on `(0, ∞)`. -/
theorem antitoneOn_criticalDim {μ : ℕ → ℝ} (hμ : IsMercerEigenvalueSeq μ) :
    AntitoneOn (criticalDim μ) (Set.Ioi 0) := fun δ₁ hδ₁ δ₂ _ hle ↦ by
  rw [criticalDim_def (μ := μ) (δ := δ₂)]
  exact Nat.sInf_le ⟨one_le_criticalDim hμ hδ₁,
    (eigenvalue_criticalDim_sub_one_le hμ hδ₁).trans (pow_le_pow_left₀ hδ₁.le hle 2)⟩

/-- Finite-rank bound: if `∀ k, D ≤ k → μ k = 0`, then `criticalDim μ δ ≤ D + 1`. -/
theorem criticalDim_le_rank_add_one {μ : ℕ → ℝ} {D : ℕ} (hD : ∀ k, D ≤ k → μ k = 0) (δ : ℝ) :
    criticalDim μ δ ≤ D + 1 := by
  rw [criticalDim_def]
  exact Nat.sInf_le ⟨Nat.succ_le_succ (Nat.zero_le _), by simpa [hD D le_rfl] using sq_nonneg δ⟩

/-- Polynomial-decay bound on critical dimension: if `0 < c₀`, `0 < α`, `0 < δ`, and
`∀ k, μ k ≤ c₀ * (k + 1 : ℝ) ^ (-(2 * α))`, then
`(criticalDim μ δ : ℝ) ≤ (c₀ / δ ^ 2) ^ (1 / (2 * α)) + 1`. -/
theorem criticalDim_le_of_poly_decay {μ : ℕ → ℝ} {c₀ α δ : ℝ} (hc₀ : 0 < c₀) (hα : 0 < α)
    (hδ : 0 < δ) (hμ : ∀ k : ℕ, μ k ≤ c₀ * ((k + 1 : ℝ) ^ (-(2 * α)))) :
    (criticalDim μ δ : ℝ) ≤ (c₀ / δ ^ 2) ^ (1 / (2 * α)) + 1 := by
  have hB_nn : 0 ≤ (c₀ / δ ^ 2) ^ (1 / (2 * α)) := Real.rpow_nonneg (by positivity) _
  rcases Nat.lt_or_ge (criticalDim μ δ) 2 with hlt | hge
  · have hle1 : (criticalDim μ δ : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    linarith
  · set k := criticalDim μ δ - 2
    have hle : δ ^ 2 < c₀ * ((k + 1 : ℝ) ^ (-(2 * α))) :=
      (lt_eigenvalue_of_lt_criticalDim_sub_one μ δ (by omega)).trans_le (hμ k)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have h2α_pos : 0 < 2 * α := by linarith
    have hpow : (k + 1 : ℝ) ^ (2 * α) ≤ c₀ / δ ^ 2 := by
      rw [Real.rpow_neg hk1_pos.le] at hle
      have hpos_pow : 0 < (k + 1 : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos hk1_pos _
      have h1 := mul_lt_mul_of_pos_right hle hpos_pow
      rw [mul_assoc, inv_mul_cancel₀ hpos_pow.ne', mul_one] at h1
      exact (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by linarith)
    have hbase : (k + 1 : ℝ) ≤ (c₀ / δ ^ 2) ^ (1 / (2 * α)) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hk1_pos.le _) hpow
        (div_nonneg zero_le_one h2α_pos.le)
      rw [one_div]
      rwa [one_div, Real.rpow_rpow_inv hk1_pos.le h2α_pos.ne'] at h1
    have hcast : (criticalDim μ δ : ℝ) = (k + 1 : ℝ) + 1 := by
      have hnat : criticalDim μ δ = k + 1 + 1 := by omega
      exact_mod_cast hnat
    linarith

/-- `μ : ℕ → ℝ` is a **`c`-regular eigenvalue sequence** if it is a Mercer eigenvalue sequence,
`0 < c`, and for every `δ > 0`,
`∑' k, (if criticalDim μ δ ≤ k then μ k else 0) ≤ c * criticalDim μ δ * δ ^ 2`. -/
def IsRegularEigenvalues (μ : ℕ → ℝ) (c : ℝ) : Prop :=
  IsMercerEigenvalueSeq μ ∧ 0 < c ∧
    ∀ δ : ℝ, 0 < δ →
      (∑' k : ℕ, if criticalDim μ δ ≤ k then μ k else 0) ≤ c * (criticalDim μ δ : ℝ) * δ ^ 2

/-- Unfolding equivalence for `RKHS.IsRegularEigenvalues`. -/
theorem isRegularEigenvalues_def (μ : ℕ → ℝ) (c : ℝ) :
    IsRegularEigenvalues μ c ↔
      IsMercerEigenvalueSeq μ ∧ 0 < c ∧
        ∀ δ : ℝ, 0 < δ →
          (∑' k : ℕ, if criticalDim μ δ ≤ k then μ k else 0) ≤
            c * (criticalDim μ δ : ℝ) * δ ^ 2 := Iff.rfl

/-- Every regular eigenvalue sequence is a Mercer eigenvalue sequence. -/
theorem IsRegularEigenvalues.isMercer {μ : ℕ → ℝ} {c : ℝ} (h : IsRegularEigenvalues μ c) :
    IsMercerEigenvalueSeq μ := h.1

/-- The regularity constant `c` of a regular eigenvalue sequence is positive. -/
theorem IsRegularEigenvalues.const_pos {μ : ℕ → ℝ} {c : ℝ} (h : IsRegularEigenvalues μ c) :
    0 < c := h.2.1

/-- Spectral tail bound of a regular eigenvalue sequence at threshold `0 < δ`. -/
theorem IsRegularEigenvalues.tail_le {μ : ℕ → ℝ} {c : ℝ} (h : IsRegularEigenvalues μ c)
    {δ : ℝ} (hδ : 0 < δ) :
    (∑' k : ℕ, if criticalDim μ δ ≤ k then μ k else 0) ≤ c * (criticalDim μ δ : ℝ) * δ ^ 2 :=
  h.2.2 δ hδ

/-- Every finite-rank Mercer eigenvalue sequence (`∀ k, D ≤ k → μ k = 0`) is `c`-regular for every
`c > 0` satisfying `((D - 1 : ℕ) : ℝ) ≤ c` (vacuous for `D ≤ 1`, sharp for `D ≥ 2`). -/
theorem isRegularEigenvalues_of_finiteRank {μ : ℕ → ℝ} (hμ : IsMercerEigenvalueSeq μ) {D : ℕ}
    (hD : ∀ k, D ≤ k → μ k = 0) {c : ℝ} (hc_pos : 0 < c) (hc : ((D - 1 : ℕ) : ℝ) ≤ c) :
    IsRegularEigenvalues μ c := by
  refine ⟨hμ, hc_pos, fun δ hδ ↦ ?_⟩
  set d := criticalDim μ δ
  have hd1 : 1 ≤ d := one_le_criticalDim hμ hδ
  have hvan : ∀ k ∉ Finset.Ico d D, (if d ≤ k then μ k else 0) = 0 := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    split_ifs with hdk
    · exact hD k (not_lt.mp fun hlt ↦ hk ⟨hdk, hlt⟩)
    · rfl
  rw [tsum_eq_sum hvan]
  have hcard : ((Finset.Ico d D).card : ℝ) ≤ ((D - 1 : ℕ) : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le_sub_left hd1 D
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  calc ∑ k ∈ Finset.Ico d D, (if d ≤ k then μ k else 0)
      ≤ ∑ _k ∈ Finset.Ico d D, δ ^ 2 := Finset.sum_le_sum fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; simp only [hk.1, ↓reduceIte]
        exact (hμ.antitone (by omega : d - 1 ≤ k)).trans (eigenvalue_criticalDim_sub_one_le hμ hδ)
    _ = ((Finset.Ico d D).card : ℝ) * δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((D - 1 : ℕ) : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg δ)
    _ ≤ c * δ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg δ)
    _ = c * 1 * δ ^ 2 := by ring
    _ ≤ c * (d : ℝ) * δ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_ge1 hc_pos.le) (sq_nonneg δ)

/-- Summability of `k ↦ μ k / (μ k + δ ^ 2)` for nonnegative summable `μ` and `0 < δ`. -/
theorem summable_eigenvalue_div_add {μ : ℕ → ℝ} (hμ_nn : ∀ k, 0 ≤ μ k) (hμ_sum : Summable μ)
    {δ : ℝ} (hδ : 0 < δ) : Summable (fun k : ℕ ↦ μ k / (μ k + δ ^ 2)) :=
  Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hμ_nn k) (by linarith [hμ_nn k, sq_pos_of_pos hδ]))
    (fun k ↦ div_le_div_of_nonneg_left (hμ_nn k) (sq_pos_of_pos hδ) (by linarith [hμ_nn k]))
    (hμ_sum.div_const (δ ^ 2))

/-- Effective-dimension trace bound for regular eigenvalue sequences:
`∑' k, μ k / (μ k + δ ^ 2) ≤ (1 + c) * criticalDim μ δ`. -/
theorem tsum_eigenvalue_div_add_le_of_regular {μ : ℕ → ℝ} {c : ℝ}
    (hreg : IsRegularEigenvalues μ c) {δ : ℝ} (hδ : 0 < δ) :
    (∑' k : ℕ, μ k / (μ k + δ ^ 2)) ≤ (1 + c) * (criticalDim μ δ : ℝ) := by
  have hf_nn : ∀ k, 0 ≤ μ k / (μ k + δ ^ 2) := fun k ↦
    div_nonneg (hreg.isMercer.nonneg k) (by linarith [hreg.isMercer.nonneg k, sq_pos_of_pos hδ])
  have hsum := summable_eigenvalue_div_add hreg.isMercer.nonneg hreg.isMercer.summable hδ
  set d := criticalDim μ δ
  rw [tsum_eq_sum_range_add_tsum_ite hf_nn hsum d]
  have hhead : ∑ k ∈ Finset.range d, μ k / (μ k + δ ^ 2) ≤ (d : ℝ) := by
    calc ∑ k ∈ Finset.range d, μ k / (μ k + δ ^ 2)
        ≤ ∑ _k ∈ Finset.range d, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
          (div_le_one (by linarith [hreg.isMercer.nonneg k, sq_pos_of_pos hδ])).mpr
            (by linarith [sq_pos_of_pos hδ])
      _ = (d : ℝ) := by simp
  have htail_sum := summable_ite_ge hf_nn hsum d
  have hμ_tail_sum := (summable_ite_ge hreg.isMercer.nonneg hreg.isMercer.summable d).mul_left
    (δ ^ 2)⁻¹
  have htail : (∑' k : ℕ, if d ≤ k then μ k / (μ k + δ ^ 2) else 0) ≤ c * (d : ℝ) := by
    calc (∑' k : ℕ, if d ≤ k then μ k / (μ k + δ ^ 2) else 0)
        ≤ ∑' k : ℕ, (δ ^ 2)⁻¹ * (if d ≤ k then μ k else 0) :=
          htail_sum.tsum_le_tsum (fun k ↦ by
            split_ifs
            · rw [inv_mul_eq_div]
              exact div_le_div_of_nonneg_left (hreg.isMercer.nonneg k) (sq_pos_of_pos hδ)
                (by linarith [hreg.isMercer.nonneg k])
            · simp) hμ_tail_sum
      _ = (δ ^ 2)⁻¹ * ∑' k : ℕ, if d ≤ k then μ k else 0 := tsum_mul_left
      _ ≤ (δ ^ 2)⁻¹ * (c * (d : ℝ) * δ ^ 2) :=
          mul_le_mul_of_nonneg_left (hreg.tail_le hδ) (inv_nonneg.mpr (sq_nonneg δ))
      _ = c * (d : ℝ) := by
          rw [mul_comm (δ ^ 2)⁻¹, mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hδ).ne', mul_one]
  linarith

end CriticalDimAndRegularity

section KernelComplexity

/-- Mercer kernel complexity `∑' k, min (r ^ 2) (μ k * R ^ 2)`. -/
def kernelComplexity (μ : ℕ → ℝ) (R r : ℝ) : ℝ :=
  ∑' k : ℕ, min (r ^ 2) (μ k * R ^ 2)

/-- Unfolding formula for `RKHS.kernelComplexity`. -/
theorem kernelComplexity_def (μ : ℕ → ℝ) (R r : ℝ) :
    kernelComplexity μ R r = ∑' k : ℕ, min (r ^ 2) (μ k * R ^ 2) := by rfl

/-- Nonnegativity of `kernelComplexity` when `∀ k, 0 ≤ μ k`. -/
theorem kernelComplexity_nonneg {μ : ℕ → ℝ} (hμ : ∀ k, 0 ≤ μ k) (R r : ℝ) :
    0 ≤ kernelComplexity μ R r :=
  _root_.tsum_nonneg fun k ↦ le_min (sq_nonneg r) (mul_nonneg (hμ k) (sq_nonneg R))

/-- Summability of `k ↦ min (r ^ 2) (μ k * R ^ 2)` when `μ` is nonnegative and summable. -/
theorem summable_min_sq_mul {μ : ℕ → ℝ} (hμ_nn : ∀ k, 0 ≤ μ k) (hμ_sum : Summable μ)
    (R r : ℝ) : Summable (fun k : ℕ ↦ min (r ^ 2) (μ k * R ^ 2)) :=
  Summable.of_nonneg_of_le (fun k ↦ le_min (sq_nonneg r) (mul_nonneg (hμ_nn k) (sq_nonneg R)))
    (fun _ ↦ min_le_right _ _) (hμ_sum.mul_right (R ^ 2))

/-- Trace upper bound: `kernelComplexity μ R r ≤ (∑' k, μ k) * R ^ 2`. -/
theorem kernelComplexity_le_tsum_mul_sq {μ : ℕ → ℝ} (hμ_nn : ∀ k, 0 ≤ μ k) (hμ_sum : Summable μ)
    (R r : ℝ) : kernelComplexity μ R r ≤ (∑' k : ℕ, μ k) * R ^ 2 := by
  rw [kernelComplexity_def, ← tsum_mul_right]
  exact (summable_min_sq_mul hμ_nn hμ_sum R r).tsum_le_tsum (fun _ ↦ min_le_right _ _)
    (hμ_sum.mul_right (R ^ 2))

/-- Regular-eigenvalue bound: `kernelComplexity μ 1 δ ≤ (1 + c) * criticalDim μ δ * δ ^ 2`. -/
theorem kernelComplexity_le_of_regular {μ : ℕ → ℝ} {c : ℝ} (hreg : IsRegularEigenvalues μ c)
    {δ : ℝ} (hδ : 0 < δ) :
    kernelComplexity μ 1 δ ≤ (1 + c) * (criticalDim μ δ : ℝ) * δ ^ 2 := by
  have hmin_nn : ∀ k, 0 ≤ min (δ ^ 2) (μ k * 1 ^ 2) := fun k ↦
    le_min (sq_nonneg δ) (mul_nonneg (hreg.isMercer.nonneg k) (sq_nonneg 1))
  have hsum := summable_min_sq_mul hreg.isMercer.nonneg hreg.isMercer.summable 1 δ
  set d := criticalDim μ δ
  rw [kernelComplexity_def, tsum_eq_sum_range_add_tsum_ite hmin_nn hsum d]
  have hhead : ∑ k ∈ Finset.range d, min (δ ^ 2) (μ k * 1 ^ 2) ≤ (d : ℝ) * δ ^ 2 := by
    calc ∑ k ∈ Finset.range d, min (δ ^ 2) (μ k * 1 ^ 2)
        ≤ ∑ _k ∈ Finset.range d, δ ^ 2 := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
      _ = (d : ℝ) * δ ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htail_sum := summable_ite_ge hmin_nn hsum d
  have hμ_tail_sum := summable_ite_ge hreg.isMercer.nonneg hreg.isMercer.summable d
  have htail : (∑' k : ℕ, if d ≤ k then min (δ ^ 2) (μ k * 1 ^ 2) else 0) ≤
      c * (d : ℝ) * δ ^ 2 :=
    (htail_sum.tsum_le_tsum (fun k ↦ by
      split_ifs
      · rw [one_pow, mul_one]; exact min_le_right (δ ^ 2) (μ k)
      · exact le_rfl) hμ_tail_sum).trans (hreg.tail_le hδ)
  linarith

/-- Finite-rank bound: if `∀ k, D ≤ k → μ k = 0`, then `kernelComplexity μ R r ≤ D * r ^ 2`. -/
theorem kernelComplexity_le_of_finiteRank {μ : ℕ → ℝ} {D : ℕ} (hD : ∀ k, D ≤ k → μ k = 0)
    (R r : ℝ) : kernelComplexity μ R r ≤ (D : ℝ) * r ^ 2 := by
  have hvan : ∀ k ∉ Finset.range D, min (r ^ 2) (μ k * R ^ 2) = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [hD k hk, zero_mul, min_eq_right (sq_nonneg r)]
  rw [kernelComplexity_def, tsum_eq_sum hvan]
  calc ∑ k ∈ Finset.range D, min (r ^ 2) (μ k * R ^ 2)
      ≤ ∑ _k ∈ Finset.range D, r ^ 2 := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
    _ = (D : ℝ) * r ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Antitonicity of `r ↦ √(kernelComplexity μ R r) / r` on `(0, ∞)`. -/
theorem antitoneOn_sqrt_kernelComplexity_div {μ : ℕ → ℝ} (hμ_nn : ∀ k, 0 ≤ μ k)
    (hμ_sum : Summable μ) (R : ℝ) :
    AntitoneOn (fun r : ℝ ↦ Real.sqrt (kernelComplexity μ R r) / r) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hdiv_min : ∀ {r : ℝ}, 0 < r → ∀ k : ℕ,
      min (r ^ 2) (μ k * R ^ 2) / r ^ 2 = min 1 (μ k * R ^ 2 / r ^ 2) := fun {r} hr k ↦ by
    have hsq_pos : 0 < r ^ 2 := sq_pos_of_pos hr
    rcases le_total (r ^ 2) (μ k * R ^ 2) with h | h
    · rw [min_eq_left h, div_self hsq_pos.ne', min_eq_left ((one_le_div hsq_pos).mpr h)]
    · rw [min_eq_right h, min_eq_right ((div_le_one hsq_pos).mpr h)]
  have heq : ∀ {r : ℝ}, 0 < r →
      Real.sqrt (kernelComplexity μ R r) / r =
        Real.sqrt (∑' k : ℕ, min 1 (μ k * R ^ 2 / r ^ 2)) := fun {r} hr ↦ by
    calc Real.sqrt (kernelComplexity μ R r) / r
        = Real.sqrt (kernelComplexity μ R r) / Real.sqrt (r ^ 2) := by rw [Real.sqrt_sq hr.le]
      _ = Real.sqrt (kernelComplexity μ R r / r ^ 2) :=
          (Real.sqrt_div (kernelComplexity_nonneg hμ_nn R r) (r ^ 2)).symm
      _ = Real.sqrt (∑' k : ℕ, min 1 (μ k * R ^ 2 / r ^ 2)) := by
          rw [kernelComplexity_def, ← tsum_div_const]
          congr 1; exact tsum_congr (hdiv_min hr)
  dsimp only
  rw [heq hr₁, heq hr₂]
  have hsum_of : ∀ {r : ℝ}, 0 < r → Summable (fun k : ℕ ↦ min 1 (μ k * R ^ 2 / r ^ 2)) :=
    fun {r} hr ↦ ((summable_min_sq_mul hμ_nn hμ_sum R r).div_const (r ^ 2)).congr (hdiv_min hr)
  refine Real.sqrt_le_sqrt <| (hsum_of hr₂).tsum_le_tsum (fun k ↦ ?_) (hsum_of hr₁)
  exact min_le_min_left 1 (div_le_div_of_nonneg_left (mul_nonneg (hμ_nn k) (sq_nonneg R))
    (sq_pos_of_pos hr₁) (pow_le_pow_left₀ hr₁.le hle 2))

private lemma rpow_succ_le_sub_rpow {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℝ)) ^ (-(p + 1)) ≤ p⁻¹ * ((k : ℝ) ^ (-p) - ((k + 1 : ℝ)) ^ (-p)) := by
  let f : ℝ → ℝ := fun t ↦ -p⁻¹ * t ^ (-p)
  let f' : ℝ → ℝ := fun t ↦ t ^ (-(p + 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcont : ContinuousOn f (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hk_pos.trans_le ht.1).ne')
  have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt f (f' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := hk_pos.trans ht.1
    convert (Real.hasDerivAt_rpow_const (p := -p) (Or.inl ht_pos.ne')).const_mul (-p⁻¹) using 1
    simp only [f']; rw [show -p - 1 = -(p + 1) by ring]; field_simp [hp.ne']
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one _) hcont hderiv
  have hmono : ((k : ℝ) + 1) ^ (-(p + 1)) ≤ ξ ^ (-(p + 1)) :=
    Real.rpow_le_rpow_of_nonpos (hk_pos.trans hξ.1) hξ.2.le (by linarith)
  have hval : f' ξ = p⁻¹ * ((k : ℝ) ^ (-p) - ((k : ℝ) + 1) ^ (-p)) := by
    rw [hslope]; simp only [f]; ring
  simpa only [f', Nat.cast_add, Nat.cast_one] using hmono.trans_eq hval

private lemma summable_nat_add_one_rpow_neg {α : ℝ} (hα : 1 / 2 < α) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ (-(2 * α))) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-(2 * α))) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))

private lemma tsum_ite_rpow_neg_le {α : ℝ} (hα : 1 / 2 < α) {M : ℕ} (hM : 1 ≤ M) :
    (∑' k : ℕ, if M ≤ k then ((k + 1 : ℝ)) ^ (-(2 * α)) else 0) ≤
      (2 * α - 1)⁻¹ * (M : ℝ) ^ (-(2 * α - 1)) := by
  set p := 2 * α - 1
  have hp : 0 < p := by linarith
  have hsum := summable_ite_ge (fun k ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) _)
    (summable_nat_add_one_rpow_neg hα) M
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  have hbound : ∀ m : ℕ, ∑ k ∈ Finset.Ico M (M + m), ((k + 1 : ℝ)) ^ (-(2 * α)) ≤
      p⁻¹ * ((M : ℝ) ^ (-p) - ((M + m : ℕ) : ℝ) ^ (-p)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show M + (m + 1) = (M + m) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : M ≤ M + m)]
      have hstep := rpow_succ_le_sub_rpow hp (by omega : 1 ≤ M + m)
      rw [show -(p + 1) = -(2 * α) by simp only [p]; ring] at hstep
      have hcast : (((M + m + 1 : ℕ) : ℝ)) = ((M + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  rcases le_or_gt N M with hNM | hMN
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [show ¬M ≤ k by omega]]
    exact mul_nonneg (inv_nonneg.mpr hp.le) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  · have hsplit :
        ∑ k ∈ Finset.range N, (if M ≤ k then ((k + 1 : ℝ)) ^ (-(2 * α)) else 0) =
          ∑ k ∈ Finset.Ico M (M + (N - M)), ((k + 1 : ℝ)) ^ (-(2 * α)) := by
      rw [show M + (N - M) = N by omega, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit]
    have hmul : 0 ≤ p⁻¹ * ((M + (N - M) : ℕ) : ℝ) ^ (-p) :=
      mul_nonneg (inv_nonneg.mpr hp.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith [hbound (N - M)]

/-- Any nonnegative sequence with polynomial decay `μ k ≤ c₀ * (k + 1) ^ (-(2 * α))` (`1 / 2 < α`)
is summable. -/
theorem summable_of_poly_decay {μ : ℕ → ℝ} {c₀ α : ℝ} (hα : 1 / 2 < α)
    (hμ_nn : ∀ k, 0 ≤ μ k) (hμ : ∀ k : ℕ, μ k ≤ c₀ * ((k + 1 : ℝ) ^ (-(2 * α)))) :
    Summable μ :=
  Summable.of_nonneg_of_le hμ_nn hμ ((summable_nat_add_one_rpow_neg hα).mul_left c₀)

/-- Direct polynomial-decay bound on Mercer kernel complexity: if `1 / 2 < α`, `0 < c₀`, and
`0 ≤ μ k ≤ c₀ * (k + 1) ^ (-(2 * α))` for all `k`, then for every `0 < r`,
`kernelComplexity μ 1 r ≤ (2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α)) * r ^ (2 - 1 / α)`. -/
theorem kernelComplexity_le_of_poly_decay {μ : ℕ → ℝ} {c₀ α r : ℝ} (hα : 1 / 2 < α)
    (hc₀ : 0 < c₀) (hr : 0 < r) (hμ_nn : ∀ k, 0 ≤ μ k)
    (hμ : ∀ k : ℕ, μ k ≤ c₀ * ((k + 1 : ℝ) ^ (-(2 * α)))) :
    kernelComplexity μ 1 r ≤
      ((2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α))) * r ^ (2 - 1 / α) := by
  have hμ_sum : Summable μ := summable_of_poly_decay hα hμ_nn hμ
  have h2α_pos : 0 < 2 * α := by linarith
  have hp_pos : 0 < 2 * α - 1 := by linarith
  set u : ℝ := (c₀ / r ^ 2) ^ (1 / (2 * α))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu_id : u * r ^ 2 = c₀ ^ (1 / (2 * α)) * r ^ (2 - 1 / α) := by
    have hr2 : (r ^ 2) ^ (-(1 / (2 * α))) = r ^ (-(1 / α)) := by
      rw [show r ^ 2 = r ^ (2 : ℝ) from (Real.rpow_two r).symm, ← Real.rpow_mul hr.le]
      congr 1; field_simp [h2α_pos.ne']
    calc u * r ^ 2
        = (c₀ ^ (1 / (2 * α)) / (r ^ 2) ^ (1 / (2 * α))) * r ^ 2 := by
          simp only [u]; rw [Real.div_rpow hc₀.le (sq_nonneg r)]
      _ = c₀ ^ (1 / (2 * α)) * ((r ^ 2) ^ (-(1 / (2 * α))) * r ^ (2 : ℝ)) := by
          rw [Real.rpow_neg (sq_nonneg r), Real.rpow_two]; ring
      _ = c₀ ^ (1 / (2 * α)) * (r ^ (-(1 / α)) * r ^ (2 : ℝ)) := by rw [hr2]
      _ = c₀ ^ (1 / (2 * α)) * r ^ (2 - 1 / α) := by rw [← Real.rpow_add hr]; congr 2; ring
  rw [mul_assoc, ← hu_id]
  rcases lt_or_ge u 1 with hu_lt | hu_ge
  · have hratio_lt : c₀ / r ^ 2 < 1 := by
      by_contra hge; push Not at hge
      linarith [Real.one_le_rpow hge (by positivity : 0 ≤ 1 / (2 * α))]
    have hratio_le_u : c₀ / r ^ 2 ≤ u := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (by positivity : 0 < c₀ / r ^ 2) hratio_lt.le ((div_le_one h2α_pos).mpr (by linarith))
    have hc₀_le : c₀ ≤ u * r ^ 2 := (div_le_iff₀ (sq_pos_of_pos hr)).mp hratio_le_u
    have hfull_sum : ∑' k : ℕ, ((k + 1 : ℝ)) ^ (-(2 * α)) ≤ 1 + (2 * α - 1)⁻¹ := by
      rw [tsum_eq_sum_range_add_tsum_ite
        (fun k ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) _)
        (summable_nat_add_one_rpow_neg hα) 1]
      have htail := tsum_ite_rpow_neg_le hα (M := 1) le_rfl
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Real.one_rpow, Nat.cast_one,
        mul_one] at htail ⊢
      linarith
    have htsum_μ : (∑' k : ℕ, μ k) ≤ c₀ * (1 + (2 * α - 1)⁻¹) :=
      (hμ_sum.tsum_le_tsum hμ ((summable_nat_add_one_rpow_neg hα).mul_left c₀)).trans
        (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hfull_sum hc₀.le)
    calc kernelComplexity μ 1 r
        ≤ (∑' k : ℕ, μ k) * 1 ^ 2 := kernelComplexity_le_tsum_mul_sq hμ_nn hμ_sum 1 r
      _ ≤ c₀ * (1 + (2 * α - 1)⁻¹) := by simpa using htsum_μ
      _ ≤ (u * r ^ 2) * (1 + (2 * α - 1)⁻¹) := mul_le_mul_of_nonneg_right hc₀_le (by positivity)
      _ ≤ (2 + (2 * α - 1)⁻¹) * (u * r ^ 2) := by nlinarith [mul_pos hu_pos (sq_pos_of_pos hr)]
  · set M : ℕ := Nat.ceil u
    have hM_ge_u : u ≤ (M : ℝ) := Nat.le_ceil u
    have hM_ge1 : 1 ≤ M := by exact_mod_cast hu_ge.trans hM_ge_u
    have hM_lt : (M : ℝ) ≤ 2 * u := by linarith [Nat.ceil_lt_add_one hu_pos.le]
    have hmin_nn : ∀ k, 0 ≤ min (r ^ 2) (μ k * 1 ^ 2) := fun k ↦
      le_min (sq_nonneg r) (mul_nonneg (hμ_nn k) (sq_nonneg 1))
    have hsum_min := summable_min_sq_mul hμ_nn hμ_sum 1 r
    rw [kernelComplexity_def, tsum_eq_sum_range_add_tsum_ite hmin_nn hsum_min M]
    have hhead : ∑ k ∈ Finset.range M, min (r ^ 2) (μ k * 1 ^ 2) ≤ 2 * (u * r ^ 2) := by
      calc ∑ k ∈ Finset.range M, min (r ^ 2) (μ k * 1 ^ 2)
          ≤ ∑ _k ∈ Finset.range M, r ^ 2 := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ = (M : ℝ) * r ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * u) * r ^ 2 := mul_le_mul_of_nonneg_right hM_lt (sq_nonneg r)
        _ = 2 * (u * r ^ 2) := by ring
    have htail_min_sum := summable_ite_ge hmin_nn hsum_min M
    have htail_poly_sum :=
      (summable_ite_ge (fun k ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) _)
        (summable_nat_add_one_rpow_neg hα) M).mul_left c₀
    have hcu : c₀ * u ^ (-(2 * α - 1)) = u * r ^ 2 := by
      have hu2α : u ^ (2 * α) = c₀ / r ^ 2 := by
        simp only [u, one_div]; exact Real.rpow_inv_rpow (by positivity) h2α_pos.ne'
      have hneg : u ^ (-(2 * α - 1)) = u * (u ^ (2 * α))⁻¹ := by
        rw [← Real.rpow_neg hu_pos.le, ← Real.rpow_one_add' hu_pos.le (by linarith)]
        congr 1; ring
      rw [hneg, hu2α]; field_simp [hc₀.ne', hr.ne']
    have htail : (∑' k : ℕ, if M ≤ k then min (r ^ 2) (μ k * 1 ^ 2) else 0) ≤
        (2 * α - 1)⁻¹ * (u * r ^ 2) := by
      calc (∑' k : ℕ, if M ≤ k then min (r ^ 2) (μ k * 1 ^ 2) else 0)
          ≤ ∑' k : ℕ, c₀ * (if M ≤ k then ((k + 1 : ℝ)) ^ (-(2 * α)) else 0) :=
            htail_min_sum.tsum_le_tsum (fun k ↦ by
              split_ifs
              · exact (min_le_right _ _).trans (by simpa using hμ k)
              · simp) htail_poly_sum
        _ = c₀ * ∑' k : ℕ, if M ≤ k then ((k + 1 : ℝ)) ^ (-(2 * α)) else 0 := tsum_mul_left
        _ ≤ c₀ * ((2 * α - 1)⁻¹ * (M : ℝ) ^ (-(2 * α - 1))) :=
            mul_le_mul_of_nonneg_left (tsum_ite_rpow_neg_le hα hM_ge1) hc₀.le
        _ ≤ c₀ * ((2 * α - 1)⁻¹ * u ^ (-(2 * α - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hu_pos hM_ge_u (by linarith))
              (inv_nonneg.mpr hp_pos.le)) hc₀.le
        _ = (2 * α - 1)⁻¹ * (u * r ^ 2) := by rw [← mul_assoc, mul_comm c₀, mul_assoc, hcu]
    calc (∑ k ∈ Finset.range M, min (r ^ 2) (μ k * 1 ^ 2)) +
            (∑' k : ℕ, if M ≤ k then min (r ^ 2) (μ k * 1 ^ 2) else 0)
        ≤ 2 * (u * r ^ 2) + (2 * α - 1)⁻¹ * (u * r ^ 2) := add_le_add hhead htail
      _ = (2 + (2 * α - 1)⁻¹) * (u * r ^ 2) := by ring

/-- Spectral trace vs. unit-radius kernel complexity:
`∑' k, μ k / (μ k + δ ^ 2) ≤ kernelComplexity μ 1 δ / δ ^ 2`. -/
theorem tsum_eigenvalue_div_add_le_kernelComplexity_div {μ : ℕ → ℝ} (hμ_nn : ∀ k, 0 ≤ μ k)
    (hμ_sum : Summable μ) {δ : ℝ} (hδ : 0 < δ) :
    (∑' k : ℕ, μ k / (μ k + δ ^ 2)) ≤ kernelComplexity μ 1 δ / δ ^ 2 := by
  have hsum := summable_eigenvalue_div_add hμ_nn hμ_sum hδ
  rw [kernelComplexity_def, ← tsum_div_const]
  refine hsum.tsum_le_tsum (fun k ↦ ?_) ((summable_min_sq_mul hμ_nn hμ_sum 1 δ).div_const (δ ^ 2))
  have hden : 0 < μ k + δ ^ 2 := by linarith [hμ_nn k, sq_pos_of_pos hδ]
  rw [le_div_iff₀ (sq_pos_of_pos hδ), le_min_iff]
  refine ⟨?_, ?_⟩
  · have h1 : μ k / (μ k + δ ^ 2) ≤ 1 := (div_le_one hden).mpr (by linarith [sq_pos_of_pos hδ])
    nlinarith [sq_pos_of_pos hδ]
  · rw [one_pow, mul_one, div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith [hμ_nn k]

/-- Direct polynomial-decay effective-dimension trace bound: if `1 / 2 < α`, `0 < c₀`, and
`0 ≤ μ k ≤ c₀ * (k + 1) ^ (-(2 * α))`, then for all `0 < δ`,
`∑' k, μ k / (μ k + δ ^ 2) ≤ (2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α)) * δ ^ (-(1 / α))`. -/
theorem tsum_div_add_le_of_poly_decay {μ : ℕ → ℝ} {c₀ α δ : ℝ} (hα : 1 / 2 < α) (hc₀ : 0 < c₀)
    (hδ : 0 < δ) (hμ_nn : ∀ k, 0 ≤ μ k)
    (hμ : ∀ k : ℕ, μ k ≤ c₀ * ((k + 1 : ℝ) ^ (-(2 * α)))) :
    (∑' k : ℕ, μ k / (μ k + δ ^ 2)) ≤
      ((2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α))) * δ ^ (-(1 / α)) := by
  have hμ_sum := summable_of_poly_decay hα hμ_nn hμ
  have hpow : δ ^ (2 - 1 / α) / δ ^ 2 = δ ^ (-(1 / α)) := by
    rw [show δ ^ 2 = δ ^ (2 : ℝ) from (Real.rpow_two δ).symm, ← Real.rpow_sub hδ]; congr 1; ring
  calc (∑' k : ℕ, μ k / (μ k + δ ^ 2))
      ≤ kernelComplexity μ 1 δ / δ ^ 2 :=
        tsum_eigenvalue_div_add_le_kernelComplexity_div hμ_nn hμ_sum hδ
    _ ≤ (((2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α))) * δ ^ (2 - 1 / α)) / δ ^ 2 :=
        div_le_div_of_nonneg_right (kernelComplexity_le_of_poly_decay hα hc₀ hδ hμ_nn hμ)
          (sq_nonneg δ)
    _ = ((2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α))) * δ ^ (-(1 / α)) := by
        rw [mul_div_assoc, hpow]

end KernelComplexity

section MercerLocalization

private lemma eq_zero_of_inMercerEllipsoid_zero {μ θ : ℕ → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    (hθ : InMercerEllipsoid μ 0 θ) (k : ℕ) : θ k = 0 := by
  by_cases h0 : μ k = 0
  · exact hθ.eq_zero_of_eigenvalue_eq_zero h0
  · have htsum0 : ∑' j : ℕ, θ j ^ 2 / μ j = 0 :=
      le_antisymm (by simpa using hθ.tsum_div_le)
        (_root_.tsum_nonneg fun j ↦ div_nonneg (sq_nonneg _) (hμ j))
    have hk0 : θ k ^ 2 / μ k = 0 := le_antisymm
      ((hθ.summable_div.le_tsum k fun j _ ↦ div_nonneg (sq_nonneg _) (hμ j)).trans_eq htsum0)
      (div_nonneg (sq_nonneg _) (hμ k))
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hk0).resolve_right h0)

/-- **Mercer ellipsoid localization bound (weighted `ℓ²` ratio)**: if `∀ k, 0 ≤ μ k`, `0 < r`,
`0 ≤ R`, `InMercerEllipsoid μ (3 * R) θ`, `Summable (fun k ↦ θ k ^ 2)`, and
`∑' k, θ k ^ 2 ≤ r ^ 2`, then `fun k ↦ θ k ^ 2 / min (r ^ 2) (μ k * R ^ 2)` is summable and its
series is at most `10`. -/
theorem tsum_sq_div_min_le_of_l2_and_mercer {μ θ : ℕ → ℝ} {R r : ℝ} (hμ : ∀ k, 0 ≤ μ k)
    (hr : 0 < r) (hR : 0 ≤ R) (hθ : InMercerEllipsoid μ (3 * R) θ)
    (hsum_sq : Summable (fun k : ℕ ↦ θ k ^ 2)) (hl2 : (∑' k : ℕ, θ k ^ 2) ≤ r ^ 2) :
    Summable (fun k : ℕ ↦ θ k ^ 2 / min (r ^ 2) (μ k * R ^ 2)) ∧
      (∑' k : ℕ, θ k ^ 2 / min (r ^ 2) (μ k * R ^ 2)) ≤ 10 := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hfun : ∀ k : ℕ, θ k ^ 2 / min (r ^ 2) (μ k * (0 : ℝ) ^ 2) = 0 := fun k ↦ by
      simp [eq_zero_of_inMercerEllipsoid_zero hμ (by simpa using hθ) k]
    simp only [hfun, tsum_zero]
    exact ⟨summable_zero, by norm_num⟩
  · have hpw : ∀ k : ℕ, θ k ^ 2 / min (r ^ 2) (μ k * R ^ 2) ≤
        θ k ^ 2 / r ^ 2 + (θ k ^ 2 / μ k) / R ^ 2 := fun k ↦ by
      by_cases h0 : μ k = 0
      · simp [hθ.eq_zero_of_eigenvalue_eq_zero h0]
      · rcases min_choice (r ^ 2) (μ k * R ^ 2) with h1 | h2
        · rw [h1]; linarith [div_nonneg (div_nonneg (sq_nonneg (θ k)) (hμ k)) (sq_nonneg R)]
        · rw [h2, div_div]; linarith [div_nonneg (sq_nonneg (θ k)) (sq_nonneg r)]
    have hrhs_sum : Summable (fun k : ℕ ↦ θ k ^ 2 / r ^ 2 + (θ k ^ 2 / μ k) / R ^ 2) :=
      (hsum_sq.div_const (r ^ 2)).add (hθ.summable_div.div_const (R ^ 2))
    have hsum : Summable (fun k : ℕ ↦ θ k ^ 2 / min (r ^ 2) (μ k * R ^ 2)) :=
      Summable.of_nonneg_of_le
        (fun k ↦ div_nonneg (sq_nonneg _) (le_min (sq_nonneg r) (mul_nonneg (hμ k) (sq_nonneg R))))
        hpw hrhs_sum
    refine ⟨hsum, ?_⟩
    have hle1 : (∑' k : ℕ, θ k ^ 2) / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr hl2
    have hle2 : (∑' k : ℕ, θ k ^ 2 / μ k) / R ^ 2 ≤ 9 := by
      rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
      have h9 : (3 * R) ^ 2 = 9 * R ^ 2 := by ring
      linarith [hθ.tsum_div_le]
    calc (∑' k : ℕ, θ k ^ 2 / min (r ^ 2) (μ k * R ^ 2))
        ≤ ∑' k : ℕ, (θ k ^ 2 / r ^ 2 + (θ k ^ 2 / μ k) / R ^ 2) :=
          hsum.tsum_le_tsum hpw hrhs_sum
      _ = (∑' k : ℕ, θ k ^ 2) / r ^ 2 + (∑' k : ℕ, θ k ^ 2 / μ k) / R ^ 2 := by
          rw [(hsum_sq.div_const _).tsum_add (hθ.summable_div.div_const _),
            tsum_div_const, tsum_div_const]
      _ ≤ 10 := by linarith

/-- **Mercer ellipsoid localization bound (inner-product series)**: under the hypotheses of
`tsum_sq_div_min_le_of_l2_and_mercer` plus `Summable μ` and `∀ k, |φ k| ≤ 1`,
`fun k ↦ θ k * φ k` is summable and `|∑' k, θ k * φ k| ≤ √(10 * kernelComplexity μ R r)`. -/
theorem abs_tsum_mul_le_sqrt_ten_mul_kernelComplexity {μ θ φ : ℕ → ℝ} {R r : ℝ}
    (hμ_nn : ∀ k, 0 ≤ μ k) (hμ_sum : Summable μ) (hr : 0 < r) (hR : 0 ≤ R)
    (hθ : InMercerEllipsoid μ (3 * R) θ) (hsum_sq : Summable (fun k : ℕ ↦ θ k ^ 2))
    (hl2 : (∑' k : ℕ, θ k ^ 2) ≤ r ^ 2) (hφ : ∀ k : ℕ, |φ k| ≤ 1) :
    Summable (fun k : ℕ ↦ θ k * φ k) ∧
      |∑' k : ℕ, θ k * φ k| ≤ Real.sqrt (10 * kernelComplexity μ R r) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hfun : ∀ k : ℕ, θ k * φ k = 0 := fun k ↦ by
      simp [eq_zero_of_inMercerEllipsoid_zero hμ_nn (by simpa using hθ) k]
    simp only [hfun, tsum_zero, abs_zero]
    exact ⟨summable_zero, Real.sqrt_nonneg _⟩
  · obtain ⟨ha_sum, ha_le⟩ := tsum_sq_div_min_le_of_l2_and_mercer hμ_nn hr hR_pos.le hθ hsum_sq hl2
    have hb_sum := summable_min_sq_mul hμ_nn hμ_sum R r
    let a : ℕ → ℝ := fun k ↦ θ k ^ 2 / min (r ^ 2) (μ k * R ^ 2)
    let b : ℕ → ℝ := fun k ↦ min (r ^ 2) (μ k * R ^ 2)
    have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ le_min (sq_nonneg r) (mul_nonneg (hμ_nn k) (sq_nonneg R))
    have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ div_nonneg (sq_nonneg _) (hb_nn k)
    have hfact : ∀ k, |θ k| = Real.sqrt (a k) * Real.sqrt (b k) := fun k ↦ by
      by_cases h0 : μ k = 0
      · simp [a, b, hθ.eq_zero_of_eigenvalue_eq_zero h0]
      · have hb_pos : 0 < b k := lt_min (sq_pos_of_pos hr)
          (mul_pos (lt_of_le_of_ne (hμ_nn k) (Ne.symm h0)) (sq_pos_of_pos hR_pos))
        rw [← Real.sqrt_mul (ha_nn k), show a k * b k = θ k ^ 2 from div_mul_cancel₀ _ hb_pos.ne',
          Real.sqrt_sq_eq_abs]
    have habs_sum : Summable (fun k : ℕ ↦ |θ k|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
        rw [hfact k]
        nlinarith [sq_nonneg (Real.sqrt (a k) - Real.sqrt (b k)),
          Real.sq_sqrt (ha_nn k), Real.sq_sqrt (hb_nn k)]) ((ha_sum.add hb_sum).div_const 2)
    have hmul_abs_sum : Summable (fun k : ℕ ↦ |θ k * φ k|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun k ↦ by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hφ k)) habs_sum
    refine ⟨hmul_abs_sum.of_abs, ?_⟩
    have hcs_sq : (∑' k : ℕ, |θ k|) ^ 2 ≤ 10 * kernelComplexity μ R r := by
      refine le_of_tendsto (habs_sum.hasSum.tendsto_sum_nat.pow 2) (Eventually.of_forall fun N ↦ ?_)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun k ↦ Real.sqrt (a k)) (fun k ↦ Real.sqrt (b k))
      rw [Finset.sum_congr rfl fun k _ ↦ (hfact k).symm] at hcs
      have hr1 : ∑ k ∈ Finset.range N, Real.sqrt (a k) ^ 2 ≤ 10 := by
        rw [Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (ha_nn k)]
        exact (ha_sum.sum_le_tsum _ fun k _ ↦ ha_nn k).trans ha_le
      have hr2 : ∑ k ∈ Finset.range N, Real.sqrt (b k) ^ 2 ≤ kernelComplexity μ R r := by
        rw [kernelComplexity_def, Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hb_nn k)]
        exact hb_sum.sum_le_tsum _ fun k _ ↦ hb_nn k
      exact hcs.trans (mul_le_mul hr1 hr2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num))
    have hnorm_le : |∑' k : ℕ, θ k * φ k| ≤ ∑' k : ℕ, |θ k * φ k| := by
      have h := norm_tsum_le_tsum_norm (f := fun k : ℕ ↦ θ k * φ k)
        (by simpa only [Real.norm_eq_abs] using hmul_abs_sum)
      simpa only [Real.norm_eq_abs] using h
    have habs_le : |∑' k : ℕ, θ k * φ k| ≤ ∑' k : ℕ, |θ k| :=
      hnorm_le.trans (hmul_abs_sum.tsum_le_tsum
        (fun k ↦ by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hφ k)) habs_sum)
    exact habs_le.trans (Real.le_sqrt_of_sq_le hcs_sq)

end MercerLocalization

/-! ### Concrete Non-Vacuity, Non-Tautology, and Sharpness Witnesses -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Concrete nontrivial weighted-KRR witness on `EuclideanSpace ℝ (Fin 2)`: with `polyKernel 1 1 2`,
samples `![0, 0]`, targets `![!₂[1, 0], !₂[0, 0]]`, and unequal weights `w = ![3, 1]` at `lam = 1`,
the weighted estimator evaluates to `!₂[1 / 2, 0]` whereas unweighted KRR evaluates to
`!₂[1 / 4, 0]`, strictly changing the estimator and strictly decreasing the weighted objective. -/
theorem exists_weightedKrrEstimator_ne_krrEstimator_finTwo :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (w : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (y : Fin 2 → EuclideanSpace ℝ (Fin 2)) (hlam : (0 : ℝ) < 1),
      weightedKrrEstimator H w hw x y hlam 0 = !₂[1 / 2, 0] ∧
      krrEstimator H x y hlam 0 = !₂[1 / 4, 0] ∧
      weightedKrrEstimator H w hw x y hlam ≠ krrEstimator H x y hlam ∧
      weightedKrrObjective H w x y 1 (weightedKrrEstimator H w hw x y hlam) <
        weightedKrrObjective H w x y 1 (krrEstimator H x y hlam) := by
  obtain ⟨H, _, _, _, _, hk⟩ := exists_scalarId_polyKernel_witness
  let w : Fin 2 → ℝ := ![3, 1]
  have hw : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  let x : Fin 2 → E2 := ![0, 0]
  let y : Fin 2 → E2 := ![!₂[1, 0], !₂[0, 0]]
  have hker0 : ∀ v : E2, kerFun H (0 : E2) v 0 = v := fun v ↦ by
    rw [kerFun_apply, (isScalarIdKernel_iff H _).mp hk 0 0,
      show polyKernel (E := E2) 1 1 2 0 0 = 1 by simp [polyKernel_apply], one_smul, id_apply]
  have hcand_w : weightedKrrEstimator H w hw x y zero_lt_one = kerFun H 0 !₂[1 / 2, 0] := by
    symm; refine eq_weightedKrrEstimator_of_normal_eq H w hw x y zero_lt_one ?_
    rw [weightedEmpiricalCovOp_apply, weightedEmpiricalRHS_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, w, x, y, hker0,
      Nat.cast_ofNat, one_smul, ← map_smul, ← map_add]
    congr 1; ext i; fin_cases i <;> norm_num
  have hcand_u : krrEstimator H x y zero_lt_one = kerFun H 0 !₂[1 / 4, 0] := by
    symm; refine eq_krrEstimator_of_normal_eq H x y zero_lt_one ?_
    rw [empiricalCovOp_apply, empiricalRHS_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, x, y, hker0,
      Nat.cast_ofNat, one_smul, ← map_smul, ← map_add]
    congr 1; ext i; fin_cases i <;> norm_num
  have hne : weightedKrrEstimator H w hw x y zero_lt_one ≠ krrEstimator H x y zero_lt_one := by
    intro heq
    have h0 := congrArg (fun f : H ↦ f 0 0) heq
    rw [hcand_w, hcand_u, hker0, hker0] at h0; norm_num at h0
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, w, hw, x, y, zero_lt_one,
    by rw [hcand_w, hker0], by rw [hcand_u, hker0], hne,
    weightedKrrObjective_lt_of_ne_weightedKrrEstimator H w hw x y zero_lt_one hne.symm⟩

/-- Positive infinite-rank regularity witness: `k ↦ (1 / 2 : ℝ) ^ k` is `1`-regular. -/
theorem isRegularEigenvalues_half_pow :
    IsRegularEigenvalues (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 1 := by
  have hμ := isMercerEigenvalueSeq_half_pow
  refine ⟨hμ, zero_lt_one, fun δ hδ ↦ ?_⟩
  set d := criticalDim (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) δ
  have hd1 : 1 ≤ d := one_le_criticalDim hμ hδ
  have hle_δ : (1 / 2 : ℝ) ^ (d - 1) ≤ δ ^ 2 := eigenvalue_criticalDim_sub_one_le hμ hδ
  have hgeom : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have htail_eq :
      (∑' k : ℕ, if d ≤ k then (1 / 2 : ℝ) ^ k else 0) = (1 / 2 : ℝ) ^ (d - 1) := by
    have hsum_ite := summable_ite_ge hμ.nonneg hμ.summable d
    have hshift : (∑' k : ℕ, if d ≤ k then (1 / 2 : ℝ) ^ k else 0) =
        ∑' m : ℕ, (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m := by
      rw [← hsum_ite.sum_add_tsum_nat_add d,
        Finset.sum_eq_zero fun k hk ↦ by rw [Finset.mem_range] at hk; simp [show ¬d ≤ k by omega],
        zero_add]
      refine tsum_congr fun m ↦ ?_
      simp only [Nat.le_add_left d m, ↓reduceIte, pow_add, mul_comm]
    rw [hshift, tsum_mul_left, hgeom]
    nth_rw 1 [show d = (d - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [htail_eq]
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  nlinarith [sq_nonneg δ]

/-- Positive finite-rank regularity witness: `k ↦ if k < 1 then 1 else 0` is `c`-regular for all
`0 < c`. -/
theorem isRegularEigenvalues_finRank_one {c : ℝ} (hc : 0 < c) :
    IsRegularEigenvalues (fun k : ℕ ↦ if k < 1 then (1 : ℝ) else 0) c := by
  have hμ : IsMercerEigenvalueSeq (fun k : ℕ ↦ if k < 1 then (1 : ℝ) else 0) :=
    (isMercerEigenvalueSeq_def _).mpr
      ⟨fun k ↦ by split_ifs <;> norm_num,
        fun a b hab ↦ by dsimp only; split_ifs <;> linarith,
        summable_of_ne_finset_zero (s := Finset.range 1) fun k hk ↦ by
          rw [Finset.mem_range] at hk; simp [hk]⟩
  exact isRegularEigenvalues_of_finiteRank hμ (D := 1) (fun k hk ↦ by simp [show ¬k < 1 by omega])
    hc (by simpa using hc.le)

/-- Sharpness witness for `isRegularEigenvalues_of_finiteRank`: `k ↦ if k < 2 then 1 else 0`
fails `IsRegularEigenvalues` at `c = 1 / 2`. -/
theorem not_isRegularEigenvalues_finRank_two_half :
    ¬ IsRegularEigenvalues (fun k : ℕ ↦ if k < 2 then (1 : ℝ) else 0) (1 / 2) := by
  intro hreg
  let μ : ℕ → ℝ := fun k ↦ if k < 2 then 1 else 0
  have hd : criticalDim μ 1 = 1 := le_antisymm
    (by rw [criticalDim_def]; exact Nat.sInf_le ⟨le_rfl, by simp [μ]⟩)
    (one_le_criticalDim hreg.isMercer zero_lt_one)
  have htail := hreg.tail_le zero_lt_one
  rw [hd] at htail
  have hsum : (∑' k : ℕ, if 1 ≤ k then μ k else 0) = 1 := by
    rw [tsum_eq_sum (s := ({1} : Finset ℕ)) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk
      split_ifs with h1
      · simp [μ]; omega
      · rfl]
    simp [μ]
  rw [hsum] at htail; norm_num at htail

/-- Negative regularity witness: the harmonic sequence fails `IsRegularEigenvalues` for all `c`. -/
theorem not_isRegularEigenvalues_harmonic (c : ℝ) :
    ¬ IsRegularEigenvalues (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) c :=
  fun h ↦ not_isMercerEigenvalueSeq_harmonic h.isMercer

/-- Non-tautology witness: there exists a genuine Mercer eigenvalue sequence `μ` failing
`IsRegularEigenvalues μ c` for every `c : ℝ`. -/
theorem exists_isMercerEigenvalueSeq_not_isRegularEigenvalues :
    ∃ μ : ℕ → ℝ, IsMercerEigenvalueSeq μ ∧ ∀ c : ℝ, ¬ IsRegularEigenvalues μ c := by
  let s : ℕ → ℕ := fun k ↦ (Nat.sqrt (Nat.log 2 k) + 1) ^ 2
  let μ : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ s k
  have hs_mono : Monotone s := fun a b hab ↦
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.log_mono_right hab)) 1) 2
  have hμ_nn : ∀ k, 0 ≤ μ k := fun _ ↦ by positivity
  have hμ_anti : Antitone μ := fun a b hab ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hs_mono hab)
  have hμ_sum : Summable μ := by
    rw [← summable_nat_add_iff 1]
    have hinv : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr
        (Real.summable_nat_pow_inv.mpr one_lt_two)
    refine Summable.of_nonneg_of_le (fun _ ↦ hμ_nn _) (fun k ↦ ?_) hinv
    have hsq : Nat.log 2 (k + 1) + 1 ≤ s (k + 1) := by
      have hlt := Nat.lt_succ_sqrt (Nat.log 2 (k + 1)); dsimp only [s]; nlinarith
    have hpow : k + 1 ≤ 2 ^ s (k + 1) :=
      (Nat.lt_pow_succ_log_self one_lt_two (k + 1)).le.trans
        (Nat.pow_le_pow_right (by norm_num) hsq)
    have hreal : (((k + 1 : ℕ) : ℝ) ^ 2) ≤ (4 : ℝ) ^ s (k + 1) := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ s (k + 1) := by exact_mod_cast hpow
      calc (((k + 1 : ℕ) : ℝ) ^ 2) ≤ ((2 : ℝ) ^ s (k + 1)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = (4 : ℝ) ^ s (k + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simpa only [μ, one_div, inv_pow] using inv_anti₀ (by positivity) hreal
  refine ⟨μ, (isMercerEigenvalueSeq_def μ).mpr ⟨hμ_nn, hμ_anti, hμ_sum⟩, fun c hreg ↦ ?_⟩
  let m : ℕ := Nat.floor (max c 0) + 1
  set δ : ℝ := (1 / 2 : ℝ) ^ ((m + 1) ^ 2)
  have hδ : 0 < δ := by positivity
  have hδ_sq : δ ^ 2 = (1 / 4 : ℝ) ^ ((m + 1) ^ 2) := by
    dsimp only [δ]; rw [← pow_mul, mul_comm ((m + 1) ^ 2) 2, pow_mul]; norm_num
  have hs_start : s (2 ^ (m ^ 2)) = (m + 1) ^ 2 := by
    dsimp only [s]; rw [Nat.log_pow one_lt_two, Nat.sqrt_eq']
  have hd_le : criticalDim μ δ ≤ 2 ^ (m ^ 2) + 1 := by
    rw [criticalDim_def]
    exact Nat.sInf_le ⟨Nat.succ_le_succ (Nat.zero_le _), by
      simpa only [Nat.add_sub_cancel, μ, hs_start, hδ_sq] using le_rfl⟩
  let I := Finset.Ico (2 ^ (m ^ 2) + 1) (2 ^ ((m + 1) ^ 2))
  have htail_ge : (I.card : ℝ) * δ ^ 2 ≤ ∑' k : ℕ, if criticalDim μ δ ≤ k then μ k else 0 := by
    have hsum_ite := summable_ite_ge hμ_nn hμ_sum (criticalDim μ δ)
    have hterm : ∀ k ∈ I, δ ^ 2 ≤ (if criticalDim μ δ ≤ k then μ k else 0) := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      simp only [hd_le.trans hk.1, ↓reduceIte, hδ_sq]
      have hkne : k ≠ 0 := Nat.ne_of_gt ((Nat.succ_pos _).trans_le hk.1)
      have hsqrt_le : Nat.sqrt (Nat.log 2 k) ≤ m := by
        have hlt : Nat.sqrt (Nat.log 2 k) < m + 1 := Nat.sqrt_lt'.mpr
          (by simpa [sq] using Nat.log_lt_of_lt_pow hkne hk.2)
        omega
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.pow_le_pow_left (Nat.add_le_add_right hsqrt_le 1) 2)
    calc (I.card : ℝ) * δ ^ 2 = ∑ _k ∈ I, δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ I, (if criticalDim μ δ ≤ k then μ k else 0) := Finset.sum_le_sum hterm
      _ ≤ ∑' k : ℕ, if criticalDim μ δ ≤ k then μ k else 0 :=
          hsum_ite.sum_le_tsum I fun k _ ↦ by split_ifs <;> [exact hμ_nn k; exact le_rfl]
  have hle_c : (I.card : ℝ) ≤ c * ((2 ^ (m ^ 2) + 1 : ℕ) : ℝ) := by
    have hd_cast : (criticalDim μ δ : ℝ) ≤ ((2 ^ (m ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hd_le
    have hmul_le : c * (criticalDim μ δ : ℝ) * δ ^ 2 ≤ c * ((2 ^ (m ^ 2) + 1 : ℕ) : ℝ) * δ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_cast hreg.const_pos.le) (sq_nonneg δ)
    exact le_of_mul_le_mul_right ((htail_ge.trans (hreg.tail_le hδ)).trans hmul_le)
      (sq_pos_of_pos hδ)
  have hcard_ge : (2 ^ (2 * m) - 1) * (2 ^ (m ^ 2) + 1) ≤ I.card := by
    rw [Nat.card_Ico, Nat.sub_mul, one_mul]
    have hpow_eq : 2 ^ ((m + 1) ^ 2) = 2 ^ (2 * m) * (2 * 2 ^ (m ^ 2)) := by
      rw [show (m + 1) ^ 2 = 2 * m + (1 + m ^ 2) by ring, pow_add, pow_add, pow_one]
    exact Nat.sub_le_sub_right (by
      rw [hpow_eq]; exact Nat.mul_le_mul_left _ (by have := Nat.one_le_two_pow (n := m ^ 2); omega))
      _
  have hcard_real : ((2 ^ (2 * m) : ℝ) - 1) * ((2 ^ (m ^ 2) + 1 : ℕ) : ℝ) ≤ (I.card : ℝ) := by
    have hcast : (((2 ^ (2 * m) - 1) * (2 ^ (m ^ 2) + 1) : ℕ) : ℝ) ≤ (I.card : ℝ) := by
      exact_mod_cast hcard_ge
    simpa [Nat.cast_sub (Nat.one_le_two_pow (n := 2 * m))] using hcast
  have h2m_le : (2 ^ (2 * m) : ℝ) - 1 ≤ c :=
    le_of_mul_le_mul_right (hcard_real.trans hle_c) (by positivity)
  have hlt_pow_real : (2 * m : ℝ) < (2 ^ (2 * m) : ℝ) := by
    exact_mod_cast Nat.lt_two_pow_self (n := 2 * m)
  have hm_gt : max c 0 < (m : ℝ) := by
    simpa [m, Nat.cast_add] using Nat.lt_floor_add_one (max c 0)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (Nat.floor (max c 0)))
  linarith [le_max_left c 0]

end Witnesses

end RKHS
