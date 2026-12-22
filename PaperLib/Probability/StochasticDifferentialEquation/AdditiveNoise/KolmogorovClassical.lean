module

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovGenerator

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Smooth Classical Feynman–Kac Formula for Linear Kolmogorov Equations

This module proves the unconditional (under standard Lean axioms) smooth classical Feynman–Kac
theorem for the linear
Kolmogorov backward PDE on `(0, ∞) × ℝ^d` (`EuclideanSpace ℝ (Fin d)`):
`∂ₜ v(t, x) = ⟪∇_x v(t, x), φ₁(x)⟫ + ∑ i, ∑ j, A i j * (D²_x v(t, x)) i j`, `v(0, x) = φ₀(x)`,
where `A : Matrix (Fin d) (Fin d) ℝ` is positive semidefinite, `φ₁ : ℝ^d → ℝ^d` is globally
`K`-Lipschitz and `C²` with uniformly bounded second derivative, and `φ₀ : ℝ^d → ℝ` is `C²` with
uniformly bounded value, gradient, and Hessian.

## Main declarations

* `ProbabilityTheory.IsStandardBrownianVec.tendsto_generator_of_contDiff_two`: one-step
  infinitesimal generator limit
  `h⁻¹ * E[f(Φ_h(x)) - f(x)] → ⟪∇f(x), φ₁(x)⟫ + ∑_{i,j} A_{i,j} D²f(x)_{i,j}` as `h → 0⁺` for
  any `C²` test function `f` with uniformly bounded `f`, `Df`, and `D²f`.
* `IsStandardBrownianVec.continuousOn_fderiv_and_hessian_apply_integral_pathwiseFlow`: joint
  space-time continuity of the first and second directional spatial derivatives on `[0, ∞) × ℝ^d`.
* `ProbabilityTheory.IsStandardBrownianVec.hasDerivAt_integral_pathwiseFlow`: smooth classical
  Kolmogorov backward PDE identity (`HasDerivAt` in `t`) at every `t > 0` and `x ∈ ℝ^d`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Set Topology WithLp
open scoped ENNReal Gradient MatrixOrder NNReal Real

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Infinitesimal generator and smooth classical Kolmogorov backward PDE -/

section ClassicalKolmogorovPDE

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
  {W : ℝ → Ω → Euc(d)}

private lemma integral_toEuclideanLin_coord_eq_zero (hW : IsStandardBrownianVec W P)
    (B : Matrix (Fin d) (Fin d) ℝ) {h : ℝ} (hh : 0 ≤ h) (i : Fin d) :
    ∫ a, Matrix.toEuclideanLin B (W h a) i ∂P = 0 := by
  let v : ℝ≥0 := ⟨h * ∑ j : Fin d, B i j ^ 2,
    mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  have hlaw : HasLaw (fun a ↦ Matrix.toEuclideanLin B (W h a) i) (gaussianReal 0 v) P := by
    have hl := hW.hasLaw_toEuclideanLin_sub_coord B le_rfl hh i
    simpa only [hW.init_zero, sub_zero, v] using hl
  rw [hlaw.integral_eq, integral_id_gaussianReal]

private lemma integral_clm_toEuclideanLin_eq_zero (hW : IsStandardBrownianVec W P)
    (B : Matrix (Fin d) (Fin d) ℝ) {h : ℝ} (hh : 0 ≤ h) (L : Euc(d) →L[ℝ] ℝ) :
    ∫ a, L (Matrix.toEuclideanLin B (W h a)) ∂P = 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hexp : ∀ a, L (Matrix.toEuclideanLin B (W h a)) =
      ∑ i : Fin d, L (EuclideanSpace.single i 1) * Matrix.toEuclideanLin B (W h a) i := fun a ↦ by
    set v := Matrix.toEuclideanLin B (W h a)
    conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hexp]
  have hZ_int : Integrable (fun a ↦ Matrix.toEuclideanLin B (W h a)) P := by
    have hm : MemLp (fun a ↦ Matrix.toEuclideanLin B (W h a)) 1 P := by
      have hm0 := hW.memLp_toEuclideanLin_sub B le_rfl hh one_pos
      simpa [hW.init_zero] using hm0
    exact hm.integrable le_rfl
  have hint : ∀ i : Fin d, Integrable (fun a ↦
      L (EuclideanSpace.single i 1) * Matrix.toEuclideanLin B (W h a) i) P := fun i ↦ by
    have hi : Integrable (fun a ↦ Matrix.toEuclideanLin B (W h a) i) P :=
      (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).integrable_comp hZ_int
    exact hi.const_mul _
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, integral_toEuclideanLin_coord_eq_zero hW B hh i, mul_zero]

private lemma integral_diffSqrt_coord_mul_eq (hW : IsStandardBrownianVec W P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) {h : ℝ} (hh : 0 ≤ h) (i j : Fin d) :
    ∫ a, Matrix.toEuclideanLin (diffSqrt A) (W h a) i *
        Matrix.toEuclideanLin (diffSqrt A) (W h a) j ∂P = 2 * h * A i j := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let C : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  have hexp : ∀ a, Matrix.toEuclideanLin C (W h a) i * Matrix.toEuclideanLin C (W h a) j =
      ∑ k : Fin d, ∑ l : Fin d, C i k * C j l * (W h a k * W h a l) := fun a ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hmem : ∀ k : Fin d, MemLp (fun a ↦ W h a k) 2 P := fun k ↦
    ((hW.coord_preBrownian k).isGaussianProcess.hasGaussianLaw_eval ⟨h, hh⟩).memLp_two
  have hint_kl : ∀ k l : Fin d, Integrable (fun a ↦ W h a k * W h a l) P := fun k l ↦
    (hmem k).integrable_mul (hmem l)
  have hcongr_lhs : ∫ a, Matrix.toEuclideanLin C (W h a) i *
        Matrix.toEuclideanLin C (W h a) j ∂P =
      ∫ a, (∑ k : Fin d, ∑ l : Fin d, C i k * C j l * (W h a k * W h a l)) ∂P :=
    integral_congr_ae (.of_forall hexp)
  change ∫ a, Matrix.toEuclideanLin C (W h a) i * Matrix.toEuclideanLin C (W h a) j ∂P =
    2 * h * A i j
  rw [hcongr_lhs, integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ (hint_kl k l).const_mul _]
  have hterm : ∀ k : Fin d,
      ∫ a, (∑ l : Fin d, C i k * C j l * (W h a k * W h a l)) ∂P =
        C i k * C j k * h := fun k ↦ by
    rw [integral_finsetSum _ fun l _ ↦ (hint_kl k l).const_mul _, Finset.sum_eq_single k]
    · rw [integral_const_mul]
      have hcov : cov[fun ω ↦ W h ω k, fun ω ↦ W h ω k; P] = h := by
        have hc := (hW.coord_preBrownian k).covariance_eval ⟨h, hh⟩ ⟨h, hh⟩
        exact hc.trans (congrArg NNReal.toReal (min_self _))
      have hm : ∫ ω, W h ω k ∂P = 0 := by
        have hi := (hW.coord_preBrownian k).integral_eval ⟨h, hh⟩
        exact hi
      rw [covariance_eq_sub (hmem k) (hmem k), hm] at hcov
      have hsq : ∫ a, W h a k * W h a k ∂P = h := by
        simpa [sub_zero, mul_zero] using hcov
      rw [hsq]
    · intro l _ hlk
      rw [integral_const_mul]
      have hind : IndepFun (fun a ↦ W h a k) (fun a ↦ W h a l) P :=
        (hW.iIndepFun_coord_eval hh).indepFun hlk.symm
      have hm_k : ∫ a, W h a k ∂P = 0 := (hW.coord_preBrownian k).integral_eval ⟨h, hh⟩
      rw [hind.integral_fun_mul_eq_mul_integral
        (hmem k).aestronglyMeasurable (hmem l).aestronglyMeasurable, hm_k, zero_mul, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [hterm]
  have hmul : (∑ k : Fin d, C i k * C j k * h) = h * (C * Cᵀ) i j := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.transpose_apply]; ring
  rw [hmul, (diffSqrt_isSymm A).eq, diffSqrt_mul_self hA, Matrix.smul_apply, smul_eq_mul]; ring

private lemma integral_bilin_diffSqrt_eq (hW : IsStandardBrownianVec W P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) {h : ℝ} (hh : 0 ≤ h)
    (H : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ) :
    ∫ a, H (Matrix.toEuclideanLin (diffSqrt A) (W h a))
        (Matrix.toEuclideanLin (diffSqrt A) (W h a)) ∂P =
      2 * h * ∑ i : Fin d, ∑ j : Fin d,
        A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hexp : ∀ a, H (Matrix.toEuclideanLin (diffSqrt A) (W h a))
      (Matrix.toEuclideanLin (diffSqrt A) (W h a)) =
      ∑ i : Fin d, ∑ j : Fin d,
        H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          (Matrix.toEuclideanLin (diffSqrt A) (W h a) i *
            Matrix.toEuclideanLin (diffSqrt A) (W h a) j) := fun a ↦ by
    set v := Matrix.toEuclideanLin (diffSqrt A) (W h a)
    have hv1 : H v v = ∑ i : Fin d, v i * H (EuclideanSpace.single i 1) v := by
      have h1 : H v = ∑ i : Fin d, v i • H (EuclideanSpace.single i 1) := by
        conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul H (v i) (EuclideanSpace.single i 1)
      rw [h1, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul]
    rw [hv1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv2 : H (EuclideanSpace.single i 1) v =
        ∑ j : Fin d, v j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hv2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hZ_mem2 : MemLp (fun a ↦ Matrix.toEuclideanLin (diffSqrt A) (W h a)) 2 P := by
    have hm := hW.memLp_toEuclideanLin_sub (diffSqrt A) le_rfl hh two_pos
    simpa [hW.init_zero, ENNReal.ofReal_ofNat] using hm
  have hcoord_mem2 : ∀ i : Fin d,
      MemLp (fun a ↦ Matrix.toEuclideanLin (diffSqrt A) (W h a) i) 2 P := fun i ↦
    (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).comp_memLp' hZ_mem2
  have hint : ∀ i j : Fin d, Integrable (fun a ↦
      Matrix.toEuclideanLin (diffSqrt A) (W h a) i *
        Matrix.toEuclideanLin (diffSqrt A) (W h a) j) P := fun i j ↦
    (hcoord_mem2 i).integrable_mul (hcoord_mem2 j)
  rw [integral_congr_ae (.of_forall hexp),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint i j).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_diffSqrt_coord_mul_eq hW hA hh i j]; ring

/-- Short-time `L²`/`L³` moment bounds for the Brownian pathwise flow displacement and its drift
remainder at step `h`. -/
private structure ShortTimeFlowMoments (W : ℝ → Ω → Euc(d)) (P : Measure Ω)
    (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d)) (K : ℝ≥0) (x : Euc(d))
    (C_inc h : ℝ) : Prop where
  disp_mem2 : MemLp (fun a ↦ pathwiseFlow φ₁
    (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x h - x) 2 P
  disp_int3 : Integrable (fun a ↦ ‖pathwiseFlow φ₁
    (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x h - x‖ ^ 3) P
  rem_mem2 : MemLp (fun a ↦ (pathwiseFlow φ₁
    (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x h - x) -
    Matrix.toEuclideanLin (diffSqrt A) (W h a)) 2 P
  rem1_mem2 : MemLp (fun a ↦ ((pathwiseFlow φ₁
    (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x h - x) -
    Matrix.toEuclideanLin (diffSqrt A) (W h a)) - h • φ₁ x) 2 P
  disp_l2 : ∫ a, ‖pathwiseFlow φ₁
    (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x h - x‖ ^ 2 ∂P ≤ C_inc ^ 2 * h
  disp_l3 : ∫ a, ‖pathwiseFlow φ₁
    (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x h - x‖ ^ 3 ∂P ≤
    C_inc ^ 3 * h ^ (3 / (2 : ℝ))
  rem1_l1 : ∫ a, ‖((pathwiseFlow φ₁
    (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x h - x) -
    Matrix.toEuclideanLin (diffSqrt A) (W h a)) - h • φ₁ x‖ ∂P ≤
    K * C_inc * h ^ (3 / (2 : ℝ))
  rem_l2 : ∫ a, ‖(pathwiseFlow φ₁
    (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x h - x) -
    Matrix.toEuclideanLin (diffSqrt A) (W h a)‖ ^ 2 ∂P ≤
    2 * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2) * h ^ 2
  cross_l1 : ∫ a, ‖Matrix.toEuclideanLin (diffSqrt A) (W h a)‖ *
    ‖(pathwiseFlow φ₁
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x h - x) -
      Matrix.toEuclideanLin (diffSqrt A) (W h a)‖ ∂P ≤
    2 * √(2 * Matrix.trace A) * (‖φ₁ x‖ + K * C_inc) * h ^ (3 / (2 : ℝ))

/-- Short-time `L²` and `L³` moment bounds for the Brownian pathwise flow displacement and its
drift remainder on `s ∈ (0, 1]`. -/
private lemma short_time_flow_moment_bounds (hW : IsStandardBrownianVec W P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁) (x : Euc(d)) :
    ∃ C_inc ≥ 0, ∀ h ∈ Ioc (0 : ℝ) 1, ShortTimeFlowMoments W P A φ₁ K x C_inc h := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let Φ : ℝ → Ω → Euc(d) := fun s a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) x s
  have hΦ_proc : IsAdditiveNoiseProcess 1 (fun _ ↦ x) φ₁ id B W (fun r a ↦ Φ (max 0 r) a) := by
    rw [isAdditiveNoiseProcess_iff]
    refine ⟨fun a ↦ (continuous_pathwiseFlow φ₁
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
          (hW.continuous_path a)) x).continuousOn.comp
        (continuous_const.max continuous_id).continuousOn (mapsTo_univ _ _), fun r hr a ↦ ?_⟩
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    rw [max_eq_right hr.1]
    have heq := pathwiseFlow_eq_integral hφ₁_lip hBw x r
    simp only [hW.init_zero, map_zero, sub_zero] at heq
    refine heq.trans ?_; congr 2
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hr.1] at hu
      exact congrArg φ₁ (congrArg (Φ · a) (max_eq_right hu.1)).symm
  have hΦ_meas : Measurable (Function.uncurry fun s a ↦ Φ (max 0 s) a) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun a ↦ (continuous_pathwiseFlow φ₁
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
          (hW.continuous_path a)) x).comp
        (continuous_const.max continuous_id))
      (fun s ↦ IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁_lip B x (le_max_left 0 s))
  let σA : ℝ := √(2 * Matrix.trace A)
  have htr_B : Matrix.trace (Bᵀ * B) = 2 * Matrix.trace A := trace_transpose_mul_diffSqrt hA
  have hgrowth : ∀ y, ‖φ₁ y‖ ≤ ‖φ₁ 0‖ + K * ‖y‖ := fun y ↦ by
    have h1 := hφ₁_lip.norm_sub_le y 0; have h2 := norm_sub_norm_le (φ₁ y) (φ₁ 0)
    simp only [sub_zero] at h1; linarith
  let C3 : ℝ := (‖x‖ + ‖φ₁ 0‖ * 1 + √(max 1 (3 - 1)) * σA * 1) * Real.exp (K * 1)
  have hΦ_mem3 : ∀ s ∈ Icc (0 : ℝ) 1, MemLp (fun a ↦ ‖Φ s a‖) (ENNReal.ofReal 3) P := fun s hs ↦ by
    simpa [max_eq_right hs.1] using memLp_norm_of_isAdditiveNoiseProcess zero_le_one (norm_nonneg _)
      K.coe_nonneg (by norm_num : (1 : ℝ) ≤ 3) (memLp_const ‖x‖) hφ₁_lip.continuous.measurable
      hgrowth measurable_id (fun r hr ↦ ⟨hr.1, le_rfl⟩) hW hΦ_proc hΦ_meas hs
  have hΦ_lq3 : ∀ s ∈ Icc (0 : ℝ) 1, (∫ a, ‖Φ s a‖ ^ (3 : ℝ) ∂P) ^ (1 / (3 : ℝ)) ≤ C3 :=
    fun s hs ↦ by
      have hbd := rpow_integral_norm_le_exp_of_isAdditiveNoiseProcess zero_le_one (norm_nonneg _)
        K.coe_nonneg (by norm_num : (1 : ℝ) ≤ 3) (memLp_const ‖x‖) hφ₁_lip.continuous.measurable
        hgrowth measurable_id (fun r hr ↦ ⟨hr.1, le_rfl⟩) hW hΦ_proc hΦ_meas hs
      simp only [max_eq_right hs.1, integral_const, probReal_univ, one_smul, htr_B] at hbd
      have hnorm_q : (‖x‖ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) = ‖x‖ := by
        rw [← Real.rpow_mul (norm_nonneg x)]; norm_num
      rw [hnorm_q] at hbd
      have hs1 : √s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs.2
      exact hbd.trans (mul_le_mul (by
        have h1 := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg (φ₁ 0))
        have h2 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ √(max 1 (3 - 1)) * σA)
        linarith) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg))
        (Real.exp_pos _).le (by positivity))
  let C_drift : ℝ := ‖φ₁ 0‖ + K * C3
  let C_inc : ℝ := C_drift + √2 * σA
  have hC_inc_nn : 0 ≤ C_inc := by dsimp only [C_inc, C_drift, C3, σA]; positivity
  have eLp'_mem_eq : ∀ {g : Ω → ℝ} {q : ℝ}, 0 < q → (∀ a, 0 ≤ g a) →
      MemLp g (ENNReal.ofReal q) P →
      eLpNorm' g q P = ENNReal.ofReal ((∫ a, g a ^ q ∂P) ^ (1 / q)) := by
    intro g q hq hgnn hgm
    have hcongr : ∫⁻ a, ‖g a‖ₑ ^ q ∂P = ∫⁻ a, ENNReal.ofReal (g a ^ q) ∂P :=
      lintegral_congr fun a ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (hgnn a),
          ENNReal.ofReal_rpow_of_nonneg (hgnn a) hq.le]
    have hint : Integrable (fun a ↦ g a ^ q) P := by
      have := hgm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hq.le, Real.norm_of_nonneg (hgnn _)] using this
    rw [eLpNorm'_eq_lintegral_eNorm, hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun a ↦ Real.rpow_nonneg (hgnn a) q),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun a ↦ Real.rpow_nonneg (hgnn a) q)
        (by positivity)]
  have hΦ_sub_mem3 : ∀ s ∈ Icc (0 : ℝ) 1,
      MemLp (fun a ↦ ‖Φ s a - x‖) (ENNReal.ofReal 3) P := fun s hs ↦
    ((hΦ_mem3 s hs).add (memLp_const ‖x‖)).mono'
      ((IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁_lip B x hs.1).sub
        measurable_const).norm.aestronglyMeasurable
      (.of_forall fun a ↦ by
        change ‖‖Φ s a - x‖‖ ≤ ‖Φ s a‖ + ‖x‖
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_sub_le _ _)
  have hΦ_sub_l3 : ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ a, ‖Φ s a - x‖ ^ (3 : ℝ) ∂P) ^ (1 / (3 : ℝ)) ≤ C_inc * √s := fun s hs ↦ by
    have h1 : ∀ a, ‖Φ s a - x‖ ≤
        (∫ r in (0 : ℝ)..s, (‖φ₁ 0‖ + K * ‖Φ r a‖)) + ‖Matrix.toEuclideanLin B (W s a)‖ :=
      fun a ↦ by
        have hBw : Continuous (fun r ↦ Matrix.toEuclideanLin B (W r a)) :=
          (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
        have hcont_Φ : Continuous (fun r ↦ Φ r a) := continuous_pathwiseFlow φ₁ hBw x
        have heq : Φ s a = (x + ∫ r in (0 : ℝ)..s, φ₁ (Φ r a)) +
            Matrix.toEuclideanLin B (W s a) := by
          simpa [Φ, hW.init_zero] using pathwiseFlow_eq_integral hφ₁_lip hBw x s
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le hs.1
          (f := fun r ↦ φ₁ (Φ r a)) (.of_forall fun _ _ ↦ hgrowth _)
          ((continuous_const.add (continuous_const.mul hcont_Φ.norm)).intervalIntegrable
            (μ := volume) 0 s)
        have hsub_eq : Φ s a - x =
            (∫ r in (0 : ℝ)..s, φ₁ (Φ r a)) + Matrix.toEuclideanLin B (W s a) := by
          rw [heq]; abel
        rw [hsub_eq]
        exact (norm_add_le _ _).trans (add_le_add_left hint_le _)
    let ν : Measure ℝ := volume.restrict (Ioc 0 s)
    have hg_m : Measurable (Function.uncurry fun r a ↦ ‖φ₁ 0‖ + K * ‖Φ (max 0 r) a‖) :=
      measurable_const.add (measurable_const.mul hΦ_meas.norm)
    have hL3_int : eLpNorm' (fun a ↦ ∫ r in (0 : ℝ)..s, (‖φ₁ 0‖ + K * ‖Φ r a‖)) 3 P ≤
        ENNReal.ofReal (s * C_drift) := by
      have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := P) (ν := ν)
        (f := fun a r ↦ ‖‖φ₁ 0‖ + K * ‖Φ (max 0 r) a‖‖ₑ)
        (hg_m.comp measurable_swap).eNorm.aemeasurable (by norm_num : (1 : ℝ) ≤ 3)
      have hlhs : eLpNorm' (fun a ↦ ∫ r in (0 : ℝ)..s, (‖φ₁ 0‖ + K * ‖Φ r a‖)) 3 P =
          (∫⁻ a, (∫⁻ r, ‖‖φ₁ 0‖ + K * ‖Φ (max 0 r) a‖‖ₑ ∂ν) ^ (3 : ℝ) ∂P) ^ (1 / (3 : ℝ)) := by
        rw [eLpNorm'_eq_lintegral_eNorm]; congr 1; refine lintegral_congr fun a ↦ ?_; congr 1
        have hcont_Φ : Continuous (fun r ↦ Φ r a) := continuous_pathwiseFlow φ₁
          ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)) x
        have hint_g : IntegrableOn (fun r ↦ ‖φ₁ 0‖ + (K : ℝ) * ‖Φ r a‖) (Ioc 0 s) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp
            ((continuous_const.add (continuous_const.mul hcont_Φ.norm)).intervalIntegrable
              (μ := volume) 0 s)
        rw [← ofReal_norm,
          Real.norm_of_nonneg (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ by positivity),
          intervalIntegral.integral_of_le hs.1,
          ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ by positivity)]
        exact setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
          exact congrArg (fun z ↦ ENNReal.ofReal (‖φ₁ 0‖ + K * ‖Φ z a‖)) (max_eq_right hr.1.le).symm
      rw [hlhs]; refine hmink.trans ?_
      have hslice : ∀ r ∈ Ioc 0 s,
          (∫⁻ a, ‖‖φ₁ 0‖ + K * ‖Φ (max 0 r) a‖‖ₑ ^ (3 : ℝ) ∂P) ^ (1 / (3 : ℝ)) ≤
            ENNReal.ofReal C_drift := fun r hr ↦ by
        have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hs.2⟩
        have hmem_r := hΦ_mem3 r hrI
        have hcongr_r : (∫⁻ a, ‖‖φ₁ 0‖ + K * ‖Φ (max 0 r) a‖‖ₑ ^ (3 : ℝ) ∂P) ^ (1 / (3 : ℝ)) =
            eLpNorm' (fun a ↦ ‖φ₁ 0‖ + K * ‖Φ r a‖) 3 P := by
          rw [eLpNorm'_eq_lintegral_eNorm]; congr 1; refine lintegral_congr fun a ↦ ?_
          rw [max_eq_right hr.1.le]
        rw [hcongr_r]
        have htri := eLpNorm'_add_le (f := fun _ : Ω ↦ ‖φ₁ 0‖) (g := fun a ↦ (K : ℝ) * ‖Φ r a‖)
          (q := 3) aestronglyMeasurable_const (hmem_r.aestronglyMeasurable.const_mul K)
          (by norm_num)
        have hconst : eLpNorm' (fun _ : Ω ↦ ‖φ₁ 0‖) 3 P = ENNReal.ofReal ‖φ₁ 0‖ := by
          rw [eLpNorm'_const _ (by norm_num), measure_univ, ENNReal.one_rpow, mul_one,
            ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]
        have hkm : eLpNorm' (fun a ↦ (K : ℝ) * ‖Φ r a‖) 3 P ≤ ENNReal.ofReal (K * C3) := by
          rw [show (fun a ↦ (K : ℝ) * ‖Φ r a‖) = (K : ℝ) • fun a ↦ ‖Φ r a‖ from rfl,
            eLpNorm'_const_smul _ (by norm_num), ← ofReal_norm, Real.norm_of_nonneg K.coe_nonneg,
            eLp'_mem_eq (by norm_num) (fun _ ↦ norm_nonneg _) hmem_r,
            ← ENNReal.ofReal_mul K.coe_nonneg]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hΦ_lq3 r hrI) K.coe_nonneg)
        exact htri.trans ((add_le_add hconst.le hkm).trans_eq
          (ENNReal.ofReal_add (norm_nonneg _) (by dsimp only [C3, σA]; positivity)).symm)
      simpa [ν, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hs.1, mul_comm] using
        setLIntegral_mono' (μ := volume) measurableSet_Ioc hslice
    have hL3_W : eLpNorm' (fun a ↦ ‖Matrix.toEuclideanLin B (W s a)‖) 3 P ≤
        ENNReal.ofReal (√2 * σA * √s) := by
      have hWm : MemLp (fun a ↦ ‖Matrix.toEuclideanLin B (W s a)‖) (ENNReal.ofReal 3) P := by
        simpa [hW.init_zero] using
          hW.memLp_norm_toEuclideanLin_sub B le_rfl hs.1 (by norm_num : (0 : ℝ) < 3)
      rw [eLp'_mem_eq (by norm_num) (fun _ ↦ norm_nonneg _) hWm]
      have hbd := hW.rpow_integral_norm_toEuclideanLin_le B hs.1 (by norm_num : (0 : ℝ) < 3)
      rw [htr_B, show max (1 : ℝ) (3 - 1) = 2 by norm_num] at hbd
      exact ENNReal.ofReal_le_ofReal hbd
    have hm_int : AEStronglyMeasurable (fun a ↦ ∫ r in (0 : ℝ)..s, (‖φ₁ 0‖ + K * ‖Φ r a‖)) P := by
      have heq : (fun a ↦ ∫ r in (0 : ℝ)..s, (‖φ₁ 0‖ + K * ‖Φ r a‖)) =
          fun a ↦ (∫⁻ r, ENNReal.ofReal (‖φ₁ 0‖ + K * ‖Φ (max 0 r) a‖) ∂ν).toReal :=
        funext fun a ↦ by
          have hcont_Φ : Continuous (fun r ↦ Φ r a) := continuous_pathwiseFlow φ₁
            ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a))
            x
          have hint_g : IntegrableOn (fun r ↦ ‖φ₁ 0‖ + (K : ℝ) * ‖Φ r a‖) (Ioc 0 s) volume :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp
              ((continuous_const.add (continuous_const.mul hcont_Φ.norm)).intervalIntegrable
                (μ := volume) 0 s)
          have h1 := ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ by positivity)
          have hnn : 0 ≤ ∫ r in Ioc 0 s, (‖φ₁ 0‖ + (K : ℝ) * ‖Φ r a‖) :=
            setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity
          rw [intervalIntegral.integral_of_le hs.1, ← ENNReal.toReal_ofReal hnn, h1]
          congr 1
          exact setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦
            congrArg (fun z ↦ ENNReal.ofReal (‖φ₁ 0‖ + K * ‖Φ z a‖)) (max_eq_right hr.1.le).symm
      rw [heq]
      exact (((hg_m.comp measurable_swap).ennreal_ofReal).lintegral_prod_right'
        (ν := ν)).ennreal_toReal.aestronglyMeasurable
    have hm_W : AEStronglyMeasurable (fun a ↦ ‖Matrix.toEuclideanLin B (W s a)‖) P :=
      ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
        (hW.measurable_eval s)).norm.aestronglyMeasurable
    have hmono : eLpNorm' (fun a ↦ ‖Φ s a - x‖) 3 P ≤
        eLpNorm' (fun a ↦ (∫ r in (0 : ℝ)..s, (‖φ₁ 0‖ + K * ‖Φ r a‖)) +
          ‖Matrix.toEuclideanLin B (W s a)‖) 3 P :=
      eLpNorm'_mono_ae (by norm_num) (.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (add_nonneg
          (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ by positivity) (norm_nonneg _))]
        exact h1 a)
    have hs_sqrt : s ≤ √s := by
      calc s = √s * √s := (Real.mul_self_sqrt hs.1).symm
        _ ≤ 1 * √s := mul_le_mul_of_nonneg_right (by simpa using Real.sqrt_le_sqrt hs.2)
            (Real.sqrt_nonneg s)
        _ = √s := one_mul _
    have hL3_tot : eLpNorm' (fun a ↦ ‖Φ s a - x‖) 3 P ≤ ENNReal.ofReal (C_inc * √s) := by
      refine (hmono.trans (eLpNorm'_add_le hm_int hm_W (by norm_num))).trans
        ((add_le_add hL3_int hL3_W).trans ?_)
      have hCd_nn : 0 ≤ C_drift := by dsimp only [C_drift, C3, σA]; positivity
      rw [← ENNReal.ofReal_add (mul_nonneg hs.1 hCd_nn) (by dsimp only [σA]; positivity)]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [C_inc]; nlinarith)
    rw [eLp'_mem_eq (by norm_num) (fun _ ↦ norm_nonneg _) (hΦ_sub_mem3 s hs)] at hL3_tot
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL3_tot
  have hΦ_sub_l2 : ∀ s ∈ Icc (0 : ℝ) 1, ∫ a, ‖Φ s a - x‖ ^ 2 ∂P ≤ C_inc ^ 2 * s := fun s hs ↦ by
    have hm3 := hΦ_sub_mem3 s hs
    have hm2 := hm3.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 3))
    have hmono := eLpNorm_le_eLpNorm_of_exponent_le (f := fun a ↦ ‖Φ s a - x‖) (μ := P)
      (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 3))
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofReal_ne_top hm2.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofReal_ne_top hm3.aestronglyMeasurable,
      ENNReal.toReal_ofReal zero_le_two, ENNReal.toReal_ofReal (by norm_num),
      eLp'_mem_eq two_pos (fun _ ↦ norm_nonneg _) hm2,
      eLp'_mem_eq (by norm_num) (fun _ ↦ norm_nonneg _) hm3] at hmono
    have hle := ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ by positivity) _)).mp hmono).trans (hΦ_sub_l3 s hs)
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) hle 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      show 1 / (2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_pow,
      Real.sq_sqrt hs.1] at hsq
    simpa only [Real.rpow_two] using hsq
  have hΦ_sub_l3_pow : ∀ s ∈ Icc (0 : ℝ) 1,
      ∫ a, ‖Φ s a - x‖ ^ 3 ∂P ≤ C_inc ^ 3 * s ^ (3 / (2 : ℝ)) := fun s hs ↦ by
    have h3 := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
      (hΦ_sub_l3 s hs) 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      show 1 / (3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_pow] at h3
    have hs32 : √s ^ 3 = s ^ (3 / (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs.1]; norm_num
    rw [hs32] at h3
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h3
  refine ⟨C_inc, hC_inc_nn, fun h ⟨hh_pos, hh1⟩ ↦ ?_⟩
  let Z : Ω → Euc(d) := fun a ↦ Matrix.toEuclideanLin B (W h a)
  let D : Ω → Euc(d) := fun a ↦ Φ h a - x
  let R : Ω → Euc(d) := fun a ↦ D a - Z a
  let R₁ : Ω → Euc(d) := fun a ↦ R a - h • φ₁ x
  have hR₁_eq : ∀ a, R₁ a = ∫ s in (0 : ℝ)..h, (φ₁ (Φ s a) - φ₁ x) := fun a ↦ by
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    have heq : Φ h a = (x + ∫ s in (0 : ℝ)..h, φ₁ (Φ s a)) + Z a := by
      simpa [Φ, Z, hW.init_zero] using pathwiseFlow_eq_integral hφ₁_lip hBw x h
    have hiA : IntervalIntegrable (fun s ↦ φ₁ (Φ s a)) volume 0 h :=
      (hφ₁_lip.continuous.comp (continuous_pathwiseFlow φ₁ hBw x)).intervalIntegrable 0 h
    have hiB : IntervalIntegrable (fun _ : ℝ ↦ φ₁ x) volume 0 h := intervalIntegrable_const
    have hsub_int : (∫ s in (0 : ℝ)..h, φ₁ (Φ s a)) - h • φ₁ x =
        ∫ s in (0 : ℝ)..h, (φ₁ (Φ s a) - φ₁ x) := by
      rw [intervalIntegral.integral_sub hiA hiB, intervalIntegral.integral_const, sub_zero]
    dsimp only [R₁, R, D]; rw [heq, ← hsub_int]; abel
  have hZ_mem2 : MemLp Z 2 P := by
    have hm := hW.memLp_toEuclideanLin_sub B le_rfl hh_pos.le two_pos
    simpa [Z, hW.init_zero, ENNReal.ofReal_ofNat] using hm
  have hD_mem2 : MemLp D 2 P := by
    have hm2 := (hΦ_sub_mem3 h ⟨hh_pos.le, hh1⟩).mono_exponent
      (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 3))
    have hD_m : AEStronglyMeasurable D P :=
      ((IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁_lip B x hh_pos.le).sub
        measurable_const).aestronglyMeasurable
    rw [ENNReal.ofReal_ofNat] at hm2
    exact hm2.mono' hD_m (.of_forall fun _ ↦ le_rfl)
  have hR_mem2 : MemLp R 2 P := hD_mem2.sub hZ_mem2
  have hR₁_mem2 : MemLp R₁ 2 P := hR_mem2.sub (memLp_const _)
  have hint3_D : Integrable (fun a ↦ ‖D a‖ ^ 3) P := by
    have h1 := (hΦ_sub_mem3 h ⟨hh_pos.le, hh1⟩).integrable_norm_rpow (by norm_num)
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3)] at h1
    refine h1.congr (.of_forall fun a ↦ ?_)
    dsimp only [D]
    rw [Real.norm_of_nonneg (norm_nonneg _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hR₁_l2 : ∫ a, ‖R₁ a‖ ^ 2 ∂P ≤ K ^ 2 * C_inc ^ 2 * h ^ 3 := by
    have hpt : ∀ a, ‖R₁ a‖ ^ 2 ≤ K ^ 2 * h * ∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ ^ 2 := fun a ↦ by
      have hcont : Continuous (fun s ↦ Φ s a - x) :=
        (continuous_pathwiseFlow φ₁
          ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
            (hW.continuous_path a)) x).sub continuous_const
      have h1 : ‖R₁ a‖ ≤ K * ∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ := by
        rw [hR₁_eq a]
        calc ‖∫ s in (0 : ℝ)..h, (φ₁ (Φ s a) - φ₁ x)‖
            ≤ ∫ s in (0 : ℝ)..h, ((K : ℝ) * ‖Φ s a - x‖) :=
              intervalIntegral.norm_integral_le_of_norm_le hh_pos.le
                (.of_forall fun _ _ ↦ hφ₁_lip.norm_sub_le _ _)
                ((continuous_const.mul hcont.norm).intervalIntegrable 0 h)
          _ = K * ∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ := intervalIntegral.integral_const_mul _ _
      have hcs : (∫ s in (0 : ℝ)..h, ‖Φ s a - x‖) ^ 2 ≤ h * ∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ ^ 2 := by
        set I₁ := ∫ s in (0 : ℝ)..h, ‖Φ s a - x‖
        set I₂ := ∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ ^ 2
        have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * I₂ - 2 * t * I₁ + h := fun t ↦ by
          have hnn : 0 ≤ ∫ s in (0 : ℝ)..h, (t * ‖Φ s a - x‖ - 1) ^ 2 :=
            intervalIntegral.integral_nonneg hh_pos.le fun _ _ ↦ sq_nonneg _
          have hi1 : IntervalIntegrable (fun s ↦ t ^ 2 * ‖Φ s a - x‖ ^ 2) volume 0 h :=
            (continuous_const.mul (hcont.norm.pow 2)).intervalIntegrable 0 h
          have hi2 : IntervalIntegrable (fun s ↦ 2 * t * ‖Φ s a - x‖) volume 0 h :=
            (continuous_const.mul hcont.norm).intervalIntegrable 0 h
          have hrew : (fun s ↦ (t * ‖Φ s a - x‖ - 1) ^ 2) =
              fun s ↦ (t ^ 2 * ‖Φ s a - x‖ ^ 2 - 2 * t * ‖Φ s a - x‖) + 1 :=
            funext fun _ ↦ by ring
          rw [hrew, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
            intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
            smul_eq_mul, mul_one] at hnn
          exact hnn
        by_cases ha : I₂ = 0
        · have hI₁ : I₁ = 0 := by
            by_contra hne
            have hbig := hq ((h + 1) / (2 * I₁)); rw [ha] at hbig
            have : 2 * ((h + 1) / (2 * I₁)) * I₁ = h + 1 := by field_simp [hne]
            linarith
          rw [hI₁, ha]; norm_num
        · have hapos : 0 < I₂ := lt_of_le_of_ne
            (intervalIntegral.integral_nonneg hh_pos.le fun _ _ ↦ sq_nonneg _) (Ne.symm ha)
          have hd := hq (I₁ / I₂)
          have halg : (I₁ / I₂) ^ 2 * I₂ - 2 * (I₁ / I₂) * I₁ + h = h - I₁ ^ 2 / I₂ := by
            field_simp [hapos.ne']; ring
          rw [halg, sub_nonneg, div_le_iff₀ hapos] at hd; linarith
      calc ‖R₁ a‖ ^ 2 ≤ (K * ∫ s in (0 : ℝ)..h, ‖Φ s a - x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = K ^ 2 * (∫ s in (0 : ℝ)..h, ‖Φ s a - x‖) ^ 2 := mul_pow _ _ 2
        _ ≤ K ^ 2 * (h * ∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = K ^ 2 * h * ∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ ^ 2 := by ring
    let ν : Measure ℝ := volume.restrict (Ioc 0 h)
    have hm_sq : Measurable (Function.uncurry fun s a ↦ ‖Φ (max 0 s) a - x‖ ^ 2) :=
      (hΦ_meas.sub measurable_const).norm.pow_const 2
    have hsq_eq : ∀ a, ENNReal.ofReal (∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ ^ 2) =
        ∫⁻ s, ENNReal.ofReal (‖Φ (max 0 s) a - x‖ ^ 2) ∂ν := fun a ↦ by
      have hcont : Continuous (fun s ↦ ‖Φ s a - x‖ ^ 2) :=
        ((continuous_pathwiseFlow φ₁
          ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
            (hW.continuous_path a)) x).sub continuous_const).norm.pow 2
      rw [intervalIntegral.integral_of_le hh_pos.le,
        ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mp
            (hcont.intervalIntegrable 0 h)) (.of_forall fun _ ↦ sq_nonneg _)]
      exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        congrArg (fun z ↦ ENNReal.ofReal (‖Φ z a - x‖ ^ 2)) (max_eq_right hs.1.le).symm
    have htonelli : ∫⁻ a, ENNReal.ofReal (∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ ^ 2) ∂P ≤
        ENNReal.ofReal (C_inc ^ 2 * h ^ 2) := by
      rw [lintegral_congr hsq_eq,
        lintegral_lintegral_swap (hm_sq.comp measurable_swap).ennreal_ofReal.aemeasurable]
      have hslice : ∀ s ∈ Ioc 0 h,
          ∫⁻ a, ENNReal.ofReal (‖Φ (max 0 s) a - x‖ ^ 2) ∂P ≤ ENNReal.ofReal (C_inc ^ 2 * h) :=
        fun s hs ↦ by
          have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hh1⟩
          have hm2 : MemLp (fun a ↦ ‖Φ s a - x‖) 2 P := by
            have := (hΦ_sub_mem3 s hsI).mono_exponent
              (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 3))
            rwa [ENNReal.ofReal_ofNat] at this
          rw [lintegral_congr fun a ↦ congrArg (fun z ↦ ENNReal.ofReal (‖Φ z a - x‖ ^ 2))
                (max_eq_right hs.1.le),
            ← ofReal_integral_eq_lintegral_ofReal hm2.integrable_sq
              (.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal ((hΦ_sub_l2 s hsI).trans
            (mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)))
      simpa [ν, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hh_pos.le, sq,
        mul_assoc, mul_comm] using setLIntegral_mono' (μ := volume) measurableSet_Ioc hslice
    have hofReal : ENNReal.ofReal (∫ a, ‖R₁ a‖ ^ 2 ∂P) ≤
        ENNReal.ofReal (K ^ 2 * C_inc ^ 2 * h ^ 3) := by
      rw [ofReal_integral_eq_lintegral_ofReal hR₁_mem2.norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      have hm_rhs : Measurable (fun a ↦ ENNReal.ofReal (∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ ^ 2)) := by
        rw [funext hsq_eq]
        exact (hm_sq.comp measurable_swap).ennreal_ofReal.lintegral_prod_right' (ν := ν)
      calc ∫⁻ a, ENNReal.ofReal (‖R₁ a‖ ^ 2) ∂P
          ≤ ∫⁻ a, ENNReal.ofReal (K ^ 2 * h) *
              ENNReal.ofReal (∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ ^ 2) ∂P :=
            lintegral_mono fun a ↦ by
              rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt a)
        _ = ENNReal.ofReal (K ^ 2 * h) *
              ∫⁻ a, ENNReal.ofReal (∫ s in (0 : ℝ)..h, ‖Φ s a - x‖ ^ 2) ∂P :=
            lintegral_const_mul _ hm_rhs
        _ ≤ ENNReal.ofReal (K ^ 2 * h) * ENNReal.ofReal (C_inc ^ 2 * h ^ 2) :=
            mul_le_mul_of_nonneg_left htonelli (by positivity)
        _ = ENNReal.ofReal (K ^ 2 * C_inc ^ 2 * h ^ 3) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal
  have hR₁_l1 : ∫ a, ‖R₁ a‖ ∂P ≤ K * C_inc * h ^ (3 / (2 : ℝ)) := by
    have hR₁_of2 : MemLp (fun a ↦ ‖R₁ a‖) (ENNReal.ofReal 2) P := by
      simpa [ENNReal.ofReal_ofNat] using hR₁_mem2.norm
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (p := 2) (q := 2)
      Real.HolderConjugate.two_two (.of_forall fun a ↦ norm_nonneg (R₁ a))
      (.of_forall fun _ ↦ zero_le_one) hR₁_of2 (memLp_const 1)
    simp only [mul_one, Real.one_rpow, integral_const, probReal_univ, one_smul] at hcs
    refine hcs.trans ?_
    simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
    calc √(∫ a, ‖R₁ a‖ ^ 2 ∂P) ≤ √(K ^ 2 * C_inc ^ 2 * h ^ 3) := Real.sqrt_le_sqrt hR₁_l2
      _ = K * C_inc * h ^ (3 / (2 : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq K.coe_nonneg, Real.sqrt_sq hC_inc_nn, Real.sqrt_eq_rpow,
            ← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]; norm_num
  have hR_l2 : ∫ a, ‖R a‖ ^ 2 ∂P ≤ 2 * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2) * h ^ 2 := by
    have hpt : ∀ a, ‖R a‖ ^ 2 ≤ 2 * (h ^ 2 * ‖φ₁ x‖ ^ 2 + ‖R₁ a‖ ^ 2) := fun a ↦ by
      have h1 : R a = h • φ₁ x + R₁ a := by dsimp only [R₁]; abel
      rw [h1]
      have htri : ‖h • φ₁ x + R₁ a‖ ≤ h * ‖φ₁ x‖ + ‖R₁ a‖ := by
        simpa [norm_smul, Real.norm_of_nonneg hh_pos.le] using norm_add_le (h • φ₁ x) (R₁ a)
      nlinarith [sq_nonneg (h * ‖φ₁ x‖ - ‖R₁ a‖), pow_le_pow_left₀ (norm_nonneg _) htri 2]
    calc ∫ a, ‖R a‖ ^ 2 ∂P
        ≤ ∫ a, 2 * (h ^ 2 * ‖φ₁ x‖ ^ 2 + ‖R₁ a‖ ^ 2) ∂P :=
          integral_mono hR_mem2.norm.integrable_sq
            (((integrable_const _).add hR₁_mem2.norm.integrable_sq).const_mul 2) hpt
      _ = 2 * (h ^ 2 * ‖φ₁ x‖ ^ 2 + ∫ a, ‖R₁ a‖ ^ 2 ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) hR₁_mem2.norm.integrable_sq,
            integral_const, probReal_univ, one_smul]
      _ ≤ 2 * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2) * h ^ 2 := by
          have hh32 : h ^ 3 ≤ h ^ 2 := by nlinarith
          have hKC_nn : 0 ≤ (K : ℝ) ^ 2 * C_inc ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
          have h1 := hR₁_l2.trans (mul_le_mul_of_nonneg_left hh32 hKC_nn)
          linarith
  have hZR_l1 : ∫ a, ‖Z a‖ * ‖R a‖ ∂P ≤ 2 * σA * (‖φ₁ x‖ + K * C_inc) * h ^ (3 / (2 : ℝ)) := by
    have hZ_of2 : MemLp (fun a ↦ ‖Z a‖) (ENNReal.ofReal 2) P := by
      simpa [ENNReal.ofReal_ofNat] using hZ_mem2.norm
    have hR_of2 : MemLp (fun a ↦ ‖R a‖) (ENNReal.ofReal 2) P := by
      simpa [ENNReal.ofReal_ofNat] using hR_mem2.norm
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (p := 2) (q := 2)
      Real.HolderConjugate.two_two (.of_forall fun a ↦ norm_nonneg (Z a))
      (.of_forall fun a ↦ norm_nonneg (R a)) hZ_of2 hR_of2
    have hZ2 : (∫ a, ‖Z a‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = σA * √h := by
      simp_rw [Real.rpow_two]
      have hz := hW.integral_norm_toEuclideanLin_sub_sq B le_rfl hh_pos.le
      simp only [hW.init_zero, sub_zero, htr_B] at hz
      have htr_nn : 0 ≤ 2 * Matrix.trace A := mul_nonneg zero_le_two hA.trace_nonneg
      rw [hz, ← Real.sqrt_eq_rpow, Real.sqrt_mul htr_nn]
    have hR2 : (∫ a, ‖R a‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ 2 * (‖φ₁ x‖ + K * C_inc) * h := by
      simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
      have hsq2 : 2 * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2) * h ^ 2 ≤
          (2 * (‖φ₁ x‖ + K * C_inc) * h) ^ 2 := by
        have hkc : 0 ≤ ‖φ₁ x‖ * ((K : ℝ) * C_inc) :=
          mul_nonneg (norm_nonneg _) (mul_nonneg K.coe_nonneg hC_inc_nn)
        have ha : 2 * (‖φ₁ x‖ ^ 2 + (K : ℝ) ^ 2 * C_inc ^ 2) ≤ (2 * (‖φ₁ x‖ + K * C_inc)) ^ 2 := by
          nlinarith [sq_nonneg ‖φ₁ x‖, sq_nonneg ((K : ℝ) * C_inc)]
        calc 2 * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2) * h ^ 2
            ≤ (2 * (‖φ₁ x‖ + K * C_inc)) ^ 2 * h ^ 2 :=
              mul_le_mul_of_nonneg_right ha (sq_nonneg h)
          _ = (2 * (‖φ₁ x‖ + K * C_inc) * h) ^ 2 := by ring
      calc √(∫ a, ‖R a‖ ^ 2 ∂P) ≤ √((2 * (‖φ₁ x‖ + K * C_inc) * h) ^ 2) :=
            Real.sqrt_le_sqrt (hR_l2.trans hsq2)
        _ = 2 * (‖φ₁ x‖ + K * C_inc) * h := Real.sqrt_sq (by positivity)
    have hh32 : √h * h = h ^ (3 / (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hh_pos.ne']; congr 1; norm_num
    calc ∫ a, ‖Z a‖ * ‖R a‖ ∂P
        ≤ (σA * √h) * (2 * (‖φ₁ x‖ + K * C_inc) * h) :=
          hcs.trans (mul_le_mul hZ2.le hR2
            (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
            (by dsimp only [σA]; positivity))
      _ = 2 * σA * (‖φ₁ x‖ + K * C_inc) * h ^ (3 / (2 : ℝ)) := by rw [← hh32]; ring
  exact ⟨hD_mem2, hint3_D, hR_mem2, hR₁_mem2, hΦ_sub_l2 h ⟨hh_pos.le, hh1⟩,
    hΦ_sub_l3_pow h ⟨hh_pos.le, hh1⟩, hR₁_l1, hR_l2, hZR_l1⟩

/-- Pointwise step bound used in `IsStandardBrownianVec.tendsto_generator_of_contDiff_two`. -/
private lemma generator_step_dist_lt (hW : IsStandardBrownianVec W P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁)
    {f : Euc(d) → ℝ} (hf_c2 : ContDiff ℝ 2 f) {M₀ M₁ M₂ : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_d1 : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁) (hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂)
    {x : Euc(d)} {C_inc ε ε₁ r h : ℝ} (hε₁ : 0 ≤ ε₁)
    (hr_pos : 0 < r) (hh_pos : 0 < h) (hh1 : h ≤ 1)
    (hf_loc : ∀ z, ‖z - x‖ < r → ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε₁)
    (hpart1 : (ε₁ / 2) * C_inc ^ 2 < ε / 2)
    {C_rem : ℝ} (hC_rem_def : C_rem = (M₂ / r) * C_inc ^ 3 + M₁ * (K * C_inc) +
      M₂ * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2 +
        2 * √(2 * Matrix.trace A) * (‖φ₁ x‖ + K * C_inc)) + 1)
    (hpart2 : C_rem * √h < ε / 2)
    (hmom_h : ShortTimeFlowMoments W P A φ₁ K x C_inc h) :
    dist (h⁻¹ * ∫ a, (f (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x h) - f x) ∂P)
      (kolmogorovOperator A φ₁ 0 x (f x) (∇ f x)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x)) < ε := by
  obtain ⟨hD_mem2, hint3_D, hR_mem2, hR₁_mem2, hD_l2, hD_l3, hR₁_l1, hR_l2, hZR_l1⟩ := hmom_h
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let σA : ℝ := √(2 * Matrix.trace A)
  let Φ : ℝ → Ω → Euc(d) := fun s a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) x s
  let Z : Ω → Euc(d) := fun a ↦ Matrix.toEuclideanLin B (W h a)
  let D : Ω → Euc(d) := fun a ↦ Φ h a - x
  let R : Ω → Euc(d) := fun a ↦ D a - Z a
  let R₁ : Ω → Euc(d) := fun a ↦ R a - h • φ₁ x
  have hZ_mem2 : MemLp Z 2 P := by
    have hm := hW.memLp_toEuclideanLin_sub B le_rfl hh_pos.le two_pos
    simpa [Z, hW.init_zero, ENNReal.ofReal_ofNat] using hm
  have hint_H : ∀ (U V : Ω → Euc(d)), MemLp U 2 P → MemLp V 2 P →
      Integrable (fun a ↦ fderiv ℝ (fderiv ℝ f) x (U a) (V a)) P := fun U V hU hV ↦ by
    have hm := (fderiv ℝ (fderiv ℝ f) x).continuous₂.comp_aestronglyMeasurable
      (hU.aestronglyMeasurable.prodMk hV.aestronglyMeasurable)
    refine ((hU.norm.integrable_mul hV.norm).const_mul M₂).mono' hm (.of_forall fun a ↦ ?_)
    have hle := mul_le_mul_of_nonneg_right (hf_d2 x)
      (mul_nonneg (norm_nonneg (U a)) (norm_nonneg (V a)))
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans
      (by simpa [mul_assoc] using hle)
  have hint_f : Integrable (fun a ↦ f (Φ h a) - f x) P :=
    Integrable.of_bound ((hf_c2.continuous.measurable.comp
      (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁_lip B x hh_pos.le)).sub
      measurable_const).aestronglyMeasurable (2 * max M₀ 0) (.of_forall fun a ↦ by
        rw [Real.norm_eq_abs]
        linarith [abs_sub (f (Φ h a)) (f x), (hf_bd (Φ h a)).trans (le_max_left M₀ 0),
          (hf_bd x).trans (le_max_left M₀ 0)])
  have hint_lin : Integrable (fun a ↦ fderiv ℝ f x (D a)) P :=
    (fderiv ℝ f x).integrable_comp (hD_mem2.integrable one_le_two)
  have hint_quad : Integrable (fun a ↦ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a)) P :=
    (hint_H D D hD_mem2 hD_mem2).const_mul _
  have hlin_int : ∫ a, fderiv ℝ f x (D a) ∂P =
      h * fderiv ℝ f x (φ₁ x) + ∫ a, fderiv ℝ f x (R₁ a) ∂P := by
    have hZ_clm := (fderiv ℝ f x).integrable_comp (hZ_mem2.integrable one_le_two)
    have hR₁_clm := (fderiv ℝ f x).integrable_comp (hR₁_mem2.integrable one_le_two)
    have hsplit : ∀ a, fderiv ℝ f x (D a) =
        (h * fderiv ℝ f x (φ₁ x) + fderiv ℝ f x (Z a)) + fderiv ℝ f x (R₁ a) := fun a ↦ by
      have : D a = h • φ₁ x + Z a + R₁ a := by dsimp only [D, R, R₁]; abel
      rw [this, map_add, map_add, map_smul, smul_eq_mul]
    simp_rw [hsplit]
    rw [integral_add (f := fun a ↦ h * fderiv ℝ f x (φ₁ x) + fderiv ℝ f x (Z a))
        (g := fun a ↦ fderiv ℝ f x (R₁ a)) ((integrable_const _).add hZ_clm) hR₁_clm,
      integral_add (f := fun _ ↦ h * fderiv ℝ f x (φ₁ x)) (g := fun a ↦ fderiv ℝ f x (Z a))
        (integrable_const _) hZ_clm,
      integral_const, probReal_univ, one_smul,
      integral_clm_toEuclideanLin_eq_zero hW B hh_pos.le (fderiv ℝ f x), add_zero]
  have hquad_int : ∫ a, (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a) ∂P =
      h * ∑ i : Fin d, ∑ j : Fin d,
          A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        (1 / 2 : ℝ) * ∫ a, fderiv ℝ (fderiv ℝ f) x (R a) (R a) ∂P +
        ∫ a, fderiv ℝ (fderiv ℝ f) x (Z a) (R a) ∂P := by
    have hsymm : ∀ u v : Euc(d), fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
      fun u v ↦ ContDiffAt.isSymmSndFDerivAt (hf_c2.contDiffAt (x := x)) (by simp) u v
    have hsplit : ∀ a, (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a) =
        ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (Z a) (Z a) +
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (R a) (R a)) +
          fderiv ℝ (fderiv ℝ f) x (Z a) (R a) := fun a ↦ by
      have hDZ : D a = Z a + R a := by dsimp only [D, R]; abel
      rw [hDZ, map_add, map_add, add_apply, add_apply, hsymm (R a) (Z a)]
      ring
    simp_rw [hsplit]
    rw [integral_add (f := fun a ↦ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (Z a) (Z a) +
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (R a) (R a))
        (g := fun a ↦ fderiv ℝ (fderiv ℝ f) x (Z a) (R a))
        (((hint_H Z Z hZ_mem2 hZ_mem2).const_mul _).add
          ((hint_H R R hR_mem2 hR_mem2).const_mul _))
        (hint_H Z R hZ_mem2 hR_mem2),
      integral_add (f := fun a ↦ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (Z a) (Z a))
        (g := fun a ↦ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (R a) (R a))
        ((hint_H Z Z hZ_mem2 hZ_mem2).const_mul _) ((hint_H R R hR_mem2 hR_mem2).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_bilin_diffSqrt_eq hW hA hh_pos.le (fderiv ℝ (fderiv ℝ f) x)]; ring
  have htarget : kolmogorovOperator A φ₁ 0 x (f x) (∇ f x)
      (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x) =
      fderiv ℝ f x (φ₁ x) + ∑ i : Fin d, ∑ j : Fin d,
        A i j * fderiv ℝ (fderiv ℝ f) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simp only [kolmogorovOperator_apply, inner_gradient_left,
      TauCeti.PDE.spatialHessianMatrix_apply]
  rw [Real.dist_eq, htarget]
  set I1 := ∫ a, (f (x + D a) - f x - fderiv ℝ f x (D a) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a)) ∂P
  set I2 := ∫ a, fderiv ℝ f x (R₁ a) ∂P
  set I3 := (1 / 2 : ℝ) * ∫ a, fderiv ℝ (fderiv ℝ f) x (R a) (R a) ∂P
  set I4 := ∫ a, fderiv ℝ (fderiv ℝ f) x (Z a) (R a) ∂P
  have hdiff_id : h⁻¹ * (∫ a, (f (Φ h a) - f x) ∂P) -
      (fderiv ℝ f x (φ₁ x) + ∑ i : Fin d, ∑ j : Fin d,
        A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      h⁻¹ * (I1 + I2 + I3 + I4) := by
    have h1_int : Integrable (fun a ↦ f (x + D a) - f x - fderiv ℝ f x (D a) -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a)) P := by
      have hcongr : (fun a ↦ f (x + D a) - f x - fderiv ℝ f x (D a) -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a)) =
          fun a ↦ ((f (Φ h a) - f x) - fderiv ℝ f x (D a)) -
            (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a) := funext fun a ↦ by
        simp only [D, add_sub_cancel]
      rw [hcongr]; exact (hint_f.sub hint_lin).sub hint_quad
    have hsplit_int : ∫ a, (f (Φ h a) - f x) ∂P =
        I1 + (∫ a, fderiv ℝ f x (D a) ∂P) +
        (∫ a, (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a) ∂P) := by
      have hpt_eq : ∀ a, f (Φ h a) - f x =
          ((f (x + D a) - f x - fderiv ℝ f x (D a) -
              (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a)) +
            fderiv ℝ f x (D a)) +
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a) := fun a ↦ by
        simp only [D, add_sub_cancel]; ring
      simp_rw [hpt_eq]
      rw [integral_add (f := fun a ↦ (f (x + D a) - f x - fderiv ℝ f x (D a) -
            (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a)) + fderiv ℝ f x (D a))
          (g := fun a ↦ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a))
          (h1_int.add hint_lin) hint_quad,
        integral_add (f := fun a ↦ f (x + D a) - f x - fderiv ℝ f x (D a) -
            (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (D a) (D a))
          (g := fun a ↦ fderiv ℝ f x (D a)) h1_int hint_lin]
    rw [hsplit_int, hlin_int, hquad_int]
    set S₁ := fderiv ℝ f x (φ₁ x)
    set S₂ := ∑ i : Fin d, ∑ j : Fin d,
      A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hmul_inv : h⁻¹ * (h * S₁ + h * S₂) = S₁ + S₂ := by
      rw [← mul_add, inv_mul_cancel_left₀ hh_pos.ne']
    calc h⁻¹ * (I1 + (h * S₁ + I2) + (h * S₂ + I3 + I4)) - (S₁ + S₂)
        = h⁻¹ * (h * S₁ + h * S₂) + h⁻¹ * (I1 + I2 + I3 + I4) - (S₁ + S₂) := by ring
      _ = h⁻¹ * (I1 + I2 + I3 + I4) := by rw [hmul_inv]; ring
  rw [hdiff_id, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
  have hb1 : |I1| ≤ (ε₁ / 2) * (C_inc ^ 2 * h) + (M₂ / r) * (C_inc ^ 3 * h ^ (3 / (2 : ℝ))) := by
    calc |I1| = ‖I1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ((ε₁ / 2) * ‖D a‖ ^ 2 + (M₂ / r) * ‖D a‖ ^ 3) ∂P :=
          norm_integral_le_of_norm_le
            ((hD_mem2.norm.integrable_sq.const_mul _).add (hint3_D.const_mul _))
            (.of_forall fun a ↦ by
              rw [Real.norm_eq_abs]
              exact second_order_taylor_bound hf_c2 hM₂ hε₁ hr_pos hf_d2 hf_loc (D a))
      _ = (ε₁ / 2) * (∫ a, ‖D a‖ ^ 2 ∂P) + (M₂ / r) * (∫ a, ‖D a‖ ^ 3 ∂P) := by
          rw [integral_add (hD_mem2.norm.integrable_sq.const_mul _) (hint3_D.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (ε₁ / 2) * (C_inc ^ 2 * h) + (M₂ / r) * (C_inc ^ 3 * h ^ (3 / (2 : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hD_l2 (div_nonneg hε₁ zero_le_two))
            (mul_le_mul_of_nonneg_left hD_l3 (div_nonneg hM₂ hr_pos.le))
  have hb2 : |I2| ≤ M₁ * (K * C_inc * h ^ (3 / (2 : ℝ))) := by
    calc |I2| = ‖I2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, M₁ * ‖R₁ a‖ ∂P :=
          norm_integral_le_of_norm_le ((hR₁_mem2.integrable one_le_two).norm.const_mul M₁)
            (.of_forall fun a ↦ ((fderiv ℝ f x).le_opNorm (R₁ a)).trans
              (mul_le_mul_of_nonneg_right (hf_d1 x) (norm_nonneg _)))
      _ = M₁ * ∫ a, ‖R₁ a‖ ∂P := integral_const_mul _ _
      _ ≤ M₁ * (K * C_inc * h ^ (3 / (2 : ℝ))) := mul_le_mul_of_nonneg_left hR₁_l1 hM₁
  have hb3 : |I3| ≤ M₂ * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2) * h ^ 2 := by
    rw [show I3 = (1 / 2 : ℝ) * ∫ a, fderiv ℝ (fderiv ℝ f) x (R a) (R a) ∂P from rfl,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h3 : |∫ a, fderiv ℝ (fderiv ℝ f) x (R a) (R a) ∂P| ≤
        M₂ * (2 * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2) * h ^ 2) := by
      calc |∫ a, fderiv ℝ (fderiv ℝ f) x (R a) (R a) ∂P|
          = ‖∫ a, fderiv ℝ (fderiv ℝ f) x (R a) (R a) ∂P‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, M₂ * ‖R a‖ ^ 2 ∂P :=
            norm_integral_le_of_norm_le (hR_mem2.norm.integrable_sq.const_mul M₂)
              (.of_forall fun a ↦ by
                have hle := mul_le_mul_of_nonneg_right (hf_d2 x) (sq_nonneg ‖R a‖)
                rw [sq]
                exact ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                    (norm_nonneg _))).trans (by simpa [sq, mul_assoc] using hle))
        _ = M₂ * ∫ a, ‖R a‖ ^ 2 ∂P := integral_const_mul _ _
        _ ≤ M₂ * (2 * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2) * h ^ 2) :=
            mul_le_mul_of_nonneg_left hR_l2 hM₂
    linarith
  have hb4 : |I4| ≤ M₂ * (2 * σA * (‖φ₁ x‖ + K * C_inc)) * h ^ (3 / (2 : ℝ)) := by
    calc |I4| = ‖I4‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, M₂ * (‖Z a‖ * ‖R a‖) ∂P :=
          norm_integral_le_of_norm_le ((hZ_mem2.norm.integrable_mul hR_mem2.norm).const_mul M₂)
            (.of_forall fun a ↦ by
              have hle := mul_le_mul_of_nonneg_right (hf_d2 x)
                (mul_nonneg (norm_nonneg (Z a)) (norm_nonneg (R a)))
              exact ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                  (norm_nonneg _))).trans (by simpa [mul_assoc] using hle))
      _ = M₂ * ∫ a, ‖Z a‖ * ‖R a‖ ∂P := integral_const_mul _ _
      _ ≤ M₂ * (2 * σA * (‖φ₁ x‖ + K * C_inc) * h ^ (3 / (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hZR_l1 hM₂
      _ = M₂ * (2 * σA * (‖φ₁ x‖ + K * C_inc)) * h ^ (3 / (2 : ℝ)) := by ring
  have hpow_div : h⁻¹ * h ^ (3 / (2 : ℝ)) = √h := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hh_pos]; congr 1; norm_num
  have h23 : h ^ 2 ≤ h ^ (3 / (2 : ℝ)) := by
    have hh_le_sqrt : h ≤ √h := by
      calc h = √h * √h := (Real.mul_self_sqrt hh_pos.le).symm
        _ ≤ 1 * √h := mul_le_mul_of_nonneg_right (by simpa using Real.sqrt_le_sqrt hh1)
            (Real.sqrt_nonneg h)
        _ = √h := one_mul _
    have hsplit32 : h ^ (3 / (2 : ℝ)) = h * √h := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hh_pos.le (by norm_num)]; congr 1; norm_num
    rw [hsplit32, sq]; exact mul_le_mul_of_nonneg_left hh_le_sqrt hh_pos.le
  have htri : |I1 + I2 + I3 + I4| ≤
      (ε₁ / 2) * (C_inc ^ 2 * h) + (C_rem - 1) * h ^ (3 / (2 : ℝ)) := by
    have h3_le : M₂ * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2) * h ^ 2 ≤
        M₂ * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2) * h ^ (3 / (2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h23
        (mul_nonneg hM₂ (add_nonneg (sq_nonneg ‖φ₁ x‖)
          (mul_nonneg (sq_nonneg (K : ℝ)) (sq_nonneg C_inc))))
    have htri4 : |I1 + I2 + I3 + I4| ≤ |I1| + |I2| + |I3| + |I4| := by
      linarith [abs_add_le (I1 + I2 + I3) I4, abs_add_le (I1 + I2) I3, abs_add_le I1 I2]
    have hsum : (ε₁ / 2) * (C_inc ^ 2 * h) + (M₂ / r) * (C_inc ^ 3 * h ^ (3 / (2 : ℝ))) +
        M₁ * (K * C_inc * h ^ (3 / (2 : ℝ))) +
        M₂ * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2) * h ^ (3 / (2 : ℝ)) +
        M₂ * (2 * σA * (‖φ₁ x‖ + K * C_inc)) * h ^ (3 / (2 : ℝ)) =
        (ε₁ / 2) * (C_inc ^ 2 * h) + (C_rem - 1) * h ^ (3 / (2 : ℝ)) := by
      rw [hC_rem_def]; dsimp only [σA]; ring
    linarith
  have hmain := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hh_pos.le)
  rw [mul_add,
    show h⁻¹ * ((ε₁ / 2) * (C_inc ^ 2 * h)) = (ε₁ / 2) * C_inc ^ 2 by field_simp [hh_pos.ne'],
    show h⁻¹ * ((C_rem - 1) * h ^ (3 / (2 : ℝ))) = (C_rem - 1) * √h by
      rw [← mul_assoc, mul_comm h⁻¹, mul_assoc, hpow_div]] at hmain
  linarith [Real.sqrt_nonneg h]

/-- **One-step infinitesimal generator limit**: for positive semidefinite `A`, `K`-Lipschitz drift
`φ₁`, and `C²` test function `f` with uniformly bounded `f`, `Df`, and `D²f`,
`h⁻¹ * ∫ a, (f (pathwiseFlow φ₁ (diffSqrt A W a) x h) - f x) ∂P` converges as `h → 0⁺` to
`kolmogorovOperator A φ₁ 0 x (f x) (∇ f x) (spatialHessianMatrix (fun _ ↦ f) 0 x)`. -/
theorem IsStandardBrownianVec.tendsto_generator_of_contDiff_two (hW : IsStandardBrownianVec W P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁)
    {f : Euc(d) → ℝ} (hf_c2 : ContDiff ℝ 2 f) {M₀ M₁ M₂ : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_d1 : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁) (hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂)
    (x : Euc(d)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ *
        ∫ a, (f (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x h) -
          f x) ∂P)
      (𝓝[>] 0)
      (𝓝 (kolmogorovOperator A φ₁ 0 x (f x) (∇ f x)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x))) := by
  obtain ⟨C_inc, hC_inc_nn, hmom⟩ := short_time_flow_moment_bounds hW hA hφ₁_lip x
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hC1_pos : 0 < C_inc ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg C_inc) zero_lt_one
  obtain ⟨ε₁, hε₁_def⟩ : ∃ ε₁ : ℝ, ε₁ = ε / (2 * (C_inc ^ 2 + 1)) := ⟨_, rfl⟩
  have hε₁_pos : 0 < ε₁ := by rw [hε₁_def]; exact div_pos hε (mul_pos two_pos hC1_pos)
  have hf_d2_cont : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hf_d2_cont.continuousAt ε₁ hε₁_pos
  have hf_loc : ∀ z, ‖z - x‖ < r → ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε₁ :=
    fun z hz ↦ by
      have h1 := hr_ball (by rwa [dist_eq_norm])
      rw [dist_eq_norm] at h1
      exact h1.le
  obtain ⟨C_rem, hC_rem_def⟩ : ∃ C_rem : ℝ, C_rem = (M₂ / r) * C_inc ^ 3 + M₁ * (K * C_inc) +
      M₂ * (‖φ₁ x‖ ^ 2 + K ^ 2 * C_inc ^ 2 +
        2 * √(2 * Matrix.trace A) * (‖φ₁ x‖ + K * C_inc)) + 1 := ⟨_, rfl⟩
  have hC_rem_pos : 0 < C_rem := by
    rw [hC_rem_def]
    have h1 : 0 ≤ (M₂ / r) * C_inc ^ 3 :=
      mul_nonneg (div_nonneg hM₂ hr_pos.le) (pow_nonneg hC_inc_nn 3)
    have h2 : 0 ≤ M₁ * ((K : ℝ) * C_inc) :=
      mul_nonneg hM₁ (mul_nonneg K.coe_nonneg hC_inc_nn)
    have h3 : 0 ≤ M₂ * (‖φ₁ x‖ ^ 2 + (K : ℝ) ^ 2 * C_inc ^ 2 +
        2 * √(2 * Matrix.trace A) * (‖φ₁ x‖ + K * C_inc)) :=
      mul_nonneg hM₂ (add_nonneg
        (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
          (add_nonneg (norm_nonneg _) (mul_nonneg K.coe_nonneg hC_inc_nn))))
    exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg h1 h2) h3) zero_lt_one
  have hh₀_pos : 0 < min (1 : ℝ) ((ε / (2 * C_rem)) ^ 2) :=
    lt_min zero_lt_one (sq_pos_of_pos (div_pos hε (mul_pos two_pos hC_rem_pos)))
  have hpart1 : (ε₁ / 2) * C_inc ^ 2 < ε / 2 := by
    have hlt : C_inc ^ 2 < C_inc ^ 2 + 1 := lt_add_one _
    have h1 : ε₁ * C_inc ^ 2 < ε / 2 := by
      rw [hε₁_def, div_mul_eq_mul_div, div_lt_div_iff₀ (mul_pos two_pos hC1_pos) two_pos]
      have h2 := mul_lt_mul_of_pos_left hlt (mul_pos hε two_pos)
      calc ε * C_inc ^ 2 * 2 = ε * 2 * C_inc ^ 2 := by ring
        _ < ε * 2 * (C_inc ^ 2 + 1) := h2
        _ = ε * (2 * (C_inc ^ 2 + 1)) := by ring
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (half_le_self hε₁_pos.le) (sq_nonneg _)) h1
  refine ⟨min (1 : ℝ) ((ε / (2 * C_rem)) ^ 2), hh₀_pos, fun {h} hh_mem hh_dist ↦ ?_⟩
  have hh_pos : 0 < h := hh_mem
  have hh_lt : h < min (1 : ℝ) ((ε / (2 * C_rem)) ^ 2) := by
    simpa [Real.dist_eq, abs_of_pos hh_pos] using hh_dist
  have hh1 : h ≤ 1 := hh_lt.le.trans (min_le_left _ _)
  have hsqrt_h : √h < ε / (2 * C_rem) := by
    calc √h < √((ε / (2 * C_rem)) ^ 2) :=
          Real.sqrt_lt_sqrt hh_pos.le (hh_lt.trans_le (min_le_right _ _))
      _ = ε / (2 * C_rem) := Real.sqrt_sq (div_nonneg hε.le (mul_nonneg zero_le_two hC_rem_pos.le))
  have hpart2 : C_rem * √h < ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left hsqrt_h hC_rem_pos
    have h2 : C_rem * (ε / (2 * C_rem)) = ε / 2 := by field_simp [hC_rem_pos.ne']
    exact h2 ▸ h1
  exact generator_step_dist_lt hW hA hφ₁_lip hf_c2 hf_bd hM₁ hM₂ hf_d1 hf_d2
    (C_inc := C_inc) (ε := ε) (ε₁ := ε₁) (r := r) (h := h) (C_rem := C_rem)
    hε₁_pos.le hr_pos hh_pos hh1 hf_loc hpart1 hC_rem_def hpart2
    (hmom h ⟨hh_pos, hh1⟩)

/-- Joint space-time continuity of `(t, x) ↦ fderiv ℝ (v t) x u` and
`(t, x) ↦ fderiv ℝ (fderiv ℝ (v t)) x u w` on `[0, ∞) × ℝ^d` for fixed directions `u, w`. -/
theorem IsStandardBrownianVec.continuousOn_fderiv_and_hessian_apply_integral_pathwiseFlow
    (hW : IsStandardBrownianVec W P) {φ₀ : Euc(d) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    {M₀ M₁ M₂ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁) (hφ₀_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ M₂)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} {L₂ : ℝ} (hφ₁_lip : LipschitzWith K φ₁)
    (hφ₁_c2 : ContDiff ℝ 2 φ₁) (hL₂ : 0 ≤ L₂) (hφ₁_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ L₂)
    (B : Matrix (Fin d) (Fin d) ℝ) (u w : Euc(d)) :
    let v : ℝ → Euc(d) → ℝ := fun t y ↦
      ∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t) ∂P
    ContinuousOn (fun p : ℝ × Euc(d) ↦ fderiv ℝ (v p.1) p.2 u) (Ici 0 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (v p.1)) p.2 u w) (Ici 0 ×ˢ univ) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hφ₀_c1 : ContDiff ℝ 1 φ₀ := hφ₀_c2.of_le one_le_two
  have hφ₁_c1 : ContDiff ℝ 1 φ₁ := hφ₁_c2.of_le one_le_two
  let v : ℝ → Euc(d) → ℝ := fun t y ↦
    ∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) y t) ∂P
  let S : Set (ℝ × Euc(d)) := Ici (0 : ℝ) ×ˢ univ
  have hcont_dΦ : ∀ (a : Ω) (p₀ : S), ContinuousAt (fun p : S ↦
      fderiv ℝ (fun z ↦ pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1) p.val.2) p₀ := by
    intro a ⟨⟨t₀, x₀⟩, ht₀, _⟩
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    have hx_cont : ContinuousAt (fun x ↦ fderiv ℝ (fun z ↦ pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t₀) x) x₀ :=
      ((contDiff_pathwiseFlow_left (n := 0) hφ₁_lip hφ₁_c1 hBw t₀).continuous_fderiv
        one_ne_zero).continuousAt
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δx, hδx_pos, hδx⟩ := Metric.continuousAt_iff.mp hx_cont (ε / 2) (half_pos hε)
    let M_k : ℝ := (K : ℝ) * Real.exp (K * (t₀ + 1)) + 1
    have hMk_pos : 0 < M_k := by positivity
    refine ⟨min (min 1 (ε / (2 * M_k))) δx,
      lt_min (lt_min zero_lt_one (by positivity)) hδx_pos, fun ⟨⟨t, x⟩, ht, _⟩ hdist ↦ ?_⟩
    have htd : |t - t₀| < min (min 1 (ε / (2 * M_k))) δx := by
      simpa [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq] using
        (le_max_left (dist t t₀) (dist x x₀)).trans_lt hdist
    have hxd : dist x x₀ < δx :=
      ((le_max_right (dist t t₀) (dist x x₀)).trans_lt hdist).trans_le (min_le_right _ _)
    have ht1 : t ≤ t₀ + 1 := by
      have := (abs_lt.mp (htd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).2; linarith
    have ht_step : dist (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) x)
        (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t₀) x) < ε / 2 := by
      rw [dist_eq_norm]
      have hdiff_lt : |t - t₀| < ε / (2 * M_k) :=
        htd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hb_le : ‖fderiv ℝ (fun z ↦ pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) x -
          fderiv ℝ (fun z ↦ pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t₀) x‖ ≤
          K * |t - t₀| * Real.exp (K * (t₀ + 1)) := by
        rcases le_total t₀ t with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          exact (norm_fderiv_pathwiseFlow_left_sub_le hφ₁_lip hφ₁_c1 hBw x ht₀ hle).trans
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht1 K.coe_nonneg)) (by positivity))
        · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact (norm_fderiv_pathwiseFlow_left_sub_le hφ₁_lip hφ₁_c1 hBw x ht hle).trans
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) K.coe_nonneg))
              (by positivity))
      calc ‖fderiv ℝ (fun z ↦ pathwiseFlow φ₁ _ z t) x -
              fderiv ℝ (fun z ↦ pathwiseFlow φ₁ _ z t₀) x‖
          ≤ K * |t - t₀| * Real.exp (K * (t₀ + 1)) := hb_le
        _ ≤ M_k * |t - t₀| := by dsimp only [M_k]; nlinarith [abs_nonneg (t - t₀)]
        _ < M_k * (ε / (2 * M_k)) := mul_lt_mul_of_pos_left hdiff_lt hMk_pos
        _ = ε / 2 := by field_simp [hMk_pos.ne']
    exact (dist_triangle _ _ _).trans_lt (by linarith [hδx hxd])
  have hcont_d2Φ : ∀ (a : Ω) (p₀ : S), ContinuousAt (fun p : S ↦
      fderiv ℝ (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1)) p.val.2) p₀ := by
    intro a ⟨⟨t₀, x₀⟩, ht₀, _⟩
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    have hx_cont : ContinuousAt (fun x ↦ fderiv ℝ (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t₀)) x) x₀ :=
      (((contDiff_pathwiseFlow_left (n := 1) hφ₁_lip hφ₁_c2 hBw t₀).fderiv_right
        (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousAt
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δx, hδx_pos, hδx⟩ := Metric.continuousAt_iff.mp hx_cont (ε / 2) (half_pos hε)
    have ht0_nn : (0 : ℝ) ≤ t₀ := ht₀
    let M_k : ℝ := L₂ * (1 + K * (t₀ + 1)) * Real.exp (3 * K * (t₀ + 1)) + 1
    have hMk_pos : 0 < M_k := by
      have : 0 ≤ L₂ * (1 + (K : ℝ) * (t₀ + 1)) * Real.exp (3 * K * (t₀ + 1)) := by positivity
      dsimp only [M_k]; linarith
    refine ⟨min (min 1 (ε / (2 * M_k))) δx,
      lt_min (lt_min zero_lt_one (by positivity)) hδx_pos, fun ⟨⟨t, x⟩, ht, _⟩ hdist ↦ ?_⟩
    have ht_nn : (0 : ℝ) ≤ t := ht
    have htd : |t - t₀| < min (min 1 (ε / (2 * M_k))) δx := by
      simpa [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq] using
        (le_max_left (dist t t₀) (dist x x₀)).trans_lt hdist
    have hxd : dist x x₀ < δx :=
      ((le_max_right (dist t t₀) (dist x x₀)).trans_lt hdist).trans_le (min_le_right _ _)
    have ht1 : t ≤ t₀ + 1 := by
      have := (abs_lt.mp (htd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).2; linarith
    have hnorm_le : ∀ s₁ s₂ : ℝ,
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
            (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s₁)) x -
          fderiv ℝ (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
            (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s₂)) x‖ ≤
        ‖iteratedFDeriv ℝ 2 (fun z ↦ pathwiseFlow φ₁
            (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s₁) x -
          iteratedFDeriv ℝ 2 (fun z ↦ pathwiseFlow φ₁
            (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s₂) x‖ := fun s₁ s₂ ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v₁ ↦
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg v₁))
          fun v₂ ↦ ?_
      have hval : ((fderiv ℝ (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
              (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s₁)) x -
            fderiv ℝ (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
              (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s₂)) x) v₁) v₂ =
          (iteratedFDeriv ℝ 2 (fun z ↦ pathwiseFlow φ₁
              (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s₁) x -
            iteratedFDeriv ℝ 2 (fun z ↦ pathwiseFlow φ₁
              (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s₂) x) ![v₁, v₂] := by
        simp [iteratedFDeriv_two_apply]
      rw [hval]
      simpa [Fin.prod_univ_two, mul_assoc] using
        (iteratedFDeriv ℝ 2 (fun z ↦ pathwiseFlow φ₁
            (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s₁) x -
          iteratedFDeriv ℝ 2 (fun z ↦ pathwiseFlow φ₁
            (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s₂) x).le_opNorm ![v₁, v₂]
    have ht_step : dist (fderiv ℝ (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t)) x)
        (fderiv ℝ (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t₀)) x) < ε / 2 := by
      rw [dist_eq_norm]
      refine (hnorm_le t t₀).trans_lt ?_
      have hdiff_lt : |t - t₀| < ε / (2 * M_k) :=
        htd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hb_le : ‖iteratedFDeriv ℝ 2 (fun z ↦ pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) x -
          iteratedFDeriv ℝ 2 (fun z ↦ pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t₀) x‖ ≤ M_k * |t - t₀| := by
        have hfac : ∀ s : ℝ, 0 ≤ s → s ≤ t₀ + 1 →
            L₂ * (1 + K * s) * Real.exp (3 * K * s) ≤ M_k := fun s hs hst ↦ by
          have h1 : 1 + (K : ℝ) * s ≤ 1 + K * (t₀ + 1) := by nlinarith [K.coe_nonneg]
          have h2 : Real.exp (3 * K * s) ≤ Real.exp (3 * K * (t₀ + 1)) :=
            Real.exp_le_exp.mpr (by nlinarith [K.coe_nonneg])
          have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hL₂) h2 (Real.exp_pos _).le
            (by positivity)
          dsimp only [M_k]; linarith
        rcases le_total t₀ t with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          exact (norm_iteratedFDeriv_two_pathwiseFlow_left_sub_le hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 hBw x
            ht₀ hle).trans (by
              have := mul_le_mul_of_nonneg_right (hfac t ht_nn ht1) (sub_nonneg.mpr hle)
              linarith)
        · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact (norm_iteratedFDeriv_two_pathwiseFlow_left_sub_le hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 hBw x
            ht hle).trans (by
              have := mul_le_mul_of_nonneg_right (hfac t₀ ht0_nn (by linarith)) (sub_nonneg.mpr hle)
              linarith)
      calc ‖iteratedFDeriv ℝ 2 (fun z ↦ pathwiseFlow φ₁ _ z t) x -
              iteratedFDeriv ℝ 2 (fun z ↦ pathwiseFlow φ₁ _ z t₀) x‖
          ≤ M_k * |t - t₀| := hb_le
        _ < M_k * (ε / (2 * M_k)) := mul_lt_mul_of_pos_left hdiff_lt hMk_pos
        _ = ε / 2 := by field_simp [hMk_pos.ne']
    exact (dist_triangle _ _ _).trans_lt (by linarith [hδx hxd])
  have hd2_bound : ∀ (a : Ω) (t : ℝ) (x : Euc(d)) (Tmax : ℝ), 0 ≤ t → t ≤ Tmax →
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t))) x‖ ≤
        M₂ * Real.exp (2 * K * Tmax) + M₁ * (L₂ * Tmax * Real.exp (3 * K * Tmax)) := by
    intro a t x Tmax ht hleT
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    have hΦ_c2 := contDiff_pathwiseFlow_left (n := 1) hφ₁_lip hφ₁_c2 hBw t
    have hiter_eq : ‖fderiv ℝ (fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t))) x‖ =
        ‖iteratedFDeriv ℝ 2 (φ₀ ∘ fun z ↦ pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) x‖ := by
      rw [← norm_iteratedFDeriv_one (fderiv ℝ _), norm_iteratedFDeriv_fderiv (n := 1)]; rfl
    rw [hiter_eq]
    have hcomp := norm_iteratedFDeriv_two_comp_le (g := φ₀)
      (f := fun z ↦ pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) (x := x)
      hφ₀_c2.contDiffAt hΦ_c2.contDiffAt
    have hd1_le : ‖fderiv ℝ (fun z ↦ pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) x‖ ≤ Real.exp (K * Tmax) := by
      have h1 := norm_fderiv_pathwiseFlow_left_le hφ₁_lip hBw x t
      rw [abs_of_nonneg ht] at h1
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hleT K.coe_nonneg))
    have hd2_le : ‖iteratedFDeriv ℝ 2 (fun z ↦ pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) x‖ ≤
        L₂ * Tmax * Real.exp (3 * K * Tmax) :=
      (norm_iteratedFDeriv_two_pathwiseFlow_left_le hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 hBw x ht).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hleT hL₂)
          (Real.exp_le_exp.mpr (by nlinarith [K.coe_nonneg])) (Real.exp_pos _).le
          (mul_nonneg hL₂ (ht.trans hleT)))
    have hsq_exp : Real.exp (K * Tmax) ^ 2 = Real.exp (2 * K * Tmax) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h1 := mul_le_mul
      (hφ₀_d2 (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x t))
      (pow_le_pow_left₀ (norm_nonneg _) hd1_le 2) (sq_nonneg _) hM₂
    rw [hsq_exp] at h1
    have h2 := mul_le_mul
      (hφ₀_d1 (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x t))
      hd2_le (norm_nonneg _) hM₁
    exact hcomp.trans (by linarith)
  refine ⟨?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨⟨t₀, x₀⟩, ht₀, _⟩
    have hfun_eq : S.domRestrict (fun p : ℝ × Euc(d) ↦ fderiv ℝ (v p.1) p.2 u) =
        fun p : S ↦ ∫ a, fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1)) p.val.2 u ∂P := by
      funext ⟨⟨t, x⟩, ht, _⟩
      have hfd := (hW.hasFDerivAt_integral_pathwiseFlow hφ₀_c1 hφ₀_bd hM₁ hφ₀_d1 hφ₁_lip hφ₁_c1
        B ht x).fderiv
      have hint : Integrable (fun a ↦ fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t)) x) P :=
        Integrable.of_bound
          (hW.aestronglyMeasurable_fderiv_comp_pathwiseFlow hφ₀_c1 hφ₁_lip hφ₁_c1 B x ht)
          (M₁ * Real.exp (K * t)) (.of_forall fun a ↦ by
            have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
              (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
            change ‖fderiv ℝ (φ₀ ∘ fun z ↦ pathwiseFlow φ₁
              (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) x‖ ≤ _
            rw [fderiv_comp x (hφ₀_c1.differentiable one_ne_zero _)
              ((contDiff_pathwiseFlow_left (n := 0) hφ₁_lip hφ₁_c1 hBw t).differentiable
                one_ne_zero x)]
            have h1 := norm_fderiv_pathwiseFlow_left_le hφ₁_lip hBw x t
            rw [abs_of_nonneg ht] at h1
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hφ₀_d1 _) h1 (norm_nonneg _) hM₁))
      change fderiv ℝ (v t) x u = _
      rw [hfd]
      exact ((ContinuousLinearMap.apply ℝ ℝ u).integral_comp_comm hint).symm
    change ContinuousAt (S.domRestrict (fun p : ℝ × Euc(d) ↦ fderiv ℝ (v p.1) p.2 u))
      ⟨⟨t₀, x₀⟩, ht₀, trivial⟩
    rw [hfun_eq]
    refine continuousAt_of_dominated (bound := fun _ ↦ M₁ * Real.exp (K * (t₀ + 1)) * ‖u‖)
      (.of_forall fun ⟨⟨t, x⟩, ht, _⟩ ↦
        (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_aestronglyMeasurable
          (hW.aestronglyMeasurable_fderiv_comp_pathwiseFlow hφ₀_c1 hφ₁_lip hφ₁_c1 B x ht))
      ?_ (integrable_const _) (.of_forall fun a ↦ ?_)
    · filter_upwards [(continuous_fst.comp continuous_subtypeVal).continuousAt.eventually
          (Iio_mem_nhds (lt_add_one t₀))] with ⟨⟨t, x⟩, ht, _⟩ htt₁
      refine .of_forall fun a ↦ ?_
      have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
        (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
      refine (ContinuousLinearMap.le_opNorm _ u).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
      change ‖fderiv ℝ (φ₀ ∘ fun z ↦ pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t) x‖ ≤ _
      rw [fderiv_comp x (hφ₀_c1.differentiable one_ne_zero _)
        ((contDiff_pathwiseFlow_left (n := 0) hφ₁_lip hφ₁_c1 hBw t).differentiable one_ne_zero x)]
      have h1 := norm_fderiv_pathwiseFlow_left_le hφ₁_lip hBw x t
      rw [abs_of_nonneg ht] at h1
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt htt₁) K.coe_nonneg)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hφ₀_d1 _) (h1.trans hexp) (norm_nonneg _) hM₁)
    · have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
        (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
      have hcont_Φ : Continuous (fun p : S ↦
          pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) p.val.2 p.val.1) :=
        (continuous_uncurry_pathwiseFlow hφ₁_lip hBw).comp
          ((continuous_snd.comp continuous_subtypeVal).prodMk
            (continuous_fst.comp continuous_subtypeVal))
      have heq_f : ∀ p : S,
          fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1)) p.val.2 u =
          fderiv ℝ φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) p.val.2 p.val.1)
            (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
              (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1) p.val.2 u) := fun p ↦ by
        change fderiv ℝ (φ₀ ∘ fun z ↦ pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1) p.val.2 u = _
        rw [fderiv_comp p.val.2 (hφ₀_c1.differentiable one_ne_zero _)
          ((contDiff_pathwiseFlow_left (n := 0) hφ₁_lip hφ₁_c1 hBw p.val.1).differentiable
            one_ne_zero p.val.2), ContinuousLinearMap.comp_apply]
      rw [funext heq_f]
      exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc(d))
        (F := ℝ)).continuous.continuousAt.comp
        ((((hφ₀_c1.continuous_fderiv one_ne_zero).comp hcont_Φ).continuousAt).prodMk
          ((ContinuousLinearMap.apply ℝ (Euc(d)) u).continuous.continuousAt.comp
            (hcont_dΦ a ⟨⟨t₀, x₀⟩, ht₀, trivial⟩)))
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨⟨t₀, x₀⟩, ht₀, _⟩
    let ev : (Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (Euc(d) →L[ℝ] ℝ) u)
    have hfun_eq : S.domRestrict (fun p : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (v p.1)) p.2 u w) =
        fun p : S ↦ ∫ a, fderiv ℝ (fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1))) p.val.2 u w ∂P := by
      funext ⟨⟨t, x⟩, ht, _⟩
      have hfd2 := ((hW.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow hφ₀_c2 hφ₀_bd
        hM₁ hM₂ hφ₀_d1 hφ₀_d2 hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 B ht).1 x).fderiv
      have hint2 : Integrable (fun a ↦ fderiv ℝ (fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin B (W s a)) z t))) x) P :=
        Integrable.of_bound
          (hW.aestronglyMeasurable_fderiv_fderiv_comp_pathwiseFlow hφ₀_c2 hφ₁_lip hφ₁_c2 B x ht)
          (M₂ * Real.exp (2 * K * t) + M₁ * (L₂ * t * Real.exp (3 * K * t)))
          (.of_forall fun a ↦ hd2_bound a t x t ht le_rfl)
      change fderiv ℝ (fderiv ℝ (v t)) x u w = _
      rw [hfd2]
      exact (ev.integral_comp_comm hint2).symm
    change ContinuousAt
      (S.domRestrict (fun p : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (v p.1)) p.2 u w))
      ⟨⟨t₀, x₀⟩, ht₀, trivial⟩
    rw [hfun_eq]
    refine continuousAt_of_dominated
      (bound := fun _ ↦ (M₂ * Real.exp (2 * K * (t₀ + 1)) +
        M₁ * (L₂ * (t₀ + 1) * Real.exp (3 * K * (t₀ + 1)))) * ‖u‖ * ‖w‖)
      (.of_forall fun ⟨⟨t, x⟩, ht, _⟩ ↦
        ev.continuous.comp_aestronglyMeasurable
          (hW.aestronglyMeasurable_fderiv_fderiv_comp_pathwiseFlow hφ₀_c2 hφ₁_lip hφ₁_c2 B x ht))
      ?_ (integrable_const _) (.of_forall fun a ↦ ?_)
    · filter_upwards [(continuous_fst.comp continuous_subtypeVal).continuousAt.eventually
          (Iio_mem_nhds (lt_add_one t₀))] with ⟨⟨t, x⟩, ht, _⟩ htt₁
      refine .of_forall fun a ↦ ?_
      exact ((ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg w))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hd2_bound a t x (t₀ + 1) ht (le_of_lt htt₁)) (norm_nonneg u))
          (norm_nonneg w))
    · have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) :=
        (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
      have hcont_Φ : Continuous (fun p : S ↦
          pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) p.val.2 p.val.1) :=
        (continuous_uncurry_pathwiseFlow hφ₁_lip hBw).comp
          ((continuous_snd.comp continuous_subtypeVal).prodMk
            (continuous_fst.comp continuous_subtypeVal))
      have heq_f2 : ∀ p : S,
          fderiv ℝ (fderiv ℝ (fun z ↦ φ₀ (pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1))) p.val.2 u w =
          fderiv ℝ (fderiv ℝ φ₀)
              (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) p.val.2 p.val.1)
              (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
                (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1) p.val.2 u)
              (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
                (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1) p.val.2 w) +
          fderiv ℝ φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) p.val.2 p.val.1)
              (fderiv ℝ (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
                (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1)) p.val.2 u w) := fun p ↦
        fderiv_fderiv_comp_apply (g := φ₀)
          (f := fun z ↦ pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1)
          (x := p.val.2) hφ₀_c2.contDiffAt
          (contDiff_pathwiseFlow_left (n := 1) hφ₁_lip hφ₁_c2 hBw p.val.1).contDiffAt u w
      rw [funext heq_f2]
      let hp0 : S := ⟨⟨t₀, x₀⟩, ht₀, trivial⟩
      have hcu := (ContinuousLinearMap.apply ℝ (Euc(d)) u).continuous.continuousAt.comp
        (hcont_dΦ a hp0)
      have hcw := (ContinuousLinearMap.apply ℝ (Euc(d)) w).continuous.continuousAt.comp
        (hcont_dΦ a hp0)
      have hcd2φ := (((hφ₀_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
        one_ne_zero).comp hcont_Φ).continuousAt (x := hp0)
      have ht1_lin := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc(d))
        (F := Euc(d) →L[ℝ] ℝ)).continuous.continuousAt.comp (hcd2φ.prodMk hcu)
      have ht1 : ContinuousAt (fun p : S ↦
          fderiv ℝ (fderiv ℝ φ₀)
            (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) p.val.2 p.val.1)
            (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
              (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1) p.val.2 u)
            (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
              (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1) p.val.2 w)) hp0 :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc(d))
          (F := ℝ)).continuous.continuousAt.comp (ht1_lin.prodMk hcw)
      have hcd2uw := (((ContinuousLinearMap.apply ℝ (Euc(d)) w).comp
        (ContinuousLinearMap.apply ℝ (Euc(d) →L[ℝ] Euc(d)) u)).continuous.continuousAt).comp
        (hcont_d2Φ a hp0)
      have ht2 : ContinuousAt (fun p : S ↦
          fderiv ℝ φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) p.val.2 p.val.1)
            (fderiv ℝ (fderiv ℝ (fun z ↦ pathwiseFlow φ₁
              (fun s ↦ Matrix.toEuclideanLin B (W s a)) z p.val.1)) p.val.2 u w)) hp0 :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc(d))
          (F := ℝ)).continuous.continuousAt.comp
          ((((hφ₀_c1.continuous_fderiv one_ne_zero).comp hcont_Φ).continuousAt).prodMk hcd2uw)
      exact ht1.fun_add ht2

/-- **Smooth classical Feynman–Kac PDE theorem**: for positive semidefinite `A`, `K`-Lipschitz `C²`
drift `φ₁` with uniformly bounded `iteratedFDeriv ℝ 2 φ₁`, and `C²` bounded initial/terminal data
`φ₀` with uniformly bounded `fderiv` and `iteratedFDeriv ℝ 2`, the Feynman–Kac expectation
`v(t, x) = ∫ a, φ₀ (pathwiseFlow φ₁ (diffSqrt A W a) x t) ∂P` satisfies the linear Kolmogorov
backward PDE
`HasDerivAt (fun s ↦ v s x)`
`(kolmogorovOperator A φ₁ t x (v t x) (∇ (v t) x) (spatialHessianMatrix v t x)) t`
at every `t > 0` and `x ∈ ℝ^d`. -/
theorem IsStandardBrownianVec.hasDerivAt_integral_pathwiseFlow
    (hW : IsStandardBrownianVec W P) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₀ : Euc(d) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    {M₀ M₁ M₂ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁) (hφ₀_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ M₂)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} {L₂ : ℝ} (hφ₁_lip : LipschitzWith K φ₁)
    (hφ₁_c2 : ContDiff ℝ 2 φ₁) (hL₂ : 0 ≤ L₂) (hφ₁_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ L₂)
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    let v : ℝ → Euc(d) → ℝ := fun s y ↦
      ∫ a, φ₀ (pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) y s) ∂P
    HasDerivAt (fun s ↦ v s x)
      (kolmogorovOperator A φ₁ t x (v t x) (∇ (v t) x) (TauCeti.PDE.spatialHessianMatrix v t x))
      t := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let v : ℝ → Euc(d) → ℝ := fun s y ↦
    ∫ a, φ₀ (pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) y s) ∂P
  let g' : ℝ → ℝ := fun s ↦
    kolmogorovOperator A φ₁ s x (v s x) (∇ (v s) x) (TauCeti.PDE.spatialHessianMatrix v s x)
  have hright : ∀ s ≥ 0, HasDerivWithinAt (fun r ↦ v r x) (g' s) (Ioi s) s := by
    intro s hs
    have hreg := hW.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow hφ₀_c2 hφ₀_bd hM₁ hM₂
      hφ₀_d1 hφ₀_d2 hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 (diffSqrt A) hs
    have hv_bd : ∀ y, |v s y| ≤ max M₀ 0 := fun y ↦ by
      rw [← Real.norm_eq_abs]
      calc ‖∫ a, φ₀ (pathwiseFlow φ₁
              (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) y s) ∂P‖
          ≤ ∫ _a, max M₀ 0 ∂P := norm_integral_le_of_norm_le (integrable_const _)
              (.of_forall fun _ ↦ by
                rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _))
        _ = max M₀ 0 := by simp
    have hv_d1 : ∀ y, ‖fderiv ℝ (v s) y‖ ≤ M₁ * Real.exp (K * s) := fun y ↦ by
      simpa [gradient] using hW.norm_gradient_integral_pathwiseFlow_le (hφ₀_c2.of_le one_le_two)
        hφ₀_bd hM₁ hφ₀_d1 hφ₁_lip (hφ₁_c2.of_le one_le_two) (diffSqrt A) hs y
    have hv_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (v s)) y‖ ≤
        M₂ * Real.exp (2 * K * s) + M₁ * (L₂ * s * Real.exp (3 * K * s)) := fun y ↦ by
      have := hreg.2.2 y
      rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
    have hlim := hW.tendsto_generator_of_contDiff_two hA hφ₁_lip hreg.2.1 hv_bd (by positivity)
      (by positivity) hv_d1 hv_d2 x
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hslope_eq : ∀ h > 0, slope (fun r ↦ v r x) s (s + h) =
        h⁻¹ * ∫ a, (v s (pathwiseFlow φ₁
            (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x h) -
          v s x) ∂P := fun h hh ↦ by
      rw [slope_def_field, add_sub_cancel_left, div_eq_inv_mul]
      congr 1
      have hsemi := hW.integral_pathwiseFlow_add hφ₀_c2.continuous.measurable hφ₀_bd hφ₁_lip
        (diffSqrt A) x hh.le hs
      rw [show s + h = h + s by ring]
      have hvs_int : Integrable (fun a ↦
          v s (pathwiseFlow φ₁
            (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x h)) P :=
        Integrable.of_bound
          ((hreg.2.1.continuous.measurable.comp
            (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁_lip (diffSqrt A) x
              hh.le)).aestronglyMeasurable)
          (max M₀ 0) (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hv_bd _)
      rw [integral_sub hvs_int (integrable_const _), integral_const, probReal_univ, one_smul]
      exact congrArg (· - v s x) hsemi
    have hback_nhds : Tendsto (fun r : ℝ ↦ r - s) (𝓝 s) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ r - s) := continuous_id.sub continuous_const
      simpa [sub_self] using hc.tendsto s
    have hback : Tendsto (fun r : ℝ ↦ r - s) (𝓝[Ioi s \ {s}] s) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hback_nhds.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun r hr ↦ sub_pos.mpr hr.1)
    have htarget_eq : kolmogorovOperator A φ₁ 0 x (v s x) (∇ (v s) x)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ v s) 0 x) = g' s := by
      simp only [g', kolmogorovOperator_apply, TauCeti.PDE.spatialHessianMatrix_apply]
    rw [← htarget_eq]
    refine (hlim.comp hback).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa [add_sub_cancel] using (hslope_eq (r - s) (sub_pos.mpr hr.1)).symm
  have hg'_cont : ContinuousOn g' (Ici 0) := by
    have h1 : ContinuousOn (fun s ↦ fderiv ℝ (v s) x (φ₁ x)) (Ici 0) :=
      ((hW.continuousOn_fderiv_and_hessian_apply_integral_pathwiseFlow hφ₀_c2 hφ₀_bd hM₁ hM₂
        hφ₀_d1 hφ₀_d2 hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 (diffSqrt A) (φ₁ x) 0).1).comp
        (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    have h2 : ContinuousOn (fun s ↦ ∑ i : Fin d, ∑ j : Fin d,
        A i j * fderiv ℝ (fderiv ℝ (v s)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) (Ici 0) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_finsetSum Finset.univ fun j _ ↦
          continuousOn_const.mul
            (((hW.continuousOn_fderiv_and_hessian_apply_integral_pathwiseFlow hφ₀_c2 hφ₀_bd hM₁
              hM₂ hφ₀_d1 hφ₀_d2 hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 (diffSqrt A)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).2).comp
              (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩))
    have heq : g' = fun s ↦ fderiv ℝ (v s) x (φ₁ x) + ∑ i : Fin d, ∑ j : Fin d,
        A i j * fderiv ℝ (fderiv ℝ (v s)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) :=
      funext fun s ↦ by
        simp only [g', kolmogorovOperator_apply, inner_gradient_left,
          TauCeti.PDE.spatialHessianMatrix_apply]
    rw [heq]; exact h1.add h2
  have hv_cont : ContinuousOn (fun s ↦ v s x) (Ici 0) :=
    (hW.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd hφ₁_lip
      (diffSqrt A)).comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hftc : ∀ s ∈ Ioo (0 : ℝ) (t + 1), v s x = v 0 x + ∫ r in (0 : ℝ)..s, g' r := fun s hs ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1.le
      (hv_cont.mono fun r hr ↦ hr.1) (fun r hr ↦ hright r hr.1.le)
      ((hg'_cont.mono (by rw [uIcc_of_le hs.1.le]; exact fun r hr ↦ hr.1)).intervalIntegrable)
    linarith
  have hd_int : HasDerivAt (fun s ↦ v 0 x + ∫ r in (0 : ℝ)..s, g' r) (g' t) t := by
    have h1 : IntervalIntegrable g' volume 0 t :=
      (hg'_cont.mono (by rw [uIcc_of_le ht.le]; exact fun r hr ↦ hr.1)).intervalIntegrable
    have h3 : ContinuousAt g' t := hg'_cont.continuousAt (Ici_mem_nhds ht)
    have h2 : StronglyMeasurableAtFilter g' (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun r hr ↦ hg'_cont.continuousAt (Ici_mem_nhds hr)) t ht
    simpa using (intervalIntegral.integral_hasDerivAt_right h1 h2 h3).const_add (v 0 x)
  exact hd_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht (lt_add_one t)) fun s hs ↦ hftc s hs)

end ClassicalKolmogorovPDE

end ProbabilityTheory
