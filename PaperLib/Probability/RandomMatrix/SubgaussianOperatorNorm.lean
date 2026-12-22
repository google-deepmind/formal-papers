module

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Moments.SubGaussian.Matrix

/-!
# Sub-Gaussian $\psi_2$ Orlicz Norm Bounds and Operator Norms of Random Matrices

Bounded-variable $\psi_2$ exponential Orlicz quasi-norm bounds, the moment-generating function
bound for centered $\psi_2$ random variables (Vershynin, *High-Dimensional Probability*, 2018,
Section 2.5), and Vershynin's Theorem 4.4.5 non-asymptotic Euclidean operator-norm tail bound for
rectangular random matrices with independent centered $\psi_2$ entries.

## Main declarations

* `ProbabilityTheory.memOrliczPsi_two_of_ae_abs_le`: a.e.-bounded random variables on a
  probability space belong to $L^{\psi_2}(\mu)$.
* `ProbabilityTheory.psiOrliczNorm_two_le_div_sqrt_log_two_of_ae_abs_le` and
  `ProbabilityTheory.psiOrliczNorm_two_le_div_log_two_of_ae_abs_le`: explicit $\psi_2$ Orlicz
  quasi-norm bounds $M / \sqrt{\log 2}$ and $M / \log 2$ for variables with $|X| \le M$ a.e.
* `ProbabilityTheory.hasSubgaussianMGF_psiOrliczNorm_of_memOrliczPsi_two`:
  centered $X \in L^{\psi_2}(\mu)$ satisfies
  `HasSubgaussianMGF X ⟨8 * (psiOrliczNorm 2 X μ) ^ 2, _⟩ μ`.
* `ProbabilityTheory.iIndepFun.measureReal_matrix_l2_opNorm_gt_le_of_memOrliczPsi_two`:
  Vershynin's non-asymptotic Euclidean operator-norm tail bound for rectangular random matrices
  with independent centered $\psi_2$ entries.
* `ProbabilityTheory.exists_const_measureReal_matrix_l2_opNorm_gt_le_of_memOrliczPsi_two`:
  existential-constant form of the $\psi_2$ matrix operator-norm tail bound.
* `ProbabilityTheory.iIndepFun.measureReal_opNorm_toEuclideanCLM_gt_le_of_memOrliczPsi_two`:
  continuous linear operator norm corollary on `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m`.
* `ProbabilityTheory.iIndepFun.measureReal_matrix_l2_opNorm_gt_le_of_ae_abs_le`:
  operator-norm tail bound specialization for independent centered a.e.-bounded matrix entries.

## References

* Rajarshi Saha, Varun Srivastava, Mert Pilanci, *Matrix Compression via Randomized Low Rank and
  Low Precision Factorization*, arXiv:2310.11028 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Bounded random variables in $L^{\psi_2}$ -/

section BoundedPsiTwo

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma psiOrlicz_two_le_one_of_le_sqrt_log_two {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ Real.sqrt (Real.log 2)) : psiOrlicz 2 u ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc psiOrlicz 2 u
      ≤ psiOrlicz 2 (Real.sqrt (Real.log 2)) := psiOrlicz_mono zero_lt_two hu0 hu
    _ = 1 := by
        rw [psiOrlicz_def, Real.rpow_two, Real.sq_sqrt hlog2.le, Real.exp_log two_pos]
        norm_num

/-- On a probability space, any a.e.-strongly-measurable random variable satisfying $|X| \le M$
almost everywhere for some $M \ge 0$ belongs to the exponential Orlicz space $L^{\psi_2}(\mu)$. -/
theorem memOrliczPsi_two_of_ae_abs_le {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    MemOrliczPsi 2 X μ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
  have hc_pos : 0 < (M + 1) / Real.sqrt (Real.log 2) := by positivity
  let c : ℝ≥0 := ⟨(M + 1) / Real.sqrt (Real.log 2), hc_pos.le⟩
  have hc : 0 < c := NNReal.coe_pos.mp hc_pos
  have hc_val : (c : ℝ) = (M + 1) / Real.sqrt (Real.log 2) := rfl
  have hmod : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / (c : ℝ))) ∂μ ≤ 1 := by
    have hae : ∀ᵐ ω ∂μ, ENNReal.ofReal (psiOrlicz 2 (|X ω| / (c : ℝ))) ≤ 1 := by
      filter_upwards [hbound] with ω hω
      have hdiv : |X ω| / (c : ℝ) ≤ Real.sqrt (Real.log 2) := by
        have hle1 : M / ((M + 1) / Real.sqrt (Real.log 2)) ≤ Real.sqrt (Real.log 2) := by
          rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        exact (div_le_div_of_nonneg_right hω hc_pos.le).trans (hc_val ▸ hle1)
      exact (ENNReal.ofReal_le_ofReal
        (psiOrlicz_two_le_one_of_le_sqrt_log_two (by positivity) hdiv)).trans_eq ENNReal.ofReal_one
    exact (lintegral_mono_ae hae).trans_eq (by simp)
  rw [memOrliczPsi_iff_lt_top]
  exact ((eOrliczPsiNorm_le_coe_iff zero_lt_two hX hc).mpr hmod).trans_lt ENNReal.coe_lt_top

/-- On a probability space, if $X$ is a.e.-strongly-measurable and $|X| \le M$ almost everywhere
with $M \ge 0$, then $\|X\|_{\psi_2} \le M / \sqrt{\log 2}$. -/
theorem psiOrliczNorm_two_le_div_sqrt_log_two_of_ae_abs_le {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    psiOrliczNorm 2 X μ ≤ M / Real.sqrt (Real.log 2) := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have h0 : X =ᵐ[μ] 0 := by
      filter_upwards [hbound] with ω hω
      exact abs_nonpos_iff.mp hω
    rw [psiOrliczNorm_congr_ae h0, psiOrliczNorm_zero zero_lt_two, zero_div]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsqrt : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
    have hc_pos : 0 < M / Real.sqrt (Real.log 2) := by positivity
    let c : ℝ≥0 := ⟨M / Real.sqrt (Real.log 2), hc_pos.le⟩
    have hc : 0 < c := NNReal.coe_pos.mp hc_pos
    have hc_val : (c : ℝ) = M / Real.sqrt (Real.log 2) := rfl
    have hmod : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / (c : ℝ))) ∂μ ≤ 1 := by
      have hae : ∀ᵐ ω ∂μ, ENNReal.ofReal (psiOrlicz 2 (|X ω| / (c : ℝ))) ≤ 1 := by
        filter_upwards [hbound] with ω hω
        have hdiv : |X ω| / (c : ℝ) ≤ Real.sqrt (Real.log 2) := by
          have heq : M / (M / Real.sqrt (Real.log 2)) = Real.sqrt (Real.log 2) := by
            field_simp [hM_pos.ne', hsqrt.ne']
          exact (div_le_div_of_nonneg_right hω hc_pos.le).trans_eq (hc_val ▸ heq)
        exact (ENNReal.ofReal_le_ofReal
          (psiOrlicz_two_le_one_of_le_sqrt_log_two (by positivity) hdiv)).trans_eq
          ENNReal.ofReal_one
      exact (lintegral_mono_ae hae).trans_eq (by simp)
    have he : eOrliczPsiNorm 2 X μ ≤ (c : ℝ≥0∞) :=
      (eOrliczPsiNorm_le_coe_iff zero_lt_two hX hc).mpr hmod
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top he).trans_eq hc_val

/-- On a probability space, if $X$ is a.e.-strongly-measurable and $|X| \le M$ almost everywhere
with $M \ge 0$, then $\|X\|_{\psi_2} \le M / \log 2$. -/
theorem psiOrliczNorm_two_le_div_log_two_of_ae_abs_le {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    psiOrliczNorm 2 X μ ≤ M / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_one : Real.log 2 ≤ 1 :=
    (Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)).le.trans_eq (by norm_num)
  have hsqrt_le_one : Real.sqrt (Real.log 2) ≤ 1 :=
    (Real.sqrt_le_sqrt hlog2_le_one).trans_eq Real.sqrt_one
  have hlog_le_sqrt : Real.log 2 ≤ Real.sqrt (Real.log 2) := by
    nlinarith [Real.mul_self_sqrt hlog2.le, Real.sqrt_nonneg (Real.log 2)]
  exact (psiOrliczNorm_two_le_div_sqrt_log_two_of_ae_abs_le hX hM hbound).trans
    (div_le_div_of_nonneg_left hM hlog2 hlog_le_sqrt)

end BoundedPsiTwo

/-! ### Sub-Gaussian moment-generating function bound from $\psi_2$ Orlicz norm -/

section SubgaussianMGF

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exp_le_one_add_add_sq {u : ℝ} (hu : u ≤ 1) : Real.exp u ≤ 1 + u + u ^ 2 := by
  by_cases h1 : |u| ≤ 1
  · linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le h1)).2]
  · push Not at h1
    have hu_neg : u < -1 := by
      rcases abs_cases u with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    nlinarith [Real.exp_le_one_iff.mpr (by linarith : u ≤ 0)]

private lemma sq_mul_exp_le_two_exp_sq {z : ℝ} (hz : 0 < z) :
    z ^ 2 * Real.exp z ≤ 2 * Real.exp (z ^ 2) := by
  have hlog : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz
  have hquad : 2 * Real.log z + z ≤ z ^ 2 + 1 / 4 := by
    nlinarith [sq_nonneg (z - 3 / 2)]
  have hexp_eq : z ^ 2 * Real.exp z = Real.exp (2 * Real.log z + z) := by
    rw [Real.exp_add, show (2 : ℝ) * Real.log z = ((2 : ℕ) : ℝ) * Real.log z by norm_num,
      ← Real.log_pow z 2, Real.exp_log (sq_pos_of_pos hz)]
  have hexp_quarter : Real.exp (1 / 4) ≤ 2 := by
    linarith [exp_le_one_add_add_sq (by norm_num : (1 / 4 : ℝ) ≤ 1)]
  calc z ^ 2 * Real.exp z
      = Real.exp (2 * Real.log z + z) := hexp_eq
    _ ≤ Real.exp (z ^ 2 + 1 / 4) := Real.exp_le_exp.mpr hquad
    _ = Real.exp (1 / 4) * Real.exp (z ^ 2) := by rw [Real.exp_add, mul_comm]
    _ ≤ 2 * Real.exp (z ^ 2) := mul_le_mul_of_nonneg_right hexp_quarter (Real.exp_nonneg _)

private lemma exp_mul_le_linear_add_sq_exp_sq {s y : ℝ} (hs : |s| ≤ 1) :
    Real.exp (s * y) ≤ 1 + s * y + 2 * s ^ 2 * Real.exp (y ^ 2) := by
  by_cases hsy : s * y ≤ 1
  · have h1 : Real.exp (s * y) ≤ 1 + s * y + (s * y) ^ 2 := exp_le_one_add_add_sq hsy
    have h2 : y ^ 2 ≤ Real.exp (y ^ 2) := by linarith [Real.add_one_le_exp (y ^ 2)]
    have h3 : (s * y) ^ 2 ≤ s ^ 2 * Real.exp (y ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
    nlinarith [mul_nonneg (sq_nonneg s) (Real.exp_nonneg (y ^ 2))]
  · push Not at hsy
    have hsy_le : s * y ≤ |y| := by
      calc s * y ≤ |s * y| := le_abs_self _
        _ = |s| * |y| := abs_mul s y
        _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right hs (abs_nonneg y)
        _ = |y| := one_mul _
    have hz_pos : 0 < |y| := by linarith
    have hsy_sq : 1 < s ^ 2 * |y| ^ 2 := by
      have h1 : 1 < (s * y) ^ 2 := by nlinarith
      rwa [mul_pow, ← sq_abs y] at h1
    have hexp_le : Real.exp (s * y) ≤ s ^ 2 * (|y| ^ 2 * Real.exp |y|) := by
      calc Real.exp (s * y)
          ≤ Real.exp |y| := Real.exp_le_exp.mpr hsy_le
        _ = 1 * Real.exp |y| := (one_mul _).symm
        _ ≤ (s ^ 2 * |y| ^ 2) * Real.exp |y| :=
            mul_le_mul_of_nonneg_right hsy_sq.le (Real.exp_nonneg _)
        _ = s ^ 2 * (|y| ^ 2 * Real.exp |y|) := by ring
    have hcore : s ^ 2 * (|y| ^ 2 * Real.exp |y|) ≤ 2 * s ^ 2 * Real.exp (y ^ 2) := by
      calc s ^ 2 * (|y| ^ 2 * Real.exp |y|)
          ≤ s ^ 2 * (2 * Real.exp (|y| ^ 2)) :=
            mul_le_mul_of_nonneg_left (sq_mul_exp_le_two_exp_sq hz_pos) (sq_nonneg s)
        _ = 2 * s ^ 2 * Real.exp (y ^ 2) := by rw [sq_abs]; ring
    linarith

private lemma exp_half_le_one_add_exp_div_two (u : ℝ) :
    Real.exp (u / 2) ≤ (1 + Real.exp u) / 2 := by
  have hsq : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]; ring_nf
  nlinarith [sq_nonneg (Real.exp (u / 2) - 1)]

private lemma hasSubgaussianMGF_mono {X : Ω → ℝ} {μ : Measure Ω} {c c' : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hcc' : c ≤ c') : HasSubgaussianMGF X c' μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans (Real.exp_le_exp.mpr (by gcongr))

/-- Every centered a.e.-strongly-measurable random variable $X \in L^{\psi_2}(\mu)$ on a
probability space has a sub-Gaussian moment-generating function with variance proxy
$8 \|X\|_{\psi_2}^2$. -/
theorem hasSubgaussianMGF_psiOrliczNorm_of_memOrliczPsi_two {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ)
    (hmean : ∫ ω, X ω ∂μ = 0) :
    HasSubgaussianMGF X ⟨8 * (psiOrliczNorm 2 X μ) ^ 2, by positivity⟩ μ := by
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 2 X μ) with hK0 | hK
  · have hzero : eOrliczPsiNorm 2 X μ = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hK0.symm).resolve_right hmem
    have hae0 : X =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_two hX).mp hzero
    have hc0 : (⟨8 * (psiOrliczNorm 2 X μ) ^ 2, by positivity⟩ : ℝ≥0) = 0 := by
      ext; simp [← hK0]
    rw [hc0]
    exact HasSubgaussianMGF.zero.congr hae0.symm
  · set K : ℝ := psiOrliczNorm 2 X μ
    have hK_ne : K ≠ 0 := hK.ne'
    have hmod : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / K)) ∂μ ≤ 1 :=
      lintegral_psiOrlicz_div_psiOrliczNorm_le_one zero_lt_two hX hmem hK
    let Y : Ω → ℝ := fun ω ↦ Real.exp ((X ω / K) ^ 2)
    have hY_eq : ∀ ω, ENNReal.ofReal (Y ω) = ENNReal.ofReal (psiOrlicz 2 (|X ω| / K)) + 1 :=
      fun ω ↦ by
        have hsq : (|X ω| / K) ^ (2 : ℝ) = (X ω / K) ^ 2 := by
          rw [Real.rpow_two, div_pow, sq_abs, ← div_pow]
        rw [← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (psiOrlicz_nonneg 2 (by positivity)) zero_le_one,
          psiOrlicz_def, hsq, sub_add_cancel]
    have hY_lint : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≤ 2 := by
      simp_rw [hY_eq]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      exact (add_le_add_left hmod 1).trans_eq one_add_one_eq_two
    have hY_meas : AEStronglyMeasurable Y μ :=
      ((hX.aemeasurable.div_const K).pow_const 2).exp.aestronglyMeasurable
    have hY_int : Integrable Y μ :=
      ⟨hY_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
        (hY_lint.trans_lt ENNReal.ofNat_lt_top)⟩
    have hY_mean : ∫ ω, Y ω ∂μ ≤ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hY_meas]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hY_lint)
    have hX_int : Integrable X μ := hmem.integrable zero_lt_two hX
    have h_int_exp : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) μ := fun t ↦ by
      refine (hY_int.const_mul (Real.exp ((t * K) ^ 2 / 4))).mono'
        (hX.const_mul t).aemeasurable.exp.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have htx : t * X ω = (t * K) * (X ω / K) := by field_simp [hK_ne]
      rw [htx]
      nlinarith [sq_nonneg ((t * K) / 2 - X ω / K)]
    refine ⟨h_int_exp, fun t ↦ ?_⟩
    rw [mgf]
    suffices h4 : ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp (4 * (t * K) ^ 2) by
      refine h4.trans_eq ?_
      congr 1
      change 4 * (t * K) ^ 2 = (8 * K ^ 2) * t ^ 2 / 2
      ring
    rcases le_total |t * K| 1 with hsmall | hlarge
    · have hpt : ∀ ω, Real.exp (t * X ω) ≤
          1 + t * X ω + 2 * (t * K) ^ 2 * Y ω := fun ω ↦ by
        have htx : t * X ω = (t * K) * (X ω / K) := by field_simp [hK_ne]
        rw [htx]
        exact exp_mul_le_linear_add_sq_exp_sq hsmall
      have hrhs_int : Integrable (fun ω ↦ 1 + t * X ω + 2 * (t * K) ^ 2 * Y ω) μ :=
        ((integrable_const (1 : ℝ)).add (hX_int.const_mul t)).add
          (hY_int.const_mul (2 * (t * K) ^ 2))
      have hint_le : ∫ ω, Real.exp (t * X ω) ∂μ ≤
          ∫ ω, (1 + t * X ω + 2 * (t * K) ^ 2 * Y ω) ∂μ :=
        integral_mono (h_int_exp t) hrhs_int hpt
      have h1t : Integrable (fun ω ↦ 1 + t * X ω) μ :=
        (integrable_const (1 : ℝ)).add (hX_int.const_mul t)
      have heval : ∫ ω, (1 + t * X ω + 2 * (t * K) ^ 2 * Y ω) ∂μ =
          1 + 2 * (t * K) ^ 2 * ∫ ω, Y ω ∂μ := by
        rw [integral_add h1t (hY_int.const_mul _),
            integral_add (integrable_const (1 : ℝ)) (hX_int.const_mul t),
            integral_const, probReal_univ, one_smul, integral_const_mul, hmean, mul_zero,
            add_zero, integral_const_mul]
      calc ∫ ω, Real.exp (t * X ω) ∂μ
          ≤ 1 + 2 * (t * K) ^ 2 * ∫ ω, Y ω ∂μ := hint_le.trans_eq heval
        _ ≤ 1 + 2 * (t * K) ^ 2 * 2 := by
            linarith [mul_le_mul_of_nonneg_left hY_mean (by positivity : 0 ≤ 2 * (t * K) ^ 2)]
        _ = 1 + 4 * (t * K) ^ 2 := by ring
        _ ≤ Real.exp (4 * (t * K) ^ 2) := by linarith [Real.add_one_le_exp (4 * (t * K) ^ 2)]
    · have hpt : ∀ ω, Real.exp (t * X ω) ≤
          Real.exp ((1 / 2) * (t * K) ^ 2) * ((1 + Y ω) / 2) := fun ω ↦ by
        have htx : t * X ω = (t * K) * (X ω / K) := by field_simp [hK_ne]
        have ham : t * X ω ≤ (1 / 2) * (t * K) ^ 2 + (X ω / K) ^ 2 / 2 := by
          rw [htx]
          nlinarith [sq_nonneg (t * K - X ω / K)]
        calc Real.exp (t * X ω)
            ≤ Real.exp ((1 / 2) * (t * K) ^ 2 + (X ω / K) ^ 2 / 2) := Real.exp_le_exp.mpr ham
          _ = Real.exp ((1 / 2) * (t * K) ^ 2) * Real.exp ((X ω / K) ^ 2 / 2) := Real.exp_add _ _
          _ ≤ Real.exp ((1 / 2) * (t * K) ^ 2) * ((1 + Y ω) / 2) :=
              mul_le_mul_of_nonneg_left (exp_half_le_one_add_exp_div_two _) (Real.exp_nonneg _)
      have hrhs_int : Integrable (fun ω ↦ Real.exp ((1 / 2) * (t * K) ^ 2) * ((1 + Y ω) / 2)) μ :=
        (((integrable_const (1 : ℝ)).add hY_int).div_const 2).const_mul _
      have heval : ∫ ω, Real.exp ((1 / 2) * (t * K) ^ 2) * ((1 + Y ω) / 2) ∂μ =
          Real.exp ((1 / 2) * (t * K) ^ 2) * ((1 + ∫ ω, Y ω ∂μ) / 2) := by
        rw [integral_const_mul, integral_div, integral_add (integrable_const (1 : ℝ)) hY_int,
          integral_const, probReal_univ, one_smul]
      have hsq1 : 1 ≤ (t * K) ^ 2 := by
        have h1 : 1 ^ 2 ≤ |t * K| ^ 2 := pow_le_pow_left₀ zero_le_one hlarge 2
        rwa [one_pow, sq_abs] at h1
      have h32 : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_two]
      calc ∫ ω, Real.exp (t * X ω) ∂μ
          ≤ Real.exp ((1 / 2) * (t * K) ^ 2) * ((1 + ∫ ω, Y ω ∂μ) / 2) :=
            (integral_mono (h_int_exp t) hrhs_int hpt).trans_eq heval
        _ ≤ Real.exp ((1 / 2) * (t * K) ^ 2) * ((1 + 2) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
        _ = (3 / 2) * Real.exp ((1 / 2) * (t * K) ^ 2) := by ring
        _ ≤ Real.exp 1 * Real.exp ((1 / 2) * (t * K) ^ 2) :=
            mul_le_mul_of_nonneg_right h32 (Real.exp_nonneg _)
        _ = Real.exp (1 + (1 / 2) * (t * K) ^ 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (4 * (t * K) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)

end SubgaussianMGF

/-! ### Operator-norm tail bounds for random matrices with $\psi_2$ entries -/

section MatrixOperatorNorm

open scoped Matrix.Norms.L2Operator in
/-- **Vershynin's sub-Gaussian matrix operator-norm bound**: if
$A : \Omega \to M_{m \times n}(\mathbb{R})$ has mutually independent, centered,
a.e.-strongly-measurable entries in $L^{\psi_2}(\mu)$ with $\|A_{i, j}\|_{\psi_2} \le K$
($K \ge 0$), then for every $t \ge 0$,
$\mu_{\mathbb{R}}(\{\omega : 8 \sqrt{8}\, K (\sqrt{|m|} + \sqrt{|n|} + t) < \|A(\omega)\|\})
\le 2 e^{-t^2}$. -/
theorem iIndepFun.measureReal_matrix_l2_opNorm_gt_le_of_memOrliczPsi_two
    {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ A ω p.1 p.2) μ)
    (hA_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) μ)
    (hA_mem : ∀ i j, MemOrliczPsi 2 (fun ω ↦ A ω i j) μ)
    (hA_mean : ∀ i j, ∫ ω, A ω i j ∂μ = 0)
    {K : ℝ} (hK : 0 ≤ K) (hA_norm : ∀ i j, psiOrliczNorm 2 (fun ω ↦ A ω i j) μ ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * Real.sqrt 8 * K *
      (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + t) < ‖A ω‖} ≤
      2 * Real.exp (-(t ^ 2)) := by
  have hK'_nn : 0 ≤ Real.sqrt 8 * K := by positivity
  let K' : ℝ≥0 := ⟨Real.sqrt 8 * K, hK'_nn⟩
  have hsub : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) (K' ^ 2) μ := fun i j ↦ by
    have h0 := hasSubgaussianMGF_psiOrliczNorm_of_memOrliczPsi_two
      (hA_meas i j) (hA_mem i j) (hA_mean i j)
    refine hasSubgaussianMGF_mono h0 (NNReal.coe_le_coe.mp ?_)
    change 8 * (psiOrliczNorm 2 (fun ω ↦ A ω i j) μ) ^ 2 ≤ (Real.sqrt 8 * K) ^ 2
    have hsq : (Real.sqrt 8 * K) ^ 2 = 8 * K ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 _ _) (hA_norm i j) 2) (by norm_num)
  have hset : {ω | 8 * Real.sqrt 8 * K *
      (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + t) < ‖A ω‖} =
      {ω | 8 * (K' : ℝ) *
        (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + t) < ‖A ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hmul : 8 * Real.sqrt 8 * K *
        (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + t) =
        8 * (K' : ℝ) * (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + t) := by
      change 8 * Real.sqrt 8 * K * _ = 8 * (Real.sqrt 8 * K) * _
      ring
    rw [hmul]
  rw [hset]
  exact hindep.measureReal_matrix_l2_opNorm_gt_le hsub ht

open scoped Matrix.Norms.L2Operator in
/-- Existential-constant form of the non-asymptotic Euclidean operator-norm tail bound for
rectangular random matrices with independent centered $\psi_2$ entries. -/
theorem exists_const_measureReal_matrix_l2_opNorm_gt_le_of_memOrliczPsi_two :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
      [DecidableEq n] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Matrix m n ℝ},
      iIndepFun (fun p : m × n ↦ fun ω ↦ A ω p.1 p.2) μ →
      (∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) μ) →
      (∀ i j, MemOrliczPsi 2 (fun ω ↦ A ω i j) μ) →
      (∀ i j, ∫ ω, A ω i j ∂μ = 0) →
      ∀ {K : ℝ}, 0 ≤ K → (∀ i j, psiOrliczNorm 2 (fun ω ↦ A ω i j) μ ≤ K) →
      ∀ {t : ℝ}, 0 ≤ t →
        μ.real {ω | C * K *
          (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + t) < ‖A ω‖} ≤
          2 * Real.exp (-(t ^ 2)) :=
  ⟨8 * Real.sqrt 8, by positivity,
    fun {Ω m n} [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n] {μ}
      [IsProbabilityMeasure μ] {A} hindep hA_meas hA_mem hA_mean {K} hK hA_norm {t} ht ↦
      hindep.measureReal_matrix_l2_opNorm_gt_le_of_memOrliczPsi_two hA_meas hA_mem hA_mean
        hK hA_norm ht⟩

/-- Continuous linear operator norm corollary on `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m`
for rectangular random matrices with independent centered $\psi_2$ entries. -/
theorem iIndepFun.measureReal_opNorm_toEuclideanCLM_gt_le_of_memOrliczPsi_two
    {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ A ω p.1 p.2) μ)
    (hA_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) μ)
    (hA_mem : ∀ i j, MemOrliczPsi 2 (fun ω ↦ A ω i j) μ)
    (hA_mean : ∀ i j, ∫ ω, A ω i j ∂μ = 0)
    {K : ℝ} (hK : 0 ≤ K) (hA_norm : ∀ i j, psiOrliczNorm 2 (fun ω ↦ A ω i j) μ ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * Real.sqrt 8 * K *
      (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + t) <
      ‖(A ω).toEuclideanLin.toContinuousLinearMap‖} ≤ 2 * Real.exp (-(t ^ 2)) := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply] using
    hindep.measureReal_matrix_l2_opNorm_gt_le_of_memOrliczPsi_two hA_meas hA_mem hA_mean
      hK hA_norm ht

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator-norm tail bound for rectangular random matrices with independent centered
a.e.-bounded entries $|A_{i, j}| \le M$ almost everywhere ($M \ge 0$). -/
theorem iIndepFun.measureReal_matrix_l2_opNorm_gt_le_of_ae_abs_le
    {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ A ω p.1 p.2) μ)
    (hA_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) μ)
    (hA_mean : ∀ i j, ∫ ω, A ω i j ∂μ = 0)
    {M : ℝ} (hM : 0 ≤ M) (hA_bound : ∀ i j, ∀ᵐ ω ∂μ, |A ω i j| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * Real.sqrt 8 * (M / Real.sqrt (Real.log 2)) *
      (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + t) < ‖A ω‖} ≤
      2 * Real.exp (-(t ^ 2)) :=
  hindep.measureReal_matrix_l2_opNorm_gt_le_of_memOrliczPsi_two hA_meas
    (fun i j ↦ memOrliczPsi_two_of_ae_abs_le (hA_meas i j) hM (hA_bound i j)) hA_mean
    (by positivity)
    (fun i j ↦ psiOrliczNorm_two_le_div_sqrt_log_two_of_ae_abs_le (hA_meas i j) hM (hA_bound i j))
    ht

end MatrixOperatorNorm

end ProbabilityTheory

end
