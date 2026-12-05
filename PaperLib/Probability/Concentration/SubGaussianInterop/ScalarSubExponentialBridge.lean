module

public import PaperLib.Probability.Concentration.OrliczHoeffding
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.Concentration.SubexponentialParam
public import PaperLib.Probability.Concentration.SubGaussianInterop.ScalarSubgaussianEquiv
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Moments.SubGaussian.Basic
public import TauCeti.Probability.Moments.SubGaussian.SubExponential

import PaperLib.Probability.Concentration.Hoeffding
import PaperLib.Probability.Concentration.SubGammaMax
import PaperLib.Probability.Concentration.SubgaussianProduct
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Cross-Stack Sub-Gaussian and Sub-Exponential Concentration Bridges

Quantitative interoperability bridges uniting sub-Gaussian, sub-exponential, two-parameter
sub-exponential, two-sided sub-gamma, and $\psi_2$-Orlicz random variables across `Mathlib`,
`TauCeti`, and `PaperLib` under standard Lean axioms:

1. **Orlicz, MGF, tail-decay, and $L^p$-moment equivalences**: centered and uncentered equivalences
   between `ProbabilityTheory.HasSubgaussianMGF`,
   `ProbabilityTheory.SubgaussianInterop.HasSubgaussianTail`,
   `ProbabilityTheory.IsSubgaussianMomentBounded`,
   `ProbabilityTheory.SubgaussianInterop.HasPsi2SqExp`, and $\psi_2$-Orlicz membership
   `ProbabilityTheory.MemOrliczPsi 2`, together with quantitative $\psi_2$-Orlicz norm bounds.
2. **Cross-stack sub-exponential calculus and bridges**: monotonicity, nonzero scaling, and a.e.
   congruence for `TauCeti.Probability.HasSubexponentialMGF`, together with bidirectional bridges
   connecting `TauCeti.Probability.HasSubexponentialMGF`,
   `ProbabilityTheory.HasSubexponentialParamMGF`, and `ProbabilityTheory.HasTwoSidedSubGammaMGF`.
3. **Squaring and product transfer**: elementary quadratic-remainder proofs showing that squares
   $X^2$ and products $X Y$ of sub-Gaussian random variables are sub-exponential with explicit
   parameters $12 c$ and $16 \sqrt{c_1 c_2}$.
4. **Two-regime Bernstein tail inequalities**: one-sided, two-sided, homogeneous,
   rational-comparison, and squared-sub-Gaussian sum Bernstein tail bounds.
5. **Finite-maximum sub-Gaussian expectation and tail bounds**: sharp one-sided Massart bound
   $\mathbb{E}[\max_{i \in s} X_i] \le \sqrt{2 v \log |s|}$ (without an extra factor of $2$ inside
   the logarithm), $\sigma$-parameterized and two-sided forms, and union-bound tail estimates.
6. **Exact Hoeffding variance-proxy constants and optimality**: variance proxy $(b - a)^2 / 4$ for
   $[a, b]$-bounded variables, sub-exponential transfer, and exact sharpness on symmetric
   two-point Bernoulli laws.
7. **Concrete non-vacuity and separation witnesses**: standard Gaussian, symmetric Rademacher, and
   centered Laplace witnesses separating sub-exponentiality from sub-Gaussianity.

## Main declarations

* `ProbabilityTheory.SubGaussianInterop.mgfBound_iff_tailDecay_momentGrowth`,
  `ProbabilityTheory.SubGaussianInterop.hasSubgaussianMGF_iff_centered_tail_momentGrowth`,
  `ProbabilityTheory.SubGaussianInterop.mgfBound_iff_hasPsi2SqExp`,
  `ProbabilityTheory.SubGaussianInterop.psiOrliczNorm_two_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.SubGaussianInterop.hasSubgaussianMGF_of_psiOrliczNorm_two`,
  `ProbabilityTheory.SubGaussianInterop.mgfBound_iff_memOrliczPsi_two`
* `ProbabilityTheory.SubGaussianInterop.hasSubexponentialMGF_mono`,
  `ProbabilityTheory.SubGaussianInterop.hasSubexponentialMGF_const_mul`,
  `ProbabilityTheory.SubGaussianInterop.hasSubexponentialMGF_congr`,
  `ProbabilityTheory.SubGaussianInterop.hasSubexponentialMGF_to_param`,
  `ProbabilityTheory.SubGaussianInterop.hasSubexponentialParamMGF_to_tauCeti`,
  `ProbabilityTheory.SubGaussianInterop.hasSubexponentialMGF_to_twoSidedSubGamma`,
  `ProbabilityTheory.SubGaussianInterop.twoSidedSubGamma_to_hasSubexponentialMGF`
* `ProbabilityTheory.SubGaussianInterop.square_subGaussian_to_subExponential`,
  `ProbabilityTheory.SubGaussianInterop.square_subGaussian_centered_to_subExponential`,
  `ProbabilityTheory.SubGaussianInterop.prod_subGaussian_to_subExponential`
* `ProbabilityTheory.SubGaussianInterop.bernstein_upper_tail_of_subExponential_sum`,
  `ProbabilityTheory.SubGaussianInterop.bernstein_tail_of_subExponential_sum`,
  `ProbabilityTheory.SubGaussianInterop.bernstein_tail_of_subExponential_sum_const`,
  `ProbabilityTheory.SubGaussianInterop.bernstein_twoRegime_le_rational`,
  `ProbabilityTheory.SubGaussianInterop.bernstein_tail_of_subGaussian_sq_sum`
* `ProbabilityTheory.SubGaussianInterop.finiteMax_subGaussian_expectation_le`,
  `ProbabilityTheory.SubGaussianInterop.finiteMax_subGaussian_expectation_le_sigma`,
  `ProbabilityTheory.SubGaussianInterop.finiteMax_abs_subGaussian_expectation_le`,
  `ProbabilityTheory.SubGaussianInterop.finiteMax_subGaussian_tail_le`,
  `ProbabilityTheory.SubGaussianInterop.finiteMax_subGaussian_quantile_tail_le`
* `ProbabilityTheory.SubGaussianInterop.bounded_to_subGaussian_hoeffding_param`,
  `ProbabilityTheory.SubGaussianInterop.abs_bounded_to_subGaussian_hoeffding_param`,
  `ProbabilityTheory.SubGaussianInterop.bounded_to_subExponential_param`,
  `ProbabilityTheory.SubGaussianInterop.bounded_hoeffding_param_sharp`
* `ProbabilityTheory.SubGaussianInterop.gaussianReal_zero_one_subGaussian_subExponential_witness`,
  `ProbabilityTheory.SubGaussianInterop.rademacherMeasure_hoeffding_finiteMax_witness`,
  `ProbabilityTheory.SubGaussianInterop.laplaceMeasure_subExponential_not_subGaussian_witness`,
  `ProbabilityTheory.SubGaussianInterop.exists_nontrivial_subExponential_not_subGaussian`
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.SubGaussianInterop

/-! ### 1. Orlicz, MGF, Tail-Decay, and $L^p$-Moment Characterizations -/

section Characterizations

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- **Centered MGF equivalence with tail decay and $L^p$ moment growth**: for a mean-zero random
variable $X$ on a probability space, existence of a sub-Gaussian MGF variance proxy is equivalent
to simultaneous two-sided sub-Gaussian tail decay and $\sqrt{p}$-growth of $L^p$ moments. -/
theorem mgfBound_iff_tailDecay_momentGrowth [IsProbabilityMeasure μ] (hmean : μ[X] = 0) :
    (∃ c : ℝ≥0, HasSubgaussianMGF X c μ) ↔
      (∃ K : ℝ, SubgaussianInterop.HasSubgaussianTail X K μ) ∧
        (∃ B : ℝ, IsSubgaussianMomentBounded X μ B) := by
  have h12 := (SubgaussianInterop.scalar_fiveWay_subgaussian_equiv hmean).out 1 2
  have h13 := (SubgaussianInterop.scalar_fiveWay_subgaussian_equiv hmean).out 1 3
  exact ⟨fun h ↦ ⟨h12.mp h, h13.mp h⟩, fun ⟨ht, _⟩ ↦ h12.mpr ht⟩

/-- **Uncentered MGF characterization**: on a probability space, $X$ admits a sub-Gaussian MGF
variance proxy if and only if $\mu[X] = 0$ and $X$ satisfies both two-sided sub-Gaussian tail decay
and $\sqrt{p}$-growth of $L^p$ moments. -/
theorem hasSubgaussianMGF_iff_centered_tail_momentGrowth [IsProbabilityMeasure μ] :
    (∃ c : ℝ≥0, HasSubgaussianMGF X c μ) ↔
      μ[X] = 0 ∧ (∃ K : ℝ, SubgaussianInterop.HasSubgaussianTail X K μ) ∧
        (∃ B : ℝ, IsSubgaussianMomentBounded X μ B) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨hmean, htail, hmom⟩ ↦
    (mgfBound_iff_tailDecay_momentGrowth hmean).mpr ⟨htail, hmom⟩⟩
  have hmean : μ[X] = 0 := hc.integral_eq_zero
  exact ⟨hmean, (mgfBound_iff_tailDecay_momentGrowth hmean).mp ⟨c, hc⟩⟩

/-- **Centered MGF equivalence with $\psi_2$ square-exponential integrability**: for a mean-zero
random variable $X$ on a probability space, existence of a sub-Gaussian MGF variance proxy is
equivalent to `SubgaussianInterop.HasPsi2SqExp X K μ` for some $K \ge 0$. -/
theorem mgfBound_iff_hasPsi2SqExp [IsProbabilityMeasure μ] (hmean : μ[X] = 0) :
    (∃ c : ℝ≥0, HasSubgaussianMGF X c μ) ↔
      ∃ K : ℝ, SubgaussianInterop.HasPsi2SqExp X K μ :=
  (SubgaussianInterop.scalar_fiveWay_subgaussian_equiv hmean).out 1 4

/-- **Quantitative $\psi_2$-Orlicz norm bound from sub-Gaussian MGF**: if `HasSubgaussianMGF X c μ`
on a probability space, then `psiOrliczNorm 2 X μ ≤ Real.sqrt (6 * c)`. -/
theorem psiOrliczNorm_two_le_of_hasSubgaussianMGF [IsProbabilityMeasure μ] {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) :
    psiOrliczNorm 2 X μ ≤ Real.sqrt (6 * (c : ℝ)) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [psiOrliczNorm_congr_ae hX.ae_eq_zero_of_hasSubgaussianMGF_zero,
      psiOrliczNorm_zero zero_lt_two]
    simp
  · have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
    set s : ℝ := Real.sqrt (2 * (c : ℝ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have htail := SubgaussianInterop.chernoffTail_of_hasSubgaussianMGF hX
    have hle := psiOrliczNorm_two_le_of_tail hX.aestronglyMeasurable zero_lt_two hs_pos
      fun t ht ↦ htail.measureReal_abs_ge_le hs_pos ht
    refine hle.trans_eq ?_
    dsimp [s]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring

/-- **Quantitative sub-Gaussian MGF from $\psi_2$-Orlicz membership**: on a probability space, any
mean-zero a.e. strongly measurable random variable $X \in L^{\psi_2}(\mu)$ satisfies
`HasSubgaussianMGF` with variance proxy `6 * psiOrliczNorm 2 X μ ^ 2`. -/
theorem hasSubgaussianMGF_of_psiOrliczNorm_two [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hmean : μ[X] = 0) (hmem : MemOrliczPsi 2 X μ) :
    HasSubgaussianMGF X (NNReal.mk (6 * psiOrliczNorm 2 X μ ^ 2) (by positivity)) μ := by
  have h := hasSubgaussianMGF_of_eOrliczPsiNorm_two_le hX hmean
    (psiOrliczNorm_nonneg 2 X μ) (by rw [psiOrliczNorm_def, ENNReal.ofReal_toReal hmem])
  have heq : (6 * NNReal.mk (psiOrliczNorm 2 X μ ^ 2) (sq_nonneg _) : ℝ≥0) =
      NNReal.mk (6 * psiOrliczNorm 2 X μ ^ 2) (by positivity) := by
    ext
    simp
  exact heq ▸ h

/-- **Centered MGF equivalence with $\psi_2$-Orlicz membership**: for a mean-zero random variable
$X$ on a probability space, existence of a sub-Gaussian MGF variance proxy is equivalent to
a.e. strong measurability together with `MemOrliczPsi 2 X μ`. -/
theorem mgfBound_iff_memOrliczPsi_two [IsProbabilityMeasure μ] (hmean : μ[X] = 0) :
    (∃ c : ℝ≥0, HasSubgaussianMGF X c μ) ↔
      AEStronglyMeasurable X μ ∧ MemOrliczPsi 2 X μ := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae hc.ae_eq_zero_of_hasSubgaussianMGF_zero,
        eOrliczPsiNorm_zero zero_lt_two]
      exact ENNReal.zero_ne_top
    · have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
      have hs_pos : 0 < Real.sqrt (2 * (c : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have htail := SubgaussianInterop.chernoffTail_of_hasSubgaussianMGF hc
      exact memOrliczPsi_two_of_tail hc.aestronglyMeasurable zero_lt_two hs_pos
        fun t ht ↦ htail.measureReal_abs_ge_le hs_pos ht
  · rintro ⟨hmeas, hmem⟩
    exact ⟨_, hasSubgaussianMGF_of_psiOrliczNorm_two hmeas hmean hmem⟩

end Characterizations

/-! ### 2. Cross-Stack Sub-Exponential Calculus and Interoperability Bridges -/

section SubExponentialCalculusAndBridges

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}

/-- **Monotonicity of `TauCeti.Probability.HasSubexponentialMGF`**: increasing the scale parameter
$K \le K'$ preserves one-parameter sub-exponentiality. -/
theorem hasSubexponentialMGF_mono {K K' : ℝ}
    (h : TauCeti.Probability.HasSubexponentialMGF X K μ) (hle : K ≤ K') :
    TauCeti.Probability.HasSubexponentialMGF X K' μ := by
  have hK' : 0 < K' := h.parameter_pos.trans_le hle
  have hinv : K'⁻¹ ≤ K⁻¹ := inv_anti₀ h.parameter_pos hle
  refine ⟨hK', h.integrable, fun t ht ↦ h.integrable_exp_mul_centered t (ht.trans hinv),
    fun t ht ↦ (h.centered_mgf_le t (ht.trans hinv)).trans (Real.exp_le_exp.mpr ?_)⟩
  have hsq : K ^ 2 ≤ K' ^ 2 := sq_le_sq' (by linarith [h.parameter_pos]) hle
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg t)

/-- **Nonzero scalar multiplication for `TauCeti.Probability.HasSubexponentialMGF`**: multiplying
$X$ by $a \ne 0$ scales the sub-exponential parameter $K$ to $|a| K$. -/
theorem hasSubexponentialMGF_const_mul {K a : ℝ}
    (h : TauCeti.Probability.HasSubexponentialMGF X K μ) (ha : a ≠ 0) :
    TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ a * X ω) (|a| * K) μ := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have haK_pos : 0 < |a| * K := mul_pos ha_pos h.parameter_pos
  have hmean : μ[fun ω ↦ a * X ω] = a * μ[X] := integral_const_mul a X
  have hcenter : (fun ω ↦ a * X ω - μ[fun ω ↦ a * X ω]) = fun ω ↦ a * (X ω - μ[X]) := by
    funext ω
    rw [hmean]
    ring
  have hat {t : ℝ} (ht : |t| ≤ (|a| * K)⁻¹) : |a * t| ≤ K⁻¹ := by
    rw [abs_mul]
    rw [mul_inv] at ht
    exact (le_inv_mul_iff₀ ha_pos).mp ht
  refine ⟨haK_pos, h.integrable.const_mul a, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [show (fun ω ↦ Real.exp (t * (a * X ω - μ[fun ω ↦ a * X ω]))) =
        fun ω ↦ Real.exp ((a * t) * (X ω - μ[X])) by
      funext ω
      rw [hmean]
      congr 1
      ring]
    exact h.integrable_exp_mul_centered (a * t) (hat ht)
  · rw [hcenter, mgf_const_mul]
    refine (h.centered_mgf_le (a * t) (hat ht)).trans_eq ?_
    congr 1
    rw [mul_pow, mul_pow, sq_abs]
    ring

/-- **Almost-everywhere congruence for `TauCeti.Probability.HasSubexponentialMGF`**: if $X = Y$
$\mu$-a.e. and $X$ is $K$-sub-exponential, then $Y$ is $K$-sub-exponential. -/
theorem hasSubexponentialMGF_congr {K : ℝ}
    (h : TauCeti.Probability.HasSubexponentialMGF X K μ) (hXY : X =ᵐ[μ] Y) :
    TauCeti.Probability.HasSubexponentialMGF Y K μ := by
  have hsub : (fun ω ↦ X ω - μ[X]) =ᵐ[μ] fun ω ↦ Y ω - μ[Y] :=
    hXY.mono fun ω hω ↦ by dsimp; rw [hω, integral_congr_ae hXY]
  refine ⟨h.parameter_pos, h.integrable.congr hXY, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (h.integrable_exp_mul_centered t ht).congr
      (hsub.mono fun _ (hω : X _ - μ[X] = Y _ - μ[Y]) ↦ by dsimp; rw [hω])
  · exact (mgf_congr hsub.symm).trans_le (h.centered_mgf_le t ht)

/-- **Bridge from `TauCeti.Probability.HasSubexponentialMGF` to `HasSubexponentialParamMGF`**:
one-parameter $K$-sub-exponentiality implies two-parameter $(\sqrt{2} K, K)$-sub-exponentiality. -/
theorem hasSubexponentialMGF_to_param {K : ℝ}
    (h : TauCeti.Probability.HasSubexponentialMGF X K μ) :
    HasSubexponentialParamMGF X (Real.sqrt 2 * K) K μ :=
  HasSubexponentialParamMGF.of_hasSubexponentialMGF h

/-- **Bridge from `HasSubexponentialParamMGF` to `TauCeti.Probability.HasSubexponentialMGF`**:
two-parameter $(\nu, \alpha)$-sub-exponentiality implies one-parameter sub-exponentiality with
parameter $\max(\nu, 2 \alpha)$. -/
theorem hasSubexponentialParamMGF_to_tauCeti {ν α : ℝ}
    (h : HasSubexponentialParamMGF X ν α μ) :
    TauCeti.Probability.HasSubexponentialMGF X (max ν (2 * α)) μ := by
  refine hasSubexponentialMGF_mono h.hasSubexponentialMGF (max_le_max ?_ le_rfl)
  exact div_le_self h.ν_nonneg (Real.one_le_sqrt.mpr (by norm_num))

/-- **Bridge from centered `TauCeti.Probability.HasSubexponentialMGF` to `HasTwoSidedSubGammaMGF`**:
a mean-zero $K$-sub-exponential variable is two-sided sub-gamma with parameters $(2 K^2, K)$. -/
theorem hasSubexponentialMGF_to_twoSidedSubGamma {K : ℝ}
    (h : TauCeti.Probability.HasSubexponentialMGF X K μ) (hmean : μ[X] = 0) :
    HasTwoSidedSubGammaMGF X (NNReal.mk (2 * K ^ 2) (by positivity))
      (NNReal.mk K h.parameter_pos.le) μ := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hK : 0 < K := h.parameter_pos
  have ht_le {t : ℝ} (ht : K * |t| < 1) : |t| ≤ K⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀' hK).mpr (by linarith)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [hmean, sub_zero] using h.integrable_exp_mul_centered t (ht_le ht)
  · have hmgf : mgf X μ t ≤ Real.exp (K ^ 2 * t ^ 2) := by
      simpa only [hmean, sub_zero] using h.centered_mgf_le t (ht_le ht)
    refine hmgf.trans (Real.exp_le_exp.mpr ?_)
    have hden_pos : 0 < 1 - K * |t| := sub_pos.mpr ht
    have hden_le : 1 - K * |t| ≤ 1 := sub_le_self 1 (mul_nonneg hK.le (abs_nonneg t))
    calc K ^ 2 * t ^ 2
        = (2 * K ^ 2) * t ^ 2 / (2 * 1) := by ring
      _ ≤ (2 * K ^ 2) * t ^ 2 / (2 * (1 - K * |t|)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- **Bridge from `HasTwoSidedSubGammaMGF` to `TauCeti.Probability.HasSubexponentialMGF`**:
a two-sided sub-gamma random variable with parameters $(v, c)$ satisfying
$\max(\sqrt{v}, 2 c) > 0$ is sub-exponential with parameter $\max(\sqrt{v}, 2 c)$. -/
theorem twoSidedSubGamma_to_hasSubexponentialMGF {v c : ℝ≥0}
    (h : HasTwoSidedSubGammaMGF X v c μ)
    (hpos : 0 < max (Real.sqrt (v : ℝ)) (2 * (c : ℝ))) :
    TauCeti.Probability.HasSubexponentialMGF X (max (Real.sqrt (v : ℝ)) (2 * (c : ℝ))) μ := by
  set K : ℝ := max (Real.sqrt (v : ℝ)) (2 * (c : ℝ))
  have hmean : μ[X] = 0 := h.integral_eq_zero
  have hct_le {t : ℝ} (ht : |t| ≤ K⁻¹) : (c : ℝ) * |t| ≤ 1 / 2 := by
    have h2cK : 2 * (c : ℝ) ≤ K := le_max_right _ _
    have hKt : K * |t| ≤ 1 := (mul_le_mul_of_nonneg_left ht hpos.le).trans_eq
      (mul_inv_cancel₀ hpos.ne')
    nlinarith [abs_nonneg t]
  refine ⟨hpos, h.integrable, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hct : (c : ℝ) * |t| < 1 := (hct_le ht).trans_lt (by norm_num)
    simpa only [hmean, sub_zero] using h.integrable_exp_mul hct
  · have hct_half : (c : ℝ) * |t| ≤ 1 / 2 := hct_le ht
    have hct : (c : ℝ) * |t| < 1 := hct_half.trans_lt (by norm_num)
    have hmgf : mgf (fun ω ↦ X ω - μ[X]) μ t ≤
        Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * |t|))) := by
      simpa only [hmean, sub_zero] using h.mgf_le hct
    refine hmgf.trans (Real.exp_le_exp.mpr ?_)
    have hvK : (v : ℝ) ≤ K ^ 2 := by
      rw [← Real.sq_sqrt v.coe_nonneg]
      exact sq_le_sq' (by linarith [Real.sqrt_nonneg (v : ℝ)]) (le_max_left _ _)
    calc (v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * |t|))
        ≤ (v : ℝ) * t ^ 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)
      _ = (v : ℝ) * t ^ 2 := div_one _
      _ ≤ K ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hvK (sq_nonneg t)

end SubExponentialCalculusAndBridges

/-! ### 3. Squaring and Product Transfer from Sub-Gaussian to Sub-Exponential -/

section SquaringAndProductTransfer

private lemma exp_le_one_add_add_half_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    let f : ℝ → ℝ := fun x ↦ 1 + x + (x ^ 2 / 2 - 1) * Real.exp x
    let f' : ℝ → ℝ := fun x ↦ 1 + (x ^ 2 / 2 + x - 1) * Real.exp x
    have hf' : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - 1) x x := by
        have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ((2 * x ^ 1) / 2) x :=
          (hasDerivAt_pow 2 x).div_const 2
        simpa using (hp.sub_const 1).congr_deriv (by ring)
      exact (h1.add (h2.mul (Real.hasDerivAt_exp x))).congr_deriv (by dsimp only [f']; ring)
    have hf'' : ∀ x : ℝ, HasDerivAt f' ((x ^ 2 / 2 + 2 * x) * Real.exp x) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 + y - 1) (x + 1) x := by
        have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ((2 * x ^ 1) / 2) x :=
          (hasDerivAt_pow 2 x).div_const 2
        exact ((hp.add (hasDerivAt_id x)).sub_const 1).congr_deriv (by ring)
      exact ((hasDerivAt_const x (1 : ℝ)).add
        (h1.mul (Real.hasDerivAt_exp x))).congr_deriv (by ring)
    have hf'_mono : MonotoneOn f' (Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hf'' x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf'' x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hf'' x).deriv]
          have hx0 : 0 ≤ x := interior_subset hx
          positivity)
    have hf_mono : MonotoneOn f (Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hf' x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf' x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hf' x).deriv]
          have hx0 : 0 ≤ x := interior_subset hx
          simpa [f'] using hf'_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx0) hx0)
    have h0 := hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
    dsimp only [f] at h0
    norm_num at h0
    linarith
  · let g : ℝ → ℝ := fun x ↦ 1 + x + x ^ 2 / 2 - Real.exp x
    have hg : ∀ x : ℝ, HasDerivAt g (1 + x - Real.exp x) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      exact ((h1.add h2).sub (Real.hasDerivAt_exp x)).congr_deriv (by ring)
    have hg_anti : Antitone g :=
      antitone_of_deriv_nonpos (fun x ↦ (hg x).differentiableAt) fun x ↦ by
        rw [(hg x).deriv]
        linarith [Real.add_one_le_exp x]
    have h0 : g 0 ≤ g u := hg_anti hu
    dsimp only [g] at h0
    norm_num at h0
    have hexp1 : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    have hsq : u ^ 2 / 2 ≤ u ^ 2 / 2 * Real.exp |u| := by nlinarith [sq_nonneg u]
    linarith

private lemma half_sq_le_inv_sq_mul_exp_mul_abs {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    y ^ 2 / 2 ≤ δ⁻¹ ^ 2 * Real.exp (δ * |y|) := by
  have hw : 0 ≤ δ * |y| := mul_nonneg hδ.le (abs_nonneg y)
  have hsum := Real.sum_le_exp_of_nonneg hw 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  have hhalf : (δ * |y|) ^ 2 / 2 ≤ Real.exp (δ * |y|) := by linarith
  calc y ^ 2 / 2
      = δ⁻¹ ^ 2 * ((δ * |y|) ^ 2 / 2) := by
          rw [mul_pow, sq_abs]
          field_simp [hδ.ne']
    _ ≤ δ⁻¹ ^ 2 * Real.exp (δ * |y|) :=
        mul_le_mul_of_nonneg_left hhalf (sq_nonneg δ⁻¹)

private lemma exp_one_div_four_le : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h1 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) h1
  rw [inv_inv] at h2
  linarith

private lemma sqrt_two_le_three_halves : Real.sqrt 2 ≤ 3 / 2 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma integrable_sq_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (hc : 0 < c) :
    Integrable (fun ω ↦ X ω ^ 2) μ := by
  have hc_pos : (0 : ℝ) < c := hc
  set γ : ℝ := (4 * (c : ℝ))⁻¹
  have hγ_pos : 0 < γ := by positivity
  have h2γc : 2 * γ * (c : ℝ) < 1 := by
    dsimp [γ]
    field_simp
    norm_num
  have hexp := hX.integrable_exp_mul_sq_subgaussian_product h2γc
  refine (hexp.const_mul γ⁻¹).mono' ((hX.aemeasurable.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg (X ω))]
  have h1 : γ * X ω ^ 2 ≤ Real.exp (γ * X ω ^ 2) := by
    linarith [Real.add_one_le_exp (γ * X ω ^ 2)]
  calc X ω ^ 2 = γ⁻¹ * (γ * X ω ^ 2) := by field_simp [hγ_pos.ne']
    _ ≤ γ⁻¹ * Real.exp (γ * X ω ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hγ_pos.le)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Squaring transfer from sub-Gaussian to sub-exponential**: if `HasSubgaussianMGF X c μ` with
$c > 0$ on a probability space, then $X^2$ is sub-exponential with parameter $12 c$. -/
theorem square_subGaussian_to_subExponential {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (hc : 0 < c) :
    TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ X ω ^ 2) (12 * (c : ℝ)) μ := by
  have hc_pos : (0 : ℝ) < c := hc
  have hK_pos : 0 < 12 * (c : ℝ) := by positivity
  have hsq_int : Integrable (fun ω ↦ X ω ^ 2) μ := integrable_sq_of_hasSubgaussianMGF hX hc
  set m : ℝ := μ[fun ω ↦ X ω ^ 2]
  have hm_nonneg : 0 ≤ m := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  have hm_le : m ≤ (c : ℝ) := SubgaussianInterop.integral_sq_le_of_hasSubgaussianMGF hX
  refine ⟨hK_pos, hsq_int, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h12tc : |t| * (12 * (c : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right ht hK_pos.le).trans_eq (inv_mul_cancel₀ hK_pos.ne')
    have h2tc : 2 * t * (c : ℝ) < 1 := by
      have hab := abs_le.mp ht
      nlinarith [le_abs_self t]
    rw [show (fun ω ↦ Real.exp (t * (X ω ^ 2 - m))) =
        fun ω ↦ Real.exp (-t * m) * Real.exp (t * X ω ^ 2) by
      funext ω
      rw [← Real.exp_add]
      congr 1
      ring]
    exact (hX.integrable_exp_mul_sq_subgaussian_product h2tc).const_mul _
  · set δ : ℝ := (8 * (c : ℝ))⁻¹
    set γ : ℝ := δ + |t|
    have hδ_pos : 0 < δ := by positivity
    have hγ_pos : 0 < γ := by positivity
    have h12tc : |t| * (12 * (c : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right ht hK_pos.le).trans_eq (inv_mul_cancel₀ hK_pos.ne')
    have h8δc : δ * (8 * (c : ℝ)) = 1 := inv_mul_cancel₀ (by positivity)
    have h4γc : 4 * γ * (c : ℝ) ≤ 1 := by
      dsimp [γ]
      linarith
    have hint_γ : Integrable (fun ω ↦ Real.exp (γ * X ω ^ 2)) μ :=
      hX.integrable_exp_mul_sq_subgaussian_product (by linarith)
    have hmgf_γ : ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ ≤ Real.sqrt 2 :=
      hX.integral_exp_mul_sq_le_sqrt_two h4γc
    have hγm : γ * m ≤ 1 / 4 := by
      have h1 : γ * m ≤ γ * (c : ℝ) := mul_le_mul_of_nonneg_left hm_le hγ_pos.le
      linarith
    have hexp_γm : Real.exp (γ * m) ≤ 4 / 3 :=
      (Real.exp_le_exp.mpr hγm).trans exp_one_div_four_le
    set A : ℝ := t ^ 2 * δ⁻¹ ^ 2 * Real.exp (γ * m)
    have hA_nonneg : 0 ≤ A := by positivity
    have hpt (ω : Ω) : Real.exp (t * (X ω ^ 2 - m)) ≤
        (1 + t * (X ω ^ 2 - m)) + A * Real.exp (γ * X ω ^ 2) := by
      set y : ℝ := X ω ^ 2 - m
      have h1 := exp_le_one_add_add_half_sq_mul_exp_abs (t * y)
      have h2 := half_sq_le_inv_sq_mul_exp_mul_abs hδ_pos y
      have hy_abs : |y| ≤ X ω ^ 2 + m := by
        calc |X ω ^ 2 - m| ≤ |X ω ^ 2| + |m| := abs_sub _ _
          _ = X ω ^ 2 + m := by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hm_nonneg]
      have h3 : y ^ 2 / 2 * Real.exp |t * y| ≤
          δ⁻¹ ^ 2 * Real.exp (γ * m) * Real.exp (γ * X ω ^ 2) := by
        calc y ^ 2 / 2 * Real.exp |t * y|
            ≤ (δ⁻¹ ^ 2 * Real.exp (δ * |y|)) * Real.exp (|t| * |y|) := by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
          _ = δ⁻¹ ^ 2 * Real.exp (γ * |y|) := by
                rw [mul_assoc, ← Real.exp_add]
                congr 2
                dsimp [γ]
                ring
          _ ≤ δ⁻¹ ^ 2 * Real.exp (γ * (X ω ^ 2 + m)) := by
                gcongr
          _ = δ⁻¹ ^ 2 * Real.exp (γ * m) * Real.exp (γ * X ω ^ 2) := by
                rw [show γ * (X ω ^ 2 + m) = γ * m + γ * X ω ^ 2 by ring, Real.exp_add]
                ring
      have h4 : (t * y) ^ 2 / 2 * Real.exp |t * y| ≤ A * Real.exp (γ * X ω ^ 2) := by
        rw [mul_pow, show t ^ 2 * y ^ 2 / 2 * Real.exp |t * y| =
            t ^ 2 * (y ^ 2 / 2 * Real.exp |t * y|) by ring]
        exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg t)).trans_eq (by dsimp [A]; ring)
      linarith
    have hint_sub : Integrable (fun ω ↦ X ω ^ 2 - m) μ := hsq_int.sub (integrable_const m)
    have hint_lin : Integrable (fun ω ↦ 1 + t * (X ω ^ 2 - m)) μ :=
      (integrable_const (1 : ℝ)).add (hint_sub.const_mul t)
    have hint_rhs : Integrable (fun ω ↦ (1 + t * (X ω ^ 2 - m)) + A * Real.exp (γ * X ω ^ 2)) μ :=
      hint_lin.add (hint_γ.const_mul A)
    have hint_exp : Integrable (fun ω ↦ Real.exp (t * (X ω ^ 2 - m))) μ := by
      have h2tc : 2 * t * (c : ℝ) < 1 := by
        have hab := abs_le.mp ht
        nlinarith [le_abs_self t]
      rw [show (fun ω ↦ Real.exp (t * (X ω ^ 2 - m))) =
          fun ω ↦ Real.exp (-t * m) * Real.exp (t * X ω ^ 2) by
        funext ω
        rw [← Real.exp_add]
        congr 1
        ring]
      exact (hX.integrable_exp_mul_sq_subgaussian_product h2tc).const_mul _
    have hint_lin_eq : ∫ ω, (1 + t * (X ω ^ 2 - m)) ∂μ = 1 := by
      rw [integral_add (integrable_const (1 : ℝ)) (hint_sub.const_mul t), integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_sub hsq_int (integrable_const m),
        integral_const, probReal_univ, one_smul]
      simp [m]
    rw [mgf]
    have hint_mono : ∫ ω, Real.exp (t * (X ω ^ 2 - m)) ∂μ ≤
        1 + A * ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ := by
      calc ∫ ω, Real.exp (t * (X ω ^ 2 - m)) ∂μ
          ≤ ∫ ω, ((1 + t * (X ω ^ 2 - m)) + A * Real.exp (γ * X ω ^ 2)) ∂μ :=
            integral_mono hint_exp hint_rhs hpt
        _ = (∫ ω, (1 + t * (X ω ^ 2 - m)) ∂μ) + ∫ ω, A * Real.exp (γ * X ω ^ 2) ∂μ :=
            integral_add hint_lin (hint_γ.const_mul A)
        _ = 1 + A * ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ := by
            rw [hint_lin_eq, integral_const_mul]
    have hδ_inv : δ⁻¹ ^ 2 = 64 * (c : ℝ) ^ 2 := by
      dsimp [δ]
      rw [inv_inv]
      ring
    have hA_bound : A * ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ ≤ (12 * (c : ℝ)) ^ 2 * t ^ 2 := by
      calc A * ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ
          = t ^ 2 * δ⁻¹ ^ 2 * Real.exp (γ * m) * ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ := rfl
        _ ≤ t ^ 2 * (64 * (c : ℝ) ^ 2) * (4 / 3) * (3 / 2) := by
            rw [hδ_inv]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_γm (by positivity))
              (hmgf_γ.trans sqrt_two_le_three_halves) (integral_nonneg fun _ ↦ Real.exp_nonneg _)
              (by positivity)
        _ = 128 * (c : ℝ) ^ 2 * t ^ 2 := by ring
        _ ≤ 144 * (c : ℝ) ^ 2 * t ^ 2 := by nlinarith [sq_nonneg (c : ℝ), sq_nonneg t]
        _ = (12 * (c : ℝ)) ^ 2 * t ^ 2 := by ring
    have h1_le : 1 + A * ∫ ω, Real.exp (γ * X ω ^ 2) ∂μ ≤
        Real.exp ((12 * (c : ℝ)) ^ 2 * t ^ 2) := by
      have hexp1 : 1 + (12 * (c : ℝ)) ^ 2 * t ^ 2 ≤ Real.exp ((12 * (c : ℝ)) ^ 2 * t ^ 2) := by
        linarith [Real.add_one_le_exp ((12 * (c : ℝ)) ^ 2 * t ^ 2)]
      linarith
    exact hint_mono.trans h1_le

/-- **Centered-shift squaring transfer**: if $X - \mu[X]$ has a sub-Gaussian MGF with parameter
$c > 0$ on a probability space, then $(X - \mu[X])^2$ is sub-exponential with parameter $12 c$. -/
theorem square_subGaussian_centered_to_subExponential {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF (fun ω ↦ X ω - μ[X]) c μ) (hc : 0 < c) :
    TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ (X ω - μ[X]) ^ 2) (12 * (c : ℝ)) μ :=
  square_subGaussian_to_subExponential hX hc

/-- **Product transfer from sub-Gaussian to sub-exponential**: if $X$ and $Y$ are $c_1$- and
$c_2$-sub-Gaussian on a probability space ($c_1, c_2 > 0$, with no independence assumption), then
$X Y$ is sub-exponential with parameter $16 \sqrt{c_1 c_2}$. -/
theorem prod_subGaussian_to_subExponential {X Y : Ω → ℝ} {c₁ c₂ : ℝ≥0}
    (hX : HasSubgaussianMGF X c₁ μ) (hY : HasSubgaussianMGF Y c₂ μ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ X ω * Y ω)
      (16 * Real.sqrt ((c₁ : ℝ) * c₂)) μ := by
  have hc₁_pos : (0 : ℝ) < c₁ := hc₁
  have hc₂_pos : (0 : ℝ) < c₂ := hc₂
  set s : ℝ := Real.sqrt ((c₁ : ℝ) * c₂)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hc₁_pos hc₂_pos)
  have hK_pos : 0 < 16 * s := by positivity
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) μ := integrable_sq_of_hasSubgaussianMGF hX hc₁
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := integrable_sq_of_hasSubgaussianMGF hY hc₂
  have hX_mem2 : MemLp X 2 μ := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hX2_int
  have hY_mem2 : MemLp Y 2 μ := (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr hY2_int
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) μ := hX_mem2.integrable_mul hY_mem2
  set m : ℝ := μ[fun ω ↦ X ω * Y ω]
  have hX_abs : MemLp (fun ω ↦ |X ω|) 2 μ := hX_mem2.abs
  have hY_abs : MemLp (fun ω ↦ |Y ω|) 2 μ := hY_mem2.abs
  have hm_abs : |m| ≤ s := by
    calc |∫ ω, X ω * Y ω ∂μ|
        ≤ ∫ ω, |X ω * Y ω| ∂μ := abs_integral_le_integral_abs
      _ = ∫ ω, |X ω| * |Y ω| ∂μ := by simp_rw [abs_mul]
      _ ≤ (∫ ω, |X ω| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
            (∫ ω, |Y ω| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
          integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
            (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ abs_nonneg _)
            (by simpa only [ENNReal.ofReal_ofNat] using hX_abs)
            (by simpa only [ENNReal.ofReal_ofNat] using hY_abs)
      _ = Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * Real.sqrt (∫ ω, Y ω ^ 2 ∂μ) := by
          simp_rw [Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]
      _ ≤ Real.sqrt (c₁ : ℝ) * Real.sqrt (c₂ : ℝ) := by
          gcongr
          · exact SubgaussianInterop.integral_sq_le_of_hasSubgaussianMGF hX
          · exact SubgaussianInterop.integral_sq_le_of_hasSubgaussianMGF hY
      _ = s := (Real.sqrt_mul hc₁_pos.le (c₂ : ℝ)).symm
  refine ⟨hK_pos, hXY_int, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h16ts : |t| * (16 * s) ≤ 1 :=
      (mul_le_mul_of_nonneg_right ht hK_pos.le).trans_eq (inv_mul_cancel₀ hK_pos.ne')
    have h2ts : 2 * |t| * s < 1 := by linarith
    rw [show (fun ω ↦ Real.exp (t * (X ω * Y ω - m))) =
        fun ω ↦ Real.exp (-t * m) * Real.exp (t * (X ω * Y ω)) by
      funext ω
      rw [← Real.exp_add]
      congr 1
      ring]
    exact (hX.integrable_exp_mul_mul hY h2ts).const_mul _
  · set δ : ℝ := (8 * s)⁻¹
    set γ : ℝ := δ + |t|
    have hδ_pos : 0 < δ := by positivity
    have hγ_pos : 0 < γ := by positivity
    have h16ts : |t| * (16 * s) ≤ 1 :=
      (mul_le_mul_of_nonneg_right ht hK_pos.le).trans_eq (inv_mul_cancel₀ hK_pos.ne')
    have h8δs : δ * (8 * s) = 1 := inv_mul_cancel₀ (by positivity)
    have hγs : γ * s ≤ 3 / 16 := by
      dsimp [γ]
      linarith
    have h2γs : 2 * |γ| * s < 1 := by
      rw [abs_of_pos hγ_pos]
      linarith
    have h2neg_γs : 2 * |-γ| * s < 1 := by
      rw [abs_neg, abs_of_pos hγ_pos]
      linarith
    have hint_pos : Integrable (fun ω ↦ Real.exp (γ * (X ω * Y ω))) μ :=
      hX.integrable_exp_mul_mul hY h2γs
    have hint_neg : Integrable (fun ω ↦ Real.exp ((-γ) * (X ω * Y ω))) μ :=
      hX.integrable_exp_mul_mul hY h2neg_γs
    have hrpow_le {r : ℝ} (hr : 2 * |r| * s ≤ 3 / 8) :
        (1 - 2 * |r| * s) ^ (-(1 / 2 : ℝ)) ≤ 3 / 2 := by
      have hu : 0 < 1 - 2 * |r| * s := by linarith
      rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
      have hsqrt_le : (2 / 3 : ℝ) ≤ Real.sqrt (1 - 2 * |r| * s) :=
        Real.le_sqrt_of_sq_le (by linarith)
      exact (inv_anti₀ (by norm_num) hsqrt_le).trans_eq (by norm_num)
    have hmgf_pos : ∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ ≤ 3 / 2 :=
      (hX.integral_exp_mul_mul_le_rpow hY h2γs).trans
        (hrpow_le (by rw [abs_of_pos hγ_pos]; linarith))
    have hmgf_neg : ∫ ω, Real.exp ((-γ) * (X ω * Y ω)) ∂μ ≤ 3 / 2 :=
      (hX.integral_exp_mul_mul_le_rpow hY h2neg_γs).trans
        (hrpow_le (by rw [abs_neg, abs_of_pos hγ_pos]; linarith))
    have hγm : γ * |m| ≤ 1 / 4 := by
      have h1 : γ * |m| ≤ γ * s := mul_le_mul_of_nonneg_left hm_abs hγ_pos.le
      linarith
    have hexp_γm : Real.exp (γ * |m|) ≤ 4 / 3 :=
      (Real.exp_le_exp.mpr hγm).trans exp_one_div_four_le
    set A : ℝ := t ^ 2 * δ⁻¹ ^ 2 * Real.exp (γ * |m|)
    have hA_nonneg : 0 ≤ A := by positivity
    have hpt (ω : Ω) : Real.exp (t * (X ω * Y ω - m)) ≤
        (1 + t * (X ω * Y ω - m)) +
          A * (Real.exp (γ * (X ω * Y ω)) + Real.exp ((-γ) * (X ω * Y ω))) := by
      set y : ℝ := X ω * Y ω - m
      have h1 := exp_le_one_add_add_half_sq_mul_exp_abs (t * y)
      have h2 := half_sq_le_inv_sq_mul_exp_mul_abs hδ_pos y
      have hy_abs : |y| ≤ |X ω * Y ω| + |m| := abs_sub _ _
      have hexp_abs_xy : Real.exp (γ * |X ω * Y ω|) ≤
          Real.exp (γ * (X ω * Y ω)) + Real.exp ((-γ) * (X ω * Y ω)) := by
        rcases le_total 0 (X ω * Y ω) with hxy | hxy
        · rw [abs_of_nonneg hxy]
          exact le_add_of_nonneg_right (Real.exp_nonneg _)
        · rw [abs_of_nonpos hxy, mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (Real.exp_nonneg _)
      have h3 : y ^ 2 / 2 * Real.exp |t * y| ≤
          δ⁻¹ ^ 2 * Real.exp (γ * |m|) *
            (Real.exp (γ * (X ω * Y ω)) + Real.exp ((-γ) * (X ω * Y ω))) := by
        calc y ^ 2 / 2 * Real.exp |t * y|
            ≤ (δ⁻¹ ^ 2 * Real.exp (δ * |y|)) * Real.exp (|t| * |y|) := by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
          _ = δ⁻¹ ^ 2 * Real.exp (γ * |y|) := by
                rw [mul_assoc, ← Real.exp_add]
                congr 2
                dsimp [γ]
                ring
          _ ≤ δ⁻¹ ^ 2 * Real.exp (γ * (|X ω * Y ω| + |m|)) := by
                gcongr
          _ = δ⁻¹ ^ 2 * Real.exp (γ * |m|) * Real.exp (γ * |X ω * Y ω|) := by
                rw [show γ * (|X ω * Y ω| + |m|) = γ * |m| + γ * |X ω * Y ω| by ring, Real.exp_add]
                ring
          _ ≤ δ⁻¹ ^ 2 * Real.exp (γ * |m|) *
                (Real.exp (γ * (X ω * Y ω)) + Real.exp ((-γ) * (X ω * Y ω))) :=
                mul_le_mul_of_nonneg_left hexp_abs_xy (by positivity)
      have h4 : (t * y) ^ 2 / 2 * Real.exp |t * y| ≤
          A * (Real.exp (γ * (X ω * Y ω)) + Real.exp ((-γ) * (X ω * Y ω))) := by
        rw [mul_pow, show t ^ 2 * y ^ 2 / 2 * Real.exp |t * y| =
            t ^ 2 * (y ^ 2 / 2 * Real.exp |t * y|) by ring]
        exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg t)).trans_eq (by dsimp [A]; ring)
      linarith
    have hint_sub : Integrable (fun ω ↦ X ω * Y ω - m) μ := hXY_int.sub (integrable_const m)
    have hint_lin : Integrable (fun ω ↦ 1 + t * (X ω * Y ω - m)) μ :=
      (integrable_const (1 : ℝ)).add (hint_sub.const_mul t)
    have hint_sum : Integrable
        (fun ω ↦ Real.exp (γ * (X ω * Y ω)) + Real.exp ((-γ) * (X ω * Y ω))) μ :=
      hint_pos.add hint_neg
    have hint_rhs : Integrable
        (fun ω ↦ (1 + t * (X ω * Y ω - m)) +
          A * (Real.exp (γ * (X ω * Y ω)) + Real.exp ((-γ) * (X ω * Y ω)))) μ :=
      hint_lin.add (hint_sum.const_mul A)
    have hint_exp : Integrable (fun ω ↦ Real.exp (t * (X ω * Y ω - m))) μ := by
      have h2ts : 2 * |t| * s < 1 := by linarith
      rw [show (fun ω ↦ Real.exp (t * (X ω * Y ω - m))) =
          fun ω ↦ Real.exp (-t * m) * Real.exp (t * (X ω * Y ω)) by
        funext ω
        rw [← Real.exp_add]
        congr 1
        ring]
      exact (hX.integrable_exp_mul_mul hY h2ts).const_mul _
    have hint_lin_eq : ∫ ω, (1 + t * (X ω * Y ω - m)) ∂μ = 1 := by
      rw [integral_add (integrable_const (1 : ℝ)) (hint_sub.const_mul t), integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_sub hXY_int (integrable_const m),
        integral_const, probReal_univ, one_smul]
      simp [m]
    rw [mgf]
    have hint_mono : ∫ ω, Real.exp (t * (X ω * Y ω - m)) ∂μ ≤
        1 + A * (∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ +
          ∫ ω, Real.exp ((-γ) * (X ω * Y ω)) ∂μ) := by
      calc ∫ ω, Real.exp (t * (X ω * Y ω - m)) ∂μ
          ≤ ∫ ω, ((1 + t * (X ω * Y ω - m)) +
              A * (Real.exp (γ * (X ω * Y ω)) + Real.exp ((-γ) * (X ω * Y ω)))) ∂μ :=
            integral_mono hint_exp hint_rhs hpt
        _ = (∫ ω, (1 + t * (X ω * Y ω - m)) ∂μ) +
              ∫ ω, A * (Real.exp (γ * (X ω * Y ω)) + Real.exp ((-γ) * (X ω * Y ω))) ∂μ :=
            integral_add hint_lin (hint_sum.const_mul A)
        _ = 1 + A * (∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ +
              ∫ ω, Real.exp ((-γ) * (X ω * Y ω)) ∂μ) := by
            rw [hint_lin_eq, integral_const_mul, integral_add hint_pos hint_neg]
    have hδ_inv : δ⁻¹ ^ 2 = 64 * s ^ 2 := by
      dsimp [δ]
      rw [inv_inv]
      ring
    have hsum_bound : ∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ +
        ∫ ω, Real.exp ((-γ) * (X ω * Y ω)) ∂μ ≤ 3 := by linarith
    have hsum_nonneg : 0 ≤ ∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ +
        ∫ ω, Real.exp ((-γ) * (X ω * Y ω)) ∂μ :=
      add_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)
        (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    have hA_bound : A * (∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ +
        ∫ ω, Real.exp ((-γ) * (X ω * Y ω)) ∂μ) ≤ (16 * s) ^ 2 * t ^ 2 := by
      calc A * (∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ +
              ∫ ω, Real.exp ((-γ) * (X ω * Y ω)) ∂μ)
          ≤ t ^ 2 * (64 * s ^ 2) * (4 / 3) * 3 := by
              dsimp [A]
              rw [hδ_inv]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_γm (by positivity))
                hsum_bound hsum_nonneg (by positivity)
        _ = (16 * s) ^ 2 * t ^ 2 := by ring
    have h1_le : 1 + A * (∫ ω, Real.exp (γ * (X ω * Y ω)) ∂μ +
        ∫ ω, Real.exp ((-γ) * (X ω * Y ω)) ∂μ) ≤ Real.exp ((16 * s) ^ 2 * t ^ 2) := by
      have hexp1 : 1 + (16 * s) ^ 2 * t ^ 2 ≤ Real.exp ((16 * s) ^ 2 * t ^ 2) := by
        linarith [Real.add_one_le_exp ((16 * s) ^ 2 * t ^ 2)]
      linarith
    exact hint_mono.trans h1_le

end SquaringAndProductTransfer

/-! ### 4. Two-Regime Bernstein Tail Inequalities for Independent Sub-Exponential Sums -/

section BernsteinTail

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **One-sided two-regime Bernstein inequality for independent sub-exponential sums**:
for mutually independent centered variables `X i` (`i ∈ s`) satisfying
`TauCeti.Probability.HasSubexponentialMGF (X i) (K i) μ` with `K i ≤ M` (`M > 0`) and `t ≥ 0`,
`μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤ exp (-min (t ^ 2 / (4 * ∑ i ∈ s, K i ^ 2)) (t / (2 * M)))`.
-/
theorem bernstein_upper_tail_of_subExponential_sum {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {K : ι → ℝ} {M t : ℝ} (hM : 0 < M)
    (hX : ∀ i ∈ s, TauCeti.Probability.HasSubexponentialMGF (X i) (K i) μ)
    (hKM : ∀ i ∈ s, K i ≤ M) (hmean : ∀ i ∈ s, μ[X i] = 0) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-min (t ^ 2 / (4 * ∑ i ∈ s, K i ^ 2)) (t / (2 * M))) := by
  have hparam : ∀ i ∈ s, HasSubexponentialParamMGF (X i) (Real.sqrt 2 * K i) (K i) μ :=
    fun i hi ↦ hasSubexponentialMGF_to_param (hX i hi)
  have hsum := HasSubexponentialParamMGF.sum_of_iIndepFun h_indep hM hparam hKM
  have hsum_mean : μ[fun ω ↦ ∑ i ∈ s, X i ω] = 0 := by
    rw [integral_finsetSum s fun i hi ↦ (hX i hi).integrable]
    exact Finset.sum_eq_zero hmean
  have hnu_sq : (Real.sqrt (∑ i ∈ s, (Real.sqrt 2 * K i) ^ 2)) ^ 2 =
      2 * ∑ i ∈ s, K i ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  rcases le_total t ((2 * ∑ i ∈ s, K i ^ 2) / M) with ht_le | ht_ge
  · have htail := hsum.measureReal_sub_ge_le_of_le ht (by simpa only [hnu_sq] using ht_le)
    simp only [hsum_mean, sub_zero, hnu_sq] at htail
    refine htail.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_div, neg_le_neg_iff]
    exact (min_le_left _ _).trans_eq (by ring)
  · have htail := hsum.measureReal_sub_ge_le_of_ge (by simpa only [hnu_sq] using ht_ge)
    simp only [hsum_mean, sub_zero] at htail
    refine htail.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_div, neg_le_neg_iff]
    exact min_le_right _ _

/-- **Two-sided two-regime Bernstein inequality for independent sub-exponential sums**:
for mutually independent centered variables `X i` (`i ∈ s`) satisfying
`TauCeti.Probability.HasSubexponentialMGF (X i) (K i) μ` with `K i ≤ M` (`M > 0`) and `t ≥ 0`,
`μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-min (t ^ 2 / (4 * ∑ i ∈ s, K i ^ 2)) (t / (2 * M)))`.
-/
theorem bernstein_tail_of_subExponential_sum {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {K : ι → ℝ} {M t : ℝ} (hM : 0 < M)
    (hX : ∀ i ∈ s, TauCeti.Probability.HasSubexponentialMGF (X i) (K i) μ)
    (hKM : ∀ i ∈ s, K i ≤ M) (hmean : ∀ i ∈ s, μ[X i] = 0) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-min (t ^ 2 / (4 * ∑ i ∈ s, K i ^ 2)) (t / (2 * M))) := by
  have hup := bernstein_upper_tail_of_subExponential_sum h_indep hM hX hKM hmean ht
  have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hnegX : ∀ i ∈ s, TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ -X i ω) (K i) μ :=
    fun i hi ↦ (hX i hi).neg
  have hneg_mean : ∀ i ∈ s, μ[fun ω ↦ -X i ω] = 0 := fun i hi ↦ by
    rw [integral_neg, hmean i hi, neg_zero]
  have hlo := bernstein_upper_tail_of_subExponential_sum hneg_indep hM hnegX hKM hneg_mean ht
  have hset : {ω | t ≤ -(∑ i ∈ s, X i ω)} = {ω | t ≤ ∑ i ∈ s, -X i ω} := by
    ext ω
    simp [Finset.sum_neg_distrib]
  have hsub : {ω | t ≤ |∑ i ∈ s, X i ω|} ⊆
      {ω | t ≤ ∑ i ∈ s, X i ω} ∪ {ω | t ≤ -(∑ i ∈ s, X i ω)} := fun ω hω ↦
    le_abs.mp (Set.mem_ofPred_eq.mp hω)
  calc μ.real {ω | t ≤ |∑ i ∈ s, X i ω|}
      ≤ μ.real ({ω | t ≤ ∑ i ∈ s, X i ω} ∪ {ω | t ≤ -(∑ i ∈ s, X i ω)}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ ∑ i ∈ s, X i ω} + μ.real {ω | t ≤ -(∑ i ∈ s, X i ω)} :=
        measureReal_union_le _ _
    _ = μ.real {ω | t ≤ ∑ i ∈ s, X i ω} + μ.real {ω | t ≤ ∑ i ∈ s, -X i ω} := by
        rw [hset]
    _ ≤ _ := (add_le_add hup hlo).trans_eq (two_mul _).symm

/-- **Homogeneous two-regime Bernstein inequality**: specialization of
`bernstein_tail_of_subExponential_sum` to independent centered variables sharing a common
sub-exponential parameter $K > 0$. -/
theorem bernstein_tail_of_subExponential_sum_const {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {K t : ℝ} (hK : 0 < K)
    (hX : ∀ i ∈ s, TauCeti.Probability.HasSubexponentialMGF (X i) K μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-min (t ^ 2 / (4 * ((s.card : ℝ) * K ^ 2))) (t / (2 * K))) := by
  have h := bernstein_tail_of_subExponential_sum h_indep hK hX (fun _ _ ↦ le_rfl) hmean ht
  simpa only [Finset.sum_const, nsmul_eq_mul] using h

/-- **Comparison with rational-denominator Bernstein bound**: for any nonempty finite set $s$,
$K > 0$, and $t \ge 0$, the two-regime Bernstein bound is at least as sharp as `TauCeti`'s
rational-denominator bound `2 * exp (-t ^ 2 / (4 * (|s| * K ^ 2 + K * t)))`. -/
theorem bernstein_twoRegime_le_rational {s : Finset ι} (hs : s.Nonempty)
    {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) :
    2 * Real.exp (-min (t ^ 2 / (4 * ((s.card : ℝ) * K ^ 2))) (t / (2 * K))) ≤
      2 * Real.exp (-t ^ 2 / (4 * ((s.card : ℝ) * K ^ 2 + K * t))) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  rw [show -t ^ 2 / (4 * ((s.card : ℝ) * K ^ 2 + K * t)) =
      -(t ^ 2 / (4 * ((s.card : ℝ) * K ^ 2 + K * t))) by ring, neg_le_neg_iff]
  have hcard : (1 : ℝ) ≤ s.card := Nat.one_le_cast.mpr hs.card_pos
  have hden1 : 0 < 4 * ((s.card : ℝ) * K ^ 2) := by positivity
  have hden2 : 4 * ((s.card : ℝ) * K ^ 2) ≤ 4 * ((s.card : ℝ) * K ^ 2 + K * t) := by
    nlinarith [mul_nonneg hK.le ht]
  refine le_min (div_le_div_of_nonneg_left (sq_nonneg t) hden1 hden2) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg t]

/-- **Bernstein tail inequality for sums of centered squared sub-Gaussian variables**:
for mutually independent $c_i$-sub-Gaussian variables $X_i$ ($0 < c_i \le M$), the centered sum of
squares $\sum_{i \in s} (X_i^2 - \mathbb{E}[X_i^2])$ satisfies the two-regime Bernstein bound with
variance factor $576 \sum_{i \in s} c_i^2$ and scale $24 M$. -/
theorem bernstein_tail_of_subGaussian_sq_sum {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {c : ι → ℝ≥0} {M t : ℝ} (hM : 0 < M)
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ)
    (hc : ∀ i ∈ s, 0 < c i) (hcM : ∀ i ∈ s, (c i : ℝ) ≤ M) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, (X i ω ^ 2 - μ[fun ω ↦ X i ω ^ 2])|} ≤
      2 * Real.exp (-min (t ^ 2 / (576 * ∑ i ∈ s, (c i : ℝ) ^ 2)) (t / (24 * M))) := by
  let m : ι → ℝ := fun i ↦ μ[fun ω ↦ X i ω ^ 2]
  have hY_indep : iIndepFun (fun i ω ↦ X i ω ^ 2 - m i) μ :=
    h_indep.comp (fun i (x : ℝ) ↦ x ^ 2 - m i)
      fun _ ↦ (measurable_id.pow_const 2).sub_const _
  have hY_sub : ∀ i ∈ s, TauCeti.Probability.HasSubexponentialMGF
      (fun ω ↦ X i ω ^ 2 - m i) (12 * (c i : ℝ)) μ :=
    fun i hi ↦ (square_subGaussian_to_subExponential (hX i hi) (hc i hi)).center
  have hY_mean : ∀ i ∈ s, μ[fun ω ↦ X i ω ^ 2 - m i] = 0 := fun i hi ↦ by
    have hsq := (square_subGaussian_to_subExponential (hX i hi) (hc i hi)).integrable
    rw [integral_sub hsq (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have htail := bernstein_tail_of_subExponential_sum hY_indep (M := 12 * M) (by positivity)
    hY_sub (fun i hi ↦ by linarith [hcM i hi]) hY_mean ht
  have hsum_eq : 4 * ∑ i ∈ s, (12 * (c i : ℝ)) ^ 2 = 576 * ∑ i ∈ s, (c i : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hM_eq : 2 * (12 * M) = 24 * M := by ring
  rwa [hsum_eq, hM_eq] at htail

end BernsteinTail

/-! ### 5. Finite-Maximum Sub-Gaussian Expectation and Tail Bounds -/

section FiniteMaxima

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι) (A : ι → Set Ω) :
    μ.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.real (A i) := by
  have hle : μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) := measure_biUnion_finset_le s A
  have hsum_ne : ∑ i ∈ s, μ (A i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ (A i)
  exact (ENNReal.toReal_mono hsum_ne hle).trans_eq
    (ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (A i))

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Sharp one-sided Massart finite-maximum expectation inequality**: for any nonempty finite
family $(X_i)_{i \in s}$ of $v$-sub-Gaussian random variables on a probability space (without any
independence assumption),
$\mathbb{E}[\max_{i \in s} X_i] \le \sqrt{2 v \log |s|}$. -/
theorem finiteMax_subGaussian_expectation_le {X : ι → Ω → ℝ} {v : ℝ≥0}
    {s : Finset ι} (hs : s.Nonempty) (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) v μ) :
    ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂μ ≤ Real.sqrt (2 * (v : ℝ) * Real.log (s.card : ℝ)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs.card_pos) with hcard1 | hcard2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1.symm
    have hmean := (hX a (Finset.mem_singleton_self a)).integral_eq_zero
    simp only [Finset.sup'_singleton, Finset.card_singleton, Nat.cast_one, Real.log_one, mul_zero,
      Real.sqrt_zero]
    exact hmean.le
  · have hcard_ge2 : (2 : ℝ) ≤ s.card := by exact_mod_cast hcard2
    have hlog_pos : 0 < Real.log (s.card : ℝ) := Real.log_pos (by linarith)
    by_cases hv0 : v = 0
    · subst hv0
      have hzero : ∀ i ∈ s, X i =ᵐ[μ] 0 :=
        fun i hi ↦ (hX i hi).ae_eq_zero_of_hasSubgaussianMGF_zero
      have hae : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = 0 :=
        (ae_ball_iff s.countable_toSet).mpr hzero
      have hM0 : (fun ω ↦ s.sup' hs (fun i ↦ X i ω)) =ᵐ[μ] 0 := by
        filter_upwards [hae] with ω hω
        have h0 : (0 : ℝ) ≤ s.sup' hs (fun i ↦ X i ω) := by
          calc (0 : ℝ) = X hs.choose ω := (hω hs.choose hs.choose_spec).symm
            _ ≤ s.sup' hs (fun i ↦ X i ω) := Finset.le_sup' (fun i ↦ X i ω) hs.choose_spec
        exact le_antisymm (Finset.sup'_le hs _ fun i hi ↦ (hω i hi).le) h0
      rw [integral_congr_ae hM0]
      simp
    · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
      set M : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ X i ω)
      have hM_int : Integrable M μ := integrable_finset_sup' hs fun i hi ↦ (hX i hi).integrable
      set t : ℝ := Real.sqrt (2 * Real.log (s.card : ℝ) / (v : ℝ))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have hpw (ω : Ω) : Real.exp (t * M ω) ≤ ∑ i ∈ s, Real.exp (t * X i ω) := by
        obtain ⟨i₀, hi₀, hM_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ X i ω)
        change Real.exp (t * s.sup' hs (fun i ↦ X i ω)) ≤ _
        rw [hM_eq]
        exact Finset.single_le_sum (f := fun i ↦ Real.exp (t * X i ω))
          (fun _ _ ↦ Real.exp_nonneg _) hi₀
      have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, Real.exp (t * X i ω)) μ :=
        integrable_finsetSum s fun i hi ↦ (hX i hi).integrable_exp_mul t
      have hExp_int : Integrable (fun ω ↦ Real.exp (t * M ω)) μ :=
        hsum_int.mono'
          ((Real.continuous_exp.measurable.comp_aemeasurable
            (hM_int.aemeasurable.const_mul t)).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact hpw ω)
      have hjensen : Real.exp (t * ∫ ω, M ω ∂μ) ≤ ∫ ω, Real.exp (t * M ω) ∂μ := by
        rw [← integral_const_mul]
        exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
          (by simp) (hM_int.const_mul t) hExp_int
      have hint_le : ∫ ω, Real.exp (t * M ω) ∂μ ≤
          (s.card : ℝ) * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
        refine (integral_mono hExp_int hsum_int hpw).trans ?_
        rw [integral_finsetSum s fun i hi ↦ (hX i hi).integrable_exp_mul t]
        exact (Finset.sum_le_sum fun i hi ↦ (hX i hi).mgf_le t).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
      have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
      have hexp_rhs : (s.card : ℝ) * Real.exp ((v : ℝ) * t ^ 2 / 2) =
          Real.exp (Real.log (s.card : ℝ) + (v : ℝ) * t ^ 2 / 2) := by
        rw [Real.exp_add, Real.exp_log hcard_pos]
      have hlin : t * ∫ ω, M ω ∂μ ≤ Real.log (s.card : ℝ) + (v : ℝ) * t ^ 2 / 2 :=
        Real.exp_le_exp.mp ((hjensen.trans hint_le).trans_eq hexp_rhs)
      have ht_sq : t ^ 2 = 2 * Real.log (s.card : ℝ) / (v : ℝ) := Real.sq_sqrt (by positivity)
      have hlog_eq : Real.log (s.card : ℝ) = (v : ℝ) * t ^ 2 / 2 := by
        rw [ht_sq]
        field_simp
      have hvt_eq : (v : ℝ) * t = Real.sqrt (2 * (v : ℝ) * Real.log (s.card : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (v : ℝ) * t), mul_pow, ht_sq]
        congr 1
        field_simp
      calc ∫ ω, M ω ∂μ
          = (t * ∫ ω, M ω ∂μ) / t := by field_simp
        _ ≤ (Real.log (s.card : ℝ) + (v : ℝ) * t ^ 2 / 2) / t := by gcongr
        _ = (v : ℝ) * t := by rw [hlog_eq]; field_simp; ring
        _ = Real.sqrt (2 * (v : ℝ) * Real.log (s.card : ℝ)) := hvt_eq

/-- **Standard-deviation-parameterized finite-maximum expectation bound**: specialization of
`finiteMax_subGaussian_expectation_le` to variance proxy `σ ^ 2`. -/
theorem finiteMax_subGaussian_expectation_le_sigma {X : ι → Ω → ℝ} {σ : ℝ}
    {s : Finset ι} (hs : s.Nonempty)
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) μ) :
    ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂μ ≤ Real.sqrt (2 * σ ^ 2 * Real.log (s.card : ℝ)) :=
  finiteMax_subGaussian_expectation_le hs hX

/-- **Two-sided absolute finite-maximum expectation bound**: if each $X_i$ ($i \in s$) is
$v$-sub-Gaussian, then $\mathbb{E}[\max_{i \in s} |X_i|] \le \sqrt{2 v \log(2 |s|)}$. -/
theorem finiteMax_abs_subGaussian_expectation_le {X : ι → Ω → ℝ} {v : ℝ≥0}
    {s : Finset ι} (hs : s.Nonempty) (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) v μ) :
    ∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤
      Real.sqrt (2 * (v : ℝ) * Real.log (2 * (s.card : ℝ))) :=
  HasSubgaussianMGF.integral_sup'_abs_le hs hX

/-- **Union-bound tail inequality for finite maxima of sub-Gaussian variables**: for any nonempty
finite set $s$ and $t \ge 0$,
$\mu\{\max_{i \in s} X_i \ge t\} \le |s| \exp(-t^2 / (2 v))$. -/
theorem finiteMax_subGaussian_tail_le {X : ι → Ω → ℝ} {v : ℝ≥0}
    {s : Finset ι} (hs : s.Nonempty) (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) v μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ s.sup' hs (fun i ↦ X i ω)} ≤
      (s.card : ℝ) * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hunion : {ω | t ≤ s.sup' hs (fun i ↦ X i ω)} = ⋃ i ∈ s, {ω | t ≤ X i ω} := by
    ext ω
    simp [Finset.le_sup'_iff]
  rw [hunion]
  refine (measureReal_biUnion_finset_le s fun i ↦ {ω | t ≤ X i ω}).trans ?_
  exact (Finset.sum_le_sum fun i hi ↦ (hX i hi).measure_ge_le ht).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])

/-- **Quantile tail inequality for finite maxima of sub-Gaussian variables**: when $v > 0$, for any
$u \ge 0$, $\mu\{\max_{i \in s} X_i \ge \sqrt{2 v (\log |s| + u)}\} \le \exp(-u)$. -/
theorem finiteMax_subGaussian_quantile_tail_le {X : ι → Ω → ℝ} {v : ℝ≥0}
    {s : Finset ι} (hs : s.Nonempty) (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) v μ)
    (hv : 0 < v) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | Real.sqrt (2 * (v : ℝ) * (Real.log (s.card : ℝ) + u)) ≤
        s.sup' hs (fun i ↦ X i ω)} ≤ Real.exp (-u) := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have h1 : (1 : ℝ) ≤ s.card := Nat.one_le_cast.mpr hs.card_pos
  have hlog_nn : 0 ≤ Real.log (s.card : ℝ) := Real.log_nonneg h1
  set t : ℝ := Real.sqrt (2 * (v : ℝ) * (Real.log (s.card : ℝ) + u))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  refine (finiteMax_subGaussian_tail_le hs hX ht_nn).trans_eq ?_
  have hv_pos : (0 : ℝ) < v := hv
  have ht_sq : t ^ 2 = 2 * (v : ℝ) * (Real.log (s.card : ℝ) + u) :=
    Real.sq_sqrt (by positivity)
  have hexp_eq : Real.exp (-t ^ 2 / (2 * (v : ℝ))) = (s.card : ℝ)⁻¹ * Real.exp (-u) := by
    rw [ht_sq, show -(2 * (v : ℝ) * (Real.log (s.card : ℝ) + u)) / (2 * (v : ℝ)) =
        -Real.log (s.card : ℝ) + -u by field_simp; ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hcard_pos]
  rw [hexp_eq]
  field_simp

end FiniteMaxima

/-! ### 6. Exact Hoeffding Variance-Proxy Constants and Optimality -/

section HoeffdingProxyOptimality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- **Exact Hoeffding variance proxy for $[a, b]$-bounded variables**: if $a \le b$ and
$X \in [a, b]$ $\mu$-almost everywhere, then $X - \mu[X]$ has a sub-Gaussian MGF with exact
variance proxy $(b - a)^2 / 4$. -/
theorem bounded_to_subGaussian_hoeffding_param {a b : ℝ}
    (hab : a ≤ b) (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    HasSubgaussianMGF (fun ω ↦ X ω - μ[X]) (NNReal.mk ((b - a) ^ 2 / 4) (by positivity)) μ := by
  have h := hasSubgaussianMGF_of_mem_Icc hm hb
  have hpar : (‖b - a‖₊ / 2) ^ 2 = NNReal.mk ((b - a) ^ 2 / 4) (by positivity) := by
    ext
    push_cast
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    ring
  rwa [hpar] at h

/-- **Exact Hoeffding variance proxy for $[-M, M]$-bounded variables**: if $0 \le M$ and
$|X| \le M$ $\mu$-almost everywhere, then $X - \mu[X]$ has a sub-Gaussian MGF with variance
proxy $M^2$. -/
theorem abs_bounded_to_subGaussian_hoeffding_param {M : ℝ}
    (hM : 0 ≤ M) (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    HasSubgaussianMGF (fun ω ↦ X ω - μ[X]) (NNReal.mk (M ^ 2) (sq_nonneg M)) μ := by
  have h := bounded_to_subGaussian_hoeffding_param (by linarith : -M ≤ M) hm
    (hb.mono fun _ hω ↦ abs_le.mp hω)
  have hpar : NNReal.mk ((M - -M) ^ 2 / 4) (by positivity) = NNReal.mk (M ^ 2) (sq_nonneg M) := by
    ext
    simp
    ring
  rwa [hpar] at h

/-- **Sub-exponential transfer for $[a, b]$-bounded variables**: if $a \le b$, $X \in [a, b]$
$\mu$-a.e., $K > 0$, and $(b - a)^2 / 8 \le K^2$, then $X$ satisfies
`TauCeti.Probability.HasSubexponentialMGF X K μ`. -/
theorem bounded_to_subExponential_param {a b K : ℝ}
    (hab : a ≤ b) (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b)
    (hK : 0 < K) (hcK : (b - a) ^ 2 / 8 ≤ K ^ 2) :
    TauCeti.Probability.HasSubexponentialMGF X K μ := by
  refine HasSubgaussianMGF.hasSubexponentialMGF_of_centered
    (bounded_to_subGaussian_hoeffding_param hab hm hb) hK ?_
  have hdiv : ((NNReal.mk ((b - a) ^ 2 / 4) (by positivity) : ℝ≥0) : ℝ) / 2 =
      (b - a) ^ 2 / 8 := by
    simp
    ring
  rw [hdiv]
  exact hcK

/-- **Exact sharpness of the Hoeffding variance-proxy constant $(b - a)^2 / 4$**: for any $a < b$,
under the symmetric two-point measure `bernoulliMeasure b a ⟨1 / 2, _⟩`, the identity coordinate
takes values in $[a, b]$ a.e. and every variance proxy $c$ for `fun x ↦ x - μ[id]` satisfies
$(b - a)^2 / 4 \le c$. -/
theorem bounded_hoeffding_param_sharp {a b : ℝ} (hab : a < b) :
    let μ : Measure ℝ := bernoulliMeasure b a ⟨1 / 2, by norm_num, by norm_num⟩
    (∀ᵐ x ∂μ, (id x : ℝ) ∈ Set.Icc a b) ∧
      ∀ c : ℝ≥0, HasSubgaussianMGF (fun x ↦ x - μ[id]) c μ → (b - a) ^ 2 / 4 ≤ (c : ℝ) := by
  intro μ
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rw [ae_iff]
    have hcompl : {x : ℝ | ¬ (id x : ℝ) ∈ Set.Icc a b} = (Set.Icc a b)ᶜ := rfl
    rw [hcompl, bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl
      (fun h ↦ h ⟨hab.le, le_rfl⟩) (fun h ↦ h ⟨le_rfl, hab.le⟩)]
  · have hsq := SubgaussianInterop.integral_sq_le_of_hasSubgaussianMGF hc
    have hmean : μ[id] = (a + b) / 2 := by
      rw [integral_bernoulliMeasure]
      simp
      ring
    have hint : ∫ x, (x - μ[id]) ^ 2 ∂μ = (b - a) ^ 2 / 4 := by
      rw [hmean, integral_bernoulliMeasure]
      simp
      ring
    linarith

end HoeffdingProxyOptimality

/-! ### 7. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- **Standard Gaussian non-vacuity witness**: under $\mathcal{N}(0, 1)$, the identity variable
satisfies all five scalar sub-Gaussian characterizations and $\psi_2$-Orlicz integrability, and its
square $x \mapsto x^2$ is sub-exponential with parameter $12$. -/
theorem gaussianReal_zero_one_subGaussian_subExponential_witness :
    (gaussianReal 0 1)[id] = 0 ∧
      HasSubgaussianMGF id 1 (gaussianReal 0 1) ∧
      ((∃ K : ℝ, SubgaussianInterop.HasSubgaussianTail id K (gaussianReal 0 1)) ∧
        (∃ B : ℝ, IsSubgaussianMomentBounded id (gaussianReal 0 1) B)) ∧
      (AEStronglyMeasurable id (gaussianReal 0 1) ∧ MemOrliczPsi 2 id (gaussianReal 0 1)) ∧
      TauCeti.Probability.HasSubexponentialMGF (fun x : ℝ ↦ x ^ 2) 12 (gaussianReal 0 1) := by
  have hmean : (gaussianReal 0 1)[id] = 0 := by simp
  have hmgf : HasSubgaussianMGF id 1 (gaussianReal 0 1) := by
    refine ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
    rw [mgf_id_gaussianReal]
    simp
  have htm := (mgfBound_iff_tailDecay_momentGrowth hmean).mp ⟨1, hmgf⟩
  have horl := (mgfBound_iff_memOrliczPsi_two hmean).mp ⟨1, hmgf⟩
  have hsq : TauCeti.Probability.HasSubexponentialMGF (fun x : ℝ ↦ x ^ 2) 12 (gaussianReal 0 1) :=
    by simpa using square_subGaussian_to_subExponential hmgf zero_lt_one
  exact ⟨hmean, hmgf, htm, horl, hsq⟩

/-- **Symmetric Rademacher Hoeffding-optimality and finite-maximum witness**: under
`TauCeti.Probability.rademacherMeasure`, `id` has mean zero and optimal sub-Gaussian variance proxy
$1$, and for two independent Rademacher coordinates on `Fin 2 → ℝ` the expected maximum is bounded
by $\sqrt{2 \log 2}$. -/
theorem rademacherMeasure_hoeffding_finiteMax_witness :
    TauCeti.Probability.rademacherMeasure[id] = 0 ∧
      HasSubgaussianMGF id 1 TauCeti.Probability.rademacherMeasure ∧
      (∀ c : ℝ≥0, HasSubgaussianMGF id c TauCeti.Probability.rademacherMeasure →
        (1 : ℝ) ≤ (c : ℝ)) ∧
      ∫ ω, (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (fun i ↦ ω i)
        ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ≤
          Real.sqrt (2 * Real.log 2) := by
  have hmean : TauCeti.Probability.rademacherMeasure[id] = 0 :=
    TauCeti.Probability.integral_id_rademacherMeasure
  have hae : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    have hcompl : {x : ℝ | ¬ x ∈ Set.Icc (-1 : ℝ) 1} = (Set.Icc (-1 : ℝ) 1)ᶜ := rfl
    rw [hcompl, TauCeti.Probability.rademacherMeasure_eq]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
    norm_num
  have hmgf : HasSubgaussianMGF id 1 TauCeti.Probability.rademacherMeasure := by
    have h := bounded_to_subGaussian_hoeffding_param (by norm_num : (-1 : ℝ) ≤ 1)
      aemeasurable_id hae
    have hpar : NNReal.mk (((1 : ℝ) - -1) ^ 2 / 4) (by positivity) = 1 := by
      ext
      norm_num
    rw [hpar] at h
    exact h.congr (.of_forall fun x ↦ by simp)
  have hsharp : ∀ c : ℝ≥0, HasSubgaussianMGF id c TauCeti.Probability.rademacherMeasure →
      (1 : ℝ) ≤ (c : ℝ) := by
    intro c hc
    have hsq := SubgaussianInterop.integral_sq_le_of_hasSubgaussianMGF hc
    have hpow2 : ∫ x : ℝ, id x ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 :=
      TauCeti.Probability.integral_pow_rademacherMeasure 2
    exact hpow2.symm.trans_le hsq
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  have hcoord : ∀ i : Fin 2, HasSubgaussianMGF (fun ω : Fin 2 → ℝ ↦ ω i) 1 P := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i
    have hmap : HasSubgaussianMGF (id : ℝ → ℝ) 1 (P.map fun ω : Fin 2 → ℝ ↦ ω i) := by
      rw [hmp.map_eq]
      exact hmgf
    exact HasSubgaussianMGF.of_map (μ := P) (measurable_pi_apply i).aemeasurable hmap
  have hmax := finiteMax_subGaussian_expectation_le (s := (Finset.univ : Finset (Fin 2)))
    Finset.univ_nonempty fun i _ ↦ hcoord i
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, NNReal.coe_one, mul_one] at hmax
  exact ⟨hmean, hmgf, hsharp, hmax⟩

/-- **Centered Laplace strict separation witness**: `TauCeti.Probability.laplaceMeasure 0 1` is a
probability measure under which `id` has mean zero and satisfies
`TauCeti.Probability.HasSubexponentialMGF id 2`, yet fails `HasSubgaussianMGF id c` for every
variance proxy $c \ge 0$. -/
theorem laplaceMeasure_subExponential_not_subGaussian_witness :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      μ = TauCeti.Probability.laplaceMeasure 0 1 ∧
        μ[id] = 0 ∧ TauCeti.Probability.HasSubexponentialMGF id 2 μ ∧
        ∀ c : ℝ≥0, ¬ HasSubgaussianMGF id c μ := by
  let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hmean : μ[id] = 0 :=
    TauCeti.Probability.integral_id_laplaceMeasure zero_lt_one 0
  have hsg0 : HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - 0) (2 * (1 : ℝ≥0) ^ 2) (1 : ℝ≥0) μ :=
    hasTwoSidedSubGammaMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one
  have h2 : (2 * (1 : ℝ≥0) ^ 2 : ℝ≥0) = 2 := by
    ext
    norm_num
  rw [h2] at hsg0
  have hsg : HasTwoSidedSubGammaMGF (id : ℝ → ℝ) 2 1 μ :=
    hsg0.congr (.of_forall fun x ↦ by simp)
  have hmax2 : max (Real.sqrt ((2 : ℝ≥0) : ℝ)) (2 * ((1 : ℝ≥0) : ℝ)) = 2 := by
    have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    simp [hsq2]
  have hsubexp : TauCeti.Probability.HasSubexponentialMGF id 2 μ := by
    have h := twoSidedSubGamma_to_hasSubexponentialMGF hsg (by rw [hmax2]; norm_num)
    rwa [hmax2] at h
  have hnotsg : ∀ c : ℝ≥0, ¬ HasSubgaussianMGF id c μ :=
    fun c hc ↦ not_hasSubgaussianMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one c
      (hc.congr (.of_forall fun x ↦ by simp))
  exact ⟨μ, hprob, rfl, hmean, hsubexp, hnotsg⟩

/-- **Existential `[Nontrivial]` separation witness**: on the nontrivial measurable space `ℝ`,
there exist a probability measure `μ` and a mean-zero random variable `X : ℝ → ℝ` that is
sub-exponential with parameter $2$ yet fails `HasSubgaussianMGF X c μ` for every $c \ge 0$. -/
theorem exists_nontrivial_subExponential_not_subGaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → ℝ),
      μ[X] = 0 ∧ TauCeti.Probability.HasSubexponentialMGF X 2 μ ∧
        ∀ c : ℝ≥0, ¬ HasSubgaussianMGF X c μ := by
  obtain ⟨μ, hprob, -, hmean, hsubexp, hnotsg⟩ :=
    laplaceMeasure_subExponential_not_subGaussian_witness
  exact ⟨ℝ, inferInstance, inferInstance, μ, hprob, id, hmean, hsubexp, hnotsg⟩

end Witnesses

end ProbabilityTheory.SubGaussianInterop

end
