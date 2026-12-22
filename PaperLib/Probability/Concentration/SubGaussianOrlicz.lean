module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.OrliczTailDiscriminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Sharp Sub-Gaussian MGF Constant from Exponential-Squared Orlicz Bounds

This module proves the sharp sub-Gaussian moment-generating-function bound from the
exponential-squared Orlicz condition $\mathbb{E}[\exp((X/\sigma)^2)] \le 2$ due to
Leskelä and Zhukov (2026, *Electronic Communications in Probability*, Theorem 1.1),
showing that every centered random variable $X$ with $\mathbb{E}[\exp((X/\sigma)^2)] \le 2$
satisfies `ProbabilityTheory.HasSubgaussianMGF X ⟨Real.log 2 * σ ^ 2, _⟩ μ`, and
verifying sharpness of the constant $\log 2$ on `TauCeti.Probability.rademacherMeasure`.

## Main declarations

- `ProbabilityTheory.exp_sub_mul_le_exp_log_two_sq`: the sharp pointwise Leskelä–Zhukov
  inequality $\exp(tx) - 1 - \frac{\sinh(t\sqrt{\log 2})}{\sqrt{\log 2}} x \le
  (\exp(\frac{\log 2}{2} t^2) - 1)\bigl(1 + \frac{\exp(x^2)/2 - 1}{\log 2}\bigr)$.
- `ProbabilityTheory.integral_exp_mul_le_of_integral_exp_sq_le_two`: MGF bound
  $\mathbb{E}[\exp(tX)] \le \exp(\frac{\log 2}{2} t^2)$ under $\mathbb{E}[X] = 0$ and
  $\mathbb{E}[\exp(X^2)] \le 2$.
- `ProbabilityTheory.hasSubgaussianMGF_of_integral_exp_sq_le_two`: unscaled
  `HasSubgaussianMGF` corollary with variance proxy `Real.log 2`.
- `ProbabilityTheory.hasSubgaussianMGF_of_integral_exp_sq_div_le_two`: scaled
  `HasSubgaussianMGF` corollary with variance proxy `Real.log 2 * σ ^ 2` for `0 < σ`.
- `ProbabilityTheory.exists_sharp_subgaussianMGF_rademacher_witness`: sharpness and
  non-vacuity witness on `TauCeti.Probability.rademacherMeasure` showing that no strictly
  smaller constant than `Real.log 2 * σ ^ 2` can hold universally.

## References

* Tianyi Ma, Kabir A. Verchand, Chao Gao, Richard J. Samworth, *Adaptive confidence intervals
  with missing data*, arXiv:2609.28336 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Pointwise Leskelä–Zhukov Inequality -/

section Pointwise

private lemma summable_orliczEvenGap_mul_pow (t x : ℝ) :
    Summable (fun k : ℕ ↦ orliczEvenGap x (k + 1) * t ^ (2 * (k + 1))) := by
  have h1 : Summable (fun k : ℕ ↦
      ((Real.log 2 * t ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) * orliczExpWeight x) :=
    ((Real.summable_pow_div_factorial (Real.log 2 * t ^ 2 / 2)).comp_injective
      Nat.succ_injective).mul_right (orliczExpWeight x)
  have h2 : Summable (fun k : ℕ ↦ (t * x) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (t * x)).comp_injective fun a b hab ↦ by omega
  refine (h1.sub h2).congr fun k ↦ ?_
  rw [orliczEvenGap_eq, div_pow, mul_pow, mul_pow,
    show t ^ (2 * (k + 1)) = (t ^ 2) ^ (k + 1) by rw [pow_mul]]
  ring

private lemma summable_orliczOddGap_mul_pow (t x : ℝ) :
    Summable (fun k : ℕ ↦ orliczOddGap x (k + 1) * t ^ (2 * (k + 1) + 1)) := by
  have h1 : Summable (fun k : ℕ ↦
      (t * x) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (t * x)).comp_injective fun a b hab ↦ by omega
  have h2 : Summable (fun k : ℕ ↦
      (t * Real.sqrt (Real.log 2)) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) /
        Real.sqrt (Real.log 2) * x) :=
    (((Real.summable_pow_div_factorial (t * Real.sqrt (Real.log 2))).comp_injective
      fun a b (hab : 2 * (a + 1) + 1 = 2 * (b + 1) + 1) ↦ by omega).div_const _).mul_right x
  refine (h1.sub h2).congr fun k ↦ ?_
  have hLnn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hs_ne : Real.sqrt (Real.log 2) ≠ 0 := (Real.sqrt_pos.mpr (Real.log_pos one_lt_two)).ne'
  have hs_pow : ∀ A : ℝ, A * Real.sqrt (Real.log 2) ^ (2 * (k + 1) + 1) /
      Real.sqrt (Real.log 2) = A * Real.log 2 ^ (k + 1) := fun A ↦ by
    rw [mul_div_assoc, pow_succ, mul_div_cancel_right₀ _ hs_ne, pow_mul, Real.sq_sqrt hLnn]
  rw [orliczOddGap_eq, mul_pow, mul_pow, div_right_comm _ _ (Real.sqrt (Real.log 2)),
    hs_pow (t ^ (2 * (k + 1) + 1))]
  ring

/-- The pointwise Leskelä–Zhukov inequality underlying the sharp $\log 2$ variance-proxy
constant for Orlicz $\psi_2$-norm $1$:
$\exp(tx) - 1 - \frac{\sinh(t\sqrt{\log 2})}{\sqrt{\log 2}} x \le
\bigl(\exp(\frac{\log 2}{2} t^2) - 1\bigr)\bigl(1 + \frac{\exp(x^2)/2 - 1}{\log 2}\bigr)$. -/
theorem exp_sub_mul_le_exp_log_two_sq (t x : ℝ) :
    Real.exp (t * x) - 1 -
        (Real.sinh (t * Real.sqrt (Real.log 2)) / Real.sqrt (Real.log 2)) * x ≤
      (Real.exp (Real.log 2 * t ^ 2 / 2) - 1) *
        (1 + (Real.exp (x ^ 2) / 2 - 1) / Real.log 2) := by
  have hLpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hLpos
  have hs_pow : ∀ (k : ℕ) (A : ℝ), A * Real.sqrt (Real.log 2) ^ (2 * (k + 1) + 1) /
      Real.sqrt (Real.log 2) = A * Real.log 2 ^ (k + 1) := fun k A ↦ by
    rw [mul_div_assoc, pow_succ, mul_div_cancel_right₀ _ hs_pos.ne', pow_mul, Real.sq_sqrt hLpos.le]
  have h_exp_r : ∀ r : ℝ, Real.exp r = ∑' n : ℕ, r ^ n / (n.factorial : ℝ) := fun r ↦ by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h_cosh : Real.cosh (t * x) - 1 =
      ∑' k : ℕ, (t * x) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
    have hs : Summable (fun n : ℕ ↦ (t * x) ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (t * x)).comp_injective fun a b hab ↦ by omega
    rw [Real.cosh_eq_tsum, hs.tsum_eq_zero_add]
    simp
  have h_sinh_tx : Real.sinh (t * x) =
      t * x + ∑' k : ℕ, (t * x) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) := by
    have hs : Summable (fun n : ℕ ↦ (t * x) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (t * x)).comp_injective fun a b hab ↦ by omega
    rw [Real.sinh_eq_tsum, hs.tsum_eq_zero_add]
    simp
  have h_sinh_s : (Real.sinh (t * Real.sqrt (Real.log 2)) / Real.sqrt (Real.log 2)) * x =
      t * x + ∑' k : ℕ, (t ^ (2 * (k + 1) + 1) * Real.log 2 ^ (k + 1) * x) /
        ((2 * (k + 1) + 1).factorial : ℝ) := by
    have hs : Summable (fun n : ℕ ↦
        (t * Real.sqrt (Real.log 2)) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (t * Real.sqrt (Real.log 2))).comp_injective
        fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega
    rw [Real.sinh_eq_tsum, hs.tsum_eq_zero_add]
    simp only [mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [add_div, mul_div_cancel_right₀ _ hs_pos.ne', add_mul, ← tsum_div_const, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [mul_pow, div_right_comm _ _ (Real.sqrt (Real.log 2)), hs_pow k (t ^ (2 * (k + 1) + 1))]
    ring
  have h_exp_lt : Real.exp (Real.log 2 * t ^ 2 / 2) - 1 =
      ∑' k : ℕ, (Real.log 2 * t ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [h_exp_r, (Real.summable_pow_div_factorial _).tsum_eq_zero_add]
    simp
  have h_exp_tx : Real.exp (t * x) = Real.cosh (t * x) + Real.sinh (t * x) :=
    (Real.cosh_add_sinh (t * x)).symm
  have hs_cosh : Summable (fun k : ℕ ↦ (t * x) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (t * x)).comp_injective fun a b hab ↦ by omega
  have hs_rhs : Summable (fun k : ℕ ↦
      ((Real.log 2 * t ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) * orliczExpWeight x) :=
    ((Real.summable_pow_div_factorial _).comp_injective Nat.succ_injective).mul_right _
  have hs_stx : Summable (fun k : ℕ ↦
      (t * x) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (t * x)).comp_injective fun a b hab ↦ by omega
  have hs_ss : Summable (fun k : ℕ ↦
      (t ^ (2 * (k + 1) + 1) * Real.log 2 ^ (k + 1) * x) /
        ((2 * (k + 1) + 1).factorial : ℝ)) := by
    have hs_base : Summable (fun k : ℕ ↦
        (t * Real.sqrt (Real.log 2)) ^ (2 * (k + 1) + 1) /
          ((2 * (k + 1) + 1).factorial : ℝ) / Real.sqrt (Real.log 2) * x) :=
      (((Real.summable_pow_div_factorial (t * Real.sqrt (Real.log 2))).comp_injective
        fun a b (hab : 2 * (a + 1) + 1 = 2 * (b + 1) + 1) ↦ by omega).div_const _).mul_right x
    refine hs_base.congr fun k ↦ ?_
    rw [mul_pow, div_right_comm _ _ (Real.sqrt (Real.log 2)), hs_pow k (t ^ (2 * (k + 1) + 1))]
    ring
  have hdiff : (Real.exp (Real.log 2 * t ^ 2 / 2) - 1) * orliczExpWeight x -
      (Real.exp (t * x) - 1 -
        (Real.sinh (t * Real.sqrt (Real.log 2)) / Real.sqrt (Real.log 2)) * x) =
      ∑' k : ℕ, (orliczEvenGap x (k + 1) * t ^ (2 * (k + 1)) -
        orliczOddGap x (k + 1) * t ^ (2 * (k + 1) + 1)) := by
    rw [h_exp_tx, show Real.cosh (t * x) + Real.sinh (t * x) - 1 =
      (Real.cosh (t * x) - 1) + Real.sinh (t * x) by ring, h_cosh, h_sinh_tx, h_sinh_s,
      h_exp_lt, ← tsum_mul_right,
      show (∑' k, (t * x) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) +
        (t * x + ∑' k, (t * x) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) -
        (t * x + ∑' k, t ^ (2 * (k + 1) + 1) * Real.log 2 ^ (k + 1) * x /
          ((2 * (k + 1) + 1).factorial : ℝ)) =
        (∑' k, (t * x) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) +
        ((∑' k, (t * x) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) -
          (∑' k, t ^ (2 * (k + 1) + 1) * Real.log 2 ^ (k + 1) * x /
            ((2 * (k + 1) + 1).factorial : ℝ))) by ring,
      ← hs_stx.tsum_sub hs_ss]
    rw [show (∑' k, ((Real.log 2 * t ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          orliczExpWeight x) -
        ((∑' k, (t * x) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) +
          ∑' k, ((t * x) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) -
            t ^ (2 * (k + 1) + 1) * Real.log 2 ^ (k + 1) * x /
              ((2 * (k + 1) + 1).factorial : ℝ))) =
        ((∑' k, ((Real.log 2 * t ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
            orliczExpWeight x) -
          (∑' k, (t * x) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))) -
          ∑' k, ((t * x) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) -
            t ^ (2 * (k + 1) + 1) * Real.log 2 ^ (k + 1) * x /
              ((2 * (k + 1) + 1).factorial : ℝ)) by ring,
      ← hs_rhs.tsum_sub hs_cosh,
      ← (hs_rhs.sub hs_cosh).tsum_sub (hs_stx.sub hs_ss)]
    refine tsum_congr fun k ↦ ?_
    rw [orliczEvenGap_eq, orliczOddGap_eq, div_pow, mul_pow, mul_pow, mul_pow,
      show t ^ (2 * (k + 1) + 1) = (t ^ 2) ^ (k + 1) * t by rw [pow_succ, pow_mul],
      show t ^ (2 * (k + 1)) = (t ^ 2) ^ (k + 1) by rw [pow_mul]]
    ring
  let g : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else orliczSplitWeight k * orliczEvenGap x (k + 1) * t ^ (2 * (k + 1))
  have hs_a := summable_orliczEvenGap_mul_pow t x
  have hs_b := summable_orliczOddGap_mul_pow t x
  have hs_g : Summable g := by
    refine Summable.of_norm_bounded hs_a.norm fun k ↦ ?_
    dsimp only [g]
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (orliczSplitWeight_nonneg k)]
      calc orliczSplitWeight k * ‖orliczEvenGap x (k + 1)‖ * ‖t ^ (2 * (k + 1))‖
          ≤ 1 * ‖orliczEvenGap x (k + 1)‖ * ‖t ^ (2 * (k + 1))‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (orliczSplitWeight_le_one k) (norm_nonneg _))
              (norm_nonneg _)
        _ = ‖orliczEvenGap x (k + 1) * t ^ (2 * (k + 1))‖ := by rw [one_mul, norm_mul]
  have hs_rem : Summable (fun k ↦
      orliczSplitRem k * orliczEvenGap x (k + 1) * t ^ (2 * (k + 1))) := by
    refine Summable.of_norm_bounded hs_a.norm fun k ↦ ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (orliczSplitRem_nonneg k)]
    calc orliczSplitRem k * ‖orliczEvenGap x (k + 1)‖ * ‖t ^ (2 * (k + 1))‖
        ≤ 1 * ‖orliczEvenGap x (k + 1)‖ * ‖t ^ (2 * (k + 1))‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (orliczSplitRem_le_one k) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖orliczEvenGap x (k + 1) * t ^ (2 * (k + 1))‖ := by rw [one_mul, norm_mul]
  have hg_shift : ∑' k : ℕ, g k = ∑' k : ℕ, g (k + 1) := by
    rw [hs_g.tsum_eq_zero_add]
    simp [g]
  have hs_g1 : Summable (fun k : ℕ ↦ g (k + 1)) := hs_g.comp_injective Nat.succ_injective
  have hsum_split : ∑' k : ℕ, (orliczEvenGap x (k + 1) * t ^ (2 * (k + 1)) -
      orliczOddGap x (k + 1) * t ^ (2 * (k + 1) + 1)) =
      ∑' k : ℕ, (orliczSplitRem k * orliczEvenGap x (k + 1) * t ^ (2 * (k + 1)) -
        orliczOddGap x (k + 1) * t ^ (2 * (k + 1) + 1) +
        orliczSplitWeight (k + 1) * orliczEvenGap x (k + 2) * t ^ (2 * (k + 2))) := by
    have ha_split : ∑' k : ℕ, orliczEvenGap x (k + 1) * t ^ (2 * (k + 1)) =
        (∑' k : ℕ, orliczSplitRem k * orliczEvenGap x (k + 1) * t ^ (2 * (k + 1))) +
          ∑' k : ℕ, g (k + 1) := by
      rw [← hg_shift, ← hs_rem.tsum_add hs_g]
      refine tsum_congr fun k ↦ ?_
      dsimp only [g]
      have hsw := orliczSplitRem_add_weight k
      calc orliczEvenGap x (k + 1) * t ^ (2 * (k + 1))
          = (orliczSplitRem k + (if k = 0 then 0 else orliczSplitWeight k)) *
              (orliczEvenGap x (k + 1) * t ^ (2 * (k + 1))) := by rw [hsw, one_mul]
        _ = orliczSplitRem k * orliczEvenGap x (k + 1) * t ^ (2 * (k + 1)) +
              (if k = 0 then 0
                else orliczSplitWeight k * orliczEvenGap x (k + 1) * t ^ (2 * (k + 1))) := by
            split_ifs <;> ring
    rw [hs_a.tsum_sub hs_b, ha_split, add_sub_right_comm, ← hs_rem.tsum_sub hs_b,
      ← (hs_rem.sub hs_b).tsum_add hs_g1]
    refine tsum_congr fun k ↦ ?_
    simp [g]
  have hnonneg : 0 ≤ ∑' k : ℕ,
      (orliczSplitRem k * orliczEvenGap x (k + 1) * t ^ (2 * (k + 1)) -
        orliczOddGap x (k + 1) * t ^ (2 * (k + 1) + 1) +
        orliczSplitWeight (k + 1) * orliczEvenGap x (k + 2) * t ^ (2 * (k + 2))) :=
    tsum_nonneg fun k ↦ orliczSplitQuad_nonneg t x k
  rw [← orliczExpWeight_eq x]
  linarith [hdiff, hsum_split]

end Pointwise

/-! ### Sub-Gaussian MGF Bounds and Rademacher Sharpness Witness -/

section MGF

private lemma integrable_of_integrable_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX_meas : AEMeasurable X μ)
    (hX_orlicz : Integrable (fun ω ↦ Real.exp (X ω ^ 2)) μ) :
    Integrable X μ := by
  refine hX_orlicz.mono' hX_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have h1 : ‖X ω‖ ≤ X ω ^ 2 + 1 := by
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|X ω| - 1 / 2), sq_abs (X ω)]
  exact le_trans h1 (Real.add_one_le_exp (X ω ^ 2))

/-- Sharp MGF bound from an unscaled Orlicz expectation bound: if $X$ is centered
($\mathbb{E}[X] = 0$) and satisfies $\mathbb{E}[\exp(X^2)] \le 2$, then for every
$t \in \mathbb{R}$, $\exp(tX)$ is integrable and
$\mathbb{E}[\exp(tX)] \le \exp(\frac{\log 2}{2} t^2)$. -/
theorem integral_exp_mul_le_of_integral_exp_sq_le_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : AEMeasurable X μ) (hX_mean : ∫ ω, X ω ∂μ = 0)
    (hX_orlicz : Integrable (fun ω ↦ Real.exp (X ω ^ 2)) μ)
    (hX_le : ∫ ω, Real.exp (X ω ^ 2) ∂μ ≤ 2) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ ∧
      ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp (Real.log 2 * t ^ 2 / 2) := by
  have h_exp_int : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
    refine (hX_orlicz.const_mul (Real.exp (t ^ 2 / 4))).mono'
      ((hX_meas.const_mul t).exp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (X ω - t / 2)])
  refine ⟨h_exp_int, ?_⟩
  have hX_int := integrable_of_integrable_exp_sq hX_meas hX_orlicz
  set c := Real.sinh (t * Real.sqrt (Real.log 2)) / Real.sqrt (Real.log 2)
  set d := Real.exp (Real.log 2 * t ^ 2 / 2) - 1
  have hd_nn : 0 ≤ d := sub_nonneg.mpr (Real.one_le_exp (by
    have := (Real.log_pos one_lt_two).le; positivity))
  have h_exp1_int : Integrable (fun ω ↦ Real.exp (t * X ω) - 1) μ :=
    h_exp_int.sub (integrable_const 1)
  have h_cX_int : Integrable (fun ω ↦ c * X ω) μ := hX_int.const_mul c
  have h_lhs_int : Integrable (fun ω ↦ Real.exp (t * X ω) - 1 - c * X ω) μ :=
    h_exp1_int.sub h_cX_int
  have h_half_int : Integrable (fun ω ↦ Real.exp (X ω ^ 2) / 2) μ := hX_orlicz.div_const 2
  have h_half1_int : Integrable (fun ω ↦ Real.exp (X ω ^ 2) / 2 - 1) μ :=
    h_half_int.sub (integrable_const 1)
  have h_div_int : Integrable (fun ω ↦ (Real.exp (X ω ^ 2) / 2 - 1) / Real.log 2) μ :=
    h_half1_int.div_const (Real.log 2)
  have h_rhs_int : Integrable (fun ω ↦ d * (1 + (Real.exp (X ω ^ 2) / 2 - 1) / Real.log 2)) μ :=
    ((integrable_const 1).add h_div_int).const_mul d
  have h_mono := integral_mono h_lhs_int h_rhs_int fun ω ↦
    exp_sub_mul_le_exp_log_two_sq t (X ω)
  have h_lhs_eq : ∫ ω, (Real.exp (t * X ω) - 1 - c * X ω) ∂μ =
      (∫ ω, Real.exp (t * X ω) ∂μ) - 1 := by
    rw [integral_sub h_exp1_int h_cX_int,
      integral_sub h_exp_int (integrable_const (1 : ℝ)), integral_const_mul, hX_mean, mul_zero,
      sub_zero, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
  have h_rhs_eq : ∫ ω, d * (1 + (Real.exp (X ω ^ 2) / 2 - 1) / Real.log 2) ∂μ =
      d * (1 + ((∫ ω, Real.exp (X ω ^ 2) ∂μ) / 2 - 1) / Real.log 2) := by
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) h_div_int,
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one,
      integral_div, integral_sub h_half_int (integrable_const (1 : ℝ)),
      integral_div, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
  have h_rhs_le : d * (1 + ((∫ ω, Real.exp (X ω ^ 2) ∂μ) / 2 - 1) / Real.log 2) ≤ d := by
    have hLpos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hinner : 1 + ((∫ ω, Real.exp (X ω ^ 2) ∂μ) / 2 - 1) / Real.log 2 ≤ 1 := by
      have : (∫ ω, Real.exp (X ω ^ 2) ∂μ) / 2 - 1 ≤ 0 := by linarith
      linarith [div_nonpos_of_nonpos_of_nonneg this hLpos.le]
    nlinarith
  linarith [h_mono, h_lhs_eq, h_rhs_eq, h_rhs_le]

/-- A centered random variable satisfying $\mathbb{E}[\exp(X^2)] \le 2$ satisfies
`ProbabilityTheory.HasSubgaussianMGF` with sharp variance proxy `Real.log 2`. -/
theorem hasSubgaussianMGF_of_integral_exp_sq_le_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : AEMeasurable X μ) (hX_mean : ∫ ω, X ω ∂μ = 0)
    (hX_orlicz : Integrable (fun ω ↦ Real.exp (X ω ^ 2)) μ)
    (hX_le : ∫ ω, Real.exp (X ω ^ 2) ∂μ ≤ 2) :
    HasSubgaussianMGF X ⟨Real.log 2, Real.log_nonneg one_le_two⟩ μ := by
  refine ⟨fun t ↦ (integral_exp_mul_le_of_integral_exp_sq_le_two
    hX_meas hX_mean hX_orlicz hX_le t).1, fun t ↦ ?_⟩
  rw [mgf]
  exact (integral_exp_mul_le_of_integral_exp_sq_le_two
    hX_meas hX_mean hX_orlicz hX_le t).2

/-- A centered random variable with Orlicz scale parameter $\sigma > 0$ satisfying
$\mathbb{E}[\exp((X/\sigma)^2)] \le 2$ satisfies `ProbabilityTheory.HasSubgaussianMGF`
with sharp variance proxy `Real.log 2 * σ ^ 2`. -/
theorem hasSubgaussianMGF_of_integral_exp_sq_div_le_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX_meas : AEMeasurable X μ) (hX_mean : ∫ ω, X ω ∂μ = 0)
    (hX_orlicz : Integrable (fun ω ↦ Real.exp ((X ω / σ) ^ 2)) μ)
    (hX_le : ∫ ω, Real.exp ((X ω / σ) ^ 2) ∂μ ≤ 2) :
    HasSubgaussianMGF X
      ⟨Real.log 2 * σ ^ 2, mul_nonneg (Real.log_nonneg one_le_two) (sq_nonneg σ)⟩ μ := by
  have hY_meas : AEMeasurable (fun ω ↦ X ω / σ) μ := hX_meas.div_const σ
  have hY_mean : ∫ ω, X ω / σ ∂μ = 0 := by
    rw [integral_div, hX_mean, zero_div]
  have hY := integral_exp_mul_le_of_integral_exp_sq_le_two hY_meas hY_mean hX_orlicz hX_le
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have h_eq : (fun ω ↦ Real.exp ((t * σ) * (X ω / σ))) = (fun ω ↦ Real.exp (t * X ω)) := by
      ext ω; congr 1; field_simp [hσ.ne']
    simpa only [h_eq] using (hY (t * σ)).1
  · have h_eq : (fun ω ↦ Real.exp ((t * σ) * (X ω / σ))) = (fun ω ↦ Real.exp (t * X ω)) := by
      ext ω; congr 1; field_simp [hσ.ne']
    have h2 := (hY (t * σ)).2
    rw [h_eq] at h2
    rw [mgf]
    refine h2.trans_eq (congrArg Real.exp ?_)
    change Real.log 2 * (t * σ) ^ 2 / 2 = (Real.log 2 * σ ^ 2) * t ^ 2 / 2
    ring

/-- Sharpness and non-vacuity witness on `TauCeti.Probability.rademacherMeasure`:
for $\sigma = (\sqrt{\log 2})^{-1}$, the symmetric Rademacher variable satisfies
$\mathbb{E}[\exp((X/\sigma)^2)] = 2$ and $\mathbb{E}[X] = 0$, attains the variance proxy
`Real.log 2 * σ ^ 2 = 1`, and fails `HasSubgaussianMGF` for every strictly smaller
constant `c < Real.log 2 * σ ^ 2`. -/
theorem exists_sharp_subgaussianMGF_rademacher_witness :
    ∃ σ : ℝ, 0 < σ ∧
      (∫ x : ℝ, Real.exp ((x / σ) ^ 2) ∂TauCeti.Probability.rademacherMeasure = 2) ∧
      (∫ x : ℝ, x ∂TauCeti.Probability.rademacherMeasure = 0) ∧
      HasSubgaussianMGF id
        ⟨Real.log 2 * σ ^ 2, mul_nonneg (Real.log_nonneg one_le_two) (sq_nonneg σ)⟩
        TauCeti.Probability.rademacherMeasure ∧
      ∀ c : ℝ≥0, (c : ℝ) < Real.log 2 * σ ^ 2 →
        ¬ HasSubgaussianMGF id c TauCeti.Probability.rademacherMeasure := by
  have hLpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let σ : ℝ := (Real.sqrt (Real.log 2))⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr hLpos)
  have hLσ : Real.log 2 * σ ^ 2 = 1 := by
    simp only [σ, inv_pow, Real.sq_sqrt hLpos.le]
    exact mul_inv_cancel₀ hLpos.ne'
  have h_orlicz_eq :
      ∫ x : ℝ, Real.exp ((x / σ) ^ 2) ∂TauCeti.Probability.rademacherMeasure = 2 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    have hsq : ((-1 : ℝ) / σ) ^ 2 = Real.log 2 ∧ ((1 : ℝ) / σ) ^ 2 = Real.log 2 := by
      simp only [σ, div_inv_eq_mul, neg_one_mul, neg_sq, one_mul, Real.sq_sqrt hLpos.le, and_self]
    rw [hsq.1, hsq.2, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp only [smul_eq_mul]
    ring
  have h_orlicz_int : Integrable (fun x : ℝ ↦ Real.exp ((x / σ) ^ 2))
      TauCeti.Probability.rademacherMeasure :=
    TauCeti.Probability.integrable_rademacherMeasure _
  have h_mean : ∫ x : ℝ, x ∂TauCeti.Probability.rademacherMeasure = 0 :=
    TauCeti.Probability.integral_id_rademacherMeasure
  have h_mgf := hasSubgaussianMGF_of_integral_exp_sq_div_le_two hσ_pos
    aemeasurable_id h_mean h_orlicz_int (le_of_eq h_orlicz_eq)
  refine ⟨σ, hσ_pos, h_orlicz_eq, h_mean, h_mgf, fun c hc h_sub ↦ ?_⟩
  rw [hLσ] at hc
  let u : ℝ := min ((1 - (c : ℝ)) / (2 * ((c : ℝ) + 1))) (1 / 2)
  have hu_pos : 0 < u := by
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := c.coe_nonneg
    exact lt_min (div_pos (by linarith) (by linarith)) (by norm_num)
  have hu_le_c : u ≤ (1 - (c : ℝ)) / (2 * ((c : ℝ) + 1)) := min_le_left _ _
  let t : ℝ := Real.sqrt (2 * u)
  have ht_sq : t ^ 2 / 2 = u := by
    rw [Real.sq_sqrt (by linarith)]; ring
  have h_le : Real.cosh t ≤ Real.exp ((c : ℝ) * u) := by
    have h1 := h_sub.mgf_le t
    rw [TauCeti.Probability.mgf_id_rademacherMeasure] at h1
    refine le_of_le_of_eq h1 (congrArg Real.exp ?_)
    rw [← ht_sq]
    ring
  have hcosh : 1 + u ≤ Real.cosh t := by
    have hs : Summable (fun n : ℕ ↦ t ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial t).comp_injective fun a b hab ↦ by omega
    rw [Real.cosh_eq_tsum]
    have h2 : ∑ n ∈ Finset.range 2, t ^ (2 * n) / ((2 * n).factorial : ℝ) ≤
        ∑' n : ℕ, t ^ (2 * n) / ((2 * n).factorial : ℝ) :=
      hs.sum_le_tsum (Finset.range 2) fun n _ ↦ by positivity
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      Nat.factorial_two, Nat.cast_ofNat] at h2
    linarith [ht_sq]
  have hexp_lt : Real.exp ((c : ℝ) * u) < 1 + u := by
    by_cases hc0 : (c : ℝ) = 0
    · rw [hc0, zero_mul, Real.exp_zero]; linarith
    · have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne c.coe_nonneg (Ne.symm hc0)
      have hcu_pos : 0 < (c : ℝ) * u := mul_pos hc_pos hu_pos
      have hu_le_half : u ≤ 1 / 2 := min_le_right _ _
      have hcu_lt : (c : ℝ) * u < 1 := by nlinarith
      have hbd := Real.exp_bound_div_one_sub_of_interval' hcu_pos hcu_lt
      have hdiv_le : 1 / (1 - (c : ℝ) * u) ≤ 1 + u := by
        rw [div_le_iff₀ (by linarith)]
        have hcu2 : 2 * (c : ℝ) * ((c : ℝ) + 1) * u ≤ (c : ℝ) * (1 - (c : ℝ)) := by
          have : u * (2 * ((c : ℝ) + 1)) ≤ 1 - (c : ℝ) :=
            (le_div_iff₀ (by positivity)).mp hu_le_c
          nlinarith
        nlinarith [sq_nonneg (c : ℝ), sq_nonneg u]
      linarith
  linarith

end MGF

end ProbabilityTheory
