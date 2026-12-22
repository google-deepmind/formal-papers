/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import PaperLib.Probability.Martingale.PiecewiseExponentialDrift
import PaperLib.Probability.RademacherMenshov

/-!
# Pinelis–Gross Vector Bernstein Concentration Inequality in Hilbert Spaces

This module develops, under standard Lean axioms, the Pinelis–Gross vector Bernstein concentration
inequality for sums and empirical averages of mutually independent zero-mean bounded random vectors
in a separable real Hilbert space, together with single-sample and two-sample empirical average
concentration bounds for random vectors bounded in norm by an arbitrary radius `R > 0`:

1. **Convex `1`-Lipschitz single-step MGF bound**: variance contraction, pointwise Jensen upper
   bound `F (X ω) - E[F(X)] ≤ ‖X ω‖`, and the sharp Bernstein single-step MGF bound
   `E[exp (l * (F(X) - E[F(X)]))] ≤ exp (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)))` for `0 ≤ l`
   with `l * μ < 3`.
2. **Inductive MGF recursion & Hilbert-space `L²` orthogonality**: convexity and `1`-Lipschitzness
   under partial expectation, general Cauchy–Schwarz inequality
   `E[‖∑ i ∈ s, X i‖] ≤ √(E[‖∑ i ∈ s, X i‖ ^ 2])` without independence or separability
   assumptions, Fubini-based inductive MGF recursion for `F (∑ i ∈ s, X i)`, specialization to
   `F = norm`, exact orthogonality `E[‖∑ i ∈ s, X i‖ ^ 2] = ∑ i ∈ s, E[‖X i‖ ^ 2]`, and
   `E[‖∑ i ∈ s, X i‖] ≤ √(#s * σ ^ 2)`.
3. **Pinelis–Gross vector Bernstein inequalities**: full-range Bernstein tail bound for all
   `u ≥ 0`, the quadratic Pinelis–Gross bound for `u * μ ≤ 2 * (#s * σ ^ 2)`, and empirical
   average bounds for finite sets and `Fin B` batches.
4. **Single-sample & two-sample Hilbert-space empirical average concentration**: single-sample
   concentration around the Bochner mean and two-sample empirical average difference bounds for
   arbitrary radius `R > 0` under independent differences, paired independent batches, and separate
   internal batch independence, together with explicit sample-complexity thresholds at arbitrary
   failure probability `δ > 0`.

## Main declarations

- Single-step convex `1`-Lipschitz bounds:
  `PaperLib.ProbabilityTheory.integral_sub_integral_sq_le_sub_map_zero_sq`,
  `PaperLib.ProbabilityTheory.integral_sub_integral_sq_le_norm_sq`,
  `PaperLib.ProbabilityTheory.sub_integral_le_norm_of_convexOn`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_sub_integral_le`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_le_exp_add`.
- Inductive MGF & orthogonality:
  `PaperLib.ProbabilityTheory.convexOn_integral_add`,
  `PaperLib.ProbabilityTheory.abs_integral_add_sub_le`,
  `PaperLib.ProbabilityTheory.integral_norm_sum_le_sqrt_integral_norm_sum_sq`,
  `PaperLib.ProbabilityTheory.IndepFun.integral_exp_mul_add_le`,
  `PaperLib.ProbabilityTheory.iIndepFun.integral_exp_mul_comp_sum_le`,
  `PaperLib.ProbabilityTheory.iIndepFun.mgf_norm_sum_sub_integral_le`,
  `PaperLib.ProbabilityTheory.IndepFun.integral_norm_add_sq_eq`,
  `PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_sq_eq`,
  `PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_sq_le`,
  `PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_le_sqrt`.
- Pinelis–Gross vector Bernstein tail bounds:
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_sqrt_add_le_bernstein`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_sqrt_add_le`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_finset_average_ge_le`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_ge_le`,
  `PaperLib.ProbabilityTheory.iIndepFun.measure_norm_average_ge_le`.
- Single-sample & two-sample Hilbert concentration:
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_integral_ge_le`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_ge_le`,
  `PaperLib.ProbabilityTheory.iIndepFun.measure_norm_average_sub_mean_ge_le`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_average_ge_le_exp`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_average_ge_le_exp_of_prod`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_average_ge_le_two_mul_exp`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_ge_le_of_log`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_average_ge_le_of_log`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_average_ge_le_of_prod_of_log`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_average_ge_le_of_indep_of_log`.

## References

- Iosif Pinelis, *Optimum Bounds for the Distributions of Martingales in Banach Spaces*,
  The Annals of Probability 22 (1994), no. 4, 1679–1706, DOI: 10.1214/aop/1176988477.
- David Gross, *Recovering Low-Rank Matrices From Few Coefficients in Any Basis*,
  IEEE Transactions on Information Theory 57 (2011), no. 3, 1548–1566,
  DOI: 10.1109/tit.2011.2104999.
- Michel Ledoux and Michel Talagrand, *Probability in Banach Spaces*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete, vol. 23, Springer, Berlin, 1991, DOI: 10.1007/978-3-642-20212-4.
- Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities*,
  Oxford University Press, Oxford, 2013, DOI: 10.1093/acprof:oso/9780199535255.001.0001.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped RealInnerProductSpace ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Convex 1-Lipschitz single-step MGF bound -/

section ConvexLipschitzSingleStep

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]

private lemma exp_le_one_add_add_sq_div_of_le {x c : ℝ} (hxc : x ≤ c) (hc₃ : c < 3) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3)) := by
  have hx₃ : x < 3 := hxc.trans_lt hc₃
  have h := ProbabilityTheory.exp_le_one_add_add_sq_div_two_mul_one_sub_div_three hx₃
  have hdiv : x ^ 2 / (2 * (1 - x / 3)) ≤ x ^ 2 / (2 * (1 - c / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by linarith) (by linarith)
  linarith

private lemma continuous_of_abs_sub_le {F : E → ℝ} (hF : ∀ x y, |F x - F y| ≤ ‖x - y‖) :
    Continuous F :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hF x y).continuous

private lemma abs_le_norm_add_abs_zero_of_abs_sub_le {F : E → ℝ}
    (hF : ∀ x y, |F x - F y| ≤ ‖x - y‖) (x : E) : |F x| ≤ ‖x‖ + |F 0| := by
  have h1 : |F x - F 0| ≤ ‖x‖ := by simpa using hF x 0
  linarith [abs_sub_abs_le_abs_sub (F x) (F 0)]

private lemma integrable_norm_sq_of_norm_le_const [IsFiniteMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := by
  refine (integrable_const (max M 0 ^ 2)).mono' (hX.norm.pow 2) ?_
  filter_upwards [hM] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [hω.trans (le_max_left M 0), norm_nonneg (X ω), le_max_right M 0]

private lemma integrable_comp_of_abs_sub_le [IsFiniteMeasure P] {X : Ω → E}
    (hX : Integrable X P) {F : E → ℝ} (hF : ∀ x y, |F x - F y| ≤ ‖x - y‖) :
    Integrable (fun ω ↦ F (X ω)) P :=
  (hX.norm.add (integrable_const |F 0|)).mono'
    ((continuous_of_abs_sub_le hF).comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_le_norm_add_abs_zero_of_abs_sub_le hF (X ω))

private lemma integrable_exp_mul_comp_of_norm_le_const [IsFiniteMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M)
    {F : E → ℝ} (hF : ∀ x y, |F x - F y| ≤ ‖x - y‖) (l : ℝ) :
    Integrable (fun ω ↦ Real.exp (l * F (X ω))) P := by
  have h_cont : Continuous (fun x : E ↦ Real.exp (l * F x)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_of_abs_sub_le hF))
  refine (integrable_const (Real.exp (|l| * (max M 0 + |F 0|)))).mono'
    (h_cont.comp_aestronglyMeasurable hX) ?_
  filter_upwards [hM] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have h_abs : |F (X ω)| ≤ max M 0 + |F 0| := by
    linarith [abs_le_norm_add_abs_zero_of_abs_sub_le hF (X ω), hω, le_max_left M 0]
  exact (le_abs_self _).trans ((abs_mul l (F (X ω))).trans_le
    (mul_le_mul_of_nonneg_left h_abs (abs_nonneg l)))

private lemma integrable_sub_sq_of_abs_sub_le [IsFiniteMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M)
    {F : E → ℝ} (hF_lip : ∀ x y, |F x - F y| ≤ ‖x - y‖) (c : ℝ) :
    Integrable (fun ω ↦ (F (X ω) - c) ^ 2) P := by
  have hD_int : Integrable (fun ω ↦ F (X ω) - c) P :=
    (integrable_comp_of_abs_sub_le (Integrable.of_bound hX M hM) hF_lip).sub (integrable_const c)
  have h_sub_lip (x y : E) : |(F x - c) - (F y - c)| ≤ ‖x - y‖ := by simpa using hF_lip x y
  refine Integrable.of_bound (hD_int.aestronglyMeasurable.pow 2) ((max M 0 + |F 0 - c|) ^ 2) ?_
  filter_upwards [hM] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have h_le : |F (X ω) - c| ≤ max M 0 + |F 0 - c| := by
    linarith [abs_le_norm_add_abs_zero_of_abs_sub_le h_sub_lip (X ω), hω, le_max_left M 0]
  nlinarith [abs_nonneg (F (X ω) - c), le_max_right M 0]

private lemma integral_norm_le_sqrt_integral_sq [IsProbabilityMeasure P] {f : Ω → E}
    (hf : AEStronglyMeasurable f P) (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) :
    ∫ ω, ‖f ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have hf_norm : Integrable (fun ω ↦ ‖f ω‖) P :=
    (hf_sq.add (integrable_const (1 : ℝ))).mono' hf.norm (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖f ω‖ - 1)])
  set m : ℝ := ∫ ω, ‖f ω‖ ∂P
  have h0 : 0 ≤ ∫ ω, (‖f ω‖ - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h_eq : ∫ ω, (‖f ω‖ - m) ^ 2 ∂P = (∫ ω, ‖f ω‖ ^ 2 ∂P) - m ^ 2 := by
    simp_rw [show ∀ ω, (‖f ω‖ - m) ^ 2 = ‖f ω‖ ^ 2 - (2 * m * ‖f ω‖ - m ^ 2) from fun _ ↦ by ring]
    have hlin : Integrable (fun ω ↦ 2 * m * ‖f ω‖ - m ^ 2) P :=
      (hf_norm.const_mul (2 * m)).sub (integrable_const (m ^ 2))
    rw [integral_sub hf_sq hlin, integral_sub (hf_norm.const_mul (2 * m)) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
    dsimp [m]; ring
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- For a `1`-Lipschitz function `F : E → ℝ` and an a.e. bounded random vector `X` on a
probability space,
`∫ ω, (F (X ω) - ∫ ω', F (X ω') ∂P) ^ 2 ∂P ≤ ∫ ω, (F (X ω) - F 0) ^ 2 ∂P`. -/
lemma integral_sub_integral_sq_le_sub_map_zero_sq [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M)
    {F : E → ℝ} (hF_lip : ∀ x y, |F x - F y| ≤ ‖x - y‖) :
    ∫ ω, (F (X ω) - ∫ ω', F (X ω') ∂P) ^ 2 ∂P ≤ ∫ ω, (F (X ω) - F 0) ^ 2 ∂P := by
  set m : ℝ := ∫ ω', F (X ω') ∂P
  set Y : Ω → ℝ := fun ω ↦ F (X ω) - F 0
  set a : ℝ := m - F 0
  have hFX_int := integrable_comp_of_abs_sub_le (Integrable.of_bound hX M hM) hF_lip
  have hY_int : Integrable Y P := hFX_int.sub (integrable_const (F 0))
  have hY_sq_int : Integrable (fun ω ↦ Y ω ^ 2) P :=
    integrable_sub_sq_of_abs_sub_le hX hM hF_lip (F 0)
  have ha_eq : ∫ ω, Y ω ∂P = a := by simp [Y, a, m, integral_sub hFX_int (integrable_const _)]
  simp_rw [show ∀ ω, (F (X ω) - m) ^ 2 = Y ω ^ 2 - (2 * a * Y ω - a ^ 2) from fun _ ↦ by
    dsimp [Y, a]; ring]
  have hlin : Integrable (fun ω ↦ 2 * a * Y ω - a ^ 2) P :=
    (hY_int.const_mul (2 * a)).sub (integrable_const (a ^ 2))
  rw [integral_sub hY_sq_int hlin,
    integral_sub (hY_int.const_mul (2 * a)) (integrable_const (a ^ 2)), integral_const_mul,
    ha_eq, integral_const, smul_eq_mul, probReal_univ, one_mul]
  nlinarith [sq_nonneg a]

/-- For a `1`-Lipschitz function `F : E → ℝ` and an a.e. bounded random vector `X` on a
probability space,
`∫ ω, (F (X ω) - ∫ ω', F (X ω') ∂P) ^ 2 ∂P ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P`. -/
lemma integral_sub_integral_sq_le_norm_sq [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M)
    {F : E → ℝ} (hF_lip : ∀ x y, |F x - F y| ≤ ‖x - y‖) :
    ∫ ω, (F (X ω) - ∫ ω', F (X ω') ∂P) ^ 2 ∂P ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  refine (integral_sub_integral_sq_le_sub_map_zero_sq hX hM hF_lip).trans
    (integral_mono (integrable_sub_sq_of_abs_sub_le hX hM hF_lip (F 0))
      (integrable_norm_sq_of_norm_le_const hX hM) fun ω ↦ ?_)
  have h1 : |F (X ω) - F 0| ≤ ‖X ω‖ := by simpa using hF_lip (X ω) 0
  nlinarith [abs_nonneg (F (X ω) - F 0), norm_nonneg (X ω), sq_abs (F (X ω) - F 0)]

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- If `X` is integrable on a probability space with `∫ ω, X ω ∂P = 0` and `F : E → ℝ` is
convex and `1`-Lipschitz, then `F (X ω) - ∫ ω', F (X ω') ∂P ≤ ‖X ω‖` for every `ω : Ω`. -/
lemma sub_integral_le_norm_of_convexOn [IsProbabilityMeasure P] {X : Ω → E}
    (hX : Integrable X P) (hX_mean : ∫ ω, X ω ∂P = 0) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_lip : ∀ x y, |F x - F y| ≤ ‖x - y‖) (ω : Ω) :
    F (X ω) - ∫ ω', F (X ω') ∂P ≤ ‖X ω‖ := by
  have h_jensen : F 0 ≤ ∫ ω', F (X ω') ∂P := by
    simpa [hX_mean] using hF_conv.map_integral_le (continuous_of_abs_sub_le hF_lip).continuousOn
      isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) hX
      (integrable_comp_of_abs_sub_le hX hF_lip)
  exact (sub_le_sub_left h_jensen (F (X ω))).trans
    ((le_abs_self _).trans (by simpa using hF_lip _ 0))

/-- **Single-step convex `1`-Lipschitz Bernstein MGF bound.** If `X` is a zero-mean random
vector with `‖X ω‖ ≤ μ` a.s. and `∫ ‖X ω‖ ^ 2 ∂P ≤ σ ^ 2`, `F : E → ℝ` is convex and
`1`-Lipschitz, and `0 ≤ l` with `l * μ < 3`, then
`∫ exp (l * (F (X ω) - ∫ F (X ω') ∂P)) ∂P ≤ exp (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)))`. -/
theorem integral_exp_mul_sub_integral_le [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) (hX_mean : ∫ ω, X ω ∂P = 0) {μ σ : ℝ}
    (hX_bound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ μ) (hX_sq : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ σ ^ 2)
    {F : E → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_lip : ∀ x y, |F x - F y| ≤ ‖x - y‖)
    {l : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l * μ < 3) :
    ∫ ω, Real.exp (l * (F (X ω) - ∫ ω', F (X ω') ∂P)) ∂P ≤
      Real.exp (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) := by
  have h_denom_pos : 0 < 2 * (1 - l * μ / 3) := by linarith
  set m : ℝ := ∫ ω', F (X ω') ∂P
  set D : Ω → ℝ := fun ω ↦ F (X ω) - m
  set k : ℝ := l ^ 2 / (2 * (1 - l * μ / 3))
  have hX_int : Integrable X P := Integrable.of_bound hX μ hX_bound
  have hFX_int := integrable_comp_of_abs_sub_le hX_int hF_lip
  have hD_int : Integrable D P := hFX_int.sub (integrable_const m)
  have h_ae_exp : ∀ᵐ ω ∂P, Real.exp (l * D ω) ≤ (1 + l * D ω) + k * D ω ^ 2 := by
    filter_upwards [hX_bound] with ω hω
    have hD_norm : D ω ≤ ‖X ω‖ :=
      sub_integral_le_norm_of_convexOn hX_int hX_mean hF_conv hF_lip ω
    have hq := exp_le_one_add_add_sq_div_of_le
      (mul_le_mul_of_nonneg_left (hD_norm.trans hω) hl₀) hl₁
    exact hq.trans_eq (by dsimp [k]; ring)
  have h_exp_int : Integrable (fun ω ↦ Real.exp (l * D ω)) P := by
    rw [show (fun ω ↦ Real.exp (l * D ω)) = fun ω ↦ Real.exp (-l * m) * Real.exp (l * F (X ω)) by
      ext ω; rw [← Real.exp_add]; dsimp [D]; ring_nf]
    exact (integrable_exp_mul_comp_of_norm_le_const hX hX_bound hF_lip l).const_mul _
  have h1_int : Integrable (fun ω ↦ 1 + l * D ω) P :=
    (integrable_const (1 : ℝ)).add (hD_int.const_mul l)
  have h2_int : Integrable (fun ω ↦ k * D ω ^ 2) P :=
    (integrable_sub_sq_of_abs_sub_le hX hX_bound hF_lip m).const_mul k
  have h12_int : Integrable (fun ω ↦ (1 + l * D ω) + k * D ω ^ 2) P := h1_int.add h2_int
  calc
    ∫ ω, Real.exp (l * D ω) ∂P ≤ ∫ ω, ((1 + l * D ω) + k * D ω ^ 2) ∂P :=
      integral_mono_ae h_exp_int h12_int h_ae_exp
    _ = 1 + l * (∫ ω, D ω ∂P) + k * (∫ ω, D ω ^ 2 ∂P) := by
      rw [integral_add h1_int h2_int, integral_add (integrable_const 1) (hD_int.const_mul l),
        integral_const, smul_eq_mul, probReal_univ, mul_one, integral_const_mul, integral_const_mul]
    _ ≤ 1 + l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)) := by
      have hD_mean : ∫ ω, D ω ∂P = 0 := by simp [D, m, integral_sub hFX_int (integrable_const _)]
      have hD_sq := (integral_sub_integral_sq_le_norm_sq hX hX_bound hF_lip).trans hX_sq
      rw [hD_mean, mul_zero, add_zero]
      have h_mul := mul_le_mul_of_nonneg_left hD_sq (by positivity : 0 ≤ k)
      linarith [show k * σ ^ 2 = l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)) by dsimp [k]; ring]
    _ ≤ Real.exp (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) := by
      linarith [Real.add_one_le_exp (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)))]

/-- Uncentered single-step convex `1`-Lipschitz Bernstein MGF bound: under the hypotheses of
`PaperLib.ProbabilityTheory.integral_exp_mul_sub_integral_le`,
`∫ exp (l * F (X ω)) ∂P ≤ exp (l * ∫ F (X ω) ∂P + l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)))`. -/
theorem integral_exp_mul_le_exp_add [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) (hX_mean : ∫ ω, X ω ∂P = 0) {μ σ : ℝ}
    (hX_bound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ μ) (hX_sq : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ σ ^ 2)
    {F : E → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_lip : ∀ x y, |F x - F y| ≤ ‖x - y‖)
    {l : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l * μ < 3) :
    ∫ ω, Real.exp (l * F (X ω)) ∂P ≤
      Real.exp (l * (∫ ω, F (X ω) ∂P) + l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) := by
  set m : ℝ := ∫ ω, F (X ω) ∂P
  rw [show (fun ω ↦ Real.exp (l * F (X ω))) =
      fun ω ↦ Real.exp (l * m) * Real.exp (l * (F (X ω) - m)) by
    ext ω; rw [← Real.exp_add]; ring_nf, integral_const_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (integral_exp_mul_sub_integral_le hX hX_mean hX_bound hX_sq hF_conv hF_lip hl₀ hl₁)
    (Real.exp_pos _).le

end ConvexLipschitzSingleStep

/-! ### 2. Inductive MGF recursion and Hilbert-space `L²` orthogonality -/

section IndependentSumMGFAndMomentBounds

variable {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If `F : E → ℝ` is convex and `1`-Lipschitz and `V` is integrable on a probability space,
then `u ↦ ∫ ω, F (u + V ω) ∂P` is convex on `Set.univ`. -/
lemma convexOn_integral_add [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsProbabilityMeasure P] {V : Ω → E} (hV : Integrable V P) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_lip : ∀ x y, |F x - F y| ≤ ‖x - y‖) :
    ConvexOn ℝ Set.univ (fun u ↦ ∫ ω, F (u + V ω) ∂P) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  have h_int (u : E) : Integrable (fun ω ↦ F (u + V ω)) P :=
    integrable_comp_of_abs_sub_le ((integrable_const u).add hV) hF_lip
  have h_pt (ω : Ω) :
      F ((a • u₁ + b • u₂) + V ω) ≤ a * F (u₁ + V ω) + b * F (u₂ + V ω) := by
    rw [show (a • u₁ + b • u₂) + V ω = a • (u₁ + V ω) + b • (u₂ + V ω) by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
    simpa only [smul_eq_mul] using
      hF_conv.2 (Set.mem_univ (u₁ + V ω)) (Set.mem_univ (u₂ + V ω)) ha hb hab
  have h_comb_int : Integrable (fun ω ↦ a * F (u₁ + V ω) + b * F (u₂ + V ω)) P :=
    ((h_int u₁).const_mul a).add ((h_int u₂).const_mul b)
  refine (integral_mono (h_int _) h_comb_int h_pt).trans_eq ?_
  rw [integral_add ((h_int u₁).const_mul a) ((h_int u₂).const_mul b),
    integral_const_mul, integral_const_mul, smul_eq_mul, smul_eq_mul]

/-- If `F : E → ℝ` is `1`-Lipschitz and `V` is integrable on a probability space, then
`u ↦ ∫ ω, F (u + V ω) ∂P` is `1`-Lipschitz. -/
lemma abs_integral_add_sub_le [NormedAddCommGroup E] [IsProbabilityMeasure P]
    {V : Ω → E} (hV : Integrable V P) {F : E → ℝ}
    (hF_lip : ∀ x y, |F x - F y| ≤ ‖x - y‖) (u₁ u₂ : E) :
    |(∫ ω, F (u₁ + V ω) ∂P) - ∫ ω, F (u₂ + V ω) ∂P| ≤ ‖u₁ - u₂‖ := by
  have h_int (u : E) : Integrable (fun ω ↦ F (u + V ω)) P :=
    integrable_comp_of_abs_sub_le ((integrable_const u).add hV) hF_lip
  rw [← integral_sub (h_int u₁) (h_int u₂), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono ((h_int u₁).sub (h_int u₂)).norm
    (integrable_const ‖u₁ - u₂‖) fun ω ↦ ?_).trans_eq (by simp))
  simpa [Real.norm_eq_abs, add_sub_add_right_eq_sub] using hF_lip (u₁ + V ω) (u₂ + V ω)

private lemma ae_norm_sum_le [NormedAddCommGroup E] {X : ι → Ω → E} {s : Finset ι}
    {μ : ℝ} (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ) :
    ∀ᵐ ω ∂P, ‖∑ i ∈ s, X i ω‖ ≤ (#s : ℝ) * μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    filter_upwards [h_bound a (mem_insert_self a t),
      ih fun i hi ↦ h_bound i (mem_insert_of_mem hi)] with ω h1 h2
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith [norm_add_le (X a ω) (∑ i ∈ t, X i ω)]

/-- For any finite family of a.e. strongly measurable, a.e. bounded random vectors `X i` in a
normed additive commutative group on a probability space,
`∫ ω, ‖∑ i ∈ s, X i ω‖ ∂P ≤ √(∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂P)`. -/
lemma integral_norm_sum_le_sqrt_integral_norm_sum_sq [NormedAddCommGroup E]
    [IsProbabilityMeasure P] {X : ι → Ω → E} {s : Finset ι}
    (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P) {μ : ℝ}
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂P) := by
  have hS_meas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    Finset.aestronglyMeasurable_fun_sum s h_meas
  exact integral_norm_le_sqrt_integral_sq hS_meas
    (integrable_norm_sq_of_norm_le_const hS_meas (ae_norm_sum_le h_bound))

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma integral_add_eq_double_integral_and_integrable [IsFiniteMeasure P]
    {U V : Ω → E} (hUV : IndepFun U V P) (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {H : E → ℝ} (hH : Continuous H) (h_int : Integrable (fun ω ↦ H (U ω + V ω)) P) :
    (∫ ω, H (U ω + V ω) ∂P = ∫ ω₁, (∫ ω₂, H (U ω₁ + V ω₂) ∂P) ∂P) ∧
      Integrable (fun ω₁ ↦ ∫ ω₂, H (U ω₁ + V ω₂) ∂P) P := by
  let g : E × E → ℝ := fun p ↦ H (p.1 + p.2)
  have hg_cont : Continuous g := hH.comp continuous_add
  have h_prod_int : Integrable g ((P.map U).prod (P.map V)) := by
    rwa [← hUV.map_prod_eq_prod_map_map hU hV,
      integrable_map_measure hg_cont.aestronglyMeasurable (hU.prodMk hV)]
  have h_inner_eq (u : E) : ∫ v, H (u + v) ∂(P.map V) = ∫ ω₂, H (u + V ω₂) ∂P :=
    integral_map hV (hH.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have h_left := h_prod_int.integral_prod_left
  refine ⟨?_, ((integrable_map_measure h_left.aestronglyMeasurable hU).mp h_left).congr
    (Eventually.of_forall fun ω₁ ↦ h_inner_eq (U ω₁))⟩
  calc
    ∫ ω, H (U ω + V ω) ∂P = ∫ p, g p ∂(P.map (fun ω ↦ (U ω, V ω))) :=
      (integral_map (hU.prodMk hV) hg_cont.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂((P.map U).prod (P.map V)) := by rw [hUV.map_prod_eq_prod_map_map hU hV]
    _ = ∫ u, (∫ v, H (u + v) ∂(P.map V)) ∂(P.map U) := integral_prod g h_prod_int
    _ = ∫ ω₁, (∫ v, H (U ω₁ + v) ∂(P.map V)) ∂P := integral_map hU h_left.aestronglyMeasurable
    _ = ∫ ω₁, (∫ ω₂, H (U ω₁ + V ω₂) ∂P) ∂P := by simp_rw [h_inner_eq]

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Inductive MGF step for independent bounded random vectors `U, V`: if `U` has mean zero,
`‖U‖ ≤ μ` a.s., `∫ ‖U‖ ^ 2 ≤ σ ^ 2`, `F : E → ℝ` is convex and `1`-Lipschitz, `0 ≤ l` with
`l * μ < 3`, and `∫ exp (l * F (u + V)) ≤ exp (l * ∫ F (u + V) + c)` for all `u`, then
`∫ exp (l * F (U + V)) ≤ exp (l * ∫ F (U + V) + (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)) + c))`. -/
theorem IndepFun.integral_exp_mul_add_le [IsProbabilityMeasure P] {U V : Ω → E}
    (hUV : IndepFun U V P) (hU : AEMeasurable U P) (hV : AEMeasurable V P) {μ M σ : ℝ}
    (hU_mean : ∫ ω, U ω ∂P = 0) (hU_bound : ∀ᵐ ω ∂P, ‖U ω‖ ≤ μ)
    (hU_sq : ∫ ω, ‖U ω‖ ^ 2 ∂P ≤ σ ^ 2) (hV_bound : ∀ᵐ ω ∂P, ‖V ω‖ ≤ M)
    {F : E → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_lip : ∀ x y, |F x - F y| ≤ ‖x - y‖)
    {l c : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l * μ < 3)
    (hV_mgf : ∀ u : E, ∫ ω, Real.exp (l * F (u + V ω)) ∂P ≤
      Real.exp (l * (∫ ω, F (u + V ω) ∂P) + c)) :
    ∫ ω, Real.exp (l * F (U ω + V ω)) ∂P ≤
      Real.exp (l * (∫ ω, F (U ω + V ω) ∂P) +
        (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)) + c)) := by
  have hV_int : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable M hV_bound
  let Fbar : E → ℝ := fun u ↦ ∫ ω, F (u + V ω) ∂P
  have hFbar_conv : ConvexOn ℝ Set.univ Fbar := convexOn_integral_add hV_int hF_conv hF_lip
  have hFbar_lip := abs_integral_add_sub_le hV_int hF_lip
  have h_sum_bound : ∀ᵐ ω ∂P, ‖U ω + V ω‖ ≤ μ + M := by
    filter_upwards [hU_bound, hV_bound] with ω h1 h2
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have h_sum_meas := hU.aestronglyMeasurable.add hV.aestronglyMeasurable
  have hF_cont : Continuous F := continuous_of_abs_sub_le hF_lip
  have h_exp_fub := integral_add_eq_double_integral_and_integrable hUV hU hV
    (Real.continuous_exp.comp (continuous_const.mul hF_cont))
    (integrable_exp_mul_comp_of_norm_le_const h_sum_meas h_sum_bound hF_lip l)
  have h_F_fub := integral_add_eq_double_integral_and_integrable hUV hU hV hF_cont
    (integrable_comp_of_abs_sub_le (Integrable.of_bound h_sum_meas (μ + M) h_sum_bound) hF_lip)
  calc
    ∫ ω, Real.exp (l * F (U ω + V ω)) ∂P =
        ∫ ω₁, (∫ ω₂, Real.exp (l * F (U ω₁ + V ω₂)) ∂P) ∂P := h_exp_fub.1
    _ ≤ ∫ ω₁, Real.exp (l * Fbar (U ω₁)) * Real.exp c ∂P :=
      integral_mono h_exp_fub.2
        ((integrable_exp_mul_comp_of_norm_le_const hU.aestronglyMeasurable hU_bound hFbar_lip
          l).mul_const _) fun ω₁ ↦ by simpa [Fbar, Real.exp_add] using hV_mgf (U ω₁)
    _ = (∫ ω₁, Real.exp (l * Fbar (U ω₁)) ∂P) * Real.exp c := integral_mul_const _ _
    _ ≤ Real.exp (l * (∫ ω₁, Fbar (U ω₁) ∂P) +
          l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) * Real.exp c :=
      mul_le_mul_of_nonneg_right
        (integral_exp_mul_le_exp_add hU.aestronglyMeasurable hU_mean hU_bound hU_sq
          hFbar_conv hFbar_lip hl₀ hl₁) (Real.exp_pos _).le
    _ = Real.exp (l * (∫ ω, F (U ω + V ω) ∂P) +
          (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)) + c)) := by
      rw [← Real.exp_add, ← h_F_fub.1]; ring_nf

/-- **Inductive convex `1`-Lipschitz MGF bound for independent sums.** For mutually independent
random vectors `X i` with `∫ X i = 0`, `‖X i‖ ≤ μ` a.s., and `∫ ‖X i‖ ^ 2 ≤ σ ^ 2` for `i ∈ s`,
any convex `1`-Lipschitz `F : E → ℝ` and `0 ≤ l` with `l * μ < 3` satisfy
`∫ exp (l * F (∑ i ∈ s, X i)) ≤`
`exp (l * ∫ F (∑ i ∈ s, X i) + (#s) * l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)))`. -/
theorem iIndepFun.integral_exp_mul_comp_sum_le {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {μ σ : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ)
    (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    {F : E → ℝ} (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_lip : ∀ x y, |F x - F y| ≤ ‖x - y‖)
    {l : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l * μ < 3) :
    ∫ ω, Real.exp (l * F (∑ i ∈ s, X i ω)) ∂P ≤
      Real.exp (l * (∫ ω, F (∑ i ∈ s, X i ω) ∂P) +
        (#s : ℝ) * l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | insert a t ha ih =>
    have h_mean_t := fun i hi ↦ h_mean i (mem_insert_of_mem hi)
    have h_bound_t := fun i hi ↦ h_bound i (mem_insert_of_mem hi)
    have h_sq_t := fun i hi ↦ h_sq i (mem_insert_of_mem hi)
    let V : Ω → E := ∑ i ∈ t, X i
    have hV_eq (ω : Ω) : V ω = ∑ i ∈ t, X i ω := Finset.sum_apply ω t X
    have hV_bound : ∀ᵐ ω ∂P, ‖V ω‖ ≤ (#t : ℝ) * μ := by
      simpa [hV_eq] using ae_norm_sum_le h_bound_t
    have h_step_t (u : E) : ∫ ω, Real.exp (l * F (u + V ω)) ∂P ≤
        Real.exp (l * (∫ ω, F (u + V ω) ∂P) +
          (#t : ℝ) * l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) := by
      simpa [hV_eq] using ih h_mean_t h_bound_t h_sq_t
        (hF_conv.comp_affineMap (AffineMap.const ℝ E u + AffineMap.id ℝ E))
        (fun v₁ v₂ ↦ by simpa [add_sub_add_left_eq_sub] using hF_lip (u + v₁) (u + v₂))
    simp_rw [Finset.sum_insert ha, ← hV_eq, Finset.card_insert_of_notMem ha, Nat.cast_add,
      Nat.cast_one]
    exact (IndepFun.integral_exp_mul_add_le (h_indep.indepFun_finsetSum_of_notMem₀ h_meas ha).symm
      (h_meas a) (t.aemeasurable_sum fun i _ ↦ h_meas i) (h_mean a (mem_insert_self a t))
      (h_bound a (mem_insert_self a t)) (h_sq a (mem_insert_self a t)) hV_bound hF_conv hF_lip
      hl₀ hl₁ h_step_t).trans_eq (by congr 1; ring)

/-- Centered-norm MGF bound for sums of independent zero-mean bounded random vectors: for
`0 ≤ l` with `l * μ < 3`, the MGF of `‖∑ i ∈ s, X i‖ - E[‖∑ i ∈ s, X i‖]` at `l` is bounded by
`exp ((#s) * l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)))`. -/
theorem iIndepFun.mgf_norm_sum_sub_integral_le {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {μ σ : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ)
    (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    {l : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l * μ < 3) :
    ∫ ω, Real.exp (l * (‖∑ i ∈ s, X i ω‖ - ∫ ω', ‖∑ i ∈ s, X i ω'‖ ∂P)) ∂P ≤
      Real.exp ((#s : ℝ) * l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) := by
  set m : ℝ := ∫ ω', ‖∑ i ∈ s, X i ω'‖ ∂P
  have h_step := iIndepFun.integral_exp_mul_comp_sum_le h_indep h_meas h_mean h_bound h_sq
    convexOn_univ_norm abs_norm_sub_norm_le hl₀ hl₁
  rw [show (fun ω ↦ Real.exp (l * (‖∑ i ∈ s, X i ω‖ - m))) =
      fun ω ↦ Real.exp (-l * m) * Real.exp (l * ‖∑ i ∈ s, X i ω‖) by
    ext ω; rw [← Real.exp_add]; ring_nf, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h_step (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; dsimp [m]; ring)

end IndependentSumMGFAndMomentBounds

section InnerProductMeanSquareBounds

variable {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- For two independent a.e. bounded random vectors `U, V` in a separable real Hilbert space
with `∫ ω, U ω ∂P = 0`,
`∫ ω, ‖U ω + V ω‖ ^ 2 ∂P = (∫ ω, ‖U ω‖ ^ 2 ∂P) + ∫ ω, ‖V ω‖ ^ 2 ∂P`. -/
theorem IndepFun.integral_norm_add_sq_eq [IsProbabilityMeasure P] {U V : Ω → E}
    (hUV : IndepFun U V P) (hU : AEMeasurable U P) (hV : AEMeasurable V P) {μ M : ℝ}
    (hU_mean : ∫ ω, U ω ∂P = 0)
    (hU_bound : ∀ᵐ ω ∂P, ‖U ω‖ ≤ μ) (hV_bound : ∀ᵐ ω ∂P, ‖V ω‖ ≤ M) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂P = (∫ ω, ‖U ω‖ ^ 2 ∂P) + ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  have hU_int := Integrable.of_bound hU.aestronglyMeasurable μ hU_bound
  have hV_int := Integrable.of_bound hV.aestronglyMeasurable M hV_bound
  have hU_sq := integrable_norm_sq_of_norm_le_const hU.aestronglyMeasurable hU_bound
  have hV_sq := integrable_norm_sq_of_norm_le_const hV.aestronglyMeasurable hV_bound
  have h_inner_int : Integrable (fun ω ↦ ⟪U ω, V ω⟫) P :=
    hUV.integrable_bilin hU_int hV_int (innerSL ℝ)
  have h_inner_eq : ∫ ω, ⟪U ω, V ω⟫ ∂P = 0 := by
    have h := hUV.integral_bilin hU_int hV_int (innerSL ℝ)
    rwa [hU_mean, map_zero, zero_apply] at h
  have h1_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫) P :=
    hU_sq.add (h_inner_int.const_mul 2)
  simp_rw [fun ω ↦ norm_add_sq_real (U ω) (V ω)]
  rw [integral_add h1_int hV_sq, integral_add hU_sq (h_inner_int.const_mul 2),
    integral_const_mul, h_inner_eq, mul_zero, add_zero]

/-- In a separable real Hilbert space, the expected squared norm of a finite sum of independent
zero-mean a.e. bounded random vectors equals the sum of their expected squared norms. -/
theorem iIndepFun.integral_norm_sum_sq_eq {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {μ : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact (ProbabilityTheory.integral_norm_sum_sq_eq_of_pairwise_indep
    (fun i hi ↦ MemLp.of_bound (h_meas i).aestronglyMeasurable μ (h_bound i hi))
    h_mean (fun i _ j _ hij ↦ h_indep.indepFun hij)).2

/-- In a separable real Hilbert space, if mutually independent zero-mean a.e. bounded random
vectors `X i` satisfy `∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2` for `i ∈ s`, then
`∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂P ≤ (#s : ℝ) * σ ^ 2`. -/
lemma iIndepFun.integral_norm_sum_sq_le {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {μ σ : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ)
    (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂P ≤ (#s : ℝ) * σ ^ 2 := by
  rw [iIndepFun.integral_norm_sum_sq_eq h_indep h_meas h_mean h_bound]
  exact (Finset.sum_le_sum h_sq).trans_eq (by simp)

/-- In a separable real Hilbert space, if mutually independent zero-mean a.e. bounded random
vectors `X i` satisfy `∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2` for `i ∈ s`, then
`∫ ω, ‖∑ i ∈ s, X i ω‖ ∂P ≤ √((#s : ℝ) * σ ^ 2)`. -/
lemma iIndepFun.integral_norm_sum_le_sqrt {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {μ σ : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ)
    (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ∂P ≤ Real.sqrt ((#s : ℝ) * σ ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact (integral_norm_sum_le_sqrt_integral_norm_sum_sq
    (fun i _ ↦ (h_meas i).aestronglyMeasurable) h_bound).trans
    (Real.sqrt_le_sqrt (iIndepFun.integral_norm_sum_sq_le h_indep h_meas h_mean h_bound h_sq))

end InnerProductMeanSquareBounds

/-! ### 3. Pinelis–Gross vector Bernstein inequalities for sums and averages -/

section VectorBernsteinInequality

private lemma neg_sq_sub_sqrt_div_four_le {b v t : ℝ} (hv : 0 < v) :
    -((b * t - Real.sqrt v) ^ 2) / (4 * v) ≤ -(b ^ 2 * t ^ 2) / (8 * v) + 1 / 4 := by
  have h_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have h_nonneg : 0 ≤ (b * t - 2 * Real.sqrt v) ^ 2 / (8 * v) := by positivity
  have h_ident : (-(b ^ 2 * t ^ 2) / (8 * v) + 1 / 4) -
      (-((b * t - Real.sqrt v) ^ 2) / (4 * v)) = (b * t - 2 * Real.sqrt v) ^ 2 / (8 * v) := by
    have hv_ne : v ≠ 0 := hv.ne'
    field_simp; linear_combination -8 * h_sq
  linarith

variable {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measureReal_le_exp_of_mul_le_sqrt [IsProbabilityMeasure P] {b σ t : ℝ}
    (hb : 0 < b) (hσ : 0 < σ ^ 2) (ht : 0 < t) (h_small : b * t ≤ Real.sqrt (b * σ ^ 2))
    (A : Set Ω) : P.real A ≤ Real.exp (-(t ^ 2 * b) / (8 * σ ^ 2) + 1 / 4) := by
  have h_sq_le :=
    (pow_le_pow_left₀ (by positivity) h_small 2).trans_eq (Real.sq_sqrt (mul_pos hb hσ).le)
  have h_bt_le : t ^ 2 * b ≤ σ ^ 2 := by nlinarith [show (b * t) ^ 2 = b * (t ^ 2 * b) by ring]
  have h_exp_nonneg : 0 ≤ -(t ^ 2 * b) / (8 * σ ^ 2) + 1 / 4 := by
    have h_div_le : (t ^ 2 * b) / (8 * σ ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    rw [neg_div]; linarith
  exact ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ).trans
    (by simpa using Real.exp_monotone h_exp_nonneg)

private lemma nonneg_of_ae_norm_le_of_mul_sq_pos [IsProbabilityMeasure P]
    [NormedAddCommGroup E] {X : ι → Ω → E} {s : Finset ι} {μ σ : ℝ}
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ) (hV : 0 < (#s : ℝ) * σ ^ 2) : 0 ≤ μ := by
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := Finset.ne_empty_iff_nonempty.mp (by rintro rfl; simp at hV)
  obtain ⟨ω₀, hω₀⟩ := (h_bound i₀ hi₀).exists
  exact (norm_nonneg _).trans hω₀

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Pinelis–Gross vector Bernstein inequality (full-range Bernstein form).** For mutually
independent zero-mean random vectors `X i` in a separable real Hilbert space with `‖X i ω‖ ≤ μ`
a.s. and `∫ ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2` for `i ∈ s`, if `V = (#s : ℝ) * σ ^ 2 > 0` and `0 ≤ u`,
then `P.real {ω | √V + u ≤ ‖∑ i ∈ s, X i ω‖} ≤ exp (-u ^ 2 / (2 * (V + μ * u / 3)))`. -/
theorem iIndepFun.measureReal_norm_sum_ge_sqrt_add_le_bernstein {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {μ σ u : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ)
    (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hV : 0 < (#s : ℝ) * σ ^ 2) (hu₀ : 0 ≤ u) :
    P.real {ω | Real.sqrt ((#s : ℝ) * σ ^ 2) + u ≤ ‖∑ i ∈ s, X i ω‖} ≤
      Real.exp (-(u ^ 2) / (2 * ((#s : ℝ) * σ ^ 2 + μ * u / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hμ₀ : 0 ≤ μ := nonneg_of_ae_norm_le_of_mul_sq_pos h_bound hV
  set V : ℝ := (#s : ℝ) * σ ^ 2
  have hD_pos : 0 < V + μ * u / 3 := by positivity
  set l : ℝ := u / (V + μ * u / 3)
  have hl₀ : 0 ≤ l := div_nonneg hu₀ hD_pos.le
  have hl₁ : l * μ < 3 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hD_pos]; nlinarith
  set m : ℝ := ∫ ω', ‖∑ i ∈ s, X i ω'‖ ∂P
  set Y : Ω → ℝ := fun ω ↦ ‖∑ i ∈ s, X i ω‖ - m
  have hm_le : m ≤ Real.sqrt V :=
    iIndepFun.integral_norm_sum_le_sqrt h_indep h_meas h_mean h_bound h_sq
  have h_exp_int : Integrable (fun ω ↦ Real.exp (l * Y ω)) P :=
    integrable_exp_mul_comp_of_norm_le_const
      ((s.aemeasurable_sum fun i _ ↦ h_meas i).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ Finset.sum_apply ω s X))
      (ae_norm_sum_le h_bound) (F := fun x ↦ ‖x‖ - m)
      (fun x y ↦ by simpa using abs_norm_sub_norm_le x y) l
  have h_mgf : mgf Y P l ≤ Real.exp (V * l ^ 2 / (2 * (1 - l * μ / 3))) := by
    have h_eq : (#s : ℝ) * l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)) =
        V * l ^ 2 / (2 * (1 - l * μ / 3)) := by dsimp [V]; ring
    simpa [mgf, Y, m, h_eq] using
      iIndepFun.mgf_norm_sum_sub_integral_le h_indep h_meas h_mean h_bound h_sq hl₀ hl₁
  calc
    P.real {ω | Real.sqrt V + u ≤ ‖∑ i ∈ s, X i ω‖} ≤ P.real {ω | u ≤ Y ω} :=
      measureReal_mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, Y] at hω ⊢; linarith
    _ ≤ Real.exp (-l * u) * mgf Y P l := measure_ge_le_exp_mul_mgf u hl₀ h_exp_int
    _ ≤ Real.exp (-l * u) * Real.exp (V * l ^ 2 / (2 * (1 - l * μ / 3))) :=
      mul_le_mul_of_nonneg_left h_mgf (Real.exp_pos _).le
    _ = Real.exp (-(u ^ 2) / (2 * (V + μ * u / 3))) := by
      rw [← Real.exp_add]; congr 1
      have h1 : 1 - l * μ / 3 = V / (V + μ * u / 3) := by dsimp [l]; field_simp; ring
      rw [h1]; dsimp [l]; field_simp; ring

/-- **Pinelis–Gross vector Bernstein inequality for sums.** For mutually independent zero-mean
random vectors `X i` in a separable real Hilbert space with `‖X i ω‖ ≤ μ` a.s. and
`∫ ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2` for `i ∈ s`, if `V = (#s : ℝ) * σ ^ 2 > 0`, `0 ≤ u`, and
`u * μ ≤ 2 * V`, then
`P.real {ω | √V + u ≤ ‖∑ i ∈ s, X i ω‖} ≤ exp (-u ^ 2 / (4 * V))`. -/
theorem iIndepFun.measureReal_norm_sum_ge_sqrt_add_le {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {μ σ u : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ)
    (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hV : 0 < (#s : ℝ) * σ ^ 2) (hu₀ : 0 ≤ u) (hu₁ : u * μ ≤ 2 * ((#s : ℝ) * σ ^ 2)) :
    P.real {ω | Real.sqrt ((#s : ℝ) * σ ^ 2) + u ≤ ‖∑ i ∈ s, X i ω‖} ≤
      Real.exp (-(u ^ 2) / (4 * ((#s : ℝ) * σ ^ 2))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hμ₀ : 0 ≤ μ := nonneg_of_ae_norm_le_of_mul_sq_pos h_bound hV
  set V : ℝ := (#s : ℝ) * σ ^ 2
  refine (iIndepFun.measureReal_norm_sum_ge_sqrt_add_le_bernstein h_indep h_meas h_mean h_bound h_sq
    hV hu₀).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by nlinarith)

/-- **Pinelis–Gross vector Bernstein inequality for finite-set averages.** For mutually
independent zero-mean random vectors `X i` in a separable real Hilbert space with `‖X i ω‖ ≤ μ`
a.s. and `∫ ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2` for `i ∈ s` (`s.Nonempty`), any `t ∈ (0, σ ^ 2 / μ]` satisfies
`P.real {ω | t ≤ ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖} ≤ exp (-t ^ 2 * (#s) / (8 * σ ^ 2) + 1 / 4)`. -/
theorem iIndepFun.measureReal_norm_finset_average_ge_le {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (hs : s.Nonempty) {μ σ t : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ)
    (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (ht₀ : 0 < t) (ht₁ : t ≤ σ ^ 2 / μ) :
    P.real {ω | t ≤ ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖} ≤
      Real.exp (-(t ^ 2 * (#s : ℝ)) / (8 * σ ^ 2) + 1 / 4) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨ω₀, hω₀⟩ := (h_bound i₀ hi₀).exists
  have h_div_pos : 0 < σ ^ 2 / μ := ht₀.trans_le ht₁
  have hμ_pos : 0 < μ :=
    ((norm_nonneg _).trans hω₀).lt_of_ne' (by rintro rfl; simp at h_div_pos)
  have hσ_pos : 0 < σ ^ 2 := (div_pos_iff_of_pos_right hμ_pos).mp h_div_pos
  set b : ℝ := (#s : ℝ)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
  set V : ℝ := b * σ ^ 2
  have hV_pos : 0 < V := mul_pos hb_pos hσ_pos
  rcases le_or_gt (b * t) (Real.sqrt V) with h_small | h_large
  · exact measureReal_le_exp_of_mul_le_sqrt hb_pos hσ_pos ht₀ h_small _
  · set u : ℝ := b * t - Real.sqrt V
    have hu₁ : u * μ ≤ 2 * V := by
      have h_btμ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hμ_pos).mp ht₁) hb_pos.le
      linarith [show u * μ = b * (t * μ) - Real.sqrt V * μ by ring,
        show 0 ≤ Real.sqrt V * μ by positivity]
    have h_set_eq : {ω | t ≤ ‖b⁻¹ • ∑ i ∈ s, X i ω‖} =
        {ω | Real.sqrt V + u ≤ ‖∑ i ∈ s, X i ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
        le_inv_mul_iff₀ hb_pos, u]
      constructor <;> intro h <;> linarith
    rw [h_set_eq]
    refine (iIndepFun.measureReal_norm_sum_ge_sqrt_add_le h_indep h_meas h_mean h_bound h_sq
      hV_pos (sub_nonneg.mpr h_large.le) hu₁).trans
      (Real.exp_le_exp.mpr ((neg_sq_sub_sqrt_div_four_le hV_pos).trans_eq ?_))
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have hσ_ne : σ ^ 2 ≠ 0 := hσ_pos.ne'
    dsimp [V]; field_simp

/-- For `B > 0` mutually independent zero-mean random vectors `X i` in a separable real Hilbert
space with `‖X i ω‖ ≤ μ` a.s. and `∫ ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2`, any `t ∈ (0, σ ^ 2 / μ)`
satisfies
`P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • ∑ i : Fin B, X i ω‖} ≤ exp (-t ^ 2 * B / (8 * σ ^ 2) + 1 / 4)`. -/
theorem iIndepFun.measureReal_norm_average_ge_le {B : ℕ} (hB : 0 < B) {X : Fin B → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {μ σ t : ℝ}
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ)
    (h_sq : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (ht₀ : 0 < t) (ht₁ : t < σ ^ 2 / μ) :
    P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • ∑ i : Fin B, X i ω‖} ≤
      Real.exp (-(t ^ 2 * (B : ℝ)) / (8 * σ ^ 2) + 1 / 4) := by
  have : Nonempty (Fin B) := Fin.pos_iff_nonempty.mp hB
  simpa using iIndepFun.measureReal_norm_finset_average_ge_le h_indep h_meas
    Finset.univ_nonempty (fun i _ ↦ h_mean i) (fun i _ ↦ h_bound i)
    (fun i _ ↦ h_sq i) ht₀ ht₁.le

/-- `ℝ≥0∞`-measure form of `PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_ge_le`:
for `B > 0` mutually independent zero-mean random vectors `X i` in a separable real Hilbert space
with `‖X i ω‖ ≤ μ` a.s. and `∫ ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2`, any `t ∈ (0, σ ^ 2 / μ)` satisfies
`P {ω | t ≤ ‖(B : ℝ)⁻¹ • ∑ i, X i ω‖} ≤ ENNReal.ofReal (exp (-t ^ 2 * B / (8 * σ ^ 2) + 1 / 4))`.
-/
theorem iIndepFun.measure_norm_average_ge_le {B : ℕ} (hB : 0 < B) {X : Fin B → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {μ σ t : ℝ}
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ)
    (h_sq : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (ht₀ : 0 < t) (ht₁ : t < σ ^ 2 / μ) :
    P {ω | t ≤ ‖(B : ℝ)⁻¹ • ∑ i : Fin B, X i ω‖} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2 * (B : ℝ)) / (8 * σ ^ 2) + 1 / 4)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal
    (iIndepFun.measureReal_norm_average_ge_le hB h_indep h_meas h_mean h_bound h_sq ht₀ ht₁)

end VectorBernsteinInequality

/-! ### 4. Single-sample and two-sample empirical average concentration in Hilbert spaces -/

section TwoSampleHelpers

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E]

private lemma ball_diff_bounds [IsProbabilityMeasure P] {w w' : Ω → E}
    (hw : AEMeasurable w P) (hw' : AEMeasurable w' P)
    (h_mean : ∫ ω, w ω ∂P = ∫ ω, w' ω ∂P) {R : ℝ} (hR : 0 ≤ R)
    (hw_bound : ∀ᵐ ω ∂P, ‖w ω‖ ≤ R) (hw'_bound : ∀ᵐ ω ∂P, ‖w' ω‖ ≤ R) :
    (∫ ω, (w ω - w' ω) ∂P = 0) ∧ (∀ᵐ ω ∂P, ‖w ω - w' ω‖ ≤ 2 * R) ∧
      (∫ ω, ‖w ω - w' ω‖ ^ 2 ∂P ≤ (2 * R) ^ 2) := by
  have h_diff_bound : ∀ᵐ ω ∂P, ‖w ω - w' ω‖ ≤ 2 * R := by
    filter_upwards [hw_bound, hw'_bound] with ω h1 h2
    linarith [norm_sub_le (w ω) (w' ω)]
  refine ⟨?_, h_diff_bound, ?_⟩
  · rw [integral_sub (Integrable.of_bound hw.aestronglyMeasurable R hw_bound)
      (Integrable.of_bound hw'.aestronglyMeasurable R hw'_bound), h_mean, sub_self]
  · refine (integral_mono_ae (integrable_norm_sq_of_norm_le_const
      (hw.sub hw').aestronglyMeasurable h_diff_bound) (integrable_const ((2 * R) ^ 2)) ?_).trans
      (by simp [measureReal_def])
    filter_upwards [h_diff_bound] with ω hω
    exact sq_le_sq.mpr
      (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg zero_le_two hR)]; exact hω)

private lemma ball_centered_bounds [IsProbabilityMeasure P] [CompleteSpace E] {w : Ω → E}
    (hw : AEMeasurable w P) {R : ℝ} (hR : 0 ≤ R) (hw_bound : ∀ᵐ ω ∂P, ‖w ω‖ ≤ R) :
    (∫ ω, (w ω - ∫ ω', w ω' ∂P) ∂P = 0) ∧ (∀ᵐ ω ∂P, ‖w ω - ∫ ω', w ω' ∂P‖ ≤ 2 * R) ∧
      (∫ ω, ‖w ω - ∫ ω', w ω' ∂P‖ ^ 2 ∂P ≤ (2 * R) ^ 2) := by
  have hnorm : ‖∫ ω, w ω ∂P‖ ≤ R :=
    (norm_integral_le_integral_norm w).trans ((integral_mono_ae
      (Integrable.of_bound hw.aestronglyMeasurable R hw_bound).norm
      (integrable_const R) hw_bound).trans (by simp [measureReal_def]))
  exact ball_diff_bounds hw aemeasurable_const (by simp [measureReal_def]) hR hw_bound
    (Eventually.of_forall fun _ ↦ hnorm)

private lemma exp_neg_mul_div_thirty_two_mul_sq_add_quarter_le {R t b δ : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hδ : 0 < δ)
    (hb : (32 * R ^ 2 / t ^ 2) * Real.log (2 / δ) ≤ b) :
    Real.exp (-(t ^ 2 * b) / (32 * R ^ 2) + 1 / 4) ≤ δ := by
  have h_log : Real.log (2 / δ) ≤ t ^ 2 * b / (32 * R ^ 2) := by
    have h_mul := mul_le_mul_of_nonneg_left hb (sq_pos_of_pos ht).le
    have h_eq : t ^ 2 * ((32 * R ^ 2 / t ^ 2) * Real.log (2 / δ)) =
        32 * R ^ 2 * Real.log (2 / δ) := by field_simp
    rw [h_eq] at h_mul
    exact (le_div_iff₀' (by positivity)).mpr h_mul
  have h_exp1 : Real.exp (-(t ^ 2 * b) / (32 * R ^ 2)) ≤ δ / 2 := by
    rw [← Real.exp_log (div_pos hδ (by positivity))]
    exact Real.exp_le_exp.mpr (by rw [neg_div, show Real.log (δ / 2) = -Real.log (2 / δ) by
      rw [← Real.log_inv, inv_div]]; linarith)
  have h_exp_quarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    linarith [exp_le_one_add_add_sq_div_of_le (x := (1 / 4 : ℝ)) (c := (1 / 4 : ℝ))
      le_rfl (by norm_num)]
  calc
    Real.exp (-(t ^ 2 * b) / (32 * R ^ 2) + 1 / 4) =
        Real.exp (-(t ^ 2 * b) / (32 * R ^ 2)) * Real.exp (1 / 4) := Real.exp_add _ _
    _ ≤ (δ / 2) * 2 :=
        mul_le_mul h_exp1 h_exp_quarter (Real.exp_pos _).le (div_pos hδ (by positivity)).le
    _ = δ := by ring

private lemma two_mul_exp_neg_mul_div_one_twenty_eight_mul_sq_add_quarter_le {R t b δ : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hδ : 0 < δ)
    (hb : (128 * R ^ 2 / t ^ 2) * Real.log (4 / δ) ≤ b) :
    2 * Real.exp (-(t ^ 2 * b) / (128 * R ^ 2) + 1 / 4) ≤ δ := by
  have hb2 : (32 * R ^ 2 / (t / 2) ^ 2) * Real.log (2 / (δ / 2)) ≤ b := by
    rwa [show 32 * R ^ 2 / (t / 2) ^ 2 = 128 * R ^ 2 / t ^ 2 by ring,
      show 2 / (δ / 2) = 4 / δ by ring]
  have h_step := exp_neg_mul_div_thirty_two_mul_sq_add_quarter_le hR (t := t / 2) (δ := δ / 2)
    (by linarith) (by linarith) hb2
  rw [show -((t / 2) ^ 2 * b) / (32 * R ^ 2) + 1 / 4 =
      -(t ^ 2 * b) / (128 * R ^ 2) + 1 / 4 by ring] at h_step
  linarith

end TwoSampleHelpers

section TwoSampleConcentration

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- For `B > 0` mutually independent random vectors `w i` in a separable real Hilbert space with
`‖w i ω‖ ≤ R` a.s. (`0 < R`) and `t ∈ (0, 2 * R)`,
`P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • ∑ i, (w i ω - ∫ w i ∂P)‖} ≤ exp (-t ^ 2 * B / (32 * R ^ 2) + 1 / 4)`.
-/
theorem iIndepFun.measureReal_norm_average_sub_integral_ge_le
    {B : ℕ} (hB : 0 < B) {w : Fin B → Ω → E} (h_indep : iIndepFun w P)
    (h_meas : ∀ i, AEMeasurable (w i) P) {R t : ℝ} (hR : 0 < R)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ R)
    (ht₀ : 0 < t) (ht₁ : t < 2 * R) :
    P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • ∑ i : Fin B, (w i ω - ∫ ω', w i ω' ∂P)‖} ≤
      Real.exp (-(t ^ 2 * (B : ℝ)) / (32 * R ^ 2) + 1 / 4) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_lt : t < (2 * R) ^ 2 / (2 * R) := by
    rw [sq, mul_div_cancel_right₀ _ (by positivity)]; exact ht₁
  have h_bern := iIndepFun.measureReal_norm_average_ge_le hB
    (h_indep.comp (fun i x ↦ x - ∫ ω', w i ω' ∂P) (fun _ ↦ measurable_id.sub measurable_const))
    (fun i ↦ (h_meas i).sub aemeasurable_const) (μ := 2 * R) (σ := 2 * R)
    (fun i ↦ (ball_centered_bounds (h_meas i) hR.le (h_bound i)).1)
    (fun i ↦ (ball_centered_bounds (h_meas i) hR.le (h_bound i)).2.1)
    (fun i ↦ (ball_centered_bounds (h_meas i) hR.le (h_bound i)).2.2) ht₀ h_lt
  rwa [show (8 : ℝ) * (2 * R) ^ 2 = 32 * R ^ 2 by ring] at h_bern

/-- For `B > 0` mutually independent random vectors `w i` in a separable real Hilbert space with
common mean `∫ ω, w i ω ∂P = m` and `‖w i ω‖ ≤ R` a.s. (`0 < R`), any `t ∈ (0, 2 * R)` satisfies
`P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ i, w i ω) - m‖} ≤ exp (-t ^ 2 * B / (32 * R ^ 2) + 1 / 4)`. -/
theorem iIndepFun.measureReal_norm_average_sub_mean_ge_le
    {B : ℕ} (hB : 0 < B) {w : Fin B → Ω → E} (h_indep : iIndepFun w P)
    (h_meas : ∀ i, AEMeasurable (w i) P) {m : E} (h_mean : ∀ i, ∫ ω, w i ω ∂P = m)
    {R t : ℝ} (hR : 0 < R) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ R)
    (ht₀ : 0 < t) (ht₁ : t < 2 * R) :
    P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ i : Fin B, w i ω) - m‖} ≤
      Real.exp (-(t ^ 2 * (B : ℝ)) / (32 * R ^ 2) + 1 / 4) := by
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have h_eq (ω : Ω) : (B : ℝ)⁻¹ • (∑ i : Fin B, w i ω) - m =
      (B : ℝ)⁻¹ • ∑ i : Fin B, (w i ω - ∫ ω', w i ω' ∂P) := by
    simp_rw [h_mean, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hB_ne, one_smul]
  simp_rw [h_eq]
  exact iIndepFun.measureReal_norm_average_sub_integral_ge_le hB h_indep h_meas hR h_bound ht₀ ht₁

/-- `ℝ≥0∞`-measure form of
`PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_ge_le`: for `B > 0`
mutually independent random vectors `w i` with common mean `m`, `‖w i ω‖ ≤ R` a.s. (`0 < R`),
and `t ∈ (0, 2 * R)`,
`P {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ i, w i ω) - m‖}`
`≤ ENNReal.ofReal (exp (-t ^ 2 * B / (32 * R ^ 2) + 1 / 4))`. -/
theorem iIndepFun.measure_norm_average_sub_mean_ge_le
    {B : ℕ} (hB : 0 < B) {w : Fin B → Ω → E} (h_indep : iIndepFun w P)
    (h_meas : ∀ i, AEMeasurable (w i) P) {m : E} (h_mean : ∀ i, ∫ ω, w i ω ∂P = m)
    {R t : ℝ} (hR : 0 < R) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ R)
    (ht₀ : 0 < t) (ht₁ : t < 2 * R) :
    P {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ i : Fin B, w i ω) - m‖} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2 * (B : ℝ)) / (32 * R ^ 2) + 1 / 4)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal
    (iIndepFun.measureReal_norm_average_sub_mean_ge_le hB h_indep h_meas h_mean hR h_bound ht₀ ht₁)

/-- **Two-sample empirical average concentration (independent differences).** For two batches
`w, w'` of `B > 0` random vectors in a separable real Hilbert space with `‖w i ω‖ ≤ R` and
`‖w' i ω‖ ≤ R` a.s. (`0 < R`), equal coordinatewise expectations, and mutually independent
differences `w i - w' i`, any `t ∈ (0, 2 * R)` satisfies
`P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • ∑ i, w i ω - (B : ℝ)⁻¹ • ∑ i, w' i ω‖}`
`≤ exp (-t ^ 2 * B / (32 * R ^ 2) + 1 / 4)`. -/
theorem iIndepFun.measureReal_norm_average_sub_average_ge_le_exp
    {B : ℕ} (hB : 0 < B) {w w' : Fin B → Ω → E}
    (h_indep : iIndepFun (fun i ω ↦ w i ω - w' i ω) P)
    (hw_meas : ∀ i, AEMeasurable (w i) P) (hw'_meas : ∀ i, AEMeasurable (w' i) P)
    (h_mean : ∀ i, ∫ ω, w i ω ∂P = ∫ ω, w' i ω ∂P) {R t : ℝ} (hR : 0 < R)
    (hw_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ R)
    (hw'_bound : ∀ i, ∀ᵐ ω ∂P, ‖w' i ω‖ ≤ R)
    (ht₀ : 0 < t) (ht₁ : t < 2 * R) :
    P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ i : Fin B, w i ω) -
        (B : ℝ)⁻¹ • ∑ i : Fin B, w' i ω‖} ≤
      Real.exp (-(t ^ 2 * (B : ℝ)) / (32 * R ^ 2) + 1 / 4) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_lt : t < (2 * R) ^ 2 / (2 * R) := by
    rw [sq, mul_div_cancel_right₀ _ (by positivity)]; exact ht₁
  have h_bern := iIndepFun.measureReal_norm_average_ge_le hB h_indep
    (fun i ↦ (hw_meas i).sub (hw'_meas i)) (μ := 2 * R) (σ := 2 * R)
    (fun i ↦ (ball_diff_bounds (hw_meas i) (hw'_meas i) (h_mean i) hR.le
      (hw_bound i) (hw'_bound i)).1)
    (fun i ↦ (ball_diff_bounds (hw_meas i) (hw'_meas i) (h_mean i) hR.le
      (hw_bound i) (hw'_bound i)).2.1)
    (fun i ↦ (ball_diff_bounds (hw_meas i) (hw'_meas i) (h_mean i) hR.le
      (hw_bound i) (hw'_bound i)).2.2) ht₀ h_lt
  simp_rw [show ∀ ω, (B : ℝ)⁻¹ • (∑ i : Fin B, w i ω) - (B : ℝ)⁻¹ • ∑ i : Fin B, w' i ω =
      (B : ℝ)⁻¹ • ∑ i : Fin B, (w i ω - w' i ω) from fun _ ↦ by
    rw [← smul_sub, Finset.sum_sub_distrib]]
  rwa [show (8 : ℝ) * (2 * R) ^ 2 = 32 * R ^ 2 by ring] at h_bern

/-- **Two-sample empirical average concentration (independent pairs).** For `B > 0` mutually
independent pairs `(w i, w' i)` of random vectors in a separable real Hilbert space with
`‖w i ω‖ ≤ R` and `‖w' i ω‖ ≤ R` a.s. (`0 < R`) and equal coordinatewise expectations, any
`t ∈ (0, 2 * R)` satisfies the same `exp (-t ^ 2 * B / (32 * R ^ 2) + 1 / 4)` deviation bound on
the difference of empirical averages. -/
theorem iIndepFun.measureReal_norm_average_sub_average_ge_le_exp_of_prod
    {B : ℕ} (hB : 0 < B) {w w' : Fin B → Ω → E}
    (h_indep : iIndepFun (fun i ω ↦ (w i ω, w' i ω)) P)
    (hw_meas : ∀ i, AEMeasurable (w i) P) (hw'_meas : ∀ i, AEMeasurable (w' i) P)
    (h_mean : ∀ i, ∫ ω, w i ω ∂P = ∫ ω, w' i ω ∂P) {R t : ℝ} (hR : 0 < R)
    (hw_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ R)
    (hw'_bound : ∀ i, ∀ᵐ ω ∂P, ‖w' i ω‖ ≤ R)
    (ht₀ : 0 < t) (ht₁ : t < 2 * R) :
    P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ i : Fin B, w i ω) -
        (B : ℝ)⁻¹ • ∑ i : Fin B, w' i ω‖} ≤
      Real.exp (-(t ^ 2 * (B : ℝ)) / (32 * R ^ 2) + 1 / 4) :=
  iIndepFun.measureReal_norm_average_sub_average_ge_le_exp hB
    (h_indep.comp (fun _ p ↦ p.1 - p.2) (fun _ ↦ measurable_fst.sub measurable_snd))
    hw_meas hw'_meas h_mean hR hw_bound hw'_bound ht₀ ht₁

/-- **Two-sample empirical average concentration (separate batch independence).** For two
internally independent batches `w, w'` of `B > 0` random vectors in a separable real Hilbert space
with common mean `m` and `‖w i ω‖ ≤ R`, `‖w' i ω‖ ≤ R` a.s. (`0 < R`), any `t ∈ (0, 4 * R)`
satisfies the union-bound tail estimate `2 * exp (-t ^ 2 * B / (128 * R ^ 2) + 1 / 4)`. -/
theorem iIndepFun.measureReal_norm_average_sub_average_ge_le_two_mul_exp
    {B : ℕ} (hB : 0 < B) {w w' : Fin B → Ω → E} (hw_indep : iIndepFun w P)
    (hw'_indep : iIndepFun w' P) (hw_meas : ∀ i, AEMeasurable (w i) P)
    (hw'_meas : ∀ i, AEMeasurable (w' i) P) {m : E} (hw_mean : ∀ i, ∫ ω, w i ω ∂P = m)
    (hw'_mean : ∀ i, ∫ ω, w' i ω ∂P = m) {R t : ℝ} (hR : 0 < R)
    (hw_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ R)
    (hw'_bound : ∀ i, ∀ᵐ ω ∂P, ‖w' i ω‖ ≤ R)
    (ht₀ : 0 < t) (ht₁ : t < 4 * R) :
    P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ i : Fin B, w i ω) -
        (B : ℝ)⁻¹ • ∑ i : Fin B, w' i ω‖} ≤
      2 * Real.exp (-(t ^ 2 * (B : ℝ)) / (128 * R ^ 2) + 1 / 4) := by
  have : IsProbabilityMeasure P := hw_indep.isProbabilityMeasure
  set z : Ω → E := fun ω ↦ (B : ℝ)⁻¹ • ∑ i : Fin B, w i ω
  set z' : Ω → E := fun ω ↦ (B : ℝ)⁻¹ • ∑ i : Fin B, w' i ω
  have h_sub : {ω | t ≤ ‖z ω - z' ω‖} ⊆
      {ω | t / 2 ≤ ‖z ω - m‖} ∪ {ω | t / 2 ≤ ‖z' ω - m‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! h_lt
    have h_tri : ‖z ω - z' ω‖ ≤ ‖z ω - m‖ + ‖z' ω - m‖ := by
      simpa [norm_sub_rev (z' ω) m] using norm_sub_le_norm_sub_add_norm_sub (z ω) m (z' ω)
    linarith
  have h1 := iIndepFun.measureReal_norm_average_sub_mean_ge_le hB hw_indep hw_meas hw_mean
    hR hw_bound (t := t / 2) (by linarith) (by linarith)
  have h2 := iIndepFun.measureReal_norm_average_sub_mean_ge_le hB hw'_indep hw'_meas hw'_mean
    hR hw'_bound (t := t / 2) (by linarith) (by linarith)
  have h_eq : -((t / 2) ^ 2 * (B : ℝ)) / (32 * R ^ 2) + 1 / 4 =
      -(t ^ 2 * (B : ℝ)) / (128 * R ^ 2) + 1 / 4 := by ring
  rw [h_eq] at h1 h2
  exact (measureReal_mono h_sub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Explicit sample-complexity single-sample bound at arbitrary failure probability `δ > 0`: if
`0 < B`, `0 < R`, `t ∈ (0, 2 * R)`, `δ > 0`, and `(32 * R ^ 2 / t ^ 2) * log (2 / δ) ≤ B`, then
the empirical average of `B` mutually independent `R`-bounded random vectors deviates from its
common mean `m` by at least `t` with probability at most `δ`. -/
theorem iIndepFun.measureReal_norm_average_sub_mean_ge_le_of_log
    {B : ℕ} (hB_pos : 0 < B) {w : Fin B → Ω → E} (h_indep : iIndepFun w P)
    (h_meas : ∀ i, AEMeasurable (w i) P) {m : E} (h_mean : ∀ i, ∫ ω, w i ω ∂P = m)
    {R t δ : ℝ} (hR : 0 < R) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ R)
    (ht₀ : 0 < t) (ht₁ : t < 2 * R) (hδ : 0 < δ)
    (hB : (32 * R ^ 2 / t ^ 2) * Real.log (2 / δ) ≤ (B : ℝ)) :
    P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ i : Fin B, w i ω) - m‖} ≤ δ :=
  (iIndepFun.measureReal_norm_average_sub_mean_ge_le hB_pos h_indep h_meas h_mean hR h_bound ht₀
    ht₁).trans (exp_neg_mul_div_thirty_two_mul_sq_add_quarter_le hR ht₀ hδ hB)

/-- Explicit sample-complexity two-sample bound at arbitrary failure probability `δ > 0` under
independent differences: if `0 < B`, `0 < R`, `t ∈ (0, 2 * R)`, `δ > 0`, and
`(32 * R ^ 2 / t ^ 2) * log (2 / δ) ≤ B`, then the two-sample empirical average of `R`-bounded
random vectors deviates by at least `t` with probability at most `δ`. -/
theorem iIndepFun.measureReal_norm_average_sub_average_ge_le_of_log
    {B : ℕ} (hB_pos : 0 < B) {w w' : Fin B → Ω → E}
    (h_indep : iIndepFun (fun i ω ↦ w i ω - w' i ω) P)
    (hw_meas : ∀ i, AEMeasurable (w i) P) (hw'_meas : ∀ i, AEMeasurable (w' i) P)
    (h_mean : ∀ i, ∫ ω, w i ω ∂P = ∫ ω, w' i ω ∂P) {R t δ : ℝ} (hR : 0 < R)
    (hw_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ R)
    (hw'_bound : ∀ i, ∀ᵐ ω ∂P, ‖w' i ω‖ ≤ R)
    (ht₀ : 0 < t) (ht₁ : t < 2 * R) (hδ : 0 < δ)
    (hB : (32 * R ^ 2 / t ^ 2) * Real.log (2 / δ) ≤ (B : ℝ)) :
    P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ i : Fin B, w i ω) -
        (B : ℝ)⁻¹ • ∑ i : Fin B, w' i ω‖} ≤ δ :=
  (iIndepFun.measureReal_norm_average_sub_average_ge_le_exp hB_pos h_indep hw_meas hw'_meas h_mean
    hR hw_bound hw'_bound ht₀ ht₁).trans
    (exp_neg_mul_div_thirty_two_mul_sq_add_quarter_le hR ht₀ hδ hB)

/-- Explicit sample-complexity two-sample bound at arbitrary failure probability `δ > 0` under
independent pairs: if `0 < B`, `0 < R`, `t ∈ (0, 2 * R)`, `δ > 0`, and
`(32 * R ^ 2 / t ^ 2) * log (2 / δ) ≤ B`, then the two-sample empirical average of `R`-bounded
random vectors deviates by at least `t` with probability at most `δ`. -/
theorem iIndepFun.measureReal_norm_average_sub_average_ge_le_of_prod_of_log
    {B : ℕ} (hB_pos : 0 < B) {w w' : Fin B → Ω → E}
    (h_indep : iIndepFun (fun i ω ↦ (w i ω, w' i ω)) P)
    (hw_meas : ∀ i, AEMeasurable (w i) P) (hw'_meas : ∀ i, AEMeasurable (w' i) P)
    (h_mean : ∀ i, ∫ ω, w i ω ∂P = ∫ ω, w' i ω ∂P) {R t δ : ℝ} (hR : 0 < R)
    (hw_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ R)
    (hw'_bound : ∀ i, ∀ᵐ ω ∂P, ‖w' i ω‖ ≤ R)
    (ht₀ : 0 < t) (ht₁ : t < 2 * R) (hδ : 0 < δ)
    (hB : (32 * R ^ 2 / t ^ 2) * Real.log (2 / δ) ≤ (B : ℝ)) :
    P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ i : Fin B, w i ω) -
        (B : ℝ)⁻¹ • ∑ i : Fin B, w' i ω‖} ≤ δ :=
  (iIndepFun.measureReal_norm_average_sub_average_ge_le_exp_of_prod hB_pos h_indep hw_meas hw'_meas
    h_mean hR hw_bound hw'_bound ht₀ ht₁).trans
    (exp_neg_mul_div_thirty_two_mul_sq_add_quarter_le hR ht₀ hδ hB)

/-- Explicit sample-complexity two-sample bound at arbitrary failure probability `δ > 0` under
separate internal batch independence: if `0 < B`, `0 < R`, `t ∈ (0, 4 * R)`, `δ > 0`, and
`(128 * R ^ 2 / t ^ 2) * log (4 / δ) ≤ B`, then the two-sample empirical average of `R`-bounded
random vectors deviates by at least `t` with probability at most `δ`. -/
theorem iIndepFun.measureReal_norm_average_sub_average_ge_le_of_indep_of_log
    {B : ℕ} (hB_pos : 0 < B) {w w' : Fin B → Ω → E} (hw_indep : iIndepFun w P)
    (hw'_indep : iIndepFun w' P) (hw_meas : ∀ i, AEMeasurable (w i) P)
    (hw'_meas : ∀ i, AEMeasurable (w' i) P) {m : E} (hw_mean : ∀ i, ∫ ω, w i ω ∂P = m)
    (hw'_mean : ∀ i, ∫ ω, w' i ω ∂P = m) {R t δ : ℝ} (hR : 0 < R)
    (hw_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ R)
    (hw'_bound : ∀ i, ∀ᵐ ω ∂P, ‖w' i ω‖ ≤ R)
    (ht₀ : 0 < t) (ht₁ : t < 4 * R) (hδ : 0 < δ)
    (hB : (128 * R ^ 2 / t ^ 2) * Real.log (4 / δ) ≤ (B : ℝ)) :
    P.real {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ i : Fin B, w i ω) -
        (B : ℝ)⁻¹ • ∑ i : Fin B, w' i ω‖} ≤ δ :=
  (iIndepFun.measureReal_norm_average_sub_average_ge_le_two_mul_exp hB_pos hw_indep hw'_indep
    hw_meas hw'_meas hw_mean hw'_mean hR hw_bound hw'_bound ht₀ ht₁).trans
    (two_mul_exp_neg_mul_div_one_twenty_eight_mul_sq_add_quarter_le hR ht₀ hδ hB)

end TwoSampleConcentration

end PaperLib.ProbabilityTheory
