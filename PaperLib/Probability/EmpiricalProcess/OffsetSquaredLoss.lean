module

public import PaperLib.Probability.EmpiricalProcess.EmpiricalLpCovering
public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Offset Squared-Loss Excess-Risk Concentration

This module develops the offset squared-loss excess functional
$\ell_{m, g}(x, y) = (g(x) - y)^2 - (m(x) - y)^2$ relative to a regression function
$m(x) = \mathbb{E}[Y \mid X = x]$, its $L^2$ excess-risk identity, its Bernstein self-bounding
second-moment inequality $\mathrm{Var}_P(\ell_{m, g}) \le 16 B^2 R_{P, m}(g)$, empirical $L_1$
Lipschitz stability, the Györfi–Kohler–Krzyżak–Walk localization concentration inequality
(Pollard 1984; Lee, Bartlett, and Williamson 1996; Györfi, Kohler, Krzyżak, and Walk 2002,
Theorem 11.4), and the integrated tail expectation bound for nonnegative excess-risk random
variables, together with non-vacuity and Bernstein variance witnesses under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.offsetExcessLoss`, `ProbabilityTheory.offsetPopExcessRisk`,
  `ProbabilityTheory.offsetEmpExcessRisk` — pointwise offset excess loss, population excess risk
  $R_{P, m}(g)$, and empirical excess risk $\hat{R}_{z, m}(g)$.
* `ProbabilityTheory.offsetPopExcessRisk_eq_integral_sq`,
  `ProbabilityTheory.variance_offsetExcessLoss_le`,
  `ProbabilityTheory.abs_offsetEmpExcessRisk_sub_le` — $L^2$ identity, Bernstein self-bounding
  variance, and empirical $L_1$ Lipschitz stability.
* `ProbabilityTheory.measureReal_exists_abs_offsetExcessRisk_sub_gt_le`,
  `ProbabilityTheory.measureReal_exists_offsetPop_sub_two_emp_gt_le`,
  `ProbabilityTheory.measureReal_exists_offsetEmp_sub_two_pop_gt_le` — two-sided and one-sided
  localized offset squared-loss concentration bounds.
* `ProbabilityTheory.integral_le_of_offsetExcessRisk_tail` — integrated tail expectation bound.
* `ProbabilityTheory.exists_offsetSquaredLoss_linear_witness`,
  `ProbabilityTheory.exists_offsetSquaredLoss_rademacher_variance_witness` — non-vacuity and
  Bernstein variance witnesses.

## References

* Michael Kohler, Adam Krzyżak, *Analysis of the Rate of Convergence of an Over-Parametrized
  Deep Neural Network Estimate Learned by Gradient Descent*, arXiv:2210.01443 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Offset Squared-Loss Excess Functional, Population Risk, and Empirical Risk -/

section Definitions

variable {α : Type*}

/-- Pointwise offset squared-loss excess functional
$\ell_{m, g}(x, y) = (g(x) - y)^2 - (m(x) - y)^2$. -/
def offsetExcessLoss (m g : α → ℝ) (z : α × ℝ) : ℝ :=
  (g z.1 - z.2) ^ 2 - (m z.1 - z.2) ^ 2

/-- Definitional expansion of `offsetExcessLoss`. -/
theorem offsetExcessLoss_def (m g : α → ℝ) :
    offsetExcessLoss m g = fun z ↦ (g z.1 - z.2) ^ 2 - (m z.1 - z.2) ^ 2 := by
  ext z; unfold offsetExcessLoss; rfl

/-- Pointwise evaluation of `offsetExcessLoss`. -/
@[simp, grind =] theorem offsetExcessLoss_apply (m g : α → ℝ) (z : α × ℝ) :
    offsetExcessLoss m g z = (g z.1 - z.2) ^ 2 - (m z.1 - z.2) ^ 2 := by
  unfold offsetExcessLoss; rfl

/-- Self-offset excess loss vanishes identically: $\ell_{m, m}(x, y) = 0$. -/
@[grind =] theorem offsetExcessLoss_self (m : α → ℝ) (z : α × ℝ) :
    offsetExcessLoss m m z = 0 := by simp [offsetExcessLoss_apply]

/-- Difference-of-squares factorization
$\ell_{m, g}(x, y) = (g(x) - m(x))(g(x) + m(x) - 2y)$. -/
theorem offsetExcessLoss_eq_mul (m g : α → ℝ) (z : α × ℝ) :
    offsetExcessLoss m g z = (g z.1 - m z.1) * (g z.1 + m z.1 - 2 * z.2) := by
  rw [offsetExcessLoss_apply]; ring

/-- Orthogonal decomposition
$\ell_{m, g}(x, y) = (g(x) - m(x))^2 - 2(y - m(x))(g(x) - m(x))$. -/
theorem offsetExcessLoss_eq_sq_sub (m g : α → ℝ) (z : α × ℝ) :
    offsetExcessLoss m g z = (g z.1 - m z.1) ^ 2 - 2 * (z.2 - m z.1) * (g z.1 - m z.1) := by
  rw [offsetExcessLoss_apply]; ring

/-- Difference of offset excess losses cancels the benchmark term $m$. -/
theorem offsetExcessLoss_sub_offsetExcessLoss (m g₁ g₂ : α → ℝ) (z : α × ℝ) :
    offsetExcessLoss m g₁ z - offsetExcessLoss m g₂ z =
      (g₁ z.1 - g₂ z.1) * (g₁ z.1 + g₂ z.1 - 2 * z.2) := by
  rw [offsetExcessLoss_apply, offsetExcessLoss_apply]; ring

/-- Measurability of `offsetExcessLoss m g` for measurable $m$ and $g$. -/
theorem measurable_offsetExcessLoss [MeasurableSpace α] {m g : α → ℝ}
    (hm : Measurable m) (hg : Measurable g) : Measurable (offsetExcessLoss m g) := by
  rw [offsetExcessLoss_def]
  exact (((hg.comp measurable_fst).sub measurable_snd).pow_const 2).sub
    (((hm.comp measurable_fst).sub measurable_snd).pow_const 2)

/-- Population offset excess risk
$R_{P, m}(g) = \int_{\mathcal{X} \times \mathbb{R}} \ell_{m, g}(x, y) \, dP(x, y)$. -/
noncomputable def offsetPopExcessRisk [MeasurableSpace α] (P : Measure (α × ℝ))
    (m g : α → ℝ) : ℝ :=
  ∫ z, offsetExcessLoss m g z ∂P

/-- Definitional expansion of `offsetPopExcessRisk`. -/
theorem offsetPopExcessRisk_def [MeasurableSpace α] (P : Measure (α × ℝ)) (m g : α → ℝ) :
    offsetPopExcessRisk P m g = ∫ z, offsetExcessLoss m g z ∂P := by
  unfold offsetPopExcessRisk; rfl

/-- Self-offset population excess risk vanishes: $R_{P, m}(m) = 0$. -/
@[simp, grind =] theorem offsetPopExcessRisk_self [MeasurableSpace α] (P : Measure (α × ℝ))
    (m : α → ℝ) : offsetPopExcessRisk P m m = 0 := by simp [offsetPopExcessRisk_def]

/-- Empirical offset excess risk
$\hat{R}_{z, m}(g) = \frac{1}{n} \sum_{i=0}^{n-1} \ell_{m, g}(x_i, y_i)$ ($0$ when $n = 0$). -/
noncomputable def offsetEmpExcessRisk {n : ℕ} (z : Fin n → α × ℝ) (m g : α → ℝ) : ℝ :=
  if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, offsetExcessLoss m g (z i)

/-- Definitional expansion of `offsetEmpExcessRisk`. -/
theorem offsetEmpExcessRisk_def {n : ℕ} (z : Fin n → α × ℝ) (m g : α → ℝ) :
    offsetEmpExcessRisk z m g =
      if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, offsetExcessLoss m g (z i) := by
  unfold offsetEmpExcessRisk; rfl

/-- On an empty sample ($n = 0$), `offsetEmpExcessRisk` vanishes. -/
@[simp, grind =] theorem offsetEmpExcessRisk_zero (z : Fin 0 → α × ℝ) (m g : α → ℝ) :
    offsetEmpExcessRisk z m g = 0 := by simp [offsetEmpExcessRisk_def]

/-- Self-offset empirical excess risk vanishes: $\hat{R}_{z, m}(m) = 0$. -/
@[simp, grind =] theorem offsetEmpExcessRisk_self {n : ℕ} (z : Fin n → α × ℝ) (m : α → ℝ) :
    offsetEmpExcessRisk z m m = 0 := by by_cases hn : n = 0 <;> simp [offsetEmpExcessRisk_def, hn]

/-- Explicit average formula for `offsetEmpExcessRisk` when $n \ne 0$. -/
theorem offsetEmpExcessRisk_of_ne_zero {n : ℕ} (hn : n ≠ 0) (z : Fin n → α × ℝ) (m g : α → ℝ) :
    offsetEmpExcessRisk z m g = (n : ℝ)⁻¹ * ∑ i : Fin n, offsetExcessLoss m g (z i) := by
  simp [offsetEmpExcessRisk_def, hn]

/-- Uniform average formula $\hat{R}_{z, m}(g) = n^{-1} \sum_i \ell_{m, g}(z_i)$ for all $n$. -/
theorem offsetEmpExcessRisk_eq_inv_mul_sum {n : ℕ} (z : Fin n → α × ℝ) (m g : α → ℝ) :
    offsetEmpExcessRisk z m g = (n : ℝ)⁻¹ * ∑ i : Fin n, offsetExcessLoss m g (z i) := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact offsetEmpExcessRisk_of_ne_zero hn z m g

/-- Measurability of $z \mapsto \hat{R}_{z, m}(g)$ on $(\alpha \times \mathbb{R})^n$. -/
theorem measurable_offsetEmpExcessRisk [MeasurableSpace α] {n : ℕ} {m g : α → ℝ}
    (hm : Measurable m) (hg : Measurable g) :
    Measurable (fun z : Fin n → α × ℝ ↦ offsetEmpExcessRisk z m g) := by
  simp_rw [offsetEmpExcessRisk_eq_inv_mul_sum]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_offsetExcessLoss hm hg).comp (measurable_pi_apply i))

end Definitions

/-! ### 2. Population $L^2$ Identity, Bernstein Self-Bounding, and Empirical $L_1$ Stability -/

section Calculus

variable {α : Type*}

private lemma abs_add_sub_two_mul_le {a b c B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) :
    |a + b - 2 * c| ≤ 4 * B := by
  calc |a + b - 2 * c| = |(a + b) + -(2 * c)| := by ring_nf
    _ ≤ |a + b| + |-(2 * c)| := abs_add_le _ _
    _ ≤ (|a| + |b|) + 2 * |c| := by
        rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 4 * B := by linarith

private lemma integrable_sq_sub [MeasurableSpace α] (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    {B : ℝ} {m g : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B) :
    Integrable (fun z : α × ℝ ↦ (g z.1 - m z.1) ^ 2) P := by
  refine Integrable.of_bound
    (((hg_meas.comp measurable_fst).sub (hm_meas.comp measurable_fst)).pow_const 2
      |>.aestronglyMeasurable) (4 * B ^ 2) (ae_of_all P fun z ↦ ?_)
  have hdiff : |g z.1 - m z.1| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hg_bdd z.1, hm_bdd z.1])
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  nlinarith [abs_nonneg (g z.1 - m z.1), (abs_nonneg (m z.1)).trans (hm_bdd z.1)]

/-- Pointwise Lipschitz and uniform bounds on $\ell_{m, g}(x, y)$ under $|m|, |g|, |y| \le B$. -/
theorem abs_offsetExcessLoss_le {B : ℝ} {m g : α → ℝ} {z : α × ℝ}
    (hm : |m z.1| ≤ B) (hg : |g z.1| ≤ B) (hz : |z.2| ≤ B) :
    |offsetExcessLoss m g z| ≤ 4 * B * |g z.1 - m z.1| ∧
      |offsetExcessLoss m g z| ≤ 8 * B ^ 2 := by
  have hdiff : |g z.1 - m z.1| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
  have h1 : |offsetExcessLoss m g z| ≤ 4 * B * |g z.1 - m z.1| := by
    rw [offsetExcessLoss_eq_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_add_sub_two_mul_le hg hm hz) (abs_nonneg _)
  exact ⟨h1, h1.trans (by nlinarith [(abs_nonneg _).trans hz])⟩

/-- Pointwise integrability of $\ell_{m, g}$ under almost-sure $|y| \le B$ and bounded measurable
$m, g$. -/
theorem integrable_offsetExcessLoss [MeasurableSpace α] (P : Measure (α × ℝ))
    [IsProbabilityMeasure P] {B : ℝ} (hY : ∀ᵐ z ∂P, |z.2| ≤ B) {m g : α → ℝ}
    (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B) :
    Integrable (offsetExcessLoss m g) P := by
  refine Integrable.of_bound (measurable_offsetExcessLoss hm_meas hg_meas).aestronglyMeasurable
    (8 * B ^ 2) (hY.mono fun z hz ↦ ?_)
  exact (Real.norm_eq_abs _).trans_le (abs_offsetExcessLoss_le (hm_bdd z.1) (hg_bdd z.1) hz).2

/-- Population $L^2$ excess-risk identity:
$R_{P, m}(g) = \int (g(x) - m(x))^2 \, dP(x, y)$ under conditional-expectation orthogonality. -/
theorem offsetPopExcessRisk_eq_integral_sq [MeasurableSpace α] (P : Measure (α × ℝ))
    [IsProbabilityMeasure P] {B : ℝ} (hY : ∀ᵐ z ∂P, |z.2| ≤ B) {m g : α → ℝ}
    (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B) :
    offsetPopExcessRisk P m g = ∫ z, (g z.1 - m z.1) ^ 2 ∂P := by
  have hsq_int := integrable_sq_sub P hm_meas hm_bdd hg_meas hg_bdd
  have hcross_int : Integrable (fun z : α × ℝ ↦ (z.2 - m z.1) * (g z.1 - m z.1)) P := by
    refine Integrable.of_bound (((measurable_snd.sub (hm_meas.comp measurable_fst)).mul
      ((hg_meas.comp measurable_fst).sub (hm_meas.comp measurable_fst))).aestronglyMeasurable)
      (4 * B ^ 2) (hY.mono fun z hz ↦ ?_)
    have h1 : |z.2 - m z.1| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hm_bdd z.1])
    have h2 : |g z.1 - m z.1| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hg_bdd z.1, hm_bdd z.1])
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (z.2 - m z.1), abs_nonneg (g z.1 - m z.1), (abs_nonneg _).trans hz]
  have hcross_zero : ∫ z, (z.2 - m z.1) * (g z.1 - m z.1) ∂P = 0 :=
    horth (fun x ↦ g x - m x) (hg_meas.sub hm_meas) ⟨2 * B, fun x ↦
      (abs_sub _ _).trans (by linarith [hg_bdd x, hm_bdd x])⟩
  have hrew : (fun z : α × ℝ ↦ offsetExcessLoss m g z) =
      fun z ↦ (g z.1 - m z.1) ^ 2 - 2 * ((z.2 - m z.1) * (g z.1 - m z.1)) := by
    ext z; rw [offsetExcessLoss_eq_sq_sub]; ring
  rw [offsetPopExcessRisk_def, hrew, integral_sub hsq_int (hcross_int.const_mul 2),
    integral_const_mul, hcross_zero]
  ring

/-- Nonnegativity $0 \le R_{P, m}(g)$ of the population offset excess risk. -/
theorem offsetPopExcessRisk_nonneg [MeasurableSpace α] (P : Measure (α × ℝ))
    [IsProbabilityMeasure P] {B : ℝ} (hY : ∀ᵐ z ∂P, |z.2| ≤ B) {m g : α → ℝ}
    (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B) :
    0 ≤ offsetPopExcessRisk P m g := by
  rw [offsetPopExcessRisk_eq_integral_sq P hY hm_meas hm_bdd horth hg_meas hg_bdd]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Square integrability of $\ell_{m, g}$ under almost-sure $|y| \le B$ and bounded measurable
$m, g$. -/
theorem integrable_sq_offsetExcessLoss [MeasurableSpace α] (P : Measure (α × ℝ))
    [IsProbabilityMeasure P] {B : ℝ} (hY : ∀ᵐ z ∂P, |z.2| ≤ B) {m g : α → ℝ}
    (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B) :
    Integrable (fun z ↦ (offsetExcessLoss m g z) ^ 2) P := by
  refine Integrable.of_bound
    (((measurable_offsetExcessLoss hm_meas hg_meas).pow_const 2).aestronglyMeasurable)
    (64 * B ^ 4) (hY.mono fun z hz ↦ ?_)
  have hle := (abs_offsetExcessLoss_le (hm_bdd z.1) (hg_bdd z.1) hz).2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  nlinarith [abs_nonneg (offsetExcessLoss m g z)]

/-- Bernstein self-bounding second-moment inequality
$\int \ell_{m, g}^2 \, dP \le 16 B^2 R_{P, m}(g)$. -/
theorem integral_sq_offsetExcessLoss_le [MeasurableSpace α] (P : Measure (α × ℝ))
    [IsProbabilityMeasure P] {B : ℝ} (hY : ∀ᵐ z ∂P, |z.2| ≤ B) {m g : α → ℝ}
    (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B) :
    ∫ z, (offsetExcessLoss m g z) ^ 2 ∂P ≤ 16 * B ^ 2 * offsetPopExcessRisk P m g := by
  rw [offsetPopExcessRisk_eq_integral_sq P hY hm_meas hm_bdd horth hg_meas hg_bdd,
    ← integral_const_mul]
  refine integral_mono_ae (integrable_sq_offsetExcessLoss P hY hm_meas hm_bdd hg_meas hg_bdd)
    ((integrable_sq_sub P hm_meas hm_bdd hg_meas hg_bdd).const_mul (16 * B ^ 2))
    (hY.mono fun z hz ↦ ?_)
  have h1 := (abs_offsetExcessLoss_le (hm_bdd z.1) (hg_bdd z.1) hz).1
  dsimp only
  rw [← sq_abs (offsetExcessLoss m g z), ← sq_abs (g z.1 - m z.1)]
  nlinarith [abs_nonneg (offsetExcessLoss m g z), abs_nonneg (g z.1 - m z.1),
    (abs_nonneg _).trans hz]

/-- Bernstein self-bounding variance inequality
$\mathrm{Var}_P(\ell_{m, g}) \le 16 B^2 R_{P, m}(g)$. -/
theorem variance_offsetExcessLoss_le [MeasurableSpace α] (P : Measure (α × ℝ))
    [IsProbabilityMeasure P] {B : ℝ} (hY : ∀ᵐ z ∂P, |z.2| ≤ B) {m g : α → ℝ}
    (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B) :
    Var[offsetExcessLoss m g; P] ≤ 16 * B ^ 2 * offsetPopExcessRisk P m g :=
  (variance_le_expectation_sq (μ := P)
    (measurable_offsetExcessLoss hm_meas hg_meas).aestronglyMeasurable).trans
    (integral_sq_offsetExcessLoss_le P hY hm_meas hm_bdd horth hg_meas hg_bdd)

/-- Empirical $L_1$ Lipschitz stability of $\hat{R}_{z, m}$ on samples with $|y_i| \le B$. -/
theorem abs_offsetEmpExcessRisk_sub_le {B : ℝ} {n : ℕ} {z : Fin n → α × ℝ}
    (hz : ∀ i, |(z i).2| ≤ B) (m : α → ℝ) {g₁ g₂ : α → ℝ}
    (hg₁ : ∀ x, |g₁ x| ≤ B) (hg₂ : ∀ x, |g₂ x| ≤ B) :
    |offsetEmpExcessRisk z m g₁ - offsetEmpExcessRisk z m g₂| ≤
      4 * B * empLpDist 1 (fun i ↦ (z i).1) g₁ g₂ := by
  by_cases hn : n = 0
  · subst hn; simp [offsetEmpExcessRisk_zero, empLpDist_zero_sample]
  · rw [offsetEmpExcessRisk_of_ne_zero hn, offsetEmpExcessRisk_of_ne_zero hn,
      empLpDist_of_ne_zero hn, inv_one, Real.rpow_one]
    simp_rw [Real.rpow_one]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, (offsetExcessLoss m g₁ (z i) - offsetExcessLoss m g₂ (z i))|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 4 * B * |g₁ (z i).1 - g₂ (z i).1| := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg n))
          rw [offsetExcessLoss_sub_offsetExcessLoss, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (abs_add_sub_two_mul_le (hg₁ (z i).1) (hg₂ (z i).1) (hz i)) (abs_nonneg _)
      _ = 4 * B * ((n : ℝ)⁻¹ * ∑ i : Fin n, |g₁ (z i).1 - g₂ (z i).1|) := by
          rw [← Finset.mul_sum]; ring

end Calculus

/-! ### 3. Györfi Offset Squared-Loss Concentration Inequality -/

section Concentration

variable {α : Type*}

private noncomputable def empH {n : ℕ} (z : Fin n → α × ℝ) (m g : α → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (g (z i).1 - m (z i).1) ^ 2

private noncomputable def empW {n : ℕ} (z : Fin n → α × ℝ) (m g : α → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * (g (z i).1 - m (z i).1) * (m (z i).1 - (z i).2))

private noncomputable def signedDiffAvg {n : ℕ} (σ : Fin n → ℝ) (a b : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, σ i * (a i - b i)

private noncomputable def swapPair {β : Type*} {n : ℕ} (σ : Fin n → ℝ)
    (p : (Fin n → β) × (Fin n → β)) : (Fin n → β) × (Fin n → β) :=
  (fun i ↦ if σ i = 1 then p.1 i else p.2 i, fun i ↦ if σ i = 1 then p.2 i else p.1 i)

private def appendSample {n : ℕ} (x x' : Fin n → α) : Fin (2 * n) → α :=
  (Fin.append x x') ∘ finCongr (two_mul n)

private lemma offsetEmpExcessRisk_eq_empH_add_empW {n : ℕ} (hn : n ≠ 0) (z : Fin n → α × ℝ)
    (m g : α → ℝ) : offsetEmpExcessRisk z m g = empH z m g + empW z m g := by
  rw [offsetEmpExcessRisk_of_ne_zero hn, empH, empW, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [offsetExcessLoss_eq_sq_sub]; ring

private lemma empH_nonneg {n : ℕ} (z : Fin n → α × ℝ) (m g : α → ℝ) : 0 ≤ empH z m g :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma measurable_empH [MeasurableSpace α] {n : ℕ} {m g : α → ℝ}
    (hm : Measurable m) (hg : Measurable g) : Measurable (fun z : Fin n → α × ℝ ↦ empH z m g) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (((hg.comp measurable_fst).sub (hm.comp measurable_fst)).pow_const 2).comp
      (measurable_pi_apply i))

private lemma measurable_empW [MeasurableSpace α] {n : ℕ} {m g : α → ℝ}
    (hm : Measurable m) (hg : Measurable g) : Measurable (fun z : Fin n → α × ℝ ↦ empW z m g) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_const.mul ((hg.comp measurable_fst).sub (hm.comp measurable_fst))).mul
      ((hm.comp measurable_fst).sub measurable_snd)).comp (measurable_pi_apply i))

private lemma measurableSet_boundedY [MeasurableSpace α] (n : ℕ) (B : ℝ) :
    MeasurableSet {z : Fin n → α × ℝ | ∀ i, |(z i).2| ≤ B} := by
  have heq : {z : Fin n → α × ℝ | ∀ i, |(z i).2| ≤ B} = ⋂ i : Fin n, {z | |(z i).2| ≤ B} := by
    ext z; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le
    (f := fun z : Fin n → α × ℝ ↦ |(z i).2|) (g := fun _ ↦ B)
    (continuous_abs.measurable.comp (measurable_snd.comp (measurable_pi_apply i)))
    measurable_const

private lemma measurePreserving_swapPair {β : Type*} [MeasurableSpace β] {n : ℕ}
    (P : Measure β) [IsProbabilityMeasure P] (σ : Fin n → ℝ) :
    MeasurePreserving (swapPair (β := β) σ)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow β β (Fin n)
  let f (i : Fin n) : β × β → β × β := if σ i = 1 then id else Prod.swap
  have hmp_f : ∀ i : Fin n, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : σ i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have hmp_e := measurePreserving_arrowProdEquivProdArrow β β (Fin n) (fun _ ↦ P) (fun _ ↦ P)
  have hcomp : (e1 ∘ (fun (z : Fin n → β × β) i ↦ f i (z i)) ∘ e1.symm) = swapPair σ := by
    ext p i <;> by_cases h : σ i = 1 <;>
      simp [e1, f, swapPair, h, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow]
  rw [← hcomp]; exact hmp_e.comp ((measurePreserving_pi _ _ hmp_f).comp hmp_e.symm)

private lemma chebyshev_iid_avg {β : Type*} [MeasurableSpace β] {P : Measure β}
    [IsProbabilityMeasure P] {X : β → ℝ} (hX : MemLp X 2 P)
    {μ₀ V : ℝ} (hmean : ∫ z, X z ∂P = μ₀) (hvar : Var[X; P] ≤ V)
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | c < |(n : ℝ)⁻¹ * (∑ i : Fin n, X (z i)) - μ₀|} ≤
      V / ((n : ℝ) * c ^ 2) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  let Y : (Fin n → β) → ℝ := (n : ℝ)⁻¹ • (∑ i : Fin n, fun z : Fin n → β ↦ X (z i))
  have hY_apply : ∀ z, Y z = (n : ℝ)⁻¹ * ∑ i : Fin n, X (z i) := fun z ↦ by simp [Y, smul_eq_mul]
  have hY_memLp : MemLp Y 2 μn :=
    (memLp_finsetSum' Finset.univ fun i _ ↦
      hX.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ P) i)).const_smul _
  have hY_mean : ∫ z, Y z ∂μn = μ₀ := by
    have hcomp : ∀ i : Fin n, Integrable (fun z : Fin n → β ↦ X (z i)) μn := fun i ↦
      (hX.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ P) i)).integrable
        one_le_two
    have hterm : ∀ i : Fin n, ∫ z : Fin n → β, X (z i) ∂μn = μ₀ := fun i ↦ by
      have hmap : Measure.map (fun z : Fin n → β ↦ z i) μn = P :=
        (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq
      calc ∫ z : Fin n → β, X (z i) ∂μn
          = ∫ x, X x ∂Measure.map (fun z : Fin n → β ↦ z i) μn :=
            (integral_map (measurable_pi_apply i).aemeasurable
              (hmap.symm ▸ hX.aestronglyMeasurable)).symm
        _ = μ₀ := by rw [hmap, hmean]
    have hsum_int : ∫ z, (∑ i : Fin n, X (z i)) ∂μn = (n : ℝ) * μ₀ := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hcomp i]; simp [hterm]
    rw [(funext hY_apply : (fun z ↦ Y z) = _), integral_const_mul, hsum_int]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hY_var : Var[Y; μn] ≤ V / (n : ℝ) := by
    have hsum_var : Var[∑ i : Fin n, fun z : Fin n → β ↦ X (z i); μn] = (n : ℝ) * Var[X; P] := by
      rw [variance_sum_pi (fun _ : Fin n ↦ hX)]; simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [variance_smul, hsum_var,
      (by field_simp : ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * Var[X; P]) = Var[X; P] / (n : ℝ))]
    exact div_le_div_of_nonneg_right hvar hn_pos.le
  have hsub : {z | c < |(n : ℝ)⁻¹ * (∑ i : Fin n, X (z i)) - μ₀|} ⊆
      {z | c ≤ |Y z - μn[Y]|} := fun z hz ↦ by
    change c ≤ |Y z - ∫ w, Y w ∂μn|; rw [hY_apply, hY_mean]; exact le_of_lt hz
  have hreal :
      μn.real {z | c < |(n : ℝ)⁻¹ * (∑ i : Fin n, X (z i)) - μ₀|} ≤ Var[Y; μn] / c ^ 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono hsub).trans (meas_ge_le_variance_div_sq (μ := μn) hY_memLp hc))).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine hreal.trans
    ((div_le_div_iff₀ (sq_pos_of_pos hc) (mul_pos hn_pos (sq_pos_of_pos hc))).mpr ?_)
  nlinarith [(le_div_iff₀ hn_pos).mp hY_var, sq_pos_of_pos hc]

private lemma chebyshev_empH [MeasurableSpace α] {P : Measure (α × ℝ)} [IsProbabilityMeasure P]
    {B : ℝ} (hB : 0 < B) (hY : ∀ᵐ z ∂P, |z.2| ≤ B) {m g : α → ℝ}
    (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B)
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | c < |empH z m g - offsetPopExcessRisk P m g|} ≤
      4 * B ^ 2 * offsetPopExcessRisk P m g / ((n : ℝ) * c ^ 2) := by
  let X : α × ℝ → ℝ := fun z ↦ (g z.1 - m z.1) ^ 2
  have hX_meas : Measurable X :=
    ((hg_meas.comp measurable_fst).sub (hm_meas.comp measurable_fst)).pow_const 2
  have hX_bdd : ∀ z : α × ℝ, X z ∈ Icc (0 : ℝ) (4 * B ^ 2) := fun z ↦ by
    have hd : |g z.1 - m z.1| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hg_bdd z.1, hm_bdd z.1])
    refine ⟨sq_nonneg _, ?_⟩; dsimp [X]; rw [← sq_abs]; nlinarith [abs_nonneg (g z.1 - m z.1), hB]
  have hX_memLp : MemLp X 2 P :=
    memLp_of_bounded (a := 0) (b := 4 * B ^ 2) (ae_of_all P hX_bdd) hX_meas.aestronglyMeasurable 2
  have hX_mean : ∫ z, X z ∂P = offsetPopExcessRisk P m g :=
    (offsetPopExcessRisk_eq_integral_sq P hY hm_meas hm_bdd horth hg_meas hg_bdd).symm
  have hX_var : Var[X; P] ≤ 4 * B ^ 2 * offsetPopExcessRisk P m g :=
    (variance_le_expectation_sq hX_meas.aestronglyMeasurable).trans <|
      (integral_mono hX_memLp.integrable_sq
        ((hX_memLp.integrable one_le_two).const_mul (4 * B ^ 2))
        fun z ↦ by have h := hX_bdd z; nlinarith [h.1, h.2]).trans_eq
        (by rw [integral_const_mul, hX_mean])
  exact chebyshev_iid_avg hX_memLp hX_mean hX_var hn hc

private lemma chebyshev_empW [MeasurableSpace α] {P : Measure (α × ℝ)} [IsProbabilityMeasure P]
    {B : ℝ} (hB : 0 < B) (hY : ∀ᵐ z ∂P, |z.2| ≤ B) {m g : α → ℝ}
    (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B)
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | c < |empW z m g|} ≤
      16 * B ^ 2 * offsetPopExcessRisk P m g / ((n : ℝ) * c ^ 2) := by
  let X : α × ℝ → ℝ := fun z ↦ 2 * (g z.1 - m z.1) * (m z.1 - z.2)
  have hX_meas : Measurable X :=
    (measurable_const.mul ((hg_meas.comp measurable_fst).sub (hm_meas.comp measurable_fst))).mul
      ((hm_meas.comp measurable_fst).sub measurable_snd)
  have hX_ae_bdd : ∀ᵐ z ∂P, |X z| ≤ 4 * B * |g z.1 - m z.1| ∧ |X z| ≤ 8 * B ^ 2 := by
    filter_upwards [hY] with z hz
    have h1 : |m z.1 - z.2| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hm_bdd z.1])
    have h2 : |g z.1 - m z.1| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hg_bdd z.1, hm_bdd z.1])
    have hX_abs : |X z| = 2 * |g z.1 - m z.1| * |m z.1 - z.2| := by
      dsimp [X]; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hle1 : |X z| ≤ 4 * B * |g z.1 - m z.1| := by
      rw [hX_abs]; nlinarith [abs_nonneg (g z.1 - m z.1)]
    exact ⟨hle1, by nlinarith [hB]⟩
  have hX_memLp : MemLp X 2 P :=
    memLp_of_bounded (a := -(8 * B ^ 2)) (b := 8 * B ^ 2)
      (hX_ae_bdd.mono fun _ hz ↦ abs_le.mp hz.2) hX_meas.aestronglyMeasurable 2
  have hX_mean : ∫ z, X z ∂P = 0 := by
    have hrew : X = fun z ↦ (-2 : ℝ) * ((z.2 - m z.1) * (g z.1 - m z.1)) := by
      ext z; dsimp [X]; ring
    rw [hrew, integral_const_mul, horth (fun x ↦ g x - m x) (hg_meas.sub hm_meas) ⟨2 * B, fun x ↦
      (abs_sub _ _).trans (by linarith [hg_bdd x, hm_bdd x])⟩, mul_zero]
  have hX_var : Var[X; P] ≤ 16 * B ^ 2 * offsetPopExcessRisk P m g := by
    refine (variance_le_expectation_sq hX_meas.aestronglyMeasurable).trans <|
      (integral_mono_ae hX_memLp.integrable_sq
        ((integrable_sq_sub P hm_meas hm_bdd hg_meas hg_bdd).const_mul (16 * B ^ 2))
        ?_).trans_eq ?_
    · filter_upwards [hX_ae_bdd] with z hz
      rw [← sq_abs (X z), ← sq_abs (g z.1 - m z.1)]
      nlinarith [hz.1, abs_nonneg (X z), abs_nonneg (g z.1 - m z.1), hB]
    · rw [integral_const_mul,
        offsetPopExcessRisk_eq_integral_sq P hY hm_meas hm_bdd horth hg_meas hg_bdd]
  simpa [empW, X, sub_zero] using chebyshev_iid_avg hX_memLp hX_mean hX_var hn hc

private lemma fubini_desymmetrization {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E G : ℕ → Set Ω} {T : Set (Ω × Ω)}
    (hE_meas : ∀ k, MeasurableSet (E k)) (hG_meas : ∀ k, MeasurableSet (G k))
    (hG_half : ∀ k, (1 / 2 : ℝ) ≤ μ.real (G k)) (hsub : ∀ k, E k ×ˢ G k ⊆ T) :
    μ.real (⋃ k, E k) ≤ 2 * (μ.prod μ).real T := by
  let D : ℕ → Set Ω := disjointed E
  have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hE_meas
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed E
  have hprod_disj : Pairwise (Function.onFun Disjoint fun k ↦ D k ×ˢ G k) := fun _ _ hij ↦
    Set.disjoint_left.mpr fun _ hpi hpj ↦ Set.disjoint_left.mp (hD_disj hij) hpi.1 hpj.1
  have hhalf_enn : ∀ k, (1 / 2 : ℝ≥0∞) ≤ μ (G k) := fun k ↦ by
    have h1 := hG_half k; rw [measureReal_def] at h1
    have hle : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ (G k) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (G k))]; exact ENNReal.ofReal_le_ofReal h1
    rwa [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hle
  have hsum_le : (1 / 2 : ℝ≥0∞) * μ (⋃ k, E k) ≤ (μ.prod μ) T := by
    rw [← iUnion_disjointed (f := E), measure_iUnion hD_disj hD_meas, ← ENNReal.tsum_mul_left]
    calc ∑' k, (1 / 2 : ℝ≥0∞) * μ (D k)
        ≤ ∑' k, μ (D k) * μ (G k) := tsum_le_tsum fun k ↦ by
          rw [mul_comm (1 / 2 : ℝ≥0∞)]; exact mul_le_mul_right (hhalf_enn k) (μ (D k))
      _ = ∑' k, (μ.prod μ) (D k ×ˢ G k) := by congr 1; ext k; rw [Measure.prod_prod]
      _ = (μ.prod μ) (⋃ k, D k ×ˢ G k) :=
          (measure_iUnion hprod_disj fun k ↦ (hD_meas k).prod (hG_meas k)).symm
      _ ≤ (μ.prod μ) T := measure_mono <|
          Set.iUnion_subset fun k ↦ (Set.prod_mono_left (disjointed_subset E k)).trans (hsub k)
  have hreal := ENNReal.toReal_mono (measure_ne_top (μ.prod μ) T) hsum_le
  rw [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num] at hreal
  rw [measureReal_def, measureReal_def]; linarith

private lemma rademacher_hoeffding {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) {S : ℝ} (hS : ∑ i : Fin n, (d i) ^ 2 ≤ S) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).real
        {σ : Fin n → ℝ | t < |(n : ℝ)⁻¹ * ∑ i : Fin n, σ i * d i|} ≤
      2 * Real.exp (-(n : ℝ) ^ 2 * t ^ 2 / (2 * S)) := by
  let ν := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  by_cases hsum0 : ∑ i : Fin n, (d i) ^ 2 = 0
  · have hd0 : ∀ i : Fin n, d i = 0 := fun i ↦ sq_eq_zero_iff.mp <| le_antisymm
      (hsum0 ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (d j)) (Finset.mem_univ i)) (sq_nonneg _)
    have hempty : {σ : Fin n → ℝ | t < |(n : ℝ)⁻¹ * ∑ i : Fin n, σ i * d i|} = ∅ := by
      ext σ; simp [hd0, not_lt.mpr ht.le]
    rw [hempty, measureReal_empty]; positivity
  · have hsum_pos : 0 < ∑ i : Fin n, (d i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hsum0)
    let Z : Fin n → (Fin n → ℝ) → ℝ := fun i σ ↦ σ i * d i
    have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (measurable_pi_apply i).mul measurable_const
    have hZ_indep : iIndepFun Z ν :=
      iIndepFun_pi fun _ ↦ (measurable_id.mul measurable_const).aemeasurable
    have hZ_bdd : ∀ i, ∀ᵐ σ ∂ν, Z i σ ∈ Icc (-|d i|) |d i| := fun i ↦ by
      have hae : ∀ᵐ s ∂TauCeti.Probability.rademacherMeasure, s = 1 ∨ s = -1 :=
        TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
      filter_upwards [(measurePreserving_eval
        (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).quasiMeasurePreserving.ae hae]
        with σ hσ
      rcases hσ with h1 | h1
      · simp [Z, h1, le_abs_self, neg_le_of_abs_le]
      · simp only [Z, h1, neg_mul, one_mul, mem_Icc]
        exact ⟨neg_le_neg (le_abs_self (d i)), neg_le_abs (d i)⟩
    have hZ_mean : ∀ i, ∫ σ, Z i σ ∂ν = 0 := fun i ↦ by
      let f : ℝ → ℝ := fun s ↦ s * d i
      have hf : Measurable f := measurable_id.mul measurable_const
      have hmap : Measure.map (fun σ : Fin n → ℝ ↦ σ i) ν =
          TauCeti.Probability.rademacherMeasure :=
        (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
      calc ∫ σ, f (σ i) ∂ν
          = ∫ s, f s ∂Measure.map (fun σ : Fin n → ℝ ↦ σ i) ν :=
            (integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable).symm
        _ = 0 := by
          rw [hmap]; dsimp [f]
          rw [integral_mul_const, TauCeti.Probability.integral_id_rademacherMeasure, zero_mul]
    have hba_sum : ∑ i : Fin n, (|d i| - -|d i|) ^ 2 = 4 * ∑ i : Fin n, (d i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_neg_eq_add]; ring_nf; rw [sq_abs]
    have hhoef := measureReal_abs_mean_sub_mean_integral_ge_le_hoeffding (μ := ν) (by omega)
      hZ_indep hZ_meas hZ_bdd (by rw [hba_sum]; linarith) ht.le
    have hsub : {σ : Fin n → ℝ | t < |(n : ℝ)⁻¹ * ∑ i : Fin n, σ i * d i|} ⊆
        {σ | t ≤ |((n : ℝ)⁻¹ * ∑ i, Z i σ) - ((n : ℝ)⁻¹ * ∑ i, ∫ σ', Z i σ' ∂ν)|} := fun σ hσ ↦ by
      simp only [mem_ofPred_eq, hZ_mean, Finset.sum_const_zero, mul_zero, sub_zero]
      exact le_of_lt hσ
    refine (measureReal_mono hsub).trans (hhoef.trans ?_)
    rw [hba_sum]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [(by ring : -2 * (n : ℝ) ^ 2 * t ^ 2 / (4 * ∑ i : Fin n, (d i) ^ 2) =
          -((n : ℝ) ^ 2 * t ^ 2 / (2 * ∑ i : Fin n, (d i) ^ 2))),
        (by ring : -(n : ℝ) ^ 2 * t ^ 2 / (2 * S) = -((n : ℝ) ^ 2 * t ^ 2 / (2 * S))),
        neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

private lemma prod_measureReal_le_of_rademacher_bound {β : Type*} [MeasurableSpace β]
    {P : Measure β} [IsProbabilityMeasure P] {n : ℕ}
    {A : Set ((Fin n → β) × (Fin n → β))} (hA_meas : MeasurableSet A) {q : ℝ} (hq : 0 ≤ q)
    (hbound : ∀ p : (Fin n → β) × (Fin n → β),
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).real
        {σ : Fin n → ℝ | swapPair σ p ∈ A} ≤ q) :
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real A ≤ q := by
  let μ2 := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)
  let ν := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  let S : Set ((Fin n → ℝ) × ((Fin n → β) × (Fin n → β))) := {x | swapPair x.1 x.2 ∈ A}
  have hS_meas : MeasurableSet S := hA_meas.preimage <|
    Measurable.prodMk
      (Measurable.of_eval fun i ↦ Measurable.ite
        (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const)
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
      (Measurable.of_eval fun i ↦ Measurable.ite
        (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const)
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
  have hleft : (ν.prod μ2) S = μ2 A := by
    rw [Measure.prod_apply hS_meas]
    have hsec : ∀ σ : Fin n → ℝ, μ2 (Prod.mk σ ⁻¹' S) = μ2 A := fun σ ↦
      (measurePreserving_swapPair P σ).measure_preimage hA_meas.nullMeasurableSet
    simp_rw [hsec, lintegral_const, measure_univ, mul_one]
  have hright : (ν.prod μ2) S ≤ ENNReal.ofReal q := by
    rw [Measure.prod_apply_symm hS_meas]
    calc ∫⁻ p, ν ((fun σ ↦ (σ, p)) ⁻¹' S) ∂μ2
        ≤ ∫⁻ _, ENNReal.ofReal q ∂μ2 := lintegral_mono fun p ↦ by
          have hb := hbound p; rw [measureReal_def] at hb
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]; exact ENNReal.ofReal_le_ofReal hb
      _ = ENNReal.ofReal q := by rw [lintegral_const, measure_univ, mul_one]
  rw [measureReal_def, ← hleft]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hright).trans_eq (ENNReal.toReal_ofReal hq)

private lemma empLpDist_one_appendSample {n : ℕ} (hn : 1 ≤ n) (x x' : Fin n → α) (f g : α → ℝ) :
    empLpDist 1 (appendSample x x') f g =
      (2 * (n : ℝ))⁻¹ *
        ((∑ i : Fin n, |f (x i) - g (x i)|) + ∑ i : Fin n, |f (x' i) - g (x' i)|) := by
  have h2n : 2 * n ≠ 0 := by omega
  rw [empLpDist_of_ne_zero h2n, inv_one, Real.rpow_one]; simp_rw [Real.rpow_one]
  rw [(by push_cast; ring : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ))]
  congr 1; unfold appendSample; rw [Function.comp_def]
  rw [show ∑ i : Fin (2 * n), |f (Fin.append x x' (finCongr (two_mul n) i)) -
        g (Fin.append x x' (finCongr (two_mul n) i))| =
      ∑ j : Fin (n + n), |f (Fin.append x x' j) - g (Fin.append x x' j)| from
    Fintype.sum_equiv (finCongr (two_mul n)) _ _ fun _ ↦ rfl, Fin.sum_univ_add]
  exact congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left])
    (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.append_right])

private lemma desym_h_algebra {a b r u : ℝ} (ha : 0 ≤ a) (hu : 0 < u)
    (h1 : (u + r) / 4 < |a - r|) (h2 : |b - r| ≤ (u + r) / 40) :
    18 / 91 * (u + (a + b) / 2) < |a - b| := by
  rcases abs_le.mp h2 with ⟨hb_lo, hb_hi⟩
  rcases lt_abs.mp h1 with ha_hi | ha_lo
  · exact (show 18 / 91 * (u + (a + b) / 2) < a - b by linarith).trans_le (le_abs_self _)
  · exact (show 18 / 91 * (u + (a + b) / 2) < b - a by linarith).trans_le
      (by rw [abs_sub_comm]; exact le_abs_self _)

private lemma desym_w_algebra {a b w w' r u : ℝ}
    (ha : |a - r| ≤ (u + r) / 4) (hb : |b - r| ≤ (u + r) / 4)
    (hw : (u + r) / 4 < |w|) (hw' : |w'| ≤ (u + r) / 20) :
    u / 5 + 4 / 25 * ((a + b) / 2 - u / 4) < |w - w'| := by
  linarith [(abs_le.mp ha).2, (abs_le.mp hb).2, abs_sub_abs_le_abs_sub w w']

private lemma bound_sym_generic [MeasurableSpace α] {P : Measure (α × ℝ)} [IsProbabilityMeasure P]
    {B : ℝ} (hB : 0 < B) {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    {ℱ : Set (α → ℝ)} (hℱ_bdd : ∀ g ∈ ℱ, ∀ x, |g x| ≤ B)
    {n : ℕ} (hn : 1 ≤ n) {u M α₀ α₁ K : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hK : 0 < K)
    (hcov : ∀ w : Fin (2 * n) → α,
      (empLpCoveringNumber 1 (u / (80 * B)) ℱ w : ℝ≥0∞) ≤ ENNReal.ofReal M)
    {gseq : ℕ → α → ℝ} (hgseq_mem : ∀ k, gseq k ∈ ℱ) (hgseq_meas : ∀ k, Measurable (gseq k))
    (φ : (α → ℝ) → α × ℝ → ℝ) (hφ_meas : ∀ k, Measurable (φ (gseq k)))
    (hφ_lip : ∀ g c : α → ℝ, (∀ x, |g x| ≤ B) → (∀ x, |c x| ≤ B) → ∀ z : α × ℝ, |z.2| ≤ B →
      |φ g z - φ c z| ≤ 4 * B * |g z.1 - c z.1|)
    (hφ_sq : ∀ c : α → ℝ, (∀ x, |c x| ≤ B) → ∀ z₁ z₂ : α × ℝ, |z₁.2| ≤ B → |z₂.2| ≤ B →
      (φ c z₁ - φ c z₂) ^ 2 ≤ K * B ^ 2 * ((c z₁.1 - m z₁.1) ^ 2 + (c z₂.1 - m z₂.1) ^ 2))
    (hexp_const : 4 * α₀ * α₁ ^ 2 * 5136 ≥ 4 * K)
    {L : ℝ → ℝ} (hL_meas : Measurable L)
    (hL_shift : ∀ S gS : ℝ, |S - gS| < u / 20 → α₁ * (α₀ * u + gS) + u / 10 ≤ L S) :
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p | (∀ i, |(p.1 i).2| ≤ B) ∧ (∀ i, |(p.2 i).2| ≤ B) ∧
          ∃ k : ℕ, L ((empH p.1 m (gseq k) + empH p.2 m (gseq k)) / 2) <
            |(n : ℝ)⁻¹ * ∑ i : Fin n, φ (gseq k) (p.1 i) -
              (n : ℝ)⁻¹ * ∑ i : Fin n, φ (gseq k) (p.2 i)|} ≤
      2 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := by
  let Ωn : Set (Fin n → α × ℝ) := {z | ∀ i, |(z i).2| ≤ B}
  let A : Set ((Fin n → α × ℝ) × (Fin n → α × ℝ)) :=
    {p | (∀ i, |(p.1 i).2| ≤ B) ∧ (∀ i, |(p.2 i).2| ≤ B) ∧
      ∃ k : ℕ, L ((empH p.1 m (gseq k) + empH p.2 m (gseq k)) / 2) <
        |(n : ℝ)⁻¹ * ∑ i : Fin n, φ (gseq k) (p.1 i) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, φ (gseq k) (p.2 i)|}
  have hΩn_meas : MeasurableSet Ωn := measurableSet_boundedY n B
  have hA_meas : MeasurableSet A := by
    have havg : ∀ k, Measurable (fun z : Fin n → α × ℝ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, φ (gseq k) (z i)) := fun k ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        (hφ_meas k).comp (measurable_pi_apply i))
    have hdef : A = (Prod.fst ⁻¹' Ωn) ∩ ((Prod.snd ⁻¹' Ωn) ∩
        ⋃ k : ℕ, {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
          L ((empH p.1 m (gseq k) + empH p.2 m (gseq k)) / 2) <
            |(n : ℝ)⁻¹ * ∑ i, φ (gseq k) (p.1 i) - (n : ℝ)⁻¹ * ∑ i, φ (gseq k) (p.2 i)|}) := by
      ext p; simp [A, Ωn]
    rw [hdef]
    refine (hΩn_meas.preimage measurable_fst).inter ((hΩn_meas.preimage measurable_snd).inter ?_)
    exact MeasurableSet.iUnion fun k ↦ measurableSet_lt
      (hL_meas.comp ((((measurable_empH hm_meas (hgseq_meas k)).comp measurable_fst).add
        ((measurable_empH hm_meas (hgseq_meas k)).comp measurable_snd)).div_const 2))
      (continuous_abs.measurable.comp
        (((havg k).comp measurable_fst).sub ((havg k).comp measurable_snd)))
  refine prod_measureReal_le_of_rademacher_bound hA_meas (by positivity) fun p ↦ ?_
  let ν := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  by_cases hp : p.1 ∈ Ωn ∧ p.2 ∈ Ωn
  · let w : Fin (2 * n) → α := appendSample (fun i ↦ (p.1 i).1) (fun i ↦ (p.2 i).1)
    have hcov_w := hcov w
    have hfin : empLpCoveringNumber 1 (u / (80 * B)) ℱ w ≠ ⊤ := fun htop ↦ by
      rw [htop, ENat.toENNReal_top, top_le_iff] at hcov_w; exact ENNReal.ofReal_ne_top hcov_w
    obtain ⟨C, hC_cov, hC_bdd, hC_card⟩ :=
      exists_isEmpLpCover_bdd_of_ne_top hfin zero_lt_one hB.le hℱ_bdd
    have hC_card_le : (C.card : ℝ) ≤ M := by
      have h1 : (C.card : ℝ≥0∞) ≤ ENNReal.ofReal M :=
        calc (C.card : ℝ≥0∞)
            ≤ ((empLpCoveringNumber 1 (u / (80 * B)) ℱ w).toNat : ℝ≥0∞) := by
              exact_mod_cast hC_card
          _ = (empLpCoveringNumber 1 (u / (80 * B)) ℱ w : ℝ≥0∞) := by
              rw [← ENat.toENNReal_coe, ENat.natCast_toNat hfin]
          _ ≤ ENNReal.ofReal M := hcov_w
      simpa using (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
        (ENNReal.toReal_ofReal hM)
    have hsign_ae : ∀ᵐ σ ∂ν, ∀ i : Fin n, σ i = 1 ∨ σ i = -1 :=
      ae_all_iff.mpr fun i ↦ (measurePreserving_eval
        (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id)
    let SignSet : Set (Fin n → ℝ) := {σ | ∀ i : Fin n, σ i = 1 ∨ σ i = -1}
    have hSign_compl : ν SignSetᶜ = 0 := by rwa [ae_iff] at hsign_ae
    let Ev : (α → ℝ) → Set (Fin n → ℝ) := fun c ↦
      {σ | α₁ * (α₀ * u + (empH p.1 m c + empH p.2 m c) / 2) <
        |signedDiffAvg σ (fun i ↦ φ c (p.1 i)) (fun i ↦ φ c (p.2 i))|}
    have hsub : {σ | swapPair σ p ∈ A} ⊆ SignSetᶜ ∪ ⋃ c ∈ C, Ev c := by
      intro σ hσ; by_cases hs : σ ∈ SignSet
      · right; obtain ⟨_, _, k, hk⟩ := hσ
        let g := gseq k
        obtain ⟨c, hcC, hgc⟩ := hC_cov g (hgseq_mem k)
        refine Set.mem_iUnion₂.mpr ⟨c, hcC, ?_⟩
        have hS_inv : (empH (swapPair σ p).1 m g + empH (swapPair σ p).2 m g) / 2 =
            (empH p.1 m g + empH p.2 m g) / 2 := by
          unfold empH swapPair; congr 1
          rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h1 : σ i = 1 <;> simp [h1]; ring
        have hD_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, φ g ((swapPair σ p).1 i) -
            (n : ℝ)⁻¹ * ∑ i : Fin n, φ g ((swapPair σ p).2 i) =
            signedDiffAvg σ (fun i ↦ φ g (p.1 i)) (fun i ↦ φ g (p.2 i)) := by
          unfold swapPair signedDiffAvg; rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases hs i with h1 | h1
          · simp [h1]
          · simp only [h1]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
              ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
            ring
        rw [hS_inv, hD_eq] at hk
        have hpoint_h : ∀ x : α, |(g x - m x) ^ 2 - (c x - m x) ^ 2| ≤ 4 * B * |g x - c x| :=
          fun x ↦ by
            rw [(by ring : (g x - m x) ^ 2 - (c x - m x) ^ 2 =
              (g x - c x) * (g x + c x - 2 * m x)), abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (abs_add_sub_two_mul_le (hℱ_bdd g (hgseq_mem k) x) (hC_bdd c hcC x) (hm_bdd x))
              (abs_nonneg _)
        have hL1 : (2 * (n : ℝ))⁻¹ * ((∑ i : Fin n, |g (p.1 i).1 - c (p.1 i).1|) +
            ∑ i : Fin n, |g (p.2 i).1 - c (p.2 i).1|) < u / (80 * B) := by
          simpa [w, empLpDist_one_appendSample hn] using hgc
        have hS_diff : |(empH p.1 m g + empH p.2 m g) / 2 -
            (empH p.1 m c + empH p.2 m c) / 2| < u / 20 := by
          have hrew : (empH p.1 m g + empH p.2 m g) / 2 - (empH p.1 m c + empH p.2 m c) / 2 =
              (2 * (n : ℝ))⁻¹ * ((∑ i : Fin n, ((g (p.1 i).1 - m (p.1 i).1) ^ 2 -
                (c (p.1 i).1 - m (p.1 i).1) ^ 2)) + ∑ i : Fin n,
                  ((g (p.2 i).1 - m (p.2 i).1) ^ 2 - (c (p.2 i).1 - m (p.2 i).1) ^ 2)) := by
            unfold empH; simp_rw [Finset.sum_sub_distrib]; ring
          rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
          calc (2 * (n : ℝ))⁻¹ * |∑ i, ((g (p.1 i).1 - m (p.1 i).1) ^ 2 -
                (c (p.1 i).1 - m (p.1 i).1) ^ 2) +
                ∑ i, ((g (p.2 i).1 - m (p.2 i).1) ^ 2 - (c (p.2 i).1 - m (p.2 i).1) ^ 2)|
              ≤ (2 * (n : ℝ))⁻¹ * ((∑ i, 4 * B * |g (p.1 i).1 - c (p.1 i).1|) +
                  ∑ i, 4 * B * |g (p.2 i).1 - c (p.2 i).1|) :=
                mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
                  ((Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun i _ ↦ hpoint_h (p.1 i).1))
                  ((Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun i _ ↦ hpoint_h (p.2 i).1)))) (by positivity)
            _ = 4 * B * ((2 * (n : ℝ))⁻¹ * ((∑ i, |g (p.1 i).1 - c (p.1 i).1|) +
                  ∑ i, |g (p.2 i).1 - c (p.2 i).1|)) := by simp_rw [← Finset.mul_sum]; ring
            _ < 4 * B * (u / (80 * B)) := mul_lt_mul_of_pos_left hL1 (by positivity)
            _ = u / 20 := by field_simp; ring
        have hD_diff : |signedDiffAvg σ (fun i ↦ φ g (p.1 i)) (fun i ↦ φ g (p.2 i)) -
            signedDiffAvg σ (fun i ↦ φ c (p.1 i)) (fun i ↦ φ c (p.2 i))| < u / 10 := by
          have hrew : signedDiffAvg σ (fun i ↦ φ g (p.1 i)) (fun i ↦ φ g (p.2 i)) -
              signedDiffAvg σ (fun i ↦ φ c (p.1 i)) (fun i ↦ φ c (p.2 i)) =
              (n : ℝ)⁻¹ * ∑ i : Fin n, σ i * ((φ g (p.1 i) - φ c (p.1 i)) -
                (φ g (p.2 i) - φ c (p.2 i))) := by
            unfold signedDiffAvg; rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          calc (n : ℝ)⁻¹ * |∑ i : Fin n, σ i * ((φ g (p.1 i) - φ c (p.1 i)) -
                (φ g (p.2 i) - φ c (p.2 i)))|
              ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (4 * B * |g (p.1 i).1 - c (p.1 i).1| +
                  4 * B * |g (p.2 i).1 - c (p.2 i).1|) := by
                refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg n))
                have hσ1 : |σ i| = 1 := by rcases hs i with h1 | h1 <;> simp [h1]
                rw [abs_mul, hσ1, one_mul]
                exact (abs_sub _ _).trans (add_le_add
                  (hφ_lip g c (hℱ_bdd g (hgseq_mem k)) (hC_bdd c hcC) (p.1 i) (hp.1 i))
                  (hφ_lip g c (hℱ_bdd g (hgseq_mem k)) (hC_bdd c hcC) (p.2 i) (hp.2 i)))
            _ = 8 * B * ((2 * (n : ℝ))⁻¹ * ((∑ i, |g (p.1 i).1 - c (p.1 i).1|) +
                  ∑ i, |g (p.2 i).1 - c (p.2 i).1|)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
            _ < 8 * B * (u / (80 * B)) := mul_lt_mul_of_pos_left hL1 (by positivity)
            _ = u / 10 := by field_simp; ring
        have htri1 := abs_sub_abs_le_abs_sub
          (signedDiffAvg σ (fun i ↦ φ g (p.1 i)) (fun i ↦ φ g (p.2 i)))
          (signedDiffAvg σ (fun i ↦ φ c (p.1 i)) (fun i ↦ φ c (p.2 i)))
        have hLs := hL_shift ((empH p.1 m g + empH p.2 m g) / 2)
          ((empH p.1 m c + empH p.2 m c) / 2) hS_diff
        change α₁ * (α₀ * u + (empH p.1 m c + empH p.2 m c) / 2) <
          |signedDiffAvg σ (fun i ↦ φ c (p.1 i)) (fun i ↦ φ c (p.2 i))|
        linarith
      · exact Or.inl hs
    have hEv_bound : ∀ c ∈ C, ν.real (Ev c) ≤ 2 * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := by
      intro c hcC
      let d : Fin n → ℝ := fun i ↦ φ c (p.1 i) - φ c (p.2 i)
      let Sc : ℝ := (empH p.1 m c + empH p.2 m c) / 2
      have hSc_nn : 0 ≤ Sc := by dsimp [Sc]; linarith [empH_nonneg p.1 m c, empH_nonneg p.2 m c]
      have hsum_d : ∑ i : Fin n, (d i) ^ 2 ≤ 2 * K * (n : ℝ) * B ^ 2 * Sc := by
        calc ∑ i : Fin n, (d i) ^ 2
            ≤ ∑ i : Fin n, K * B ^ 2 *
                ((c (p.1 i).1 - m (p.1 i).1) ^ 2 + (c (p.2 i).1 - m (p.2 i).1) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hφ_sq c (hC_bdd c hcC) (p.1 i) (p.2 i) (hp.1 i) (hp.2 i)
          _ = 2 * K * (n : ℝ) * B ^ 2 * Sc := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]; dsimp [Sc, empH]
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp
      by_cases hSc0 : Sc = 0
      · have hsum_d0 : ∑ i : Fin n, (d i) ^ 2 = 0 := le_antisymm
          (hsum_d.trans (by rw [hSc0]; simp)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hd0 : ∀ i : Fin n, φ c (p.1 i) - φ c (p.2 i) = 0 := fun i ↦ sq_eq_zero_iff.mp <|
          le_antisymm (hsum_d0 ▸ Finset.single_le_sum (f := fun j : Fin n ↦ (d j) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
        have hempty : Ev c = ∅ := by
          ext σ
          simp only [Ev, signedDiffAvg, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          rw [Finset.sum_eq_zero fun i _ ↦ by rw [hd0 i, mul_zero], mul_zero, abs_zero]
          positivity
        rw [hempty, measureReal_empty]; positivity
      · have hSc_pos : 0 < Sc := lt_of_le_of_ne hSc_nn (Ne.symm hSc0)
        refine (rademacher_hoeffding hn d (by positivity) hsum_d).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
        rw [(by ring : -(n : ℝ) ^ 2 * (α₁ * (α₀ * u + Sc)) ^ 2 /
              (2 * (2 * K * (n : ℝ) * B ^ 2 * Sc)) =
              -((n : ℝ) ^ 2 * (α₁ * (α₀ * u + Sc)) ^ 2 / (4 * K * (n : ℝ) * B ^ 2 * Sc))),
            (by ring : -(n : ℝ) * u / (5136 * B ^ 2) = -((n : ℝ) * u / (5136 * B ^ 2))),
            neg_le_neg_iff, div_le_div_iff₀ (by positivity : 0 < 5136 * B ^ 2)
              (by positivity : 0 < 4 * K * (n : ℝ) * B ^ 2 * Sc)]
        have hamgm : 4 * α₀ * u * Sc ≤ (α₀ * u + Sc) ^ 2 := by nlinarith [sq_nonneg (α₀ * u - Sc)]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hpos_fac : 0 < (n : ℝ) ^ 2 * B ^ 2 * u * Sc := by positivity
        have hstep2 : (4 * α₀ * α₁ ^ 2 * 5136) * ((n : ℝ) ^ 2 * B ^ 2 * u * Sc) ≤
            (n : ℝ) ^ 2 * (α₁ * (α₀ * u + Sc)) ^ 2 * (5136 * B ^ 2) := by
          rw [(by ring : (4 * α₀ * α₁ ^ 2 * 5136) * ((n : ℝ) ^ 2 * B ^ 2 * u * Sc) =
            (n : ℝ) ^ 2 * α₁ ^ 2 * (4 * α₀ * u * Sc) * (5136 * B ^ 2))]
          have hmul : (n : ℝ) ^ 2 * α₁ ^ 2 * (4 * α₀ * u * Sc) * (5136 * B ^ 2) ≤
              (n : ℝ) ^ 2 * α₁ ^ 2 * (α₀ * u + Sc) ^ 2 * (5136 * B ^ 2) := by gcongr
          linarith [show (n : ℝ) ^ 2 * (α₁ * (α₀ * u + Sc)) ^ 2 * (5136 * B ^ 2) =
            (n : ℝ) ^ 2 * α₁ ^ 2 * (α₀ * u + Sc) ^ 2 * (5136 * B ^ 2) by ring]
        rw [(by ring : (n : ℝ) * u * (4 * K * (n : ℝ) * B ^ 2 * Sc) =
          (4 * K) * ((n : ℝ) ^ 2 * B ^ 2 * u * Sc))]
        exact (mul_le_mul_of_nonneg_right hexp_const hpos_fac.le).trans hstep2
    calc ν.real {σ | swapPair σ p ∈ A}
        ≤ ν.real SignSetᶜ + ν.real (⋃ c ∈ C, Ev c) :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ = ν.real (⋃ c ∈ C, Ev c) := by rw [measureReal_def, hSign_compl]; simp
      _ ≤ ∑ c ∈ C, ν.real (Ev c) := measureReal_biUnion_finset_le C Ev
      _ ≤ ∑ _c ∈ C, 2 * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) :=
          Finset.sum_le_sum fun c hc ↦ hEv_bound c hc
      _ = (C.card : ℝ) * (2 * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2))) := by simp
      _ ≤ 2 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := by
          nlinarith [hC_card_le, Real.exp_pos (-(n : ℝ) * u / (5136 * B ^ 2))]
  · have hempty : {σ : Fin n → ℝ | swapPair σ p ∈ A} = ∅ := by
      ext σ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hmem
      refine hp ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> by_cases h1 : σ i = 1
      · simpa [swapPair, h1] using hmem.1 i
      · simpa [swapPair, h1] using hmem.2.1 i
      · simpa [swapPair, h1] using hmem.2.1 i
      · simpa [swapPair, h1] using hmem.1 i
    rw [hempty, measureReal_empty]; positivity

/-- **Györfi offset squared-loss excess-risk concentration**: under bounded labels and bounded
measurable regression class with a countable pointwise-dense subclass, the localized two-sided
deviation probability is bounded in terms of $2n$-sample empirical $L_1$ covering numbers. -/
theorem measureReal_exists_abs_offsetExcessRisk_sub_gt_le [MeasurableSpace α]
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] {B : ℝ} (hB : 0 < B) (hY : ∀ᵐ z ∂P, |z.2| ≤ B)
    {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    {ℱ : Set (α → ℝ)} (hℱ_meas : ∀ g ∈ ℱ, Measurable g) (hℱ_bdd : ∀ g ∈ ℱ, ∀ x, |g x| ≤ B)
    (hℱ_dense : HasCountablePointwiseDense ℱ)
    {n : ℕ} (hn : 1 ≤ n) {u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    (hcov : ∀ w : Fin (2 * n) → α,
      (empLpCoveringNumber 1 (u / (80 * B)) ℱ w : ℝ≥0∞) ≤ ENNReal.ofReal M) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → α × ℝ | ∃ g ∈ ℱ,
          |offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g| >
            (u + offsetPopExcessRisk P m g) / 2} ≤
      14 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · have hempty : {z : Fin n → α × ℝ | ∃ g ∈ (∅ : Set (α → ℝ)),
        |offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g| >
          (u + offsetPopExcessRisk P m g) / 2} = ∅ := by ext z; simp
    rw [hempty, measureReal_empty]; positivity
  have hM_ge_one : 1 ≤ M := by
    obtain ⟨⟨x₀, _⟩⟩ := nonempty_of_isProbabilityMeasure P
    let w₀ : Fin (2 * n) → α := fun _ ↦ x₀
    have hne0 : empLpCoveringNumber 1 (u / (80 * B)) ℱ w₀ ≠ 0 := fun h0 ↦
      Set.ne_empty_iff_nonempty.mpr ⟨g₀, hg₀⟩
        ((empLpCoveringNumber_eq_zero_iff 1 (u / (80 * B)) ℱ w₀).mp h0)
    have hpos : (1 : ℕ∞) ≤ empLpCoveringNumber 1 (u / (80 * B)) ℱ w₀ :=
      Order.one_le_iff_ne_zero.mpr hne0
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M :=
      (by exact_mod_cast hpos : (1 : ℝ≥0∞) ≤ _).trans (hcov w₀)
    simpa using (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1_le).trans_eq
      (ENNReal.toReal_ofReal hM)
  by_cases htriv : (n : ℝ) * u ≤ 10272 * B ^ 2
  · have hexp_ge : Real.exp (-2) ≤ Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) :=
      Real.exp_le_exp.mpr <|
        (le_div_iff₀ (by positivity : (0 : ℝ) < 5136 * B ^ 2)).mpr (by linarith)
    have hexp2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    have h14 : (1 : ℝ) ≤ 14 * Real.exp (-2) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos 2)]; linarith
    calc μn.real _ ≤ 1 := measureReal_le_one
      _ ≤ 14 * Real.exp (-2) := h14
      _ ≤ 14 * M * Real.exp (-2) := by nlinarith [Real.exp_pos (-2)]
      _ ≤ 14 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := by nlinarith [hM_ge_one, hexp_ge]
  push Not at htriv
  let Ωn : Set (Fin n → α × ℝ) := {z | ∀ i, |(z i).2| ≤ B}
  have hΩn_meas : MeasurableSet Ωn := measurableSet_boundedY n B
  have hΩn_compl : μn Ωnᶜ = 0 := by
    have hae : ∀ᵐ z ∂μn, ∀ i : Fin n, |(z i).2| ≤ B := ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hY
    change μn {z | ¬ ∀ i, |(z i).2| ≤ B} = 0; rwa [ae_iff] at hae
  rw [hasCountablePointwiseDense_def] at hℱ_dense
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_count, hℱ₀_dense⟩ := hℱ_dense
  have hℱ₀_ne : ℱ₀.Nonempty := let ⟨v, hv_mem, _⟩ := hℱ₀_dense g₀ hg₀; ⟨v 0, hv_mem 0⟩
  obtain ⟨gseq, hgseq_surj⟩ := hℱ₀_count.exists_eq_range hℱ₀_ne
  have hgseq_mem : ∀ k, gseq k ∈ ℱ := fun k ↦ hℱ₀_sub (hgseq_surj ▸ Set.mem_range_self k)
  have hgseq_meas : ∀ k, Measurable (gseq k) := fun k ↦ hℱ_meas (gseq k) (hgseq_mem k)
  let E1 : ℕ → Set (Fin n → α × ℝ) := fun k ↦
    {z | z ∈ Ωn ∧ (u + offsetPopExcessRisk P m (gseq k)) / 4 <
      |empH z m (gseq k) - offsetPopExcessRisk P m (gseq k)|}
  let E2 : ℕ → Set (Fin n → α × ℝ) := fun k ↦
    {z | z ∈ Ωn ∧ |empH z m (gseq k) - offsetPopExcessRisk P m (gseq k)| ≤
        (u + offsetPopExcessRisk P m (gseq k)) / 4 ∧
      (u + offsetPopExcessRisk P m (gseq k)) / 4 < |empW z m (gseq k)|}
  have htarget_sub : {z : Fin n → α × ℝ | ∃ g ∈ ℱ,
      |offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g| >
        (u + offsetPopExcessRisk P m g) / 2} ⊆ Ωnᶜ ∪ (⋃ k, E1 k) ∪ (⋃ k, E2 k) := by
    intro z hz; by_cases hzΩ : z ∈ Ωn
    · obtain ⟨g, hgℱ, hg_gt⟩ := hz
      obtain ⟨v, hv_mem, hv_lim⟩ := hℱ₀_dense g hgℱ
      have hv_pop : Tendsto (fun j ↦ offsetPopExcessRisk P m (v j)) atTop
          (𝓝 (offsetPopExcessRisk P m g)) := by
        simp_rw [offsetPopExcessRisk_def]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ 8 * B ^ 2)
          (fun j ↦ (measurable_offsetExcessLoss hm_meas
            (hℱ_meas (v j) (hℱ₀_sub (hv_mem j)))).aestronglyMeasurable)
          (integrable_const _) (fun j ↦ hY.mono fun p hp ↦ (Real.norm_eq_abs _).trans_le
            (abs_offsetExcessLoss_le (hm_bdd p.1) (hℱ_bdd (v j) (hℱ₀_sub (hv_mem j)) p.1) hp).2)
          (ae_of_all P fun p ↦ by
            simp_rw [offsetExcessLoss_apply]
            exact (((hv_lim p.1).sub tendsto_const_nhds).pow 2).sub tendsto_const_nhds)
      have hv_emp : Tendsto (fun j ↦ offsetEmpExcessRisk z m (v j)) atTop
          (𝓝 (offsetEmpExcessRisk z m g)) := by
        simp_rw [offsetEmpExcessRisk_eq_inv_mul_sum]
        refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ ?_)
        simp_rw [offsetExcessLoss_apply]
        exact (((hv_lim (z i).1).sub tendsto_const_nhds).pow 2).sub tendsto_const_nhds
      have hgap : Tendsto
          (fun j ↦ |offsetPopExcessRisk P m (v j) - offsetEmpExcessRisk z m (v j)| -
            (u + offsetPopExcessRisk P m (v j)) / 2) atTop
          (𝓝 (|offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g| -
            (u + offsetPopExcessRisk P m g) / 2)) :=
        (hv_pop.sub hv_emp).abs.sub (((tendsto_const_nhds (x := u)).add hv_pop).div_const 2)
      obtain ⟨j, hj⟩ := (hgap.eventually (Ioi_mem_nhds (sub_pos.mpr hg_gt))).exists
      obtain ⟨k, hk_eq⟩ := (hgseq_surj ▸ hv_mem j : v j ∈ Set.range gseq)
      have hgk : (u + offsetPopExcessRisk P m (gseq k)) / 2 <
          |(offsetPopExcessRisk P m (gseq k) - empH z m (gseq k)) - empW z m (gseq k)| := by
        rw [(by rw [offsetEmpExcessRisk_eq_empH_add_empW (by omega)]; ring :
          (offsetPopExcessRisk P m (gseq k) - empH z m (gseq k)) - empW z m (gseq k) =
            offsetPopExcessRisk P m (gseq k) - offsetEmpExcessRisk z m (gseq k)), hk_eq]
        exact sub_pos.mp hj
      have htri : |(offsetPopExcessRisk P m (gseq k) - empH z m (gseq k)) - empW z m (gseq k)| ≤
          |empH z m (gseq k) - offsetPopExcessRisk P m (gseq k)| + |empW z m (gseq k)| := by
        rw [abs_sub_comm (empH z m (gseq k))]; exact abs_sub _ _
      by_cases h1 : (u + offsetPopExcessRisk P m (gseq k)) / 4 <
          |empH z m (gseq k) - offsetPopExcessRisk P m (gseq k)|
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hzΩ, h1⟩))
      · push Not at h1; exact Or.inr (Set.mem_iUnion.mpr ⟨k, hzΩ, h1, by linarith⟩)
    · exact Or.inl (Or.inl hzΩ)
  have hE1_meas : ∀ k, MeasurableSet (E1 k) := fun k ↦ hΩn_meas.inter <|
    measurableSet_lt measurable_const <| continuous_abs.measurable.comp
      ((measurable_empH hm_meas (hgseq_meas k)).sub measurable_const)
  have hE2_meas : ∀ k, MeasurableSet (E2 k) := fun k ↦
    hΩn_meas.inter ((measurableSet_le (continuous_abs.measurable.comp
      ((measurable_empH hm_meas (hgseq_meas k)).sub measurable_const)) measurable_const).inter
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_empW hm_meas (hgseq_meas k)))))
  have hbound1 : μn.real (⋃ k, E1 k) ≤ 4 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := by
    let G1 : ℕ → Set (Fin n → α × ℝ) := fun k ↦
      {z' | z' ∈ Ωn ∧ |empH z' m (gseq k) - offsetPopExcessRisk P m (gseq k)| ≤
        (u + offsetPopExcessRisk P m (gseq k)) / 40}
    have hG1_meas : ∀ k, MeasurableSet (G1 k) := fun k ↦
      hΩn_meas.inter (measurableSet_le (continuous_abs.measurable.comp
        ((measurable_empH hm_meas (hgseq_meas k)).sub measurable_const)) measurable_const)
    have hG1_half : ∀ k, (1 / 2 : ℝ) ≤ μn.real (G1 k) := fun k ↦ by
      let rk := offsetPopExcessRisk P m (gseq k)
      have hrk : 0 ≤ rk := offsetPopExcessRisk_nonneg P hY hm_meas hm_bdd horth
        (hgseq_meas k) (hℱ_bdd (gseq k) (hgseq_mem k))
      have hbad := chebyshev_empH hB hY hm_meas hm_bdd horth (hgseq_meas k)
        (hℱ_bdd (gseq k) (hgseq_mem k)) hn (by linarith : 0 < (u + rk) / 40)
      have hbad_lt : μn.real {z' | (u + rk) / 40 < |empH z' m (gseq k) - rk|} ≤ 1 / 2 := by
        refine hbad.trans ?_
        have hamgm : 4 * u * rk ≤ (u + rk) ^ 2 := by nlinarith [sq_nonneg (u - rk)]
        change 4 * B ^ 2 * rk / ((n : ℝ) * ((u + rk) / 40) ^ 2) ≤ 1 / 2
        rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) * ((u + rk) / 40) ^ 2)]
        have h3 : (n : ℝ) * (4 * u * rk) ≤ (n : ℝ) * (u + rk) ^ 2 :=
          mul_le_mul_of_nonneg_left hamgm (Nat.cast_nonneg n)
        rcases eq_or_lt_of_le hrk with hr0 | hrpos
        · rw [← hr0, mul_zero]; positivity
        · nlinarith [mul_lt_mul_of_pos_right htriv hrpos]
      have hcompl_sub : (G1 k)ᶜ ⊆ Ωnᶜ ∪ {z' | (u + rk) / 40 < |empH z' m (gseq k) - rk|} := by
        intro z' hz'; by_cases h1 : z' ∈ Ωn
        · right; simp only [G1, mem_compl_iff, mem_ofPred_eq, not_and, not_le] at hz'
          exact hz' h1
        · exact Or.inl h1
      have hcompl_le : μn.real (G1 k)ᶜ ≤ 1 / 2 :=
        (measureReal_mono hcompl_sub).trans <| (measureReal_union_le _ _).trans <| by
          rw [measureReal_def, hΩn_compl]; simpa using hbad_lt
      rw [probReal_compl_eq_one_sub (hG1_meas k)] at hcompl_le; linarith
    have hsym := bound_sym_generic (P := P) hB hm_meas hm_bdd hℱ_bdd hn hu hM
      (α₀ := 4 / 9) (α₁ := 18 / 91) (K := 4) (by norm_num) (by norm_num) (by norm_num)
      hcov hgseq_mem hgseq_meas (fun f z ↦ (f z.1 - m z.1) ^ 2)
      (fun k ↦ (((hgseq_meas k).comp measurable_fst).sub
        (hm_meas.comp measurable_fst)).pow_const 2)
      (fun g c hg hc z _ ↦ by
        rw [(by ring : (g z.1 - m z.1) ^ 2 - (c z.1 - m z.1) ^ 2 =
          (g z.1 - c z.1) * (g z.1 + c z.1 - 2 * m z.1)), abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_add_sub_two_mul_le (hg z.1) (hc z.1) (hm_bdd z.1)) (abs_nonneg _))
      (fun c hc z₁ z₂ _ _ ↦ by
        have hsq : ∀ x, (c x - m x) ^ 2 ≤ 4 * B ^ 2 := fun x ↦ by
          have hd : |c x - m x| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hc x, hm_bdd x])
          rw [← sq_abs]; nlinarith [abs_nonneg (c x - m x)]
        nlinarith [hsq z₁.1, hsq z₂.1, sq_nonneg (c z₁.1 - m z₁.1), sq_nonneg (c z₂.1 - m z₂.1)])
      (by norm_num) (L := fun S ↦ 18 / 91 * (u + S))
      (measurable_const.mul (measurable_const.add measurable_id))
      (fun S gS hdif ↦ by linarith [(abs_le.mp hdif.le).1])
    refine (fubini_desymmetrization hE1_meas hG1_meas hG1_half fun k p hp ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left hsym zero_le_two).trans_eq (by ring))
    exact ⟨hp.1.1, hp.2.1, k, desym_h_algebra (empH_nonneg p.1 m (gseq k)) hu hp.1.2 hp.2.2⟩
  have hbound2 : μn.real (⋃ k, E2 k) ≤ 4 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := by
    let G2 : ℕ → Set (Fin n → α × ℝ) := fun k ↦
      {z' | z' ∈ Ωn ∧ |empH z' m (gseq k) - offsetPopExcessRisk P m (gseq k)| ≤
          (u + offsetPopExcessRisk P m (gseq k)) / 4 ∧
        |empW z' m (gseq k)| ≤ (u + offsetPopExcessRisk P m (gseq k)) / 20}
    have hG2_meas : ∀ k, MeasurableSet (G2 k) := fun k ↦
      hΩn_meas.inter ((measurableSet_le (continuous_abs.measurable.comp
        ((measurable_empH hm_meas (hgseq_meas k)).sub measurable_const)) measurable_const).inter
        (measurableSet_le
          (continuous_abs.measurable.comp (measurable_empW hm_meas (hgseq_meas k)))
          measurable_const))
    have hG2_half : ∀ k, (1 / 2 : ℝ) ≤ μn.real (G2 k) := fun k ↦ by
      let rk := offsetPopExcessRisk P m (gseq k)
      have hrk : 0 ≤ rk := offsetPopExcessRisk_nonneg P hY hm_meas hm_bdd horth
        (hgseq_meas k) (hℱ_bdd (gseq k) (hgseq_mem k))
      have hb1 := chebyshev_empH hB hY hm_meas hm_bdd horth (hgseq_meas k)
        (hℱ_bdd (gseq k) (hgseq_mem k)) hn (by linarith : 0 < (u + rk) / 4)
      have hb2 := chebyshev_empW hB hY hm_meas hm_bdd horth (hgseq_meas k)
        (hℱ_bdd (gseq k) (hgseq_mem k)) hn (by linarith : 0 < (u + rk) / 20)
      have hbad_sum : μn.real {z' | (u + rk) / 4 < |empH z' m (gseq k) - rk|} +
            μn.real {z' | (u + rk) / 20 < |empW z' m (gseq k)|} ≤ 1 / 2 := by
        refine (add_le_add hb1 hb2).trans ?_
        have hamgm : 4 * u * rk ≤ (u + rk) ^ 2 := by nlinarith [sq_nonneg (u - rk)]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hur_ne : u + rk ≠ 0 := by linarith
        change 4 * B ^ 2 * rk / ((n : ℝ) * ((u + rk) / 4) ^ 2) +
          16 * B ^ 2 * rk / ((n : ℝ) * ((u + rk) / 20) ^ 2) ≤ 1 / 2
        rw [(by field_simp; ring : 4 * B ^ 2 * rk / ((n : ℝ) * ((u + rk) / 4) ^ 2) +
              16 * B ^ 2 * rk / ((n : ℝ) * ((u + rk) / 20) ^ 2) =
              6464 * B ^ 2 * rk / ((n : ℝ) * (u + rk) ^ 2)),
            div_le_iff₀ (by positivity : 0 < (n : ℝ) * (u + rk) ^ 2)]
        have h3 : (n : ℝ) * (4 * u * rk) ≤ (n : ℝ) * (u + rk) ^ 2 :=
          mul_le_mul_of_nonneg_left hamgm (Nat.cast_nonneg n)
        rcases eq_or_lt_of_le hrk with hr0 | hrpos
        · rw [← hr0, mul_zero]; positivity
        · nlinarith [mul_lt_mul_of_pos_right htriv hrpos]
      have hcompl_sub : (G2 k)ᶜ ⊆ Ωnᶜ ∪ {z' | (u + rk) / 4 < |empH z' m (gseq k) - rk|} ∪
          {z' | (u + rk) / 20 < |empW z' m (gseq k)|} := by
        intro z' hz'; by_cases h1 : z' ∈ Ωn
        · by_cases h2 : |empH z' m (gseq k) - rk| ≤ (u + rk) / 4
          · right; simp only [G2, mem_compl_iff, mem_ofPred_eq, not_and, not_le] at hz'
            exact hz' h1 h2
          · exact Or.inl (Or.inr (not_le.mp h2))
        · exact Or.inl (Or.inl h1)
      have hcompl_le : μn.real (G2 k)ᶜ ≤ 1 / 2 :=
        (measureReal_mono hcompl_sub).trans <| (measureReal_union_le _ _).trans <|
          (add_le_add (measureReal_union_le _ _) le_rfl).trans <| by
            rw [measureReal_def, hΩn_compl]; simpa using hbad_sum
      rw [probReal_compl_eq_one_sub (hG2_meas k)] at hcompl_le; linarith
    have hsym := bound_sym_generic (P := P) hB hm_meas hm_bdd hℱ_bdd hn hu hM
      (α₀ := 13 / 40) (α₁ := 4 / 25) (K := 32) (by norm_num) (by norm_num) (by norm_num)
      hcov hgseq_mem hgseq_meas (fun f z ↦ 2 * (f z.1 - m z.1) * (m z.1 - z.2))
      (fun k ↦ (measurable_const.mul (((hgseq_meas k).comp measurable_fst).sub
        (hm_meas.comp measurable_fst))).mul ((hm_meas.comp measurable_fst).sub measurable_snd))
      (fun g c _ _ z hz ↦ by
        rw [(by ring : 2 * (g z.1 - m z.1) * (m z.1 - z.2) - 2 * (c z.1 - m z.1) * (m z.1 - z.2) =
          2 * (m z.1 - z.2) * (g z.1 - c z.1)), abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hmz : |m z.1 - z.2| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hm_bdd z.1])
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      (fun c _ z₁ z₂ hz₁ hz₂ ↦ by
        have hw : ∀ z : α × ℝ, |z.2| ≤ B →
            (2 * (c z.1 - m z.1) * (m z.1 - z.2)) ^ 2 ≤ 16 * B ^ 2 * (c z.1 - m z.1) ^ 2 :=
          fun z hz ↦ by
            have hmz : |m z.1 - z.2| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hm_bdd z.1])
            have hsq : (m z.1 - z.2) ^ 2 ≤ 4 * B ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (m z.1 - z.2)]
            nlinarith [sq_nonneg (c z.1 - m z.1)]
        nlinarith [hw z₁ hz₁, hw z₂ hz₂, sq_nonneg (2 * (c z₁.1 - m z₁.1) * (m z₁.1 - z₁.2) +
          2 * (c z₂.1 - m z₂.1) * (m z₂.1 - z₂.2))])
      (by norm_num) (L := fun S ↦ u / 5 + 4 / 25 * (S - u / 4))
      (measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const)))
      (fun S gS hdif ↦ by linarith [(abs_le.mp hdif.le).1])
    refine (fubini_desymmetrization hE2_meas hG2_meas hG2_half fun k p hp ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left hsym zero_le_two).trans_eq (by ring))
    exact ⟨hp.1.1, hp.2.1, k, desym_w_algebra hp.1.2.1 hp.2.2.1 hp.1.2.2 hp.2.2.2⟩
  calc μn.real {z : Fin n → α × ℝ | ∃ g ∈ ℱ,
          |offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g| >
            (u + offsetPopExcessRisk P m g) / 2}
      ≤ μn.real Ωnᶜ + μn.real (⋃ k, E1 k) + μn.real (⋃ k, E2 k) :=
        (measureReal_mono htarget_sub).trans <| (measureReal_union_le _ _).trans <|
          add_le_add (measureReal_union_le _ _) le_rfl
    _ = μn.real (⋃ k, E1 k) + μn.real (⋃ k, E2 k) := by rw [measureReal_def, hΩn_compl]; simp
    _ ≤ 4 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) +
          4 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := add_le_add hbound1 hbound2
    _ ≤ 14 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := by
        nlinarith [show 0 ≤ M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) by positivity]

/-- Ergonomic `toNat`-form of `measureReal_exists_abs_offsetExcessRisk_sub_gt_le`. -/
theorem measureReal_exists_abs_offsetExcessRisk_sub_gt_le_of_toNat [MeasurableSpace α]
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] {B : ℝ} (hB : 0 < B) (hY : ∀ᵐ z ∂P, |z.2| ≤ B)
    {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    {ℱ : Set (α → ℝ)} (hℱ_meas : ∀ g ∈ ℱ, Measurable g) (hℱ_bdd : ∀ g ∈ ℱ, ∀ x, |g x| ≤ B)
    (hℱ_dense : HasCountablePointwiseDense ℱ)
    {n : ℕ} (hn : 1 ≤ n) {u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    (hcov_fin : ∀ w : Fin (2 * n) → α, empLpCoveringNumber 1 (u / (80 * B)) ℱ w ≠ ⊤)
    (hcov_le : ∀ w : Fin (2 * n) → α,
      ((empLpCoveringNumber 1 (u / (80 * B)) ℱ w).toNat : ℝ) ≤ M) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → α × ℝ | ∃ g ∈ ℱ,
          |offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g| >
            (u + offsetPopExcessRisk P m g) / 2} ≤
      14 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := by
  refine measureReal_exists_abs_offsetExcessRisk_sub_gt_le P hB hY hm_meas hm_bdd horth
    hℱ_meas hℱ_bdd hℱ_dense hn hu hM fun w ↦ ?_
  rw [← ENat.natCast_toNat (hcov_fin w), ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hcov_le w)

/-- One-sided lower-tail offset excess-risk concentration for
$R_{P, m}(g) - 2 \hat{R}_{z, m}(g) > u$. -/
theorem measureReal_exists_offsetPop_sub_two_emp_gt_le [MeasurableSpace α]
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] {B : ℝ} (hB : 0 < B) (hY : ∀ᵐ z ∂P, |z.2| ≤ B)
    {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    {ℱ : Set (α → ℝ)} (hℱ_meas : ∀ g ∈ ℱ, Measurable g) (hℱ_bdd : ∀ g ∈ ℱ, ∀ x, |g x| ≤ B)
    (hℱ_dense : HasCountablePointwiseDense ℱ)
    {n : ℕ} (hn : 1 ≤ n) {u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    (hcov : ∀ w : Fin (2 * n) → α,
      (empLpCoveringNumber 1 (u / (80 * B)) ℱ w : ℝ≥0∞) ≤ ENNReal.ofReal M) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → α × ℝ | ∃ g ∈ ℱ,
          offsetPopExcessRisk P m g - 2 * offsetEmpExcessRisk z m g > u} ≤
      14 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := by
  refine (measureReal_mono ?_).trans
    (measureReal_exists_abs_offsetExcessRisk_sub_gt_le P hB hY hm_meas hm_bdd horth
      hℱ_meas hℱ_bdd hℱ_dense hn hu hM hcov)
  rintro z ⟨g, hg, _⟩
  exact ⟨g, hg, (show (u + offsetPopExcessRisk P m g) / 2 <
    offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g by linarith).trans_le (le_abs_self _)⟩

/-- One-sided upper-tail offset excess-risk concentration for
$\hat{R}_{z, m}(g) - 2 R_{P, m}(g) > u$. -/
theorem measureReal_exists_offsetEmp_sub_two_pop_gt_le [MeasurableSpace α]
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] {B : ℝ} (hB : 0 < B) (hY : ∀ᵐ z ∂P, |z.2| ≤ B)
    {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    {ℱ : Set (α → ℝ)} (hℱ_meas : ∀ g ∈ ℱ, Measurable g) (hℱ_bdd : ∀ g ∈ ℱ, ∀ x, |g x| ≤ B)
    (hℱ_dense : HasCountablePointwiseDense ℱ)
    {n : ℕ} (hn : 1 ≤ n) {u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    (hcov : ∀ w : Fin (2 * n) → α,
      (empLpCoveringNumber 1 (u / (80 * B)) ℱ w : ℝ≥0∞) ≤ ENNReal.ofReal M) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → α × ℝ | ∃ g ∈ ℱ,
          offsetEmpExcessRisk z m g - 2 * offsetPopExcessRisk P m g > u} ≤
      14 * M * Real.exp (-(n : ℝ) * u / (5136 * B ^ 2)) := by
  refine (measureReal_mono ?_).trans
    (measureReal_exists_abs_offsetExcessRisk_sub_gt_le P hB hY hm_meas hm_bdd horth
      hℱ_meas hℱ_bdd hℱ_dense hn hu hM hcov)
  rintro z ⟨g, hg, hgt⟩
  have hpop := offsetPopExcessRisk_nonneg P hY hm_meas hm_bdd horth (hℱ_meas g hg) (hℱ_bdd g hg)
  exact ⟨g, hg, (show (u + offsetPopExcessRisk P m g) / 2 <
    offsetEmpExcessRisk z m g - offsetPopExcessRisk P m g by linarith).trans_le
      (by rw [abs_sub_comm]; exact le_abs_self _)⟩

end Concentration

/-! ### 4. Integrated Tail Expectation Bound -/

section Expectation

variable {α : Type*}

/-- Integrated tail expectation bound via the layer-cake formula: any nonnegative integrable
random variable $W$ whose tail above $u_0 > 0$ is almost surely controlled by the localized offset
squared-loss excess-risk event satisfies
$\mathbb{E}[W] \le u_0 + \frac{14 \cdot 5136 B^2}{n} M \exp(-n u_0 / (5136 B^2))$. -/
theorem integral_le_of_offsetExcessRisk_tail [MeasurableSpace α]
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] {B : ℝ} (hB : 0 < B) (hY : ∀ᵐ z ∂P, |z.2| ≤ B)
    {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    {ℱ : Set (α → ℝ)} (hℱ_meas : ∀ g ∈ ℱ, Measurable g) (hℱ_bdd : ∀ g ∈ ℱ, ∀ x, |g x| ≤ B)
    (hℱ_dense : HasCountablePointwiseDense ℱ)
    {n : ℕ} (hn : 1 ≤ n) {u₀ M : ℝ} (hu₀ : 0 < u₀) (hM : 0 ≤ M)
    (hcov : ∀ w : Fin (2 * n) → α,
      (empLpCoveringNumber 1 (u₀ / (80 * B)) ℱ w : ℝ≥0∞) ≤ ENNReal.ofReal M)
    {W : (Fin n → α × ℝ) → ℝ} (hW_int : Integrable W (Measure.pi fun _ : Fin n ↦ P))
    (hW_nn : 0 ≤ᵐ[Measure.pi fun _ : Fin n ↦ P] W)
    (hW_tail : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P), ∀ u ≥ u₀, W z > u →
      ∃ g ∈ ℱ, |offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g| >
        (u + offsetPopExcessRisk P m g) / 2) :
    ∫ z, W z ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      u₀ + (14 * 5136 * B ^ 2 / (n : ℝ)) * M * Real.exp (-(n : ℝ) * u₀ / (5136 * B ^ 2)) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  let tail : ℝ → ℝ := fun u ↦ μn.real {z | u < W z}
  let c : ℝ := (n : ℝ) / (5136 * B ^ 2)
  have hc_pos : 0 < c := by positivity
  have htail_anti : Antitone tail := fun _ _ hle ↦
    measureReal_mono fun _ hz ↦ lt_of_le_of_lt hle hz
  have htail_meas : Measurable tail := htail_anti.measurable
  have htail_bound : ∀ u ≥ u₀, tail u ≤ 14 * M * Real.exp (-c * u) := fun u hu ↦ by
    have hcov_u : ∀ w : Fin (2 * n) → α,
        (empLpCoveringNumber 1 (u / (80 * B)) ℱ w : ℝ≥0∞) ≤ ENNReal.ofReal M := fun w ↦ by
      have hanti : (empLpCoveringNumber 1 (u / (80 * B)) ℱ w : ℝ≥0∞) ≤
          empLpCoveringNumber 1 (u₀ / (80 * B)) ℱ w := by
        exact_mod_cast empLpCoveringNumber_anti_eps 1
          (div_le_div_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ 80 * B)) ℱ w
      exact hanti.trans (hcov w)
    let Nset : Set (Fin n → α × ℝ) := {z | ¬ (∀ u' ≥ u₀, W z > u' →
      ∃ g ∈ ℱ, |offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g| >
        (u' + offsetPopExcessRisk P m g) / 2)}
    have hae_null : μn Nset = 0 := by rwa [ae_iff] at hW_tail
    have hsub : {z | u < W z} ⊆ Nset ∪
        {z | ∃ g ∈ ℱ, |offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g| >
          (u + offsetPopExcessRisk P m g) / 2} := fun z hz ↦ by
      by_cases hN : z ∈ Nset
      · exact Or.inl hN
      · right; simp only [Nset, mem_ofPred_eq, not_not] at hN; exact hN u hu hz
    have hmeas_le : tail u ≤ μn.real {z | ∃ g ∈ ℱ,
        |offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g| >
          (u + offsetPopExcessRisk P m g) / 2} :=
      (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <| by
        rw [measureReal_def, hae_null]; simp
    exact hmeas_le.trans <| (measureReal_exists_abs_offsetExcessRisk_sub_gt_le P hB hY hm_meas
      hm_bdd horth hℱ_meas hℱ_bdd hℱ_dense hn (hu₀.trans_le hu) hM hcov_u).trans_eq
      (by congr 2; dsimp [c]; ring)
  have htail_int_Ioc : IntegrableOn tail (Set.Ioc 0 u₀) volume :=
    Integrable.of_bound htail_meas.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hexp_int_Ioi : IntegrableOn (fun u ↦ Real.exp (-c * u)) (Set.Ioi u₀) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) u₀
  have htail_int_Ioi : IntegrableOn tail (Set.Ioi u₀) volume :=
    (hexp_int_Ioi.const_mul (14 * M)).mono' htail_meas.aestronglyMeasurable <|
      (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact htail_bound u hu.le
  rw [hW_int.integral_eq_integral_meas_lt hW_nn, (Set.Ioc_union_Ioi_eq_Ioi hu₀.le).symm,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi htail_int_Ioc htail_int_Ioi]
  have hpart1 : ∫ u in Set.Ioc (0 : ℝ) u₀, tail u ≤ u₀ :=
    (setIntegral_mono_on htail_int_Ioc (integrableOn_const (by simp)) measurableSet_Ioc
      fun _ _ ↦ measureReal_le_one).trans_eq <| by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal hu₀.le]
  have hexp_eval : ∫ u in Set.Ioi u₀, Real.exp (-c * u) = c⁻¹ * Real.exp (-c * u₀) := by
    have hderiv : ∀ u ∈ Set.Ioi u₀,
        HasDerivAt (fun t ↦ -c⁻¹ * Real.exp (-c * t)) (Real.exp (-c * u)) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun t ↦ -c * t) (-c) u := by
        simpa using (hasDerivAt_id u).const_mul (-c)
      have hd3 := ((Real.hasDerivAt_exp (-c * u)).comp u hd1).const_mul (-c⁻¹)
      rwa [show -c⁻¹ * (Real.exp (-c * u) * -c) = Real.exp (-c * u) by field_simp [hc_pos.ne']]
        at hd3
    have hcont : ContinuousWithinAt (fun t ↦ -c⁻¹ * Real.exp (-c * t)) (Set.Ici u₀) u₀ :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
        |>.continuousWithinAt
    have hlim : Tendsto (fun t ↦ -c⁻¹ * Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) tendsto_id)).const_mul (-c⁻¹)
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun _ _ ↦ (Real.exp_pos _).le) hlim]
    ring
  have hpart2 : ∫ u in Set.Ioi u₀, tail u ≤
      (14 * 5136 * B ^ 2 / (n : ℝ)) * M * Real.exp (-(n : ℝ) * u₀ / (5136 * B ^ 2)) :=
    (setIntegral_mono_on htail_int_Ioi (hexp_int_Ioi.const_mul (14 * M)) measurableSet_Ioi
      fun u hu ↦ htail_bound u hu.le).trans_eq <| by
        rw [integral_const_mul, hexp_eval,
          (by dsimp [c]; ring : -c * u₀ = -(n : ℝ) * u₀ / (5136 * B ^ 2))]
        dsimp [c]; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have : B ≠ 0 := hB.ne'; field_simp
  exact add_le_add hpart1 hpart2

/-- Ergonomic `toNat`-form of `integral_le_of_offsetExcessRisk_tail`. -/
theorem integral_le_of_offsetExcessRisk_tail_of_toNat [MeasurableSpace α]
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] {B : ℝ} (hB : 0 < B) (hY : ∀ᵐ z ∂P, |z.2| ≤ B)
    {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ B)
    (horth : ∀ h : α → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - m z.1) * h z.1 ∂P = 0)
    {ℱ : Set (α → ℝ)} (hℱ_meas : ∀ g ∈ ℱ, Measurable g) (hℱ_bdd : ∀ g ∈ ℱ, ∀ x, |g x| ≤ B)
    (hℱ_dense : HasCountablePointwiseDense ℱ)
    {n : ℕ} (hn : 1 ≤ n) {u₀ M : ℝ} (hu₀ : 0 < u₀) (hM : 0 ≤ M)
    (hcov_fin : ∀ w : Fin (2 * n) → α, empLpCoveringNumber 1 (u₀ / (80 * B)) ℱ w ≠ ⊤)
    (hcov_le : ∀ w : Fin (2 * n) → α,
      ((empLpCoveringNumber 1 (u₀ / (80 * B)) ℱ w).toNat : ℝ) ≤ M)
    {W : (Fin n → α × ℝ) → ℝ} (hW_int : Integrable W (Measure.pi fun _ : Fin n ↦ P))
    (hW_nn : 0 ≤ᵐ[Measure.pi fun _ : Fin n ↦ P] W)
    (hW_tail : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P), ∀ u ≥ u₀, W z > u →
      ∃ g ∈ ℱ, |offsetPopExcessRisk P m g - offsetEmpExcessRisk z m g| >
        (u + offsetPopExcessRisk P m g) / 2) :
    ∫ z, W z ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      u₀ + (14 * 5136 * B ^ 2 / (n : ℝ)) * M * Real.exp (-(n : ℝ) * u₀ / (5136 * B ^ 2)) := by
  refine integral_le_of_offsetExcessRisk_tail P hB hY hm_meas hm_bdd horth
    hℱ_meas hℱ_bdd hℱ_dense hn hu₀ hM (fun w ↦ ?_) hW_int hW_nn hW_tail
  rw [← ENat.natCast_toNat (hcov_fin w), ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hcov_le w)

end Expectation

/-! ### 5. Non-Vacuity and Bernstein Variance Witnesses -/

section Witnesses

/-- Truncated linear regression witness on $\mathbb{R}$: under $X \sim \frac{1}{2}(\delta_{-1} +
\delta_{+1})$, $Y \equiv 0$, $B = 1$, $m \equiv 0$, the class $\{x \mapsto T_1(cx) : c \in [-1,
1]\}$ satisfies every hypothesis of the localized concentration and expectation bounds with
$R_{P, 0}(x \mapsto T_1(cx)) = c^2$ and covering bound $M = 8 (960 / u_0)^4$ for $u_0 \in (0,
160]$. -/
theorem exists_offsetSquaredLoss_linear_witness :
    Nontrivial ℝ ∧
      let P : Measure (ℝ × ℝ) := TauCeti.Probability.rademacherMeasure.prod (Measure.dirac 0)
      let ℱ : Set (ℝ → ℝ) := (fun c x ↦ truncBeta 1 (c * x)) '' Set.Icc (-1 : ℝ) 1
      IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, |z.2| ≤ 1) ∧
      (∀ h : ℝ → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
        ∫ z, (z.2 - (0 : ℝ → ℝ) z.1) * h z.1 ∂P = 0) ∧
      (∀ g ∈ ℱ, Measurable g) ∧ (∀ g ∈ ℱ, ∀ x, |g x| ≤ 1) ∧ HasCountablePointwiseDense ℱ ∧
      (∀ c ∈ Set.Icc (-1 : ℝ) 1, offsetPopExcessRisk P 0 (fun x ↦ truncBeta 1 (c * x)) = c ^ 2) ∧
      (∀ {n : ℕ} {u₀ : ℝ}, 1 ≤ n → 0 < u₀ → u₀ ≤ 160 → ∀ w : Fin (2 * n) → ℝ,
        (empLpCoveringNumber 1 (u₀ / (80 * 1)) ℱ w : ℝ≥0∞) ≤
          ENNReal.ofReal (8 * (960 / u₀) ^ 4)) := by
  let P : Measure (ℝ × ℝ) := TauCeti.Probability.rademacherMeasure.prod (Measure.dirac 0)
  let ℱ : Set (ℝ → ℝ) := (fun c x ↦ truncBeta 1 (c * x)) '' Set.Icc (-1 : ℝ) 1
  have hz0 : ∀ᵐ z ∂P, z.2 = 0 :=
    (measurePreserving_snd (μ := TauCeti.Probability.rademacherMeasure)
      (ν := Measure.dirac 0)).quasiMeasurePreserving.ae
      ((ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl)
  have hY : ∀ᵐ z ∂P, |z.2| ≤ 1 := hz0.mono fun _ hz ↦ by simp [hz]
  have horth : ∀ h : ℝ → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ z, (z.2 - (0 : ℝ → ℝ) z.1) * h z.1 ∂P = 0 := fun h _ _ ↦ by
    rw [integral_congr_ae (hz0.mono fun _ hz ↦ by simp [hz] :
      (fun z : ℝ × ℝ ↦ (z.2 - (0 : ℝ → ℝ) z.1) * h z.1) =ᵐ[P] fun _ ↦ (0 : ℝ)), integral_zero]
  have hℱ_meas : ∀ g ∈ ℱ, Measurable g := by
    rintro _ ⟨c, _, rfl⟩; exact (measurable_truncBeta 1).comp (measurable_const.mul measurable_id)
  have hℱ_bdd : ∀ g ∈ ℱ, ∀ x, |g x| ≤ 1 := by
    rintro _ ⟨c, _, rfl⟩ x; exact abs_truncBeta_le zero_le_one (c * x)
  have hℱ_dense : HasCountablePointwiseDense ℱ :=
    hasCountablePointwiseDense_image_of_continuous (Set.Icc (-1 : ℝ) 1)
      (fun c x ↦ truncBeta 1 (c * x)) fun _ ↦
        (continuous_truncBeta 1).comp (continuous_id.mul continuous_const)
  have hpop : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      offsetPopExcessRisk P 0 (fun x ↦ truncBeta 1 (c * x)) = c ^ 2 := by
    intro c hc
    rw [offsetPopExcessRisk_eq_integral_sq P (B := 1) hY
      (m := (0 : ℝ → ℝ)) (g := fun x ↦ truncBeta 1 (c * x)) measurable_const (fun _ ↦ by simp)
      horth ((measurable_truncBeta 1).comp (measurable_const.mul measurable_id))
      (fun x ↦ abs_truncBeta_le zero_le_one (c * x))]
    have hint : Integrable (fun z : ℝ × ℝ ↦ (truncBeta 1 (c * z.1)) ^ 2) P :=
      Integrable.of_bound ((((measurable_truncBeta 1).comp
        (measurable_const.mul measurable_fst)).pow_const 2).aestronglyMeasurable) 1
        (ae_of_all P fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          nlinarith [abs_truncBeta_le zero_le_one (c * z.1), abs_nonneg (truncBeta 1 (c * z.1))])
    simp_rw [Pi.zero_apply, sub_zero]
    rw [integral_prod _ hint]; simp only [integral_dirac]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    have hc_abs : |c| ≤ 1 := abs_le.mpr hc
    rw [show truncBeta 1 (c * (-1)) = -c by
          rw [truncBeta_eq_self (by simpa [abs_mul] using hc_abs)]; ring,
        show truncBeta 1 (c * 1) = c by rw [truncBeta_eq_self (by simpa using hc_abs)]; ring]
    simp [smul_eq_mul]; ring
  have hcov : ∀ {n : ℕ} {u₀ : ℝ}, 1 ≤ n → 0 < u₀ → u₀ ≤ 160 → ∀ w : Fin (2 * n) → ℝ,
      (empLpCoveringNumber 1 (u₀ / (80 * 1)) ℱ w : ℝ≥0∞) ≤
        ENNReal.ofReal (8 * (960 / u₀) ^ 4) := by
    intro n u₀ _ hu₀ hu₀_le w
    have hsub : ℱ ⊆ truncBetaFun 1 '' affineRealClass := by
      rintro _ ⟨c, _, rfl⟩
      exact ⟨fun x ↦ c * x + 0, mem_affineRealClass_iff.mpr ⟨c, 0, rfl⟩,
        funext fun x ↦ by simp [truncBetaFun_apply]⟩
    have hph := empLpCoveringNumber_truncBetaFun_affineRealClass_le
      (β := 1) (p := 1) (ε := u₀ / (80 * 1)) zero_lt_one le_rfl (by positivity) (by linarith) w
    have hle_aff :
        (empLpCoveringNumber 1 (u₀ / (80 * 1)) (truncBetaFun 1 '' affineRealClass) w : ℝ≥0∞) ≤
          ENNReal.ofReal (8 * (960 / u₀) ^ 4) := by
      rw [← (by rw [Real.rpow_one]; field_simp [hu₀.ne']; ring :
            8 * (6 * (2 * 1 / (u₀ / (80 * 1))) ^ (1 : ℝ)) ^ 4 = 8 * (960 / u₀) ^ 4),
          ← ENat.natCast_toNat hph.1, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hph.2
    exact (by exact_mod_cast empLpCoveringNumber_mono_set 1 (u₀ / (80 * 1)) hsub w :
      (empLpCoveringNumber 1 (u₀ / (80 * 1)) ℱ w : ℝ≥0∞) ≤ _).trans hle_aff
  exact ⟨inferInstance, inferInstance, hY, horth, hℱ_meas, hℱ_bdd, hℱ_dense, hpop, hcov⟩

/-- Non-degenerate Rademacher noise witness for the Bernstein self-bounding variance inequality:
under $X \equiv 0$, $Y \sim \frac{1}{2}(\delta_{-1} + \delta_{+1})$, $B = 1$, $m \equiv 0$, and
$g \equiv 1$, one has $R_{P, 0}(g) = 1$, $\mathbb{E}[\ell_{0, g}^2] = 5$, and
$4 = \mathrm{Var}_P(\ell_{0, g}) < 5 \le 16 B^2 R_{P, 0}(g) = 16$. -/
theorem exists_offsetSquaredLoss_rademacher_variance_witness :
    Nontrivial ℝ ∧
      let P : Measure (ℝ × ℝ) := (Measure.dirac 0).prod TauCeti.Probability.rademacherMeasure
      IsProbabilityMeasure P ∧ offsetPopExcessRisk P 0 (fun _ ↦ 1) = 1 ∧
      (∫ z, (offsetExcessLoss 0 (fun _ ↦ 1) z) ^ 2 ∂P) = 5 ∧
      Var[offsetExcessLoss 0 (fun _ ↦ 1); P] = 4 ∧
      Var[offsetExcessLoss 0 (fun _ ↦ 1); P] < ∫ z, (offsetExcessLoss 0 (fun _ ↦ 1) z) ^ 2 ∂P ∧
      ∫ z, (offsetExcessLoss 0 (fun _ ↦ 1) z) ^ 2 ∂P ≤
        16 * (1 : ℝ) ^ 2 * offsetPopExcessRisk P 0 (fun _ ↦ 1) := by
  let P : Measure (ℝ × ℝ) := (Measure.dirac 0).prod TauCeti.Probability.rademacherMeasure
  let f : ℝ × ℝ → ℝ := offsetExcessLoss 0 (fun _ ↦ 1)
  have hf_eq : ∀ z : ℝ × ℝ, f z = 1 - 2 * z.2 := fun z ↦ by
    dsimp [f]; rw [offsetExcessLoss_apply]; simp; ring
  have hY : ∀ᵐ z ∂P, |z.2| ≤ 1 := by
    have hae : ∀ᵐ y ∂TauCeti.Probability.rademacherMeasure, |y| ≤ 1 := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id] with y hy
      rcases hy with rfl | rfl <;> norm_num
    exact (measurePreserving_snd (μ := Measure.dirac (0 : ℝ))
      (ν := TauCeti.Probability.rademacherMeasure)).quasiMeasurePreserving.ae hae
  have hf_int : Integrable f P := integrable_offsetExcessLoss P (B := 1) hY measurable_const
    (fun _ ↦ by simp) measurable_const (fun _ ↦ by simp)
  have hf2_int : Integrable (fun z ↦ (f z) ^ 2) P := integrable_sq_offsetExcessLoss P (B := 1) hY
    measurable_const (fun _ ↦ by simp) measurable_const (fun _ ↦ by simp)
  have hf_mean_int : ∫ z, f z ∂P = 1 := by
    rw [integral_prod _ hf_int, integral_dirac]
    simp_rw [hf_eq, TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have hf_mean : offsetPopExcessRisk P 0 (fun _ ↦ 1) = 1 := by
    rw [offsetPopExcessRisk_def]; exact hf_mean_int
  have hf_sq : ∫ z, (f z) ^ 2 ∂P = 5 := by
    rw [integral_prod _ hf2_int, integral_dirac]
    simp_rw [hf_eq, TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have hf_meas : Measurable f := measurable_offsetExcessLoss measurable_const measurable_const
  have hf_var : Var[f; P] = 4 := by
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mpr hf2_int)]
    change ∫ z, (f z) ^ 2 ∂P - (∫ z, f z ∂P) ^ 2 = 4
    rw [hf_sq, hf_mean_int]; norm_num
  refine ⟨inferInstance, inferInstance, hf_mean, hf_sq, hf_var, ?_, ?_⟩ <;>
    linarith [hf_mean, hf_sq, hf_var]

end Witnesses

end ProbabilityTheory
