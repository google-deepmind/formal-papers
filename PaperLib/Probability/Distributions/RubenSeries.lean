module

public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Ruben's Gamma-Mixture Series, Generating Function, and Analytic Density

This module defines the coefficients and gamma-mixture series in Ruben's (1962) representation of
positive-definite Gaussian quadratic forms and develops their analytic convergence theory:

1. **Definitions** (`ProbabilityTheory.rubenC`, `ProbabilityTheory.rubenA0`,
   `ProbabilityTheory.rubenB`, `ProbabilityTheory.rubenA`, `ProbabilityTheory.rubenPDFReal`,
   `ProbabilityTheory.rubenPDF`): contraction factors $c_i = 1 - \beta / \lambda_i$, leading weight
   $a_0$, recurrence sequences $b_k, a_k$, and the gamma-series density $\sum_{k=0}^\infty a_k
   f_{\mathrm{Gamma}(|\iota|/2 + k, 1/(2\beta))}$, together with boundary values on $(-\infty, 0]$.
2. **Analytic theory**: holomorphic generating function $A(u)$ on a disk $|u| < R$ with $R > 1$,
   its differential recurrence $2 u A'(u) = A(u) B(u)$, exponential convergence of $|a_k|$, unit
   normalization $\sum_{k=0}^\infty a_k = 1$, closed-form generating series on $(-R, R)$, pointwise
   absolute convergence of the gamma series, continuity on $(0, \infty)$, and Borel measurability.

The distributional identification proving `rubenPDFReal ≥ 0` and equating the law of
$c_0 + \sum_i \lambda_i (Y_i + \eta_i)^2$ with `volume.withDensity (rubenPDF β lam η)` is
developed in `PaperLib.Probability.Distributions.RubenQuadraticForm`.

## Main declarations

* `ProbabilityTheory.rubenC`, `ProbabilityTheory.rubenC_def`, `ProbabilityTheory.rubenA0`,
  `ProbabilityTheory.rubenA0_def`, `ProbabilityTheory.rubenA0_nonneg`,
  `ProbabilityTheory.rubenA0_pos`, `ProbabilityTheory.rubenB`, `ProbabilityTheory.rubenB_zero`,
  `ProbabilityTheory.rubenB_succ`, `ProbabilityTheory.rubenA`, `ProbabilityTheory.rubenA_zero`,
  `ProbabilityTheory.rubenA_succ`.
* `ProbabilityTheory.rubenPDFReal`, `ProbabilityTheory.rubenPDFReal_def`,
  `ProbabilityTheory.rubenPDF`, `ProbabilityTheory.rubenPDF_def`,
  `ProbabilityTheory.rubenPDFReal_eq_zero_of_neg`, `ProbabilityTheory.rubenPDF_eq_zero_of_neg`,
  `ProbabilityTheory.rubenPDFReal_eq_zero_of_nonpos`,
  `ProbabilityTheory.rubenPDFReal_zero_of_card_eq_two`.
* `ProbabilityTheory.exists_one_lt_summable_abs_rubenA_mul_pow`,
  `ProbabilityTheory.summable_abs_rubenA`, `ProbabilityTheory.summable_rubenA`,
  `ProbabilityTheory.exists_one_lt_hasSum_rubenA_mul_pow_real`,
  `ProbabilityTheory.tsum_rubenA_eq_one`.
* `ProbabilityTheory.summable_abs_rubenA_mul_gammaPDFReal`,
  `ProbabilityTheory.continuousOn_rubenPDFReal`, `ProbabilityTheory.measurable_rubenPDFReal`,
  `ProbabilityTheory.measurable_rubenPDF`.

## References

* Ruyi Teng, Dan Wang, Wei Chen, Yulong Gao, *Quadratic Truncated Random Return in
  Distributional LQR: Positive Definiteness, Density, and Log-Concavity*, arXiv:2510.23332
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory

section Definitions

variable {ι : Type*}

/-- Ruben expansion contraction factor $c_i = 1 - \beta / \lambda_i$. -/
def rubenC (β : ℝ) (lam : ι → ℝ) (i : ι) : ℝ :=
  1 - β / lam i

/-- Defining formula for `ProbabilityTheory.rubenC`. -/
theorem rubenC_def (β : ℝ) (lam : ι → ℝ) (i : ι) :
    rubenC β lam i = 1 - β / lam i := by
  unfold rubenC
  rfl

variable [Fintype ι]

/-- Leading coefficient $a_0 = \exp(-\tfrac{1}{2}\sum_i \eta_i^2)\prod_i \sqrt{\beta/\lambda_i}$
in Ruben's gamma-mixture expansion. -/
def rubenA0 (β : ℝ) (lam η : ι → ℝ) : ℝ :=
  Real.exp (-(∑ i, η i ^ 2) / 2) * ∏ i, Real.sqrt (β / lam i)

/-- Defining formula for `ProbabilityTheory.rubenA0`. -/
theorem rubenA0_def (β : ℝ) (lam η : ι → ℝ) :
    rubenA0 β lam η = Real.exp (-(∑ i, η i ^ 2) / 2) * ∏ i, Real.sqrt (β / lam i) := by
  unfold rubenA0
  rfl

/-- The leading Ruben coefficient `rubenA0` is always nonnegative. -/
theorem rubenA0_nonneg (β : ℝ) (lam η : ι → ℝ) :
    0 ≤ rubenA0 β lam η := by
  rw [rubenA0_def]
  exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

/-- When $\beta / \lambda_i > 0$ for every $i \in \iota$, `rubenA0` is strictly positive. -/
theorem rubenA0_pos {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ) (h : ∀ i, 0 < β / lam i) :
    0 < rubenA0 β lam η := by
  rw [rubenA0_def]
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (h i))

/-- Auxiliary coefficient sequence $b_k$ in Ruben's recurrence, with $b_0 = 0$ and
$b_{k+1} = (k+1)\beta \sum_i (\eta_i^2/\lambda_i) c_i^k + \sum_i c_i^{k+1}$. -/
def rubenB (β : ℝ) (lam η : ι → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    (k + 1 : ℝ) * β * ∑ i, (η i ^ 2 / lam i) * rubenC β lam i ^ k +
      ∑ i, rubenC β lam i ^ (k + 1)

/-- At index `0`, `rubenB` vanishes. -/
@[simp]
theorem rubenB_zero (β : ℝ) (lam η : ι → ℝ) :
    rubenB β lam η 0 = 0 := by
  rw [rubenB.eq_1]

/-- Recurrence formula for `rubenB` at `k + 1`. -/
theorem rubenB_succ (β : ℝ) (lam η : ι → ℝ) (k : ℕ) :
    rubenB β lam η (k + 1) =
      (k + 1 : ℝ) * β * ∑ i, (η i ^ 2 / lam i) * rubenC β lam i ^ k +
        ∑ i, rubenC β lam i ^ (k + 1) := by
  rw [rubenB.eq_2]

/-- Ruben's gamma-mixture coefficients $a_k$, defined recursively by $a_0 = \mathrm{rubenA0}$ and
$a_{k+1} = \frac{1}{2(k+1)} \sum_{l=0}^k b_{k+1-l} a_l$. -/
def rubenA (β : ℝ) (lam η : ι → ℝ) : ℕ → ℝ
  | 0 => rubenA0 β lam η
  | k + 1 =>
    (2 * (k + 1 : ℝ))⁻¹ * ∑ l : Fin (k + 1), rubenB β lam η (k + 1 - l.val) * rubenA β lam η l.val

/-- At index `0`, `rubenA` equals `rubenA0`. -/
@[simp]
theorem rubenA_zero (β : ℝ) (lam η : ι → ℝ) :
    rubenA β lam η 0 = rubenA0 β lam η := by
  rw [rubenA.eq_1]

/-- Recurrence relation for `rubenA` at `k + 1` in `Finset.range` form. -/
theorem rubenA_succ (β : ℝ) (lam η : ι → ℝ) (k : ℕ) :
    rubenA β lam η (k + 1) =
      (2 * (k + 1 : ℝ))⁻¹ *
        ∑ l ∈ Finset.range (k + 1), rubenB β lam η (k + 1 - l) * rubenA β lam η l := by
  rw [rubenA.eq_2,
    Fin.sum_univ_eq_sum_range (fun l ↦ rubenB β lam η (k + 1 - l) * rubenA β lam η l)]

/-- Real-valued Ruben gamma-mixture density function
$\sum_{k=0}^\infty a_k \, f_{\mathrm{Gamma}(|\iota|/2 + k,\, 1/(2\beta))}(x)$. -/
def rubenPDFReal (β : ℝ) (lam η : ι → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, rubenA β lam η k * gammaPDFReal ((Fintype.card ι : ℝ) / 2 + k) (1 / (2 * β)) x

/-- Defining series formula for `ProbabilityTheory.rubenPDFReal`. -/
theorem rubenPDFReal_def (β : ℝ) (lam η : ι → ℝ) (x : ℝ) :
    rubenPDFReal β lam η x =
      ∑' k : ℕ,
        rubenA β lam η k * gammaPDFReal ((Fintype.card ι : ℝ) / 2 + k) (1 / (2 * β)) x := by
  unfold rubenPDFReal
  rfl

/-- Extended-nonnegative Ruben gamma-mixture density function `ENNReal.ofReal ∘ rubenPDFReal`. -/
def rubenPDF (β : ℝ) (lam η : ι → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (rubenPDFReal β lam η x)

/-- Defining formula for `ProbabilityTheory.rubenPDF`. -/
theorem rubenPDF_def (β : ℝ) (lam η : ι → ℝ) (x : ℝ) :
    rubenPDF β lam η x = ENNReal.ofReal (rubenPDFReal β lam η x) := by
  unfold rubenPDF
  rfl

/-- On the open negative half-line `x < 0`, `rubenPDFReal` vanishes identically. -/
theorem rubenPDFReal_eq_zero_of_neg {β : ℝ} {lam η : ι → ℝ} {x : ℝ} (hx : x < 0) :
    rubenPDFReal β lam η x = 0 := by
  rw [rubenPDFReal_def]
  have h0 : (fun k : ℕ ↦
      rubenA β lam η k * gammaPDFReal ((Fintype.card ι : ℝ) / 2 + k) (1 / (2 * β)) x) =
      fun _ ↦ 0 := funext fun k ↦ by
    simp [gammaPDFReal, not_le.mpr hx]
  rw [h0, tsum_zero]

/-- On the open negative half-line `x < 0`, `rubenPDF` vanishes identically. -/
theorem rubenPDF_eq_zero_of_neg {β : ℝ} {lam η : ι → ℝ} {x : ℝ} (hx : x < 0) :
    rubenPDF β lam η x = 0 := by
  rw [rubenPDF_def, rubenPDFReal_eq_zero_of_neg hx, ENNReal.ofReal_zero]

private lemma gammaPDFReal_zero_eq_zero_of_ne_one {a r : ℝ} (ha : a ≠ 1) :
    gammaPDFReal a r 0 = 0 := by
  rw [gammaPDFReal, ite_eq_left le_rfl]
  have hsub : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  rw [Real.zero_rpow hsub]
  ring

/-- When `Fintype.card ι ≠ 2`, `rubenPDFReal` vanishes on `(-∞, 0]`. -/
theorem rubenPDFReal_eq_zero_of_nonpos {β : ℝ} {lam η : ι → ℝ}
    (hcard : Fintype.card ι ≠ 2) {x : ℝ} (hx : x ≤ 0) :
    rubenPDFReal β lam η x = 0 := by
  rcases hx.lt_or_eq with hx | rfl
  · exact rubenPDFReal_eq_zero_of_neg hx
  · rw [rubenPDFReal_def]
    have h0 : (fun k : ℕ ↦
        rubenA β lam η k * gammaPDFReal ((Fintype.card ι : ℝ) / 2 + k) (1 / (2 * β)) 0) =
        fun _ ↦ 0 := funext fun k ↦ by
      rcases eq_or_ne (Fintype.card ι) 0 with h0 | hpos
      · let _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
        rcases k with _ | _ | k
        · rw [h0]
          simp [gammaPDFReal]
        · have hb : rubenB β lam η 1 = 0 := by simp [rubenB_succ]
          have ha : rubenA β lam η 1 = 0 := by simp [rubenA_succ, hb]
          simp [ha]
        · have hne : (Fintype.card ι : ℝ) / 2 + ((k + 2 : ℕ) : ℝ) ≠ 1 := by
            rw [h0]; push_cast; linarith
          rw [gammaPDFReal_zero_eq_zero_of_ne_one hne, mul_zero]
      · have hne : (Fintype.card ι : ℝ) / 2 + k ≠ 1 := by
          rcases k with _ | k
          · intro h
            apply hcard
            have : (Fintype.card ι : ℝ) = 2 := by simp at h; linarith
            exact_mod_cast this
          · have hd : (1 : ℝ) ≤ Fintype.card ι := by
              exact_mod_cast Nat.pos_of_ne_zero hpos
            have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
            linarith
        rw [gammaPDFReal_zero_eq_zero_of_ne_one hne, mul_zero]
    rw [h0, tsum_zero]

/-- When `Fintype.card ι = 2`, `rubenPDFReal β lam η 0 = rubenA0 β lam η / (2 * β)`. -/
theorem rubenPDFReal_zero_of_card_eq_two {β : ℝ} {lam η : ι → ℝ} (hcard : Fintype.card ι = 2) :
    rubenPDFReal β lam η 0 = rubenA0 β lam η / (2 * β) := by
  rw [rubenPDFReal_def, tsum_eq_single 0]
  · simp [hcard, gammaPDFReal]
    ring
  · intro k hk
    have hne : (Fintype.card ι : ℝ) / 2 + k ≠ 1 := by
      rw [hcard]
      intro h
      have hcast : (k : ℝ) = 0 := by linarith
      exact hk (by exact_mod_cast hcast)
    rw [gammaPDFReal_zero_eq_zero_of_ne_one hne, mul_zero]

end Definitions

section Analytic

variable {ι : Type*} [Fintype ι]

private noncomputable def rubenCMax (β : ℝ) (lam : ι → ℝ) : ℝ :=
  ((Finset.univ : Finset ι).sup fun i ↦ ‖rubenC β lam i‖₊ : ℝ≥0)

private lemma rubenCMax_nonneg (β : ℝ) (lam : ι → ℝ) : 0 ≤ rubenCMax β lam :=
  NNReal.coe_nonneg _

private lemma abs_rubenC_le_rubenCMax (β : ℝ) (lam : ι → ℝ) (i : ι) :
    |rubenC β lam i| ≤ rubenCMax β lam := by
  have h : ‖rubenC β lam i‖₊ ≤ (Finset.univ : Finset ι).sup fun j ↦ ‖rubenC β lam j‖₊ :=
    Finset.le_sup (f := fun j ↦ ‖rubenC β lam j‖₊) (Finset.mem_univ i)
  exact_mod_cast h

private lemma rubenCMax_lt_one {β : ℝ} {lam : ι → ℝ} (hc : ∀ i, |rubenC β lam i| < 1) :
    rubenCMax β lam < 1 := by
  have h : ((Finset.univ : Finset ι).sup fun i ↦ ‖rubenC β lam i‖₊) < (1 : ℝ≥0) :=
    (Finset.sup_lt_iff zero_lt_one).mpr fun i _ ↦ by
      exact_mod_cast hc i
  exact_mod_cast h

private noncomputable def rubenRadius (β : ℝ) (lam : ι → ℝ) : ℝ :=
  2 / (1 + rubenCMax β lam)

private lemma one_lt_rubenRadius {β : ℝ} {lam : ι → ℝ} (hc : ∀ i, |rubenC β lam i| < 1) :
    1 < rubenRadius β lam := by
  have h0 : 0 ≤ rubenCMax β lam := rubenCMax_nonneg β lam
  have h1 : rubenCMax β lam < 1 := rubenCMax_lt_one hc
  rw [rubenRadius, one_lt_div (by linarith)]
  linarith

private lemma rubenCMax_mul_rubenRadius_lt_one {β : ℝ} {lam : ι → ℝ}
    (hc : ∀ i, |rubenC β lam i| < 1) :
    rubenCMax β lam * rubenRadius β lam < 1 := by
  have h0 : 0 ≤ rubenCMax β lam := rubenCMax_nonneg β lam
  have h1 : rubenCMax β lam < 1 := rubenCMax_lt_one hc
  rw [rubenRadius, mul_div_assoc', div_lt_one (by linarith)]
  linarith

private lemma norm_rubenC_mul_lt_one_of_mem_ball {β : ℝ} {lam : ι → ℝ}
    (hc : ∀ i, |rubenC β lam i| < 1) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (rubenRadius β lam))
    (i : ι) : ‖(rubenC β lam i : ℂ) * u‖ < 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |rubenC β lam i| * ‖u‖
      ≤ rubenCMax β lam * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_rubenC_le_rubenCMax β lam i) (norm_nonneg u)
    _ ≤ rubenCMax β lam * rubenRadius β lam :=
        mul_le_mul_of_nonneg_left hu.le (rubenCMax_nonneg β lam)
    _ < 1 := rubenCMax_mul_rubenRadius_lt_one hc

private lemma one_sub_rubenC_mul_mem_slitPlane {β : ℝ} {lam : ι → ℝ}
    (hc : ∀ i, |rubenC β lam i| < 1) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (rubenRadius β lam))
    (i : ι) : 1 - (rubenC β lam i : ℂ) * u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hnorm : ‖(rubenC β lam i : ℂ) * u‖ < 1 := norm_rubenC_mul_lt_one_of_mem_ball hc hu i
  have hre : ((rubenC β lam i : ℂ) * u).re ≤ ‖(rubenC β lam i : ℂ) * u‖ :=
    Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma one_sub_rubenC_mul_ne_zero {β : ℝ} {lam : ι → ℝ}
    (hc : ∀ i, |rubenC β lam i| < 1) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (rubenRadius β lam))
    (i : ι) : 1 - (rubenC β lam i : ℂ) * u ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_rubenC_mul_mem_slitPlane hc hu i)

private noncomputable def rubenGenFun (β : ℝ) (lam η : ι → ℝ) (u : ℂ) : ℂ :=
  (rubenA0 β lam η : ℂ) *
    Complex.exp (∑ i : ι,
      (-(1 / 2 : ℂ) * Complex.log (1 - (rubenC β lam i : ℂ) * u) +
        ((β / 2 * (η i ^ 2 / lam i) : ℝ) : ℂ) * u *
          (1 - (rubenC β lam i : ℂ) * u)⁻¹))

private noncomputable def rubenGenMulTail (β : ℝ) (lam η : ι → ℝ) (u : ℂ) : ℂ :=
  ∑ i : ι,
    ((rubenC β lam i : ℂ) * (1 - (rubenC β lam i : ℂ) * u)⁻¹ +
      ((β * (η i ^ 2 / lam i) : ℝ) : ℂ) * ((1 - (rubenC β lam i : ℂ) * u)⁻¹) ^ 2)

private noncomputable def rubenGenMul (β : ℝ) (lam η : ι → ℝ) (u : ℂ) : ℂ :=
  u * rubenGenMulTail β lam η u

private lemma rubenGenFun_zero (β : ℝ) (lam η : ι → ℝ) :
    rubenGenFun β lam η 0 = (rubenA0 β lam η : ℂ) := by
  simp [rubenGenFun]

private lemma rubenGenMul_zero (β : ℝ) (lam η : ι → ℝ) :
    rubenGenMul β lam η 0 = 0 := by
  simp [rubenGenMul]

private lemma rubenGenFun_one {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) :
    rubenGenFun β lam η 1 = 1 := by
  have hpos (i : ι) : 0 < β / lam i := div_pos hβ (hlam i)
  have hterm (i : ι) :
      -(1 / 2 : ℂ) * Complex.log (1 - (rubenC β lam i : ℂ) * 1) +
        ((β / 2 * (η i ^ 2 / lam i) : ℝ) : ℂ) * 1 *
          (1 - (rubenC β lam i : ℂ) * 1)⁻¹ =
      ((-(1 / 2 : ℝ) * Real.log (β / lam i) + η i ^ 2 / 2 : ℝ) : ℂ) := by
    have h1c : (1 - rubenC β lam i : ℝ) = β / lam i := by rw [rubenC_def]; ring
    have h1cC : (1 - (rubenC β lam i : ℂ) * 1 : ℂ) = ((β / lam i : ℝ) : ℂ) := by
      rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, h1c]
    rw [h1cC, ← Complex.ofReal_log (hpos i).le]
    push_cast
    have hβne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hlne : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam i).ne'
    field_simp
  simp_rw [rubenGenFun, hterm, ← Complex.ofReal_sum, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  rw [rubenA0_def, Finset.sum_add_distrib, Real.exp_add]
  have hlog : Real.exp (∑ i : ι, -(1 / 2 : ℝ) * Real.log (β / lam i)) =
      (∏ i : ι, Real.sqrt (β / lam i))⁻¹ := by
    rw [Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm, ← Real.rpow_def_of_pos (hpos i), Real.sqrt_eq_rpow, Real.rpow_neg (hpos i).le]
  have hη : Real.exp (∑ i : ι, η i ^ 2 / 2) = (Real.exp (-(∑ i : ι, η i ^ 2) / 2))⁻¹ := by
    rw [← Real.exp_neg, ← Finset.sum_div]
    congr 1
    ring
  rw [hlog, hη]
  have hprod_ne : (∏ i : ι, Real.sqrt (β / lam i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (hpos i)).ne'
  field_simp

private lemma hasDerivAt_inv_one_sub_mul {c u : ℂ} (hu : 1 - c * u ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ (1 - c * w)⁻¹) (c * ((1 - c * u)⁻¹) ^ 2) u := by
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) u := by
    simpa using ((hasDerivAt_const u c).fun_mul (hasDerivAt_id u)).const_sub (1 : ℂ)
  have hinv := hlin.inv hu
  convert hinv using 1
  field_simp

private lemma hasDerivAt_inv_one_sub_mul_pow {c u : ℂ} (m : ℕ) (hu : 1 - c * u ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ ((1 - c * w)⁻¹) ^ (m + 1))
      (((m + 1 : ℕ) : ℂ) * c * ((1 - c * u)⁻¹) ^ (m + 2)) u := by
  have h := (hasDerivAt_inv_one_sub_mul hu).pow (m + 1)
  convert h using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [show m + 2 = m + 1 + 1 from rfl, pow_succ]
  ring

private lemma hasDerivAt_rubenGenFun_term {β : ℝ} {lam η : ι → ℝ} (hc : ∀ i, |rubenC β lam i| < 1)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (rubenRadius β lam)) (i : ι) :
    HasDerivAt
      (fun w : ℂ ↦ -(1 / 2 : ℂ) * Complex.log (1 - (rubenC β lam i : ℂ) * w) +
        ((β / 2 * (η i ^ 2 / lam i) : ℝ) : ℂ) * w *
          (1 - (rubenC β lam i : ℂ) * w)⁻¹)
      ((1 / 2 : ℂ) * (rubenC β lam i : ℂ) * (1 - (rubenC β lam i : ℂ) * u)⁻¹ +
        ((β / 2 * (η i ^ 2 / lam i) : ℝ) : ℂ) *
          ((1 - (rubenC β lam i : ℂ) * u)⁻¹) ^ 2) u := by
  have hne : 1 - (rubenC β lam i : ℂ) * u ≠ 0 := one_sub_rubenC_mul_ne_zero hc hu i
  have hslit : 1 - (rubenC β lam i : ℂ) * u ∈ Complex.slitPlane :=
    one_sub_rubenC_mul_mem_slitPlane hc hu i
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (rubenC β lam i : ℂ) * w)
      (-(rubenC β lam i : ℂ)) u := by
    simpa using ((hasDerivAt_const u (rubenC β lam i : ℂ)).fun_mul (hasDerivAt_id u)).const_sub
      (1 : ℂ)
  have hlog : HasDerivAt (fun w : ℂ ↦ -(1 / 2 : ℂ) * Complex.log (1 - (rubenC β lam i : ℂ) * w))
      ((1 / 2 : ℂ) * (rubenC β lam i : ℂ) * (1 - (rubenC β lam i : ℂ) * u)⁻¹) u := by
    have hl := (hlin.clog hslit).const_mul (-(1 / 2 : ℂ))
    convert hl using 1
    ring
  have hfrac0 : HasDerivAt (fun w : ℂ ↦ w * (1 - (rubenC β lam i : ℂ) * w)⁻¹)
      (((1 - (rubenC β lam i : ℂ) * u)⁻¹) ^ 2) u := by
    refine ((hasDerivAt_id u).fun_mul (hasDerivAt_inv_one_sub_mul hne)).congr_deriv ?_
    dsimp only [id_eq]
    field_simp
    ring
  have hfrac := hfrac0.const_mul ((β / 2 * (η i ^ 2 / lam i) : ℝ) : ℂ)
  convert hlog.fun_add hfrac using 1
  ext w
  ring

private lemma hasDerivAt_rubenGenFun {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) (rubenRadius β lam)) :
    HasDerivAt (rubenGenFun β lam η)
      (rubenGenFun β lam η u *
        ∑ i : ι, ((1 / 2 : ℂ) * (rubenC β lam i : ℂ) * (1 - (rubenC β lam i : ℂ) * u)⁻¹ +
          ((β / 2 * (η i ^ 2 / lam i) : ℝ) : ℂ) *
            ((1 - (rubenC β lam i : ℂ) * u)⁻¹) ^ 2)) u := by
  have hsum : HasDerivAt
      (fun w : ℂ ↦ ∑ i : ι,
        (-(1 / 2 : ℂ) * Complex.log (1 - (rubenC β lam i : ℂ) * w) +
          ((β / 2 * (η i ^ 2 / lam i) : ℝ) : ℂ) * w *
            (1 - (rubenC β lam i : ℂ) * w)⁻¹))
      (∑ i : ι, ((1 / 2 : ℂ) * (rubenC β lam i : ℂ) * (1 - (rubenC β lam i : ℂ) * u)⁻¹ +
        ((β / 2 * (η i ^ 2 / lam i) : ℝ) : ℂ) *
          ((1 - (rubenC β lam i : ℂ) * u)⁻¹) ^ 2)) u :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_rubenGenFun_term hc hu i
  have hexp := hsum.cexp.const_mul (rubenA0 β lam η : ℂ)
  have hfn : (fun y : ℂ ↦ (rubenA0 β lam η : ℂ) * Complex.exp (∑ i : ι,
      (-(1 / 2 : ℂ) * Complex.log (1 - (rubenC β lam i : ℂ) * y) +
        ((β / 2 * (η i ^ 2 / lam i) : ℝ) : ℂ) * y *
          (1 - (rubenC β lam i : ℂ) * y)⁻¹))) = rubenGenFun β lam η := by
    ext y
    rfl
  rw [hfn] at hexp
  convert hexp using 1
  unfold rubenGenFun
  ring

private lemma differentiableOn_rubenGenFun {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) :
    DifferentiableOn ℂ (rubenGenFun β lam η) (Metric.ball 0 (rubenRadius β lam)) :=
  fun _ hu ↦ (hasDerivAt_rubenGenFun η hc hu).differentiableAt.differentiableWithinAt

private lemma differentiableOn_rubenGenMulTail {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) :
    DifferentiableOn ℂ (rubenGenMulTail β lam η) (Metric.ball 0 (rubenRadius β lam)) := by
  intro u hu
  have hi (i : ι) : DifferentiableAt ℂ
      (fun w : ℂ ↦ (rubenC β lam i : ℂ) * (1 - (rubenC β lam i : ℂ) * w)⁻¹ +
        ((β * (η i ^ 2 / lam i) : ℝ) : ℂ) * ((1 - (rubenC β lam i : ℂ) * w)⁻¹) ^ 2) u := by
    have hne := one_sub_rubenC_mul_ne_zero hc hu i
    have h1 := ((hasDerivAt_inv_one_sub_mul hne).const_mul (rubenC β lam i : ℂ)).differentiableAt
    have h2 := ((hasDerivAt_inv_one_sub_mul_pow 1 hne).const_mul
      ((β * (η i ^ 2 / lam i) : ℝ) : ℂ)).differentiableAt
    exact h1.add h2
  exact (DifferentiableAt.fun_sum fun i _ ↦ hi i).differentiableWithinAt

private lemma differentiableOn_rubenGenMul {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) :
    DifferentiableOn ℂ (rubenGenMul β lam η) (Metric.ball 0 (rubenRadius β lam)) :=
  differentiableOn_id.mul (differentiableOn_rubenGenMulTail η hc)

private lemma two_mul_id_mul_deriv_rubenGenFun {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) (rubenRadius β lam)) :
    2 * u * deriv (rubenGenFun β lam η) u = rubenGenFun β lam η u * rubenGenMul β lam η u := by
  rw [(hasDerivAt_rubenGenFun η hc hu).deriv]
  simp only [rubenGenMul, rubenGenMulTail, Finset.mul_sum]
  push_cast
  ring_nf
  simp only [Finset.sum_add_distrib]
  ring

private lemma iteratedDeriv_inv_one_sub_mul_pow (n m : ℕ) (c u : ℂ) (hu : 1 - c * u ≠ 0) :
    iteratedDeriv n (fun w : ℂ ↦ ((1 - c * w)⁻¹) ^ (m + 1)) u =
      (∏ j ∈ Finset.range n, ((m + 1 + j : ℕ) : ℂ)) * c ^ n *
        ((1 - c * u)⁻¹) ^ (m + 1 + n) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    let U : Set ℂ := {w : ℂ | 1 - c * w ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage (by fun_prop)
    have hU_nhds : U ∈ 𝓝 u := hU_open.mem_nhds hu
    have hderiv_eq :
        deriv (fun w : ℂ ↦ ((1 - c * w)⁻¹) ^ (m + 1)) =ᶠ[𝓝 u]
          fun w : ℂ ↦ (((m + 1 : ℕ) : ℂ) * c) * ((1 - c * w)⁻¹) ^ ((m + 1) + 1) := by
      filter_upwards [hU_nhds] with w hw
      exact (hasDerivAt_inv_one_sub_mul_pow m hw).deriv
    have hdiff_U : DifferentiableOn ℂ
        (fun w : ℂ ↦ ((1 - c * w)⁻¹) ^ ((m + 1) + 1)) U := fun w hw ↦
      (hasDerivAt_inv_one_sub_mul_pow (m + 1) hw).differentiableAt.differentiableWithinAt
    have hcont : ContDiffAt ℂ n (fun w : ℂ ↦ ((1 - c * w)⁻¹) ^ ((m + 1) + 1)) u :=
      (hdiff_U.contDiffOn hU_open).contDiffAt hU_nhds
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq,
      iteratedDeriv_const_mul (((m + 1 : ℕ) : ℂ) * c) hcont, ih (m + 1)]
    have hprod : ((m + 1 : ℕ) : ℂ) *
        ∏ j ∈ Finset.range n, ((m + 1 + 1 + j : ℕ) : ℂ) =
        ∏ j ∈ Finset.range (n + 1), ((m + 1 + j : ℕ) : ℂ) := by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.add_assoc, Nat.add_comm 1]
    calc (((m + 1 : ℕ) : ℂ) * c) *
          ((∏ j ∈ Finset.range n, ((m + 1 + 1 + j : ℕ) : ℂ)) * c ^ n *
            ((1 - c * u)⁻¹) ^ (m + 1 + 1 + n))
        = (((m + 1 : ℕ) : ℂ) * ∏ j ∈ Finset.range n, ((m + 1 + 1 + j : ℕ) : ℂ)) *
            (c * c ^ n) * ((1 - c * u)⁻¹) ^ (m + 1 + (n + 1)) := by ring_nf
      _ = (∏ j ∈ Finset.range (n + 1), ((m + 1 + j : ℕ) : ℂ)) * c ^ (n + 1) *
            ((1 - c * u)⁻¹) ^ (m + 1 + (n + 1)) := by rw [hprod, pow_succ']

private lemma prod_range_one_add_eq_factorial (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + j : ℂ) = (n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_range_two_add_eq_factorial_succ (n : ℕ) :
    ∏ j ∈ Finset.range n, (2 + j : ℂ) = ((n + 1).factorial : ℂ) := by
  have hnat : ∏ j ∈ Finset.range n, (2 + j) = (n + 1).factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, show 2 + n = n + 2 from Nat.add_comm 2 n,
        mul_comm, ← Nat.factorial_succ]
  exact_mod_cast hnat

private lemma iteratedDeriv_rubenGenMulTail_zero {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) (k : ℕ) :
    iteratedDeriv k (rubenGenMulTail β lam η) 0 =
      (k.factorial : ℂ) * (rubenB β lam η (k + 1) : ℂ) := by
  have hR : 0 < rubenRadius β lam := zero_lt_one.trans (one_lt_rubenRadius hc)
  have hball : Metric.ball (0 : ℂ) (rubenRadius β lam) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hR
  have hU (i : ι) : DifferentiableOn ℂ
      (fun w : ℂ ↦ (1 - (rubenC β lam i : ℂ) * w)⁻¹) (Metric.ball 0 (rubenRadius β lam)) :=
    fun w hw ↦
      (hasDerivAt_inv_one_sub_mul (one_sub_rubenC_mul_ne_zero hc hw i)).differentiableAt
        |>.differentiableWithinAt
  have hU2 (i : ι) : DifferentiableOn ℂ
      (fun w : ℂ ↦ ((1 - (rubenC β lam i : ℂ) * w)⁻¹) ^ 2)
      (Metric.ball 0 (rubenRadius β lam)) :=
    fun w hw ↦
      (hasDerivAt_inv_one_sub_mul_pow 1 (one_sub_rubenC_mul_ne_zero hc hw i)).differentiableAt
        |>.differentiableWithinAt
  have hcont1 (i : ι) : ContDiffAt ℂ k
      (fun w : ℂ ↦ (rubenC β lam i : ℂ) * (1 - (rubenC β lam i : ℂ) * w)⁻¹) 0 :=
    ((hU i).const_mul _ |>.contDiffOn Metric.isOpen_ball).contDiffAt hball
  have hcont2 (i : ι) : ContDiffAt ℂ k
      (fun w : ℂ ↦ ((β * (η i ^ 2 / lam i) : ℝ) : ℂ) *
        ((1 - (rubenC β lam i : ℂ) * w)⁻¹) ^ 2) 0 :=
    ((hU2 i).const_mul _ |>.contDiffOn Metric.isOpen_ball).contDiffAt hball
  unfold rubenGenMulTail
  rw [iteratedDeriv_fun_sum (fun i _ ↦ (hcont1 i).add (hcont2 i))]
  have hterm (i : ι) :
      iteratedDeriv k
        (fun w : ℂ ↦ (rubenC β lam i : ℂ) * (1 - (rubenC β lam i : ℂ) * w)⁻¹ +
          ((β * (η i ^ 2 / lam i) : ℝ) : ℂ) * ((1 - (rubenC β lam i : ℂ) * w)⁻¹) ^ 2) 0 =
        (k.factorial : ℂ) *
          ((rubenC β lam i : ℂ) ^ (k + 1) +
            (k + 1 : ℂ) * ((β * (η i ^ 2 / lam i) : ℝ) : ℂ) *
              (rubenC β lam i : ℂ) ^ k) := by
    have h1 : iteratedDeriv k (fun w : ℂ ↦ (1 - (rubenC β lam i : ℂ) * w)⁻¹) 0 =
        (k.factorial : ℂ) * (rubenC β lam i : ℂ) ^ k := by
      have h := iteratedDeriv_inv_one_sub_mul_pow k 0 (rubenC β lam i : ℂ) 0 (by simp)
      simpa only [zero_add, pow_one, mul_zero, sub_zero, inv_one, one_pow, mul_one,
        prod_range_one_add_eq_factorial,
        show ∀ j : ℕ, ((1 + j : ℕ) : ℂ) = 1 + j from fun j ↦ by push_cast; ring] using h
    have h2 : iteratedDeriv k (fun w : ℂ ↦ ((1 - (rubenC β lam i : ℂ) * w)⁻¹) ^ 2) 0 =
        ((k + 1).factorial : ℂ) * (rubenC β lam i : ℂ) ^ k := by
      have h := iteratedDeriv_inv_one_sub_mul_pow k 1 (rubenC β lam i : ℂ) 0 (by simp)
      simpa only [Nat.reduceAdd, mul_zero, sub_zero, inv_one, one_pow, mul_one,
        prod_range_two_add_eq_factorial_succ,
        show ∀ j : ℕ, ((2 + j : ℕ) : ℂ) = 2 + j from fun j ↦ by push_cast; ring] using h
    have hU1_cd : ContDiffAt ℂ k (fun w : ℂ ↦ (1 - (rubenC β lam i : ℂ) * w)⁻¹) 0 :=
      ((hU i).contDiffOn Metric.isOpen_ball).contDiffAt hball
    have hU2_cd : ContDiffAt ℂ k (fun w : ℂ ↦ ((1 - (rubenC β lam i : ℂ) * w)⁻¹) ^ 2) 0 :=
      ((hU2 i).contDiffOn Metric.isOpen_ball).contDiffAt hball
    rw [iteratedDeriv_fun_add (hcont1 i) (hcont2 i),
      iteratedDeriv_const_mul _ hU1_cd, iteratedDeriv_const_mul _ hU2_cd, h1, h2,
      Nat.factorial_succ]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [rubenB_succ]
  push_cast
  simp only [Finset.mul_sum, mul_assoc]
  ring

private lemma iteratedDeriv_rubenGenMul_zero {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) (n : ℕ) :
    iteratedDeriv n (rubenGenMul β lam η) 0 = (n.factorial : ℂ) * (rubenB β lam η n : ℂ) := by
  cases n with
  | zero => simp [rubenGenMul_zero]
  | succ k =>
    have hR : 0 < rubenRadius β lam := zero_lt_one.trans (one_lt_rubenRadius hc)
    have hball : Metric.ball (0 : ℂ) (rubenRadius β lam) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hR
    have hcd1 : ContDiffAt ℂ (k + 1) (fun u : ℂ ↦ u) 0 := contDiffAt_id
    have hcd2 : ContDiffAt ℂ (k + 1) (rubenGenMulTail β lam η) 0 :=
      ((differentiableOn_rubenGenMulTail η hc).contDiffOn Metric.isOpen_ball).contDiffAt hball
    have hmul : rubenGenMul β lam η = (fun u : ℂ ↦ u) * rubenGenMulTail β lam η := rfl
    rw [hmul, iteratedDeriv_mul hcd1 hcd2]
    have hsingle :
        ∑ i ∈ Finset.range (k + 2),
            ((k + 1).choose i : ℂ) * iteratedDeriv i (fun u : ℂ ↦ u) 0 *
              iteratedDeriv (k + 1 - i) (rubenGenMulTail β lam η) 0 =
          ((k + 1).choose 1 : ℂ) * iteratedDeriv 1 (fun u : ℂ ↦ u) 0 *
            iteratedDeriv (k + 1 - 1) (rubenGenMulTail β lam η) 0 := by
      refine Finset.sum_eq_single 1 ?_ ?_
      · intro i _ hi
        rw [iteratedDeriv_fun_id_zero, ite_eq_right hi]
        ring
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hsingle, Nat.choose_one_right, iteratedDeriv_fun_id_zero, ite_eq_left rfl,
      Nat.add_sub_cancel, iteratedDeriv_rubenGenMulTail_zero η hc k, Nat.factorial_succ]
    push_cast
    ring

private lemma iteratedDeriv_rubenGenFun_zero {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) (n : ℕ) :
    iteratedDeriv n (rubenGenFun β lam η) 0 = (n.factorial : ℂ) * (rubenA β lam η n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [rubenGenFun_zero]
    | succ k =>
      have hR : 0 < rubenRadius β lam := zero_lt_one.trans (one_lt_rubenRadius hc)
      have hball : Metric.ball (0 : ℂ) (rubenRadius β lam) ∈ 𝓝 (0 : ℂ) :=
        Metric.ball_mem_nhds 0 hR
      have hA_diff := differentiableOn_rubenGenFun η hc
      have hA_cd : ContDiffOn ℂ ((k + 2 : ℕ) : WithTop ℕ∞) (rubenGenFun β lam η)
          (Metric.ball 0 (rubenRadius β lam)) :=
        hA_diff.contDiffOn Metric.isOpen_ball
      have hdA_cd : ContDiffAt ℂ (k + 1) (deriv (rubenGenFun β lam η)) 0 :=
        (hA_cd.deriv_of_isOpen Metric.isOpen_ball (by norm_cast)).contDiffAt hball
      have hA_at : ContDiffAt ℂ (k + 1) (rubenGenFun β lam η) 0 :=
        (hA_diff.contDiffOn Metric.isOpen_ball).contDiffAt hball
      have hH_at : ContDiffAt ℂ (k + 1) (rubenGenMul β lam η) 0 :=
        ((differentiableOn_rubenGenMul η hc).contDiffOn Metric.isOpen_ball).contDiffAt hball
      have heq : (fun u : ℂ ↦ 2 * u * deriv (rubenGenFun β lam η) u) =ᶠ[𝓝 0]
          (fun u : ℂ ↦ rubenGenFun β lam η u * rubenGenMul β lam η u) := by
        filter_upwards [hball] with u hu
        exact two_mul_id_mul_deriv_rubenGenFun η hc hu
      have hiter := heq.iteratedDeriv_eq (k + 1)
      have hlhs : iteratedDeriv (k + 1) (fun u : ℂ ↦ (2 * u) * deriv (rubenGenFun β lam η) u) 0 =
          2 * (k + 1 : ℂ) * iteratedDeriv (k + 1) (rubenGenFun β lam η) 0 := by
        have h2u : ContDiffAt ℂ (k + 1) (fun u : ℂ ↦ (2 : ℂ) * u) 0 :=
          contDiffAt_const.mul contDiffAt_id
        change iteratedDeriv (k + 1) ((fun u : ℂ ↦ 2 * u) * deriv (rubenGenFun β lam η)) 0 = _
        rw [iteratedDeriv_mul h2u hdA_cd]
        have h2iter (j : ℕ) :
            iteratedDeriv j (fun u : ℂ ↦ (2 : ℂ) * u) 0 = if j = 1 then 2 else 0 := by
          rcases j with _ | _ | m
          · simp
          · simp [iteratedDeriv_one]
          · have hne1 : m + 1 + 1 ≠ 1 := by omega
            have hderiv : deriv (fun u : ℂ ↦ (2 : ℂ) * u) = fun _ : ℂ ↦ (2 : ℂ) := by
              ext u
              simp
            rw [ite_eq_right hne1, iteratedDeriv_succ', hderiv, iteratedDeriv_const,
              ite_eq_right (Nat.succ_ne_zero m)]
        have hsingle :
            ∑ j ∈ Finset.range (k + 2),
                ((k + 1).choose j : ℂ) * iteratedDeriv j (fun u : ℂ ↦ (2 : ℂ) * u) 0 *
                  iteratedDeriv (k + 1 - j) (deriv (rubenGenFun β lam η)) 0 =
              ((k + 1).choose 1 : ℂ) * iteratedDeriv 1 (fun u : ℂ ↦ (2 : ℂ) * u) 0 *
                iteratedDeriv (k + 1 - 1) (deriv (rubenGenFun β lam η)) 0 := by
          refine Finset.sum_eq_single 1 ?_ ?_
          · intro j _ hj
            rw [h2iter j, ite_eq_right hj]
            ring
          · intro h
            exact absurd (Finset.mem_range.mpr (by omega)) h
        rw [hsingle, Nat.choose_one_right, h2iter 1, ite_eq_left rfl, Nat.add_sub_cancel,
          ← iteratedDeriv_succ']
        push_cast
        ring
      have hrhs :
          iteratedDeriv (k + 1) (fun u : ℂ ↦ rubenGenFun β lam η u * rubenGenMul β lam η u) 0 =
            ((k + 1).factorial : ℂ) *
              ∑ l ∈ Finset.range (k + 1),
                (rubenB β lam η (k + 1 - l) : ℂ) * (rubenA β lam η l : ℂ) := by
        change iteratedDeriv (k + 1) (rubenGenFun β lam η * rubenGenMul β lam η) 0 = _
        rw [iteratedDeriv_mul hA_at hH_at, Finset.sum_range_succ, Nat.sub_self,
          iteratedDeriv_rubenGenMul_zero η hc 0, rubenB_zero, Nat.factorial_zero]
        simp only [Nat.cast_one, Complex.ofReal_zero, mul_zero, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlt : l < k + 1 := Finset.mem_range.mp hl
        rw [ih l hlt, iteratedDeriv_rubenGenMul_zero η hc (k + 1 - l)]
        have hch := Nat.choose_mul_factorial_mul_factorial hlt.le
        have hchC : ((k + 1).choose l : ℂ) * (l.factorial : ℂ) * ((k + 1 - l).factorial : ℂ) =
            ((k + 1).factorial : ℂ) := by exact_mod_cast hch
        calc ((k + 1).choose l : ℂ) * ((l.factorial : ℂ) * (rubenA β lam η l : ℂ)) *
              (((k + 1 - l).factorial : ℂ) * (rubenB β lam η (k + 1 - l) : ℂ))
            = (((k + 1).choose l : ℂ) * (l.factorial : ℂ) * ((k + 1 - l).factorial : ℂ)) *
                ((rubenB β lam η (k + 1 - l) : ℂ) * (rubenA β lam η l : ℂ)) := by ring
          _ = ((k + 1).factorial : ℂ) *
                ((rubenB β lam η (k + 1 - l) : ℂ) * (rubenA β lam η l : ℂ)) := by rw [hchC]
      have heq2 : 2 * (k + 1 : ℂ) * iteratedDeriv (k + 1) (rubenGenFun β lam η) 0 =
          ((k + 1).factorial : ℂ) *
            ∑ l ∈ Finset.range (k + 1),
              (rubenB β lam η (k + 1 - l) : ℂ) * (rubenA β lam η l : ℂ) := by
        rw [← hlhs, ← hrhs]
        convert hiter using 2
      have hne : (2 * (k + 1 : ℂ)) ≠ 0 := by
        have hk : (k + 1 : ℂ) ≠ 0 := by
          rw [← Nat.cast_one, ← Nat.cast_add]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        exact mul_ne_zero two_ne_zero hk
      rw [rubenA_succ]
      push_cast
      apply mul_left_cancel₀ hne
      rw [heq2]
      have hinv : (2 * ((k : ℂ) + 1)) * (2 * ((k : ℂ) + 1))⁻¹ = 1 := mul_inv_cancel₀ hne
      calc ((k + 1).factorial : ℂ) *
            ∑ l ∈ Finset.range (k + 1),
              (rubenB β lam η (k + 1 - l) : ℂ) * (rubenA β lam η l : ℂ)
          = ((k + 1).factorial : ℂ) *
              (((2 * ((k : ℂ) + 1)) * (2 * ((k : ℂ) + 1))⁻¹) *
                ∑ l ∈ Finset.range (k + 1),
                  (rubenB β lam η (k + 1 - l) : ℂ) * (rubenA β lam η l : ℂ)) := by
            rw [hinv, one_mul]
        _ = 2 * ((k : ℂ) + 1) *
              (((k + 1).factorial : ℂ) *
                ((2 * ((k : ℂ) + 1))⁻¹ *
                  ∑ l ∈ Finset.range (k + 1),
                    (rubenB β lam η (k + 1 - l) : ℂ) * (rubenA β lam η l : ℂ))) := by
            ring

private lemma hasSum_rubenA_mul_pow_complex {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) (rubenRadius β lam)) :
    HasSum (fun n : ℕ ↦ (rubenA β lam η n : ℂ) * u ^ n) (rubenGenFun β lam η u) := by
  have hT := Complex.hasSum_taylorSeries_on_ball (differentiableOn_rubenGenFun η hc) hu
  refine hT.congr_fun fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, iteratedDeriv_rubenGenFun_zero η hc n]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma summable_abs_rubenA_mul_pow_of_lt_rubenRadius {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) {u : ℝ} (hu : |u| < rubenRadius β lam) :
    Summable (fun n : ℕ ↦ |rubenA β lam η n| * |u| ^ n) := by
  let r₁ : ℝ := (|u| + rubenRadius β lam) / 2
  have hr₁_gt : |u| < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < rubenRadius β lam := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (abs_nonneg u) hr₁_gt
  have hball : (r₁ : ℂ) ∈ Metric.ball (0 : ℂ) (rubenRadius β lam) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]
    exact hr₁_lt
  have hsumC : Summable (fun n : ℕ ↦ (rubenA β lam η n : ℂ) * (r₁ : ℂ) ^ n) :=
    (hasSum_rubenA_mul_pow_complex η hc hball).summable
  have hlim : Tendsto (fun n : ℕ ↦ |rubenA β lam η n| * r₁ ^ n) atTop (𝓝 0) := by
    have h := hsumC.tendsto_atTop_zero.norm
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      abs_of_pos hr₁_pos, norm_zero] using h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  have hgeom : Summable (fun n : ℕ ↦ (|u| / r₁) ^ n) :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hr₁_pos).mpr hr₁_gt)
  have hshift : Summable (fun m : ℕ ↦ |rubenA β lam η (m + N)| * |u| ^ (m + N)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_nat_add_iff N).mpr hgeom)
    have hpow : |u| ^ (m + N) = (|u| / r₁) ^ (m + N) * r₁ ^ (m + N) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr₁_pos.ne')]
    calc |rubenA β lam η (m + N)| * |u| ^ (m + N)
        = (|rubenA β lam η (m + N)| * r₁ ^ (m + N)) * (|u| / r₁) ^ (m + N) := by
          rw [hpow]; ring
      _ ≤ 1 * (|u| / r₁) ^ (m + N) :=
          mul_le_mul_of_nonneg_right (hN (m + N) (Nat.le_add_left N m)).le (by positivity)
      _ = (|u| / r₁) ^ (m + N) := one_mul _
  exact (summable_nat_add_iff N).mp hshift

/-- There exists $\rho > 1$ such that $\sum_{k=0}^\infty |a_k| \rho^k < \infty$ whenever
$|1 - \beta / \lambda_i| < 1$ for all $i \in \iota$. -/
theorem exists_one_lt_summable_abs_rubenA_mul_pow {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) :
    ∃ ρ : ℝ, 1 < ρ ∧ Summable (fun k : ℕ ↦ |rubenA β lam η k| * ρ ^ k) := by
  let ρ : ℝ := (1 + rubenRadius β lam) / 2
  have h1 : 1 < ρ := by dsimp [ρ]; linarith [one_lt_rubenRadius hc]
  have hR : ρ < rubenRadius β lam := by dsimp [ρ]; linarith [one_lt_rubenRadius hc]
  have hρ_pos : 0 < ρ := zero_lt_one.trans h1
  have hsum := summable_abs_rubenA_mul_pow_of_lt_rubenRadius η hc
    (by rwa [abs_of_pos hρ_pos])
  refine ⟨ρ, h1, ?_⟩
  simpa only [abs_of_pos hρ_pos] using hsum

/-- The sequence $|a_k|$ of absolute Ruben coefficients is summable whenever
$|1 - \beta / \lambda_i| < 1$ for all $i \in \iota$. -/
theorem summable_abs_rubenA {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) :
    Summable (fun k : ℕ ↦ |rubenA β lam η k|) := by
  obtain ⟨ρ, hρ, hsum⟩ := exists_one_lt_summable_abs_rubenA_mul_pow η hc
  refine hsum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hρ.le)

/-- The Ruben coefficient sequence $a_k$ is summable whenever $|1 - \beta / \lambda_i| < 1$
for all $i \in \iota$. -/
theorem summable_rubenA {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) :
    Summable (rubenA β lam η) :=
  summable_abs_iff.mp (summable_abs_rubenA η hc)

private lemma hasSum_rubenA_mul_pow_real {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) {u : ℝ} (hu : |u| < rubenRadius β lam) :
    HasSum (fun n : ℕ ↦ rubenA β lam η n * u ^ n)
      (rubenA0 β lam η *
        (∏ i : ι, (1 - rubenC β lam i * u) ^ (-(1 / 2 : ℝ))) *
        Real.exp ((β / 2) * ∑ i : ι, (η i ^ 2 / lam i) * u / (1 - rubenC β lam i * u))) := by
  have hball : (u : ℂ) ∈ Metric.ball (0 : ℂ) (rubenRadius β lam) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hu
  have hsumC := hasSum_rubenA_mul_pow_complex η hc hball
  have hcu_pos (i : ι) : 0 < 1 - rubenC β lam i * u := by
    have hnorm : ‖(rubenC β lam i : ℂ) * (u : ℂ)‖ < 1 :=
      norm_rubenC_mul_lt_one_of_mem_ball hc hball i
    have habs : |rubenC β lam i * u| < 1 := by
      simpa only [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] using hnorm
    linarith [abs_lt.mp habs]
  have hgen_real : rubenGenFun β lam η (u : ℂ) =
      ((rubenA0 β lam η *
        (∏ i : ι, (1 - rubenC β lam i * u) ^ (-(1 / 2 : ℝ))) *
        Real.exp ((β / 2) * ∑ i : ι, (η i ^ 2 / lam i) * u / (1 - rubenC β lam i * u)) : ℝ) :
        ℂ) := by
    have hterm (i : ι) :
        -(1 / 2 : ℂ) * Complex.log (1 - (rubenC β lam i : ℂ) * (u : ℂ)) +
          ((β / 2 * (η i ^ 2 / lam i) : ℝ) : ℂ) * (u : ℂ) *
            (1 - (rubenC β lam i : ℂ) * (u : ℂ))⁻¹ =
        ((-(1 / 2 : ℝ) * Real.log (1 - rubenC β lam i * u) +
          (β / 2) * ((η i ^ 2 / lam i) * u / (1 - rubenC β lam i * u)) : ℝ) : ℂ) := by
      have harg : (1 - (rubenC β lam i : ℂ) * (u : ℂ)) = ((1 - rubenC β lam i * u : ℝ) : ℂ) := by
        push_cast; rfl
      rw [harg, ← Complex.ofReal_log (hcu_pos i).le]
      push_cast
      ring
    simp_rw [rubenGenFun, hterm, ← Complex.ofReal_sum, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    rw [Finset.sum_add_distrib, Real.exp_add, ← Finset.mul_sum, ← Finset.mul_sum]
    have hprod : Real.exp (-(1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - rubenC β lam i * u)) =
        ∏ i : ι, (1 - rubenC β lam i * u) ^ (-(1 / 2 : ℝ)) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Real.rpow_def_of_pos (hcu_pos i), mul_comm]
    rw [hprod]
    ring
  rw [hgen_real] at hsumC
  exact Complex.hasSum_ofReal.mp (by
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul] using hsumC)

/-- There exists a convergence radius $R > 1$ such that the real Ruben generating series
$\sum_{n=0}^\infty a_n u^n$ converges to its closed-form generating function on $(-R, R)$. -/
theorem exists_one_lt_hasSum_rubenA_mul_pow_real {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hc : ∀ i, |rubenC β lam i| < 1) :
    ∃ R : ℝ, 1 < R ∧ ∀ {u : ℝ}, |u| < R →
      HasSum (fun n : ℕ ↦ rubenA β lam η n * u ^ n)
        (rubenA0 β lam η *
          (∏ i : ι, (1 - rubenC β lam i * u) ^ (-(1 / 2 : ℝ))) *
          Real.exp ((β / 2) * ∑ i : ι, (η i ^ 2 / lam i) * u / (1 - rubenC β lam i * u))) :=
  ⟨rubenRadius β lam, one_lt_rubenRadius hc, fun hu ↦ hasSum_rubenA_mul_pow_real η hc hu⟩

/-- Ruben's mixture coefficients sum to $1$: $\sum_{k=0}^\infty a_k = 1$, whenever $\beta > 0$,
$\lambda_i > 0$, and $|1 - \beta / \lambda_i| < 1$ for all $i \in \iota$. -/
theorem tsum_rubenA_eq_one {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (hc : ∀ i, |rubenC β lam i| < 1) :
    ∑' k : ℕ, rubenA β lam η k = 1 := by
  have hball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (rubenRadius β lam) := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    exact one_lt_rubenRadius hc
  have hsumC := hasSum_rubenA_mul_pow_complex η hc hball
  rw [rubenGenFun_one η hβ hlam] at hsumC
  have hsumC' : HasSum (fun n : ℕ ↦ ((rubenA β lam η n : ℝ) : ℂ)) ((1 : ℝ) : ℂ) := by
    simpa only [one_pow, mul_one, Complex.ofReal_one] using hsumC
  exact (Complex.hasSum_ofReal.mp hsumC').tsum_eq

private lemma gammaPDFReal_succ_div_eq {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    gammaPDFReal (a + 1) r x = (r * x / a) * gammaPDFReal a r x := by
  rw [gammaPDFReal, ite_eq_left hx.le, gammaPDFReal, ite_eq_left hx.le]
  rw [Real.Gamma_add_one ha.ne', Real.rpow_add hr, Real.rpow_one,
    show a + 1 - 1 = (a - 1) + 1 from by ring, Real.rpow_add hx, Real.rpow_one]
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

private lemma gammaPDFReal_card_div_two_add_nonneg (k : ℕ)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 ≤ gammaPDFReal ((Fintype.card ι : ℝ) / 2 + k) r x := by
  by_cases h0 : Fintype.card ι = 0 ∧ k = 0
  · rw [h0.1, h0.2, gammaPDFReal]
    split_ifs
    · simp [Real.Gamma_zero]
    · exact le_rfl
  · refine gammaPDFReal_nonneg ?_ hr x
    rcases eq_or_ne (Fintype.card ι) 0 with hι | hι
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ h0 ⟨hι, hk0⟩
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [hι, Nat.cast_zero, zero_div, zero_add]
      linarith
    · have hι' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Nat.pos_of_ne_zero hι
      have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith

/-- The series defining `rubenPDFReal` converges absolutely at every $x \in \mathbb{R}$
whenever $\beta > 0$ and $|1 - \beta / \lambda_i| < 1$ for all $i \in \iota$. -/
theorem summable_abs_rubenA_mul_gammaPDFReal {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hc : ∀ i, |rubenC β lam i| < 1) (x : ℝ) :
    Summable (fun k : ℕ ↦
      |rubenA β lam η k| * gammaPDFReal ((Fintype.card ι : ℝ) / 2 + k) (1 / (2 * β)) x) := by
  have hr : 0 < 1 / (2 * β) := by positivity
  rcases le_or_gt x 0 with hx | hx
  · refine summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ ?_
    have hk2 : 2 ≤ k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
    rcases hx.lt_or_eq with hx | rfl
    · simp [gammaPDFReal, not_le.mpr hx]
    · have hne : (Fintype.card ι : ℝ) / 2 + k ≠ 1 := by
        have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
        linarith
      rw [gammaPDFReal_zero_eq_zero_of_ne_one hne, mul_zero]
  · let g : ℕ → ℝ := fun k ↦
      gammaPDFReal ((Fintype.card ι : ℝ) / 2 + k) (1 / (2 * β)) x
    have hg_pos (k : ℕ) : 0 < g (k + 1) := by
      refine gammaPDFReal_pos (by positivity) hr hx
    have hratio : Tendsto (fun k : ℕ ↦ ‖g (k + 1 + 1)‖ / ‖g (k + 1)‖) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ ‖g (k + 1 + 1)‖ / ‖g (k + 1)‖) =
          fun k : ℕ ↦ (1 / (2 * β)) * x / ((Fintype.card ι : ℝ) / 2 + (k + 1 : ℕ)) := by
        ext k
        have h1 : 0 < g (k + 1) := hg_pos k
        have h2 : 0 < g (k + 1 + 1) := hg_pos (k + 1)
        rw [Real.norm_of_nonneg h2.le, Real.norm_of_nonneg h1.le]
        dsimp [g]
        rw [show (Fintype.card ι : ℝ) / 2 + ((k + 1 + 1 : ℕ) : ℝ) =
            ((Fintype.card ι : ℝ) / 2 + ((k + 1 : ℕ) : ℝ)) + 1 from by push_cast; ring]
        rw [gammaPDFReal_succ_div_eq (by positivity) hr hx, mul_div_cancel_right₀ _ h1.ne']
      rw [heq]
      have hden : Tendsto (fun k : ℕ ↦ (Fintype.card ι : ℝ) / 2 + ((k + 1 : ℕ) : ℝ))
          atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact tendsto_const_nhds.div_atTop hden
    have hg_sum_shift : Summable (fun k : ℕ ↦ g (k + 1)) :=
      summable_of_ratio_test_tendsto_lt_one zero_lt_one
        (Eventually.of_forall fun k ↦ (hg_pos k).ne') hratio
    have hg_sum : Summable g := (summable_nat_add_iff 1).mp hg_sum_shift
    have ha_lim : Tendsto (fun k : ℕ ↦ |rubenA β lam η k|) atTop (𝓝 0) :=
      (summable_abs_rubenA η hc).tendsto_atTop_zero
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ha_lim.eventually (gt_mem_nhds zero_lt_one))
    have hshift : Summable (fun m : ℕ ↦ |rubenA β lam η (m + N)| * g (m + N)) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (abs_nonneg _)
          (gammaPDFReal_card_div_two_add_nonneg (ι := ι) (m + N) hr x))
        (fun m ↦ mul_le_of_le_one_left
          (gammaPDFReal_card_div_two_add_nonneg (ι := ι) (m + N) hr x)
          (hN (m + N) (Nat.le_add_left N m)).le)
        ((summable_nat_add_iff N).mpr hg_sum)
    exact (summable_nat_add_iff N).mp hshift

private lemma gammaPDFReal_le_exp_mul_right {p r a b x : ℝ} (hp : 1 ≤ p) (hr : 0 < r)
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    gammaPDFReal p r x ≤ Real.exp (r * (b - a)) * gammaPDFReal p r b := by
  have hx_pos : 0 < x := ha.trans_le hax
  have hb_pos : 0 < b := hx_pos.trans_le hxb
  rw [gammaPDFReal, ite_eq_left hx_pos.le, gammaPDFReal, ite_eq_left hb_pos.le]
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hxpow : x ^ (p - 1) ≤ b ^ (p - 1) := Real.rpow_le_rpow hx_pos.le hxb hp1
  have hexp : Real.exp (-(r * x)) ≤ Real.exp (r * (b - a)) * Real.exp (-(r * b)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hpref : 0 ≤ r ^ p / Real.Gamma p :=
    div_nonneg (Real.rpow_nonneg hr.le p) (Real.Gamma_pos_of_pos (by linarith)).le
  calc r ^ p / Real.Gamma p * x ^ (p - 1) * Real.exp (-(r * x))
      ≤ (r ^ p / Real.Gamma p * b ^ (p - 1)) *
          (Real.exp (r * (b - a)) * Real.exp (-(r * b))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hxpow hpref) hexp
          (Real.exp_pos _).le (mul_nonneg hpref (Real.rpow_nonneg hb_pos.le _))
    _ = Real.exp (r * (b - a)) *
          (r ^ p / Real.Gamma p * b ^ (p - 1) * Real.exp (-(r * b))) := by ring

private lemma summable_exp_mul_abs_rubenA_mul_gammaPDFReal {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hc : ∀ i, |rubenC β lam i| < 1) (a b : ℝ) :
    Summable fun k : ℕ ↦
      |rubenA β lam η (k + 1)| * (Real.exp (1 / (2 * β) * (b - a)) *
        gammaPDFReal ((Fintype.card ι : ℝ) / 2 + (k + 1 : ℕ)) (1 / (2 * β)) b) := by
  have hbase := summable_abs_rubenA_mul_gammaPDFReal η hβ hc b
  have hshift : Summable fun k : ℕ ↦
      |rubenA β lam η (k + 1)| *
        gammaPDFReal ((Fintype.card ι : ℝ) / 2 + (k + 1 : ℕ)) (1 / (2 * β)) b :=
    ((summable_nat_add_iff 1).mpr hbase).congr fun k ↦ by rfl
  have heq : (fun k : ℕ ↦
      |rubenA β lam η (k + 1)| * (Real.exp (1 / (2 * β) * (b - a)) *
        gammaPDFReal ((Fintype.card ι : ℝ) / 2 + (k + 1 : ℕ)) (1 / (2 * β)) b)) =
      fun k : ℕ ↦ Real.exp (1 / (2 * β) * (b - a)) * (|rubenA β lam η (k + 1)| *
        gammaPDFReal ((Fintype.card ι : ℝ) / 2 + (k + 1 : ℕ)) (1 / (2 * β)) b) := by
    ext k; ring
  rw [heq]
  exact hshift.mul_left _

private lemma continuousOn_rubenPDFReal_Icc {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hc : ∀ i, |rubenC β lam i| < 1) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (rubenPDFReal β lam η) (Set.Icc a b) := by
  have hr : 0 < 1 / (2 * β) := by positivity
  have heq : Set.EqOn (rubenPDFReal β lam η)
      (fun x ↦ rubenA β lam η 0 * gammaPDFReal ((Fintype.card ι : ℝ) / 2 + (0 : ℕ))
          (1 / (2 * β)) x +
        ∑' k : ℕ, rubenA β lam η (k + 1) *
          gammaPDFReal ((Fintype.card ι : ℝ) / 2 + (k + 1 : ℕ)) (1 / (2 * β)) x)
      (Set.Icc a b) := by
    intro x _
    rw [rubenPDFReal_def]
    have hsumm : Summable fun k : ℕ ↦
        rubenA β lam η k * gammaPDFReal ((Fintype.card ι : ℝ) / 2 + k) (1 / (2 * β)) x := by
      refine summable_abs_iff.mp ?_
      have habs := summable_abs_rubenA_mul_gammaPDFReal η hβ hc x
      refine habs.congr fun k ↦ ?_
      rw [abs_mul, abs_of_nonneg (gammaPDFReal_card_div_two_add_nonneg (ι := ι) k hr x)]
    exact hsumm.tsum_eq_zero_add
  refine ContinuousOn.congr ?_ heq
  have h0 : ContinuousOn
      (fun x ↦ rubenA β lam η 0 * gammaPDFReal ((Fintype.card ι : ℝ) / 2 + (0 : ℕ))
        (1 / (2 * β)) x) (Set.Icc a b) :=
    continuousOn_const.mul
      ((TauCeti.Probability.continuousOn_gammaPDFReal _ _).mono fun x hx ↦ ha.trans_le hx.1)
  let u : ℕ → ℝ := fun k ↦
    |rubenA β lam η (k + 1)| * (Real.exp (1 / (2 * β) * (b - a)) *
      gammaPDFReal ((Fintype.card ι : ℝ) / 2 + (k + 1 : ℕ)) (1 / (2 * β)) b)
  have hu_sum : Summable u := summable_exp_mul_abs_rubenA_mul_gammaPDFReal η hβ hc a b
  have htail : ContinuousOn
      (fun x ↦ ∑' k : ℕ, rubenA β lam η (k + 1) *
        gammaPDFReal ((Fintype.card ι : ℝ) / 2 + (k + 1 : ℕ)) (1 / (2 * β)) x)
      (Set.Icc a b) := by
    refine continuousOn_tsum (u := u) (fun k ↦ ?_) hu_sum fun k x hx ↦ ?_
    · exact continuousOn_const.mul
        ((TauCeti.Probability.continuousOn_gammaPDFReal _ _).mono fun x hx ↦ ha.trans_le hx.1)
    · have hg_nn := gammaPDFReal_card_div_two_add_nonneg (ι := ι) (k + 1) hr x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nn]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hp : (1 : ℝ) ≤ (Fintype.card ι : ℝ) / 2 + (k + 1 : ℕ) := by
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
        linarith
      exact gammaPDFReal_le_exp_mul_right hp hr ha hx.1 hx.2
  exact h0.add htail

/-- Ruben's real-valued density function `rubenPDFReal β lam η` is continuous on `(0, ∞)`
whenever $\beta > 0$ and $|1 - \beta / \lambda_i| < 1$ for all $i \in \iota$. -/
theorem continuousOn_rubenPDFReal {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hc : ∀ i, |rubenC β lam i| < 1) :
    ContinuousOn (rubenPDFReal β lam η) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hx₀ : 0 < (x₀ : ℝ) := x₀.property
  let a : ℝ := (x₀ : ℝ) / 2
  let b : ℝ := (x₀ : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; linarith
  have hxb : (x₀ : ℝ) ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hcont_Icc : ContinuousOn (rubenPDFReal β lam η) (Set.Icc a b) :=
    continuousOn_rubenPDFReal_Icc η hβ hc ha
  have hIoo_mem : Set.Ioo a b ∈ 𝓝 (x₀ : ℝ) := isOpen_Ioo.mem_nhds hxb
  have hcont_at : ContinuousAt (rubenPDFReal β lam η) (x₀ : ℝ) :=
    hcont_Icc.continuousAt (Filter.mem_of_superset hIoo_mem Set.Ioo_subset_Icc_self)
  exact hcont_at.comp continuous_subtypeVal.continuousAt

private lemma measurable_tsum_real {α : Type*} [MeasurableSpace α]
    (g : ℕ → α → ℝ) (hg : ∀ k : ℕ, Measurable (g k)) :
    Measurable (fun x : α ↦ ∑' k : ℕ, g k x) := by
  classical
  let S : Set α := {x | Summable fun k ↦ g k x}
  have hS_eq : S = ⋃ M : ℕ, ⋂ s : Finset ℕ, {x | ∑ k ∈ s, |g k x| ≤ (M : ℝ)} := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hx
      have habs : Summable (fun k ↦ |g k x|) := summable_abs_iff.mpr hx
      obtain ⟨M, hM⟩ := exists_nat_ge (∑' k : ℕ, |g k x|)
      refine ⟨M, fun s ↦ ?_⟩
      exact (habs.sum_le_tsum s (fun _ _ ↦ abs_nonneg _)).trans hM
    · rintro ⟨M, hM⟩
      exact summable_abs_iff.mp (summable_of_sum_le (fun _ ↦ abs_nonneg _) hM)
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun s ↦ ?_
    exact measurableSet_le
      (Finset.measurable_sum s fun k _ ↦ continuous_abs.measurable.comp (hg k))
      measurable_const
  let F : ℕ → α → ℝ := fun N x ↦
    if x ∈ S then ∑ k ∈ Finset.range N, g k x else 0
  have hF_meas (N : ℕ) : Measurable (F N) :=
    Measurable.ite hS_meas (Finset.measurable_sum _ fun k _ ↦ hg k) measurable_const
  refine measurable_of_tendsto_metrizable hF_meas ?_
  rw [tendsto_pi_nhds]
  intro x
  by_cases hx : x ∈ S
  · have hlim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g k x) atTop (𝓝 (∑' k, g k x)) :=
      (show Summable (fun k ↦ g k x) from hx).hasSum.tendsto_sum_nat
    simpa only [F, ite_eq_left hx] using hlim
  · have h0 : ∑' k, g k x = 0 := tsum_eq_zero_of_not_summable hx
    simpa only [F, ite_eq_right hx, h0] using tendsto_const_nhds

/-- The real-valued Ruben density `rubenPDFReal β lam η` is Borel measurable for all
parameter values. -/
@[fun_prop]
theorem measurable_rubenPDFReal (β : ℝ) (lam η : ι → ℝ) :
    Measurable (rubenPDFReal β lam η) := by
  have heq : rubenPDFReal β lam η = fun x ↦ ∑' k : ℕ,
      rubenA β lam η k * gammaPDFReal ((Fintype.card ι : ℝ) / 2 + k) (1 / (2 * β)) x := by
    ext x; exact rubenPDFReal_def β lam η x
  rw [heq]
  exact measurable_tsum_real _ fun k ↦ measurable_const.mul (measurable_gammaPDFReal _ _)

/-- The `ℝ≥0∞`-valued Ruben density `rubenPDF β lam η` is Borel measurable for all
parameter values. -/
@[fun_prop]
theorem measurable_rubenPDF (β : ℝ) (lam η : ι → ℝ) :
    Measurable (rubenPDF β lam η) := by
  have heq : rubenPDF β lam η = fun x ↦ ENNReal.ofReal (rubenPDFReal β lam η x) := by
    ext x; exact rubenPDF_def β lam η x
  rw [heq]
  exact (measurable_rubenPDFReal β lam η).ennreal_ofReal

end Analytic

end ProbabilityTheory
