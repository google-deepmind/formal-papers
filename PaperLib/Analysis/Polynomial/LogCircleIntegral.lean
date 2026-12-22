module

public import PaperLib.Analysis.Polynomial.Norm

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Log-Circle Fourier Integrals, Height Normalization, and Exponential-Sum Bounds

This module establishes the trigonometric–logarithmic Fourier identities on the unit circle and the
first-stage Erdős–Turán exponential-sum estimate for polynomial roots:
1. `Polynomial.angleTwoPi`: canonical branch of the complex argument in $[0, 2\pi)$, with polar
   reconstruction `Polynomial.norm_mul_exp_angleTwoPi_mul_I` and uniqueness
   `Polynomial.angleTwoPi_eq_of_eq_mul_exp`.
2. `Polynomial.erdosTuranHeight`: circle-supremum Erdős–Turán height
   $\|P\|_{\mathbb{T}} / \sqrt{|P(0)|\,|\mathrm{lc}(P)|}$, with scaling invariance, rotation
   invariance, lower bounds `1`, `2`, and $\sqrt{2}$, and evaluations on $1$ and $X - 1$.
3. Log-circle Fourier identities (`Complex.circleAverage_cos_mul_log_norm_sub_one`,
   `Complex.circleAverage_sin_mul_log_norm_sub_one`,
   `Complex.circleAverage_one_add_cos_mul_log_norm_sub_exp`), proved via the Herglotz–Riesz Poisson
   formula for $\log |\cdot - 1|$, termwise integration, and $r \to 0^+$ extraction.
4. Radial-to-circle reduction (`Polynomial.norm_exp_sub_mul_exp_ge`), logarithmic root-sum bound
   (`Polynomial.sum_log_norm_exp_sub_angleTwoPi_le`), and linear exponential-sum bound
   (`Polynomial.norm_sum_exp_roots_le`).

## Main declarations

- `Polynomial.angleTwoPi`, `Polynomial.angleTwoPi_def`, `Polynomial.angleTwoPi_nonneg`,
  `Polynomial.angleTwoPi_lt_two_pi`, `Polynomial.norm_mul_exp_angleTwoPi_mul_I`,
  `Polynomial.angleTwoPi_eq_of_eq_mul_exp`, `Polynomial.angleTwoPi_one`,
  `Polynomial.angleTwoPi_neg_one`.
- `Polynomial.erdosTuranHeight`, `Polynomial.erdosTuranHeight_def`,
  `Polynomial.erdosTuranHeight_nonneg`, `Polynomial.erdosTuranHeight_zero`,
  `Polynomial.erdosTuranHeight_one`, `Polynomial.erdosTuranHeight_eq_of_monic`,
  `Polynomial.erdosTuranHeight_smul`, `Polynomial.erdosTuranHeight_comp_mul_X`,
  `Polynomial.one_le_erdosTuranHeight`, `Polynomial.two_le_erdosTuranHeight`,
  `Polynomial.sqrt_two_le_erdosTuranHeight`, `Polynomial.erdosTuranHeight_X_sub_one`.
- `Complex.circleAverage_cos_mul_log_norm_sub_one`,
  `Complex.circleAverage_sin_mul_log_norm_sub_one`,
  `Complex.circleAverage_one_add_cos_mul_log_norm_sub_exp`.
- `Polynomial.norm_exp_sub_mul_exp_ge`, `Polynomial.sum_log_norm_exp_sub_angleTwoPi_le`,
  `Polynomial.norm_sum_exp_roots_le`.

## References

* Tamás Erdélyi, *On the oscillations of the modulus of Rudin-Shapiro polynomials around the
  middle of their ranges*, arXiv:2210.04385 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real

namespace Polynomial

/-! ### Principal Angle in `[0, 2π)` -/

section AngleTwoPi

/-- Canonical angle of a complex number in $[0, 2\pi)$, obtained by shifting negative values of
`Complex.arg` by $2\pi$. -/
def angleTwoPi (z : ℂ) : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

/-- Unfolding equation for `Polynomial.angleTwoPi`. -/
theorem angleTwoPi_def (z : ℂ) :
    angleTwoPi z = if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi := rfl

/-- `Polynomial.angleTwoPi` takes nonnegative values everywhere. -/
theorem angleTwoPi_nonneg (z : ℂ) : 0 ≤ angleTwoPi z := by
  rw [angleTwoPi_def]; split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

/-- `Polynomial.angleTwoPi` is strictly less than $2\pi$ everywhere. -/
theorem angleTwoPi_lt_two_pi (z : ℂ) : angleTwoPi z < 2 * Real.pi := by
  rw [angleTwoPi_def]; split_ifs with h
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · linarith [not_le.mp h]

/-- Polar reconstruction for complex numbers using `Polynomial.angleTwoPi`. -/
theorem norm_mul_exp_angleTwoPi_mul_I (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((angleTwoPi z : ℂ) * Complex.I) = z := by
  rw [angleTwoPi_def]; split_ifs
  · exact Complex.norm_mul_exp_arg_mul_I z
  · push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.norm_mul_exp_arg_mul_I]

/-- Uniqueness of `Polynomial.angleTwoPi`: any polar representation $z = r e^{i\theta}$ with
$r > 0$ and $\theta \in [0, 2\pi)$ recovers $\theta = \mathrm{angleTwoPi}(z)$. -/
theorem angleTwoPi_eq_of_eq_mul_exp {z : ℂ} {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 ≤ θ)
    (hθ : θ < 2 * Real.pi) (hz : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    angleTwoPi z = θ := by
  subst hz; rw [angleTwoPi_def, Complex.arg_ofReal_mul hr]
  by_cases hpi : θ ≤ Real.pi
  · have harg : (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
    simp [harg, hθ0]
  · have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      push_cast; rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have harg : (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ - 2 * Real.pi := by
      rw [hexp, Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith, by linarith [Real.pi_pos]⟩
    rw [harg, ite_eq_right (by linarith)]; ring

/-- The angle of $1$ in $[0, 2\pi)$ is $0$. -/
@[simp, grind =] theorem angleTwoPi_one : angleTwoPi 1 = 0 := by simp [angleTwoPi_def]

/-- The angle of $-1$ in $[0, 2\pi)$ is $\pi$. -/
@[simp, grind =] theorem angleTwoPi_neg_one : angleTwoPi (-1) = Real.pi := by
  simp [angleTwoPi_def, Real.pi_nonneg]

end AngleTwoPi

/-! ### Circle-Supremum Erdős–Turán Height -/

section ErdosTuranHeight

/-- The circle-supremum Erdős–Turán height of a complex polynomial $P \in \mathbb{C}[X]$, defined
as $\|P\|_{\mathbb{T}} / \sqrt{|P(0)|\,|\mathrm{lc}(P)|}$. -/
def erdosTuranHeight (P : ℂ[X]) : ℝ :=
  P.circleSupNorm / Real.sqrt (‖P.coeff 0‖ * ‖P.leadingCoeff‖)

/-- Unfolding equation for `Polynomial.erdosTuranHeight`. -/
theorem erdosTuranHeight_def (P : ℂ[X]) :
    P.erdosTuranHeight = P.circleSupNorm / Real.sqrt (‖P.coeff 0‖ * ‖P.leadingCoeff‖) := rfl

/-- `Polynomial.erdosTuranHeight` is nonnegative. -/
theorem erdosTuranHeight_nonneg (P : ℂ[X]) : 0 ≤ P.erdosTuranHeight :=
  div_nonneg P.circleSupNorm_nonneg (Real.sqrt_nonneg _)

/-- The zero polynomial has Erdős–Turán height $0$. -/
@[simp, grind =] theorem erdosTuranHeight_zero : (0 : ℂ[X]).erdosTuranHeight = 0 := by
  simp [erdosTuranHeight_def]

/-- The constant polynomial $1 \in \mathbb{C}[X]$ has Erdős–Turán height $1$. -/
@[simp, grind =] theorem erdosTuranHeight_one : (1 : ℂ[X]).erdosTuranHeight = 1 := by
  simp [erdosTuranHeight_def]

/-- Simplified formula for `Polynomial.erdosTuranHeight` of a monic polynomial. -/
theorem erdosTuranHeight_eq_of_monic {P : ℂ[X]} (hP : P.Monic) :
    P.erdosTuranHeight = P.circleSupNorm / Real.sqrt ‖P.coeff 0‖ := by
  rw [erdosTuranHeight_def, hP.leadingCoeff, norm_one, mul_one]

/-- Scaling by a nonzero complex constant leaves `Polynomial.erdosTuranHeight` invariant. -/
theorem erdosTuranHeight_smul {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    (c • P).erdosTuranHeight = P.erdosTuranHeight := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hlc : (c • P).leadingCoeff = c * P.leadingCoeff := by
    by_cases hP : P = 0 <;> simp [hP, smul_eq_C_mul, leadingCoeff_mul]
  rw [erdosTuranHeight_def, erdosTuranHeight_def, circleSupNorm_smul,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hlc, norm_mul, norm_mul,
    show ‖c‖ * ‖P.coeff 0‖ * (‖c‖ * ‖P.leadingCoeff‖) =
      ‖c‖ ^ 2 * (‖P.coeff 0‖ * ‖P.leadingCoeff‖) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le, mul_div_mul_left _ _ hc_pos.ne']

/-- Rotating the variable by a unit-modulus scalar $u \in \mathbb{T}$ preserves
`Polynomial.erdosTuranHeight`. -/
theorem erdosTuranHeight_comp_mul_X {u : ℂ} (hu : ‖u‖ = 1) (P : ℂ[X]) :
    (P.comp (C u * X)).erdosTuranHeight = P.erdosTuranHeight := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have hsup : (P.comp (C u * X)).circleSupNorm = P.circleSupNorm := by
    refine le_antisymm (circleSupNorm_le_iff.mpr fun z hz ↦ ?_)
      (circleSupNorm_le_iff.mpr fun z hz ↦ ?_)
    · rw [eval_comp, eval_mul, eval_C, eval_X]
      exact norm_eval_le_circleSupNorm_of_norm_eq_one (by simp [hu, hz])
    · have hev : (P.comp (C u * X)).eval (u⁻¹ * z) = P.eval z := by
        simp [eval_comp, ← mul_assoc, mul_inv_cancel₀ hu0]
      exact hev ▸ norm_eval_le_circleSupNorm_of_norm_eq_one (by simp [hu, hz])
  have hcoeff0 : (P.comp (C u * X)).coeff 0 = P.coeff 0 := by
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_X, mul_zero, ← coeff_zero_eq_eval_zero]
  have hcuX_deg : (C u * X).natDegree = 1 := by
    rw [C_mul_X_eq_monomial, natDegree_monomial, ite_eq_right hu0]
  have hlc : ‖(P.comp (C u * X)).leadingCoeff‖ = ‖P.leadingCoeff‖ := by
    rw [leadingCoeff_comp (by omega), C_mul_X_eq_monomial, leadingCoeff_monomial,
      norm_mul, norm_pow, hu, one_pow, mul_one]
  rw [erdosTuranHeight_def, erdosTuranHeight_def, hsup, hcoeff0, hlc]

/-- Any polynomial with nonzero constant term has Erdős–Turán height at least $1$. -/
theorem one_le_erdosTuranHeight {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) : 1 ≤ P.erdosTuranHeight := by
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  have hdenom : 0 < Real.sqrt (‖P.coeff 0‖ * ‖P.leadingCoeff‖) := Real.sqrt_pos.mpr
    (mul_pos (norm_pos_iff.mpr h0) (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP)))
  rw [erdosTuranHeight_def, one_le_div hdenom]
  exact (Real.sqrt_le_sqrt (mul_le_mul (norm_coeff_le_circleSupNorm P 0)
    (norm_coeff_le_circleSupNorm P P.natDegree) (norm_nonneg _) P.circleSupNorm_nonneg)).trans_eq
    (by rw [← sq, Real.sqrt_sq P.circleSupNorm_nonneg])

/-- Any polynomial of degree at least $1$ with nonzero constant term has Erdős–Turán height at
least $2$, by Visser's inequality. -/
theorem two_le_erdosTuranHeight {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) (hdeg : 1 ≤ P.natDegree) :
    2 ≤ P.erdosTuranHeight := by
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  have ha0 : 0 < ‖P.coeff 0‖ := norm_pos_iff.mpr h0
  have haN : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP)
  have hdenom : 0 < Real.sqrt (‖P.coeff 0‖ * ‖P.leadingCoeff‖) :=
    Real.sqrt_pos.mpr (mul_pos ha0 haN)
  have hamgm : 2 * Real.sqrt (‖P.coeff 0‖ * ‖P.leadingCoeff‖) ≤ ‖P.coeff 0‖ + ‖P.leadingCoeff‖ := by
    rw [Real.sqrt_mul ha0.le]
    nlinarith [sq_nonneg (Real.sqrt ‖P.coeff 0‖ - Real.sqrt ‖P.leadingCoeff‖),
      Real.sq_sqrt ha0.le, Real.sq_sqrt haN.le]
  rw [erdosTuranHeight_def, le_div_iff₀ hdenom]
  exact hamgm.trans (norm_coeff_zero_add_norm_leadingCoeff_le_circleSupNorm hP hdeg)

/-- Any polynomial of degree at least $1$ with nonzero constant term has Erdős–Turán height at
least $\sqrt{2}$. -/
theorem sqrt_two_le_erdosTuranHeight {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) (hdeg : 1 ≤ P.natDegree) :
    Real.sqrt 2 ≤ P.erdosTuranHeight :=
  (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans (two_le_erdosTuranHeight h0 hdeg)

/-- Benchmark evaluation: `(X - 1 : ℂ[X]).erdosTuranHeight = 2`. -/
theorem erdosTuranHeight_X_sub_one : (X - 1 : ℂ[X]).erdosTuranHeight = 2 := by
  have hmonic : (X - 1 : ℂ[X]).Monic := by simpa using monic_X_sub_C (1 : ℂ)
  have hsup : (X - 1 : ℂ[X]).circleSupNorm = 2 := by
    refine le_antisymm ((circleSupNorm_sub_le X 1).trans_eq (by simp; norm_num)) ?_
    have hlow := norm_eval_le_circleSupNorm_of_norm_eq_one (p := X - 1) (z := -1) (by simp)
    rw [eval_sub, eval_X, eval_one, show (-1 : ℂ) - 1 = (-2 : ℂ) by norm_num, norm_neg,
      Complex.norm_ofNat] at hlow
    exact hlow
  rw [erdosTuranHeight_eq_of_monic hmonic, hsup]; simp

end ErdosTuranHeight

end Polynomial

/-! ### Log-Circle Fourier Coefficient Identities -/

namespace Complex

open MeasureTheory

private lemma intervalIntegrable_log_norm_exp_sub_const (w : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log ‖Complex.exp (t * Complex.I) - w‖)
      volume 0 (2 * Real.pi) := by
  have hm : MeromorphicOn (fun z : ℂ ↦ z - w) (Metric.sphere 0 |1|) := fun z _ ↦ by fun_prop
  simpa [CircleIntegrable, circleMap] using hm.circleIntegrable_log_norm

private lemma integrableOn_log_norm_exp_sub_one :
    IntegrableOn (fun t : ℝ ↦ Real.log ‖Complex.exp (t * Complex.I) - 1‖)
      (Set.Ioc 0 (2 * Real.pi)) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    (intervalIntegrable_log_norm_exp_sub_const 1)

private lemma hasSum_re_herglotzRieszKernel_sub_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : ℝ) :
    HasSum (fun m : ℕ ↦ 2 * (r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * t)))
      ((herglotzRieszKernel 0 (r : ℂ) (Complex.exp (t * Complex.I))).re - 1) := by
  set z : ℂ := Complex.exp (t * Complex.I)
  set q : ℂ := (r : ℂ) * z⁻¹
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hq_norm : ‖q‖ < 1 := by
    simpa [q, z, abs_of_pos hr0, Complex.norm_exp_ofReal_mul_I] using hr1
  have h1q : 1 - q ≠ 0 := fun h ↦ by
    have hnorm : ‖q‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
    linarith
  have hker : herglotzRieszKernel 0 (r : ℂ) z - 1 = 2 * ((1 - q)⁻¹ - 1) := by
    have hq_eq : (r : ℂ) = q * z := by simp [q, mul_assoc, inv_mul_cancel₀ hz0]
    rw [herglotzRieszKernel_def, sub_zero, sub_zero, hq_eq,
      show z + q * z = (1 + q) * z by ring, show z - q * z = (1 - q) * z by ring,
      mul_div_mul_right _ _ hz0]
    field_simp [h1q]; ring
  have hgeom : HasSum (fun m : ℕ ↦ 2 * q ^ (m + 1)) (herglotzRieszKernel 0 (r : ℂ) z - 1) := by
    rw [hker]
    have hs := hasSum_geometric_of_norm_lt_one hq_norm
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero] at hs
    simpa [add_comm] using hs.mul_left (2 : ℂ)
  have hre := Complex.reCLM.hasSum hgeom
  rw [Complex.reCLM_apply, sub_re, one_re] at hre
  have hterm : ∀ m : ℕ, Complex.reCLM (2 * q ^ (m + 1)) =
      2 * (r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * t)) := fun m ↦ by
    have hqm : q ^ (m + 1) = ((r ^ (m + 1) : ℝ) : ℂ) *
        Complex.exp (((-(((m + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
      simp only [q, z, mul_pow, ← Complex.exp_neg, ← exp_natCast_mul]; push_cast; congr 2; ring
    rw [Complex.reCLM_apply, hqm, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      mul_assoc]
  simpa only [hterm] using hre

private lemma herglotz_series_integral_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * ∑' m : ℕ, r ^ (m + 1) *
        ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.cos (((m + 1 : ℕ) : ℝ) * t) * Real.log ‖Complex.exp (t * Complex.I) - 1‖) =
      Real.log (1 - r) := by
  let L : ℝ → ℝ := fun t ↦ Real.log ‖Complex.exp (t * Complex.I) - 1‖
  let K : ℝ → ℝ := fun t ↦ (herglotzRieszKernel 0 (r : ℂ) (Complex.exp (t * Complex.I))).re
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hL : Integrable L μ := integrableOn_log_norm_exp_sub_one
  have hF_int : ∀ m : ℕ, Integrable
      (fun t ↦ r ^ (m + 1) * (Real.cos (((m + 1 : ℕ) : ℝ) * t) * L t)) μ := fun m ↦ by
    have hbdd : ∀ t, ‖r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * t)‖ ≤ r ^ (m + 1) := fun t ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (pow_nonneg hr0.le _) (Real.abs_cos_le_one _)
    simpa only [mul_assoc] using hL.bdd_mul (by fun_prop : Continuous fun t : ℝ ↦
      r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * t)).aestronglyMeasurable (ae_of_all _ hbdd)
  have hF_sum : Summable (fun m : ℕ ↦
      ∫ t, ‖r ^ (m + 1) * (Real.cos (((m + 1 : ℕ) : ℝ) * t) * L t)‖ ∂μ) := by
    have hgeom : Summable (fun m : ℕ ↦ r ^ (m + 1) * ∫ t, ‖L t‖ ∂μ) :=
      (((summable_geometric_of_lt_one hr0.le hr1).mul_left r).mul_right (∫ t, ‖L t‖ ∂μ)).congr
        fun m ↦ by simp [pow_succ']
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ (integral_mono (hF_int m).norm (hL.norm.const_mul _) fun t ↦ by
        rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 _), Real.norm_eq_abs,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (pow_nonneg hr0.le _) (Real.abs_cos_le_one _))
          (norm_nonneg _)).trans_eq (integral_const_mul _ _)) hgeom
  have hcomm := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hker_eq : ∀ t : ℝ,
      K t * L t = L t + 2 * ∑' m : ℕ, r ^ (m + 1) * (Real.cos (((m + 1 : ℕ) : ℝ) * t) * L t) :=
    fun t ↦ by
      have hs := (hasSum_re_herglotzRieszKernel_sub_one hr0 hr1 t).tsum_eq
      rw [tsum_mul_left] at hs
      have hre : K t = 1 + 2 * ∑' m : ℕ, r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * t) := by
        dsimp only [K]; linarith
      rw [hre, add_mul, one_mul, mul_assoc, ← tsum_mul_right]; simp_rw [mul_assoc]
  have hKL : Integrable (fun t ↦ K t * L t) μ := by
    have hne : ∀ t : ℝ, Complex.exp (t * Complex.I) - (r : ℂ) ≠ 0 := fun t h ↦ by
      have hnorm : ‖Complex.exp (t * Complex.I)‖ = ‖(r : ℂ)‖ := congrArg norm (sub_eq_zero.mp h)
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
        at hnorm; linarith
    have hK_cont : Continuous K := by
      dsimp only [K]; simp_rw [herglotzRieszKernel_def, sub_zero]; fun_prop (disch := exact hne)
    have hK_bdd : ∀ t : ℝ, ‖K t‖ ≤ (1 + r) / (1 - r) := fun t ↦ by
      have hup := re_herglotzRieszKernel_le (by simp [Complex.norm_exp_ofReal_mul_I] :
          Complex.exp (t * Complex.I) ∈ Metric.sphere 0 1)
        (by simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hr0] using hr1 :
          (r : ℂ) ∈ Metric.ball 0 1)
      have hlo := le_re_herglotzRieszKernel (by simp [Complex.norm_exp_ofReal_mul_I] :
          Complex.exp (t * Complex.I) ∈ Metric.sphere 0 1)
        (by simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hr0] using hr1 :
          (r : ℂ) ∈ Metric.ball 0 1)
      simp only [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at hup hlo
      dsimp only [K]; rw [herglotzRieszKernel_def, sub_zero, sub_zero, Real.norm_eq_abs, abs_le]
      have hpos1 : 0 < (1 - r) / (1 + r) := div_pos (sub_pos.mpr hr1) (by linarith)
      have hpos2 : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (sub_pos.mpr hr1)
      exact ⟨by linarith, hup⟩
    exact hL.bdd_mul hK_cont.aestronglyMeasurable (ae_of_all _ hK_bdd)
  have htsum_int : Integrable
      (fun t ↦ ∑' m : ℕ, r ^ (m + 1) * (Real.cos (((m + 1 : ℕ) : ℝ) * t) * L t)) μ :=
    (show (fun t ↦ ∑' m : ℕ, r ^ (m + 1) * (Real.cos (((m + 1 : ℕ) : ℝ) * t) * L t)) =
      fun t ↦ (K t * L t - L t) / 2 from funext fun t ↦ by linarith [hker_eq t]) ▸
      (hKL.sub hL).div_const 2
  have hker_int :
      ∫ t in (0 : ℝ)..(2 * Real.pi), K t * L t =
        (∫ t, L t ∂μ) + 2 * ∑' m : ℕ, r ^ (m + 1) *
          ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (((m + 1 : ℕ) : ℝ) * t) * L t := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]; simp_rw [hker_eq]
    rw [integral_add hL (htsum_int.const_mul 2), integral_const_mul, ← hcomm]
    refine congrArg (fun x ↦ (∫ t, L t ∂μ) + 2 * x) (tsum_congr fun m ↦ ?_)
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_const_mul]
  have havg : Real.circleAverage
      (poissonKernel 0 (r : ℂ) • (Real.log ‖· - 1‖)) 0 1 =
      Real.log (1 - r) := by
    have hpoi := circleAverage_poissonKernel_smul_log₀
      (by simp : (1 : ℂ) ∈ Metric.sphere 0 1)
      (by simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hr0] using hr1 :
        (r : ℂ) ∈ Metric.ball 0 1)
    rwa [show ‖(r : ℂ) - 1‖ = 1 - r by
      rw [show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr1), neg_sub]] at hpoi
  have hL_avg : (2 * Real.pi)⁻¹ * ∫ t, L t ∂μ = 0 := by
    have h1 := circleAverage_log_norm_sub_const₁ (a := (1 : ℂ)) norm_one
    rw [Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le] at h1
    simpa [circleMap, L, μ] using h1
  have havg_eq : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), K t * L t = Real.log (1 - r) := by
    simpa [Real.circleAverage_def, poissonKernel_eq_re_herglotzRieszKernel, smul_eq_mul,
      circleMap, K, L] using havg
  rw [hker_int, mul_add, hL_avg, zero_add, mul_left_comm, ← tsum_mul_left] at havg_eq
  rw [← havg_eq]; exact congrArg (2 * ·) (tsum_congr fun m ↦ by ring)

private lemma coeff_zero_of_power_series_vanishes {a : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (ha_bdd : ∀ m, |a m| ≤ B)
    (ha_tsum : ∀ {r : ℝ}, 0 < r → r < 1 / 2 → ∑' m : ℕ, a m * r ^ (m + 1) = 0) :
    ∀ n : ℕ, a n = 0 := fun n ↦ by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra hne
    let r : ℝ := min (1 / 4) (|a n| / (4 * B))
    have han_pos : 0 < |a n| := abs_pos.mpr hne
    have hr0 : 0 < r := lt_min (by norm_num) (div_pos han_pos (by positivity))
    have hr2 : r < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hr1 : r < 1 := by linarith
    have hs_a : Summable fun m : ℕ ↦ a m * r ^ (m + 1) := by
      refine Summable.of_norm_bounded
        (((summable_geometric_of_lt_one hr0.le hr1).mul_left r).mul_right B) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 _)]
      simpa [pow_succ', mul_comm B] using
        mul_le_mul_of_nonneg_right (ha_bdd m) (pow_nonneg hr0.le (m + 1))
    have hsplit := hs_a.sum_add_tsum_nat_add n
    rw [ha_tsum hr0 hr2, Finset.sum_eq_zero fun j hj ↦ by
      rw [ih j (Finset.mem_range.mp hj), zero_mul], zero_add,
      ((summable_nat_add_iff n).mpr hs_a).tsum_eq_zero_add, zero_add] at hsplit
    have hs_tail : Summable fun k : ℕ ↦ a (k + 1 + n) * r ^ k := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left B) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0.le k)]
      exact mul_le_mul_of_nonneg_right (ha_bdd _) (pow_nonneg hr0.le k)
    have htail_eq : ∑' k : ℕ, a (k + 1 + n) * r ^ (k + 1 + n + 1) =
        r ^ (n + 1) * (r * ∑' k : ℕ, a (k + 1 + n) * r ^ k) := by
      rw [← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
    rw [htail_eq, show a n * r ^ (n + 1) + r ^ (n + 1) * (r * ∑' k : ℕ, a (k + 1 + n) * r ^ k) =
      r ^ (n + 1) * (a n + r * ∑' k : ℕ, a (k + 1 + n) * r ^ k) by ring] at hsplit
    have hfactor : a n = -(r * ∑' k : ℕ, a (k + 1 + n) * r ^ k) := by
      linarith [(mul_eq_zero.mp hsplit).resolve_left (pow_ne_zero _ hr0.ne')]
    have hbound : |a n| ≤ r * (2 * B) := by
      rw [hfactor, abs_neg, abs_mul, abs_of_pos hr0]
      refine mul_le_mul_of_nonneg_left ?_ hr0.le
      calc
        |∑' k : ℕ, a (k + 1 + n) * r ^ k| ≤ ∑' k : ℕ, |a (k + 1 + n) * r ^ k| :=
          norm_tsum_le_tsum_norm hs_tail.norm
        _ ≤ ∑' k : ℕ, B * r ^ k := hs_tail.norm.tsum_le_tsum (fun k ↦ by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hr0.le k)]
            exact mul_le_mul_of_nonneg_right (ha_bdd _) (pow_nonneg hr0.le k))
            ((summable_geometric_of_lt_one hr0.le hr1).mul_left B)
        _ = B * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
        _ ≤ 2 * B := by
          have hinv : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
          nlinarith
    have hlt : r * (2 * B) < |a n| := calc
      r * (2 * B) ≤ (|a n| / (4 * B)) * (2 * B) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = |a n| / 2 := by field_simp [hB.ne']; ring
      _ < |a n| := half_lt_self han_pos
    linarith

/-- Cosine log-circle Fourier coefficient:
`(2π)⁻¹ ∫₀^{2π} cos(kt) log ‖e^{it} - 1‖ dt = -(2k)⁻¹` for every `k ≥ 1`. -/
theorem circleAverage_cos_mul_log_norm_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.cos (k * t) * Real.log ‖Complex.exp (t * Complex.I) - 1‖ =
      -(2 * (k : ℝ))⁻¹ := by
  let L : ℝ → ℝ := fun t ↦ Real.log ‖Complex.exp (t * Complex.I) - 1‖
  let c : ℕ → ℝ := fun m ↦
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * t) * L t
  let a : ℕ → ℝ := fun m ↦ 2 * c (m + 1) + ((m : ℝ) + 1)⁻¹
  let M : ℝ := (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖L t‖
  have hL_int : IntervalIntegrable L volume 0 (2 * Real.pi) :=
    intervalIntegrable_log_norm_exp_sub_const 1
  have hc_bdd : ∀ m : ℕ, |c m| ≤ M := fun m ↦ by
    have hpi : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
    have hint_m : IntervalIntegrable (fun t ↦ Real.cos ((m : ℝ) * t) * L t)
        volume 0 (2 * Real.pi) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
        (integrableOn_log_norm_exp_sub_one.bdd_mul (by fun_prop)
          (ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _))
    calc
      |c m| = (2 * Real.pi)⁻¹ * ‖∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * t) * L t‖ := by
        rw [abs_mul, abs_of_pos hpi, Real.norm_eq_abs]
      _ ≤ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖Real.cos ((m : ℝ) * t) * L t‖ := by
        gcongr; exact intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      _ ≤ M := by
        dsimp only [M]; gcongr
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_m.norm hL_int.norm ?_
        intro t _; rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hM_nonneg : 0 ≤ M := mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _)
  let B : ℝ := 2 * M + 1
  have hB_pos : 0 < B := by positivity
  have ha_bdd : ∀ m : ℕ, |a m| ≤ B := fun m ↦ by
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hinv_nonneg : 0 ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    calc
      |a m| ≤ |2 * c (m + 1)| + |((m : ℝ) + 1)⁻¹| := abs_add_le _ _
      _ = 2 * |c (m + 1)| + ((m : ℝ) + 1)⁻¹ := by
        rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg hinv_nonneg]
      _ ≤ B := by linarith [hc_bdd (m + 1)]
  have ha_tsum : ∀ {r : ℝ}, 0 < r → r < 1 / 2 → ∑' m : ℕ, a m * r ^ (m + 1) = 0 :=
    fun {r} hr0 hr2 ↦ by
      have hr1 : r < 1 := by linarith
      have hs_c : Summable fun m : ℕ ↦ r ^ (m + 1) * c (m + 1) := by
        refine Summable.of_norm_bounded
          (((summable_geometric_of_lt_one hr0.le hr1).mul_left r).mul_right M) fun m ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 _)]
        simpa [pow_succ'] using
          mul_le_mul_of_nonneg_left (hc_bdd (m + 1)) (pow_nonneg hr0.le (m + 1))
      have h1 : ∑' m : ℕ, 2 * c (m + 1) * r ^ (m + 1) = Real.log (1 - r) := by
        rw [← herglotz_series_integral_eq hr0 hr1, ← tsum_mul_left]
        exact tsum_congr fun m ↦ by dsimp only [c, L]; push_cast; ring
      have hlog :=
        Real.hasSum_pow_div_log_of_abs_lt_one (x := r) (by rw [abs_of_pos hr0]; exact hr1)
      have hs_2c : Summable fun m : ℕ ↦ 2 * c (m + 1) * r ^ (m + 1) :=
        (hs_c.mul_left 2).congr fun m ↦ by ring
      have hsum_add := hs_2c.tsum_add hlog.summable
      rw [h1, hlog.tsum_eq, add_neg_cancel] at hsum_add
      rw [← hsum_add]; exact tsum_congr fun m ↦ by dsimp only [a]; ring
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  subst hn
  have han := coeff_zero_of_power_series_vanishes hB_pos ha_bdd ha_tsum n
  dsimp only [a, c, L] at han; push_cast at han ⊢
  have hinv : (2 * ((n : ℝ) + 1))⁻¹ = ((n : ℝ) + 1)⁻¹ / 2 := by rw [mul_inv]; ring
  linarith

/-- Sine log-circle Fourier coefficient:
`(2π)⁻¹ ∫₀^{2π} sin(kt) log ‖e^{it} - 1‖ dt = 0` for every `k : ℕ`. -/
theorem circleAverage_sin_mul_log_norm_sub_one (k : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.sin (k * t) * Real.log ‖Complex.exp (t * Complex.I) - 1‖ =
      0 := by
  let f : ℝ → ℝ := fun t ↦ Real.sin (k * t) * Real.log ‖Complex.exp (t * Complex.I) - 1‖
  have hneg : ∀ t : ℝ, f (2 * Real.pi - t) = -f t := fun t ↦ by
    have hsin : Real.sin (k * (2 * Real.pi - t)) = -Real.sin (k * t) := by
      rw [mul_sub, Real.sin_nat_mul_two_pi_sub]
    have hexp : Complex.exp (((2 * Real.pi - t : ℝ) : ℂ) * Complex.I) =
        starRingEnd ℂ (Complex.exp (t * Complex.I)) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg,
        ← Complex.exp_conj]
      simp [mul_comm]
    have hnorm : ‖Complex.exp (((2 * Real.pi - t : ℝ) : ℂ) * Complex.I) - 1‖ =
        ‖Complex.exp (t * Complex.I) - 1‖ := by
      rw [hexp, show starRingEnd ℂ (Complex.exp (t * Complex.I)) - 1 =
        starRingEnd ℂ (Complex.exp (t * Complex.I) - 1) by simp, Complex.norm_conj]
    dsimp only [f]; rw [hsin, hnorm, neg_mul]
  have hsub :
      ∫ t in (0 : ℝ)..(2 * Real.pi), f t =
        ∫ t in (0 : ℝ)..(2 * Real.pi), f (2 * Real.pi - t) := by
    rw [intervalIntegral.integral_comp_sub_left f (2 * Real.pi)]; simp
  simp_rw [hneg, intervalIntegral.integral_neg] at hsub
  have hint0 : ∫ t in (0 : ℝ)..(2 * Real.pi), f t = 0 := by linarith
  exact (congrArg ((2 * Real.pi)⁻¹ * ·) hint0).trans (mul_zero _)

/-- Phase-shifted log-circle Fourier integral identity: for every `k ≥ 1` and `θ, φ : ℝ`,
`(2π)⁻¹ ∫₀^{2π} (1 + cos(kt - φ)) log ‖e^{it} - e^{iθ}‖ dt = -(2k)⁻¹ cos(kθ - φ)`. -/
theorem circleAverage_one_add_cos_mul_log_norm_sub_exp {k : ℕ} (hk : 1 ≤ k) (θ φ : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (1 + Real.cos (k * t - φ)) *
          Real.log ‖Complex.exp (t * Complex.I) - Complex.exp (θ * Complex.I)‖ =
      -((2 * (k : ℝ))⁻¹) * Real.cos (k * θ - φ) := by
  let L₀ : ℝ → ℝ := fun s ↦ Real.log ‖Complex.exp (s * Complex.I) - 1‖
  have hnorm_shift : ∀ t : ℝ,
      ‖Complex.exp (t * Complex.I) - Complex.exp (θ * Complex.I)‖ =
        ‖Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I) - 1‖ := fun t ↦ by
    have hfac : Complex.exp (t * Complex.I) - Complex.exp (θ * Complex.I) =
        Complex.exp (θ * Complex.I) * (Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add,
        show (θ : ℂ) * Complex.I + ((t - θ : ℝ) : ℂ) * Complex.I = (t : ℂ) * Complex.I by
          push_cast; ring]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let g : ℝ → ℝ := fun t ↦ (1 + Real.cos (k * t - φ)) * L₀ (t - θ)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    have hcos_per : Real.cos ((k : ℝ) * (t + 2 * Real.pi) - φ) = Real.cos (k * t - φ) := by
      rw [show (k : ℝ) * (t + 2 * Real.pi) - φ = (k * t - φ) + k * (2 * Real.pi) by ring]
      exact (Real.cos_periodic.nat_mul k) (k * t - φ)
    have hexp_per : Complex.exp (((t + 2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I) := by
      push_cast
      rw [show (↑t + 2 * ↑Real.pi - ↑θ) * Complex.I =
        (↑t - ↑θ) * Complex.I + 2 * ↑Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    dsimp only [g, L₀]; rw [hcos_per, hexp_per]
  have hshift : ∫ t in (0 : ℝ)..(2 * Real.pi), g t = ∫ s in (0 : ℝ)..(2 * Real.pi), g (s + θ) := by
    rw [intervalIntegral.integral_comp_add_right g θ, zero_add, add_comm (2 * Real.pi) θ]
    simpa only [zero_add] using hg_per.intervalIntegral_add_eq 0 θ
  have hL₀_int : IntervalIntegrable L₀ volume 0 (2 * Real.pi) :=
    intervalIntegrable_log_norm_exp_sub_const 1
  have hcos_int : IntervalIntegrable (fun s ↦ Real.cos (k * s) * L₀ s) volume 0 (2 * Real.pi) :=
    hL₀_int.continuousOn_mul (by fun_prop : Continuous fun s : ℝ ↦ Real.cos (k * s)).continuousOn
  have hsin_int : IntervalIntegrable (fun s ↦ Real.sin (k * s) * L₀ s) volume 0 (2 * Real.pi) :=
    hL₀_int.continuousOn_mul (by fun_prop : Continuous fun s : ℝ ↦ Real.sin (k * s)).continuousOn
  have hexpand : ∀ s : ℝ, g (s + θ) = L₀ s +
      Real.cos (k * θ - φ) * (Real.cos (k * s) * L₀ s) -
      Real.sin (k * θ - φ) * (Real.sin (k * s) * L₀ s) := fun s ↦ by
    dsimp only [g]
    rw [add_sub_cancel_right, show (k : ℝ) * (s + θ) - φ = k * s + (k * θ - φ) by ring,
      Real.cos_add]; ring
  have hL₀_avg : (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), L₀ s = 0 := by
    simpa [Real.circleAverage_def, smul_eq_mul, circleMap, L₀] using
      circleAverage_log_norm_sub_const₁ (a := (1 : ℂ)) norm_one
  have hcos_avg := circleAverage_cos_mul_log_norm_sub_one hk
  have hsin_avg := circleAverage_sin_mul_log_norm_sub_one k
  calc
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (1 + Real.cos (k * t - φ)) *
          Real.log ‖Complex.exp (t * Complex.I) - Complex.exp (θ * Complex.I)‖
      = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g t :=
        congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun t _ ↦ by
          dsimp only [g, L₀]; rw [hnorm_shift t])
    _ = (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), g (s + θ) := by rw [hshift]
    _ = (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi),
          (L₀ s + Real.cos (k * θ - φ) * (Real.cos (k * s) * L₀ s) -
            Real.sin (k * θ - φ) * (Real.sin (k * s) * L₀ s)) :=
        congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun s _ ↦ hexpand s)
    _ = ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), L₀ s) +
          Real.cos (k * θ - φ) *
            ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (k * s) * L₀ s) -
          Real.sin (k * θ - φ) *
            ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (k * s) * L₀ s) := by
        rw [intervalIntegral.integral_sub
            (hL₀_int.add (hcos_int.const_mul _)) (hsin_int.const_mul _),
          intervalIntegral.integral_add hL₀_int (hcos_int.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    _ = -((2 * (k : ℝ))⁻¹) * Real.cos (k * θ - φ) := by
        rw [hL₀_avg, hcos_avg, hsin_avg]; ring

end Complex

/-! ### Radial Reduction and Linear Exponential-Sum Bound -/

namespace Polynomial

open MeasureTheory

/-- **Radial-to-circle distance inequality**: for any $r > 0$ and $t, \theta \in \mathbb{R}$,
$|e^{it} - e^{i\theta}| \le |e^{it} - r e^{i\theta}| / \sqrt{r}$. -/
theorem norm_exp_sub_mul_exp_ge {r : ℝ} (hr : 0 < r) (t θ : ℝ) :
    ‖Complex.exp (t * Complex.I) - Complex.exp (θ * Complex.I)‖ ≤
      ‖Complex.exp (t * Complex.I) - (r : ℂ) * Complex.exp (θ * Complex.I)‖ / Real.sqrt r := by
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  rw [← sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hsqrt_pos.le),
    div_pow, Real.sq_sqrt hr.le, le_div_iff₀ hr, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  have hcos : ∀ s : ℝ,
      Complex.normSq (Complex.exp (t * Complex.I) - (s : ℂ) * Complex.exp (θ * Complex.I)) =
        1 + s ^ 2 - 2 * s * Real.cos (t - θ) := fun s ↦ by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    calc
      (Real.cos t - s * Real.cos θ) * (Real.cos t - s * Real.cos θ) +
          (Real.sin t - s * Real.sin θ) * (Real.sin t - s * Real.sin θ)
        = (Real.cos t ^ 2 + Real.sin t ^ 2) + s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
            2 * s * (Real.cos t * Real.cos θ + Real.sin t * Real.sin θ) := by ring
      _ = 1 + s ^ 2 - 2 * s * Real.cos (t - θ) := by
        rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub]; ring
  have h1 := hcos 1
  simp only [Complex.ofReal_one, one_mul, one_pow] at h1
  rw [h1, hcos r]; nlinarith [sq_nonneg (r - 1)]

private lemma norm_multiset_prod_complex (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma multiset_sum_map_le {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (h : ∀ x ∈ s, f x ≤ g x) : (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

/-- Pointwise upper bound on the logarithmic circle-projected root sum: whenever `P.coeff 0 ≠ 0`
and $e^{it}$ avoids the unit-circle projections $e^{i\,\mathrm{angleTwoPi}(\alpha)}$ of all roots
$\alpha$ of $P$, $\sum_{\alpha} \log |e^{it} - e^{i\,\mathrm{angleTwoPi}(\alpha)}| \le
\log \mathrm{erdosTuranHeight}(P)$. -/
theorem sum_log_norm_exp_sub_angleTwoPi_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) {t : ℝ}
    (hne : ∀ α ∈ P.roots,
      Complex.exp (t * Complex.I) ≠ Complex.exp (angleTwoPi α * Complex.I)) :
    (P.roots.map (fun α ↦
        Real.log ‖Complex.exp (t * Complex.I) - Complex.exp (angleTwoPi α * Complex.I)‖)).sum ≤
      Real.log P.erdosTuranHeight := by
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  have hlc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hα0 : ∀ α ∈ P.roots, α ≠ 0 := fun α hα hzero ↦ by
    have hrt : P.IsRoot 0 := hzero ▸ (mem_roots hP).mp hα
    exact h0 (coeff_zero_eq_eval_zero P ▸ hrt)
  set z : ℂ := Complex.exp (t * Complex.I)
  have hfac : P = C P.leadingCoeff * (P.roots.map (fun α ↦ X - C α)).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have heval_z : ‖P.eval z‖ = ‖P.leadingCoeff‖ * (P.roots.map (fun α ↦ ‖z - α‖)).prod := by
    conv_lhs => rw [hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, norm_mul, norm_multiset_prod_complex,
      Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  have heval_0 : ‖P.coeff 0‖ = ‖P.leadingCoeff‖ * (P.roots.map (fun α ↦ ‖α‖)).prod := by
    conv_lhs => rw [coeff_zero_eq_eval_zero, hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, norm_mul, norm_multiset_prod_complex,
      Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, eval_sub, eval_X, eval_C, zero_sub, norm_neg]
  have hdenom_eq : ‖P.leadingCoeff‖ * (P.roots.map (fun α ↦ Real.sqrt ‖α‖)).prod =
      Real.sqrt (‖P.coeff 0‖ * ‖P.leadingCoeff‖) := by
    have hnonneg1 : 0 ≤ ‖P.leadingCoeff‖ * (P.roots.map (fun α ↦ Real.sqrt ‖α‖)).prod :=
      mul_nonneg (norm_nonneg _) (Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx; exact Real.sqrt_nonneg _)
    refine (sq_eq_sq₀ hnonneg1 (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow, ← Multiset.prod_map_pow,
      show P.roots.map (fun α ↦ (Real.sqrt ‖α‖) ^ 2) = P.roots.map (fun α ↦ ‖α‖) from
        Multiset.map_congr rfl fun α _ ↦ Real.sq_sqrt (norm_nonneg α), heval_0]
    ring
  have hterm_pos : ∀ α ∈ P.roots, 0 < ‖z - Complex.exp (angleTwoPi α * Complex.I)‖ :=
    fun α hα ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hne α hα))
  have hterm_le : ∀ α ∈ P.roots,
      ‖z - Complex.exp (angleTwoPi α * Complex.I)‖ ≤ ‖z - α‖ / Real.sqrt ‖α‖ := fun α hα ↦ by
    have hrad := norm_exp_sub_mul_exp_ge (norm_pos_iff.mpr (hα0 α hα)) t (angleTwoPi α)
    rwa [norm_mul_exp_angleTwoPi_mul_I α] at hrad
  have hza_pos : ∀ α ∈ P.roots, 0 < ‖z - α‖ / Real.sqrt ‖α‖ := fun α hα ↦
    lt_of_lt_of_le (hterm_pos α hα) (hterm_le α hα)
  have hprod_ne : ∀ x ∈ P.roots.map (fun α ↦ ‖z - α‖ / Real.sqrt ‖α‖), x ≠ 0 := fun x hx ↦ by
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx; exact (hza_pos α hα).ne'
  have hprod_eq : (P.roots.map (fun α ↦ ‖z - α‖ / Real.sqrt ‖α‖)).prod =
      ‖P.eval z‖ / Real.sqrt (‖P.coeff 0‖ * ‖P.leadingCoeff‖) := by
    have hsplit : (P.roots.map (fun α ↦ ‖z - α‖ / Real.sqrt ‖α‖)).prod *
        (P.roots.map (fun α ↦ Real.sqrt ‖α‖)).prod = (P.roots.map (fun α ↦ ‖z - α‖)).prod := by
      rw [← Multiset.prod_map_mul]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun α hα ↦
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hα0 α hα))).ne')
    have hdenom_pos : Real.sqrt (‖P.coeff 0‖ * ‖P.leadingCoeff‖) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (norm_pos_iff.mpr h0) (norm_pos_iff.mpr hlc0))).ne'
    rw [eq_div_iff hdenom_pos, ← hdenom_eq, mul_left_comm, hsplit, heval_z]
  have hprod_pos : 0 < (P.roots.map (fun α ↦ ‖z - α‖ / Real.sqrt ‖α‖)).prod :=
    Multiset.prod_pos fun x hx ↦ by
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx; exact hza_pos α hα
  have hprod_le_height :
      (P.roots.map (fun α ↦ ‖z - α‖ / Real.sqrt ‖α‖)).prod ≤ P.erdosTuranHeight := by
    rw [hprod_eq, erdosTuranHeight_def]
    exact div_le_div_of_nonneg_right
      (norm_eval_le_circleSupNorm_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I t))
      (Real.sqrt_nonneg _)
  calc
    (P.roots.map (fun α ↦ Real.log ‖z - Complex.exp (angleTwoPi α * Complex.I)‖)).sum
      ≤ (P.roots.map (fun α ↦ Real.log (‖z - α‖ / Real.sqrt ‖α‖))).sum :=
        multiset_sum_map_le P.roots _ _ fun α hα ↦
          Real.log_le_log (hterm_pos α hα) (hterm_le α hα)
    _ = Real.log (P.roots.map (fun α ↦ ‖z - α‖ / Real.sqrt ‖α‖)).prod := by
        rw [show P.roots.map (fun α ↦ Real.log (‖z - α‖ / Real.sqrt ‖α‖)) =
          (P.roots.map (fun α ↦ ‖z - α‖ / Real.sqrt ‖α‖)).map Real.log from
            by rw [Multiset.map_map]; rfl, Real.log_multiset_prod hprod_ne]
    _ ≤ Real.log P.erdosTuranHeight := Real.log_le_log hprod_pos hprod_le_height

private lemma intervalIntegrable_multiset_sum {α : Type*} (s : Multiset α) (F : α → ℝ → ℝ)
    {a b : ℝ} (hF : ∀ x ∈ s, IntervalIntegrable (F x) volume a b) :
    IntervalIntegrable (fun t ↦ (s.map (fun x ↦ F x t)).sum) volume a b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hF x (Multiset.mem_cons_self _ _)).add
      (ih fun y hy ↦ hF y (Multiset.mem_cons_of_mem hy))

private lemma integral_multiset_sum {α : Type*} (s : Multiset α) (F : α → ℝ → ℝ)
    {a b : ℝ} (hF : ∀ x ∈ s, IntervalIntegrable (F x) volume a b) :
    (s.map (fun x ↦ ∫ t in a..b, F x t)).sum =
      ∫ t in a..b, (s.map (fun x ↦ F x t)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih fun y hy ↦ hF y (Multiset.mem_cons_of_mem hy),
      ← intervalIntegral.integral_add (hF x (Multiset.mem_cons_self _ _))
        (intervalIntegrable_multiset_sum t F fun y hy ↦ hF y (Multiset.mem_cons_of_mem hy))]

/-- **Linear Erdős–Turán exponential-sum bound**: for every $P \in \mathbb{C}[X]$ with
$P(0) \neq 0$ and every $k \ge 1$,
$\left|\sum_{\alpha \in \mathcal{Z}(P)} e^{i k\,\mathrm{angleTwoPi}(\alpha)}\right| \le
2k\,\log \mathrm{erdosTuranHeight}(P)$. -/
theorem norm_sum_exp_roots_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ‖(P.roots.map (fun α ↦
        Complex.exp (((k : ℝ) * angleTwoPi α : ℝ) * Complex.I))).sum‖ ≤
      2 * (k : ℝ) * Real.log P.erdosTuranHeight := by
  let S : ℂ := (P.roots.map (fun α ↦
    Complex.exp (((k : ℝ) * angleTwoPi α : ℝ) * Complex.I))).sum
  let φ : ℝ := S.arg
  have hS_norm : ‖S‖ = (P.roots.map (fun α ↦ Real.cos ((k : ℝ) * angleTwoPi α - φ))).sum := by
    have hpolar : S * Complex.exp (-((φ : ℂ) * Complex.I)) = (‖S‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I S]
      rw [mul_assoc, ← Complex.exp_add]; simp [φ]
    have hS_mul : S * Complex.exp (-((φ : ℂ) * Complex.I)) =
        (P.roots.map (fun α ↦
          Complex.exp (((k : ℝ) * angleTwoPi α - φ : ℝ) * Complex.I))).sum := by
      dsimp only [S]; rw [← Multiset.sum_map_mul_right]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ ?_)
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    let reHom : ℂ →+ ℝ :=
      { toFun := Complex.re, map_zero' := Complex.zero_re, map_add' := Complex.add_re }
    have hre : ‖S‖ = reHom (S * Complex.exp (-((φ : ℂ) * Complex.I))) := by
      rw [hpolar]; exact (Complex.ofReal_re _).symm
    rw [hre, hS_mul, reHom.map_multiset_sum, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ Complex.exp_ofReal_mul_I_re _)
  let F : ℂ → ℝ → ℝ := fun α t ↦
    (1 - Real.cos (k * t - φ)) *
      Real.log ‖Complex.exp (t * Complex.I) - Complex.exp (angleTwoPi α * Complex.I)‖
  have hF_int : ∀ α : ℂ, IntervalIntegrable (F α) volume 0 (2 * Real.pi) := fun α ↦ by
    have hm : MeromorphicOn (fun z : ℂ ↦ z - Complex.exp (angleTwoPi α * Complex.I))
        (Metric.sphere 0 |1|) := fun z _ ↦ by fun_prop
    have hlog : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖Complex.exp (t * Complex.I) -
        Complex.exp (angleTwoPi α * Complex.I)‖) volume 0 (2 * Real.pi) := by
      simpa [CircleIntegrable, circleMap] using hm.circleIntegrable_log_norm
    exact hlog.continuousOn_mul
      (by fun_prop : Continuous fun t : ℝ ↦ 1 - Real.cos (k * t - φ)).continuousOn
  have hterm : ∀ α : ℂ, Real.cos ((k : ℝ) * angleTwoPi α - φ) =
      (2 * (k : ℝ)) * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), F α t) := fun α ↦ by
    have hint := Complex.circleAverage_one_add_cos_mul_log_norm_sub_exp hk (angleTwoPi α)
      (φ + Real.pi)
    have hcos_eq : ∀ x : ℝ, 1 + Real.cos (x - (φ + Real.pi)) = 1 - Real.cos (x - φ) := fun x ↦ by
      rw [show x - (φ + Real.pi) = (x - φ) - Real.pi by ring, Real.cos_sub_pi]; ring
    have hcos_rhs : Real.cos ((k : ℝ) * angleTwoPi α - (φ + Real.pi)) =
        -Real.cos ((k : ℝ) * angleTwoPi α - φ) := by
      rw [show (k : ℝ) * angleTwoPi α - (φ + Real.pi) =
        ((k : ℝ) * angleTwoPi α - φ) - Real.pi by ring, Real.cos_sub_pi]
    simp_rw [hcos_eq] at hint
    rw [hcos_rhs, neg_mul_neg] at hint
    dsimp only [F]
    rw [hint, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * (k : ℝ)) ≠ 0), one_mul]
  have hS_int : ‖S‖ = (2 * (k : ℝ)) * ((2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi), (P.roots.map (fun α ↦ F α t)).sum) := by
    rw [hS_norm, ← integral_multiset_sum P.roots F fun α _ ↦ hF_int α,
      ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ hterm α)
  have hbad_null : volume {t : ℝ | ¬ ∀ α ∈ P.roots,
      Complex.exp (t * Complex.I) ≠ Complex.exp (angleTwoPi α * Complex.I)} = 0 := by
    have hset : {t : ℝ | ¬ ∀ α ∈ P.roots,
        Complex.exp (t * Complex.I) ≠ Complex.exp (angleTwoPi α * Complex.I)} =
        ⋃ α ∈ P.roots.toFinset,
          circleMap 0 1 ⁻¹' {Complex.exp (angleTwoPi α * Complex.I)} := by
      ext t
      simp only [Set.mem_ofPred_eq, Classical.not_forall, not_not, Set.mem_iUnion,
        Multiset.mem_toFinset, exists_prop, Set.mem_preimage, Set.mem_singleton_iff, circleMap,
        zero_add, Complex.ofReal_one, one_mul]
    rw [hset]
    exact ((P.roots.toFinset.finite_toSet.countable).biUnion fun α _ ↦
      (Set.countable_singleton _).preimage_circleMap 0 one_ne_zero).measure_zero volume
  have hmono_ae :
      ∫ t in (0 : ℝ)..(2 * Real.pi), (P.roots.map (fun α ↦ F α t)).sum ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (1 - Real.cos (k * t - φ)) * Real.log P.erdosTuranHeight := by
    refine intervalIntegral.integral_mono_ae Real.two_pi_pos.le
      (intervalIntegrable_multiset_sum P.roots F fun α _ ↦ hF_int α)
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)) ?_
    filter_upwards [ae_iff.mpr hbad_null] with t ht
    have hF_eq : (P.roots.map (fun α ↦ F α t)).sum = (1 - Real.cos (k * t - φ)) *
        (P.roots.map (fun α ↦ Real.log
          ‖Complex.exp (t * Complex.I) - Complex.exp (angleTwoPi α * Complex.I)‖)).sum := by
      dsimp only [F]; rw [← Multiset.sum_map_mul_left]
    rw [hF_eq]
    exact mul_le_mul_of_nonneg_left (sum_log_norm_exp_sub_angleTwoPi_le h0 ht)
      (sub_nonneg.mpr (Real.cos_le_one _))
  have hrhs_eval : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      (1 - Real.cos (k * t - φ)) * Real.log P.erdosTuranHeight = Real.log P.erdosTuranHeight := by
    have hcos0 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * t - φ) = 0 := by
      have hderiv : ∀ t ∈ Set.uIcc 0 (2 * Real.pi),
          HasDerivAt (fun x : ℝ ↦ Real.sin ((k : ℝ) * x - φ) / (k : ℝ))
            (Real.cos ((k : ℝ) * t - φ)) t := fun t _ ↦ by
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x - φ) (k : ℝ) t := by
          simpa using ((hasDerivAt_id t).const_mul (k : ℝ)).sub_const φ
        convert (hd.sin).div_const (k : ℝ) using 1; field_simp [hk_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
      simp [Real.sin_nat_mul_two_pi_sub]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hcos0, sub_zero, mul_one,
      ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  rw [hS_int]
  calc
    (2 * (k : ℝ)) * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (P.roots.map (fun α ↦ F α t)).sum)
      ≤ (2 * (k : ℝ)) * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (1 - Real.cos (k * t - φ)) * Real.log P.erdosTuranHeight) := by gcongr
    _ = 2 * (k : ℝ) * Real.log P.erdosTuranHeight := by rw [hrhs_eval]

end Polynomial

end
