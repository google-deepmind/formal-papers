module

public import PaperLib.Probability.FreeProbability.QGaussian.QHermite
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Polynomial

/-!
# Univariate and Bivariate $q$-Gaussian Probability Measures and Poisson Kernel

This module constructs the univariate and bivariate $q$-Gaussian probability measures for
`|q| < 1` and `|ρ| < 1` in `namespace PaperLib.ProbabilityTheory`, proves exact orthogonality of
continuous and rescaled $q$-Hermite polynomials, and establishes the bivariate Poisson kernel
bilinear expansion and full-box topological support:

1. **The $q$-Gaussian angular density and univariate measure**:
   `qGaussianThetaDensity`, `qGaussianThetaMeasure`, `qGaussianMeasure`, nonnegativity, strict
   positivity on `(0, π)`, continuity, evenness, `π`-periodicity, Jacobi triple-product Fourier
   expansion (`qPochhammerInf_theta_fourier`), continuous $q$-Hermite orthogonality on `[0, π]`
   (`integral_continuousQHermite_mul_qGaussianThetaDensity`), compact support, and rescaled
   $q$-Hermite orthogonality (`integral_qHermite_mul_qHermite_qGaussianMeasure`).
2. **Bivariate $q$-Poisson kernel and bivariate $q$-Gaussian measure**:
   `qPoissonKernelTheta`, strict positivity and uniform positive lower/upper bounds, joint
   continuity, bilinear series expansion (`hasSum_qPoissonKernelTheta`), `qBivariateThetaMeasure`,
   `qBivariateMeasure`, mixed rescaled $q$-Hermite moments
   (`integral_qHermite_mul_qHermite_qBivariateMeasure`), and the full-box support theorem
   (`nonneg_on_box_of_ae_nonneg_qBivariateMeasure`).

## Main declarations

* `PaperLib.ProbabilityTheory.qGaussianThetaDensity`,
  `PaperLib.ProbabilityTheory.qGaussianThetaDensity_def`,
  `PaperLib.ProbabilityTheory.qGaussianThetaDensity_nonneg`,
  `PaperLib.ProbabilityTheory.qGaussianThetaDensity_pos`,
  `PaperLib.ProbabilityTheory.continuous_qGaussianThetaDensity`,
  `PaperLib.ProbabilityTheory.qGaussianThetaDensity_even`,
  `PaperLib.ProbabilityTheory.qGaussianThetaDensity_periodic`,
  `PaperLib.ProbabilityTheory.qPochhammerInf_theta_fourier`,
  `PaperLib.ProbabilityTheory.integral_continuousQHermite_mul_qGaussianThetaDensity`.
* `PaperLib.ProbabilityTheory.qGaussianThetaMeasure`,
  `PaperLib.ProbabilityTheory.qGaussianThetaMeasure_def`,
  `PaperLib.ProbabilityTheory.qGaussianMeasure`, `PaperLib.ProbabilityTheory.qGaussianMeasure_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_qGaussianThetaMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_qGaussianMeasure`,
  `PaperLib.ProbabilityTheory.qGaussianMeasure_compl_Icc_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_qHermite_mul_qHermite_qGaussianMeasure`,
  `PaperLib.ProbabilityTheory.integral_qHermite_sq_qGaussianMeasure`.
* `PaperLib.ProbabilityTheory.qPoissonKernelTheta`,
  `PaperLib.ProbabilityTheory.qPoissonKernelTheta_def`,
  `PaperLib.ProbabilityTheory.qPoissonKernelTheta_pos`,
  `PaperLib.ProbabilityTheory.exists_pos_le_qPoissonKernelTheta`,
  `PaperLib.ProbabilityTheory.continuous_qPoissonKernelTheta`,
  `PaperLib.ProbabilityTheory.exists_qPoissonKernelTheta_le`,
  `PaperLib.ProbabilityTheory.hasSum_qPoissonKernelTheta`.
* `PaperLib.ProbabilityTheory.qBivariateThetaMeasure`,
  `PaperLib.ProbabilityTheory.qBivariateThetaMeasure_def`,
  `PaperLib.ProbabilityTheory.qBivariateMeasure`,
  `PaperLib.ProbabilityTheory.qBivariateMeasure_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_qBivariateThetaMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_qBivariateMeasure`,
  `PaperLib.ProbabilityTheory.qBivariateMeasure_compl_box_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_qHermite_mul_qHermite_qBivariateMeasure`,
  `PaperLib.ProbabilityTheory.nonneg_on_box_of_ae_nonneg_qBivariateMeasure`.

## References

* Bożejko–Kümmerer–Speicher (1997), *$q$-Gaussian processes: non-commutative and classical
  aspects*, Comm. Math. Phys. 185, Section 1 (Theorem 1.10).
* Ismail–Stanton–Viennot (1987), *The combinatorics of $q$-Hermite polynomials and the Askey–Wilson
  integral*, European J. Combin. 8, 379–392.
* Bryc (2001), *Stationary random fields with linear regressions*, Ann. Probab. 29, 504–519
  (Lemma 8.1, Poisson kernel density).
* arXiv:math_0009023 (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Polynomial
open scoped ENNReal NNReal Real

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: The $q$-Gaussian Angular Density and Fourier Expansion -/

section ThetaDensity

/-- The angular density of the $q$-Gaussian measure on `[0, π]`:
$w_q(\theta) = \frac{1}{2\pi} (q; q)_\infty \lvert (e^{2 i \theta}; q)_\infty \rvert^2$. -/
@[expose] noncomputable def qGaussianThetaDensity (q θ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)).re *
    ‖TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * θ)) (q : ℂ)‖ ^ 2

/-- Defining expression for `qGaussianThetaDensity`. -/
theorem qGaussianThetaDensity_def (q θ : ℝ) :
    qGaussianThetaDensity q θ =
      (1 / (2 * Real.pi)) * (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)).re *
        ‖TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * θ)) (q : ℂ)‖ ^ 2 := rfl

/-- Nonnegativity of `qGaussianThetaDensity q θ` for `|q| < 1`. -/
theorem qGaussianThetaDensity_nonneg {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    0 ≤ qGaussianThetaDensity q θ := by
  rw [qGaussianThetaDensity_def]
  have hre := (qPochhammerInf_ofReal_eq_and_pos hq hq).2.le
  positivity

private lemma star_exp_I_mul (α : ℝ) :
    star (Complex.exp (Complex.I * α)) = Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * α)) = _
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; push_cast; ring

private lemma star_exp_two_I_mul (θ : ℝ) :
    star (Complex.exp (2 * Complex.I * θ)) = Complex.exp (2 * Complex.I * ((-θ : ℝ) : ℂ)) := by
  have h1 : Complex.exp (2 * Complex.I * θ) = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  have h2 : Complex.exp (2 * Complex.I * ((-θ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-(2 * θ) : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [h1, h2, star_exp_I_mul]

private lemma exp_two_mul_I_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Complex.exp (2 * Complex.I * θ) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hre : (2 * (θ : ℂ) : ℂ) = (n : ℂ) * (2 * Real.pi) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination hn
  have hreal : 2 * θ = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast hre
  have hn_pos : 0 < n := by
    by_contra hle
    have hn0 : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr (not_lt.mp hle)
    have hrhs : (n : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 (by positivity)
    linarith [hθ.1]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  linarith [hθ.2, show 2 * Real.pi ≤ (n : ℝ) * (2 * Real.pi) by nlinarith [Real.pi_pos]]

/-- Strict positivity of `qGaussianThetaDensity q θ` on `(0, π)` for `|q| < 1`. -/
theorem qGaussianThetaDensity_pos {q : ℝ} (hq : |q| < 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < qGaussianThetaDensity q θ := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  rw [qGaussianThetaDensity_def]
  have hre := (qPochhammerInf_ofReal_eq_and_pos hq hq).2
  have hexp_norm : ‖Complex.exp (2 * Complex.I * θ)‖ = 1 := by
    rw [show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hne : TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * θ)) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_le_one hq_norm hexp_norm.le
      (exp_two_mul_I_ne_one_of_mem_Ioo hθ)
  have : 0 < ‖TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * θ)) (q : ℂ)‖ :=
    norm_pos_iff.mpr hne
  positivity

/-- Continuity of `θ ↦ qGaussianThetaDensity q θ` for `|q| < 1`. -/
theorem continuous_qGaussianThetaDensity {q : ℝ} (hq : |q| < 1) :
    Continuous (qGaussianThetaDensity q) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have hinf := TauCeti.continuous_qPochhammerInf_left hq_norm
  unfold qGaussianThetaDensity
  fun_prop (disch := exact hinf)

/-- Evenness of `qGaussianThetaDensity q`: `w_q(-θ) = w_q(θ)` for `|q| < 1`. -/
theorem qGaussianThetaDensity_even {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    qGaussianThetaDensity q (-θ) = qGaussianThetaDensity q θ := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  rw [qGaussianThetaDensity_def, qGaussianThetaDensity_def]
  have hstar : star (TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * θ)) (q : ℂ)) =
      TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * ((-θ : ℝ) : ℂ))) (q : ℂ) := by
    rw [TauCeti.star_qPochhammerInf hq_norm, star_exp_two_I_mul, Complex.star_def,
      Complex.conj_ofReal]
  rw [← hstar, norm_star]

/-- `π`-periodicity of `qGaussianThetaDensity q`: `w_q(θ + π) = w_q(θ)`. -/
@[simp]
theorem qGaussianThetaDensity_periodic (q θ : ℝ) :
    qGaussianThetaDensity q (θ + Real.pi) = qGaussianThetaDensity q θ := by
  rw [qGaussianThetaDensity_def, qGaussianThetaDensity_def]
  have hexp : Complex.exp (2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      Complex.exp (2 * Complex.I * θ) := by
    rw [show 2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
        2 * Complex.I * (θ : ℂ) + (1 : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hexp]

private lemma two_mul_tri_int_nonneg (k : ℤ) : 0 ≤ k * (k - 1) / 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd
  have hsq : k * (k - 1) = 2 * m := by linarith
  rw [hsq, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hge : 0 ≤ k * (k - 1) := by
    rcases le_or_gt k 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  omega

private lemma two_mul_tri_succ_int_nonneg (k : ℤ) : 0 ≤ k * (k + 1) / 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd
  have hsq : k * (k + 1) = 2 * m := by linarith
  rw [hsq, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hge : 0 ≤ k * (k + 1) := by
    rcases le_or_gt 0 k with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  omega

/-- Fourier expansion of `(q; q)_∞ (z^2; q)_∞ (z^{-2}; q)_∞` via Jacobi's Triple Product for
`‖q‖ < 1` and `z ≠ 0`. -/
theorem qPochhammerInf_theta_fourier {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum
      (fun k : ℤ ↦ (-1 : ℂ) ^ k *
        (q ^ (k * (k - 1) / 2).toNat + q ^ (k * (k + 1) / 2).toNat) * z ^ (2 * k))
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (z ^ 2) q *
        TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) q) := by
  have hz2 : z ^ (2 : ℤ) ≠ 0 := zpow_ne_zero 2 hz
  have hJTP := QCalculus.hasSum_jacobi_triple_product hq hz2
  have hfac : TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) q =
      (1 - z ^ (-2 : ℤ)) * TauCeti.qPochhammerInf (q / z ^ (2 : ℤ)) q := by
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (z ^ (-2 : ℤ))
    rwa [show z ^ (-2 : ℤ) * q = q / z ^ (2 : ℤ) by rw [zpow_neg, div_eq_mul_inv, mul_comm]]
      at hshift
  have hprod_eq :
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (z ^ 2) q *
        TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) q =
      (1 - z ^ (-2 : ℤ)) *
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (z ^ (2 : ℤ)) q *
          TauCeti.qPochhammerInf (q / z ^ (2 : ℤ)) q) := by
    rw [hfac, show z ^ (2 : ℤ) = z ^ 2 by norm_cast]; ring
  rw [hprod_eq]
  have hsum2' : HasSum
      (fun k : ℤ ↦ (-z ^ (-2 : ℤ)) *
        ((-1 : ℂ) ^ (k + 1) * q ^ ((k + 1) * ((k + 1) - 1) / 2) * (z ^ (2 : ℤ)) ^ (k + 1)))
      ((-z ^ (-2 : ℤ)) * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (z ^ (2 : ℤ)) q *
        TauCeti.qPochhammerInf (q / z ^ (2 : ℤ)) q)) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (hJTP.mul_left (-z ^ (-2 : ℤ)))
  have hcomb := hJTP.add hsum2'
  have hre : (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (z ^ (2 : ℤ)) q *
        TauCeti.qPochhammerInf (q / z ^ (2 : ℤ)) q) +
      (-z ^ (-2 : ℤ)) * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (z ^ (2 : ℤ)) q *
        TauCeti.qPochhammerInf (q / z ^ (2 : ℤ)) q) =
      (1 - z ^ (-2 : ℤ)) *
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (z ^ (2 : ℤ)) q *
          TauCeti.qPochhammerInf (q / z ^ (2 : ℤ)) q) := by ring
  rw [hre] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  have h1 : q ^ (k * (k - 1) / 2) = q ^ (k * (k - 1) / 2).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (two_mul_tri_int_nonneg k)]
  have h2 : q ^ ((k + 1) * ((k + 1) - 1) / 2) = q ^ (k * (k + 1) / 2).toNat := by
    rw [show (k + 1) * ((k + 1) - 1) / 2 = k * (k + 1) / 2 by ring_nf,
      ← zpow_natCast, Int.toNat_of_nonneg (two_mul_tri_succ_int_nonneg k)]
  have hsign : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
  have hzp1 : (z ^ (2 : ℤ)) ^ k = z ^ (2 * k) := by rw [← zpow_mul]
  have hzp2 : (-z ^ (-2 : ℤ)) * (z ^ (2 : ℤ)) ^ (k + 1) = -(z ^ (2 * k)) := by
    rw [← zpow_mul, neg_mul, mul_comm (z ^ (-2 : ℤ)), ← zpow_add₀ hz]
    congr 2; ring
  rw [h1, h2, hsign, hzp1]
  have hsplit : (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2).toNat * z ^ (2 * k) +
      (-z ^ (-2 : ℤ)) *
        (-(-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2).toNat * (z ^ (2 : ℤ)) ^ (k + 1)) =
      (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2).toNat * z ^ (2 * k) +
        (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2).toNat *
          (-((-z ^ (-2 : ℤ)) * (z ^ (2 : ℤ)) ^ (k + 1))) := by ring
  rw [hsplit, hzp2]; ring

/-- `tsum` form of `qPochhammerInf_theta_fourier`. -/
theorem qPochhammerInf_theta_fourier_tsum {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (z ^ 2) q *
        TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) q =
      ∑' k : ℤ, (-1 : ℂ) ^ k *
        (q ^ (k * (k - 1) / 2).toNat + q ^ (k * (k + 1) / 2).toNat) * z ^ (2 * k) :=
  (qPochhammerInf_theta_fourier hq hz).tsum_eq.symm

private lemma two_pi_mul_qGaussianThetaDensity_eq_fourier {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    HasSum
      (fun k : ℤ ↦ (-1 : ℂ) ^ k *
        ((q : ℂ) ^ (k * (k - 1) / 2).toNat + (q : ℂ) ^ (k * (k + 1) / 2).toNat) *
        Complex.exp (Complex.I * ((2 * k : ℤ) : ℂ) * θ))
      (2 * Real.pi * (qGaussianThetaDensity q θ : ℂ)) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  let z : ℂ := Complex.exp (Complex.I * θ)
  have hJTP := qPochhammerInf_theta_fourier hq_norm (Complex.exp_ne_zero (Complex.I * θ))
  have hz2 : z ^ 2 = Complex.exp (2 * Complex.I * θ) := by
    dsimp only [z]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hz_neg2 : z ^ (-2 : ℤ) = star (Complex.exp (2 * Complex.I * θ)) := by
    dsimp only [z]; rw [star_exp_two_I_mul, ← Complex.exp_intCast_mul]; congr 1; push_cast; ring
  have hnorm_sq : TauCeti.qPochhammerInf (z ^ 2) (q : ℂ) *
        TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) (q : ℂ) =
      ((‖TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * θ)) (q : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hz2, hz_neg2]
    have hstar : star (TauCeti.qPochhammerInf (Complex.exp (2 * Complex.I * θ)) (q : ℂ)) =
        TauCeti.qPochhammerInf (star (Complex.exp (2 * Complex.I * θ))) (q : ℂ) := by
      rw [TauCeti.star_qPochhammerInf hq_norm, Complex.star_def, Complex.conj_ofReal]
    rw [← hstar]
    change _ * (starRingEnd ℂ) _ = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdens : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qPochhammerInf (z ^ 2) (q : ℂ) *
      TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) (q : ℂ) =
      2 * Real.pi * (qGaussianThetaDensity q θ : ℂ) := by
    rw [mul_assoc, hnorm_sq, (qPochhammerInf_ofReal_eq_and_pos hq hq).1, qGaussianThetaDensity_def]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  rw [hdens] at hJTP
  refine hJTP.congr_fun fun k ↦ ?_
  rw [← Complex.exp_intCast_mul]
  congr 2; push_cast; ring

end ThetaDensity

/-! ### Section 2: Continuous $q$-Hermite Orthogonality -/

section Orthogonality

private lemma fourier_density_summable_bound {q : ℝ} (hq : |q| < 1) :
    Summable fun k : ℤ ↦
      (|q| ^ (k * (k - 1) / 2).toNat + |q| ^ (k * (k + 1) / 2).toNat) := by
  have h1 : Summable fun k : ℤ ↦ |q| ^ (k * (k - 1) / 2).toNat := by
    have hs := QCalculus.summable_norm_jacobi_triple_product
      (q := ((|q| : ℝ) : ℂ)) (z := (1 : ℂ))
      (by simpa [Complex.norm_real] using hq) one_ne_zero
    refine hs.congr fun k ↦ ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg q),
      ← zpow_natCast, Int.toNat_of_nonneg (two_mul_tri_int_nonneg k)]
  have h2 : Summable fun k : ℤ ↦ |q| ^ (k * (k + 1) / 2).toNat := by
    refine ((Equiv.addRight (1 : ℤ)).summable_iff.mpr h1).congr fun k ↦ ?_
    change |q| ^ ((k + 1) * (k + 1 - 1) / 2).toNat = _
    congr 2; ring_nf
  exact h1.add h2

private lemma integral_fourier_mode (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * θ) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast; ring
  · have hmc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hmc]
    have hp : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [← sub_eq_zero, ← mul_one (Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ))),
        ← Complex.exp_int_mul_two_pi_mul_I m, ← Complex.exp_add]
      have harg : Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) +
          (m : ℂ) * (2 * Real.pi * Complex.I) = Complex.I * (m : ℂ) * Real.pi := by
        push_cast; ring
      rw [harg, sub_self]
    rw [hp, sub_self, zero_div]

private lemma integral_exp_neg_pi_pi_mul_qGaussianThetaDensity {q : ℝ} (hq : |q| < 1) (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (m : ℂ) * θ) * (qGaussianThetaDensity q θ : ℂ) =
      if m % 2 = 0 then
        (-1 : ℂ) ^ (m / 2) *
          ((q : ℂ) ^ (-(m / 2) * (-(m / 2) - 1) / 2).toNat +
            (q : ℂ) ^ (-(m / 2) * (-(m / 2) + 1) / 2).toNat)
      else 0 := by
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hmul : (2 * Real.pi : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (m : ℂ) * θ) * (qGaussianThetaDensity q θ : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (m : ℂ) * θ) *
          (2 * Real.pi * (qGaussianThetaDensity q θ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ by ring
  let F : ℤ → ℝ → ℂ := fun k θ ↦
    (-1 : ℂ) ^ k *
      ((q : ℂ) ^ (k * (k - 1) / 2).toNat + (q : ℂ) ^ (k * (k + 1) / 2).toNat) *
      Complex.exp (Complex.I * ((m + 2 * k : ℤ) : ℂ) * θ)
  let bound : ℤ → ℝ → ℝ := fun k _ ↦
    (|q| ^ (k * (k - 1) / 2).toNat + |q| ^ (k * (k + 1) / 2).toNat)
  have hsum_F : HasSum (fun k : ℤ ↦ ∫ θ in (-Real.pi)..Real.pi, F k θ)
      (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (m : ℂ) * θ) *
          (2 * Real.pi * (qGaussianThetaDensity q θ : ℂ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound
      (fun k ↦ (by fun_prop : Continuous fun θ : ℝ ↦ F k θ).aestronglyMeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun θ _ ↦ ?_)
      (Filter.Eventually.of_forall fun _ _ ↦ fourier_density_summable_bound hq)
      (intervalIntegrable_const (c := ∑' k : ℤ,
        (|q| ^ (k * (k - 1) / 2).toNat + |q| ^ (k * (k + 1) / 2).toNat)))
      (Filter.Eventually.of_forall fun θ _ ↦ ?_)
    · dsimp only [F, bound]
      rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
        show Complex.I * ((m + 2 * k : ℤ) : ℂ) * θ =
          (((m + 2 * k : ℤ) : ℝ) * θ : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      refine (norm_add_le _ _).trans ?_
      simp [norm_pow, Complex.norm_real]
    · have hpt := (two_pi_mul_qGaussianThetaDensity_eq_fourier hq θ).mul_left
        (Complex.exp (Complex.I * (m : ℂ) * θ))
      refine hpt.congr_fun fun k ↦ ?_
      dsimp only [F]
      have hexp : Complex.exp (Complex.I * (m : ℂ) * θ) *
          Complex.exp (Complex.I * ((2 * k : ℤ) : ℂ) * θ) =
          Complex.exp (Complex.I * ((m + 2 * k : ℤ) : ℂ) * θ) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
  have hterm : ∀ k : ℤ, ∫ θ in (-Real.pi)..Real.pi, F k θ =
      if m + 2 * k = 0 then
        (2 * Real.pi : ℂ) * (-1 : ℂ) ^ k *
          ((q : ℂ) ^ (k * (k - 1) / 2).toNat + (q : ℂ) ^ (k * (k + 1) / 2).toNat)
      else 0 := fun k ↦ by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_fourier_mode (m + 2 * k)]
    split_ifs <;> ring
  have heval_sum : ∑' k : ℤ, (∫ θ in (-Real.pi)..Real.pi, F k θ) =
      (2 * Real.pi : ℂ) *
        if m % 2 = 0 then
          (-1 : ℂ) ^ (m / 2) *
            ((q : ℂ) ^ (-(m / 2) * (-(m / 2) - 1) / 2).toNat +
              (q : ℂ) ^ (-(m / 2) * (-(m / 2) + 1) / 2).toNat)
        else 0 := by
    simp_rw [hterm]
    split_ifs with hm
    · have hk_eq : ∀ k : ℤ, m + 2 * k = 0 ↔ k = -(m / 2) := fun k ↦ by omega
      simp_rw [hk_eq]
      rw [tsum_ite_eq]
      have hsign : (-1 : ℂ) ^ (-(m / 2)) = (-1 : ℂ) ^ (m / 2) := by
        rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
      rw [hsign]; ring
    · have hzero : ∀ k : ℤ, (if m + 2 * k = 0 then
          (2 * Real.pi : ℂ) * (-1 : ℂ) ^ k *
            ((q : ℂ) ^ (k * (k - 1) / 2).toNat + (q : ℂ) ^ (k * (k + 1) / 2).toNat)
          else 0) = 0 := fun k ↦ by split_ifs with hk <;> [omega; rfl]
      simp_rw [hzero, tsum_zero, mul_zero]
  have htot := hsum_F.tsum_eq.symm.trans heval_sum
  rw [← hmul] at htot
  exact mul_left_cancel₀ hpi_ne htot

private lemma integral_even_zero_pi_eq_half {g : ℝ → ℂ} (hg : Continuous g)
    (heven : ∀ θ, g (-θ) = g θ) :
    ∫ θ in (0 : ℝ)..Real.pi, g θ = (1 / 2 : ℂ) * ∫ θ in (-Real.pi)..Real.pi, g θ := by
  have hneg : ∫ θ in (-Real.pi)..0, g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hs := intervalIntegral.integral_comp_neg g (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at hs
    rw [← hs]
    exact intervalIntegral.integral_congr fun θ _ ↦ (heven θ).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-Real.pi) 0)
    (hg.intervalIntegrable (μ := volume) 0 Real.pi)
  rw [← hsplit, hneg]
  ring

private lemma continuousQHermite_orthog_inner {q : ℝ} (hq : |q| < 1) (n m : ℕ) (hmn : m ≤ n) :
    ∫ θ in (0 : ℝ)..Real.pi,
        (continuousQHermite q n).eval (Real.cos θ) *
          (continuousQHermite q m).eval (Real.cos θ) * qGaussianThetaDensity q θ =
      if n = m then TauCeti.qPochhammer q q n else 0 := by
  have hcont_g : Continuous fun θ : ℝ ↦
      (continuousQHermite (q : ℂ) n).eval (Real.cos θ : ℂ) *
        (continuousQHermite (q : ℂ) m).eval (Real.cos θ : ℂ) *
        (qGaussianThetaDensity q θ : ℂ) :=
    (((continuousQHermite (q : ℂ) n).continuous.comp
        (Complex.continuous_ofReal.comp Real.continuous_cos)).mul
      ((continuousQHermite (q : ℂ) m).continuous.comp
        (Complex.continuous_ofReal.comp Real.continuous_cos))).mul
      (Complex.continuous_ofReal.comp (continuous_qGaussianThetaDensity hq))
  have h_even_int :
      ((∫ θ in (0 : ℝ)..Real.pi,
          (continuousQHermite q n).eval (Real.cos θ) *
            (continuousQHermite q m).eval (Real.cos θ) * qGaussianThetaDensity q θ : ℝ) : ℂ) =
        (1 / 2 : ℂ) *
          ∫ θ in (-Real.pi)..Real.pi,
            (continuousQHermite (q : ℂ) n).eval (Real.cos θ : ℂ) *
              (continuousQHermite (q : ℂ) m).eval (Real.cos θ : ℂ) *
              (qGaussianThetaDensity q θ : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hcast_eq : (fun θ : ℝ ↦
          (((continuousQHermite q n).eval (Real.cos θ) *
            (continuousQHermite q m).eval (Real.cos θ) * qGaussianThetaDensity q θ : ℝ) : ℂ)) =
        fun θ : ℝ ↦ (continuousQHermite (q : ℂ) n).eval (Real.cos θ : ℂ) *
          (continuousQHermite (q : ℂ) m).eval (Real.cos θ : ℂ) *
          (qGaussianThetaDensity q θ : ℂ) := by
      ext θ; push_cast [eval_continuousQHermite_ofReal]; rfl
    rw [hcast_eq, integral_even_zero_pi_eq_half hcont_g (fun θ ↦ by
      simp [Real.cos_neg, qGaussianThetaDensity_even hq θ])]
  let M : ℕ → ℕ → ℤ := fun j l ↦ (n : ℤ) + (m : ℤ) - 2 * ((j : ℤ) + (l : ℤ))
  have h_double :
      ∫ θ in (-Real.pi)..Real.pi,
          (continuousQHermite (q : ℂ) n).eval (Real.cos θ : ℂ) *
            (continuousQHermite (q : ℂ) m).eval (Real.cos θ : ℂ) *
            (qGaussianThetaDensity q θ : ℂ) =
        ∑ l ∈ Finset.range (m + 1), QAnalogue.qBinom (q : ℂ) m l *
          ∑ j ∈ Finset.range (n + 1), QAnalogue.qBinom (q : ℂ) n j *
            ∫ θ in (-Real.pi)..Real.pi,
              Complex.exp (Complex.I * ((M j l : ℤ) : ℂ) * θ) *
                (qGaussianThetaDensity q θ : ℂ) := by
    have hexp_mul : ∀ θ : ℝ,
        (continuousQHermite (q : ℂ) n).eval (Real.cos θ : ℂ) *
          (continuousQHermite (q : ℂ) m).eval (Real.cos θ : ℂ) *
          (qGaussianThetaDensity q θ : ℂ) =
        ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
          QAnalogue.qBinom (q : ℂ) n j * QAnalogue.qBinom (q : ℂ) m l *
            (Complex.exp (Complex.I * ((M j l : ℤ) : ℂ) * θ) *
              (qGaussianThetaDensity q θ : ℂ)) := fun θ ↦ by
      rw [eval_cos_continuousQHermite, eval_cos_continuousQHermite, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have he : Complex.exp (Complex.I * (((n : ℤ) - 2 * (j : ℤ)) : ℂ) * θ) *
          Complex.exp (Complex.I * (((m : ℤ) - 2 * (l : ℤ)) : ℂ) * θ) =
          Complex.exp (Complex.I * ((M j l : ℤ) : ℂ) * θ) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [M]; push_cast; ring
      rw [← he]; ring
    simp_rw [hexp_mul]
    have hd := continuous_qGaussianThetaDensity hq
    have hint_term : ∀ j l, IntervalIntegrable
        (fun θ : ℝ ↦ QAnalogue.qBinom (q : ℂ) n j * QAnalogue.qBinom (q : ℂ) m l *
          (Complex.exp (Complex.I * ((M j l : ℤ) : ℂ) * θ) *
            (qGaussianThetaDensity q θ : ℂ))) volume (-Real.pi) Real.pi := fun j l ↦
      (by fun_prop (disch := exact hd) : Continuous fun θ : ℝ ↦
        QAnalogue.qBinom (q : ℂ) n j * QAnalogue.qBinom (q : ℂ) m l *
          (Complex.exp (Complex.I * ((M j l : ℤ) : ℂ) * θ) *
            (qGaussianThetaDensity q θ : ℂ))).intervalIntegrable _ _
    have hint_sum : ∀ j ∈ Finset.range (n + 1),
        IntervalIntegrable (fun θ : ℝ ↦ ∑ l ∈ Finset.range (m + 1),
          QAnalogue.qBinom (q : ℂ) n j * QAnalogue.qBinom (q : ℂ) m l *
            (Complex.exp (Complex.I * ((M j l : ℤ) : ℂ) * θ) *
              (qGaussianThetaDensity q θ : ℂ))) volume (-Real.pi) Real.pi := fun j _ ↦
      (continuous_finsetSum _ fun l _ ↦ by fun_prop (disch := exact hd)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hint_sum]
    have hswap : (∑ j ∈ Finset.range (n + 1), ∫ θ in (-Real.pi)..Real.pi,
          ∑ l ∈ Finset.range (m + 1),
            QAnalogue.qBinom (q : ℂ) n j * QAnalogue.qBinom (q : ℂ) m l *
              (Complex.exp (Complex.I * ((M j l : ℤ) : ℂ) * θ) *
                (qGaussianThetaDensity q θ : ℂ))) =
        ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
          QAnalogue.qBinom (q : ℂ) n j * QAnalogue.qBinom (q : ℂ) m l *
            ∫ θ in (-Real.pi)..Real.pi,
              Complex.exp (Complex.I * ((M j l : ℤ) : ℂ) * θ) *
                (qGaussianThetaDensity q θ : ℂ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun l _ ↦ hint_term j l]
      exact Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_double] at h_even_int
  rcases Nat.even_or_odd (n + m) with ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩
  · have h_eval_j : ∀ l j : ℕ,
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * ((M j l : ℤ) : ℂ) * θ) *
            (qGaussianThetaDensity q θ : ℂ) =
        Complex.ofReal ((-1 : ℝ) ^ ((d : ℤ) - (l : ℤ) - (j : ℤ)) *
          (q ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) * (-((d : ℤ) - (l : ℤ) - (j : ℤ)) - 1) / 2).toNat +
           q ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) *
             (-((d : ℤ) - (l : ℤ) - (j : ℤ)) + 1) / 2).toNat)) := fun l j ↦ by
      have hmode := integral_exp_neg_pi_pi_mul_qGaussianThetaDensity hq (M j l)
      have hpar : M j l % 2 = 0 := by dsimp [M]; omega
      have hdiv : M j l / 2 = (d : ℤ) - (l : ℤ) - (j : ℤ) := by dsimp [M]; omega
      simp only [hpar, ↓reduceIte, hdiv] at hmode
      rw [hmode]; push_cast; rfl
    simp_rw [h_eval_j] at h_even_int
    have hqb_c : ∀ k r : ℕ, QAnalogue.qBinom (q : ℂ) k r =
        Complex.ofReal (QAnalogue.qBinom q k r) := fun k r ↦
      (QAnalogue.map_qBinom Complex.ofRealHom q k r).symm
    simp_rw [hqb_c] at h_even_int
    have hreal_sum := continuousQHermite_qBinom_orthog_sum q hmn (by omega : n + m = 2 * d)
    have htot : (∑ l ∈ Finset.range (m + 1), Complex.ofReal (QAnalogue.qBinom q m l) *
          ∑ j ∈ Finset.range (n + 1), Complex.ofReal (QAnalogue.qBinom q n j) *
            Complex.ofReal ((-1 : ℝ) ^ ((d : ℤ) - (l : ℤ) - (j : ℤ)) *
              (q ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) *
                  (-((d : ℤ) - (l : ℤ) - (j : ℤ)) - 1) / 2).toNat +
               q ^ (-((d : ℤ) - (l : ℤ) - (j : ℤ)) *
                  (-((d : ℤ) - (l : ℤ) - (j : ℤ)) + 1) / 2).toNat))) =
        Complex.ofReal (if n = m then 2 * TauCeti.qPochhammer q q n else 0) := by
      rw [← hreal_sum]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [htot] at h_even_int
    have hres_c : ((∫ θ in (0 : ℝ)..Real.pi,
          (continuousQHermite q n).eval (Real.cos θ) *
            (continuousQHermite q m).eval (Real.cos θ) * qGaussianThetaDensity q θ : ℝ) : ℂ) =
        ((if n = m then TauCeti.qPochhammer q q n else 0 : ℝ) : ℂ) := by
      rw [h_even_int]
      split_ifs <;> push_cast <;> ring
    exact Complex.ofReal_injective hres_c
  · have hinner_odd : ∀ j l : ℕ,
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * ((M j l : ℤ) : ℂ) * θ) *
            (qGaussianThetaDensity q θ : ℂ) = 0 := fun j l ↦ by
      have hmode := integral_exp_neg_pi_pi_mul_qGaussianThetaDensity hq (M j l)
      have hodd : M j l % 2 ≠ 0 := by dsimp [M]; omega
      simp only [hodd, ↓reduceIte] at hmode
      exact hmode
    have hne : n ≠ m := by omega
    simp_rw [hinner_odd, mul_zero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero,
      mul_zero] at h_even_int
    simp only [hne, ↓reduceIte]
    exact Complex.ofReal_injective (by simpa using h_even_int)

/-- **Continuous $q$-Hermite orthogonality on `[0, π]`**: for `|q| < 1` and all `n, m : ℕ`,
$\int_0^\pi h_n(\cos \theta \mid q)\, h_m(\cos \theta \mid q)\, w_q(\theta)\, d\theta =
\delta_{n, m} (q; q)_n$. -/
theorem integral_continuousQHermite_mul_qGaussianThetaDensity {q : ℝ} (hq : |q| < 1) (n m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
        (continuousQHermite q n).eval (Real.cos θ) *
          (continuousQHermite q m).eval (Real.cos θ) * qGaussianThetaDensity q θ =
      if n = m then TauCeti.qPochhammer q q n else 0 := by
  rcases le_total m n with hmn | hnm
  · exact continuousQHermite_orthog_inner hq n m hmn
  · have hswap : (∫ θ in (0 : ℝ)..Real.pi,
          (continuousQHermite q n).eval (Real.cos θ) *
            (continuousQHermite q m).eval (Real.cos θ) * qGaussianThetaDensity q θ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (continuousQHermite q m).eval (Real.cos θ) *
            (continuousQHermite q n).eval (Real.cos θ) * qGaussianThetaDensity q θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hswap, continuousQHermite_orthog_inner hq m n hnm]
    by_cases h : n = m
    · subst h; simp
    · simp [h, Ne.symm h]

end Orthogonality

/-! ### Section 3: Univariate $q$-Gaussian Probability Measures -/

section UnivariateMeasures

/-- The angular $q$-Gaussian measure on `[0, π]` with density `qGaussianThetaDensity q`. -/
@[expose] noncomputable def qGaussianThetaMeasure (q : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 Real.pi)).withDensity
    fun θ ↦ ENNReal.ofReal (qGaussianThetaDensity q θ)

/-- The univariate $q$-Gaussian probability measure on `ℝ` obtained by pushing forward
`qGaussianThetaMeasure q` along `θ ↦ 2 * cos θ / √(1 - q)`. -/
@[expose] noncomputable def qGaussianMeasure (q : ℝ) : Measure ℝ :=
  Measure.map (fun θ ↦ 2 * Real.cos θ / Real.sqrt (1 - q)) (qGaussianThetaMeasure q)

/-- Defining expression for `qGaussianThetaMeasure`. -/
theorem qGaussianThetaMeasure_def (q : ℝ) :
    qGaussianThetaMeasure q =
      (volume.restrict (Set.Icc 0 Real.pi)).withDensity
        fun θ ↦ ENNReal.ofReal (qGaussianThetaDensity q θ) := rfl

/-- Defining expression for `qGaussianMeasure`. -/
theorem qGaussianMeasure_def (q : ℝ) :
    qGaussianMeasure q =
      Measure.map (fun θ ↦ 2 * Real.cos θ / Real.sqrt (1 - q)) (qGaussianThetaMeasure q) := rfl

/-- The angular $q$-Gaussian measure `qGaussianThetaMeasure q` is a probability measure for
`|q| < 1`. -/
theorem isProbabilityMeasure_qGaussianThetaMeasure {q : ℝ} (hq : |q| < 1) :
    IsProbabilityMeasure (qGaussianThetaMeasure q) := by
  refine ⟨?_⟩
  rw [qGaussianThetaMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (qGaussianThetaDensity q) (volume.restrict (Set.Icc 0 Real.pi)) :=
    (continuous_qGaussianThetaDensity hq).continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 Real.pi)] qGaussianThetaDensity q :=
    Filter.Eventually.of_forall fun θ ↦ qGaussianThetaDensity_nonneg hq θ
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hint_eq : ∫ θ in Set.Icc 0 Real.pi, qGaussianThetaDensity q θ = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    simpa using integral_continuousQHermite_mul_qGaussianThetaDensity hq 0 0
  rw [hint_eq, ENNReal.ofReal_one]

/-- The univariate $q$-Gaussian measure `qGaussianMeasure q` is a probability measure for
`|q| < 1`. -/
theorem isProbabilityMeasure_qGaussianMeasure {q : ℝ} (hq : |q| < 1) :
    IsProbabilityMeasure (qGaussianMeasure q) := by
  have _ : IsProbabilityMeasure (qGaussianThetaMeasure q) :=
    isProbabilityMeasure_qGaussianThetaMeasure hq
  rw [qGaussianMeasure_def]
  infer_instance

/-- The univariate $q$-Gaussian measure `qGaussianMeasure q` is concentrated on the compact
interval `[-2 / √(1 - q), 2 / √(1 - q)]` for `|q| < 1`. -/
theorem qGaussianMeasure_compl_Icc_eq_zero {q : ℝ} (hq : |q| < 1) :
    qGaussianMeasure q (Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)))ᶜ = 0 := by
  have hq1 : q < 1 := (abs_lt.mp hq).2
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr (sub_pos.mpr hq1)
  let φ : ℝ → ℝ := fun θ ↦ 2 * Real.cos θ / Real.sqrt (1 - q)
  have hφ : Measurable φ := (continuous_const.mul Real.continuous_cos |>.div_const _).measurable
  have hpre : φ ⁻¹' (Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)))ᶜ = ∅ := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_not, φ]
    exact ⟨div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos θ]) hs_pos.le,
      div_le_div_of_nonneg_right (by linarith [Real.cos_le_one θ]) hs_pos.le⟩
  rw [qGaussianMeasure_def, Measure.map_apply hφ isClosed_Icc.isOpen_compl.measurableSet, hpre,
    measure_empty]

private lemma integral_qGaussianThetaMeasure_eq {q : ℝ} (hq : |q| < 1) (g : ℝ → ℝ) :
    ∫ θ, g θ ∂qGaussianThetaMeasure q =
      ∫ θ in (0 : ℝ)..Real.pi, g θ * qGaussianThetaDensity q θ := by
  rw [qGaussianThetaMeasure_def]
  have hf_meas : Measurable fun θ ↦ ENNReal.ofReal (qGaussianThetaDensity q θ) :=
    ENNReal.measurable_ofReal.comp (continuous_qGaussianThetaDensity hq).measurable
  have hf_top : ∀ᵐ θ ∂volume.restrict (Set.Icc 0 Real.pi),
      ENNReal.ofReal (qGaussianThetaDensity q θ) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
  have hcongr : (fun θ ↦ (ENNReal.ofReal (qGaussianThetaDensity q θ)).toReal • g θ) =
      fun θ ↦ g θ * qGaussianThetaDensity q θ := by
    ext θ
    rw [ENNReal.toReal_ofReal (qGaussianThetaDensity_nonneg hq θ), smul_eq_mul, mul_comm]
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-- Orthogonality and squared norms of the rescaled $q$-Hermite polynomials `qHermite` with respect
to `qGaussianMeasure q` for `|q| < 1`:
$\int H_n(x \mid q)\, H_m(x \mid q)\, d\nu_q(x) = \delta_{n, m} [n]_q!$. -/
theorem integral_qHermite_mul_qHermite_qGaussianMeasure {q : ℝ} (hq : |q| < 1) (n m : ℕ) :
    ∫ x, (qHermite q n).eval x * (qHermite q m).eval x ∂(qGaussianMeasure q) =
      if n = m then QAnalogue.qFactorial q n else 0 := by
  have hq1 : q < 1 := (abs_lt.mp hq).2
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let φ : ℝ → ℝ := fun θ ↦ 2 * Real.cos θ / Real.sqrt (1 - q)
  have hφ_cont : Continuous φ := continuous_const.mul Real.continuous_cos |>.div_const _
  have hmap : ∫ x, (qHermite q n).eval x * (qHermite q m).eval x ∂(qGaussianMeasure q) =
      ∫ θ, (qHermite q n).eval (φ θ) * (qHermite q m).eval (φ θ) ∂(qGaussianThetaMeasure q) := by
    rw [qGaussianMeasure_def]
    exact integral_map hφ_cont.aemeasurable
      (((qHermite q n).continuous.mul (qHermite q m).continuous).aestronglyMeasurable)
  rw [hmap, integral_qGaussianThetaMeasure_eq hq]
  have hscale : ∀ θ : ℝ,
      (qHermite q n).eval (φ θ) * (qHermite q m).eval (φ θ) * qGaussianThetaDensity q θ =
      (Real.sqrt (1 - q) ^ n * Real.sqrt (1 - q) ^ m)⁻¹ *
        ((continuousQHermite q n).eval (Real.cos θ) *
          (continuousQHermite q m).eval (Real.cos θ) * qGaussianThetaDensity q θ) := fun θ ↦ by
    dsimp only [φ]
    rw [eval_qHermite_eq_eval_continuousQHermite_div hq1,
      eval_qHermite_eq_eval_continuousQHermite_div hq1]
    ring
  simp_rw [hscale]
  rw [intervalIntegral.integral_const_mul,
    integral_continuousQHermite_mul_qGaussianThetaDensity hq n m]
  split_ifs with heq
  · subst heq
    rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
    have hsq : Real.sqrt (1 - q) ^ n * Real.sqrt (1 - q) ^ n = (1 - q) ^ n := by
      rw [← mul_pow, Real.mul_self_sqrt h1q.le]
    rw [hsq]
    field_simp [pow_ne_zero n h1q.ne']
  · simp

/-- Second-moment identity $\int H_n(x \mid q)^2 \, d\nu_q(x) = [n]_q!$ for `|q| < 1`. -/
theorem integral_qHermite_sq_qGaussianMeasure {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    ∫ x, ((qHermite q n).eval x) ^ 2 ∂(qGaussianMeasure q) = QAnalogue.qFactorial q n := by
  have h := integral_qHermite_mul_qHermite_qGaussianMeasure hq n n
  simp only [↓reduceIte, ← sq] at h
  exact h

end UnivariateMeasures

/-! ### Section 4: Bivariate $q$-Poisson Kernel and Bivariate $q$-Gaussian Measure -/

section PoissonKernel

/-- The angular Poisson kernel $p_{q, \rho}(\theta, \varphi)$ for `|q| < 1` and `|ρ| < 1`. -/
@[expose] noncomputable def qPoissonKernelTheta (q ρ θ φ : ℝ) : ℝ :=
  (TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ)).re /
    (‖TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * (θ + φ))) (q : ℂ)‖ ^ 2 *
      ‖TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * (θ - φ))) (q : ℂ)‖ ^ 2)

/-- Defining expression for `qPoissonKernelTheta`. -/
theorem qPoissonKernelTheta_def (q ρ θ φ : ℝ) :
    qPoissonKernelTheta q ρ θ φ =
      (TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ)).re /
        (‖TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * (θ + φ))) (q : ℂ)‖ ^ 2 *
          ‖TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * (θ - φ))) (q : ℂ)‖ ^ 2) :=
  rfl

private lemma abs_sq_lt_one_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : |ρ ^ 2| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero

private lemma norm_qPochhammerInf_rho_exp_pos {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1) (α : ℝ) :
    0 < ‖TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * α)) (q : ℂ)‖ := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have harg : ‖(ρ : ℂ) * Complex.exp (Complex.I * α)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρ
  exact norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm harg)

/-- Strict positivity of `qPoissonKernelTheta q ρ θ φ` everywhere on `ℝ × ℝ` for `|q| < 1` and
`|ρ| < 1`. -/
theorem qPoissonKernelTheta_pos {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1) (θ φ : ℝ) :
    0 < qPoissonKernelTheta q ρ θ φ := by
  rw [qPoissonKernelTheta_def, ← Complex.ofReal_add, ← Complex.ofReal_sub]
  have hnum := (qPochhammerInf_ofReal_eq_and_pos (abs_sq_lt_one_of_abs_lt_one hρ) hq).2
  have hd1 := norm_qPochhammerInf_rho_exp_pos hq hρ (θ + φ)
  have hd2 := norm_qPochhammerInf_rho_exp_pos hq hρ (θ - φ)
  positivity

/-- Uniform strict positive lower bound `c > 0` for `qPoissonKernelTheta q ρ θ φ` for all
`θ, φ : ℝ` when `|q| < 1` and `|ρ| < 1`. -/
theorem exists_pos_le_qPoissonKernelTheta {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1) :
    ∃ c > 0, ∀ θ φ : ℝ, c ≤ qPoissonKernelTheta q ρ θ φ := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have hnum := (qPochhammerInf_ofReal_eq_and_pos (abs_sq_lt_one_of_abs_lt_one hρ) hq).2
  let B : ℝ := (1 + |ρ|) * Real.exp (|q| * |ρ| / (1 - |q|))
  have : 0 < B := by
    have : 0 < 1 - |q| := sub_pos.mpr hq
    positivity
  refine ⟨(TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ)).re / (B ^ 2 * B ^ 2),
    by positivity, fun θ φ ↦ ?_⟩
  have hbound : ∀ α : ℝ,
      ‖TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * α)) (q : ℂ)‖ ≤ B := fun α ↦ by
    have harg : ‖(ρ : ℂ) * Complex.exp (Complex.I * α)‖ = |ρ| := by
      rw [norm_mul, Complex.norm_real, show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
    have hle := TauCeti.norm_qPochhammerInf_le hq_norm ((ρ : ℂ) * Complex.exp (Complex.I * α))
    have h1 : ‖1 - (ρ : ℂ) * Complex.exp (Complex.I * α)‖ ≤ 1 + |ρ| :=
      (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one, harg])
    have h2 : ‖(q : ℂ)‖ * ‖(ρ : ℂ) * Complex.exp (Complex.I * α)‖ / (1 - ‖(q : ℂ)‖) =
        |q| * |ρ| / (1 - |q|) := by rw [harg]; simp [Complex.norm_real]
    rw [h2] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _))
  rw [qPoissonKernelTheta_def, ← Complex.ofReal_add, ← Complex.ofReal_sub]
  have hd1 := norm_qPochhammerInf_rho_exp_pos hq hρ (θ + φ)
  have hd2 := norm_qPochhammerInf_rho_exp_pos hq hρ (θ - φ)
  refine div_le_div_of_nonneg_left hnum.le (by positivity) ?_
  exact mul_le_mul (pow_le_pow_left₀ hd1.le (hbound (θ + φ)) 2)
    (pow_le_pow_left₀ hd2.le (hbound (θ - φ)) 2) (by positivity) (by positivity)

/-- Joint continuity of `(θ, φ) ↦ qPoissonKernelTheta q ρ θ φ` on `ℝ × ℝ` for `|q| < 1` and
`|ρ| < 1`. -/
theorem continuous_qPoissonKernelTheta {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1) :
    Continuous fun p : ℝ × ℝ ↦ qPoissonKernelTheta q ρ p.1 p.2 := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have hinf := TauCeti.continuous_qPochhammerInf_left hq_norm
  unfold qPoissonKernelTheta
  refine Continuous.div continuous_const ?_ fun p ↦ ?_
  · fun_prop (disch := exact hinf)
  · rw [← Complex.ofReal_add, ← Complex.ofReal_sub]
    have hd1 := norm_qPochhammerInf_rho_exp_pos hq hρ (p.1 + p.2)
    have hd2 := norm_qPochhammerInf_rho_exp_pos hq hρ (p.1 - p.2)
    positivity

/-- Uniform upper bound `M > 0` for `qPoissonKernelTheta q ρ θ φ` on `ℝ × ℝ` for `|q| < 1` and
`|ρ| < 1`. -/
theorem exists_qPoissonKernelTheta_le {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1) :
    ∃ M > 0, ∀ θ φ : ℝ, qPoissonKernelTheta q ρ θ φ ≤ M := by
  have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_qPoissonKernelTheta hq hρ).continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun θ φ ↦ ?_⟩
  let k1 : ℤ := ⌊θ / (2 * Real.pi)⌋
  let k2 : ℤ := ⌊φ / (2 * Real.pi)⌋
  let θ' : ℝ := θ - k1 * (2 * Real.pi)
  let φ' : ℝ := φ - k2 * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hmem_mod : ∀ t : ℝ, t - (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ∈
      Set.Icc 0 (2 * Real.pi) := fun t ↦ by
    have hle := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * Real.pi))) h2pi.le
    have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * Real.pi))) h2pi
    rw [div_mul_cancel₀ _ h2pi.ne'] at hle hlt
    exact ⟨by linarith, by linarith⟩
  have hθ' : θ' ∈ Set.Icc 0 (2 * Real.pi) := hmem_mod θ
  have hφ' : φ' ∈ Set.Icc 0 (2 * Real.pi) := hmem_mod φ
  have heq : qPoissonKernelTheta q ρ θ φ = qPoissonKernelTheta q ρ θ' φ' := by
    rw [qPoissonKernelTheta_def, qPoissonKernelTheta_def, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_sub]
    have e1 : Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((θ' + φ' : ℝ) : ℂ)) := by
      rw [show Complex.I * ((θ + φ : ℝ) : ℂ) =
          Complex.I * ((θ' + φ' : ℝ) : ℂ) +
            ((k1 + k2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          dsimp only [θ', φ']; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have e2 : Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((θ' - φ' : ℝ) : ℂ)) := by
      rw [show Complex.I * ((θ - φ : ℝ) : ℂ) =
          Complex.I * ((θ' - φ' : ℝ) : ℂ) +
            ((k1 - k2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          dsimp only [θ', φ']; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [e1, e2]
  rw [heq]
  exact (hM ⟨(θ', φ'), ⟨hθ', hφ'⟩, rfl⟩).trans (le_max_left M 1)

/-- **Bivariate Poisson kernel bilinear series expansion**: for `|q| < 1`, `|ρ| < 1`, and all
`θ, φ : ℝ`,
$$\sum_{n = 0}^\infty \frac{h_n(\cos \theta \mid q)\, h_n(\cos \varphi \mid q)}{(q; q)_n}\, \rho^n =
  p_{q, \rho}(\theta, \varphi).$$ -/
theorem hasSum_qPoissonKernelTheta {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1) (θ φ : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (continuousQHermite q n).eval (Real.cos θ) *
          (continuousQHermite q n).eval (Real.cos φ) * ρ ^ n / TauCeti.qPochhammer q q n)
      (qPoissonKernelTheta q ρ θ φ) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  let u : ℂ := Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ))
  let v : ℂ := Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ))
  let D : ℂ → ℂ := fun w ↦
    TauCeti.qPochhammerInf (w * u) (q : ℂ) * TauCeti.qPochhammerInf (w * u⁻¹) (q : ℂ) *
      TauCeti.qPochhammerInf (w * v) (q : ℂ) * TauCeti.qPochhammerInf (w * v⁻¹) (q : ℂ)
  let S : ℂ → ℂ := fun w ↦ ∑' n : ℕ,
    Complex.ofReal ((continuousQHermite q n).eval (Real.cos θ)) *
      Complex.ofReal ((continuousQHermite q n).eval (Real.cos φ)) * w ^ n /
      Complex.ofReal (TauCeti.qPochhammer q q n)
  let G : ℂ → ℂ := fun w ↦ S w * D w / TauCeti.qPochhammerInf (w ^ 2) (q : ℂ)
  have hD_step : ∀ w : ℂ, D w =
      (1 - 4 * (Real.cos θ : ℂ) * (Real.cos φ : ℂ) * w +
        (4 * (Real.cos θ : ℂ) ^ 2 + 4 * (Real.cos φ : ℂ) ^ 2 - 2) * w ^ 2 -
        4 * (Real.cos θ : ℂ) * (Real.cos φ : ℂ) * w ^ 3 + w ^ 4) * D ((q : ℂ) * w) := fun w ↦ by
    dsimp only [D]
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq_norm (w * u),
      TauCeti.qPochhammerInf_eq_mul_shift hq_norm (w * u⁻¹),
      TauCeti.qPochhammerInf_eq_mul_shift hq_norm (w * v),
      TauCeti.qPochhammerInf_eq_mul_shift hq_norm (w * v⁻¹)]
    have hcos_exp : ∀ α : ℝ, Complex.exp (Complex.I * α) + (Complex.exp (Complex.I * α))⁻¹ =
        2 * (Real.cos α : ℂ) := fun α ↦ by
      rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos,
        show (α : ℂ) * Complex.I = Complex.I * α by ring,
        show -(α : ℂ) * Complex.I = -(Complex.I * α) by ring]
      ring
    have hu : u + u⁻¹ = 2 * (Real.cos (θ + φ) : ℂ) := hcos_exp (θ + φ)
    have hv : v + v⁻¹ = 2 * (Real.cos (θ - φ) : ℂ) := hcos_exp (θ - φ)
    have hu1 : u * u⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    have hv1 : v * v⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    have hcos_sum : (Real.cos (θ + φ) : ℂ) + (Real.cos (θ - φ) : ℂ) =
        2 * (Real.cos θ : ℂ) * (Real.cos φ : ℂ) := by
      have hreal : Real.cos (θ + φ) + Real.cos (θ - φ) = 2 * Real.cos θ * Real.cos φ := by
        linarith [Real.two_mul_cos_mul_cos θ φ]
      exact_mod_cast hreal
    have hcos_prod : 2 * (Real.cos (θ + φ) : ℂ) * (Real.cos (θ - φ) : ℂ) =
        2 * (Real.cos θ : ℂ) ^ 2 + 2 * (Real.cos φ : ℂ) ^ 2 - 2 := by
      have hreal : 2 * Real.cos (θ + φ) * Real.cos (θ - φ) =
          2 * Real.cos θ ^ 2 + 2 * Real.cos φ ^ 2 - 2 := by
        rw [Real.cos_add, Real.cos_sub]
        nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]
      exact_mod_cast hreal
    have hstep_poly : (1 - w * u) * (1 - w * u⁻¹) * (1 - w * v) * (1 - w * v⁻¹) =
        1 - 4 * (Real.cos θ : ℂ) * (Real.cos φ : ℂ) * w +
          (4 * (Real.cos θ : ℂ) ^ 2 + 4 * (Real.cos φ : ℂ) ^ 2 - 2) * w ^ 2 -
          4 * (Real.cos θ : ℂ) * (Real.cos φ : ℂ) * w ^ 3 + w ^ 4 := by
      calc
        (1 - w * u) * (1 - w * u⁻¹) * (1 - w * v) * (1 - w * v⁻¹)
          = (1 - (u + u⁻¹) * w + (u * u⁻¹) * w ^ 2) *
              (1 - (v + v⁻¹) * w + (v * v⁻¹) * w ^ 2) := by ring
        _ = (1 - 2 * (Real.cos (θ + φ) : ℂ) * w + w ^ 2) *
              (1 - 2 * (Real.cos (θ - φ) : ℂ) * w + w ^ 2) := by rw [hu, hv, hu1, hv1]; ring
        _ = 1 - 2 * ((Real.cos (θ + φ) : ℂ) + (Real.cos (θ - φ) : ℂ)) * w +
              (2 + 2 * (2 * (Real.cos (θ + φ) : ℂ) * (Real.cos (θ - φ) : ℂ))) * w ^ 2 -
              2 * ((Real.cos (θ + φ) : ℂ) + (Real.cos (θ - φ) : ℂ)) * w ^ 3 + w ^ 4 := by ring
        _ = _ := by rw [hcos_sum, hcos_prod]; ring
    rw [show w * u * (q : ℂ) = (q : ℂ) * w * u by ring,
      show w * u⁻¹ * (q : ℂ) = (q : ℂ) * w * u⁻¹ by ring,
      show w * v * (q : ℂ) = (q : ℂ) * w * v by ring,
      show w * v⁻¹ * (q : ℂ) = (q : ℂ) * w * v⁻¹ by ring]
    linear_combination D ((q : ℂ) * w) * hstep_poly
  have hnum_step : ∀ w : ℂ, TauCeti.qPochhammerInf (w ^ 2) (q : ℂ) =
      (1 - (1 + (q : ℂ)) * w ^ 2 + (q : ℂ) * w ^ 4) *
        TauCeti.qPochhammerInf (((q : ℂ) * w) ^ 2) (q : ℂ) := fun w ↦ by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq_norm (w ^ 2),
      TauCeti.qPochhammerInf_eq_mul_shift hq_norm (w ^ 2 * (q : ℂ)),
      show w ^ 2 * (q : ℂ) * (q : ℂ) = ((q : ℂ) * w) ^ 2 by ring]
    ring
  have hG_step : ∀ w : ℂ, ‖w‖ < 1 → G w = G ((q : ℂ) * w) := fun w hw ↦ by
    have hqr : ‖(q : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_of_le_one_right (abs_nonneg q) hw.le).trans_lt hq
    have hne_den1 : TauCeti.qPochhammerInf (w ^ 2) (q : ℂ) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw two_ne_zero)
    have hne_den2 : TauCeti.qPochhammerInf (((q : ℂ) * w) ^ 2) (q : ℂ) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqr two_ne_zero)
    have hfac_ne : 1 - (1 + (q : ℂ)) * w ^ 2 + (q : ℂ) * w ^ 4 ≠ 0 := by
      intro h0; have hprod := hnum_step w; rw [h0, zero_mul] at hprod; exact hne_den1 hprod
    have hps : (1 - (1 + (q : ℂ)) * w ^ 2 + (q : ℂ) * w ^ 4) * S ((q : ℂ) * w) =
        (1 - 4 * (Real.cos θ : ℂ) * (Real.cos φ : ℂ) * w +
          (4 * (Real.cos θ : ℂ) ^ 2 + 4 * (Real.cos φ : ℂ) ^ 2 - 2) * w ^ 2 -
          4 * (Real.cos θ : ℂ) * (Real.cos φ : ℂ) * w ^ 3 + w ^ 4) * S w :=
      continuousQHermite_poisson_series_step hq hw θ φ
    dsimp only [G]
    rw [hD_step w, hnum_step w, div_eq_div_iff (mul_ne_zero hfac_ne hne_den2) hne_den2]
    linear_combination -D ((q : ℂ) * w) * TauCeti.qPochhammerInf (((q : ℂ) * w) ^ 2) (q : ℂ) * hps
  have hG_iter : ∀ N : ℕ, G (ρ : ℂ) = G ((q : ℂ) ^ N * (ρ : ℂ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hN_lt : ‖(q : ℂ) ^ N * (ρ : ℂ)‖ < 1 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real]
        exact (mul_le_of_le_one_left (abs_nonneg ρ) (pow_le_one₀ (abs_nonneg q) hq.le)).trans_lt hρ
      rw [ih, hG_step ((q : ℂ) ^ N * (ρ : ℂ)) hN_lt, pow_succ']; ring_nf
  have hG_lim : Filter.Tendsto (fun N : ℕ ↦ G ((q : ℂ) ^ N * (ρ : ℂ))) Filter.atTop (nhds 1) := by
    have harg_lim : Filter.Tendsto (fun N : ℕ ↦ (q : ℂ) ^ N * (ρ : ℂ)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm).mul_const (ρ : ℂ)
    have hinf := TauCeti.continuous_qPochhammerInf_left hq_norm
    have hD_lim : Filter.Tendsto D (nhds 0) (nhds 1) := by
      have hc : Continuous D := by dsimp only [D]; fun_prop (disch := exact hinf)
      simpa [D] using hc.tendsto 0
    have hN_lim : Filter.Tendsto (fun w : ℂ ↦ TauCeti.qPochhammerInf (w ^ 2) (q : ℂ))
        (nhds 0) (nhds 1) := by
      have hc : Continuous fun w : ℂ ↦ TauCeti.qPochhammerInf (w ^ 2) (q : ℂ) := by
        fun_prop (disch := exact hinf)
      simpa using hc.tendsto 0
    have hG_nhds : Filter.Tendsto G (nhds 0) (nhds 1) := by
      have h := ((tendsto_continuousQHermite_poisson_series_zero hq θ φ).mul hD_lim).div
        hN_lim one_ne_zero
      have h1 : (1 : ℂ) * 1 / 1 = 1 := by norm_num
      rw [h1] at h
      exact h.congr fun _ ↦ rfl
    exact hG_nhds.comp harg_lim
  have hG_one : G (ρ : ℂ) = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr hG_iter) hG_lim
  have hD_ne : D (ρ : ℂ) ≠ 0 := by
    have hu_n : ‖u‖ = 1 := by
      dsimp only [u]; rw [show Complex.I * ((θ + φ : ℝ) : ℂ) = ((θ + φ : ℝ) : ℂ) * Complex.I by
        ring, Complex.norm_exp_ofReal_mul_I]
    have hv_n : ‖v‖ = 1 := by
      dsimp only [v]; rw [show Complex.I * ((θ - φ : ℝ) : ℂ) = ((θ - φ : ℝ) : ℂ) * Complex.I by
        ring, Complex.norm_exp_ofReal_mul_I]
    dsimp only [D]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm (by simp [hu_n, hv_n, hρ])
  have hS_eq_c : S (ρ : ℂ) = TauCeti.qPochhammerInf ((ρ ^ 2 : ℝ) : ℂ) (q : ℂ) / D (ρ : ℂ) := by
    have hnum_ne : TauCeti.qPochhammerInf ((ρ : ℂ) ^ 2) (q : ℂ) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm
        (by rw [norm_pow, Complex.norm_real]; exact pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero)
    dsimp only [G] at hG_one
    rw [div_eq_one_iff_eq hnum_ne] at hG_one
    rw [show ((ρ ^ 2 : ℝ) : ℂ) = (ρ : ℂ) ^ 2 by push_cast; ring]
    exact eq_div_of_mul_eq hD_ne hG_one
  have hD_real : D (ρ : ℂ) =
      ((‖TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * (θ + φ))) (q : ℂ)‖ ^ 2 *
        ‖TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * (θ - φ))) (q : ℂ)‖ ^ 2 : ℝ) :
          ℂ) := by
    have hstar_prod : ∀ α : ℝ,
        TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * α)) (q : ℂ) *
          TauCeti.qPochhammerInf ((ρ : ℂ) * (Complex.exp (Complex.I * α))⁻¹) (q : ℂ) =
        ((‖TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * α)) (q : ℂ)‖ ^ 2 : ℝ) :
          ℂ) := fun α ↦ by
      have hst : star ((ρ : ℂ) * Complex.exp (Complex.I * α)) =
          (ρ : ℂ) * (Complex.exp (Complex.I * α))⁻¹ := by
        rw [star_mul, mul_comm, star_exp_I_mul, Complex.star_def, Complex.conj_ofReal,
          ← Complex.exp_neg]
        congr 2; push_cast; ring
      have hs : star (TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * α)) (q : ℂ)) =
          TauCeti.qPochhammerInf ((ρ : ℂ) * (Complex.exp (Complex.I * α))⁻¹) (q : ℂ) := by
        rw [TauCeti.star_qPochhammerInf hq_norm, hst, Complex.star_def, Complex.conj_ofReal]
      rw [← hs]
      change _ * (starRingEnd ℂ) _ = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 := hstar_prod (θ + φ)
    have h2 := hstar_prod (θ - φ)
    dsimp only [D, u, v]
    rw [mul_assoc (TauCeti.qPochhammerInf ((ρ : ℂ) * Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)))
        (q : ℂ) * _), h1, h2]
    push_cast; rfl
  have h_real_sum : HasSum (fun n : ℕ ↦
        (continuousQHermite q n).eval (Real.cos θ) *
          (continuousQHermite q n).eval (Real.cos φ) * ρ ^ n / TauCeti.qPochhammer q q n)
      (∑' n : ℕ, (continuousQHermite q n).eval (Real.cos θ) *
          (continuousQHermite q n).eval (Real.cos φ) * ρ ^ n / TauCeti.qPochhammer q q n) := by
    have hρ_norm : ‖(ρ : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hρ
    refine (Summable.of_norm_bounded
      (summable_continuousQHermite_poisson_series hq hρ_norm θ φ).norm fun n ↦ ?_).hasSum
    have heq_n : Complex.ofReal ((continuousQHermite q n).eval (Real.cos θ) *
          (continuousQHermite q n).eval (Real.cos φ) * ρ ^ n / TauCeti.qPochhammer q q n) =
        Complex.ofReal ((continuousQHermite q n).eval (Real.cos θ)) *
          Complex.ofReal ((continuousQHermite q n).eval (Real.cos φ)) * (ρ : ℂ) ^ n /
          Complex.ofReal (TauCeti.qPochhammer q q n) := by push_cast; rfl
    rw [← heq_n, Complex.norm_real]
  have h_eq_c : ((∑' n : ℕ, (continuousQHermite q n).eval (Real.cos θ) *
        (continuousQHermite q n).eval (Real.cos φ) * ρ ^ n / TauCeti.qPochhammer q q n : ℝ) : ℂ) =
      (qPoissonKernelTheta q ρ θ φ : ℂ) := by
    rw [Complex.ofReal_tsum]
    have htsum : (∑' n : ℕ, (((continuousQHermite q n).eval (Real.cos θ) *
          (continuousQHermite q n).eval (Real.cos φ) * ρ ^ n / TauCeti.qPochhammer q q n : ℝ) :
            ℂ)) = S (ρ : ℂ) := tsum_congr fun n ↦ by push_cast; rfl
    rw [htsum, hS_eq_c, hD_real,
      (qPochhammerInf_ofReal_eq_and_pos (abs_sq_lt_one_of_abs_lt_one hρ) hq).1,
      qPoissonKernelTheta_def]
    push_cast; rfl
  rwa [Complex.ofReal_injective h_eq_c] at h_real_sum

/-- The angular bivariate $q$-Gaussian probability measure on `[0, π] × [0, π]` with density
`qPoissonKernelTheta q ρ` with respect to
`(qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q)`. -/
@[expose] noncomputable def qBivariateThetaMeasure (q ρ : ℝ) : Measure (ℝ × ℝ) :=
  ((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q)).withDensity
    fun p ↦ ENNReal.ofReal (qPoissonKernelTheta q ρ p.1 p.2)

/-- The bivariate $q$-Gaussian probability measure on `ℝ × ℝ` obtained by pushing forward
`qBivariateThetaMeasure q ρ` along `(θ, φ) ↦ (2 cos θ / √(1 - q), 2 cos φ / √(1 - q))`. -/
@[expose] noncomputable def qBivariateMeasure (q ρ : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map
    (fun p : ℝ × ℝ ↦ (2 * Real.cos p.1 / Real.sqrt (1 - q), 2 * Real.cos p.2 / Real.sqrt (1 - q)))
    (qBivariateThetaMeasure q ρ)

/-- Defining expression for `qBivariateThetaMeasure`. -/
theorem qBivariateThetaMeasure_def (q ρ : ℝ) :
    qBivariateThetaMeasure q ρ =
      ((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q)).withDensity
        fun p ↦ ENNReal.ofReal (qPoissonKernelTheta q ρ p.1 p.2) := rfl

/-- Defining expression for `qBivariateMeasure`. -/
theorem qBivariateMeasure_def (q ρ : ℝ) :
    qBivariateMeasure q ρ =
      Measure.map
        (fun p : ℝ × ℝ ↦
          (2 * Real.cos p.1 / Real.sqrt (1 - q), 2 * Real.cos p.2 / Real.sqrt (1 - q)))
        (qBivariateThetaMeasure q ρ) := rfl

private lemma integral_qPoissonKernelTheta_mul {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1)
    (n m : ℕ) :
    ∫ p : ℝ × ℝ,
        (continuousQHermite q n).eval (Real.cos p.1) *
          (continuousQHermite q m).eval (Real.cos p.2) *
          qPoissonKernelTheta q ρ p.1 p.2
        ∂((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q)) =
      if n = m then TauCeti.qPochhammer q q n * ρ ^ n else 0 := by
  have _ : IsProbabilityMeasure (qGaussianThetaMeasure q) :=
    isProbabilityMeasure_qGaussianThetaMeasure hq
  let μ := qGaussianThetaMeasure q
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_eval_continuousQHermite hq
  obtain ⟨m_lo, hm_pos, hlo⟩ := exists_pos_le_qPochhammer_self hq
  let bound : ℕ → ℝ × ℝ → ℝ := fun k _ ↦
    ((C * (n + 1)) * (C * (m + 1))) * ((C ^ 2 / m_lo) * ((k : ℝ) + 1) ^ 2 * |ρ| ^ k)
  let F : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    ((continuousQHermite q n).eval (Real.cos p.1) *
      (continuousQHermite q k).eval (Real.cos p.1)) *
      ((continuousQHermite q m).eval (Real.cos p.2) *
      (continuousQHermite q k).eval (Real.cos p.2)) *
      (ρ ^ k / TauCeti.qPochhammer q q k)
  have hbound_sum : Summable fun k : ℕ ↦ bound k (0, 0) := by
    have hnorm : ‖|ρ|‖ < 1 := by simpa [Real.norm_eq_abs] using hρ
    have h2 : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * |ρ| ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one (r := |ρ|) 2 hnorm
    have h1 : Summable fun k : ℕ ↦ (k : ℝ) * |ρ| ^ k :=
      (summable_pow_mul_geometric_of_norm_lt_one (r := |ρ|) 1 hnorm).congr fun k ↦ by simp
    have h0 : Summable fun k : ℕ ↦ |ρ| ^ k := summable_geometric_of_lt_one (abs_nonneg ρ) hρ
    have hsq : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * |ρ| ^ k := by
      have hsp : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * |ρ| ^ k) =
          fun k : ℕ ↦ (k : ℝ) ^ 2 * |ρ| ^ k + 2 * ((k : ℝ) * |ρ| ^ k) + |ρ| ^ k := by ext k; ring
      rw [hsp]; exact (h2.add (h1.mul_left 2)).add h0
    exact ((hsq.mul_left (C ^ 2 / m_lo)).mul_left ((C * (n + 1)) * (C * (m + 1)))).congr
      fun k ↦ by dsimp only [bound]; ring
  have hsum_F : HasSum (fun k : ℕ ↦ ∫ p : ℝ × ℝ, F k p ∂(μ.prod μ))
      (∫ p : ℝ × ℝ,
        (continuousQHermite q n).eval (Real.cos p.1) *
          (continuousQHermite q m).eval (Real.cos p.2) *
          qPoissonKernelTheta q ρ p.1 p.2 ∂(μ.prod μ)) := by
    refine hasSum_integral_of_dominated_convergence bound
      (fun k ↦ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ F k p).aestronglyMeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun p ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ hbound_sum)
      (integrable_const (∑' k : ℕ, bound k (0, 0)))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · dsimp only [F, bound]
      have h1 := hC n p.1; have h2 := hC m p.2; have h3 := hC k p.1; have h4 := hC k p.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_pow,
        abs_of_pos (qPochhammer_self_pos_of_abs_lt_one hq k)]
      have hdiv : |ρ| ^ k / TauCeti.qPochhammer q q k ≤ |ρ| ^ k / m_lo :=
        div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg ρ) k) hm_pos (hlo k)
      calc
        |(continuousQHermite q n).eval (Real.cos p.1)| *
            |(continuousQHermite q k).eval (Real.cos p.1)| *
            (|(continuousQHermite q m).eval (Real.cos p.2)| *
            |(continuousQHermite q k).eval (Real.cos p.2)|) *
            (|ρ| ^ k / TauCeti.qPochhammer q q k)
          ≤ (C * (n + 1)) * (C * (k + 1)) * ((C * (m + 1)) * (C * (k + 1))) *
              (|ρ| ^ k / m_lo) := by
              have hnn_div : 0 ≤ |ρ| ^ k / TauCeti.qPochhammer q q k :=
                div_nonneg (pow_nonneg (abs_nonneg ρ) k)
                  (qPochhammer_self_pos_of_abs_lt_one hq k).le
              gcongr
        _ = C * (n + 1) * (C * (m + 1)) * (C ^ 2 / m_lo * ((k : ℝ) + 1) ^ 2 * |ρ| ^ k) := by ring
    · have hpt := (hasSum_qPoissonKernelTheta hq hρ p.1 p.2).mul_left
        ((continuousQHermite q n).eval (Real.cos p.1) *
          (continuousQHermite q m).eval (Real.cos p.2))
      exact hpt.congr_fun fun k ↦ by dsimp only [F]; ring
  have hterm : ∀ k : ℕ, ∫ p : ℝ × ℝ, F k p ∂(μ.prod μ) =
      (if n = k then TauCeti.qPochhammer q q n else 0) *
        (if m = k then TauCeti.qPochhammer q q m else 0) *
        (ρ ^ k / TauCeti.qPochhammer q q k) := fun k ↦ by
    let f1 : ℝ → ℝ := fun θ ↦
      (continuousQHermite q n).eval (Real.cos θ) * (continuousQHermite q k).eval (Real.cos θ)
    let f2 : ℝ → ℝ := fun φ ↦
      (continuousQHermite q m).eval (Real.cos φ) * (continuousQHermite q k).eval (Real.cos φ)
    have hF_eq : (fun p : ℝ × ℝ ↦ F k p) =
        fun p : ℝ × ℝ ↦ (ρ ^ k / TauCeti.qPochhammer q q k) * (f1 p.1 * f2 p.2) := by
      ext p; dsimp only [F, f1, f2]; ring
    rw [hF_eq, integral_const_mul, integral_prod_mul (μ := μ) (ν := μ) f1 f2,
      integral_qGaussianThetaMeasure_eq hq f1, integral_qGaussianThetaMeasure_eq hq f2,
      integral_continuousQHermite_mul_qGaussianThetaDensity hq n k,
      integral_continuousQHermite_mul_qGaussianThetaDensity hq m k]
    ring
  have htot : ∑' k : ℕ, (∫ p : ℝ × ℝ, F k p ∂(μ.prod μ)) =
      if n = m then TauCeti.qPochhammer q q n * ρ ^ n else 0 := by
    simp_rw [hterm]
    split_ifs with heq
    · subst heq
      rw [tsum_eq_single n]
      · simp only [↓reduceIte]
        field_simp [(qPochhammer_self_pos_of_abs_lt_one hq n).ne']
      · intro k hk; simp [hk.symm]
    · have hzero : ∀ k : ℕ, (if n = k then TauCeti.qPochhammer q q n else 0) *
          (if m = k then TauCeti.qPochhammer q q m else 0) *
          (ρ ^ k / TauCeti.qPochhammer q q k) = 0 := fun k ↦ by
        by_cases hnk : n = k
        · subst hnk; simp [Ne.symm heq]
        · simp [hnk]
      simp_rw [hzero, tsum_zero]
  exact hsum_F.tsum_eq.symm.trans htot

/-- The angular bivariate $q$-Gaussian measure `qBivariateThetaMeasure q ρ` is a probability
measure for `|q| < 1` and `|ρ| < 1`. -/
theorem isProbabilityMeasure_qBivariateThetaMeasure {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1) :
    IsProbabilityMeasure (qBivariateThetaMeasure q ρ) := by
  have _ : IsProbabilityMeasure (qGaussianThetaMeasure q) :=
    isProbabilityMeasure_qGaussianThetaMeasure hq
  refine ⟨?_⟩
  rw [qBivariateThetaMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨M, _, hM⟩ := exists_qPoissonKernelTheta_le hq hρ
  have hint : Integrable (fun p : ℝ × ℝ ↦ qPoissonKernelTheta q ρ p.1 p.2)
      ((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q)) :=
    Integrable.of_bound (continuous_qPoissonKernelTheta hq hρ).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (qPoissonKernelTheta_pos hq hρ p.1 p.2).le]
        exact hM p.1 p.2)
  have hnn : 0 ≤ᵐ[(qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q)]
      fun p : ℝ × ℝ ↦ qPoissonKernelTheta q ρ p.1 p.2 :=
    Filter.Eventually.of_forall fun p ↦ (qPoissonKernelTheta_pos hq hρ p.1 p.2).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hint1 := integral_qPoissonKernelTheta_mul hq hρ 0 0
  simp only [continuousQHermite_zero, eval_one, one_mul, ↓reduceIte, TauCeti.qPochhammer_zero,
    pow_zero, mul_one] at hint1
  rw [hint1, ENNReal.ofReal_one]

/-- The bivariate $q$-Gaussian measure `qBivariateMeasure q ρ` is a probability measure for
`|q| < 1` and `|ρ| < 1`. -/
theorem isProbabilityMeasure_qBivariateMeasure {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1) :
    IsProbabilityMeasure (qBivariateMeasure q ρ) := by
  have _ : IsProbabilityMeasure (qBivariateThetaMeasure q ρ) :=
    isProbabilityMeasure_qBivariateThetaMeasure hq hρ
  rw [qBivariateMeasure_def]
  infer_instance

/-- The bivariate $q$-Gaussian measure `qBivariateMeasure q ρ` is concentrated on the compact box
`[-2 / √(1 - q), 2 / √(1 - q)] × [-2 / √(1 - q), 2 / √(1 - q)]`. -/
theorem qBivariateMeasure_compl_box_eq_zero {q ρ : ℝ} (hq : |q| < 1) :
    qBivariateMeasure q ρ
      ((Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q))) ×ˢ
        (Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q))))ᶜ = 0 := by
  have hq1 : q < 1 := (abs_lt.mp hq).2
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr (sub_pos.mpr hq1)
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (2 * Real.cos p.1 / Real.sqrt (1 - q), 2 * Real.cos p.2 / Real.sqrt (1 - q))
  have hφ : Measurable φ :=
    ((continuous_const.mul (Real.continuous_cos.comp continuous_fst) |>.div_const _).prodMk
      (continuous_const.mul (Real.continuous_cos.comp continuous_snd) |>.div_const _)).measurable
  have hpre : φ ⁻¹' ((Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q))) ×ˢ
      (Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q))))ᶜ = ∅ := by
    ext ⟨θ₁, θ₂⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_Icc,
      Set.mem_empty_iff_false, iff_false, not_not, φ]
    exact ⟨⟨div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos θ₁]) hs_pos.le,
        div_le_div_of_nonneg_right (by linarith [Real.cos_le_one θ₁]) hs_pos.le⟩,
      ⟨div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos θ₂]) hs_pos.le,
        div_le_div_of_nonneg_right (by linarith [Real.cos_le_one θ₂]) hs_pos.le⟩⟩
  rw [qBivariateMeasure_def, Measure.map_apply hφ
    (isClosed_Icc.prod isClosed_Icc).isOpen_compl.measurableSet, hpre, measure_empty]

/-- Mixed rescaled $q$-Hermite moments under the bivariate $q$-Gaussian measure
`qBivariateMeasure q ρ`:
$\int H_n(x \mid q)\, H_m(z \mid q)\, d\mu_{q, \rho}(x, z) = \delta_{n, m}\, \rho^n [n]_q!$. -/
theorem integral_qHermite_mul_qHermite_qBivariateMeasure {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1)
    (n m : ℕ) :
    ∫ xz : ℝ × ℝ, (qHermite q n).eval xz.1 * (qHermite q m).eval xz.2
        ∂(qBivariateMeasure q ρ) =
      if n = m then ρ ^ n * QAnalogue.qFactorial q n else 0 := by
  have hq1 : q < 1 := (abs_lt.mp hq).2
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (2 * Real.cos p.1 / Real.sqrt (1 - q), 2 * Real.cos p.2 / Real.sqrt (1 - q))
  have hφ_cont : Continuous φ :=
    (continuous_const.mul (Real.continuous_cos.comp continuous_fst) |>.div_const _).prodMk
      (continuous_const.mul (Real.continuous_cos.comp continuous_snd) |>.div_const _)
  have hmap : ∫ xz : ℝ × ℝ, (qHermite q n).eval xz.1 * (qHermite q m).eval xz.2
        ∂(qBivariateMeasure q ρ) =
      ∫ p : ℝ × ℝ, (qHermite q n).eval (φ p).1 * (qHermite q m).eval (φ p).2
        ∂(qBivariateThetaMeasure q ρ) := by
    rw [qBivariateMeasure_def]
    exact integral_map hφ_cont.aemeasurable
      (((qHermite q n).continuous.comp continuous_fst).mul
        ((qHermite q m).continuous.comp continuous_snd)).aestronglyMeasurable
  rw [hmap, qBivariateThetaMeasure_def]
  have hf_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (qPoissonKernelTheta q ρ p.1 p.2) :=
    ENNReal.measurable_ofReal.comp (continuous_qPoissonKernelTheta hq hρ).measurable
  have hf_top : ∀ᵐ p ∂((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q)),
      ENNReal.ofReal (qPoissonKernelTheta q ρ p.1 p.2) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
  have hscale :
      (fun p : ℝ × ℝ ↦
        (ENNReal.ofReal (qPoissonKernelTheta q ρ p.1 p.2)).toReal •
          ((qHermite q n).eval (φ p).1 * (qHermite q m).eval (φ p).2)) =
      fun p : ℝ × ℝ ↦
        (Real.sqrt (1 - q) ^ n * Real.sqrt (1 - q) ^ m)⁻¹ *
          ((continuousQHermite q n).eval (Real.cos p.1) *
            (continuousQHermite q m).eval (Real.cos p.2) *
            qPoissonKernelTheta q ρ p.1 p.2) := by
    ext p
    rw [ENNReal.toReal_ofReal (qPoissonKernelTheta_pos hq hρ p.1 p.2).le, smul_eq_mul]
    dsimp only [φ]
    rw [eval_qHermite_eq_eval_continuousQHermite_div hq1,
      eval_qHermite_eq_eval_continuousQHermite_div hq1]
    ring
  rw [hscale, integral_const_mul, integral_qPoissonKernelTheta_mul hq hρ n m]
  split_ifs with heq
  · subst heq
    rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
    have hsq : Real.sqrt (1 - q) ^ n * Real.sqrt (1 - q) ^ n = (1 - q) ^ n := by
      rw [← mul_pow, Real.mul_self_sqrt h1q.le]
    rw [hsq]
    field_simp [pow_ne_zero n h1q.ne']
  · simp

/-- **Full-box support theorem for the bivariate $q$-Gaussian measure**: if a continuous function
`g : ℝ × ℝ → ℝ` satisfies `0 ≤ᵐ[qBivariateMeasure q ρ] g` (`|q| < 1`, `|ρ| < 1`), then
`0 ≤ g (x, z)` for every `(x, z)` in
`[-2 / √(1 - q), 2 / √(1 - q)] × [-2 / √(1 - q), 2 / √(1 - q)]`. -/
theorem nonneg_on_box_of_ae_nonneg_qBivariateMeasure {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hae : 0 ≤ᵐ[qBivariateMeasure q ρ] g)
    {x z : ℝ}
    (hx : x ∈ Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)))
    (hz : z ∈ Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q))) :
    0 ≤ g (x, z) := by
  have hq1 : q < 1 := (abs_lt.mp hq).2
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr (sub_pos.mpr hq1)
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (2 * Real.cos p.1 / Real.sqrt (1 - q), 2 * Real.cos p.2 / Real.sqrt (1 - q))
  have hφ_cont : Continuous φ :=
    (continuous_const.mul (Real.continuous_cos.comp continuous_fst) |>.div_const _).prodMk
      (continuous_const.mul (Real.continuous_cos.comp continuous_snd) |>.div_const _)
  have hae_theta : ∀ᵐ p ∂qBivariateThetaMeasure q ρ, 0 ≤ g (φ p) := by
    rw [qBivariateMeasure_def] at hae
    exact ae_of_ae_map hφ_cont.aemeasurable hae
  have hfk_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (qPoissonKernelTheta q ρ p.1 p.2) :=
    ENNReal.measurable_ofReal.comp (continuous_qPoissonKernelTheta hq hρ).measurable
  have hae_prod : ∀ᵐ p ∂((qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q)),
      0 ≤ g (φ p) := by
    rw [qBivariateThetaMeasure_def, ae_withDensity_iff hfk_meas] at hae_theta
    exact hae_theta.mono fun p hp ↦
      hp (ENNReal.ofReal_pos.mpr (qPoissonKernelTheta_pos hq hρ p.1 p.2)).ne'
  have hae_vol : ∀ᵐ p ∂((volume.restrict (Set.Icc 0 Real.pi)).prod
        (volume.restrict (Set.Icc 0 Real.pi))), 0 ≤ g (φ p) := by
    have hprod_eq : (qGaussianThetaMeasure q).prod (qGaussianThetaMeasure q) =
        ((volume.restrict (Set.Icc 0 Real.pi)).prod
          (volume.restrict (Set.Icc 0 Real.pi))).withDensity
          fun p ↦ ENNReal.ofReal (qGaussianThetaDensity q p.1) *
            ENNReal.ofReal (qGaussianThetaDensity q p.2) := by
      rw [qGaussianThetaMeasure_def]
      exact prod_withDensity
        (ENNReal.measurable_ofReal.comp (continuous_qGaussianThetaDensity hq).measurable)
        (ENNReal.measurable_ofReal.comp (continuous_qGaussianThetaDensity hq).measurable)
    have hm12 : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (qGaussianThetaDensity q p.1) *
          ENNReal.ofReal (qGaussianThetaDensity q p.2) :=
      (ENNReal.measurable_ofReal.comp
        ((continuous_qGaussianThetaDensity hq).comp continuous_fst).measurable).mul
      (ENNReal.measurable_ofReal.comp
        ((continuous_qGaussianThetaDensity hq).comp continuous_snd).measurable)
    rw [hprod_eq, ae_withDensity_iff hm12] at hae_prod
    have hioo : ∀ᵐ θ ∂volume.restrict (Set.Icc 0 Real.pi), θ ∈ Set.Ioo 0 Real.pi := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hcompl : ∀ᵐ θ : ℝ ∂volume, θ ∉ ({0, Real.pi} : Set ℝ) := by
        rw [ae_iff]
        have hsub : {θ : ℝ | ¬ (θ ∉ ({0, Real.pi} : Set ℝ))} = ({0} : Set ℝ) ∪ {Real.pi} := by
          ext t; simp; tauto
        rw [hsub]
        exact measure_union_null Real.volume_singleton Real.volume_singleton
      filter_upwards [hcompl] with θ hθ ⟨h1, h2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hθ
      exact ⟨lt_of_le_of_ne h1 (Ne.symm hθ.1), lt_of_le_of_ne h2 hθ.2⟩
    have hm_prod := (Measure.quasiMeasurePreserving_fst.ae hioo).and
      (Measure.quasiMeasurePreserving_snd.ae hioo)
    filter_upwards [hae_prod, hm_prod] with p hp ⟨hp1, hp2⟩
    exact hp (mul_ne_zero (ENNReal.ofReal_pos.mpr (qGaussianThetaDensity_pos hq hp1)).ne'
      (ENNReal.ofReal_pos.mpr (qGaussianThetaDensity_pos hq hp2)).ne')
  have hae_open : ∀ p ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 Real.pi, 0 ≤ g (φ p) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨p₀, hp₀, hp₀_neg⟩ := hnot
    let U : Set (ℝ × ℝ) := (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 Real.pi) ∩ {p | g (φ p) < 0}
    have hU_open : IsOpen U :=
      (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt (hg.comp hφ_cont) continuous_const)
    obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hp₁, hp₂, hU₁₂⟩ :=
      isOpen_prod_iff.mp hU_open p₀.1 p₀.2 ⟨hp₀, hp₀_neg⟩
    have hpos_one : ∀ {S : Set ℝ} {t₀ : ℝ}, IsOpen S → t₀ ∈ S → t₀ ∈ Set.Ioo 0 Real.pi →
        0 < (volume.restrict (Set.Icc 0 Real.pi)) S := fun {S t₀} hS ht₀S ht₀I ↦ by
      have hvol_pos : 0 < volume (S ∩ Set.Ioo 0 Real.pi) :=
        (hS.inter isOpen_Ioo).measure_pos volume ⟨t₀, ht₀S, ht₀I⟩
      rw [Measure.restrict_apply hS.measurableSet]
      exact hvol_pos.trans_le (measure_mono fun t ⟨htS, htI⟩ ↦ ⟨htS, htI.1.le, htI.2.le⟩)
    have hprod_pos : 0 < ((volume.restrict (Set.Icc 0 Real.pi)).prod
        (volume.restrict (Set.Icc 0 Real.pi))) (U₁ ×ˢ U₂) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hpos_one hU₁_open hp₁ hp₀.1).ne' (hpos_one hU₂_open hp₂ hp₀.2).ne'
    have hbad_zero : ((volume.restrict (Set.Icc 0 Real.pi)).prod
        (volume.restrict (Set.Icc 0 Real.pi))) (U₁ ×ˢ U₂) = 0 :=
      measure_mono_null (fun p hp ↦ not_le.mpr (hU₁₂ hp).2) (ae_iff.mp hae_vol)
    exact hprod_pos.ne' hbad_zero
  have hae_closed : ∀ p ∈ Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi, 0 ≤ g (φ p) := by
    have hcl_prod : closure (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 Real.pi) =
        Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi := by
      rw [closure_prod_eq, closure_Ioo Real.pi_pos.ne]
    intro p hp
    rw [← hcl_prod] at hp
    exact closure_minimal (show Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 Real.pi ⊆ {p | 0 ≤ g (φ p)} from
      hae_open) (isClosed_le continuous_const (hg.comp hφ_cont)) hp
  let u : ℝ := Real.sqrt (1 - q) * x / 2
  let v : ℝ := Real.sqrt (1 - q) * z / 2
  have hbox_to_unit : ∀ {t : ℝ},
      t ∈ Set.Icc (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)) →
      Real.sqrt (1 - q) * t / 2 ∈ Set.Icc (-1 : ℝ) 1 := fun {t} ht ↦ by
    constructor
    · rw [le_div_iff₀ (by positivity), neg_one_mul]
      have h1 : -2 ≤ t * Real.sqrt (1 - q) := (div_le_iff₀ hs_pos).mp ht.1
      linarith
    · rw [div_le_iff₀ (by positivity), one_mul]
      have h2 : t * Real.sqrt (1 - q) ≤ 2 := (le_div_iff₀ hs_pos).mp ht.2
      linarith
  have hu := hbox_to_unit hx
  have hv := hbox_to_unit hz
  have hval := hae_closed (Real.arccos u, Real.arccos v)
    ⟨⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩, ⟨Real.arccos_nonneg v, Real.arccos_le_pi v⟩⟩
  have hφ_eq : φ (Real.arccos u, Real.arccos v) = (x, z) := by
    ext <;> dsimp only [φ, u, v]
    · rw [Real.cos_arccos hu.1 hu.2]; field_simp [hs_pos.ne']
    · rw [Real.cos_arccos hv.1 hv.2]; field_simp [hs_pos.ne']
  rwa [hφ_eq] at hval

end PoissonKernel

end PaperLib.ProbabilityTheory
