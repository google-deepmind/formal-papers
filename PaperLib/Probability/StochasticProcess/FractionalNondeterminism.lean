module

public import PaperLib.Probability.StochasticProcess.FractionalBrownian

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Strong Local Nondeterminism of Fractional Brownian Motion

This module establishes the harmonic linear-combination representation of the fractional Brownian
covariance kernel `fbmCov H` for `0 < H < 1`, expresses the variance of finite linear combinations
of a fractional Brownian motion in terms of `fbmCov`, proves Pitt's strong local nondeterminism
(SLND) inequality both for the covariance kernel `fbmCov H` and for any fractional Brownian motion
`IsFractionalBrownianMotion H B P` across all Hurst parameters `0 < H < 1`, and exhibits an exact
sharpness witness showing that strong local nondeterminism fails at `H = 1`.

## Main declarations

* `ProbabilityTheory.harmonicWeight`, `ProbabilityTheory.harmonicWeight_def`,
  `ProbabilityTheory.harmonicWeight_pos`: the normalizing spectral weight
  `∫ y in Set.Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H))` and its positivity on `(0, 1)`.
* `ProbabilityTheory.integrableOn_harmonic_linearCombination`,
  `ProbabilityTheory.fbmCov_harmonic_linearCombination`: integrability and exact harmonic $L^2$
  representation of the covariance quadratic form for finite linear combinations when `0 < H < 1`.
* `ProbabilityTheory.IsFractionalBrownianMotion.variance_linearCombination_eq`: exact variance
  formula for finite linear combinations of a fractional Brownian motion.
* `ProbabilityTheory.fbmCov_strongLocalNondeterminism`,
  `ProbabilityTheory.IsFractionalBrownianMotion.exists_strongLocalNondeterminism_const`: uniform
  strong local nondeterminism lower bound for `0 < H < 1`.
* `ProbabilityTheory.not_strongLocalNondeterminism_one`,
  `ProbabilityTheory.not_fbmCov_strongLocalNondeterminism_one`: exact collinearity witness and
  refutation of strong local nondeterminism at the boundary exponent `H = 1`.

## References

* Cheuk Yin Lee, Samy Tindel, *On the Fourier dimension of fractional Brownian graphs*,
  arXiv:2510.09818 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Harmonic linear-combination representation and variance -/

section HarmonicLinearCombination

/-- The normalizing spectral weight
`w_H = ∫ y in Set.Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H))` appearing in the harmonic
representation of the fractional Brownian covariance kernel for `0 < H < 1`. -/
noncomputable def harmonicWeight (H : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H))

/-- Definitional expansion of `harmonicWeight`. -/
theorem harmonicWeight_def (H : ℝ) :
    harmonicWeight H = ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H)) := by
  rfl

private lemma integrableOn_one_sub_cos_mul_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H))) (Ioi (0 : ℝ)) := by
  have h := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos
    (q := 2 * H) (t := a) (by linarith) (by linarith)
  refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  ring_nf

private lemma harmonic_integral_scaling {H : ℝ} (hH0 : 0 < H) {a : ℝ} (ha : 0 ≤ a) :
    (∫ y in Ioi (0 : ℝ), (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H))) =
      harmonicWeight H * a ^ (2 * H) := by
  rw [harmonicWeight_def]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne')]
  · have hscale : EqOn (fun y : ℝ ↦ (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H)))
        (fun y : ℝ ↦ a ^ (1 + 2 * H) * ((1 - Real.cos (a * y)) * (a * y) ^ (-(1 + 2 * H))))
        (Ioi (0 : ℝ)) := fun y hy ↦ by
      dsimp only
      rw [Real.mul_rpow ha_pos.le (le_of_lt hy), Real.rpow_neg ha_pos.le]
      have ha_pow : a ^ (1 + 2 * H) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
      field_simp [ha_pow]
    rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-(1 + 2 * H))) 0 ha_pos
    rw [mul_zero, smul_eq_mul] at hchg
    rw [hchg, ← mul_assoc, mul_comm (a ^ (1 + 2 * H)) a⁻¹,
      ← Real.rpow_neg_one a, ← Real.rpow_add ha_pos,
      show (-1 : ℝ) + (1 + 2 * H) = 2 * H by ring, mul_comm]

/-- For every `0 < H < 1`, the spectral weight `harmonicWeight H` is strictly positive. -/
theorem harmonicWeight_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < harmonicWeight H := by
  rw [harmonicWeight_def]
  have hclosed := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos
    (q := 2 * H) (by linarith) (by linarith) 1
  have hpi :
      ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H)) =
        Real.pi / (2 * Real.Gamma (2 * H + 1) * Real.sin (Real.pi * (2 * H) / 2)) := by
    simpa [mul_comm, one_mul, add_comm] using hclosed
  rw [hpi]
  have hGamma : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : 0 < Real.sin (Real.pi * (2 * H) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  positivity

private lemma harmonic_trig_ident (H : ℝ) (s t : ℝ≥0) (y : ℝ) :
    ((1 - Real.cos ((s : ℝ) * y)) * (1 - Real.cos ((t : ℝ) * y)) +
        Real.sin ((s : ℝ) * y) * Real.sin ((t : ℝ) * y)) * y ^ (-(1 + 2 * H)) =
      (1 - Real.cos ((s : ℝ) * y)) * y ^ (-(1 + 2 * H)) +
        (1 - Real.cos ((t : ℝ) * y)) * y ^ (-(1 + 2 * H)) -
        (1 - Real.cos (|(t : ℝ) - (s : ℝ)| * y)) * y ^ (-(1 + 2 * H)) := by
  have hcos_abs :
      Real.cos (|(t : ℝ) - (s : ℝ)| * y) = Real.cos (((t : ℝ) - (s : ℝ)) * y) := by
    rcases le_or_gt 0 ((t : ℝ) - (s : ℝ)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, Real.cos_neg]
  have hsub : Real.cos (((t : ℝ) - (s : ℝ)) * y) =
      Real.cos ((t : ℝ) * y) * Real.cos ((s : ℝ) * y) +
        Real.sin ((t : ℝ) * y) * Real.sin ((s : ℝ) * y) := by
    rw [sub_mul, Real.cos_sub]
  rw [hcos_abs, hsub]; ring

private lemma integrableOn_harmonic_cos_sin_term {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (s t : ℝ≥0) :
    IntegrableOn
      (fun y : ℝ ↦ ((1 - Real.cos ((s : ℝ) * y)) * (1 - Real.cos ((t : ℝ) * y)) +
        Real.sin ((s : ℝ) * y) * Real.sin ((t : ℝ) * y)) * y ^ (-(1 + 2 * H)))
      (Ioi (0 : ℝ)) := by
  rw [funext (harmonic_trig_ident H s t)]
  exact ((integrableOn_one_sub_cos_mul_rpow hH0 hH1 (s : ℝ)).add
    (integrableOn_one_sub_cos_mul_rpow hH0 hH1 (t : ℝ))).sub
    (integrableOn_one_sub_cos_mul_rpow hH0 hH1 |(t : ℝ) - (s : ℝ)|)

private lemma harmonic_fbmCov_eq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (s t : ℝ≥0) :
    2 * harmonicWeight H * fbmCov H s t =
      ∫ y in Ioi (0 : ℝ),
        ((1 - Real.cos ((s : ℝ) * y)) * (1 - Real.cos ((t : ℝ) * y)) +
          Real.sin ((s : ℝ) * y) * Real.sin ((t : ℝ) * y)) * y ^ (-(1 + 2 * H)) := by
  have hs := integrableOn_one_sub_cos_mul_rpow hH0 hH1 (s : ℝ)
  have ht := integrableOn_one_sub_cos_mul_rpow hH0 hH1 (t : ℝ)
  have hst := integrableOn_one_sub_cos_mul_rpow hH0 hH1 |(t : ℝ) - (s : ℝ)|
  have hsplit :
      (∫ y in Ioi (0 : ℝ),
        ((1 - Real.cos ((s : ℝ) * y)) * (1 - Real.cos ((t : ℝ) * y)) +
          Real.sin ((s : ℝ) * y) * Real.sin ((t : ℝ) * y)) * y ^ (-(1 + 2 * H))) =
      (∫ y in Ioi (0 : ℝ), (1 - Real.cos ((s : ℝ) * y)) * y ^ (-(1 + 2 * H))) +
        (∫ y in Ioi (0 : ℝ), (1 - Real.cos ((t : ℝ) * y)) * y ^ (-(1 + 2 * H))) -
        (∫ y in Ioi (0 : ℝ),
          (1 - Real.cos (|(t : ℝ) - (s : ℝ)| * y)) * y ^ (-(1 + 2 * H))) := by
    rw [funext (harmonic_trig_ident H s t)]
    exact (integral_sub (hs.add ht) hst).trans (by
      dsimp only [Pi.add_apply]; rw [integral_add hs ht])
  rw [hsplit, harmonic_integral_scaling hH0 s.coe_nonneg,
    harmonic_integral_scaling hH0 t.coe_nonneg,
    harmonic_integral_scaling hH0 (abs_nonneg _), fbmCov_apply]
  ring

private lemma norm_sq_harmonic_sum {n : ℕ} (t : Fin n → ℝ≥0) (a : Fin n → ℝ) (y : ℝ) :
    ‖∑ j : Fin n, (a j : ℂ) * (Complex.exp (Complex.I * ((t j : ℝ) * y : ℝ)) - 1)‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, a i * a j *
        ((1 - Real.cos ((t i : ℝ) * y)) * (1 - Real.cos ((t j : ℝ) * y)) +
          Real.sin ((t i : ℝ) * y) * Real.sin ((t j : ℝ) * y)) := by
  let z : ℂ := ∑ j : Fin n, (a j : ℂ) * (Complex.exp (Complex.I * ((t j : ℝ) * y : ℝ)) - 1)
  have hre : z.re = -∑ j : Fin n, a j * (1 - Real.cos ((t j : ℝ) * y)) := by
    simp only [z, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.one_re, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have him : z.im = ∑ j : Fin n, a j * Real.sin ((t j : ℝ) * y) := by
    simp only [z, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.sub_im, Complex.one_im, sub_zero, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, ← sq, ← sq, neg_sq]
  simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Integrability on `(0, ∞)` of the harmonic $L^2$ integrand associated to a finite linear
combination when `0 < H < 1`. -/
theorem integrableOn_harmonic_linearCombination {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {n : ℕ} (t : Fin n → ℝ≥0) (a : Fin n → ℝ) :
    IntegrableOn (fun y : ℝ ↦
      ‖∑ j : Fin n, (a j : ℂ) * (Complex.exp (Complex.I * ((t j : ℝ) * y : ℝ)) - 1)‖ ^ 2 *
        y ^ (-(1 + 2 * H))) (Ioi (0 : ℝ)) := by
  have hsum : (fun y : ℝ ↦
      ‖∑ j : Fin n, (a j : ℂ) * (Complex.exp (Complex.I * ((t j : ℝ) * y : ℝ)) - 1)‖ ^ 2 *
        y ^ (-(1 + 2 * H))) =
      fun y : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, a i * a j *
        (((1 - Real.cos ((t i : ℝ) * y)) * (1 - Real.cos ((t j : ℝ) * y)) +
          Real.sin ((t i : ℝ) * y) * Real.sin ((t j : ℝ) * y)) * y ^ (-(1 + 2 * H))) := by
    ext y
    rw [norm_sq_harmonic_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrableOn_harmonic_cos_sin_term hH0 hH1 (t i) (t j)).const_mul (a i * a j)

/-- **Harmonic representation of finite-dimensional covariance quadratic forms**: for every Hurst
exponent `0 < H < 1`, `n : ℕ`, times `t : Fin n → ℝ≥0`, and coefficients `a : Fin n → ℝ`,
`2 * w_H * ∑ i, ∑ j, a i * a j * fbmCov H (t i) (t j)` equals the $L^2((0, \infty))$ integral of
`‖∑ j, a j * (exp (I * t_j * y) - 1)‖ ^ 2 * y ^ (-(1 + 2 * H))`. -/
theorem fbmCov_harmonic_linearCombination {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {n : ℕ} (t : Fin n → ℝ≥0) (a : Fin n → ℝ) :
    2 * (∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H))) *
        (∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j)) =
      ∫ y in Ioi (0 : ℝ),
        ‖∑ j : Fin n, (a j : ℂ) * (Complex.exp (Complex.I * ((t j : ℝ) * y : ℝ)) - 1)‖ ^ 2 *
          y ^ (-(1 + 2 * H)) := by
  let f (i j : Fin n) (y : ℝ) : ℝ := a i * a j *
    (((1 - Real.cos ((t i : ℝ) * y)) * (1 - Real.cos ((t j : ℝ) * y)) +
      Real.sin ((t i : ℝ) * y) * Real.sin ((t j : ℝ) * y)) * y ^ (-(1 + 2 * H)))
  have hf_int (i j : Fin n) : IntegrableOn (f i j) (Ioi (0 : ℝ)) :=
    (integrableOn_harmonic_cos_sin_term hH0 hH1 (t i) (t j)).const_mul (a i * a j)
  have hsum : (fun y : ℝ ↦
      ‖∑ j : Fin n, (a j : ℂ) * (Complex.exp (Complex.I * ((t j : ℝ) * y : ℝ)) - 1)‖ ^ 2 *
        y ^ (-(1 + 2 * H))) = fun y : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, f i j y := by
    ext y
    rw [norm_sq_harmonic_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by simp only [f]; ring
  rw [hsum, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf_int i j]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hf_int i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∫ y in Ioi (0 : ℝ), f i j y =
      a i * a j * (2 * harmonicWeight H * fbmCov H (t i) (t j)) := by
    simp only [f, integral_const_mul, ← harmonic_fbmCov_eq hH0 hH1 (t i) (t j)]
  rw [hterm, harmonicWeight_def]
  ring

/-- **Variance of a finite linear combination of fractional Brownian motion**: for any fractional
Brownian motion `B` with Hurst parameter `H : ℝ`, times `t : Fin n → ℝ≥0`, and coefficients
`a : Fin n → ℝ`,
`Var[fun ω ↦ ∑ j, a j * B (t j) ω; P] = ∑ i, ∑ j, a i * a j * fbmCov H (t i) (t j)`. -/
theorem IsFractionalBrownianMotion.variance_linearCombination_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFractionalBrownianMotion H B P) {n : ℕ} (t : Fin n → ℝ≥0) (a : Fin n → ℝ) :
    Var[fun ω ↦ ∑ j : Fin n, a j * B (t j) ω; P] =
      ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hmem (j : Fin n) : MemLp (fun ω ↦ a j * B (t j) ω) 2 P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval (t j)).memLp_two.const_mul (a j)
  have hae : AEMeasurable (fun ω ↦ ∑ j : Fin n, a j * B (t j) ω) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hB.aemeasurable (t j)).const_mul (a j)
  have hfun : (fun ω ↦ ∑ j : Fin n, a j * B (t j) ω) =
      ∑ j : Fin n, (fun ω ↦ a j * B (t j) ω) := by
    ext ω; simp
  rw [← covariance_self hae, hfun, covariance_sum_sum' (fun i _ ↦ hmem i) (fun j _ ↦ hmem j)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hci : (fun ω ↦ a i * B (t i) ω) = a i • B (t i) := rfl
  have hcj : (fun ω ↦ a j * B (t j) ω) = a j • B (t j) := rfl
  rw [hci, hcj, covariance_smul_left, covariance_smul_right, hB.covariance_eval (t i) (t j)]
  ring

end HarmonicLinearCombination

/-! ### Test-function Fourier bounds, Abel regularization, and strong local nondeterminism -/

section StrongLocalNondeterminism

private def lndWindow (x : ℝ) : ℝ := 6 * x * (1 - x)

private def lndWindowDeriv (x : ℝ) : ℝ := 6 - 12 * x

private lemma lndWindow_zero : lndWindow 0 = 0 := by simp [lndWindow]

private lemma lndWindow_one : lndWindow 1 = 0 := by simp [lndWindow]

private lemma lndWindow_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ lndWindow x := by
  unfold lndWindow
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have h0 : 0 ≤ x := hx.1
  positivity

private lemma hasDerivAt_lndWindow (x : ℝ) : HasDerivAt lndWindow (lndWindowDeriv x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 6 * t) 6 x := by
    simpa using (hasDerivAt_id' x).const_mul (6 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id' x).const_sub (1 : ℝ)
  have heq : 6 * (1 - x) + 6 * x * (-1) = lndWindowDeriv x := by
    dsimp [lndWindowDeriv]; ring
  rw [← heq]
  exact h1.mul h2

private lemma continuous_lndWindow : Continuous lndWindow := by
  unfold lndWindow; fun_prop

private lemma integral_lndWindow : ∫ x in (0 : ℝ)..1, lndWindow x = 1 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (lndWindow x) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul 3
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (2 * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul 2
    convert hd1.sub hd2 using 1
    dsimp [lndWindow]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_lndWindow.intervalIntegrable 0 1)]
  norm_num

private lemma abs_lndWindowDeriv_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |lndWindowDeriv x| ≤ 6 := by
  rw [lndWindowDeriv, abs_le]
  constructor <;> linarith [hx.1, hx.2]

private noncomputable def lndUnitFT (z : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, ((lndWindow x : ℝ) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))

private lemma continuous_lndUnitFT : Continuous lndUnitFT := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z x : ℝ ↦ ((lndWindow x : ℝ) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)))
    ?_ 0 1
  unfold Function.uncurry
  exact (Complex.continuous_ofReal.comp (continuous_lndWindow.comp continuous_snd)).mul
    (Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp continuous_snd)))

private lemma norm_lndUnitFT_le_one (z : ℝ) : ‖lndUnitFT z‖ ≤ 1 := by
  have hle : ‖lndUnitFT z‖ ≤
      ∫ x in (0 : ℝ)..1, ‖((lndWindow x : ℝ) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have heq : ∫ x in (0 : ℝ)..1,
      ‖((lndWindow x : ℝ) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))‖ =
      ∫ x in (0 : ℝ)..1, lndWindow x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hexp : Complex.I * (z : ℂ) * (x : ℂ) = (((z * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (lndWindow_nonneg hx)]
  linarith [hle, heq, integral_lndWindow]

private lemma norm_lndUnitFT_le_div {z : ℝ} (hz : z ≠ 0) : ‖lndUnitFT z‖ ≤ 6 / |z| := by
  let u : ℝ → ℂ := fun x ↦ (lndWindow x : ℂ)
  let u' : ℝ → ℂ := fun x ↦ (lndWindowDeriv x : ℂ)
  let c : ℂ := Complex.I * (z : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hz)
  let v : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ)) / c
  let v' : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ))
  have hu_cont : ContinuousOn u (uIcc 0 1) :=
    (Complex.continuous_ofReal.comp continuous_lndWindow).continuousOn
  have hv_cont : ContinuousOn v (uIcc 0 1) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div_const
      c).continuousOn
  have hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x := fun x _ ↦
    (hasDerivAt_lndWindow x).ofReal_comp
  have hv_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (v' x) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
    have hexp := hlin.cexp.div_const c
    convert hexp using 1
    dsimp [v']
    field_simp [hc]
  have hu'_cont : Continuous u' :=
    Complex.continuous_ofReal.comp (by unfold lndWindowDeriv; fun_prop)
  have hv'_cont : Continuous v' :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hu_deriv)
    (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hv_deriv)
    (hu'_cont.intervalIntegrable 0 1) (hv'_cont.intervalIntegrable 0 1)
  have hibp' : lndUnitFT z = -∫ x in (0 : ℝ)..1, u' x * v x := by
    have h1 : lndUnitFT z = ∫ x in (0 : ℝ)..1, u x * v' x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [u, v', c, mul_assoc]
    rw [h1, hibp]
    simp [u, lndWindow_zero, lndWindow_one]
  rw [hibp', norm_neg]
  have hnorm : ‖∫ x in (0 : ℝ)..1, u' x * v x‖ ≤ ∫ x in (0 : ℝ)..1, ‖u' x * v x‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hbound : ∫ x in (0 : ℝ)..1, ‖u' x * v x‖ ≤ ∫ _ in (0 : ℝ)..1, (6 / |z|) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hu'_cont.mul (hv'_cont.div_const c)).norm.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) fun x hx ↦ ?_
    have hexp : c * (x : ℂ) = (((z * x : ℝ) : ℂ) * Complex.I) := by
      dsimp [c]; push_cast; ring
    have hnorm_c : ‖c‖ = |z| := by
      rw [show c = Complex.I * (z : ℂ) by rfl, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    have hnorm_v : ‖v x‖ = |z|⁻¹ := by
      dsimp [v]
      rw [norm_div, hexp, Complex.norm_exp_ofReal_mul_I, hnorm_c, one_div]
    rw [norm_mul, hnorm_v]
    have hnorm_u' : ‖u' x‖ = |lndWindowDeriv x| := by
      dsimp [u']; rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_u', ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (abs_lndWindowDeriv_le hx) (abs_nonneg z)
  have hconst : ∫ _ in (0 : ℝ)..1, (6 / |z|) = 6 / |z| := by simp
  exact hnorm.trans (hbound.trans_eq hconst)

private lemma integrableOn_norm_lndUnitFT_sq_mul_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    IntegrableOn (fun u : ℝ ↦ ‖lndUnitFT u‖ ^ 2 * u ^ (2 * H - 1)) (Ioi (0 : ℝ)) := by
  have hmeas : Measurable fun u : ℝ ↦ ‖lndUnitFT u‖ ^ 2 * u ^ (2 * H - 1) :=
    ((continuous_lndUnitFT.norm.pow 2).measurable).mul (by fun_prop)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae (t := Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (2 * H - 1)) (Ioo (0 : ℝ) 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (s := 2 * H - 1) (t := 1) zero_lt_one).mpr
        (by linarith)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hu0.le _))]
    have h1 : ‖lndUnitFT u‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (lndUnitFT u), norm_lndUnitFT_le_one u]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _) h1
  · have hdom : IntegrableOn (fun u : ℝ ↦ (36 : ℝ) * u ^ (2 * H - 3)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 36
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hu0.le _))]
    have hdiv : ‖lndUnitFT u‖ ≤ 6 / u := by
      simpa [abs_of_pos hu0] using norm_lndUnitFT_le_div hu0.ne'
    have hsq : ‖lndUnitFT u‖ ^ 2 ≤ 36 * u ^ (-2 : ℝ) := by
      have h1 : ‖lndUnitFT u‖ ^ 2 ≤ (6 / u) ^ 2 := by
        nlinarith [norm_nonneg (lndUnitFT u)]
      have h2 : (6 / u) ^ 2 = 36 * u ^ (-2 : ℝ) := by
        rw [div_pow, Real.rpow_neg hu0.le, Real.rpow_two]; ring
      linarith
    calc ‖lndUnitFT u‖ ^ 2 * u ^ (2 * H - 1)
        ≤ (36 * u ^ (-2 : ℝ)) * u ^ (2 * H - 1) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hu0.le _)
      _ = 36 * (u ^ (-2 : ℝ) * u ^ (2 * H - 1)) := by ring
      _ = 36 * u ^ (2 * H - 3) := by
          rw [← Real.rpow_add hu0]; congr 2; ring

private noncomputable def lndKernelFT (s₀ s₁ y : ℝ) : ℂ :=
  ∫ u in s₀..s₁,
    (((lndWindow ((u - s₀) / (s₁ - s₀)) / (s₁ - s₀) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)))

private lemma lndKernelFT_eq_exp_mul_lndUnitFT {s₀ s₁ : ℝ} (hs : s₀ < s₁) (y : ℝ) :
    lndKernelFT s₀ s₁ y =
      Complex.exp (Complex.I * (s₀ : ℂ) * (y : ℂ)) * lndUnitFT ((s₁ - s₀) * y) := by
  set Δ : ℝ := s₁ - s₀
  have hΔ : 0 < Δ := sub_pos.mpr hs
  unfold lndKernelFT lndUnitFT
  rw [← intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_add
    (fun u : ℝ ↦ (((lndWindow ((u - s₀) / Δ) / Δ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)))) hΔ.ne' s₀ (a := 0) (b := 1)
  rw [mul_zero, zero_add, mul_one, show Δ + s₀ = s₁ by dsimp [Δ]; ring] at hsub
  have hsmul : (Δ⁻¹ • ∫ u in s₀..s₁, (((lndWindow ((u - s₀) / Δ) / Δ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)))) =
      (Δ : ℂ)⁻¹ * ∫ u in s₀..s₁, (((lndWindow ((u - s₀) / Δ) / Δ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) := by
    rw [Complex.real_smul, Complex.ofReal_inv]
  rw [hsmul] at hsub
  have heq_integrand :
      (∫ x in (0 : ℝ)..1,
        Complex.exp (Complex.I * (s₀ : ℂ) * (y : ℂ)) *
          (((lndWindow x : ℝ) : ℂ) * Complex.exp (Complex.I * ((Δ * y : ℝ) : ℂ) * (x : ℂ)))) =
      (Δ : ℂ) * ∫ x in (0 : ℝ)..1,
        (((lndWindow ((Δ * x + s₀ - s₀) / Δ) / Δ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Δ * x + s₀ : ℝ) : ℂ) * (y : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have harg1 : (Δ * x + s₀ - s₀) / Δ = x := by field_simp [hΔ.ne']; ring
    have harg2 : Complex.I * ((Δ * x + s₀ : ℝ) : ℂ) * (y : ℂ) =
        Complex.I * (s₀ : ℂ) * (y : ℂ) + Complex.I * ((Δ * y : ℝ) : ℂ) * (x : ℂ) := by
      push_cast; ring
    rw [harg1, harg2, Complex.exp_add]
    push_cast
    have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    field_simp [hΔc]
  rw [heq_integrand, hsub]
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hΔc, one_mul]

private lemma norm_lndKernelFT_eq {s₀ s₁ : ℝ} (hs : s₀ < s₁) (y : ℝ) :
    ‖lndKernelFT s₀ s₁ y‖ = ‖lndUnitFT ((s₁ - s₀) * y)‖ := by
  rw [lndKernelFT_eq_exp_mul_lndUnitFT hs y, norm_mul]
  have hexp : Complex.I * (s₀ : ℂ) * (y : ℂ) = (((s₀ * y : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma integrableOn_norm_lndKernelFT_sq_mul_rpow {H s₀ s₁ : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hs : s₀ < s₁) :
    IntegrableOn (fun y : ℝ ↦ ‖lndKernelFT s₀ s₁ y‖ ^ 2 * y ^ (2 * H - 1)) (Ioi (0 : ℝ)) := by
  set Δ : ℝ := s₁ - s₀
  have hΔ : 0 < Δ := sub_pos.mpr hs
  have hint : IntegrableOn
      (fun y : ℝ ↦ ‖lndUnitFT (Δ * y)‖ ^ 2 * (Δ * y) ^ (2 * H - 1)) (Ioi (0 : ℝ)) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ ‖lndUnitFT u‖ ^ 2 * u ^ (2 * H - 1)) 0 hΔ).mpr
      (by simpa [mul_zero] using integrableOn_norm_lndUnitFT_sq_mul_rpow hH0 hH1)
  have hconst : IntegrableOn
      (fun y : ℝ ↦ Δ ^ (1 - 2 * H) * (‖lndUnitFT (Δ * y)‖ ^ 2 * (Δ * y) ^ (2 * H - 1)))
      (Ioi (0 : ℝ)) := hint.const_mul (Δ ^ (1 - 2 * H))
  refine MeasureTheory.IntegrableOn.congr_fun hconst (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  rw [norm_lndKernelFT_eq hs y, Real.mul_rpow hΔ.le hy.le, ← mul_assoc,
    mul_comm (Δ ^ (1 - 2 * H)), mul_assoc (‖lndUnitFT (Δ * y)‖ ^ 2),
    ← mul_assoc (Δ ^ (1 - 2 * H)), ← Real.rpow_add hΔ,
    show (1 - 2 * H) + (2 * H - 1) = 0 by ring, Real.rpow_zero, one_mul]

private lemma integral_norm_lndKernelFT_sq_mul_rpow {H s₀ s₁ : ℝ}
    (hs : s₀ < s₁) :
    ∫ y in Ioi (0 : ℝ), ‖lndKernelFT s₀ s₁ y‖ ^ 2 * y ^ (2 * H - 1) =
      (s₁ - s₀) ^ (-(2 * H)) *
        ∫ u in Ioi (0 : ℝ), ‖lndUnitFT u‖ ^ 2 * u ^ (2 * H - 1) := by
  set Δ : ℝ := s₁ - s₀
  have hΔ : 0 < Δ := sub_pos.mpr hs
  have hscale : EqOn (fun y : ℝ ↦ ‖lndKernelFT s₀ s₁ y‖ ^ 2 * y ^ (2 * H - 1))
      (fun y : ℝ ↦ Δ ^ (1 - 2 * H) * (‖lndUnitFT (Δ * y)‖ ^ 2 * (Δ * y) ^ (2 * H - 1)))
      (Ioi (0 : ℝ)) := fun y (hy : 0 < y) ↦ by
    dsimp only
    rw [norm_lndKernelFT_eq hs y, Real.mul_rpow hΔ.le hy.le]
    have hpow : Δ ^ (1 - 2 * H) * Δ ^ (2 * H - 1) = 1 := by
      rw [← Real.rpow_add hΔ, show (1 - 2 * H) + (2 * H - 1) = 0 by ring, Real.rpow_zero]
    calc ‖lndUnitFT (Δ * y)‖ ^ 2 * y ^ (2 * H - 1)
        = (Δ ^ (1 - 2 * H) * Δ ^ (2 * H - 1)) * (‖lndUnitFT (Δ * y)‖ ^ 2 * y ^ (2 * H - 1)) := by
            rw [hpow, one_mul]
      _ = Δ ^ (1 - 2 * H) * (‖lndUnitFT (Δ * y)‖ ^ 2 * (Δ ^ (2 * H - 1) * y ^ (2 * H - 1))) := by
            ring
  rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul]
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ ‖lndUnitFT u‖ ^ 2 * u ^ (2 * H - 1)) 0 hΔ
  rw [mul_zero, smul_eq_mul] at hchg
  rw [hchg, ← mul_assoc, ← Real.rpow_neg_one Δ, ← Real.rpow_add hΔ,
    show (1 - 2 * H) + (-1 : ℝ) = -(2 * H) by ring]

private noncomputable def lndHarmonicSum {n : ℕ} (t : Fin n → ℝ≥0) (a : Fin n → ℝ) (y : ℝ) : ℂ :=
  ∑ j : Fin n, (a j : ℂ) * (Complex.exp (Complex.I * ((t j : ℝ) * y : ℝ)) - 1)

private lemma continuous_lndHarmonicSum {n : ℕ} (t : Fin n → ℝ≥0) (a : Fin n → ℝ) :
    Continuous (lndHarmonicSum t a) := by
  unfold lndHarmonicSum
  refine continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ?_
  exact (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).sub continuous_const

private lemma continuous_lndKernelFT {s₀ s₁ : ℝ} (hs : s₀ < s₁) :
    Continuous (lndKernelFT s₀ s₁) := by
  have heq : lndKernelFT s₀ s₁ =
      fun y : ℝ ↦ Complex.exp (Complex.I * (s₀ : ℂ) * (y : ℂ)) * lndUnitFT ((s₁ - s₀) * y) :=
    funext (lndKernelFT_eq_exp_mul_lndUnitFT hs)
  rw [heq]
  exact (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_id))).mul
    (continuous_lndUnitFT.comp (continuous_const.mul continuous_id))

private lemma sq_integral_mul_le_integral_sq_mul_integral_sq
    {f g : ℝ → ℝ} (hf_nonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ f y)
    (hg_nonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ g y)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hf2 : IntegrableOn (fun y ↦ f y ^ 2) (Ioi (0 : ℝ)))
    (hg2 : IntegrableOn (fun y ↦ g y ^ 2) (Ioi (0 : ℝ))) :
    IntegrableOn (fun y ↦ f y * g y) (Ioi (0 : ℝ)) ∧
      (∫ y in Ioi (0 : ℝ), f y * g y) ^ 2 ≤
        (∫ y in Ioi (0 : ℝ), f y ^ 2) * (∫ y in Ioi (0 : ℝ), g y ^ 2) := by
  have hfg : IntegrableOn (fun y ↦ f y * g y) (Ioi (0 : ℝ)) := by
    refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' (hf_meas.mul hg_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nonneg y hy) (hg_nonneg y hy))]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f y - g y)]
  refine ⟨hfg, ?_⟩
  set A : ℝ := ∫ y in Ioi (0 : ℝ), f y ^ 2
  set B : ℝ := ∫ y in Ioi (0 : ℝ), f y * g y
  set C : ℝ := ∫ y in Ioi (0 : ℝ), g y ^ 2
  have hA_nonneg : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun y _ ↦ sq_nonneg (f y)
  rcases hA_nonneg.eq_or_lt with hA0 | hA_pos
  · have hfae0 : (fun y ↦ f y ^ 2) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun y ↦ sq_nonneg (f y)) hf2).mp hA0.symm
    have hB0 : B = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hfae0] with y hy
      have hy0 : f y = 0 := sq_eq_zero_iff.mp hy
      simp [hy0]
    rw [hB0, ← hA0]
    norm_num
  · have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * B + C := by
      have hexp : ∀ y : ℝ, (t * f y - g y) ^ 2 =
          (t ^ 2 * f y ^ 2 - 2 * t * (f y * g y)) + g y ^ 2 := fun y ↦ by ring
      have h1_int : IntegrableOn
          (fun y : ℝ ↦ t ^ 2 * f y ^ 2 - 2 * t * (f y * g y)) (Ioi (0 : ℝ)) :=
        (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
      have hnonneg : 0 ≤ ∫ y in Ioi (0 : ℝ), (t * f y - g y) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioi fun y _ ↦ sq_nonneg _
      have heval : ∫ y in Ioi (0 : ℝ), (t * f y - g y) ^ 2 = t ^ 2 * A - 2 * t * B + C := by
        simp_rw [hexp]
        rw [integral_add h1_int hg2,
          integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
          integral_const_mul, integral_const_mul]
      linarith
    have hdisc := hquad (B / A)
    have hmul : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) :=
      mul_nonneg hA_pos.le hdisc
    have hsimp : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']
      ring
    linarith

private lemma lnd_pairing_cauchy_schwarz {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {n : ℕ} (t : Fin n → ℝ≥0) (a : Fin n → ℝ) {s₀ s₁ : ℝ} (hs : s₀ < s₁) :
    IntegrableOn (fun y : ℝ ↦
        ‖lndHarmonicSum t a y‖ * y ^ (-(1 / 2 + H)) *
          (‖lndKernelFT s₀ s₁ y‖ * y ^ (H - 1 / 2))) (Ioi (0 : ℝ)) ∧
      (∫ y in Ioi (0 : ℝ),
          ‖lndHarmonicSum t a y‖ * y ^ (-(1 / 2 + H)) *
            (‖lndKernelFT s₀ s₁ y‖ * y ^ (H - 1 / 2))) ^ 2 ≤
        (∫ y in Ioi (0 : ℝ), (‖lndHarmonicSum t a y‖ * y ^ (-(1 / 2 + H))) ^ 2) *
          (∫ y in Ioi (0 : ℝ), (‖lndKernelFT s₀ s₁ y‖ * y ^ (H - 1 / 2)) ^ 2) := by
  have hF_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ ‖lndHarmonicSum t a y‖ * y ^ (-(1 / 2 + H))) (volume.restrict (Ioi (0 : ℝ))) :=
    (((continuous_lndHarmonicSum t a).norm.measurable).mul (by fun_prop)).aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ ‖lndKernelFT s₀ s₁ y‖ * y ^ (H - 1 / 2)) (volume.restrict (Ioi (0 : ℝ))) :=
    (((continuous_lndKernelFT hs).norm.measurable).mul (by fun_prop)).aestronglyMeasurable
  have hF2 : IntegrableOn
      (fun y : ℝ ↦ (‖lndHarmonicSum t a y‖ * y ^ (-(1 / 2 + H))) ^ 2) (Ioi (0 : ℝ)) := by
    refine (integrableOn_harmonic_linearCombination hH0 hH1 t a).congr_fun ?_ measurableSet_Ioi
    intro y (hy : 0 < y)
    dsimp only [lndHarmonicSum]
    rw [mul_pow, ← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy.le]
    congr 2; ring
  have hG2 : IntegrableOn
      (fun y : ℝ ↦ (‖lndKernelFT s₀ s₁ y‖ * y ^ (H - 1 / 2)) ^ 2) (Ioi (0 : ℝ)) := by
    refine (integrableOn_norm_lndKernelFT_sq_mul_rpow hH0 hH1 hs).congr_fun ?_ measurableSet_Ioi
    intro y (hy : 0 < y)
    dsimp only
    rw [mul_pow, ← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy.le]
    congr 2; ring
  exact sq_integral_mul_le_integral_sq_mul_integral_sq
    (fun y hy ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_of_lt hy) _))
    (fun y hy ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_of_lt hy) _))
    hF_meas hG_meas hF2 hG2

private lemma integrableOn_exp_neg_mul_sin_div {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y) * (Real.sin (r * y) / y)) (Ioi (0 : ℝ)) := by
  have hexp : IntegrableOn (fun y : ℝ ↦ |r| * Real.exp (-ε * y)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).const_mul |r|
  refine hexp.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hy]
  calc Real.exp (-ε * y) * (|Real.sin (r * y)| / y)
      ≤ Real.exp (-ε * y) * (|r * y| / y) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right Real.abs_sin_le_abs hy.le) (Real.exp_pos _).le
    _ = |r| * Real.exp (-ε * y) := by
        rw [abs_mul, abs_of_pos hy]; field_simp [hy.ne']

private lemma integral_Ioi_exp_neg_mul_sin_div_of_pos {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (r * y) / y) =
      Real.pi / 2 - Real.arctan (ε / r) := by
  have hcont_prod :
      Continuous (Function.uncurry fun y s : ℝ ↦ Real.exp (-s * y) * Real.sin (r * y)) := by
    unfold Function.uncurry; fun_prop
  have hprod : Integrable (Function.uncurry fun y s : ℝ ↦ Real.exp (-s * y) * Real.sin (r * y))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi ε))) := by
    refine (MeasureTheory.integrable_prod_iff hcont_prod.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have hs : IntegrableOn (fun s : ℝ ↦ Real.exp (-y * s)) (Ioi ε) :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) ε
      have hs' : Integrable (fun s : ℝ ↦ Real.exp (-s * y)) (volume.restrict (Ioi ε)) := by
        refine hs.congr_fun (fun s _ ↦ by dsimp only; ring_nf) measurableSet_Ioi
      exact hs'.mul_const (Real.sin (r * y))
    · have hdom : IntegrableOn (fun y : ℝ ↦ |r| * Real.exp (-ε * y)) (Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).const_mul |r|
      have hnorm_meas : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ ‖Function.uncurry
            (fun y s : ℝ ↦ Real.exp (-s * y) * Real.sin (r * y)) p‖)
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi ε))) :=
        hcont_prod.norm.aestronglyMeasurable
      refine hdom.mono' hnorm_meas.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have hs_int : ∫ s in Ioi ε, ‖Real.exp (-s * y) * Real.sin (r * y)‖ =
          |Real.sin (r * y)| * (Real.exp (-ε * y) / y) := by
        have hcongr : ∫ s in Ioi ε, ‖Real.exp (-s * y) * Real.sin (r * y)‖ =
            ∫ s in Ioi ε, Real.exp (-y * s) * |Real.sin (r * y)| := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul, mul_comm s y,
            ← neg_mul]
        rw [hcongr, integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hy) ε]
        field_simp [hy.ne']
      dsimp only [Function.uncurry_apply_pair]
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _),
        hs_int]
      calc |Real.sin (r * y)| * (Real.exp (-ε * y) / y)
          ≤ |r * y| * (Real.exp (-ε * y) / y) :=
            mul_le_mul_of_nonneg_right Real.abs_sin_le_abs
              (div_nonneg (Real.exp_pos _).le hy.le)
        _ = |r| * Real.exp (-ε * y) := by
            rw [abs_mul, abs_of_pos hy]; field_simp [hy.ne']
  have hinner_y :
      (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (r * y) / y)) =
        ∫ y in Ioi (0 : ℝ), ∫ s in Ioi ε, Real.exp (-s * y) * Real.sin (r * y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have heq : (∫ s in Ioi ε, Real.exp (-s * y) * Real.sin (r * y)) =
        (∫ s in Ioi ε, Real.exp (-y * s)) * Real.sin (r * y) := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring_nf
    rw [heq, integral_exp_mul_Ioi (neg_lt_zero.mpr hy) ε]
    field_simp [hy.ne']
  rw [hinner_y, integral_integral_swap hprod]
  have hs_eval :
      (∫ s in Ioi ε, ∫ y in Ioi (0 : ℝ), Real.exp (-s * y) * Real.sin (r * y)) =
        ∫ s in Ioi ε, r / (s ^ 2 + r ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : ε < s) ↦ ?_
    have hs0 : 0 < s := hε.trans hs
    have hsin := TauCeti.integral_Ioi_exp_neg_mul_mul_sin (div_pos hs0 hr)
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-(u * (s / r))) * Real.sin u) 0 hr
    rw [mul_zero, smul_eq_mul] at hcomp
    have hcongr : ∫ y in Ioi (0 : ℝ), Real.exp (-s * y) * Real.sin (r * y) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(r * y * (s / r))) * Real.sin (r * y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      congr 2; field_simp [hr.ne']
    rw [hcongr, hcomp, hsin]
    field_simp [hr.ne']; ring
  rw [hs_eval]
  have hderiv : ∀ s ∈ Ici ε,
      HasDerivAt (fun x : ℝ ↦ Real.arctan (x / r)) (r / (s ^ 2 + r ^ 2)) s := by
    intro s _
    have hd := ((hasDerivAt_id' s).div_const r).arctan
    convert hd using 1
    field_simp [hr.ne', (by positivity : s ^ 2 + r ^ 2 ≠ 0)]; ring
  have hint_s : IntegrableOn (fun s : ℝ ↦ r / (s ^ 2 + r ^ 2)) (Ioi ε) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ r * s ^ (-2 : ℝ)) (Ioi ε) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hε).const_mul r
    refine hdom.mono' (Measurable.aestronglyMeasurable (by measurability)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : ε < s)
    have hs0 : 0 < s := hε.trans hs
    rw [Real.norm_of_nonneg (by positivity)]
    have hden : s ^ 2 ≤ s ^ 2 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg r)
    calc r / (s ^ 2 + r ^ 2) ≤ r / s ^ 2 :=
          div_le_div_of_nonneg_left hr.le (sq_pos_of_pos hs0) hden
      _ = r * s ^ (-2 : ℝ) := by rw [Real.rpow_neg hs0.le, Real.rpow_two, div_eq_mul_inv]
  have htend : Tendsto (fun s : ℝ ↦ Real.arctan (s / r)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hr)
  exact integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_s htend

private noncomputable def dirichletLimit (r : ℝ) : ℝ :=
  if 0 < r then Real.pi / 2 else if r < 0 then -(Real.pi / 2) else 0

private lemma norm_integral_exp_neg_mul_sin_div_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ‖∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (r * y) / y)‖ ≤ Real.pi / 2 := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hr' : 0 < -r := neg_pos.mpr hr_neg
    have heq : (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (r * y) / y)) =
        -(∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin ((-r) * y) / y)) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [show (-r) * y = -(r * y) by ring, Real.sin_neg]; ring
    rw [heq, norm_neg, integral_Ioi_exp_neg_mul_sin_div_of_pos hε hr', Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ Real.arctan (ε / -r) := Real.arctan_nonneg.mpr (div_pos hε hr').le
    have hpi : Real.arctan (ε / -r) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    constructor <;> linarith
  · simp only [zero_mul, Real.sin_zero, zero_div, mul_zero, integral_zero, norm_zero]
    positivity
  · rw [integral_Ioi_exp_neg_mul_sin_div_of_pos hε hr_pos, Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ Real.arctan (ε / r) := Real.arctan_nonneg.mpr (div_pos hε hr_pos).le
    have hpi : Real.arctan (ε / r) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    constructor <;> linarith

private lemma tendsto_integral_exp_neg_mul_sin_div (r : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (r * y) / y))
      (𝓝[>] 0) (𝓝 (dirichletLimit r)) := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hr' : 0 < -r := neg_pos.mpr hr_neg
    have hlim_eq : dirichletLimit r = -(Real.pi / 2) := by
      simp [dirichletLimit, not_lt.mpr hr_neg.le, hr_neg]
    rw [hlim_eq]
    have heq : (fun ε : ℝ ↦ -(Real.pi / 2 - Real.arctan (ε / -r))) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (r * y) / y) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hneg : (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (r * y) / y)) =
          -(∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin ((-r) * y) / y)) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [show (-r) * y = -(r * y) by ring, Real.sin_neg]; ring
      rw [hneg, integral_Ioi_exp_neg_mul_sin_div_of_pos hε hr']
    refine Tendsto.congr' heq ?_
    have harctan : Tendsto (fun ε : ℝ ↦ Real.arctan (ε / -r)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Real.arctan ((0 : ℝ) / -r) = 0 := by simp
      have hcont : Continuous fun ε : ℝ ↦ Real.arctan (ε / -r) :=
        Real.continuous_arctan.comp (continuous_id.div_const (-r))
      simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.sub harctan).neg
  · simp [dirichletLimit]
  · have hlim_eq : dirichletLimit r = Real.pi / 2 := by simp [dirichletLimit, hr_pos]
    rw [hlim_eq]
    have heq : (fun ε : ℝ ↦ Real.pi / 2 - Real.arctan (ε / r)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (r * y) / y) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (integral_Ioi_exp_neg_mul_sin_div_of_pos hε hr_pos).symm
    refine Tendsto.congr' heq ?_
    have harctan : Tendsto (fun ε : ℝ ↦ Real.arctan (ε / r)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Real.arctan ((0 : ℝ) / r) = 0 := by simp
      have hcont : Continuous fun ε : ℝ ↦ Real.arctan (ε / r) :=
        Real.continuous_arctan.comp (continuous_id.div_const r)
      simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.sub harctan

private lemma integral_lndWindow_rescaled {s₀ s₁ : ℝ} (hs : s₀ < s₁) :
    ∫ u in s₀..s₁, lndWindow ((u - s₀) / (s₁ - s₀)) / (s₁ - s₀) = 1 := by
  set Δ : ℝ := s₁ - s₀
  have hΔ : 0 < Δ := sub_pos.mpr hs
  have hsub := intervalIntegral.integral_comp_mul_add
    (fun u : ℝ ↦ lndWindow ((u - s₀) / Δ) / Δ) hΔ.ne' s₀ (a := 0) (b := 1)
  rw [mul_zero, zero_add, mul_one, show Δ + s₀ = s₁ by dsimp [Δ]; ring, smul_eq_mul] at hsub
  have heq : ∫ x in (0 : ℝ)..1, lndWindow ((Δ * x + s₀ - s₀) / Δ) / Δ =
      Δ⁻¹ * ∫ x in (0 : ℝ)..1, lndWindow x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have harg : (Δ * x + s₀ - s₀) / Δ = x := by field_simp [hΔ.ne']; ring
    rw [harg]; ring
  rw [heq, integral_lndWindow, mul_one] at hsub
  calc ∫ u in s₀..s₁, lndWindow ((u - s₀) / Δ) / Δ
      = Δ * (Δ⁻¹ * ∫ u in s₀..s₁, lndWindow ((u - s₀) / Δ) / Δ) := by field_simp [hΔ.ne']
    _ = Δ * Δ⁻¹ := by rw [← hsub]
    _ = 1 := mul_inv_cancel₀ hΔ.ne'

private lemma lnd_pairing_re_eq {n : ℕ} (t : Fin n → ℝ≥0) (a : Fin n → ℝ)
    {s₀ s₁ : ℝ} {y : ℝ} (hy : 0 < y) :
    (lndHarmonicSum t a y * star (lndKernelFT s₀ s₁ y) / (Complex.I * (y : ℂ))).re =
      ∑ j : Fin n, a j * ∫ u in s₀..s₁,
        (lndWindow ((u - s₀) / (s₁ - s₀)) / (s₁ - s₀)) *
          ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y) := by
  let ψ (u : ℝ) : ℝ := lndWindow ((u - s₀) / (s₁ - s₀)) / (s₁ - s₀)
  have hψ_cont : Continuous ψ := by
    unfold ψ
    exact (continuous_lndWindow.comp
      ((continuous_id.sub continuous_const).div_const (s₁ - s₀))).div_const (s₁ - s₀)
  have hstar : star (lndKernelFT s₀ s₁ y) =
      ∫ u in s₀..s₁, ((ψ u : ℝ) : ℂ) * Complex.exp (Complex.I * ((-u : ℝ) : ℂ) * (y : ℂ)) := by
    dsimp [lndKernelFT]
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    change starRingEnd ℂ (((ψ u : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) = _
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    have h1 : Complex.I * (u : ℂ) * (y : ℂ) = (((u * y : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have h2 : Complex.I * ((-u : ℝ) : ℂ) * (y : ℂ) = (((-(u * y) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  have hmul : lndHarmonicSum t a y * star (lndKernelFT s₀ s₁ y) / (Complex.I * (y : ℂ)) =
      ∫ u in s₀..s₁, (lndHarmonicSum t a y / (Complex.I * (y : ℂ))) *
        (((ψ u : ℝ) : ℂ) * Complex.exp (Complex.I * ((-u : ℝ) : ℂ) * (y : ℂ))) := by
    rw [hstar, intervalIntegral.integral_const_mul]
    ring
  have hint_u : IntervalIntegrable
      (fun u : ℝ ↦ (lndHarmonicSum t a y / (Complex.I * (y : ℂ))) *
        (((ψ u : ℝ) : ℂ) * Complex.exp (Complex.I * ((-u : ℝ) : ℂ) * (y : ℂ))))
      volume s₀ s₁ := by
    refine Continuous.intervalIntegrable ?_ s₀ s₁
    refine continuous_const.mul ((Complex.continuous_ofReal.comp hψ_cont).mul ?_)
    exact Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_neg)).mul continuous_const)
  rw [hmul, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_u]
  have hterm_re : (fun u : ℝ ↦
      Complex.reCLM ((lndHarmonicSum t a y / (Complex.I * (y : ℂ))) *
        (((ψ u : ℝ) : ℂ) * Complex.exp (Complex.I * ((-u : ℝ) : ℂ) * (y : ℂ))))) =
      fun u : ℝ ↦ ∑ j : Fin n, a j *
        (ψ u * ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y)) := by
    ext u
    rw [Complex.reCLM_apply]
    have hsum_u : (lndHarmonicSum t a y / (Complex.I * (y : ℂ))) *
        (((ψ u : ℝ) : ℂ) * Complex.exp (Complex.I * ((-u : ℝ) : ℂ) * (y : ℂ))) =
        ∑ j : Fin n, ((a j * ψ u : ℝ) : ℂ) *
          ((Complex.exp (Complex.I * ((((t j : ℝ) - u : ℝ) * y : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (((-u * y : ℝ) : ℂ)))) / (Complex.I * (y : ℂ))) := by
      dsimp [lndHarmonicSum]
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he1 : Complex.exp (Complex.I * (((((t j : ℝ) - u : ℝ) * y : ℝ)) : ℂ)) =
          Complex.exp (Complex.I * ((t j : ℝ) * y : ℝ)) *
            Complex.exp (Complex.I * ((-u : ℝ) : ℂ) * (y : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (Complex.I * (((-u * y : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((-u : ℝ) : ℂ) * (y : ℂ)) := by
        congr 1; push_cast; ring
      rw [he1, he2]
      push_cast
      ring
    rw [hsum_u, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hre_div (θ : ℝ) :
        (Complex.exp (Complex.I * (θ : ℂ)) / (Complex.I * (y : ℂ))).re = Real.sin θ / y := by
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I, Complex.div_re]
      simp [Complex.normSq_apply, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
      field_simp [hy.ne']
    rw [Complex.re_ofReal_mul, sub_div, Complex.sub_re,
      hre_div (((t j : ℝ) - u) * y), hre_div (-u * y), neg_mul, Real.sin_neg]
    ring
  rw [hterm_re]
  rw [intervalIntegral.integral_finsetSum (f := fun (j : Fin n) (u : ℝ) ↦
      a j * (ψ u * ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y))) ?_]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
  · intro j _
    refine Continuous.intervalIntegrable ?_ s₀ s₁
    exact continuous_const.mul (hψ_cont.mul ((Real.continuous_sin.comp
      ((continuous_const.sub continuous_id).mul continuous_const) |>.add
      (Real.continuous_sin.comp (continuous_id.mul continuous_const))).div_const y))

private lemma lnd_product_integrable {n : ℕ} (t : Fin n → ℝ≥0)
    {s₀ s₁ ε : ℝ} (hs0 : 0 ≤ s₀) (hs : s₀ < s₁) (hε : 0 < ε) (j : Fin n) :
    Integrable
      (Function.uncurry fun y u : ℝ ↦ Real.exp (-ε * y) *
        ((lndWindow ((u - s₀) / (s₁ - s₀)) / (s₁ - s₀)) *
          ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc s₀ s₁))) := by
  set Δ : ℝ := s₁ - s₀
  have hΔ : 0 < Δ := sub_pos.mpr hs
  let ψ (u : ℝ) : ℝ := lndWindow ((u - s₀) / Δ) / Δ
  have hψ_cont : Continuous ψ := by
    unfold ψ
    exact (continuous_lndWindow.comp ((continuous_id.sub continuous_const).div_const Δ)).div_const Δ
  have hψ_nonneg : ∀ u ∈ Icc s₀ s₁, 0 ≤ ψ u := fun u hu ↦ by
    refine div_nonneg (lndWindow_nonneg ?_) hΔ.le
    rw [Set.mem_Icc, le_div_iff₀ hΔ, div_le_iff₀ hΔ]
    constructor <;> linarith [hu.1, hu.2]
  let Mj : ℝ := (t j : ℝ) + 2 * s₁
  have hdom : Integrable
      (Function.uncurry fun y u : ℝ ↦ (Mj * Real.exp (-ε * y)) * ψ u)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc s₀ s₁))) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).const_mul Mj).mul_prod
      hψ_cont.integrableOn_Ioc
  have hmeas : Measurable (Function.uncurry fun y u : ℝ ↦ Real.exp (-ε * y) *
      (ψ u * ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y))) := by
    have hψ_m : Measurable (fun p : ℝ × ℝ ↦ ψ p.2) := hψ_cont.measurable.comp measurable_snd
    have h1 : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-ε * p.1)) := by fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ ↦
        (Real.sin (((t j : ℝ) - p.2) * p.1) + Real.sin (p.2 * p.1)) / p.1) :=
      ((Real.continuous_sin.comp
        ((continuous_const.sub continuous_snd).mul continuous_fst)).measurable.add
        (Real.continuous_sin.comp
          (continuous_snd.mul continuous_fst)).measurable).div measurable_fst
    exact h1.mul (hψ_m.mul h2)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  rw [MeasureTheory.Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
  rcases hp with ⟨hy : 0 < p.1, hu⟩
  have hu_cc : p.2 ∈ Icc s₀ s₁ := Ioc_subset_Icc_self hu
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (hψ_nonneg p.2 hu_cc), abs_div, abs_of_pos hy]
  have hsin1 : |Real.sin (((t j : ℝ) - p.2) * p.1)| / p.1 ≤ |(t j : ℝ) - p.2| := by
    calc |Real.sin (((t j : ℝ) - p.2) * p.1)| / p.1
        ≤ |((t j : ℝ) - p.2) * p.1| / p.1 :=
          div_le_div_of_nonneg_right Real.abs_sin_le_abs hy.le
      _ = |(t j : ℝ) - p.2| := by rw [abs_mul, abs_of_pos hy]; field_simp [hy.ne']
  have hsin2 : |Real.sin (p.2 * p.1)| / p.1 ≤ |p.2| := by
    calc |Real.sin (p.2 * p.1)| / p.1
        ≤ |p.2 * p.1| / p.1 := div_le_div_of_nonneg_right Real.abs_sin_le_abs hy.le
      _ = |p.2| := by rw [abs_mul, abs_of_pos hy]; field_simp [hy.ne']
  have htri : |Real.sin (((t j : ℝ) - p.2) * p.1) + Real.sin (p.2 * p.1)| / p.1 ≤ Mj := by
    calc |Real.sin (((t j : ℝ) - p.2) * p.1) + Real.sin (p.2 * p.1)| / p.1
        ≤ (|Real.sin (((t j : ℝ) - p.2) * p.1)| + |Real.sin (p.2 * p.1)|) / p.1 :=
          div_le_div_of_nonneg_right (abs_add_le _ _) hy.le
      _ = |Real.sin (((t j : ℝ) - p.2) * p.1)| / p.1 + |Real.sin (p.2 * p.1)| / p.1 :=
          add_div _ _ _
      _ ≤ |(t j : ℝ) - p.2| + |p.2| := add_le_add hsin1 hsin2
      _ ≤ ((t j : ℝ) + s₁) + s₁ := by
          have ha1 : |(t j : ℝ) - p.2| ≤ (t j : ℝ) + s₁ := by
            rw [abs_le]; constructor <;> linarith [hu_cc.1, hu_cc.2, (t j).coe_nonneg]
          have ha2 : |p.2| ≤ s₁ := by
            rw [abs_le]; constructor <;> linarith [hs0, hu_cc.1, hu_cc.2]
          exact add_le_add ha1 ha2
      _ = Mj := by ring
  calc Real.exp (-ε * p.1) *
        (ψ p.2 * (|Real.sin (((t j : ℝ) - p.2) * p.1) + Real.sin (p.2 * p.1)| / p.1))
      ≤ Real.exp (-ε * p.1) * (ψ p.2 * Mj) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htri (hψ_nonneg p.2 hu_cc)) (Real.exp_pos _).le
    _ = Mj * Real.exp (-ε * p.1) * ψ p.2 := by ring

private lemma abel_regularization_pairing_eq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {n : ℕ} (t : Fin n → ℝ≥0) (a : Fin n → ℝ) (k : Fin n)
    {s₀ s₁ : ℝ} (hs0 : 0 ≤ s₀) (hs : s₀ < s₁)
    (hlt : ∀ j : Fin n, j < k → (t j : ℝ) ≤ s₀)
    (hge : ∀ j : Fin n, k ≤ j → s₁ ≤ (t j : ℝ)) :
    (∫ y in Ioi (0 : ℝ),
        lndHarmonicSum t a y * star (lndKernelFT s₀ s₁ y) / (Complex.I * (y : ℂ))).re =
      Real.pi * ∑ j ∈ Finset.Ici k, a j := by
  set Δ : ℝ := s₁ - s₀
  have hΔ : 0 < Δ := sub_pos.mpr hs
  let c (y : ℝ) : ℂ := lndHarmonicSum t a y * star (lndKernelFT s₀ s₁ y) / (Complex.I * (y : ℂ))
  have hcs := lnd_pairing_cauchy_schwarz hH0 hH1 t a hs
  have hc_meas : AEStronglyMeasurable c (volume.restrict (Ioi (0 : ℝ))) :=
    ((((continuous_lndHarmonicSum t a).measurable.mul
      (continuous_star.comp (continuous_lndKernelFT hs)).measurable).div
      (continuous_const.mul Complex.continuous_ofReal).measurable)).aestronglyMeasurable
  have hc_int : IntegrableOn c (Ioi (0 : ℝ)) := by
    refine hcs.1.mono' hc_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    dsimp [c]
    rw [norm_div, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
    have hrpow : y ^ (-(1 / 2 + H)) * y ^ (H - 1 / 2) = y⁻¹ := by
      rw [← Real.rpow_add hy, show -(1 / 2 + H) + (H - 1 / 2) = (-1 : ℝ) by ring,
        Real.rpow_neg_one]
    exact le_of_eq (by rw [div_eq_mul_inv, ← hrpow]; ring)
  let ψ (u : ℝ) : ℝ := lndWindow ((u - s₀) / Δ) / Δ
  have hψ_cont : Continuous ψ := by
    unfold ψ
    exact (continuous_lndWindow.comp ((continuous_id.sub continuous_const).div_const Δ)).div_const Δ
  have hψ_nonneg : ∀ u ∈ Icc s₀ s₁, 0 ≤ ψ u := fun u hu ↦ by
    refine div_nonneg (lndWindow_nonneg ?_) hΔ.le
    rw [Set.mem_Icc, le_div_iff₀ hΔ, div_le_iff₀ hΔ]
    constructor <;> linarith [hu.1, hu.2]
  have habel_dom :
      Tendsto (fun ε : ℝ ↦ (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) • c y).re)
        (𝓝[>] 0) (𝓝 (∫ y in Ioi (0 : ℝ), c y).re) := by
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖c y‖) ?_ ?_
      hc_int.norm ?_
    · refine Filter.Eventually.of_forall fun ε ↦ ?_
      exact (Continuous.aestronglyMeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul hc_meas
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
        Real.exp (-ε * y) • c y).tendsto 0).mono_left nhdsWithin_le_nhds
  let I_eps (ε : ℝ) : ℝ := ∑ j : Fin n, a j *
    ∫ u in s₀..s₁, ψ u * (∫ y in Ioi (0 : ℝ),
      Real.exp (-ε * y) * ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y))
  have habel_eval : (fun ε : ℝ ↦ (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) • c y).re) =ᶠ[𝓝[>] 0]
      I_eps := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hint_c : IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y) • c y) (Ioi (0 : ℝ)) := by
      refine hc_int.norm.mono' ((Continuous.aestronglyMeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul hc_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    have hre_smul : ∫ y in Ioi (0 : ℝ), Complex.reCLM (Real.exp (-ε * y) • c y) =
        ∫ y in Ioi (0 : ℝ), ∑ j : Fin n, a j * (Real.exp (-ε * y) *
          ∫ u in s₀..s₁, ψ u * ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul,
        lnd_pairing_re_eq t a hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hj_int (j : Fin n) : IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y) *
        ∫ u in s₀..s₁, ψ u * ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y))
        (Ioi (0 : ℝ)) := by
      have h_fst := (lnd_product_integrable t hs0 hs hε j).integral_prod_left
      refine h_fst.congr ?_
      filter_upwards with y
      simp only [Function.uncurry_apply_pair]
      rw [← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_const_mul]
    rw [hre_smul, integral_finsetSum _ fun j _ ↦ (hj_int j).const_mul (a j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    calc (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) *
          ∫ u in s₀..s₁, ψ u * ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y))
        = ∫ y in Ioi (0 : ℝ), ∫ u in Ioc s₀ s₁,
            Real.exp (-ε * y) *
              (ψ u * ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          rw [intervalIntegral.integral_of_le hs.le, integral_const_mul]
      _ = ∫ u in Ioc s₀ s₁, ∫ y in Ioi (0 : ℝ),
            Real.exp (-ε * y) * (ψ u * ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y)) :=
          integral_integral_swap (lnd_product_integrable t hs0 hs hε j)
      _ = ∫ u in s₀..s₁, ψ u * ∫ y in Ioi (0 : ℝ),
            Real.exp (-ε * y) * ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y) := by
          rw [intervalIntegral.integral_of_le hs.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
  have hlim_Ieps : Tendsto I_eps (𝓝[>] 0) (𝓝 (Real.pi * ∑ j ∈ Finset.Ici k, a j)) := by
    have hsum_eq : Real.pi * ∑ j ∈ Finset.Ici k, a j =
        ∑ j : Fin n, a j * (if k ≤ j then Real.pi else 0) := by
      have hfilter : Finset.Ici k = Finset.univ.filter (fun j : Fin n ↦ k ≤ j) := by
        ext j; simp
      rw [Finset.mul_sum, hfilter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsum_eq]
    refine tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul ?_
    have htarget :
        (if k ≤ j then Real.pi else 0) = ∫ u in s₀..s₁, ψ u * (if k ≤ j then Real.pi else 0) := by
      rw [intervalIntegral.integral_mul_const, integral_lndWindow_rescaled hs, one_mul]
    rw [htarget]
    simp_rw [intervalIntegral.integral_of_le hs.le]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ Real.pi * ψ u) ?_ ?_ (hψ_cont.integrableOn_Ioc.const_mul Real.pi) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hint_u := (lnd_product_integrable t hs0 hs hε j).integral_prod_right
      refine hint_u.aestronglyMeasurable.congr ?_
      filter_upwards with u
      simp only [Function.uncurry_apply_pair]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_cc : u ∈ Icc s₀ s₁ := Ioc_subset_Icc_self hu
      have hsplit :
          ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) *
            ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y) =
          (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (((t j : ℝ) - u) * y) / y)) +
            (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (u * y) / y)) := by
        rw [← integral_add (integrableOn_exp_neg_mul_sin_div hε _)
          (integrableOn_exp_neg_mul_sin_div hε _)]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
      rw [hsplit, norm_mul, Real.norm_of_nonneg (hψ_nonneg u hu_cc)]
      calc ψ u * ‖(∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (((t j : ℝ) - u) * y) / y)) +
            (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (u * y) / y))‖
          ≤ ψ u * (‖∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (((t j : ℝ) - u) * y) / y)‖ +
              ‖∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (u * y) / y)‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (hψ_nonneg u hu_cc)
        _ ≤ ψ u * (Real.pi / 2 + Real.pi / 2) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (norm_integral_exp_neg_mul_sin_div_le hε _)
                (norm_integral_exp_neg_mul_sin_div_le hε _))
              (hψ_nonneg u hu_cc)
        _ = Real.pi * ψ u := by ring
    · have hae : ∀ᵐ u ∂volume.restrict (Ioc s₀ s₁), u ∈ Ioo s₀ s₁ := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hae] with u hu
      have hu_pos : 0 < u := hs0.trans_lt hu.1
      have hlim_u := tendsto_integral_exp_neg_mul_sin_div u
      have hdir_u : dirichletLimit u = Real.pi / 2 := by simp [dirichletLimit, hu_pos]
      rw [hdir_u] at hlim_u
      have hcongr_ev :
          (fun ε : ℝ ↦ ψ u * ((∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) *
              (Real.sin (((t j : ℝ) - u) * y) / y)) +
            (∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) * (Real.sin (u * y) / y)))) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε : ℝ ↦ ψ u * ∫ y in Ioi (0 : ℝ), Real.exp (-ε * y) *
            ((Real.sin (((t j : ℝ) - u) * y) + Real.sin (u * y)) / y) := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [← integral_add (integrableOn_exp_neg_mul_sin_div hε _)
          (integrableOn_exp_neg_mul_sin_div hε _)]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
      refine Tendsto.congr' hcongr_ev ?_
      by_cases hjk : k ≤ j
      · have hpos_diff : 0 < (t j : ℝ) - u := sub_pos.mpr (hu.2.trans_le (hge j hjk))
        have hlim_d := tendsto_integral_exp_neg_mul_sin_div ((t j : ℝ) - u)
        have hdir_d : dirichletLimit ((t j : ℝ) - u) = Real.pi / 2 := by
          simp [dirichletLimit, hpos_diff]
        rw [hdir_d] at hlim_d
        simpa [hjk, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] using
          tendsto_const_nhds.mul (hlim_d.add hlim_u)
      · have hlt_jk : j < k := lt_of_not_ge hjk
        have hneg_diff : (t j : ℝ) - u < 0 := sub_neg.mpr ((hlt j hlt_jk).trans_lt hu.1)
        have hlim_d := tendsto_integral_exp_neg_mul_sin_div ((t j : ℝ) - u)
        have hdir_d : dirichletLimit ((t j : ℝ) - u) = -(Real.pi / 2) := by
          simp [dirichletLimit, not_lt.mpr hneg_diff.le, hneg_diff]
        rw [hdir_d] at hlim_d
        simpa [hjk] using tendsto_const_nhds.mul (hlim_d.add hlim_u)
  exact tendsto_nhds_unique (habel_dom.congr' habel_eval) hlim_Ieps

/-- **Strong local nondeterminism of the fractional Brownian covariance kernel**: for every Hurst
exponent `0 < H < 1`, there exists a constant `0 < C ≤ 1` (depending only on `H`) such that for
every `n ≥ 1`, strictly increasing positive times `0 < t 0 < t 1 < ⋯ < t (n - 1)`, and real
weights `a : Fin n → ℝ`,
`(C ^ (n - 1) / n) * ∑ k, (∑ j ≥ k, a j)^2 * (t k - t (k - 1))^(2H) ≤`
`∑ i, ∑ j, a i a j C_H(t_i, t_j)` (taking `t (-1) = 0`). -/
theorem fbmCov_strongLocalNondeterminism {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    ∃ C > 0, C ≤ 1 ∧ ∀ {n : ℕ} (hn : 1 ≤ n) {t : Fin n → ℝ≥0},
      0 < t ⟨0, hn⟩ → StrictMono t → ∀ (a : Fin n → ℝ),
      (C ^ (n - 1) / (n : ℝ)) * ∑ k : Fin n, (∑ j ∈ Finset.Ici k, a j) ^ 2 *
        ((t k : ℝ) - if _hk : 0 < (k : ℕ) then
          (t ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℝ) else 0) ^ (2 * H) ≤
      ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
  let w : ℝ := harmonicWeight H
  have hw_pos : 0 < w := harmonicWeight_pos hH0 hH1
  let M : ℝ := ∫ u in Ioi (0 : ℝ), ‖lndUnitFT u‖ ^ 2 * u ^ (2 * H - 1)
  let M' : ℝ := M + 1
  have hM' : 0 < M' := by
    have hM_nonneg : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hu.le _)
    dsimp [M']; linarith
  let C₀ : ℝ := Real.pi ^ 2 / (2 * w * M')
  have hC₀ : 0 < C₀ := div_pos (sq_pos_of_pos Real.pi_pos) (by positivity)
  let C : ℝ := min C₀ 1
  refine ⟨C, lt_min hC₀ zero_lt_one, min_le_right _ _, ?_⟩
  intro n hn t ht0 ht_mono a
  by_cases hn1 : n = 1
  · subst hn1
    have hfin1 : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
    have hici0 : Finset.Ici (0 : Fin 1) = {0} := by ext j; simp [Fin.eq_zero j]
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, one_mul, hfin1,
      Finset.sum_singleton, Fin.coe_ofNat_eq_mod, Nat.zero_mod, lt_self_iff_false,
      ↓reduceDIte, sub_zero, hici0, fbmCov_self hH0.ne']
    ring_nf; rfl
  · have hterm_le : ∀ k : Fin n,
        C * ((∑ j ∈ Finset.Ici k, a j) ^ 2 *
          ((t k : ℝ) - if hk : 0 < (k : ℕ) then
            (t ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℝ) else 0) ^ (2 * H)) ≤
        ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
      intro k
      let s₀ : ℝ := if hk : 0 < (k : ℕ) then
        (t ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℝ) else 0
      let s₁ : ℝ := (t k : ℝ)
      have hs0 : 0 ≤ s₀ := by
        dsimp [s₀]; split_ifs with hk
        · exact (t _).coe_nonneg
        · exact le_rfl
      have hs : s₀ < s₁ := by
        dsimp [s₀, s₁]; split_ifs with hk
        · exact NNReal.coe_lt_coe.mpr (ht_mono (Fin.mk_lt_mk.mpr (by omega)))
        · exact NNReal.coe_pos.mpr (by
            have hk0 : k = ⟨0, hn⟩ := Fin.ext (show (k : ℕ) = 0 by omega)
            rw [hk0]; exact ht0)
      have hlt : ∀ j : Fin n, j < k → (t j : ℝ) ≤ s₀ := by
        intro j hjk
        have hkpos : 0 < (k : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hjk
        dsimp [s₀]
        simp only [hkpos]
        exact NNReal.coe_le_coe.mpr (ht_mono.monotone (Fin.mk_le_mk.mpr (by
          have : (j : ℕ) < (k : ℕ) := hjk
          omega)))
      have hge : ∀ j : Fin n, k ≤ j → s₁ ≤ (t j : ℝ) := fun j hkj ↦
        NNReal.coe_le_coe.mpr (ht_mono.monotone hkj)
      have habel := abel_regularization_pairing_eq hH0 hH1 t a k hs0 hs hlt hge
      have hcs := lnd_pairing_cauchy_schwarz hH0 hH1 t a hs
      let F (y : ℝ) : ℝ := ‖lndHarmonicSum t a y‖ * y ^ (-(1 / 2 + H))
      let G (y : ℝ) : ℝ := ‖lndKernelFT s₀ s₁ y‖ * y ^ (H - 1 / 2)
      have hnorm_re : |Real.pi * ∑ j ∈ Finset.Ici k, a j| ≤ ∫ y in Ioi (0 : ℝ), F y * G y := by
        rw [← habel]
        calc |(∫ y in Ioi (0 : ℝ), lndHarmonicSum t a y * star (lndKernelFT s₀ s₁ y) /
                (Complex.I * (y : ℂ))).re|
            ≤ ‖∫ y in Ioi (0 : ℝ), lndHarmonicSum t a y * star (lndKernelFT s₀ s₁ y) /
                (Complex.I * (y : ℂ))‖ := Complex.abs_re_le_norm _
          _ ≤ ∫ y in Ioi (0 : ℝ), ‖lndHarmonicSum t a y * star (lndKernelFT s₀ s₁ y) /
                (Complex.I * (y : ℂ))‖ := MeasureTheory.norm_integral_le_integral_norm _
          _ = ∫ y in Ioi (0 : ℝ), F y * G y := by
              refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
              dsimp [F, G]
              rw [norm_div, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
              have hrpow : y ^ (-(1 / 2 + H)) * y ^ (H - 1 / 2) = y⁻¹ := by
                rw [← Real.rpow_add hy, show -(1 / 2 + H) + (H - 1 / 2) = (-1 : ℝ) by ring,
                  Real.rpow_neg_one]
              rw [div_eq_mul_inv, ← hrpow]; ring
      have hsq_re : (Real.pi * ∑ j ∈ Finset.Ici k, a j) ^ 2 ≤
          (∫ y in Ioi (0 : ℝ), F y ^ 2) * (∫ y in Ioi (0 : ℝ), G y ^ 2) := by
        calc (Real.pi * ∑ j ∈ Finset.Ici k, a j) ^ 2
            = |Real.pi * ∑ j ∈ Finset.Ici k, a j| ^ 2 := (sq_abs _).symm
          _ ≤ (∫ y in Ioi (0 : ℝ), F y * G y) ^ 2 := by
              nlinarith [abs_nonneg (Real.pi * ∑ j ∈ Finset.Ici k, a j)]
          _ ≤ (∫ y in Ioi (0 : ℝ), F y ^ 2) * (∫ y in Ioi (0 : ℝ), G y ^ 2) := hcs.2
      have hF2_eq : ∫ y in Ioi (0 : ℝ), F y ^ 2 =
          2 * w * ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
        have hfbm := fbmCov_harmonic_linearCombination hH0 hH1 t a
        change 2 * w * ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) =
            ∫ y in Ioi (0 : ℝ), ‖lndHarmonicSum t a y‖ ^ 2 * y ^ (-(1 + 2 * H)) at hfbm
        rw [hfbm]
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        dsimp [F]
        rw [mul_pow, ← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy.le]
        congr 2; ring
      have hG2_eq : ∫ y in Ioi (0 : ℝ), G y ^ 2 = (s₁ - s₀) ^ (-(2 * H)) * M := by
        rw [← integral_norm_lndKernelFT_sq_mul_rpow hs]
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        dsimp [G]
        rw [mul_pow, ← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy.le]
        congr 2; ring
      have hvar_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
        have hF_nonneg : 0 ≤ ∫ y in Ioi (0 : ℝ), F y ^ 2 :=
          setIntegral_nonneg measurableSet_Ioi fun y _ ↦ sq_nonneg (F y)
        rw [hF2_eq] at hF_nonneg
        exact nonneg_of_mul_nonneg_right hF_nonneg (by positivity)
      have hΔ_pos : 0 < s₁ - s₀ := sub_pos.mpr hs
      have hcomb : (Real.pi * ∑ j ∈ Finset.Ici k, a j) ^ 2 ≤
          (2 * w * ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j)) *
            ((s₁ - s₀) ^ (-(2 * H)) * M') := by
        calc (Real.pi * ∑ j ∈ Finset.Ici k, a j) ^ 2
            ≤ (∫ y in Ioi (0 : ℝ), F y ^ 2) * (∫ y in Ioi (0 : ℝ), G y ^ 2) := hsq_re
          _ = (2 * w * ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j)) *
                ((s₁ - s₀) ^ (-(2 * H)) * M) := by rw [hF2_eq, hG2_eq]
          _ ≤ (2 * w * ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j)) *
                ((s₁ - s₀) ^ (-(2 * H)) * M') :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by dsimp [M']; linarith)
                  (Real.rpow_nonneg hΔ_pos.le _))
                (mul_nonneg (by positivity) hvar_nonneg)
      have hmul_pow : (Real.pi * ∑ j ∈ Finset.Ici k, a j) ^ 2 * (s₁ - s₀) ^ (2 * H) ≤
          (2 * w * M') * ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
        have hcalc := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hΔ_pos.le (2 * H))
        have hcancel : (s₁ - s₀) ^ (-(2 * H)) * (s₁ - s₀) ^ (2 * H) = 1 := by
          rw [← Real.rpow_add hΔ_pos, neg_add_cancel, Real.rpow_zero]
        calc (Real.pi * ∑ j ∈ Finset.Ici k, a j) ^ 2 * (s₁ - s₀) ^ (2 * H)
            ≤ (2 * w * ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j)) *
                ((s₁ - s₀) ^ (-(2 * H)) * M') * (s₁ - s₀) ^ (2 * H) := hcalc
          _ = (2 * w * M' * (∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j))) *
                ((s₁ - s₀) ^ (-(2 * H)) * (s₁ - s₀) ^ (2 * H)) := by ring
          _ = (2 * w * M') * ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
              rw [hcancel, mul_one]
      have hC₀_bound : C₀ * ((∑ j ∈ Finset.Ici k, a j) ^ 2 * (s₁ - s₀) ^ (2 * H)) ≤
          ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
        have hdiv := div_le_div_of_nonneg_right hmul_pow (by positivity : 0 ≤ 2 * w * M')
        have heq1 : (Real.pi * ∑ j ∈ Finset.Ici k, a j) ^ 2 * (s₁ - s₀) ^ (2 * H) / (2 * w * M') =
            C₀ * ((∑ j ∈ Finset.Ici k, a j) ^ 2 * (s₁ - s₀) ^ (2 * H)) := by
          dsimp [C₀]; ring
        have heq2 : (2 * w * M') * (∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j)) /
            (2 * w * M') = ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
          field_simp [(by positivity : 2 * w * M' ≠ 0)]
        linarith [hdiv, heq1, heq2]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hΔ_pos.le _))).trans hC₀_bound
    have hsum_le : C * ∑ k : Fin n, (∑ j ∈ Finset.Ici k, a j) ^ 2 *
          ((t k : ℝ) - if hk : 0 < (k : ℕ) then
            (t ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℝ) else 0) ^ (2 * H) ≤
        (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
      rw [Finset.mul_sum]
      calc ∑ k : Fin n, C * ((∑ j ∈ Finset.Ici k, a j) ^ 2 *
              ((t k : ℝ) - if hk : 0 < (k : ℕ) then
                (t ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℝ) else 0) ^ (2 * H))
          ≤ ∑ _k : Fin n, ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv_n : (C / (n : ℝ)) * ∑ k : Fin n, (∑ j ∈ Finset.Ici k, a j) ^ 2 *
          ((t k : ℝ) - if hk : 0 < (k : ℕ) then
            (t ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℝ) else 0) ^ (2 * H) ≤
        ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j) := by
      have hdiv := div_le_div_of_nonneg_right hsum_le hn_pos.le
      rw [mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
      exact hdiv.trans_eq' (by ring)
    have hpow_le : C ^ (n - 1) ≤ C := by
      have h1 : 1 ≤ n - 1 := by omega
      calc C ^ (n - 1) ≤ C ^ 1 :=
            pow_le_pow_of_le_one (lt_min hC₀ zero_lt_one).le (min_le_right _ _) h1
        _ = C := pow_one C
    have hsum_nonneg : 0 ≤ ∑ k : Fin n, (∑ j ∈ Finset.Ici k, a j) ^ 2 *
        ((t k : ℝ) - if hk : 0 < (k : ℕ) then
          (t ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℝ) else 0) ^ (2 * H) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by
        split_ifs with hk
        · exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ht_mono.monotone
            (Fin.mk_le_mk.mpr (Nat.sub_le _ _))))
        · rw [sub_zero]; exact (t k).coe_nonneg) _)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hn_pos.le)
      hsum_nonneg).trans hdiv_n

/-- **Strong local nondeterminism of fractional Brownian motion**: for every Hurst exponent
`0 < H < 1`, there exists a constant `0 < C ≤ 1` (depending only on `H`) such that for any
fractional Brownian motion `B` with Hurst parameter `H` on `(Ω, P)`, any `n ≥ 1`, any strictly
increasing positive times `0 < t 0 < ⋯ < t (n - 1)`, and any weights `a : Fin n → ℝ`,
`(C ^ (n - 1) / n) * ∑ k, (∑ j ≥ k, a j)^2 * (t k - t (k - 1))^(2H) ≤ Var[∑ j, a j * B (t j); P]`.
-/
theorem IsFractionalBrownianMotion.exists_strongLocalNondeterminism_const
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFractionalBrownianMotion H B P) (hH0 : 0 < H) (hH1 : H < 1) :
    ∃ C > 0, C ≤ 1 ∧ ∀ {n : ℕ} (hn : 1 ≤ n) {t : Fin n → ℝ≥0},
      0 < t ⟨0, hn⟩ → StrictMono t → ∀ (a : Fin n → ℝ),
      (C ^ (n - 1) / (n : ℝ)) * ∑ k : Fin n, (∑ j ∈ Finset.Ici k, a j) ^ 2 *
        ((t k : ℝ) - if _hk : 0 < (k : ℕ) then
          (t ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℝ) else 0) ^ (2 * H) ≤
      Var[fun ω ↦ ∑ j : Fin n, a j * B (t j) ω; P] := by
  obtain ⟨C, hC0, hC1, hbound⟩ := fbmCov_strongLocalNondeterminism hH0 hH1
  exact ⟨C, hC0, hC1, fun hn t ht0 ht a ↦
    (hbound hn ht0 ht a).trans_eq (hB.variance_linearCombination_eq t a).symm⟩

end StrongLocalNondeterminism

/-! ### Sharpness witness at the boundary exponent `H = 1` -/

section SharpnessWitness

/-- **Sharpness witness at `H = 1`**: at `t = ![1, 2]` and `a = ![2, -1]`, we have
`0 < t 0`, `StrictMono t`, `∑ j ∈ Finset.Ici (1 : Fin 2), a j ≠ 0`, and yet the covariance
quadratic form `∑ i, ∑ j, a i * a j * fbmCov 1 (t i) (t j)` vanishes identically. -/
theorem not_strongLocalNondeterminism_one :
    ∃ (a : Fin 2 → ℝ) (t : Fin 2 → ℝ≥0), 0 < t 0 ∧ StrictMono t ∧
      (∑ j ∈ Finset.Ici (1 : Fin 2), a j) ≠ 0 ∧
      ∑ i : Fin 2, ∑ j : Fin 2, a i * a j * fbmCov 1 (t i) (t j) = 0 := by
  refine ⟨![2, -1], ![1, 2], by simp, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · have hici : (Finset.Ici (1 : Fin 2)) = {1} := by
      ext j; fin_cases j <;> simp
    rw [hici]
    norm_num
  · simp [Fin.sum_univ_two, fbmCov_one]

/-- **Refutation of strong local nondeterminism at `H = 1`**: the `fbmCov_strongLocalNondeterminism`
inequality fails at the boundary exponent `H = 1`. -/
theorem not_fbmCov_strongLocalNondeterminism_one :
    ¬ ∃ C > 0, C ≤ 1 ∧ ∀ {n : ℕ} (hn : 1 ≤ n) {t : Fin n → ℝ≥0},
      0 < t ⟨0, hn⟩ → StrictMono t → ∀ (a : Fin n → ℝ),
      (C ^ (n - 1) / (n : ℝ)) * ∑ k : Fin n, (∑ j ∈ Finset.Ici k, a j) ^ 2 *
        ((t k : ℝ) - if _hk : 0 < (k : ℕ) then
          (t ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℝ) else 0) ^
          (2 * (1 : ℝ)) ≤
      ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov 1 (t i) (t j) := by
  rintro ⟨C, hC0, _, hbound⟩
  obtain ⟨a, t, ht0, ht_mono, ha1, hzero⟩ := not_strongLocalNondeterminism_one
  have hineq := hbound (by omega : 1 ≤ 2) ht0 ht_mono a
  rw [hzero] at hineq
  have hterm1 : 0 < (∑ j ∈ Finset.Ici (1 : Fin 2), a j) ^ 2 *
      ((t 1 : ℝ) - if hk : 0 < ((1 : Fin 2) : ℕ) then
        (t ⟨(1 : Fin 2).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (1 : Fin 2).isLt⟩ : ℝ)
        else 0) ^ (2 * (1 : ℝ)) := by
    have hdt : (0 : ℝ) < (t 1 : ℝ) - (t 0 : ℝ) :=
      sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht_mono (by decide)))
    simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, zero_lt_one, ↓reduceDIte, Nat.sub_self,
      mul_one]
    exact mul_pos (sq_pos_of_ne_zero ha1) (Real.rpow_pos_of_pos hdt 2)
  have hterm0 : 0 ≤ (∑ j ∈ Finset.Ici (0 : Fin 2), a j) ^ 2 *
      ((t 0 : ℝ) - if hk : 0 < ((0 : Fin 2) : ℕ) then
        (t ⟨(0 : Fin 2).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (0 : Fin 2).isLt⟩ : ℝ)
        else 0) ^ (2 * (1 : ℝ)) := by
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, lt_self_iff_false, ↓reduceDIte, sub_zero,
      mul_one]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (t 0).coe_nonneg 2)
  have hsum_pos : 0 < ∑ k : Fin 2, (∑ j ∈ Finset.Ici k, a j) ^ 2 *
      ((t k : ℝ) - if hk : 0 < (k : ℕ) then
        (t ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℝ) else 0) ^ (2 *
            (1 : ℝ)) := by
    rw [Fin.sum_univ_two]
    exact add_pos_of_nonneg_of_pos hterm0 hterm1
  have hcoeff_pos : 0 < C ^ (2 - 1) / (2 : ℝ) := div_pos (pow_pos hC0 _) two_pos
  linarith [mul_pos hcoeff_pos hsum_pos]

end SharpnessWitness

end ProbabilityTheory
