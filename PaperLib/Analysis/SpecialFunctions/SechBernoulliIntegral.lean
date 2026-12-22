module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# $L^2$ Norms of Derivatives of $\mathrm{sech}^2$ and Even Bernoulli Numbers

This module establishes the Grosset–Veselov / Boyadzhiev integral identity expressing the
squared $L^2(\mathbb{R})$ norm of the $(n-1)$-th derivative of $\mathrm{sech}^2 t =
(\cosh t)^{-2}$ in terms of the $2n$-th Bernoulli number $B_{2n}$:
$$\int_{-\infty}^{\infty} \left(\frac{d^{n-1}}{dt^{n-1}} \mathrm{sech}^2 t\right)^2 dt
  = (-1)^{n-1} 2^{2n+1} B_{2n} \qquad (n \ge 1),$$
together with positivity of $(-1)^{n-1} B_{2n}$, exact absolute-value evaluation $|B_{2n}|$,
smoothness of $\mathrm{sech}^2$, and $L^2(\mathbb{R})$ integrability of every derivative
of $\mathrm{sech}^2$.

The proof follows an elementary Fourier-analytic route:
1. Introduce the logistic sigmoid $\sigma(t) = (1 + e^{-t})^{-1}$, satisfying
   $\sigma'(t) = \sigma(t)(1 - \sigma(t)) = \frac{1}{4}\mathrm{sech}^2(t/2)$, so that
   $\frac{d^{n-1}}{dt^{n-1}}\mathrm{sech}^2 t = 2^{n+1}\sigma^{(n)}(2t)$.
2. Deduce the partial-fraction expansion
   $\frac{\pi w}{\sinh(\pi w)} = 1 - 2 w^2 \sum_{m=1}^{\infty} \frac{(-1)^{m-1}}{m^2 + w^2}$
   for $w \ne 0$ by evaluating Euler's cotangent series (`cot_series_rep`) at $i w$ and
   $i w / 2$.
3. Evaluate the Fourier transform $\mathcal{F}(\sigma')(\xi) = \frac{2\pi^2\xi}{\sinh(2\pi^2\xi)}$
   for $\xi \ne 0$ (and $1$ at $\xi = 0$) via integration by parts and term-by-term integration
   of the alternating geometric expansion of $1 - \sigma(t)$ on $(0, \infty)$.
4. Apply `Real.fourier_iteratedDeriv` and Plancherel's theorem on $L^1(\mathbb{R}) \cap
   L^2(\mathbb{R})$ to reduce $\int_{\mathbb{R}} (\sigma^{(n)}(t))^2\,dt$ to
   $\pi^{-2n} \int_0^\infty y^{2n} \sinh^{-2} y\,dy$, expand
   $\sinh^{-2} y = 4\sum_{m=1}^\infty m e^{-2my}$, evaluate the Gamma integrals, and conclude via
   Euler's zeta formula (`hasSum_zeta_nat`).

## References

* M.-P. Grosset and A. P. Veselov (2005), *Bernoulli numbers and solitons*,
  J. Nonlinear Math. Phys. 12, 469–474.
* K. N. Boyadzhiev (2007), *A note on Bernoulli polynomials and solitons*,
  J. Nonlinear Math. Phys. 14, 174–178.
* Grzegorz Rządkowski, *Normalized logistic wavelets: Applications to COVID-19 data in Italy*,
  arXiv:2305.05620 (2023) (source licensed under CC BY 4.0).

## Main declarations

* `Real.neg_one_pow_mul_bernoulli_even_pos`: strict positivity $(-1)^{n-1} B_{2n} > 0$ for
  $n \ge 1$.
* `Real.abs_bernoulli_even_eq`: exact identity $|B_{2n}| = (-1)^{n-1} B_{2n}$ for $n \ge 1$.
* `Real.contDiff_inv_cosh_sq`: smoothness `ContDiff ℝ m (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2)`.
* `Real.integrable_sq_iteratedDeriv_inv_cosh_sq`: $L^2(\mathbb{R})$ integrability of
  `iteratedDeriv n (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2)` for every $n \in \mathbb{N}$.
* `Real.integral_sq_iteratedDeriv_inv_cosh_sq`: Grosset–Veselov $L^2$ norm identity equating
  `∫ t : ℝ, (iteratedDeriv (n - 1) (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) t) ^ 2` to
  `(-1) ^ (n - 1) * 2 ^ (2 * n + 1) * bernoulli (2 * n)` for $n \ge 1$.
* `Real.integral_inv_cosh_pow_four`, `Real.integral_sq_deriv_inv_cosh_sq`: concrete evaluations
  $\int_{\mathbb{R}} \cosh^{-4} t\,dt = 4/3$ and
  $\int_{\mathbb{R}} (\frac{d}{dt}\cosh^{-2} t)^2\,dt = 16/15$.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Nat Real Topology

namespace Real

/-! ### Part 1: Sign and absolute value of even Bernoulli numbers -/

private lemma neg_one_pow_add_one_eq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ (n - 1) := by
  have h : n + 1 = (n - 1) + 2 := by omega
  rw [h, pow_add]
  norm_num

/-- For every integer $n \ge 1$, the alternating even Bernoulli number $(-1)^{n-1} B_{2n}$ is
strictly positive. -/
theorem neg_one_pow_mul_bernoulli_even_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ) := by
  have hzeta := hasSum_zeta_nat (k := n) (by omega)
  have hsum_pos : 0 < ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * n) := by
    have h1 : (0 : ℝ) < (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 * n) := by norm_num
    refine h1.trans_le (hzeta.summable.le_tsum 1 fun m _ ↦ ?_)
    positivity
  rw [hzeta.tsum_eq, neg_one_pow_add_one_eq_sub_one hn] at hsum_pos
  have hfac : (0 : ℝ) < ((2 * n)! : ℝ) := by positivity
  have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 1) := by positivity
  have hpi : (0 : ℝ) < Real.pi ^ (2 * n) := by positivity
  have hnum : 0 < ((-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ)) *
      ((2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n)) := by
    have hprod := mul_pos hsum_pos hfac
    rw [div_mul_cancel₀ _ hfac.ne'] at hprod
    convert hprod using 1
    ring
  exact pos_of_mul_pos_left hnum (mul_pos hpow2 hpi).le

/-- For every integer $n \ge 1$, the absolute value of the $2n$-th Bernoulli number equals
$(-1)^{n-1} B_{2n}$. -/
theorem abs_bernoulli_even_eq {n : ℕ} (hn : 1 ≤ n) :
    |(bernoulli (2 * n) : ℝ)| = (-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ) := by
  have hpos := neg_one_pow_mul_bernoulli_even_pos hn
  have hsq : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hfac : (bernoulli (2 * n) : ℝ) =
      (-1 : ℝ) ^ (n - 1) * ((-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ)) := by
    rw [← mul_assoc, hsq, one_mul]
  calc |(bernoulli (2 * n) : ℝ)|
      = |(-1 : ℝ) ^ (n - 1) * ((-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ))| := by
        rw [← hfac]
    _ = |(-1 : ℝ) ^ (n - 1)| * |(-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ)| := abs_mul _ _
    _ = 1 * ((-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ)) := by
        rw [abs_neg_one_pow, abs_of_pos hpos]
    _ = (-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ) := one_mul _

/-! ### Part 2: Smoothness, logistic sigmoid, and exponential decay of derivatives -/

/-- The hyperbolic secant squared $t \mapsto (\cosh t)^{-2}$ is smooth of arbitrary order
$m \in \mathbb{N} \cup \{\infty, \omega\}$. -/
theorem contDiff_inv_cosh_sq {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2) := by
  have hne : ∀ t : ℝ, Real.cosh t ≠ 0 := fun t ↦ (Real.cosh_pos t).ne'
  exact (Real.contDiff_cosh.inv hne).pow 2

private noncomputable def logistic (t : ℝ) : ℝ :=
  (1 + Real.exp (-t))⁻¹

private lemma one_add_exp_neg_pos (t : ℝ) : 0 < 1 + Real.exp (-t) := by
  positivity

private lemma logistic_pos (t : ℝ) : 0 < logistic t :=
  inv_pos.mpr (one_add_exp_neg_pos t)

private lemma logistic_lt_one (t : ℝ) : logistic t < 1 := by
  rw [logistic, inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-t)]

private lemma logistic_mem_Icc (t : ℝ) : logistic t ∈ Icc (0 : ℝ) 1 :=
  ⟨(logistic_pos t).le, (logistic_lt_one t).le⟩

private lemma one_sub_logistic (t : ℝ) : 1 - logistic t = Real.exp (-t) * logistic t := by
  have hne : 1 + Real.exp (-t) ≠ 0 := (one_add_exp_neg_pos t).ne'
  rw [logistic]
  field_simp [hne]
  ring

private lemma logistic_neg (t : ℝ) : logistic (-t) = 1 - logistic t := by
  rw [one_sub_logistic, logistic, logistic, neg_neg]
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : 1 + Real.exp t ≠ 0 := by positivity
  have h2 : 1 + Real.exp (-t) ≠ 0 := (one_add_exp_neg_pos t).ne'
  field_simp [h1, h2]
  linarith

private lemma hasDerivAt_logistic (t : ℝ) :
    HasDerivAt logistic (logistic t * (1 - logistic t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_add (1 : ℝ)
  have h2 := h1.inv (one_add_exp_neg_pos t).ne'
  refine h2.congr_deriv ?_
  have hne : 1 + Real.exp (-t) ≠ 0 := (one_add_exp_neg_pos t).ne'
  rw [one_sub_logistic, logistic]
  field_simp [hne]

private lemma deriv_logistic_eq : deriv logistic = fun t ↦ logistic t * (1 - logistic t) := by
  ext t
  exact (hasDerivAt_logistic t).deriv

private lemma deriv_logistic_even (t : ℝ) : deriv logistic (-t) = deriv logistic t := by
  simp only [deriv_logistic_eq, logistic_neg, sub_sub_cancel, mul_comm]

private lemma contDiff_logistic {m : WithTop ℕ∞} : ContDiff ℝ m logistic :=
  ((contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv
    fun t ↦ (one_add_exp_neg_pos t).ne')

private lemma contDiff_deriv_logistic {m : WithTop ℕ∞} : ContDiff ℝ m (deriv logistic) := by
  rw [deriv_logistic_eq]
  exact contDiff_logistic.mul (contDiff_const.sub contDiff_logistic)

private lemma deriv_logistic_eq_quarter_inv_cosh_sq (t : ℝ) :
    deriv logistic t = (1 / 4) * (Real.cosh (t / 2))⁻¹ ^ 2 := by
  simp only [deriv_logistic_eq]
  rw [one_sub_logistic, logistic, Real.cosh_eq]
  have hexp1 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp2 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp3 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hc : (Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 ≠ 0 := by positivity
  have hd : 1 + Real.exp (-t) ≠ 0 := (one_add_exp_neg_pos t).ne'
  field_simp [hc, hd]
  have h3 : Real.exp (-t) * Real.exp (-(t / 2)) * Real.exp (-(t / 2)) =
      Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-t) * 4 * (Real.exp (t / 2) + Real.exp (-(t / 2))) ^ 2
        = 4 * (Real.exp (-t) * (Real.exp (t / 2) * Real.exp (t / 2) +
            2 * (Real.exp (t / 2) * Real.exp (-(t / 2))) +
            Real.exp (-(t / 2)) * Real.exp (-(t / 2)))) := by ring
    _ = 4 * (Real.exp (-t) * Real.exp t + 2 * Real.exp (-t) +
          Real.exp (-t) * Real.exp (-(t / 2)) * Real.exp (-(t / 2))) := by
        rw [hexp2, hexp1]; ring
    _ = 4 * (1 + 2 * Real.exp (-t) + Real.exp (-t) * Real.exp (-t)) := by
        rw [mul_comm (Real.exp (-t)) (Real.exp t), hexp3, h3]
    _ = (1 + Real.exp (-t)) ^ 2 * 2 ^ 2 := by ring

private lemma inv_cosh_sq_eq_four_mul_deriv_logistic (t : ℝ) :
    (Real.cosh t)⁻¹ ^ 2 = 4 * deriv logistic (2 * t) := by
  have h := deriv_logistic_eq_quarter_inv_cosh_sq (2 * t)
  rw [show 2 * t / 2 = t by ring] at h
  linarith

private lemma iteratedDeriv_inv_cosh_sq_eq (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) t =
      (2 : ℝ) ^ (k + 2) * iteratedDeriv (k + 1) logistic (2 * t) := by
  have hfun : (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) = fun u : ℝ ↦ 4 * deriv logistic (2 * u) := by
    ext u
    exact inv_cosh_sq_eq_four_mul_deriv_logistic u
  rw [hfun, iteratedDeriv_const_mul_field]
  have hd_cd : ContDiff ℝ k (deriv logistic) := contDiff_deriv_logistic
  rw [iteratedDeriv_comp_const_mul hd_cd (2 : ℝ)]
  simp only [iteratedDeriv_succ']
  rw [show (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ k * 4 by rw [pow_add]; norm_num]
  ring

private noncomputable def logisticPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 =>
      (1 - 2 * Polynomial.X) * logisticPoly k +
        Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (logisticPoly k)

private lemma iteratedDeriv_succ_logistic_eq (k : ℕ) (t : ℝ) :
    iteratedDeriv (k + 1) logistic t =
      logistic t * (1 - logistic t) * (logisticPoly k).eval (logistic t) := by
  induction k generalizing t with
  | zero =>
    rw [iteratedDeriv_one, deriv_logistic_eq, logisticPoly, Polynomial.eval_one, mul_one]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (k + 1) logistic =
        fun u ↦ logistic u * (1 - logistic u) * (logisticPoly k).eval (logistic u) := by
      ext u; exact ih u
    rw [hfun]
    have h1 : HasDerivAt (fun u ↦ logistic u * (1 - logistic u))
        (logistic t * (1 - logistic t) * (1 - 2 * logistic t)) t := by
      have hd := hasDerivAt_logistic t
      have hsub : HasDerivAt (fun u ↦ 1 - logistic u) (-(logistic t * (1 - logistic t))) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub hd).congr_deriv (by ring)
      convert hd.mul hsub using 1
      ring
    have h2 : HasDerivAt (fun u ↦ (logisticPoly k).eval (logistic u))
        ((logisticPoly k).derivative.eval (logistic t) * (logistic t * (1 - logistic t))) t :=
      ((logisticPoly k).hasDerivAt (logistic t)).comp t (hasDerivAt_logistic t)
    have hprod : HasDerivAt
        (fun u ↦ logistic u * (1 - logistic u) * (logisticPoly k).eval (logistic u))
        ((logistic t * (1 - logistic t) * (1 - 2 * logistic t)) *
            (logisticPoly k).eval (logistic t) +
          (logistic t * (1 - logistic t)) *
            ((logisticPoly k).derivative.eval (logistic t) * (logistic t * (1 - logistic t)))) t :=
      h1.mul h2
    rw [hprod.deriv, logisticPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

private lemma logistic_mul_one_sub_le_exp_neg_abs (t : ℝ) :
    logistic t * (1 - logistic t) ≤ Real.exp (-|t|) := by
  rw [one_sub_logistic, logistic]
  have hsq_pos : 0 < (1 + Real.exp (-t)) ^ 2 := by positivity
  have heq : (1 + Real.exp (-t))⁻¹ * (Real.exp (-t) * (1 + Real.exp (-t))⁻¹) =
      Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 := by
    rw [div_eq_mul_inv, sq, mul_inv]; ring
  rw [heq, div_le_iff₀ hsq_pos]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hge1 : 1 ≤ (1 + Real.exp (-t)) ^ 2 := by nlinarith [Real.exp_pos (-t)]
    nlinarith [Real.exp_pos (-t)]
  · rw [abs_of_nonpos ht, neg_neg]
    have hge : Real.exp (-t) ≤ 1 + Real.exp (-t) := by linarith
    have hsq : Real.exp (-2 * t) ≤ (1 + Real.exp (-t)) ^ 2 := by
      have hprod : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (-t)]
    have hmul : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos t]

private lemma exists_bound_iteratedDeriv_succ_logistic (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedDeriv (k + 1) logistic t‖ ≤ C * Real.exp (-|t|) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (logisticPoly k).continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  have hpos : 0 ≤ logistic t * (1 - logistic t) :=
    (mul_pos (logistic_pos t) (sub_pos.mpr (logistic_lt_one t))).le
  rw [iteratedDeriv_succ_logistic_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
  have h1 := (hM (logistic t) (logistic_mem_Icc t)).trans (le_max_left M 0)
  rw [Real.norm_eq_abs] at h1
  exact (mul_le_mul (logistic_mul_one_sub_le_exp_neg_abs t) h1 (abs_nonneg _)
    (Real.exp_pos _).le).trans_eq (mul_comm _ _)

private lemma integrableOn_singleton_zero {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    IntegrableOn f {0} :=
  integrableOn_singleton (x := 0) (μ := volume)
    (hx := by rw [measure_singleton]; exact ENNReal.zero_lt_top)
    (hfx := eNorm_ne_top)

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ Real.exp (-c * |t|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi 0) |>.mpr hpos
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    rw [hpre] at hneg
    rw [← Iio_union_right, integrableOn_union]
    refine ⟨hneg.congr_fun (fun t ht ↦ ?_) measurableSet_Iio,
      integrableOn_singleton_zero _⟩
    simp only [Function.comp_apply, abs_of_neg ht, mul_neg]
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun t ht ↦ by dsimp only; rw [abs_of_pos ht]) measurableSet_Ioi

private lemma integrable_iteratedDeriv_succ_logistic (k : ℕ) :
    Integrable (iteratedDeriv (k + 1) logistic) := by
  obtain ⟨C, _, hC⟩ := exists_bound_iteratedDeriv_succ_logistic k
  refine ((integrable_exp_neg_mul_abs zero_lt_one).const_mul C).mono'
    ((contDiff_logistic (m := ⊤)).continuous_iteratedDeriv (k + 1) le_top).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by simpa using hC t)

private lemma memLp_two_iteratedDeriv_succ_logistic (k : ℕ) :
    MemLp (iteratedDeriv (k + 1) logistic) 2 := by
  obtain ⟨C, _, hC⟩ := exists_bound_iteratedDeriv_succ_logistic k
  rw [memLp_two_iff_integrable_sq
    ((contDiff_logistic (m := ⊤)).continuous_iteratedDeriv (k + 1) le_top).aestronglyMeasurable]
  refine ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 2)).const_mul (C ^ 2)).mono'
    (((contDiff_logistic (m := ⊤)).continuous_iteratedDeriv (k + 1)
      le_top).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have h1 := hC t
  rw [Real.norm_eq_abs] at h1
  rw [Real.norm_eq_abs, abs_pow]
  calc
    |iteratedDeriv (k + 1) logistic t| ^ 2
        ≤ (C * Real.exp (-|t|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = C ^ 2 * Real.exp (-2 * |t|) := by
        rw [mul_pow, ← exp_natCast_mul]; congr 2; ring

/-- Every derivative `iteratedDeriv n (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2)` is square-integrable on
$\mathbb{R}$. -/
theorem integrable_sq_iteratedDeriv_inv_cosh_sq (n : ℕ) :
    Integrable (fun t : ℝ ↦ (iteratedDeriv n (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) t) ^ 2) := by
  have h2 := (memLp_two_iff_integrable_sq
    ((contDiff_logistic (m := ⊤)).continuous_iteratedDeriv (n + 1) le_top).aestronglyMeasurable).mp
    (memLp_two_iteratedDeriv_succ_logistic n)
  have hcomp : Integrable (fun t : ℝ ↦ (iteratedDeriv (n + 1) logistic (2 * t)) ^ 2) :=
    (integrable_comp_mul_left_iff
      (g := fun t : ℝ ↦ (iteratedDeriv (n + 1) logistic t) ^ 2) two_ne_zero).mpr h2
  have hmul : Integrable (fun t : ℝ ↦
      ((2 : ℝ) ^ (n + 2)) ^ 2 * (iteratedDeriv (n + 1) logistic (2 * t)) ^ 2) :=
    hcomp.const_mul (((2 : ℝ) ^ (n + 2)) ^ 2)
  refine hmul.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [iteratedDeriv_inv_cosh_sq_eq, mul_pow]

/-! ### Part 3: Partial-fraction series for $\pi w / \sinh(\pi w)$ -/

private lemma mul_I_mem_integerComplement {w : ℝ} (hw : w ≠ 0) :
    ((w : ℂ) * Complex.I) ∈ Complex.integerComplement := by
  rintro ⟨n, hn⟩
  have him := congrArg Complex.im hn
  simp at him
  exact hw him.symm

private lemma cot_pi_mul_I (y : ℝ) :
    Complex.cot (Real.pi * ((y : ℂ) * Complex.I)) =
      -((Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y) : ℝ) : ℂ) * Complex.I := by
  rw [show (Real.pi : ℂ) * ((y : ℂ) * Complex.I) = ((Real.pi * y : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.cot, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  rw [Complex.I_sq, Complex.ofReal_div]
  ring

private lemma summable_inv_nat_succ_sq_add (w : ℝ) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 + w ^ 2)) := by
  have hzeta : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have hz := (hasSum_zeta_nat (k := 1) one_ne_zero).summable
    rw [← summable_nat_add_iff 1] at hz
    simpa [mul_one] using hz
  refine hzeta.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
  gcongr
  linarith [sq_nonneg w]

private lemma pi_mul_coth_series {w : ℝ} (hw : w ≠ 0) :
    Real.pi * w * (Real.cosh (Real.pi * w) / Real.sinh (Real.pi * w)) =
      1 + 2 * w ^ 2 * ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 + w ^ 2) := by
  have hcot := cot_series_rep (mul_I_mem_integerComplement hw)
  rw [cot_pi_mul_I] at hcot
  have hterm : ∀ m : ℕ+,
      (1 / (((w : ℂ) * Complex.I) - (m : ℂ)) + 1 / (((w : ℂ) * Complex.I) + (m : ℂ))) =
        -((2 * w / (((m : ℕ) : ℝ) ^ 2 + w ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.mpr m.pos
    have hden1 : ((w : ℂ) * Complex.I) - (m : ℂ) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, Complex.natCast_im, sub_zero] at him
      exact hw him
    have hden2 : ((w : ℂ) * Complex.I) + (m : ℂ) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, Complex.natCast_im] at him
      exact hw him
    have hden3 : (((m : ℕ) : ℝ) ^ 2 + w ^ 2 : ℝ) ≠ 0 := by positivity
    rw [one_div_add_one_div hden1 hden2]
    have hprod : (((w : ℂ) * Complex.I) - (m : ℂ)) * (((w : ℂ) * Complex.I) + (m : ℂ)) =
        -((((m : ℕ) : ℝ) ^ 2 + w ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [show ((w : ℂ) * Complex.I - (m : ℂ)) * ((w : ℂ) * Complex.I + (m : ℂ)) =
        (w : ℂ) ^ 2 * Complex.I ^ 2 - (m : ℂ) ^ 2 by ring, Complex.I_sq]
      ring
    rw [hprod]
    push_cast
    field_simp [hden3]
    ring
  simp only [hterm] at hcot
  have hsum_real : Summable (fun m : ℕ+ ↦ 2 * w / (((m : ℕ) : ℝ) ^ 2 + w ^ 2)) := by
    rw [summable_pnat_iff_summable_succ (f := fun k : ℕ ↦ 2 * w / ((k : ℝ) ^ 2 + w ^ 2))]
    refine ((summable_inv_nat_succ_sq_add w).mul_left (2 * w)).congr fun k ↦ ?_
    push_cast
    ring
  have hsum_cplx : Summable (fun m : ℕ+ ↦
      -((2 * w / (((m : ℕ) : ℝ) ^ 2 + w ^ 2) : ℝ) : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.summable hsum_real).neg.mul_right Complex.I)
  have him := congrArg Complex.im hcot
  simp only [Complex.add_im] at him
  rw [Complex.im_tsum hsum_cplx] at him
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, neg_zero, add_zero, tsum_neg] at him
  have h1div : (1 / ((w : ℂ) * Complex.I)).im = -w⁻¹ := by
    rw [Complex.div_im]
    simp [Complex.normSq_apply]
  rw [h1div] at him
  have hshift : ∑' m : ℕ+, 2 * w / (((m : ℕ) : ℝ) ^ 2 + w ^ 2) =
      2 * w * ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 + w ^ 2) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ 2 * w / ((k : ℝ) ^ 2 + w ^ 2)), ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    push_cast
    ring
  rw [hshift] at him
  have hmul := congrArg (fun x : ℝ ↦ -w * x) him
  rw [show -w * (Real.pi * -(Real.cosh (Real.pi * w) / Real.sinh (Real.pi * w)) +
      0 * (-((Real.cosh (Real.pi * w) / Real.sinh (Real.pi * w) : ℝ) : ℂ) * Complex.I).re) =
    Real.pi * w * (Real.cosh (Real.pi * w) / Real.sinh (Real.pi * w)) by ring] at hmul
  rw [hmul]
  field_simp [hw]
  ring

private lemma pi_mul_div_sinh_eq_series {w : ℝ} (hw : w ≠ 0) :
    Real.pi * w / Real.sinh (Real.pi * w) =
      1 - 2 * w ^ 2 * ∑' k : ℕ, (-1 : ℝ) ^ k / (((k + 1 : ℕ) : ℝ) ^ 2 + w ^ 2) := by
  have h1 := pi_mul_coth_series hw
  have h2 := pi_mul_coth_series (div_ne_zero hw two_ne_zero)
  have htrig : 2 * (Real.pi * (w / 2) *
      (Real.cosh (Real.pi * (w / 2)) / Real.sinh (Real.pi * (w / 2)))) -
      Real.pi * w * (Real.cosh (Real.pi * w) / Real.sinh (Real.pi * w)) =
      Real.pi * w / Real.sinh (Real.pi * w) := by
    have hs_ne : Real.sinh (Real.pi * (w / 2)) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero (div_ne_zero hw two_ne_zero))
    have hc_ne : Real.cosh (Real.pi * (w / 2)) ≠ 0 :=
      (Real.cosh_pos _).ne'
    have hs2 : Real.sinh (Real.pi * w) =
        2 * Real.sinh (Real.pi * (w / 2)) * Real.cosh (Real.pi * (w / 2)) := by
      have := Real.sinh_two_mul (Real.pi * (w / 2))
      rwa [show 2 * (Real.pi * (w / 2)) = Real.pi * w by ring] at this
    have hc2 : Real.cosh (Real.pi * w) =
        2 * Real.cosh (Real.pi * (w / 2)) ^ 2 - 1 := by
      have hct := Real.cosh_two_mul (Real.pi * (w / 2))
      rw [show 2 * (Real.pi * (w / 2)) = Real.pi * w by ring] at hct
      have hid := Real.cosh_sq_sub_sinh_sq (Real.pi * (w / 2))
      linarith
    rw [hs2, hc2]
    field_simp [hs_ne, hc_ne]
    ring
  rw [← htrig, h1, h2]
  set a : ℕ → ℝ := fun k ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 + w ^ 2)
  have ha_sum : Summable a := summable_inv_nat_succ_sq_add w
  have ha_even : Summable (fun j : ℕ ↦ a (2 * j)) :=
    ha_sum.comp_injective fun _ _ h ↦ by omega
  have ha_odd : Summable (fun j : ℕ ↦ a (2 * j + 1)) :=
    ha_sum.comp_injective fun _ _ h ↦ by omega
  have hhalf_eq : ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 + (w / 2) ^ 2) =
      4 * ∑' j : ℕ, a (2 * j + 1) := by
    rw [← tsum_mul_left]
    congr 1
    ext j
    simp only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hd1 : ((j : ℝ) + 1) ^ 2 + (w / 2) ^ 2 ≠ 0 := by positivity
    have hd2 : (2 * (j : ℝ) + 1 + 1) ^ 2 + w ^ 2 ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  have hsplit : ∑' k : ℕ, a k = (∑' j : ℕ, a (2 * j)) + (∑' j : ℕ, a (2 * j + 1)) :=
    (tsum_even_add_odd ha_even ha_odd).symm
  have halt_sum : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) :=
    ha_sum.norm.of_norm_bounded fun k ↦ by simp [a]
  have halt_even : Summable (fun j : ℕ ↦ (-1 : ℝ) ^ (2 * j) * a (2 * j)) :=
    halt_sum.comp_injective fun _ _ h ↦ by omega
  have halt_odd : Summable (fun j : ℕ ↦ (-1 : ℝ) ^ (2 * j + 1) * a (2 * j + 1)) :=
    halt_sum.comp_injective fun _ _ h ↦ by omega
  have h_even_eq : (∑' j : ℕ, (-1 : ℝ) ^ (2 * j) * a (2 * j)) = ∑' j : ℕ, a (2 * j) :=
    tsum_congr fun j ↦ by simp [pow_mul]
  have h_odd_eq : (∑' j : ℕ, (-1 : ℝ) ^ (2 * j + 1) * a (2 * j + 1)) =
      -(∑' j : ℕ, a (2 * j + 1)) := by
    rw [← tsum_neg]
    exact tsum_congr fun j ↦ by simp [pow_add, pow_mul]
  have halt_split : ∑' k : ℕ, (-1 : ℝ) ^ k * a k =
      (∑' j : ℕ, a (2 * j)) - (∑' j : ℕ, a (2 * j + 1)) := by
    rw [← tsum_even_add_odd halt_even halt_odd, h_even_eq, h_odd_eq, sub_eq_add_neg]
  have halt_div : (∑' k : ℕ, (-1 : ℝ) ^ k / (((k + 1 : ℕ) : ℝ) ^ 2 + w ^ 2)) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * a k :=
    tsum_congr fun k ↦ by simp [a, div_eq_mul_inv]
  rw [halt_div, hhalf_eq, hsplit, halt_split]
  ring

/-! ### Part 4: Fourier transform of $\sigma'$ -/

private lemma integral_Ioi_deriv_logistic :
    ∫ t in Ioi (0 : ℝ), deriv logistic t = 1 / 2 := by
  have hd_int : Integrable (deriv logistic) :=
    (integrable_iteratedDeriv_succ_logistic 0).congr
      (Filter.Eventually.of_forall fun t ↦ congrFun iteratedDeriv_one t)
  have htend : Tendsto logistic atTop (𝓝 1) := by
    have ht : Tendsto (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_add 1).inv₀ (by norm_num)
    rw [add_zero, inv_one] at ht
    exact ht
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ by rw [deriv_logistic_eq]; exact hasDerivAt_logistic t)
      hd_int.integrableOn htend,
    logistic, neg_zero, Real.exp_zero]
  norm_num

private lemma fourier_deriv_logistic_zero :
    𝓕 (fun t : ℝ ↦ ((deriv logistic t : ℝ) : ℂ)) 0 = 1 := by
  have hd_int : Integrable (deriv logistic) :=
    (integrable_iteratedDeriv_succ_logistic 0).congr
      (Filter.Eventually.of_forall fun t ↦ congrFun iteratedDeriv_one t)
  rw [Real.fourier_eq]
  have h0 : (fun v : ℝ ↦ 𝐞 (-inner ℝ v (0 : ℝ)) • ((deriv logistic v : ℝ) : ℂ)) =
      fun v : ℝ ↦ ((deriv logistic v : ℝ) : ℂ) := by
    ext v
    rw [inner_zero_right, neg_zero, Circle.smul_def, Real.fourierChar_apply]
    simp
  rw [h0, integral_complex_ofReal,
    ← intervalIntegral.integral_Iic_add_Ioi hd_int.integrableOn hd_int.integrableOn,
    integral_Ioi_deriv_logistic]
  have hneg : ∫ t in Iic (0 : ℝ), deriv logistic t = ∫ t in Ioi (0 : ℝ), deriv logistic t := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (deriv logistic) (Ioi (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    rw [hpre] at hmp
    rw [← Iio_union_right (a := (0 : ℝ)),
      setIntegral_union (by simp) (measurableSet_singleton (0 : ℝ))
        hd_int.integrableOn (integrableOn_singleton_zero _),
      integral_singleton]
    simp only [Measure.real, measure_singleton, ENNReal.toReal_zero, zero_smul, add_zero]
    rw [← hmp]
    refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
    exact (deriv_logistic_even t).symm
  rw [hneg, integral_Ioi_deriv_logistic]
  norm_num

private lemma integrableOn_Ioi_one_sub_logistic :
    IntegrableOn (fun t : ℝ ↦ 1 - logistic t) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mono'
    (continuous_const.sub (contDiff_logistic (m := ⊤)).continuous).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (logistic_lt_one t).le), one_sub_logistic, logistic,
    neg_one_mul]
  have hge1 : 1 ≤ 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  exact mul_le_of_le_one_right (Real.exp_pos (-t)).le (inv_le_one_of_one_le₀ hge1)

private lemma integral_Ioi_deriv_logistic_mul_exp (β : ℝ) :
    ∫ t in Ioi (0 : ℝ),
        ((deriv logistic t : ℝ) : ℂ) * Complex.exp (-((β * t : ℝ) : ℂ) * Complex.I) =
      1 / 2 - (Complex.I * β) *
        ∫ t in Ioi (0 : ℝ), ((1 - logistic t : ℝ) : ℂ) *
          Complex.exp (-((β * t : ℝ) : ℂ) * Complex.I) := by
  let g : ℝ → ℂ := fun t ↦
    -((1 - logistic t : ℝ) : ℂ) * Complex.exp (-((β * t : ℝ) : ℂ) * Complex.I)
  let g' : ℝ → ℂ := fun t ↦
    ((deriv logistic t : ℝ) : ℂ) * Complex.exp (-((β * t : ℝ) : ℂ) * Complex.I) +
      (Complex.I * β) * (((1 - logistic t : ℝ) : ℂ) *
        Complex.exp (-((β * t : ℝ) : ℂ) * Complex.I))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ -((1 - logistic u : ℝ) : ℂ))
        ((deriv logistic t : ℝ) : ℂ) t := by
      have hd : HasDerivAt (fun u : ℝ ↦ -(1 - logistic u)) (deriv logistic t) t := by
        rw [deriv_logistic_eq]
        exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_logistic t)).neg.congr_deriv (by ring)
      simpa using hd.ofReal_comp
    have h2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-((β * u : ℝ) : ℂ) * Complex.I))
        (Complex.exp (-((β * t : ℝ) : ℂ) * Complex.I) * (-(β : ℂ) * Complex.I)) t := by
      have hl : HasDerivAt (fun u : ℝ ↦ -((β * u : ℝ) : ℂ) * Complex.I)
          (-(β : ℂ) * Complex.I) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ β * u) β t := by
          simpa using (hasDerivAt_id t).const_mul β
        simpa using (hlin.ofReal_comp.neg).mul_const Complex.I
      exact (Complex.hasDerivAt_exp _).comp t hl
    convert h1.mul h2 using 1
    dsimp only [g']
    ring
  have hint1 : IntegrableOn (fun t : ℝ ↦
      ((deriv logistic t : ℝ) : ℂ) * Complex.exp (-((β * t : ℝ) : ℂ) * Complex.I)) (Ioi 0) := by
    have hd_int : IntegrableOn (deriv logistic) (Ioi 0) :=
      ((integrable_iteratedDeriv_succ_logistic 0).congr
        (Filter.Eventually.of_forall fun t ↦ congrFun iteratedDeriv_one t)).integrableOn
    refine hd_int.mono'
      (((Complex.continuous_ofReal.comp ((contDiff_logistic (m := ⊤)).continuous_deriv le_top)).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    have hd_nonneg : 0 ≤ deriv logistic t := by
      rw [deriv_logistic_eq]
      exact (mul_pos (logistic_pos t) (sub_pos.mpr (logistic_lt_one t))).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_nonneg,
      show -((β * t : ℝ) : ℂ) * Complex.I = (((-(β * t) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint2 : IntegrableOn (fun t : ℝ ↦
      ((1 - logistic t : ℝ) : ℂ) * Complex.exp (-((β * t : ℝ) : ℂ) * Complex.I)) (Ioi 0) := by
    refine integrableOn_Ioi_one_sub_logistic.mono'
      (((Complex.continuous_ofReal.comp
        (continuous_const.sub (contDiff_logistic (m := ⊤)).continuous)).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (logistic_lt_one t).le),
      show -((β * t : ℝ) : ℂ) * Complex.I = (((-(β * t) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have htend : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ t : ℝ, ‖g t‖ = 1 - logistic t := fun t ↦ by
      dsimp only [g]
      rw [norm_mul, norm_neg, Complex.norm_real,
        show -((β * t : ℝ) : ℂ) * Complex.I = (((-(β * t) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (sub_nonneg.mpr (logistic_lt_one t).le)]
    simp only [hnorm]
    have ht : Tendsto (fun t : ℝ ↦ 1 - (1 + Real.exp (-t))⁻¹) atTop (𝓝 (1 - (1 + 0)⁻¹)) :=
      (((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_add 1).inv₀
        (by norm_num)).const_sub 1
    rw [add_zero, inv_one, sub_self] at ht
    exact ht
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.add (hint2.const_mul _)) htend
  rw [integral_add hint1 (hint2.const_mul _), integral_const_mul] at hftc
  have hg0 : g 0 = -1 / 2 := by
    simp only [g, logistic, neg_zero, Real.exp_zero, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one]
    norm_num
  rw [hg0] at hftc
  linear_combination hftc

private lemma integral_Ioi_exp_neg_mul_sin {c α : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) * Real.sin (α * t) = α / (c ^ 2 + α ^ 2) := by
  have hden : c ^ 2 + α ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun t ↦
    -(Real.exp (-c * t) * (c * Real.sin (α * t) + α * Real.cos (α * t))) / (c ^ 2 + α ^ 2)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-c * t) * Real.sin (α * t)) t := by
    intro t _
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * u)) (-c * Real.exp (-c * t)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -c * u) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      exact ((Real.hasDerivAt_exp (-c * t)).comp t hlin).congr_deriv (by ring)
    have hs : HasDerivAt (fun u : ℝ ↦ Real.sin (α * u)) (α * Real.cos (α * t)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ α * u) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      exact ((Real.hasDerivAt_sin (α * t)).comp t hlin).congr_deriv (by ring)
    have hco : HasDerivAt (fun u : ℝ ↦ Real.cos (α * u)) (-α * Real.sin (α * t)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ α * u) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      exact ((Real.hasDerivAt_cos (α * t)).comp t hlin).congr_deriv (by ring)
    have hprod := (he.mul ((hs.const_mul c).add (hco.const_mul α))).neg.div_const (c ^ 2 + α ^ 2)
    refine hprod.congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.mul_apply]
    field_simp [hden]
    ring
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t) * Real.sin (α * t)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mono'
      (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ t : ℝ, ‖F t‖ ≤ ((|c| + |α|) / (c ^ 2 + α ^ 2)) * Real.exp (-c * t) := by
      intro t
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < c ^ 2 + α ^ 2)]
      have htrig : |c * Real.sin (α * t) + α * Real.cos (α * t)| ≤ |c| + |α| := by
        calc
          |c * Real.sin (α * t) + α * Real.cos (α * t)|
              ≤ |c * Real.sin (α * t)| + |α * Real.cos (α * t)| := abs_add_le _ _
          _ = |c| * |Real.sin (α * t)| + |α| * |Real.cos (α * t)| := by rw [abs_mul, abs_mul]
          _ ≤ |c| * 1 + |α| * 1 := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
          _ = |c| + |α| := by ring
      calc
        Real.exp (-c * t) * |c * Real.sin (α * t) + α * Real.cos (α * t)| / (c ^ 2 + α ^ 2)
            ≤ Real.exp (-c * t) * (|c| + |α|) / (c ^ 2 + α ^ 2) := by
              gcongr
        _ = ((|c| + |α|) / (c ^ 2 + α ^ 2)) * Real.exp (-c * t) := by ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have ht : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    simpa using ht.const_mul ((|c| + |α|) / (c ^ 2 + α ^ 2))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp only [F, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add,
    one_mul, zero_sub, neg_div, neg_neg]

private lemma one_sub_logistic_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ Real.exp (-(2 * (k : ℝ) + 1) * t) * (1 - Real.exp (-t)))
      (1 - logistic t) := by
  have hr : ‖Real.exp (-2 * t)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hgeom := (hasSum_geometric_of_norm_lt_one hr).mul_left
    (Real.exp (-t) * (1 - Real.exp (-t)))
  convert hgeom using 1
  · ext k
    calc
      Real.exp (-(2 * (k : ℝ) + 1) * t) * (1 - Real.exp (-t))
          = (Real.exp (-t) * Real.exp ((k : ℝ) * (-2 * t))) * (1 - Real.exp (-t)) := by
            rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (-t) * (1 - Real.exp (-t)) * (Real.exp (-2 * t)) ^ k := by
            rw [← exp_natCast_mul]; ring
  · rw [one_sub_logistic, logistic]
    have h1 : 1 - Real.exp (-2 * t) = (1 + Real.exp (-t)) * (1 - Real.exp (-t)) := by
      have : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    have h2 : 1 - Real.exp (-t) ≠ 0 := sub_ne_zero.mpr (by
      rw [ne_comm, ← Real.exp_zero, Real.exp_injective.ne_iff]; linarith)
    have h3 : 1 + Real.exp (-t) ≠ 0 := (one_add_exp_neg_pos t).ne'
    rw [h1]
    field_simp [h2, h3]

private lemma integral_Ioi_one_sub_logistic_mul_sin (α : ℝ) :
    ∫ t in Ioi (0 : ℝ), (1 - logistic t) * Real.sin (α * t) =
      α * ∑' k : ℕ, (-1 : ℝ) ^ k / (((k + 1 : ℕ) : ℝ) ^ 2 + α ^ 2) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦
    (Real.exp (-(2 * (k : ℝ) + 1) * t) * (1 - Real.exp (-t))) * Real.sin (α * t)
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := by
    intro k
    have hc : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mono'
      (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have h1 : 0 ≤ 1 - Real.exp (-t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
    have h2 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg h1]
    calc
      Real.exp (-(2 * (k : ℝ) + 1) * t) * (1 - Real.exp (-t)) * |Real.sin (α * t)|
          ≤ Real.exp (-(2 * (k : ℝ) + 1) * t) * 1 * 1 := by
            gcongr
            exact Real.abs_sin_le_one _
      _ = Real.exp (-(2 * (k : ℝ) + 1) * t) := by ring
  have hF_eval : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), F k t =
      α / ((2 * (k : ℝ) + 1) ^ 2 + α ^ 2) - α / ((2 * (k : ℝ) + 2) ^ 2 + α ^ 2) := by
    intro k
    have heq : F k = fun t : ℝ ↦
        Real.exp (-(2 * (k : ℝ) + 1) * t) * Real.sin (α * t) -
          Real.exp (-(2 * (k : ℝ) + 2) * t) * Real.sin (α * t) := by
      ext t
      dsimp only [F]
      have hexp : Real.exp (-(2 * (k : ℝ) + 1) * t) * Real.exp (-t) =
          Real.exp (-(2 * (k : ℝ) + 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Real.exp (-(2 * (k : ℝ) + 1) * t) * (1 - Real.exp (-t)) * Real.sin (α * t)
            = Real.exp (-(2 * (k : ℝ) + 1) * t) * Real.sin (α * t) -
                (Real.exp (-(2 * (k : ℝ) + 1) * t) * Real.exp (-t)) * Real.sin (α * t) := by ring
        _ = Real.exp (-(2 * (k : ℝ) + 1) * t) * Real.sin (α * t) -
              Real.exp (-(2 * (k : ℝ) + 2) * t) * Real.sin (α * t) := by rw [hexp]
    have hi1 : IntegrableOn (fun t : ℝ ↦
        Real.exp (-(2 * (k : ℝ) + 1) * t) * Real.sin (α * t)) (Ioi 0) := by
      have hc : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
      refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mono'
        (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
    have hi2 : IntegrableOn (fun t : ℝ ↦
        Real.exp (-(2 * (k : ℝ) + 2) * t) * Real.sin (α * t)) (Ioi 0) := by
      have hc : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
      refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mono'
        (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
    rw [heq, integral_sub hi1 hi2,
      integral_Ioi_exp_neg_mul_sin (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1),
      integral_Ioi_exp_neg_mul_sin (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 2)]
  have hF_norm_sum : Summable (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F k t‖) := by
    have hmaj : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have hz := (hasSum_zeta_nat (k := 1) one_ne_zero).summable
      rw [← summable_nat_add_iff 1] at hz
      simpa [mul_one] using hz
    refine hmaj.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    have hc1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hc2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
    have hi1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(2 * (k : ℝ) + 1) * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc1) 0
    have hi2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(2 * (k : ℝ) + 2) * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc2) 0
    have hle : ∫ t in Ioi (0 : ℝ), ‖F k t‖ ≤
        ∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * (k : ℝ) + 1) * t) -
          Real.exp (-(2 * (k : ℝ) + 2) * t)) := by
      refine setIntegral_mono_on (hF_int k).norm (hi1.sub hi2) measurableSet_Ioi fun t ht ↦ ?_
      have h1 : 0 ≤ 1 - Real.exp (-t) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg h1]
      have hexp : Real.exp (-(2 * (k : ℝ) + 1) * t) * Real.exp (-t) =
          Real.exp (-(2 * (k : ℝ) + 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Real.exp (-(2 * (k : ℝ) + 1) * t) * (1 - Real.exp (-t)) * |Real.sin (α * t)|
            ≤ Real.exp (-(2 * (k : ℝ) + 1) * t) * (1 - Real.exp (-t)) * 1 := by
              gcongr
              exact Real.abs_sin_le_one _
        _ = Real.exp (-(2 * (k : ℝ) + 1) * t) - Real.exp (-(2 * (k : ℝ) + 2) * t) := by
              rw [mul_one, mul_sub, mul_one, hexp]
    have heval1 : ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * (k : ℝ) + 1) * t) =
        1 / (2 * (k : ℝ) + 1) := by
      have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hc1) (0 : ℝ)
      rw [h, mul_zero, Real.exp_zero, neg_div_neg_eq]
    have heval2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * (k : ℝ) + 2) * t) =
        1 / (2 * (k : ℝ) + 2) := by
      have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hc2) (0 : ℝ)
      rw [h, mul_zero, Real.exp_zero, neg_div_neg_eq]
    rw [integral_sub hi1 hi2, heval1, heval2] at hle
    refine hle.trans ?_
    have hd1 : 2 * (k : ℝ) + 1 ≠ 0 := hc1.ne'
    have hd2 : 2 * (k : ℝ) + 2 ≠ 0 := hc2.ne'
    rw [div_sub_div _ _ hd1 hd2, div_le_div_iff₀ (mul_pos hc1 hc2) (by positivity)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hcongr : ∫ t in Ioi (0 : ℝ), (1 - logistic t) * Real.sin (α * t) =
      ∫ t in Ioi (0 : ℝ), ∑' k : ℕ, F k t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← ((one_sub_logistic_hasSum ht).mul_right (Real.sin (α * t))).tsum_eq]
  rw [hcongr, ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  simp only [hF_eval]
  set b : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / (((k + 1 : ℕ) : ℝ) ^ 2 + α ^ 2)
  have hb_sum : Summable b :=
    (summable_inv_nat_succ_sq_add α).norm.of_norm_bounded fun k ↦ by simp [b]
  have hb_even : Summable (fun j : ℕ ↦ b (2 * j)) :=
    hb_sum.comp_injective fun _ _ h ↦ by omega
  have hb_odd : Summable (fun j : ℕ ↦ b (2 * j + 1)) :=
    hb_sum.comp_injective fun _ _ h ↦ by omega
  have hb_split : ∑' k : ℕ, b k = (∑' j : ℕ, b (2 * j)) + (∑' j : ℕ, b (2 * j + 1)) :=
    (tsum_even_add_odd hb_even hb_odd).symm
  rw [hb_split, mul_add, ← tsum_mul_left, ← tsum_mul_left,
    ← (hb_even.mul_left α).tsum_add (hb_odd.mul_left α)]
  congr 1
  ext j
  simp only [b, pow_mul, pow_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  norm_num
  ring

private lemma fourier_deriv_logistic_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (fun t : ℝ ↦ ((deriv logistic t : ℝ) : ℂ)) ξ =
      ((2 * Real.pi ^ 2 * ξ / Real.sinh (2 * Real.pi ^ 2 * ξ) : ℝ) : ℂ) := by
  set α : ℝ := 2 * Real.pi * ξ
  have hα : α ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ
  have hint_full : Integrable (fun t : ℝ ↦
      ((deriv logistic t : ℝ) : ℂ) * Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I)) := by
    have hd_int : Integrable (deriv logistic) :=
      (integrable_iteratedDeriv_succ_logistic 0).congr
        (Filter.Eventually.of_forall fun t ↦ congrFun iteratedDeriv_one t)
    refine hd_int.norm.mono'
      (((Complex.continuous_ofReal.comp ((contDiff_logistic (m := ⊤)).continuous_deriv le_top)).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real,
      show -((α * t : ℝ) : ℂ) * Complex.I = (((-(α * t) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hfourier : 𝓕 (fun t : ℝ ↦ ((deriv logistic t : ℝ) : ℂ)) ξ =
      ∫ t : ℝ, ((deriv logistic t : ℝ) : ℂ) * Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, mul_comm ((deriv logistic t : ℝ) : ℂ)]
    congr 2
    simp only [inner_apply, α]
    push_cast
    ring
  rw [hfourier,
    ← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hint_full.integrableOn hint_full.integrableOn]
  have hneg : ∫ t in Iic (0 : ℝ),
      ((deriv logistic t : ℝ) : ℂ) * Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I) =
      ∫ t in Ioi (0 : ℝ),
        ((deriv logistic t : ℝ) : ℂ) * Complex.exp (-(((-α) * t : ℝ) : ℂ) * Complex.I) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ ((deriv logistic t : ℝ) : ℂ) * Complex.exp (-(((-α) * t : ℝ) : ℂ) * Complex.I))
      (Ioi (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    rw [hpre] at hmp
    rw [← Iio_union_right (a := (0 : ℝ))]
    calc
      ∫ x in Iio (0 : ℝ) ∪ {0},
          ((deriv logistic x : ℝ) : ℂ) * Complex.exp (-((α * x : ℝ) : ℂ) * Complex.I)
          = (∫ x in Iio (0 : ℝ),
              ((deriv logistic x : ℝ) : ℂ) * Complex.exp (-((α * x : ℝ) : ℂ) * Complex.I)) +
            ∫ x in ({0} : Set ℝ),
              ((deriv logistic x : ℝ) : ℂ) * Complex.exp (-((α * x : ℝ) : ℂ) * Complex.I) :=
            setIntegral_union (by simp) (measurableSet_singleton (0 : ℝ))
              hint_full.integrableOn (integrableOn_singleton_zero _)
      _ = ∫ x in Iio (0 : ℝ), ((deriv logistic (-x) : ℝ) : ℂ) *
            Complex.exp (-(((-α) * (-x) : ℝ) : ℂ) * Complex.I) := by
          rw [integral_singleton]
          simp only [Measure.real, measure_singleton, ENNReal.toReal_zero, zero_smul, add_zero]
          refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
          simp only [deriv_logistic_even]
          congr 2
          push_cast
          ring
      _ = ∫ t in Ioi (0 : ℝ),
            ((deriv logistic t : ℝ) : ℂ) * Complex.exp (-(((-α) * t : ℝ) : ℂ) * Complex.I) := hmp
  rw [hneg, integral_Ioi_deriv_logistic_mul_exp (-α), integral_Ioi_deriv_logistic_mul_exp α]
  have hcomb :
      (1 / 2 - Complex.I * (-α : ℝ) *
        ∫ t in Ioi (0 : ℝ), ((1 - logistic t : ℝ) : ℂ) *
          Complex.exp (-(((-α) * t : ℝ) : ℂ) * Complex.I)) +
      (1 / 2 - Complex.I * (α : ℝ) *
        ∫ t in Ioi (0 : ℝ), ((1 - logistic t : ℝ) : ℂ) *
          Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I)) =
      ((1 - 2 * α * ∫ t in Ioi (0 : ℝ), (1 - logistic t) * Real.sin (α * t) : ℝ) : ℂ) := by
    have hi1 : IntegrableOn (fun t : ℝ ↦
        ((1 - logistic t : ℝ) : ℂ) * Complex.exp (-(((-α) * t : ℝ) : ℂ) * Complex.I)) (Ioi 0) := by
      refine integrableOn_Ioi_one_sub_logistic.mono'
        (((Complex.continuous_ofReal.comp
          (continuous_const.sub (contDiff_logistic (m := ⊤)).continuous)).mul
          (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (logistic_lt_one t).le),
        show -(((-α) * t : ℝ) : ℂ) * Complex.I = (((-((-α) * t) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hi2 : IntegrableOn (fun t : ℝ ↦
        ((1 - logistic t : ℝ) : ℂ) * Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I)) (Ioi 0) := by
      refine integrableOn_Ioi_one_sub_logistic.mono'
        (((Complex.continuous_ofReal.comp
          (continuous_const.sub (contDiff_logistic (m := ⊤)).continuous)).mul
          (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (logistic_lt_one t).le),
        show -((α * t : ℝ) : ℂ) * Complex.I = (((-(α * t) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsub_int :
        (∫ t in Ioi (0 : ℝ), ((1 - logistic t : ℝ) : ℂ) *
          Complex.exp (-(((-α) * t : ℝ) : ℂ) * Complex.I)) -
        (∫ t in Ioi (0 : ℝ), ((1 - logistic t : ℝ) : ℂ) *
          Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I)) =
        (2 * Complex.I) * ((∫ t in Ioi (0 : ℝ), (1 - logistic t) * Real.sin (α * t) : ℝ) : ℂ) := by
      rw [← integral_sub hi1 hi2, ← integral_complex_ofReal, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hexp_diff :
          Complex.exp (-(((-α) * t : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I) =
            2 * Complex.I * Real.sin (α * t) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have he1 : -(((-α) * t : ℝ) : ℂ) * Complex.I = ((α * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have he2 : -((α * t : ℝ) : ℂ) * Complex.I = -(((α * t : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [he1, he2]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
        rw [Complex.I_sq]
        ring
      calc
        ((1 - logistic t : ℝ) : ℂ) * Complex.exp (-(((-α) * t : ℝ) : ℂ) * Complex.I) -
            ((1 - logistic t : ℝ) : ℂ) * Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I)
            = ((1 - logistic t : ℝ) : ℂ) *
                (Complex.exp (-(((-α) * t : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I)) := by ring
        _ = 2 * Complex.I * (((1 - logistic t) * Real.sin (α * t) : ℝ) : ℂ) := by
            rw [hexp_diff]
            push_cast
            ring
    calc
      (1 / 2 - Complex.I * (-α : ℝ) *
        ∫ t in Ioi (0 : ℝ), ((1 - logistic t : ℝ) : ℂ) *
          Complex.exp (-(((-α) * t : ℝ) : ℂ) * Complex.I)) +
      (1 / 2 - Complex.I * (α : ℝ) *
        ∫ t in Ioi (0 : ℝ), ((1 - logistic t : ℝ) : ℂ) *
          Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I))
          = 1 + Complex.I * (α : ℝ) *
              ((∫ t in Ioi (0 : ℝ), ((1 - logistic t : ℝ) : ℂ) *
                Complex.exp (-(((-α) * t : ℝ) : ℂ) * Complex.I)) -
               (∫ t in Ioi (0 : ℝ), ((1 - logistic t : ℝ) : ℂ) *
                Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I))) := by
            push_cast; ring
      _ = 1 + Complex.I * (α : ℝ) *
            ((2 * Complex.I) *
              ((∫ t in Ioi (0 : ℝ), (1 - logistic t) * Real.sin (α * t) : ℝ) : ℂ)) := by
          rw [hsub_int]
      _ = ((1 - 2 * α * ∫ t in Ioi (0 : ℝ), (1 - logistic t) * Real.sin (α * t) : ℝ) : ℂ) := by
          push_cast
          have hI2 : Complex.I * (α : ℂ) * (2 * Complex.I) = -2 * (α : ℂ) := by
            calc
              Complex.I * (α : ℂ) * (2 * Complex.I) = Complex.I ^ 2 * 2 * (α : ℂ) := by ring
              _ = -2 * (α : ℂ) := by rw [Complex.I_sq]; ring
          linear_combination hI2 *
            ((∫ t in Ioi (0 : ℝ), (1 - logistic t) * Real.sin (α * t) : ℝ) : ℂ)
  rw [hcomb, integral_Ioi_one_sub_logistic_mul_sin]
  congr 1
  have hpf := pi_mul_div_sinh_eq_series hα
  rw [show 1 - 2 * α * (α * ∑' k : ℕ, (-1 : ℝ) ^ k / (((k + 1 : ℕ) : ℝ) ^ 2 + α ^ 2)) =
    1 - 2 * α ^ 2 * ∑' k : ℕ, (-1 : ℝ) ^ k / (((k + 1 : ℕ) : ℝ) ^ 2 + α ^ 2) by ring, ← hpf]
  simp only [α]
  have hpi : Real.pi * (2 * Real.pi * ξ) = 2 * Real.pi ^ 2 * ξ := by ring
  rw [hpi]

/-! ### Part 5: Plancherel identity and Grosset–Veselov $L^2$ norm formula -/

private lemma integral_Ioi_rpow_nat_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ m * Real.exp (-c * y) = (m ! : ℝ) / c ^ (m + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (m : ℝ)) (b := c)
    one_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) hc
  have hcongr : ∫ y in Ioi (0 : ℝ), y ^ m * Real.exp (-c * y) =
      ∫ y in Ioi (0 : ℝ), y ^ (m : ℝ) * Real.exp (-c * y ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [Real.rpow_natCast]
    conv_rhs => rw [Real.rpow_one]
  rw [hcongr, h, show ((m : ℝ) + 1) / 1 = (m : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
    show -((m : ℝ) + 1) / 1 = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hc.le, Real.rpow_natCast, div_eq_inv_mul]
  ring

private lemma integrableOn_Ioi_pow_div_sinh_sq {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun y : ℝ ↦ y ^ (2 * n) / (Real.sinh y) ^ 2) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      (ContinuousOn.aestronglyMeasurable
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦
          pow_ne_zero 2 (Real.sinh_ne_zero.mpr hy.1.ne')) measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
    have hy_pos : 0 < y := hy.1
    have hsinh_ge : y ≤ Real.sinh y := by
      have hd_sinh : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ Real.sinh x - x) (Real.cosh u - 1) u :=
        fun u ↦ (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
      have hmono : MonotoneOn (fun u : ℝ ↦ Real.sinh u - u) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ (hd_sinh u).differentiableAt.differentiableWithinAt)
          (fun u _ ↦ by rw [(hd_sinh u).deriv]; linarith [Real.one_le_cosh u])
      have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hy_pos.le hy_pos.le
      simp only [Real.sinh_zero, sub_self, sub_nonneg] at h0
      exact h0
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hy_pos.le _) (sq_nonneg _)),
      div_le_one (sq_pos_of_pos (Real.sinh_pos_iff.mpr hy_pos))]
    have hpow_le : y ^ (2 * n) ≤ y ^ 2 :=
      pow_le_pow_of_le_one hy_pos.le hy.2 (by omega)
    exact hpow_le.trans (pow_le_pow_left₀ hy_pos.le hsinh_ge 2)
  · have hgam : IntegrableOn (fun y : ℝ ↦
        (16 : ℝ) * (y ^ (2 * n) * Real.exp (-2 * y))) (Ioi 1) := by
      have h1 : IntegrableOn (fun y : ℝ ↦ y ^ (2 * n) * Real.exp (-2 * y)) (Ioi 0) := by
        have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (2 * n : ℝ)) (b := 2)
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos two_pos
        exact h.congr_fun (fun y _ ↦ by
          dsimp only
          have hcast : (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
          rw [hcast, Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi
      exact (h1.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 16
    refine hgam.mono'
      (ContinuousOn.aestronglyMeasurable
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦
          pow_ne_zero 2 (Real.sinh_ne_zero.mpr (zero_lt_one.trans hy).ne')) measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    have hy_pos : 0 < y := zero_lt_one.trans hy
    have hsinh_lb : Real.exp y / 4 ≤ Real.sinh y := by
      have hexp1 : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y, hy.out]
      rw [Real.sinh_eq, div_le_div_iff₀ (by norm_num) two_pos]
      calc
        Real.exp y * 2 ≤ (Real.exp y - 1) * 4 := by linarith
        _ ≤ (Real.exp y - Real.exp (-y)) * 4 := by
          gcongr
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy_pos.le)
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hy_pos.le _) (sq_nonneg _)),
      div_le_iff₀ (sq_pos_of_pos (Real.sinh_pos_iff.mpr hy_pos))]
    have hsq : Real.exp (2 * y) / 16 ≤ (Real.sinh y) ^ 2 := by
      have h1 : (Real.exp y / 4) ^ 2 ≤ (Real.sinh y) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsinh_lb 2
      have h2 : (Real.exp y / 4) ^ 2 = Real.exp (2 * y) / 16 := by
        rw [div_pow, ← exp_natCast_mul]; norm_num
      rwa [h2] at h1
    have hmul : Real.exp (-2 * y) * Real.exp (2 * y) = 1 := by
      rw [← Real.exp_add, show -2 * y + 2 * y = 0 by ring, Real.exp_zero]
    have hfactor : y ^ (2 * n) =
        (16 * (y ^ (2 * n) * Real.exp (-2 * y))) * (Real.exp (2 * y) / 16) :=
      (calc
        (16 * (y ^ (2 * n) * Real.exp (-2 * y))) * (Real.exp (2 * y) / 16)
            = y ^ (2 * n) * (Real.exp (-2 * y) * Real.exp (2 * y)) := by ring
        _ = y ^ (2 * n) := by rw [hmul, mul_one]).symm
    conv_lhs => rw [hfactor]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma inv_sinh_sq_rat {e : ℝ} (he : e ≠ 0) (h1e : 1 - e ^ 2 ≠ 0) :
    4 * (e ^ 2 / (1 - e ^ 2) ^ 2) = (((e⁻¹ - e) / 2) ^ 2)⁻¹ := by
  field_simp [he, h1e]
  ring

private lemma geom_coe_mul_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ 4 * ((k : ℝ) + 1) * r ^ (k + 1)) (4 * (r / (1 - r) ^ 2)) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hshift := ((hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (n : ℝ) * r ^ n)).mpr
    (hasSum_coe_mul_geometric_of_norm_lt_one hr)).mul_left (4 : ℝ)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  push_cast
  ring

private lemma inv_sinh_sq_hasSum {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ ↦ 4 * ((k : ℝ) + 1) * Real.exp (-2 * ((k : ℝ) + 1) * y))
      ((Real.sinh y) ^ 2)⁻¹ := by
  have hr1 : Real.exp (-2 * y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := geom_coe_mul_hasSum (Real.exp_pos (-2 * y)).le hr1
  have hrhs : 4 * (Real.exp (-2 * y) / (1 - Real.exp (-2 * y)) ^ 2) = ((Real.sinh y) ^ 2)⁻¹ := by
    have hmul : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp2 : Real.exp (-2 * y) = Real.exp (-y) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_inv : Real.exp y = (Real.exp (-y))⁻¹ := eq_inv_of_mul_eq_one_left hmul
    rw [Real.sinh_eq, hexp2, hexp_inv]
    have he_ne : Real.exp (-y) ≠ 0 := (Real.exp_pos (-y)).ne'
    have h1e : 1 - Real.exp (-y) ^ 2 ≠ 0 := by
      rw [← hexp2]
      exact sub_ne_zero.mpr (by rw [ne_comm, ← Real.exp_zero, Real.exp_injective.ne_iff]; linarith)
    exact inv_sinh_sq_rat he_ne h1e
  rw [← hrhs]
  refine hgeom.congr_fun fun k ↦ ?_
  have hexp_k : Real.exp (-2 * ((k : ℝ) + 1) * y) = Real.exp (-2 * y) ^ (k + 1) := by
    rw [show -2 * ((k : ℝ) + 1) * y = ((k + 1 : ℕ) : ℝ) * (-2 * y) by push_cast; ring,
      exp_natCast_mul]
  rw [hexp_k]

private lemma integral_Ioi_pow_div_sinh_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ y in Ioi (0 : ℝ), y ^ (2 * n) / (Real.sinh y) ^ 2 =
      (-1 : ℝ) ^ (n - 1) * Real.pi ^ (2 * n) * (bernoulli (2 * n) : ℝ) := by
  let F : ℕ → ℝ → ℝ := fun k y ↦
    4 * ((k : ℝ) + 1) * (y ^ (2 * n) * Real.exp (-2 * ((k : ℝ) + 1) * y))
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := by
    intro k
    have hc : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := (2 * n : ℝ)) (b := 2 * ((k : ℝ) + 1))
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos hc
    exact (h.congr_fun (fun y _ ↦ by
      have hcast : (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast, Real.rpow_one]
      congr 2
      ring) measurableSet_Ioi).const_mul _
  have hF_eval : ∀ k : ℕ, ∫ y in Ioi (0 : ℝ), F k y =
      ((2 * n)! : ℝ) / (2 : ℝ) ^ (2 * n - 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ (2 * n)) := by
    intro k
    have hc : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    dsimp only [F]
    rw [integral_const_mul]
    simp only [show ∀ a : ℝ, -2 * ((k : ℝ) + 1) * a = -(2 * ((k : ℝ) + 1)) * a by intro a; ring]
    rw [integral_Ioi_rpow_nat_mul_exp_neg_mul hc (2 * n)]
    have hpow2 : (2 : ℝ) ^ (2 * n + 1) = 4 * (2 : ℝ) ^ (2 * n - 1) := by
      have h : 2 * n + 1 = 2 + (2 * n - 1) := by omega
      rw [h, pow_add]; norm_num
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_pow, hpow2]
    push_cast
    field_simp [hk_ne]
    ring
  have hF_norm_sum : Summable (fun k : ℕ ↦ ∫ y in Ioi (0 : ℝ), ‖F k y‖) := by
    have hzeta : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (2 * n)) := by
      have hz := (hasSum_zeta_nat (k := n) (by omega)).summable
      rw [← summable_nat_add_iff 1] at hz
      simpa using hz
    have heq : (fun k : ℕ ↦ ∫ y in Ioi (0 : ℝ), ‖F k y‖) =
        fun k : ℕ ↦ ((2 * n)! : ℝ) / (2 : ℝ) ^ (2 * n - 1) *
          (1 / ((k + 1 : ℕ) : ℝ) ^ (2 * n)) := by
      ext k
      have hcongr : ∫ y in Ioi (0 : ℝ), ‖F k y‖ = ∫ y in Ioi (0 : ℝ), F k y := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        have hy_nn : 0 ≤ y := hy.out.le
        exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (mul_nonneg (pow_nonneg hy_nn _) (Real.exp_pos _).le))
      rw [hcongr, hF_eval]
    rw [heq]
    exact hzeta.mul_left _
  have hcongr : ∫ y in Ioi (0 : ℝ), y ^ (2 * n) / (Real.sinh y) ^ 2 =
      ∫ y in Ioi (0 : ℝ), ∑' k : ℕ, F k y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [div_eq_mul_inv, ← ((inv_sinh_sq_hasSum hy).mul_left (y ^ (2 * n))).tsum_eq]
    congr 1
    ext k
    dsimp only [F]
    ring
  rw [hcongr, ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  simp only [hF_eval, tsum_mul_left]
  have hzeta := hasSum_zeta_nat (k := n) (by omega)
  have hshift : ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (2 * n) =
      ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * n) := by
    rw [hzeta.summable.tsum_eq_zero_add]
    simp [show 2 * n ≠ 0 by omega]
  rw [hshift, hzeta.tsum_eq, neg_one_pow_add_one_eq_sub_one hn]
  have hfac : ((2 * n)! : ℝ) ≠ 0 := by positivity
  have hpow2 : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
  field_simp [hfac, hpow2]

private lemma integral_sq_iteratedDeriv_logistic {n : ℕ} (hn : 1 ≤ n) :
    ∫ t : ℝ, (iteratedDeriv n logistic t) ^ 2 =
      (-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ) := by
  set k : ℕ := n - 1
  have hk_succ : k + 1 = n := Nat.sub_add_cancel hn
  let f : ℝ → ℂ := fun t ↦ ((deriv logistic t : ℝ) : ℂ)
  have hiter_all : ∀ m : ℕ, iteratedDeriv m f =
      fun t : ℝ ↦ ((iteratedDeriv (m + 1) logistic t : ℝ) : ℂ) := by
    intro m
    ext t
    induction m generalizing t with
    | zero => simp [f]
    | succ m ih =>
      have hfn : iteratedDeriv m f = fun u ↦ ((iteratedDeriv (m + 1) logistic u : ℝ) : ℂ) :=
        funext ih
      rw [iteratedDeriv_succ, iteratedDeriv_succ, hfn]
      have hd_cd : ContDiff ℝ (m + 2 : ℕ) logistic := contDiff_logistic
      exact ((hd_cd.differentiable_iteratedDeriv (m + 1)
        (by exact_mod_cast Nat.lt_succ_self (m + 1)) t).hasDerivAt.ofReal_comp).deriv
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    Complex.ofRealCLM.contDiff.comp contDiff_deriv_logistic
  have hf_int : ∀ j : ℕ, j ≤ (⊤ : ℕ∞) → Integrable (iteratedDeriv j f) := by
    intro j _
    rw [hiter_all j]
    exact (integrable_iteratedDeriv_succ_logistic j).ofReal
  have hk_iter : iteratedDeriv k f = fun t : ℝ ↦ ((iteratedDeriv n logistic t : ℝ) : ℂ) := by
    rw [hiter_all k, hk_succ]
  have hk_int : Integrable (iteratedDeriv k f) := hf_int k le_top
  have hk_mem2 : MemLp (iteratedDeriv k f) 2 := by
    rw [hk_iter]
    have hmem : MemLp (iteratedDeriv n logistic) 2 := by
      rw [← hk_succ]
      exact memLp_two_iteratedDeriv_succ_logistic k
    exact hmem.ofReal
  have hplanch := hk_int.eLpNorm_fourier_two_eq hk_mem2
  have hmem_f2 : MemLp (𝓕 (iteratedDeriv k f)) 2 := hk_int.memLp_fourier_two hk_mem2
  have hsq_eq : ∫ t : ℝ, ‖iteratedDeriv k f t‖ ^ 2 =
      ∫ ξ : ℝ, ‖𝓕 (iteratedDeriv k f) ξ‖ ^ 2 := by
    rw [← hk_mem2.norm_toLp_sq, ← hmem_f2.norm_toLp_sq, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae hk_mem2.coeFn_toLp, eLpNorm_congr_ae hmem_f2.coeFn_toLp, hplanch]
  have hlhs : ∫ t : ℝ, ‖iteratedDeriv k f t‖ ^ 2 = ∫ t : ℝ, (iteratedDeriv n logistic t) ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [hk_iter, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hlhs, hsq_eq, Real.fourier_iteratedDeriv hf_cd hf_int le_top]
  have hae : (fun ξ : ℝ ↦ ‖(2 * Real.pi * Complex.I * ξ) ^ k • 𝓕 f ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ Real.pi ^ (2 - 2 * (n : ℤ)) *
        ((2 * Real.pi ^ 2 * ξ) ^ (2 * n) / (Real.sinh (2 * Real.pi ^ 2 * ξ)) ^ 2) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ
    rw [mem_compl_singleton_iff] at hξ
    have habs_pow : |ξ| ^ (2 * n - 2) = ξ ^ (2 * n - 2) := by
      rw [show 2 * n - 2 = 2 * (n - 1) by omega, pow_mul, sq_abs, ← pow_mul]
    rw [fourier_deriv_logistic_of_ne_zero hξ, smul_eq_mul, norm_mul, norm_pow, norm_mul,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_one,
      Complex.norm_real, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, sq_abs, div_pow, mul_pow]
    simp only [mul_comm k 2, show 2 * k = 2 * n - 2 by omega]
    rw [habs_pow]
    have hsinh_ne : Real.sinh (2 * Real.pi ^ 2 * ξ) ≠ 0 :=
      Real.sinh_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 Real.pi_ne_zero)) hξ)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2_ne : (2 : ℝ) ≠ 0 := two_ne_zero
    have hpow_sub : (2 : ℝ) ^ (2 * n - 2) * 4 = (2 : ℝ) ^ (2 * n) := by
      have h : 2 * n = (2 * n - 2) + 2 := by omega
      conv_rhs => rw [h, pow_add]
      norm_num
    have hpi_zpow : Real.pi ^ (2 - 2 * (n : ℤ)) = Real.pi ^ 2 * (Real.pi ^ (2 * n))⁻¹ := by
      have hexp_cast : (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) := by push_cast; ring
      rw [zpow_sub₀ hpi_ne, hexp_cast, zpow_natCast, div_eq_mul_inv]
      norm_num
    rw [hpi_zpow]
    calc
      (2 : ℝ) ^ (2 * n - 2) * Real.pi ^ (2 * n - 2) * ξ ^ (2 * n - 2) *
          ((2 * Real.pi ^ 2 * ξ) ^ 2 / (Real.sinh (2 * Real.pi ^ 2 * ξ)) ^ 2)
          = ((2 : ℝ) ^ (2 * n - 2) * 4) * Real.pi ^ (2 * n - 2) * Real.pi ^ 4 *
              (ξ ^ (2 * n - 2) * ξ ^ 2) / (Real.sinh (2 * Real.pi ^ 2 * ξ)) ^ 2 := by ring
      _ = (2 : ℝ) ^ (2 * n) * (Real.pi ^ (2 * n - 2) * Real.pi ^ 4) * ξ ^ (2 * n) /
            (Real.sinh (2 * Real.pi ^ 2 * ξ)) ^ 2 := by
          rw [hpow_sub, ← pow_add, show 2 * n - 2 + 2 = 2 * n by omega]; ring
      _ = Real.pi ^ 2 * (Real.pi ^ (2 * n))⁻¹ *
            ((2 * Real.pi ^ 2 * ξ) ^ (2 * n) / (Real.sinh (2 * Real.pi ^ 2 * ξ)) ^ 2) := by
          rw [mul_pow, mul_pow, ← pow_mul, show 2 * (2 * n) = 4 * n by ring, ← pow_add,
            show 2 * n - 2 + 4 = 2 * n + 2 by omega]
          field_simp [hpi_ne, h2_ne, hsinh_ne]
          rw [← pow_add, show 2 * n + 2 + 2 * n = 4 * n + 2 by omega]
          ring
  rw [integral_congr_ae hae, integral_const_mul]
  have hc_pos : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
  have hcomp := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ y ^ (2 * n) / (Real.sinh y) ^ 2) (2 * Real.pi ^ 2)
  rw [abs_of_pos (inv_pos.mpr hc_pos), smul_eq_mul] at hcomp
  rw [hcomp]
  have heven_int : ∫ y : ℝ, y ^ (2 * n) / (Real.sinh y) ^ 2 =
      2 * ∫ y in Ioi (0 : ℝ), y ^ (2 * n) / (Real.sinh y) ^ 2 := by
    have hint_y : Integrable (fun y : ℝ ↦ y ^ (2 * n) / (Real.sinh y) ^ 2) := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      refine ⟨?_, integrableOn_Ioi_pow_div_sinh_sq hn⟩
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi 0) |>.mpr
        (integrableOn_Ioi_pow_div_sinh_sq hn)
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      rw [hpre] at hmp
      rw [← Iio_union_right (a := (0 : ℝ)), integrableOn_union]
      refine ⟨hmp.congr_fun (fun y _ ↦ ?_) measurableSet_Iio,
        integrableOn_singleton_zero _⟩
      simp only [Function.comp_apply, Even.neg_pow (even_two_mul n), Real.sinh_neg, neg_sq]
    have h_iic : ∫ y in Iic (0 : ℝ), y ^ (2 * n) / (Real.sinh y) ^ 2 =
        ∫ y in Ioi (0 : ℝ), y ^ (2 * n) / (Real.sinh y) ^ 2 := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun y : ℝ ↦ y ^ (2 * n) / (Real.sinh y) ^ 2) (Ioi (0 : ℝ))
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      rw [hpre] at hmp
      have hi_iio : IntegrableOn (fun y : ℝ ↦ y ^ (2 * n) / (Real.sinh y) ^ 2) (Iio (0 : ℝ)) :=
        hint_y.integrableOn
      rw [← Iio_union_right (a := (0 : ℝ))]
      calc
        ∫ x in Iio (0 : ℝ) ∪ {0}, x ^ (2 * n) / (Real.sinh x) ^ 2
            = (∫ x in Iio (0 : ℝ), x ^ (2 * n) / (Real.sinh x) ^ 2) +
                ∫ x in ({0} : Set ℝ), x ^ (2 * n) / (Real.sinh x) ^ 2 :=
              setIntegral_union (by simp) (measurableSet_singleton (0 : ℝ)) hi_iio
                (integrableOn_singleton_zero _)
        _ = ∫ x in Iio (0 : ℝ), (-x) ^ (2 * n) / (Real.sinh (-x)) ^ 2 := by
            rw [integral_singleton]
            simp only [Measure.real, measure_singleton, ENNReal.toReal_zero, zero_smul, add_zero]
            refine setIntegral_congr_fun measurableSet_Iio fun y _ ↦ ?_
            simp only [Even.neg_pow (even_two_mul n), Real.sinh_neg, neg_sq]
        _ = ∫ y in Ioi (0 : ℝ), y ^ (2 * n) / (Real.sinh y) ^ 2 := hmp
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
        hint_y.integrableOn hint_y.integrableOn,
      h_iic]
    ring
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_zpow : Real.pi ^ (2 - 2 * (n : ℤ)) = Real.pi ^ 2 * (Real.pi ^ (2 * n))⁻¹ := by
    have hexp_cast : (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) := by push_cast; ring
    rw [zpow_sub₀ hpi_ne, hexp_cast, zpow_natCast, div_eq_mul_inv]
    norm_num
  rw [heven_int, integral_Ioi_pow_div_sinh_sq hn, hpi_zpow]
  have hpi_pow_ne : Real.pi ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hpi_ne
  dsimp only [k]
  field_simp [hpi_ne, hpi_pow_ne]

/-- **Grosset–Veselov $L^2$ norm identity**: for every integer $n \ge 1$, the squared
$L^2(\mathbb{R})$ norm of the $(n-1)$-th derivative of $t \mapsto (\cosh t)^{-2}$ equals
$(-1)^{n-1} 2^{2n+1} B_{2n}$. -/
theorem integral_sq_iteratedDeriv_inv_cosh_sq (n : ℕ) (hn : 1 ≤ n) :
    ∫ t : ℝ, (iteratedDeriv (n - 1) (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) t) ^ 2 =
      (-1 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * n + 1) * (bernoulli (2 * n) : ℝ) := by
  have hcongr : (fun t : ℝ ↦ (iteratedDeriv (n - 1) (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) t) ^ 2) =
      fun t : ℝ ↦ (2 : ℝ) ^ (2 * n + 2) * (iteratedDeriv n logistic (2 * t)) ^ 2 := by
    ext t
    rw [iteratedDeriv_inv_cosh_sq_eq, show n - 1 + 2 = n + 1 by omega,
      show n - 1 + 1 = n by omega, mul_pow, ← pow_mul]
    congr 2
    omega
  rw [hcongr, integral_const_mul]
  have hcomp := Measure.integral_comp_mul_left
    (fun τ : ℝ ↦ (iteratedDeriv n logistic τ) ^ 2) (2 : ℝ)
  rw [abs_of_pos (inv_pos.mpr (two_pos (α := ℝ))), smul_eq_mul] at hcomp
  rw [hcomp, integral_sq_iteratedDeriv_logistic hn]
  have hpow : (2 : ℝ) ^ (2 * n + 2) * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (2 * n + 1) := by
    rw [pow_add, mul_assoc, show (2 : ℝ) ^ 2 * (2 : ℝ)⁻¹ = 2 by norm_num, ← pow_succ]
  calc
    (2 : ℝ) ^ (2 * n + 2) * ((2 : ℝ)⁻¹ * ((-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ)))
        = ((2 : ℝ) ^ (2 * n + 2) * (2 : ℝ)⁻¹) * ((-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ)) := by
          ring
    _ = (-1 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * n + 1) * (bernoulli (2 * n) : ℝ) := by
          rw [hpow]; ring

/-- Concrete $n = 1$ specialization: $\int_{-\infty}^{\infty} (\cosh t)^{-4}\,dt = 4/3$. -/
theorem integral_inv_cosh_pow_four :
    ∫ t : ℝ, (Real.cosh t)⁻¹ ^ 4 = 4 / 3 := by
  have h := integral_sq_iteratedDeriv_inv_cosh_sq 1 le_rfl
  simp only [Nat.sub_self, iteratedDeriv_zero, mul_one, pow_zero, one_mul,
    Nat.reduceAdd] at h
  have hb2 : (bernoulli 2 : ℝ) = 1 / 6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
    norm_num
  have hpow4 : (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 4) =
      fun t : ℝ ↦ ((Real.cosh t)⁻¹ ^ 2) ^ 2 := by
    ext t; ring
  rw [hpow4, h, hb2]
  norm_num

/-- Concrete $n = 2$ specialization:
$\int_{-\infty}^{\infty} (\frac{d}{dt}(\cosh t)^{-2})^2\,dt = 16/15$. -/
theorem integral_sq_deriv_inv_cosh_sq :
    ∫ t : ℝ, (deriv (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) t) ^ 2 = 16 / 15 := by
  have h := integral_sq_iteratedDeriv_inv_cosh_sq 2 (by omega)
  simp only [Nat.reduceSubDiff, iteratedDeriv_one, Nat.reduceMul, pow_one,
    Nat.reduceAdd] at h
  have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]
    norm_num
  rw [h, hb4]
  norm_num

end Real
