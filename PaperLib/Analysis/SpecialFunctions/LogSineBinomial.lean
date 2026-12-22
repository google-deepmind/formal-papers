module

public import PaperLib.Analysis.SpecialFunctions.LogSineGenerating
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Boundary Binomial Series and Generalized Log-Sine Double Generating Functions

This module proves absolute summability of the generalized binomial coefficients
$\binom{\lambda}{n}$ for $\lambda > 0$, extends the complex binomial series
$(1 - z)^\lambda = \sum_{n=0}^\infty (-1)^n \binom{\lambda}{n} z^n$ to the closed unit disk
$\|z\| \le 1$, and applies it together with complex analytic continuation to establish the double
exponential generating functions for generalized log-sine integrals at $\pi$ and $2\pi$, as well as
the bivariate Beta-weighted power series for the divided exponential difference
$(e^x - e^y) / (x - y)$.

## Main declarations

* `Real.summable_abs_ringChoose_of_pos`:
  $\sum_{n=0}^\infty \left|\binom{\lambda}{n}\right| < \infty$ for $\lambda > 0$.
* `Real.hasSum_ringChoose_mul_pow_of_pos`: boundary binomial series
  $\sum_{n=0}^\infty (-1)^n \binom{\lambda}{n} z^n = (1 - z)^\lambda$ on $\|z\| \le 1$ for
  $\lambda > 0$.
* `Real.ofReal_two_sin_half_rpow_eq_exp_mul_one_sub_exp_cpow`: exponential factorization of
  $(2 \sin(\theta / 2))^\lambda$ on $(0, 2\pi)$.
* `Real.integral_two_sin_half_rpow_mul_exp_pi`,
  `Real.integral_two_sin_half_rpow_mul_exp_pi_of_lt`, `Real.hasSum_logSine_pi_double_egf`:
  binomial-series evaluation of $\int_0^\pi (2 \sin(\theta / 2))^\lambda e^{i\mu\theta}\,d\theta$
  and double exponential generating function for $\mathrm{Ls}_{n+k+1}^{(k)}(\pi)$.
* `Complex.hasSum_exp_sub_exp_div_sub`: bivariate power series
  $\sum_{m,k \ge 0} B(m + 1, k + 1) \frac{x^m}{m!} \frac{y^k}{k!} = \frac{e^x - e^y}{x - y}$
  for $x \ne y$ in $\mathbb{C}$.
* `Real.integral_two_sin_half_rpow_mul_exp_two_pi`, `Real.hasSum_logSine_two_pi_double_egf`:
  closed Gamma generating function for $\mathrm{Ls}_{n+k+1}^{(k)}(2\pi)$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Real

private lemma abs_log_exp_le_rpow_add' {y : ℝ} (hy : 0 < y) {r : ℝ} :
    exp (r * |log y|) ≤ y ^ r + y ^ (-r) := by
  rcases le_or_gt 1 y with hy1 | hy1
  · rw [abs_of_nonneg (log_nonneg hy1), mul_comm, ← rpow_def_of_pos hy]
    linarith [rpow_nonneg hy.le (-r)]
  · rw [abs_of_nonpos (log_nonpos hy.le hy1.le),
      show r * -log y = log y * (-r) by ring, ← rpow_def_of_pos hy]
    linarith [rpow_nonneg hy.le r]

private lemma ae_abs_two_mul_sin_half_ne_zero' : ∀ᵐ θ : ℝ ∂volume, |2 * sin (θ / 2)| ≠ 0 := by
  have hsub : {θ : ℝ | sin (θ / 2) = 0} ⊆ Set.range (fun k : ℤ ↦ 2 * (k : ℝ) * π) := by
    intro θ hθ
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp (Set.mem_ofPred_eq.mp hθ)
    exact ⟨k, by linarith⟩
  have hmeas0 : volume {θ : ℝ | sin (θ / 2) = 0} = 0 :=
    ((Set.countable_range _).mono hsub).measure_zero volume
  rw [ae_iff, show {θ : ℝ | ¬ |2 * sin (θ / 2)| ≠ 0} = {θ : ℝ | sin (θ / 2) = 0} by ext; simp]
  exact hmeas0

/-! ### Boundary binomial series on the closed unit disk -/

/-- For every real $\lambda > 0$, the generalized binomial coefficients $\binom{\lambda}{n}$ are
absolutely summable: $\sum_{n=0}^\infty \left|\binom{\lambda}{n}\right| < \infty$. -/
theorem summable_abs_ringChoose_of_pos {l : ℝ} (hl : 0 < l) :
    Summable fun n : ℕ ↦ |Ring.choose l n| := by
  have hstep (n : ℕ) : Ring.choose l (n + 1) = (l - n) / (n + 1 : ℝ) * Ring.choose l n := by
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose l (n + 1)
    have h2 := Ring.descPochhammer_eq_factorial_smul_choose l n
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C, h2, Nat.factorial_succ,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
    simp only [pow_one, pow_zero] at h1
    have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1]
    exact mul_left_cancel₀ hfac (by linear_combination -h1)
  let N : ℕ := max (Nat.ceil l + 1) (Nat.ceil (2 / l + 1) + 1)
  have hN_l : l < (N : ℝ) := by
    have h1 : l ≤ (Nat.ceil l : ℝ) := Nat.le_ceil l
    have h2 : Nat.ceil l < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    exact h1.trans_lt (Nat.cast_lt.mpr h2)
  have hN_pos : 0 < (N : ℝ) := hl.trans hN_l
  let a : ℕ → ℝ := fun n ↦ |Ring.choose l n| * (n : ℝ) ^ (1 + l / 2)
  have hanti : ∀ n : ℕ, N ≤ n → a (n + 1) ≤ a n := by
    intro n hn
    have hn_ge : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hnl : l < (n : ℝ) := hN_l.trans_le hn_ge
    have hn_pos : 0 < (n : ℝ) := hl.trans hnl
    have hn_big : 2 / l + 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans <| by
      have : Nat.ceil (2 / l + 1) + 1 ≤ N := le_max_right _ _
      have : (Nat.ceil (2 / l + 1) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) this
      linarith
    have hratio : |l - n| / (n + 1 : ℝ) * (((n + 1 : ℝ) / n) ^ (1 + l / 2)) ≤ 1 := by
      have h1 : |l - n| / (n + 1 : ℝ) ≤ exp (-(l + 1) / (n + 1)) := by
        rw [abs_of_neg (by linarith : l - n < 0),
          show -(l - n) / (n + 1 : ℝ) = -(l + 1) / (n + 1) + 1 by field_simp; ring]
        exact add_one_le_exp _
      have h2 : ((n + 1 : ℝ) / n) ^ (1 + l / 2) ≤ exp ((1 + l / 2) / n) := by
        calc
          ((n + 1 : ℝ) / n) ^ (1 + l / 2) = (1 + 1 / (n : ℝ)) ^ (1 + l / 2) := by
            congr 1; field_simp
          _ ≤ (exp (1 / (n : ℝ))) ^ (1 + l / 2) :=
            rpow_le_rpow (by positivity) (by linarith [add_one_le_exp (1 / (n : ℝ))]) (by linarith)
          _ = exp ((1 + l / 2) / n) := by rw [← exp_mul]; congr 1; ring
      have hexp_le : -(l + 1) / (n + 1) + (1 + l / 2) / n ≤ 0 := by
        have hln : 2 + l ≤ l * n := by
          have := mul_le_mul_of_nonneg_left hn_big hl.le
          field_simp [hl.ne'] at this; linarith
        rw [div_add_div _ _ (by positivity) hn_pos.ne']
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      calc
        |l - n| / (n + 1 : ℝ) * ((n + 1 : ℝ) / n) ^ (1 + l / 2)
            ≤ exp (-(l + 1) / (n + 1)) * exp ((1 + l / 2) / n) :=
          mul_le_mul h1 h2 (by positivity) (exp_pos _).le
        _ = exp (-(l + 1) / (n + 1) + (1 + l / 2) / n) := (exp_add _ _).symm
        _ ≤ exp 0 := exp_le_exp.mpr hexp_le
        _ = 1 := exp_zero
    dsimp only [a]
    rw [hstep n, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1), Nat.cast_add,
      Nat.cast_one]
    have hrp : ((n : ℝ) + 1) ^ (1 + l / 2) =
        (((n + 1 : ℝ) / n) ^ (1 + l / 2)) * (n : ℝ) ^ (1 + l / 2) := by
      rw [← mul_rpow (by positivity) hn_pos.le, div_mul_cancel₀ _ hn_pos.ne']
    rw [hrp]
    calc
      |l - n| / (n + 1) * |Ring.choose l n| * (((n + 1) / n) ^ (1 + l / 2) * (n : ℝ) ^ (1 + l / 2))
          = (|l - n| / (n + 1) * ((n + 1) / n) ^ (1 + l / 2)) *
              (|Ring.choose l n| * (n : ℝ) ^ (1 + l / 2)) := by ring
      _ ≤ 1 * (|Ring.choose l n| * (n : ℝ) ^ (1 + l / 2)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := one_mul _
  have hle_aN : ∀ k : ℕ, a (N + k) ≤ a N := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => exact (hanti (N + k) (Nat.le_add_right N k)).trans ih
  rw [← summable_nat_add_iff N]
  have hp : Summable fun k : ℕ ↦ a N * ((N + k : ℕ) : ℝ) ^ (-(1 + l / 2)) := by
    refine ((summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + l / 2)).comp_injective
      (add_right_injective N)).mul_left (a N) |>.congr fun k ↦ ?_
    rw [Function.comp_apply, rpow_neg (Nat.cast_nonneg _), inv_eq_one_div]
  refine hp.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_
  have hN_nat : 0 < N := by exact_mod_cast hN_pos
  have hpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hN_nat k
  have hle := hle_aN k
  dsimp only [a] at hle
  rw [add_comm k N, rpow_neg hpos.le, ← div_eq_mul_inv,
    le_div_iff₀ (rpow_pos_of_pos hpos _)]
  exact hle

/-- Boundary binomial series on the closed unit disk: for every real $\lambda > 0$ and every
$z \in \mathbb{C}$ with $\|z\| \le 1$,
$$\sum_{n=0}^\infty (-1)^n \binom{\lambda}{n} z^n = (1 - z)^\lambda.$$ -/
theorem hasSum_ringChoose_mul_pow_of_pos {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * z ^ n)
      ((1 - z) ^ (l : ℂ)) := by
  have hsum : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * z ^ n := by
    refine Summable.of_norm ((summable_abs_ringChoose_of_pos hl).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  have h1 : Tendsto (fun r : ℝ ↦ ∑' n : ℕ,
      (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * ((r : ℂ) * z) ^ n) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * z ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_abs_ringChoose_of_pos hl) (fun n ↦ ?_) ?_
    · have hc : Continuous fun r : ℝ ↦
          (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * ((r : ℂ) * z) ^ n := by fun_prop
      simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr n
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (mul_nonneg hr.1.le (norm_nonneg z)) (by nlinarith [hr.2, norm_nonneg z]))
  have h2 : Tendsto (fun r : ℝ ↦ (1 - (r : ℂ) * z) ^ (l : ℂ)) (𝓝[<] 1)
      (𝓝 ((1 - z) ^ (l : ℂ))) := by
    have hre : 0 ≤ (1 - z).re := by
      rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z]
    have hc : ContinuousAt (fun w : ℂ ↦ w ^ (l : ℂ)) (1 - z) :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl hre) (by simp [hl])
    have ht : Tendsto (fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * z) (𝓝[<] 1) (𝓝 (1 - z)) := by
      have hcont : Continuous fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * z := by fun_prop
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp ht
  have hev : (fun r : ℝ ↦ ∑' n : ℕ, (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * ((r : ℂ) * z) ^ n)
      =ᶠ[𝓝[<] 1] fun r : ℝ ↦ (1 - (r : ℂ) * z) ^ (l : ℂ) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hball : (-(r : ℂ) * z) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      have hmul : r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr.1.le
      linarith [hr.2]
    have hhs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (l : ℂ))).hasSum hball
    rw [zero_add, show (1 : ℂ) + -(r : ℂ) * z = 1 - (r : ℂ) * z by ring] at hhs
    rw [← hhs.tsum_eq]
    congr 1; funext n
    rw [binomialSeries_apply, ← Complex.ofReal_choose, smul_eq_mul, List.ofFn_const,
      List.prod_replicate, show -(r : ℂ) * z = (-1 : ℂ) * ((r : ℂ) * z) by ring, mul_pow]
    ring
  have hlim_eq : (∑' n : ℕ, (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * z ^ n) =
      (1 - z) ^ (l : ℂ) := tendsto_nhds_unique (h1.congr' hev) h2
  exact hlim_eq ▸ hsum.hasSum

/-- Exponential factorization of $(2 \sin(\theta / 2))^\lambda$ on $(0, 2\pi)$: for every
$\theta \in (0, 2\pi)$ and $\lambda \in \mathbb{R}$,
$$\left(2 \sin \frac{\theta}{2}\right)^\lambda
  = e^{i\pi\lambda / 2} e^{-i\lambda\theta / 2} (1 - e^{i\theta})^\lambda.$$ -/
theorem ofReal_two_sin_half_rpow_eq_exp_mul_one_sub_exp_cpow {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (2 * π)) (l : ℝ) :
    (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) =
      Complex.exp (Complex.I * π * l / 2) * Complex.exp (-Complex.I * l * θ / 2) *
        (1 - Complex.exp (Complex.I * θ)) ^ (l : ℂ) := by
  have hsin : 0 < 2 * sin (θ / 2) := mul_pos two_pos
    (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
  have h1sub : (1 : ℂ) - Complex.exp (Complex.I * θ) =
      ((2 * sin (θ / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (((θ - π) / 2 : ℝ) : ℂ)) := by
    have he1 : Complex.exp (Complex.I * θ) =
        Complex.exp (Complex.I * (θ / 2 : ℝ)) * Complex.exp (Complex.I * (θ / 2 : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsinC : (((2 * sin (θ / 2) : ℝ) : ℂ)) =
        Complex.I * (Complex.exp (-Complex.I * (θ / 2 : ℝ)) -
          Complex.exp (Complex.I * (θ / 2 : ℝ))) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
      have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [hne]
    have hrot : Complex.exp (Complex.I * (((θ - π) / 2 : ℝ) : ℂ)) =
        -Complex.I * Complex.exp (Complex.I * (θ / 2 : ℝ)) := by
      rw [show Complex.I * (((θ - π) / 2 : ℝ) : ℂ) =
          Complex.I * (θ / 2 : ℝ) + (-(π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_mul_I]
      simp; ring
    rw [hsinC, hrot]
    have hprod : Complex.exp (-Complex.I * (θ / 2 : ℝ)) *
        Complex.exp (Complex.I * (θ / 2 : ℝ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc
      (1 : ℂ) - Complex.exp (Complex.I * θ)
          = 1 - Complex.exp (Complex.I * (θ / 2 : ℝ)) *
              Complex.exp (Complex.I * (θ / 2 : ℝ)) := by rw [he1]
      _ = (Complex.exp (-Complex.I * (θ / 2 : ℝ)) - Complex.exp (Complex.I * (θ / 2 : ℝ))) *
            Complex.exp (Complex.I * (θ / 2 : ℝ)) := by rw [sub_mul, hprod]
      _ = _ := by
        linear_combination (Complex.exp (-Complex.I * (θ / 2 : ℝ)) -
          Complex.exp (Complex.I * (θ / 2 : ℝ))) * Complex.exp (Complex.I * (θ / 2 : ℝ)) *
            Complex.I_sq
  have hne : (1 : ℂ) - Complex.exp (Complex.I * θ) ≠ 0 := by
    rw [h1sub]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsin.ne') (Complex.exp_ne_zero _)
  have hlog : Complex.log (1 - Complex.exp (Complex.I * θ)) =
      (log (2 * sin (θ / 2)) : ℂ) + Complex.I * (((θ - π) / 2 : ℝ) : ℂ) := by
    rw [h1sub, Complex.log_ofReal_mul hsin (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith [hθ.1, pi_pos]) (by simp; linarith [hθ.2, pi_pos]),
      Complex.ofReal_log hsin.le]
  rw [Complex.cpow_def_of_ne_zero hne, hlog, Complex.ofReal_cpow hsin.le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hsin.ne'), Complex.ofReal_log hsin.le,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-! ### Generalized log-sine double generating function at $\pi$ -/

/-- Complex binomial-series evaluation of
$\int_0^\pi (2 \sin(\theta / 2))^\lambda e^{i\mu\theta}\,d\theta$:
for all $\lambda > 0$ and $\mu \in \mathbb{R}$ with $\mu - \lambda / 2 + n \ne 0$ for all
$n \in \mathbb{N}$,
$$\int_0^\pi \left(2 \sin \frac{\theta}{2}\right)^\lambda e^{i\mu\theta}\,d\theta
  = i \sum_{n=0}^\infty \binom{\lambda}{n}
    \frac{(-1)^n e^{i\pi\lambda / 2} - e^{i\pi\mu}}{\mu - \lambda / 2 + n}.$$ -/
theorem integral_two_sin_half_rpow_mul_exp_pi {l : ℝ} (hl : 0 < l) {μ : ℝ}
    (hμ : ∀ n : ℕ, μ - l / 2 + n ≠ 0) :
    ∫ θ in (0 : ℝ)..π, (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ) =
      Complex.I * ∑' n : ℕ, ((Ring.choose l n : ℝ) : ℂ) *
        (((-1 : ℂ) ^ n * Complex.exp (Complex.I * π * l / 2) - Complex.exp (Complex.I * π * μ)) /
          ((μ - l / 2 + n : ℝ) : ℂ)) := by
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * Complex.exp (Complex.I * π * l / 2) *
      Complex.exp (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) * θ)
  let B : ℕ → ℝ → ℝ := fun n _ ↦ |Ring.choose l n|
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (uIoc 0 π)) :=
    (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have hF_bound (n : ℕ) : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 π → ‖F n θ‖ ≤ B n θ := by
    filter_upwards with θ _
    dsimp only [F, B]
    have hnorm1 : ‖Complex.exp (Complex.I * π * l / 2)‖ = 1 := by
      rw [show Complex.I * π * l / 2 = (((π * l / 2 : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hnorm2 : ‖Complex.exp (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) * θ)‖ = 1 := by
      rw [show Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) * θ =
          ((((μ - l / 2 + n) * θ : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, hnorm1, hnorm2, mul_one, mul_one]
  have hlim : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 π →
      HasSum (fun n : ℕ ↦ F n θ)
        ((((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ)) := by
    have hae_ne : ∀ᵐ θ : ℝ ∂volume, θ ≠ π := by rw [ae_iff]; simp
    filter_upwards [hae_ne] with θ hne hθ
    rw [uIoc_of_le pi_pos.le] at hθ
    have hθoo : θ ∈ Ioo (0 : ℝ) (2 * π) := ⟨hθ.1, by linarith [lt_of_le_of_ne hθ.2 hne, pi_pos]⟩
    have hz : ‖Complex.exp (Complex.I * θ)‖ ≤ 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hhs := (hasSum_ringChoose_mul_pow_of_pos hl hz).mul_left
      (Complex.exp (Complex.I * π * l / 2) * Complex.exp (-Complex.I * l * θ / 2) *
        Complex.exp (Complex.I * μ * θ))
    have hfac : Complex.exp (Complex.I * π * l / 2) * Complex.exp (-Complex.I * l * θ / 2) *
        Complex.exp (Complex.I * μ * θ) * (1 - Complex.exp (Complex.I * θ)) ^ (l : ℂ) =
        (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ) := by
      rw [ofReal_two_sin_half_rpow_eq_exp_mul_one_sub_exp_cpow hθoo l]; ring
    rw [hfac] at hhs
    refine hhs.congr_fun fun n ↦ ?_
    dsimp only [F]
    rw [← Complex.exp_natCast_mul]
    have hexp : Complex.exp (-Complex.I * l * θ / 2) * Complex.exp (Complex.I * μ * θ) *
        Complex.exp (n * (Complex.I * θ)) =
        Complex.exp (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) * θ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) *
      Complex.exp (Complex.I * π * l / 2) * hexp.symm
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas hF_bound
    (ae_of_all _ fun _ _ ↦ summable_abs_ringChoose_of_pos hl)
    (by dsimp only [B]; exact intervalIntegrable_const) hlim
  rw [← hmain.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul]
  have hc : Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hμ n))
  have hint := integral_exp_mul_complex (a := (0 : ℝ)) (b := π) hc
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hint
  rw [show (fun θ : ℝ ↦ Complex.exp (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) * θ)) =
      fun θ : ℝ ↦ Complex.exp (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) * θ) from rfl, hint]
  have hexp_n : Complex.exp (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) * π) *
      Complex.exp (Complex.I * π * l / 2) = (-1 : ℂ) ^ n * Complex.exp (Complex.I * π * μ) := by
    rw [← Complex.exp_add,
      show Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) * π + Complex.I * π * l / 2 =
        (n : ℂ) * (π * Complex.I) + Complex.I * π * μ by push_cast; ring,
      Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨n, rfl⟩
  have hden : ((μ - l / 2 + n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ n)
  have hnum : (-1 : ℂ) ^ n * Complex.exp (Complex.I * π * l / 2) *
      (Complex.exp (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) * π) - 1) =
      Complex.exp (Complex.I * π * μ) - (-1 : ℂ) ^ n * Complex.exp (Complex.I * π * l / 2) := by
    rw [mul_sub, mul_one, mul_assoc, mul_comm (Complex.exp (Complex.I * π * l / 2)), hexp_n,
      ← mul_assoc, hsign, one_mul]
  calc
    (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * Complex.exp (Complex.I * π * l / 2) *
        ((Complex.exp (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) * π) - 1) /
          (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ)))
        = ((Ring.choose l n : ℝ) : ℂ) *
            ((-1 : ℂ) ^ n * Complex.exp (Complex.I * π * l / 2) *
              (Complex.exp (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ) * π) - 1)) /
            (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ)) := by ring
    _ = ((Ring.choose l n : ℝ) : ℂ) *
            (Complex.exp (Complex.I * π * μ) -
              (-1 : ℂ) ^ n * Complex.exp (Complex.I * π * l / 2)) /
            (Complex.I * ((μ - l / 2 + n : ℝ) : ℂ)) := by rw [hnum]
    _ = Complex.I * (((Ring.choose l n : ℝ) : ℂ) *
          (((-1 : ℂ) ^ n * Complex.exp (Complex.I * π * l / 2) - Complex.exp (Complex.I * π * μ)) /
            ((μ - l / 2 + n : ℝ) : ℂ))) := by
        have hI : Complex.I⁻¹ = -Complex.I := Complex.inv_I
        rw [div_eq_mul_inv, mul_inv, hI]
        ring

/-- Corollary of `Real.integral_two_sin_half_rpow_mul_exp_pi` under $2|\mu| < \lambda < 1$. -/
theorem integral_two_sin_half_rpow_mul_exp_pi_of_lt {l μ : ℝ} (hμl : 2 * |μ| < l) (hl1 : l < 1) :
    ∫ θ in (0 : ℝ)..π, (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ) =
      Complex.I * ∑' n : ℕ, ((Ring.choose l n : ℝ) : ℂ) *
        (((-1 : ℂ) ^ n * Complex.exp (Complex.I * π * l / 2) - Complex.exp (Complex.I * π * μ)) /
          ((μ - l / 2 + n : ℝ) : ℂ)) := by
  have hl : 0 < l := by linarith [abs_nonneg μ]
  refine integral_two_sin_half_rpow_mul_exp_pi hl fun n ↦ ?_
  have h1 : -l / 2 < μ := by linarith [neg_abs_le μ]
  have h2 : μ < l / 2 := by linarith [le_abs_self μ]
  rcases eq_or_ne n 0 with rfl | hn
  · simp; linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    linarith

/-- Double exponential generating function for generalized log-sine integrals at $\pi$: for all
real $\lambda, \mu$ with $2|\mu| < \lambda < 1$,
$$-\sum_{n, k \ge 0} \mathrm{Ls}_{n+k+1}^{(k)}(\pi) \frac{\lambda^n}{n!} \frac{(i\mu)^k}{k!}
  = i \sum_{n=0}^\infty \binom{\lambda}{n}
    \frac{(-1)^n e^{i\pi\lambda / 2} - e^{i\pi\mu}}{\mu - \lambda / 2 + n}.$$ -/
theorem hasSum_logSine_pi_double_egf {l μ : ℝ} (hμl : 2 * |μ| < l) (hl1 : l < 1) :
    HasSum
      (fun p : ℕ × ℕ ↦
        -(logSine (p.1 + p.2 + 1) p.2 π : ℂ) * (l : ℂ) ^ p.1 / (p.1.factorial : ℂ) *
          (Complex.I * μ) ^ p.2 / (p.2.factorial : ℂ))
      (Complex.I * ∑' n : ℕ, ((Ring.choose l n : ℝ) : ℂ) *
        (((-1 : ℂ) ^ n * Complex.exp (Complex.I * π * l / 2) - Complex.exp (Complex.I * π * μ)) /
          ((μ - l / 2 + n : ℝ) : ℂ))) := by
  have hl0 : 0 < l := by linarith [abs_nonneg μ]
  have h := hasSum_logSine_double_egf (by rw [abs_of_pos hl0]; exact hl1) μ π
  rw [← integral_two_sin_half_rpow_mul_exp_pi_of_lt hμl hl1]
  have hint_eq : ∫ θ in (0 : ℝ)..π,
      ((|2 * sin (θ / 2)| ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ) =
      ∫ θ in (0 : ℝ)..π, (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le pi_pos.le] at hθ
      have hnn : 0 ≤ 2 * sin (θ / 2) := mul_nonneg zero_le_two
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos]))
      rw [abs_of_nonneg hnn]
  exact hint_eq ▸ h

/-! ### Generalized log-sine double generating function at $2\pi$ -/

private lemma integral_two_sin_half_rpow_mul_exp_two_pi_of_pos {l : ℝ} (hl : 0 < l) (w : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * π), (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * w * θ) =
      2 * π * Complex.exp (Complex.I * π * w) * Complex.Gamma (1 + l) *
        (Complex.Gamma (1 + l / 2 + w))⁻¹ * (Complex.Gamma (1 + l / 2 - w))⁻¹ := by
  let LHS : ℂ → ℂ := fun z ↦
    ∫ θ in (0 : ℝ)..(2 * π), (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * z * θ)
  let RHS : ℂ → ℂ := fun z ↦
    2 * π * Complex.exp (Complex.I * π * z) * Complex.Gamma (1 + l) *
      (Complex.Gamma (1 + l / 2 + z))⁻¹ * (Complex.Gamma (1 + l / 2 - z))⁻¹
  have hLHS_ana : AnalyticOnNhd ℂ LHS univ := by
    refine DifferentiableOn.analyticOnNhd (fun z₀ _ ↦ ?_) isOpen_univ
    have hint_z0 : IntervalIntegrable
        (fun θ : ℝ ↦ (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * z₀ * θ))
        volume 0 (2 * π) := by
      have hcont : ContinuousOn
          (fun θ : ℝ ↦ (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * z₀ * θ))
          (uIcc 0 (2 * π)) := by
        have h1 : ContinuousOn (fun θ : ℝ ↦ (2 * sin (θ / 2)) ^ l) (uIcc 0 (2 * π)) :=
          ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr hl.le
        exact (Complex.continuous_ofReal.comp_continuousOn h1).mul (by fun_prop)
      exact hcont.intervalIntegrable
    have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z θ ↦ (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * z * θ))
      (F' := fun z θ ↦ (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) *
        (Complex.exp (Complex.I * z * θ) * (Complex.I * θ)))
      (bound := fun _ ↦ 2 ^ l * (exp ((‖z₀‖ + 1) * (2 * π)) * (2 * π)))
      (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall fun z ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
      hint_z0 (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_of_all _ fun θ hθ z hz ↦ ?_) intervalIntegrable_const
      (ae_of_all _ fun θ _ z _ ↦ ?_)
    · exact hdiff.2.differentiableAt.differentiableWithinAt
    · rw [uIoc_of_le (by positivity)] at hθ
      have hnn : 0 ≤ 2 * sin (θ / 2) := mul_nonneg zero_le_two
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
      have h1 : ‖(((2 * sin (θ / 2)) ^ l : ℝ) : ℂ)‖ ≤ 2 ^ l := by
        rw [Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg hnn l)]
        exact rpow_le_rpow hnn (by linarith [sin_le_one (θ / 2)]) hl.le
      have h2 : ‖Complex.exp (Complex.I * z * θ)‖ ≤ exp ((‖z₀‖ + 1) * (2 * π)) := by
        rw [Complex.norm_exp]
        refine exp_le_exp.mpr ?_
        have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
          have hd : ‖z - z₀‖ < 1 := mem_ball_iff_norm.mp hz
          linarith [norm_sub_norm_le z z₀]
        calc
          (Complex.I * z * θ).re ≤ ‖Complex.I * z * θ‖ := Complex.re_le_norm _
          _ = ‖z‖ * θ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg hθ.1.le]
          _ ≤ (‖z₀‖ + 1) * (2 * π) :=
            mul_le_mul hzn hθ.2 hθ.1.le (by positivity)
      have h3 : ‖Complex.I * (θ : ℂ)‖ ≤ 2 * π := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hθ.1.le]
        exact hθ.2
      rw [norm_mul, norm_mul]
      exact mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) (exp_pos _).le) (by positivity)
        (by positivity)
    · have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w * θ) (Complex.I * θ) z := by
        simpa using ((hasDerivAt_id z).const_mul Complex.I).mul_const (θ : ℂ)
      exact (hlin.cexp).const_mul _
  have hRHS_ana : AnalyticOnNhd ℂ RHS univ := by
    refine DifferentiableOn.analyticOnNhd (fun z _ ↦ ?_) isOpen_univ
    have h1 : Differentiable ℂ fun z : ℂ ↦ (Complex.Gamma (1 + l / 2 + z))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp (differentiable_id.const_add _)
    have h2 : Differentiable ℂ fun z : ℂ ↦ (Complex.Gamma (1 + l / 2 - z))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp (differentiable_const _ |>.sub differentiable_id)
    have h0 : Differentiable ℂ fun z : ℂ ↦
        2 * (π : ℂ) * Complex.exp (Complex.I * π * z) * Complex.Gamma (1 + l) := by fun_prop
    exact (((h0.mul h1).mul h2) z).differentiableWithinAt
  have hreal : ∀ μ : ℝ, l / 2 < μ → LHS (μ : ℂ) = RHS (μ : ℂ) := by
    intro μ hμ
    set a : ℝ := μ - l / 2
    have ha : 0 < a := sub_pos.mpr hμ
    have hF_meas (n : ℕ) : AEStronglyMeasurable
        (fun θ : ℝ ↦ (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) *
          Complex.exp (Complex.I * π * l / 2) *
          Complex.exp (Complex.I * ((a + n : ℝ) : ℂ) * θ)) (volume.restrict (uIoc 0 (2 * π))) :=
      (by fun_prop : Continuous _).aestronglyMeasurable
    have hF_bound (n : ℕ) : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (2 * π) →
        ‖(-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * Complex.exp (Complex.I * π * l / 2) *
          Complex.exp (Complex.I * ((a + n : ℝ) : ℂ) * θ)‖ ≤ |Ring.choose l n| := by
      filter_upwards with θ _
      have h1 : ‖Complex.exp (Complex.I * π * l / 2)‖ = 1 := by
        rw [show Complex.I * π * l / 2 = (((π * l / 2 : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (Complex.I * ((a + n : ℝ) : ℂ) * θ)‖ = 1 := by
        rw [show Complex.I * ((a + n : ℝ) : ℂ) * θ = ((((a + n) * θ : ℝ) : ℂ)) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, h1, h2, mul_one, mul_one]
    have hlim : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (2 * π) →
        HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) *
          Complex.exp (Complex.I * π * l / 2) * Complex.exp (Complex.I * ((a + n : ℝ) : ℂ) * θ))
          ((((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ)) := by
      have hae_ne : ∀ᵐ θ : ℝ ∂volume, θ ≠ 2 * π := by rw [ae_iff]; simp
      filter_upwards [hae_ne] with θ hne hθ
      rw [uIoc_of_le (by positivity)] at hθ
      have hθoo : θ ∈ Ioo (0 : ℝ) (2 * π) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
      have hz : ‖Complex.exp (Complex.I * θ)‖ ≤ 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hhs := (hasSum_ringChoose_mul_pow_of_pos hl hz).mul_left
        (Complex.exp (Complex.I * π * l / 2) * Complex.exp (-Complex.I * l * θ / 2) *
          Complex.exp (Complex.I * μ * θ))
      have hfac : Complex.exp (Complex.I * π * l / 2) * Complex.exp (-Complex.I * l * θ / 2) *
          Complex.exp (Complex.I * μ * θ) * (1 - Complex.exp (Complex.I * θ)) ^ (l : ℂ) =
          (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ) := by
        rw [ofReal_two_sin_half_rpow_eq_exp_mul_one_sub_exp_cpow hθoo l]; ring
      rw [hfac] at hhs
      refine hhs.congr_fun fun n ↦ ?_
      rw [← Complex.exp_natCast_mul]
      have hexp : Complex.exp (-Complex.I * l * θ / 2) * Complex.exp (Complex.I * μ * θ) *
          Complex.exp (n * (Complex.I * θ)) = Complex.exp (Complex.I * ((a + n : ℝ) : ℂ) * θ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [a]; push_cast; ring
      linear_combination (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) *
        Complex.exp (Complex.I * π * l / 2) * hexp.symm
    have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ |Ring.choose l n|) hF_meas hF_bound
      (ae_of_all _ fun _ _ ↦ summable_abs_ringChoose_of_pos hl) intervalIntegrable_const hlim
    have hbeta_series : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Ring.choose l n / (a + n))
        (ProbabilityTheory.beta a (1 + l)) := by
      have hB_bound (n : ℕ) : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
          ‖(-1 : ℝ) ^ n * Ring.choose l n * t ^ (a + n - 1)‖ ≤
            |Ring.choose l n| * t ^ (a - 1) := by
        filter_upwards with t ht
        rw [uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (rpow_nonneg ht.1.le _)]
        have hle : t ^ (a + n - 1) ≤ t ^ (a - 1) := by
          rw [show a + n - 1 = (a - 1) + (n : ℝ) by ring, rpow_add ht.1, rpow_natCast]
          exact mul_le_of_le_one_right (rpow_nonneg ht.1.le _) (pow_le_one₀ ht.1.le ht.2)
        exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      have hB_int : IntervalIntegrable
          (fun t : ℝ ↦ ∑' n : ℕ, |Ring.choose l n| * t ^ (a - 1)) volume 0 1 := by
        rw [show (fun t : ℝ ↦ ∑' n : ℕ, |Ring.choose l n| * t ^ (a - 1)) =
            fun t : ℝ ↦ (∑' n : ℕ, |Ring.choose l n|) * t ^ (a - 1) from
          funext fun _ ↦ tsum_mul_right]
        exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).const_mul _
      have hB_lim : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
          HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Ring.choose l n * t ^ (a + n - 1))
            (t ^ (a - 1) * (1 - t) ^ l) := by
        have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
        filter_upwards [hae_ne] with t hne ht
        rw [uIoc_of_le zero_le_one] at ht
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 hne
        have hhsC := hasSum_ringChoose_mul_pow_of_pos hl
          (z := (t : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht1.le)
        have hhsR := Complex.hasSum_re hhsC
        rw [show ((1 - (t : ℂ)) ^ (l : ℂ)).re = (1 - t) ^ l by
          rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow (by linarith), Complex.ofReal_re]] at hhsR
        refine (hhsR.mul_left (t ^ (a - 1))).congr_fun fun n ↦ ?_
        have hcast : ((-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * (t : ℂ) ^ n).re =
            (-1 : ℝ) ^ n * Ring.choose l n * t ^ n := by
          rw [show (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * (t : ℂ) ^ n =
              (((-1 : ℝ) ^ n * Ring.choose l n * t ^ n : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_re]
        rw [hcast, ← rpow_natCast t n]
        have hpow : t ^ (a - 1) * t ^ (n : ℝ) = t ^ (a + n - 1) := by
          rw [← rpow_add ht.1]; congr 1; ring
        linear_combination (-1 : ℝ) ^ n * Ring.choose l n * hpow.symm
      have hB := intervalIntegral.hasSum_integral_of_dominated_convergence
        (F := fun n (t : ℝ) ↦ (-1 : ℝ) ^ n * Ring.choose l n * t ^ (a + n - 1))
        (fun n t ↦ |Ring.choose l n| * t ^ (a - 1))
        (fun n ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
        hB_bound
        (ae_of_all _ fun t _ ↦ (summable_abs_ringChoose_of_pos hl).mul_right _)
        hB_int hB_lim
      rw [show (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ l) = ProbabilityTheory.beta a (1 + l) by
        simpa [add_sub_cancel_right] using
          TauCeti.integral_rpow_mul_one_sub_rpow ha (by linarith : 0 < 1 + l)] at hB
      refine hB.congr_fun fun n ↦ ?_
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n])), one_rpow,
        zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]), sub_zero,
        show a + n - 1 + 1 = a + n by ring]
      ring
    have hLHS_eval : LHS (μ : ℂ) =
        2 * Complex.exp (Complex.I * π * μ) * Complex.sin (π * a) *
          (ProbabilityTheory.beta a (1 + l) : ℂ) := by
      dsimp only [LHS]
      rw [← hmain.tsum_eq]
      have hterm : ∀ n : ℕ, (∫ θ in (0 : ℝ)..(2 * π),
            (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * Complex.exp (Complex.I * π * l / 2) *
              Complex.exp (Complex.I * ((a + n : ℝ) : ℂ) * θ)) =
          (2 * Complex.exp (Complex.I * π * μ) * Complex.sin (π * a)) *
            ((((-1 : ℝ) ^ n * Ring.choose l n / (a + n) : ℝ) : ℂ)) := fun n ↦ by
        rw [intervalIntegral.integral_const_mul]
        have han : (0 : ℝ) < a + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hc : Complex.I * ((a + n : ℝ) : ℂ) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr han.ne')
        have hint := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * π) hc
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hint
        rw [hint]
        have hexp_2pi : Complex.exp (Complex.I * ((a + n : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ)) =
            Complex.exp (2 * Complex.I * π * a) := by
          rw [show Complex.I * ((a + n : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) =
              2 * Complex.I * π * a + (n : ℂ) * (2 * π * Complex.I) by push_cast; ring,
            Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
        have hsin_id : Complex.exp (Complex.I * π * l / 2) *
            (Complex.exp (2 * Complex.I * π * a) - 1) / Complex.I =
            2 * Complex.exp (Complex.I * π * μ) * Complex.sin (π * a) := by
          rw [Complex.sin]
          have h1 : Complex.exp (Complex.I * π * l / 2) * Complex.exp (2 * Complex.I * π * a) =
              Complex.exp (Complex.I * π * μ) * Complex.exp ((π : ℂ) * a * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [a]; push_cast; ring
          have h2 : Complex.exp (Complex.I * π * l / 2) =
              Complex.exp (Complex.I * π * μ) * Complex.exp (-((π : ℂ) * a * Complex.I)) := by
            rw [← Complex.exp_add]; congr 1; dsimp only [a]; push_cast; ring
          have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
          rw [mul_sub, mul_one, h1, h2]
          field_simp [Complex.I_ne_zero, hne]
          rw [Complex.I_sq]; ring
        rw [hexp_2pi]
        have hden : ((a + n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr han.ne'
        rw [show (((-1 : ℝ) ^ n * Ring.choose l n / (a + n) : ℝ) : ℂ) =
            (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) / ((a + n : ℝ) : ℂ) by push_cast; rfl]
        calc
          (-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) * Complex.exp (Complex.I * π * l / 2) *
              ((Complex.exp (2 * Complex.I * π * a) - 1) / (Complex.I * ((a + n : ℝ) : ℂ)))
              = (Complex.exp (Complex.I * π * l / 2) *
                  (Complex.exp (2 * Complex.I * π * a) - 1) / Complex.I) *
                ((-1 : ℂ) ^ n * ((Ring.choose l n : ℝ) : ℂ) / ((a + n : ℝ) : ℂ)) := by
                field_simp [Complex.I_ne_zero, hden]
          _ = _ := by rw [hsin_id]
      simp_rw [hterm, tsum_mul_left]
      congr 1
      have hC : HasSum (fun n : ℕ ↦ (((-1 : ℝ) ^ n * Ring.choose l n / (a + n) : ℝ) : ℂ))
          (ProbabilityTheory.beta a (1 + l) : ℂ) := Complex.ofRealCLM.hasSum hbeta_series
      exact hC.tsum_eq
    rw [hLHS_eval]
    dsimp only [RHS]
    rw [ProbabilityTheory.beta, Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    have href := Complex.Gamma_mul_Gamma_one_sub (a : ℂ)
    have harg2 : 1 - (a : ℂ) = 1 + l / 2 - μ := by dsimp only [a]; push_cast; ring
    rw [harg2] at href
    have hGa : Complex.Gamma (a : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [ha])
    have hGsum : Complex.Gamma (1 + l / 2 + (μ : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    by_cases hsin0 : Complex.sin (π * (a : ℂ)) = 0
    · rw [hsin0, mul_zero, zero_mul]
      have hdiv0 : (π : ℂ) / Complex.sin (π * (a : ℂ)) = 0 := by rw [hsin0, div_zero]
      rw [hdiv0] at href
      have hG20 : Complex.Gamma (1 + l / 2 - (μ : ℂ)) = 0 :=
        (mul_eq_zero.mp href).resolve_left hGa
      rw [hG20, inv_zero, mul_zero]
    · have hG2ne : Complex.Gamma (1 + l / 2 - (μ : ℂ)) ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at href
        exact (div_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne') hsin0) href.symm
      rw [show (((a + (1 + l) : ℝ) : ℂ)) = 1 + l / 2 + μ by dsimp only [a]; push_cast; ring,
        show (((1 + l : ℝ) : ℂ)) = 1 + (l : ℂ) by push_cast; rfl]
      have href' : Complex.sin (π * (a : ℂ)) * Complex.Gamma (a : ℂ) =
          (π : ℂ) * (Complex.Gamma (1 + l / 2 - (μ : ℂ)))⁻¹ := by
        have h1 : Complex.sin (π * (a : ℂ)) * Complex.Gamma (a : ℂ) *
            Complex.Gamma (1 + l / 2 - (μ : ℂ)) = π := by
          rw [mul_assoc, href, mul_div_cancel₀ _ hsin0]
        rw [eq_mul_inv_iff_mul_eq₀ hG2ne]
        exact h1
      rw [div_eq_mul_inv]
      linear_combination 2 * Complex.exp (Complex.I * π * μ) * Complex.Gamma (1 + (l : ℂ)) *
        (Complex.Gamma (1 + l / 2 + (μ : ℂ)))⁻¹ * href'
  have hfreq : ∃ᶠ z in 𝓝[≠] ((l / 2 + 1 : ℝ) : ℂ), LHS z = RHS z := by
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (l / 2 + 1))
        (𝓝[≠] ((l / 2 + 1 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.continuousAt (x := l / 2 + 1)).tendsto.mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht heq ↦
          (Set.mem_Ioi.mp ht).ne' (Complex.ofReal_injective heq))
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hreal t (by linarith [Set.mem_Ioi.mp ht])
  exact congrFun (hLHS_ana.eq_of_frequently_eq hRHS_ana hfreq) w

/-- Closed Gamma generating function at $2\pi$: for every real $\lambda > -1$ and every
$\mu \in \mathbb{R}$,
$$\int_0^{2\pi} \left(2 \sin \frac{\theta}{2}\right)^\lambda e^{i\mu\theta}\,d\theta
  = \frac{2\pi\,e^{i\pi\mu}\,\Gamma(1 + \lambda)}
    {\Gamma(1 + \lambda / 2 + \mu)\,\Gamma(1 + \lambda / 2 - \mu)}.$$ -/
theorem integral_two_sin_half_rpow_mul_exp_two_pi {l : ℝ} (hl : -1 < l) (μ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ) =
      2 * π * Complex.exp (Complex.I * π * μ) * Complex.Gamma (1 + l) /
        (Complex.Gamma (1 + l / 2 + μ) * Complex.Gamma (1 + l / 2 - μ)) := by
  let U : Set ℂ := {z : ℂ | -1 < z.re}
  let F : ℂ → ℂ := fun z ↦
    ∫ θ in (0 : ℝ)..(2 * π), ((2 * sin (θ / 2) : ℝ) : ℂ) ^ z * Complex.exp (Complex.I * μ * θ)
  let G : ℂ → ℂ := fun z ↦
    2 * π * Complex.exp (Complex.I * π * μ) * Complex.Gamma (1 + z) *
      (Complex.Gamma (1 + z / 2 + μ))⁻¹ * (Complex.Gamma (1 + z / 2 - μ))⁻¹
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF_ana : AnalyticOnNhd ℂ F U := by
    refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) hU_open
    set δ : ℝ := (z₀.re + 1) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith [Set.mem_ofPred_eq.mp hz₀]
    set r₀ : ℝ := z₀.re - δ
    have hr0 : -1 < r₀ := by dsimp only [r₀, δ]; linarith [Set.mem_ofPred_eq.mp hz₀]
    let M : ℝ := max 1 (2 ^ (z₀.re + δ))
    have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := 2 * π)
      (F := fun z θ ↦ ((2 * sin (θ / 2) : ℝ) : ℂ) ^ z * Complex.exp (Complex.I * μ * θ))
      (F' := fun z θ ↦ ((2 * sin (θ / 2) : ℝ) : ℂ) ^ z * Complex.log ((2 * sin (θ / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * μ * θ))
      (bound := fun θ ↦ (|2 * sin (θ / 2)| ^ r₀ + M) * |(log |2 * sin (θ / 2)|)|)
      (s := Metric.ball z₀ δ) (Metric.ball_mem_nhds z₀ hδ)
      (Eventually.of_forall fun z ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
      ?_ (by fun_prop : Measurable _).aestronglyMeasurable ?_ ?_ ?_
    · exact hdiff.2.differentiableAt.differentiableWithinAt
    · have hdom : IntervalIntegrable (fun θ : ℝ ↦ |2 * sin (θ / 2)| ^ z₀.re) volume 0 (2 * π) :=
        intervalIntegrable_abs_two_mul_sin_half_rpow (Set.mem_ofPred_eq.mp hz₀) 0 (2 * π)
      rw [intervalIntegrable_iff] at hdom ⊢
      have hae_ne : ∀ᵐ θ : ℝ ∂volume, θ ≠ 2 * π := by rw [ae_iff]; simp
      refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae_ne] with θ hne hθ
      rw [uIoc_of_le (by positivity)] at hθ
      have hpos : 0 < 2 * sin (θ / 2) := mul_pos two_pos
        (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [lt_of_le_of_ne hθ.2 hne]))
      have hne_exp : ‖Complex.exp (Complex.I * μ * θ)‖ = 1 := by
        rw [show Complex.I * μ * θ = (((μ * θ : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hne_exp, mul_one, abs_of_pos hpos, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    · have hae_ne : ∀ᵐ θ : ℝ ∂volume, θ ≠ 2 * π := by rw [ae_iff]; simp
      filter_upwards [hae_ne] with θ hne hθ z hz
      rw [uIoc_of_le (by positivity)] at hθ
      have hpos : 0 < 2 * sin (θ / 2) := mul_pos two_pos
        (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [lt_of_le_of_ne hθ.2 hne]))
      have hre_lo : r₀ ≤ z.re := by
        have := abs_le.mp (le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm (z - z₀))
          (mem_ball_iff_norm.mp hz)))
        rw [Complex.sub_re] at this; dsimp only [r₀]; linarith
      have hre_hi : z.re ≤ z₀.re + δ := by
        have := abs_le.mp (le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm (z - z₀))
          (mem_ball_iff_norm.mp hz)))
        rw [Complex.sub_re] at this; linarith
      have hne_exp : ‖Complex.exp (Complex.I * μ * θ)‖ = 1 := by
        rw [show Complex.I * μ * θ = (((μ * θ : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hne_exp, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
        ← Complex.ofReal_log hpos.le, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rcases le_or_gt (2 * sin (θ / 2)) 1 with hle1 | hgt1
      · linarith [rpow_le_rpow_of_exponent_ge hpos hle1 hre_lo]
      · have hle2 : 2 * sin (θ / 2) ≤ 2 := by linarith [sin_le_one (θ / 2)]
        have h1 : (2 * sin (θ / 2)) ^ z.re ≤ (2 * sin (θ / 2)) ^ (z₀.re + δ) :=
          rpow_le_rpow_of_exponent_le hgt1.le hre_hi
        have h2 : (2 * sin (θ / 2)) ^ (z₀.re + δ) ≤ M := by
          rcases le_or_gt 0 (z₀.re + δ) with hnn | hneg
          · exact (rpow_le_rpow hpos.le hle2 hnn).trans (le_max_right _ _)
          · exact ((rpow_le_rpow_of_exponent_le hgt1.le hneg.le).trans_eq (rpow_zero _)).trans
              (le_max_left _ _)
        linarith [rpow_nonneg hpos.le r₀]
    · set ε : ℝ := min ((r₀ + 1) / 2) (1 / 2)
      have hε : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε1 : ε ≤ (r₀ + 1) / 2 := min_le_left _ _
      have hε2 : ε ≤ 1 / 2 := min_le_right _ _
      have hdom : IntervalIntegrable
          (fun θ : ℝ ↦ ((|2 * sin (θ / 2)| ^ r₀ + M) *
            (|2 * sin (θ / 2)| ^ ε + |2 * sin (θ / 2)| ^ (-ε)) / ε)) volume 0 (2 * π) := by
        have h1 := intervalIntegrable_abs_two_mul_sin_half_rpow
          (by linarith : -1 < r₀ + ε) 0 (2 * π)
        have h2 := intervalIntegrable_abs_two_mul_sin_half_rpow
          (by linarith : -1 < r₀ - ε) 0 (2 * π)
        have h3 := intervalIntegrable_abs_two_mul_sin_half_rpow (by linarith : -1 < ε) 0 (2 * π)
        have h4 := intervalIntegrable_abs_two_mul_sin_half_rpow (by linarith : -1 < -ε) 0 (2 * π)
        have hall := ((h1.add h2).add ((h3.add h4).const_mul M)).div_const ε
        refine hall.congr_ae ?_
        filter_upwards [ae_restrict_of_ae ae_abs_two_mul_sin_half_ne_zero'] with θ h0
        have hpos : 0 < |2 * sin (θ / 2)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
        have ha : |2 * sin (θ / 2)| ^ (r₀ + ε) = |2 * sin (θ / 2)| ^ r₀ * |2 * sin (θ / 2)| ^ ε :=
          rpow_add hpos r₀ ε
        have hb : |2 * sin (θ / 2)| ^ (r₀ - ε) =
            |2 * sin (θ / 2)| ^ r₀ * |2 * sin (θ / 2)| ^ (-ε) := by
          rw [sub_eq_add_neg, rpow_add hpos]
        rw [ha, hb]; ring
      rw [intervalIntegrable_iff] at hdom ⊢
      refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_uIoc fun θ _ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases h0 : |2 * sin (θ / 2)| = 0
      · rw [h0, log_zero, abs_zero, mul_zero]; positivity
      · have hpos : 0 < |2 * sin (θ / 2)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
        have hlog : |(log |2 * sin (θ / 2)|)| ≤
            (|2 * sin (θ / 2)| ^ ε + |2 * sin (θ / 2)| ^ (-ε)) / ε := by
          rw [le_div_iff₀ hε]
          have := add_one_le_exp (ε * |(log |2 * sin (θ / 2)|)|)
          linarith [abs_log_exp_le_rpow_add' hpos (r := ε)]
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
    · have hae_ne : ∀ᵐ θ : ℝ ∂volume, θ ≠ 2 * π := by rw [ae_iff]; simp
      filter_upwards [hae_ne] with θ hne hθ z _
      rw [uIoc_of_le (by positivity)] at hθ
      have hpos : 0 < 2 * sin (θ / 2) := mul_pos two_pos
        (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [lt_of_le_of_ne hθ.2 hne]))
      exact (((hasDerivAt_id z).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).mul_const
        (Complex.exp (Complex.I * μ * θ))).congr_deriv (by simp)
  have hG_ana : AnalyticOnNhd ℂ G U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
    have hΓ : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1 + w)) z :=
      (Complex.differentiableAt_Gamma (1 + z) fun k hk ↦ by
        have hre : 0 < (1 + z).re := by simp; linarith [Set.mem_ofPred_eq.mp hz]
        have : (1 + z).re = -(k : ℝ) := by rw [hk]; simp
        linarith [Nat.cast_nonneg (α := ℝ) k]).comp z (differentiableAt_id.const_add 1)
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (1 + w / 2 + μ))⁻¹) z :=
      (Complex.differentiable_one_div_Gamma _).comp z
        (((differentiableAt_id.div_const 2).const_add 1).add_const _)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (1 + w / 2 - μ))⁻¹) z :=
      (Complex.differentiable_one_div_Gamma _).comp z
        (((differentiableAt_id.div_const 2).const_add 1).sub_const _)
    exact (((hΓ.const_mul _).mul h1).mul h2).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 := (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto
        simpa only [Complex.ofReal_one] using h1.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
      · exact eventually_nhdsWithin_of_forall fun t ht heq ↦
          (Set.mem_Ioi.mp ht).ne' (Complex.ofReal_injective (by simpa using heq))
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    dsimp only [F, G]
    have heq_int : ∫ θ in (0 : ℝ)..(2 * π),
        ((2 * sin (θ / 2) : ℝ) : ℂ) ^ (t : ℂ) * Complex.exp (Complex.I * μ * θ) =
        ∫ θ in (0 : ℝ)..(2 * π),
          (((2 * sin (θ / 2)) ^ t : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ) :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [uIcc_of_le (by positivity)] at hθ
        have hnn : 0 ≤ 2 * sin (θ / 2) := mul_nonneg zero_le_two
          (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
        rw [Complex.ofReal_cpow hnn]
    rw [heq_int, integral_two_sin_half_rpow_mul_exp_two_pi_of_pos ht0 μ]
  have heq : F (l : ℂ) = G (l : ℂ) :=
    hF_ana.eqOn_of_preconnected_of_frequently_eq hG_ana
      (convex_halfSpace_re_gt (-1)).isPreconnected
      (show (1 : ℂ) ∈ U by simp [U]) hfreq (show (l : ℂ) ∈ U by simp [U, hl])
  have hcast : ∫ θ in (0 : ℝ)..(2 * π),
      ((2 * sin (θ / 2) : ℝ) : ℂ) ^ (l : ℂ) * Complex.exp (Complex.I * μ * θ) =
      ∫ θ in (0 : ℝ)..(2 * π),
        (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le (by positivity)] at hθ
      have hnn : 0 ≤ 2 * sin (θ / 2) := mul_nonneg zero_le_two
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
      rw [Complex.ofReal_cpow hnn]
  dsimp only [F, G] at heq
  rw [← hcast, heq]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

/-- Double exponential generating function for generalized log-sine integrals at $2\pi$: for all
real $|\lambda| < 1$ and $\mu \in \mathbb{R}$,
$$-\sum_{n, k \ge 0} \mathrm{Ls}_{n+k+1}^{(k)}(2\pi) \frac{\lambda^n}{n!} \frac{(i\mu)^k}{k!}
  = \frac{2\pi\,e^{i\pi\mu}\,\Gamma(1 + \lambda)}
    {\Gamma(1 + \lambda / 2 + \mu)\,\Gamma(1 + \lambda / 2 - \mu)}.$$ -/
theorem hasSum_logSine_two_pi_double_egf {l : ℝ} (hl : |l| < 1) (μ : ℝ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        -(logSine (p.1 + p.2 + 1) p.2 (2 * π) : ℂ) * (l : ℂ) ^ p.1 / (p.1.factorial : ℂ) *
          (Complex.I * μ) ^ p.2 / (p.2.factorial : ℂ))
      (2 * π * Complex.exp (Complex.I * π * μ) * Complex.Gamma (1 + l) /
        (Complex.Gamma (1 + l / 2 + μ) * Complex.Gamma (1 + l / 2 - μ))) := by
  have h := hasSum_logSine_double_egf hl μ (2 * π)
  rw [← integral_two_sin_half_rpow_mul_exp_two_pi (by linarith [neg_abs_le l]) μ]
  have hint_eq : ∫ θ in (0 : ℝ)..(2 * π),
      ((|2 * sin (θ / 2)| ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ) =
      ∫ θ in (0 : ℝ)..(2 * π),
        (((2 * sin (θ / 2)) ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le (by positivity)] at hθ
      have hnn : 0 ≤ 2 * sin (θ / 2) := mul_nonneg zero_le_two
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
      rw [abs_of_nonneg hnn]
  exact hint_eq ▸ h

end Real

namespace Complex

/-! ### Divided exponential difference power series -/

/-- Bivariate Beta-weighted power series for the divided exponential difference: for all
$x, y \in \mathbb{C}$ with $x \ne y$,
$$\sum_{m, k \ge 0} B(m + 1, k + 1) \frac{x^m}{m!} \frac{y^k}{k!}
  = \frac{e^x - e^y}{x - y}.$$ -/
theorem hasSum_exp_sub_exp_div_sub {x y : ℂ} (hxy : x ≠ y) :
    HasSum
      (fun p : ℕ × ℕ ↦
        (ProbabilityTheory.beta (p.1 + 1) (p.2 + 1) : ℂ) *
          (x ^ p.1 / (p.1.factorial : ℂ)) * (y ^ p.2 / (p.2.factorial : ℂ)))
      ((Complex.exp x - Complex.exp y) / (x - y)) := by
  let F : ℕ × ℕ → ℝ → ℂ := fun p t ↦
    ((t ^ p.1 * (1 - t) ^ p.2 : ℝ) : ℂ) *
      ((x ^ p.1 / (p.1.factorial : ℂ)) * (y ^ p.2 / (p.2.factorial : ℂ)))
  let B : ℕ × ℕ → ℝ → ℝ := fun p _ ↦
    ‖x‖ ^ p.1 / (p.1.factorial : ℝ) * (‖y‖ ^ p.2 / (p.2.factorial : ℝ))
  have hreal_exp (r : ℝ) : HasSum (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
    simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) r
  have hB_hasSum : HasSum (fun p : ℕ × ℕ ↦ B p 0) (Real.exp ‖x‖ * Real.exp ‖y‖) :=
    (hreal_exp ‖x‖).mul (hreal_exp ‖y‖)
      ((hreal_exp ‖x‖).summable.mul_of_nonneg (hreal_exp ‖y‖).summable
        (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  have hF_meas (p : ℕ × ℕ) : AEStronglyMeasurable (F p) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    (by fun_prop : Continuous (F p)).aestronglyMeasurable
  have hF_bound (p : ℕ × ℕ) : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ‖F p t‖ ≤ B p t := by
    filter_upwards with t ht
    rw [uIoc_of_le zero_le_one] at ht
    dsimp only [F, B]
    have ht1 : |t ^ p.1 * (1 - t) ^ p.2| ≤ 1 := by
      have h1 : t ^ p.1 ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have h2 : (1 - t) ^ p.2 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (by linarith [ht.2]) _))]
      nlinarith [pow_nonneg ht.1.le p.1, pow_nonneg (show 0 ≤ 1 - t by linarith [ht.2]) p.2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_div, norm_pow,
      norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) ht1
  have hlim : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      HasSum (fun p : ℕ × ℕ ↦ F p t) (Complex.exp ((t : ℂ) * x + (1 - (t : ℂ)) * y)) := by
    filter_upwards with t _
    have h1 : HasSum (fun m : ℕ ↦ ((t : ℂ) * x) ^ m / (m.factorial : ℂ))
        (Complex.exp ((t : ℂ) * x)) := by
      simpa only [← Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) ((t : ℂ) * x)
    have h2 : HasSum (fun k : ℕ ↦ ((1 - (t : ℂ)) * y) ^ k / (k.factorial : ℂ))
        (Complex.exp ((1 - (t : ℂ)) * y)) := by
      simpa only [← Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) ((1 - (t : ℂ)) * y)
    have hs1 : Summable fun m : ℕ ↦ ‖((t : ℂ) * x) ^ m / (m.factorial : ℂ)‖ :=
      (hreal_exp (|t| * ‖x‖)).summable.congr fun m ↦ by simp [mul_pow]
    have hs2 : Summable fun k : ℕ ↦ ‖((1 - (t : ℂ)) * y) ^ k / (k.factorial : ℂ)‖ :=
      (hreal_exp (|1 - t| * ‖y‖)).summable.congr fun k ↦ by
        simp only [norm_div, norm_pow, norm_mul, Complex.norm_natCast, mul_pow]
        rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs]
    have hprod := h1.mul h2 (Summable.of_norm (by
      simpa [norm_mul] using hs1.mul_of_nonneg hs2 (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)))
    rw [← Complex.exp_add] at hprod
    exact hprod.congr_fun fun p ↦ by dsimp only [F]; rw [mul_pow, mul_pow]; push_cast; ring
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas hF_bound
    (ae_of_all _ fun _ _ ↦ hB_hasSum.summable)
    (by dsimp only [B]; exact intervalIntegrable_const) hlim
  have hint_rhs : ∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * x + (1 - (t : ℂ)) * y) =
      (Complex.exp x - Complex.exp y) / (x - y) := by
    have heq : (fun t : ℝ ↦ Complex.exp ((t : ℂ) * x + (1 - (t : ℂ)) * y)) =
        fun t : ℝ ↦ Complex.exp y * Complex.exp ((x - y) * (t : ℂ)) := by
      funext t; rw [← Complex.exp_add]; congr 1; ring
    rw [heq, intervalIntegral.integral_const_mul,
      integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) (sub_ne_zero.mpr hxy)]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [← mul_div_assoc, mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
  rw [hint_rhs] at hmain
  refine hmain.congr_fun fun p ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  have hbeta : ∫ t in (0 : ℝ)..1, t ^ p.1 * (1 - t) ^ p.2 =
      ProbabilityTheory.beta (p.1 + 1) (p.2 + 1) := by
    have h := TauCeti.integral_rpow_mul_one_sub_rpow
      (show (0 : ℝ) < (p.1 : ℝ) + 1 by positivity) (show (0 : ℝ) < (p.2 : ℝ) + 1 by positivity)
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using h
  rw [hbeta]; ring

end Complex
