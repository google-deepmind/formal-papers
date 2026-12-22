module

public import PaperLib.Analysis.SpecialFunctions.LogSine
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.ZetaValues

/-!
# Generating Functions and Recurrences for Log-Sine and Log-Sine-Cosine Integrals

This module develops the Euler-Beta and Gamma exponential generating functions for the basic
log-sine integrals $\mathrm{Ls}_n(\pi)$, log-sine-cosine integrals $\mathrm{Lsc}_{j,k}(\pi)$,
and generalized log-sine integrals $\mathrm{Ls}_n^{(k)}(\tau)$, together with the recurrence for
$\mathrm{Ls}_n(\pi)$ in terms of alternating zeta values $\alpha(m) = (1 - 2^{1-m})\zeta(m)$.

## Main declarations

* `Real.integral_two_sin_half_rpow_mul_two_cos_half_rpow`: Euler Beta evaluation of
  $\int_0^\pi (2 \sin(\theta / 2))^x (2 \cos(\theta / 2))^y\,d\theta$ for $x, y > -1$.
* `Real.integral_two_sin_half_rpow_pi`, `Real.hasSum_logSine_pi_egf`: integral and exponential
  generating function for $\mathrm{Ls}_{m+1}(\pi)$.
* `Real.hasSum_logSine_double_egf`: double exponential generating function for
  $\mathrm{Ls}_{n+k+1}^{(k)}(\tau)$.
* `Real.hasSum_logSineCosine_pi_egf`: double exponential generating function for
  $\mathrm{Lsc}_{m+1,n+1}(\pi)$.
* `Real.logSine_one_pi`, `Real.logSine_two_pi`, `Real.logSine_pi_recurrence`: explicit values
  $\mathrm{Ls}_1(\pi) = -\pi$, $\mathrm{Ls}_2(\pi) = 0$, and the recurrence relating
  $\mathrm{Ls}_{n+2}(\pi)$ to $\alpha(m) = (1 - 2^{1-m})\zeta(m)$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Real

/-! ### Euler Beta integral for $(2 \sin(\theta / 2))^x (2 \cos(\theta / 2))^y$ on $[0, \pi]$ -/

/-- Euler Beta integral evaluation on $[0, \pi]$: for all real $x > -1$ and $y > -1$,
$$\int_0^\pi \left(2 \sin \frac{\theta}{2}\right)^x \left(2 \cos \frac{\theta}{2}\right)^y d\theta
  = 2^{x + y} \frac{\Gamma\left(\frac{1 + x}{2}\right) \Gamma\left(\frac{1 + y}{2}\right)}
    {\Gamma\left(1 + \frac{x + y}{2}\right)}.$$ -/
theorem integral_two_sin_half_rpow_mul_two_cos_half_rpow {x y : ℝ} (hx : -1 < x) (hy : -1 < y) :
    ∫ θ in (0 : ℝ)..π, (2 * sin (θ / 2)) ^ x * (2 * cos (θ / 2)) ^ y =
      2 ^ (x + y) * Gamma ((1 + x) / 2) * Gamma ((1 + y) / 2) / Gamma (1 + (x + y) / 2) := by
  have ha : 0 < (1 + x) / 2 := by linarith
  have hb : 0 < (1 + y) / 2 := by linarith
  let ψ : ℝ → ℝ := fun θ ↦ sin (θ / 2) ^ 2
  have hψ_deriv : ∀ θ ∈ Ioo (0 : ℝ) π,
      HasDerivWithinAt ψ (sin (θ / 2) * cos (θ / 2)) (Ioo 0 π) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ sin (u / 2)) (cos (θ / 2) / 2) θ := by
      have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) θ := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id θ).div_const 2
      have hc := (hasDerivAt_sin (θ / 2)).comp θ hdiv
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact ((h1.pow 2).congr_deriv (by ring)).hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioo (0 : ℝ) π) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hs1 : 0 ≤ sin (θ₁ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ₁.1])
      (by linarith [hθ₁.2, pi_pos])
    have hs2 : 0 ≤ sin (θ₂ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ₂.1])
      (by linarith [hθ₂.2, pi_pos])
    have hsq : sin (θ₁ / 2) = sin (θ₂ / 2) := by
      have h := congrArg sqrt heq; rwa [sqrt_sq hs1, sqrt_sq hs2] at h
    have hinj := strictMonoOn_sin.injOn ⟨by linarith [hθ₁.1, pi_pos], by linarith [hθ₁.2]⟩
      ⟨by linarith [hθ₂.1, pi_pos], by linarith [hθ₂.2]⟩ hsq
    linarith
  have hψ_img : ψ '' Ioo (0 : ℝ) π = Ioo (0 : ℝ) 1 := by
    ext t; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hsin : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
        (by linarith [hθ.2, pi_pos])
      have hcos : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩
      exact ⟨sq_pos_of_pos hsin, by nlinarith [sin_sq_add_cos_sq (θ / 2), sq_pos_of_pos hcos]⟩
    · intro ht
      refine ⟨2 * arcsin (sqrt t), ?_, ?_⟩
      · have hsqrt_lt : sqrt t < 1 := by rw [sqrt_lt' zero_lt_one]; linarith [ht.2]
        have ha1 : 0 < arcsin (sqrt t) := arcsin_pos.mpr (sqrt_pos.mpr ht.1)
        have ha2 : arcsin (sqrt t) < π / 2 := by
          rw [← arcsin_one]
          exact strictMonoOn_arcsin ⟨by linarith [sqrt_nonneg t], by linarith⟩
            ⟨by norm_num, by norm_num⟩ hsqrt_lt
        exact ⟨by linarith, by linarith⟩
      · dsimp only [ψ]
        rw [mul_div_cancel_left₀ _ two_ne_zero, sin_arcsin (by linarith [sqrt_nonneg t])
          (by rw [sqrt_le_one]; exact ht.2.le), sq_sqrt ht.1.le]
  let g : ℝ → ℝ := fun t ↦ t ^ ((1 + x) / 2 - 1) * (1 - t) ^ ((1 + y) / 2 - 1)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj g
  rw [hψ_img] at hcov
  have hbeta : ∫ t in Ioo (0 : ℝ) 1, g t = ProbabilityTheory.beta ((1 + x) / 2) ((1 + y) / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
  have hpt : Set.EqOn (fun θ ↦ (2 * sin (θ / 2)) ^ x * (2 * cos (θ / 2)) ^ y)
      (fun θ ↦ 2 ^ (x + y) * (|sin (θ / 2) * cos (θ / 2)| • g (ψ θ))) (Ioo 0 π) := by
    intro θ hθ
    have hsin : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2, pi_pos])
    have hcos : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩
    have h1sub : 1 - sin (θ / 2) ^ 2 = cos (θ / 2) ^ 2 := by linarith [sin_sq_add_cos_sq (θ / 2)]
    dsimp only [g, ψ]
    rw [smul_eq_mul, abs_of_pos (mul_pos hsin hcos), h1sub,
      ← rpow_natCast (sin (θ / 2)) 2, ← rpow_natCast (cos (θ / 2)) 2,
      ← rpow_mul hsin.le, ← rpow_mul hcos.le,
      mul_rpow zero_le_two hsin.le, mul_rpow zero_le_two hcos.le, rpow_add two_pos]
    have hs : sin (θ / 2) * sin (θ / 2) ^ (((2 : ℕ) : ℝ) * ((1 + x) / 2 - 1)) =
        sin (θ / 2) ^ x := by
      calc
        sin (θ / 2) * sin (θ / 2) ^ (((2 : ℕ) : ℝ) * ((1 + x) / 2 - 1))
            = sin (θ / 2) ^ (1 : ℝ) * sin (θ / 2) ^ (((2 : ℕ) : ℝ) * ((1 + x) / 2 - 1)) := by
              rw [rpow_one]
        _ = sin (θ / 2) ^ x := by rw [← rpow_add hsin]; congr 1; push_cast; ring
    have hc : cos (θ / 2) * cos (θ / 2) ^ (((2 : ℕ) : ℝ) * ((1 + y) / 2 - 1)) =
        cos (θ / 2) ^ y := by
      calc
        cos (θ / 2) * cos (θ / 2) ^ (((2 : ℕ) : ℝ) * ((1 + y) / 2 - 1))
            = cos (θ / 2) ^ (1 : ℝ) * cos (θ / 2) ^ (((2 : ℕ) : ℝ) * ((1 + y) / 2 - 1)) := by
              rw [rpow_one]
        _ = cos (θ / 2) ^ y := by rw [← rpow_add hcos]; congr 1; push_cast; ring
    rw [← hs, ← hc]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul, ← hcov, hbeta,
    ProbabilityTheory.beta, show (1 + x) / 2 + (1 + y) / 2 = 1 + (x + y) / 2 by ring]
  ring

/-- Integral form of the basic log-sine generating function at $\pi$: for every $\lambda > -1$,
$$\int_0^\pi \left(2 \sin \frac{\theta}{2}\right)^\lambda d\theta
  = \frac{\pi\,\Gamma(1 + \lambda)}{\Gamma(1 + \lambda / 2)^2}.$$ -/
theorem integral_two_sin_half_rpow_pi {l : ℝ} (hl : -1 < l) :
    ∫ θ in (0 : ℝ)..π, (2 * sin (θ / 2)) ^ l = π * Gamma (1 + l) / (Gamma (1 + l / 2)) ^ 2 := by
  have h := integral_two_sin_half_rpow_mul_two_cos_half_rpow hl (by norm_num : (-1 : ℝ) < 0)
  simp only [rpow_zero, mul_one, add_zero] at h
  rw [h, Gamma_one_half_eq]
  have hdup := Gamma_mul_Gamma_add_half ((1 + l) / 2)
  rw [show (1 + l) / 2 + 1 / 2 = 1 + l / 2 by ring, show 2 * ((1 + l) / 2) = 1 + l by ring,
    show 1 - (1 + l) = -l by ring, rpow_neg zero_le_two] at hdup
  have hGpos : 0 < Gamma (1 + l / 2) := Gamma_pos_of_pos (by linarith)
  have h2pos : (0 : ℝ) < 2 ^ l := rpow_pos_of_pos two_pos l
  have hmul : 2 ^ l * Gamma ((1 + l) / 2) * Gamma (1 + l / 2) = Gamma (1 + l) * √π := by
    calc
      2 ^ l * Gamma ((1 + l) / 2) * Gamma (1 + l / 2)
          = 2 ^ l * (Gamma ((1 + l) / 2) * Gamma (1 + l / 2)) := by ring
      _ = 2 ^ l * (Gamma (1 + l) * ((2 : ℝ) ^ l)⁻¹ * √π) := by rw [hdup]
      _ = Gamma (1 + l) * √π := by field_simp [h2pos.ne']
  rw [show 1 + l / 2 = (2 + l) / 2 by ring] at hGpos hmul ⊢
  field_simp [hGpos.ne']
  calc
    2 ^ l * Gamma ((1 + l) / 2) * √π * Gamma ((2 + l) / 2)
        = (2 ^ l * Gamma ((1 + l) / 2) * Gamma ((2 + l) / 2)) * √π := by ring
    _ = Gamma (1 + l) * (√π * √π) := by rw [hmul]; ring
    _ = π * Gamma (1 + l) := by rw [mul_self_sqrt pi_pos.le, mul_comm]

/-! ### Exponential generating functions via dominated convergence -/

private lemma abs_log_exp_le_rpow_add {y : ℝ} (hy : 0 < y) {r : ℝ} :
    exp (r * |log y|) ≤ y ^ r + y ^ (-r) := by
  rcases le_or_gt 1 y with hy1 | hy1
  · rw [abs_of_nonneg (log_nonneg hy1), mul_comm, ← rpow_def_of_pos hy]
    linarith [rpow_nonneg hy.le (-r)]
  · rw [abs_of_nonpos (log_nonpos hy.le hy1.le),
      show r * -log y = log y * (-r) by ring, ← rpow_def_of_pos hy]
    linarith [rpow_nonneg hy.le r]

private lemma hasSum_real_exp_series (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (exp x) := by
  simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

private lemma intervalIntegrable_exp_mul_abs_log_two_sin {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ exp (r * |(log |2 * sin (θ / 2)|)|)) volume a b := by
  have hdom : IntervalIntegrable
      (fun θ : ℝ ↦ |2 * sin (θ / 2)| ^ r + |2 * sin (θ / 2)| ^ (-r) + 1) volume a b :=
    ((intervalIntegrable_abs_two_mul_sin_half_rpow (by linarith) a b).add
      (intervalIntegrable_abs_two_mul_sin_half_rpow (by linarith) a b)).add intervalIntegrable_const
  rw [intervalIntegrable_iff] at hdom ⊢
  refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable
    (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  by_cases h0 : |2 * sin (θ / 2)| = 0
  · rw [h0, log_zero, abs_zero, mul_zero, exp_zero]
    linarith [rpow_nonneg (le_refl (0 : ℝ)) r, rpow_nonneg (le_refl (0 : ℝ)) (-r)]
  · linarith [abs_log_exp_le_rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) (r := r)]

private lemma ae_abs_two_mul_sin_half_ne_zero : ∀ᵐ θ : ℝ ∂volume, |2 * sin (θ / 2)| ≠ 0 := by
  have hsub : {θ : ℝ | sin (θ / 2) = 0} ⊆ Set.range (fun k : ℤ ↦ 2 * (k : ℝ) * π) := by
    intro θ hθ
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp (Set.mem_ofPred_eq.mp hθ)
    exact ⟨k, by linarith⟩
  have hmeas0 : volume {θ : ℝ | sin (θ / 2) = 0} = 0 :=
    ((Set.countable_range _).mono hsub).measure_zero volume
  rw [ae_iff, show {θ : ℝ | ¬ |2 * sin (θ / 2)| ≠ 0} = {θ : ℝ | sin (θ / 2) = 0} by ext; simp]
  exact hmeas0

/-- Double exponential generating series for generalized log-sine integrals on any interval
$[0, \tau]$: for all real $|\lambda| < 1$, $\mu \in \mathbb{R}$, and $\tau \in \mathbb{R}$,
$$-\sum_{n, k \ge 0} \mathrm{Ls}_{n+k+1}^{(k)}(\tau) \frac{\lambda^n}{n!} \frac{(i\mu)^k}{k!}
  = \int_0^\tau \left|2 \sin \frac{\theta}{2}\right|^\lambda e^{i\mu\theta}\,d\theta.$$ -/
theorem hasSum_logSine_double_egf {l : ℝ} (hl : |l| < 1) (μ τ : ℝ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        -(logSine (p.1 + p.2 + 1) p.2 τ : ℂ) * (l : ℂ) ^ p.1 / (p.1.factorial : ℂ) *
          (Complex.I * μ) ^ p.2 / (p.2.factorial : ℂ))
      (∫ θ in (0 : ℝ)..τ, ((|2 * sin (θ / 2)| ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ)) := by
  let F : ℕ × ℕ → ℝ → ℂ := fun p θ ↦
    ((θ ^ p.2 * (log |2 * sin (θ / 2)|) ^ p.1 : ℝ) : ℂ) *
      ((l : ℂ) ^ p.1 / (p.1.factorial : ℂ) * ((Complex.I * μ) ^ p.2 / (p.2.factorial : ℂ)))
  let B : ℕ × ℕ → ℝ → ℝ := fun p θ ↦
    (|l| * |(log |2 * sin (θ / 2)|)|) ^ p.1 / (p.1.factorial : ℝ) *
      ((|μ| * |θ|) ^ p.2 / (p.2.factorial : ℝ))
  have hF_meas (p : ℕ × ℕ) : AEStronglyMeasurable (F p) (volume.restrict (uIoc 0 τ)) :=
    ((by fun_prop : Measurable _).mul measurable_const).aestronglyMeasurable
  have hF_bound (p : ℕ × ℕ) : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 τ → ‖F p θ‖ ≤ B p θ := by
    filter_upwards with θ _
    dsimp only [F, B]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
      norm_mul, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, Complex.norm_natCast, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow]
    ring_nf; exact le_rfl
  have hB_hasSum (θ : ℝ) : HasSum (fun p : ℕ × ℕ ↦ B p θ)
      (exp (|l| * |(log |2 * sin (θ / 2)|)|) * exp (|μ| * |θ|)) :=
    (hasSum_real_exp_series _).mul (hasSum_real_exp_series _)
      ((hasSum_real_exp_series _).summable.mul_of_nonneg (hasSum_real_exp_series _).summable
        (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  have hB_int : IntervalIntegrable (fun θ : ℝ ↦ ∑' p : ℕ × ℕ, B p θ) volume 0 τ := by
    rw [show (fun θ : ℝ ↦ ∑' p : ℕ × ℕ, B p θ) =
        fun θ : ℝ ↦ exp (|l| * |(log |2 * sin (θ / 2)|)|) * exp (|μ| * |θ|) from
      funext fun θ ↦ (hB_hasSum θ).tsum_eq]
    exact (intervalIntegrable_exp_mul_abs_log_two_sin (abs_nonneg l) hl 0 τ).mul_continuousOn
      (by fun_prop)
  have hlim : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 τ →
      HasSum (fun p : ℕ × ℕ ↦ F p θ)
        (((|2 * sin (θ / 2)| ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * μ * θ)) := by
    filter_upwards [ae_abs_two_mul_sin_half_ne_zero] with θ hθ _
    have hpos : 0 < |2 * sin (θ / 2)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hθ)
    have h1 : HasSum (fun n : ℕ ↦ ((l : ℂ) * (log |2 * sin (θ / 2)| : ℂ)) ^ n / (n.factorial : ℂ))
        (Complex.exp ((l : ℂ) * (log |2 * sin (θ / 2)| : ℂ))) := by
      simpa only [← Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) ((l : ℂ) * (log |2 * sin (θ / 2)| : ℂ))
    have h2 : HasSum (fun k : ℕ ↦ (Complex.I * μ * θ) ^ k / (k.factorial : ℂ))
        (Complex.exp (Complex.I * μ * θ)) := by
      simpa only [← Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (Complex.I * μ * θ)
    have hsum1 : Summable fun n : ℕ ↦
        ‖((l : ℂ) * (log |2 * sin (θ / 2)| : ℂ)) ^ n / (n.factorial : ℂ)‖ :=
      (hasSum_real_exp_series (|l| * |(log |2 * sin (θ / 2)|)|)).summable.congr fun n ↦ by simp
    have hsum2 : Summable fun k : ℕ ↦ ‖(Complex.I * μ * θ) ^ k / (k.factorial : ℂ)‖ :=
      (hasSum_real_exp_series (|μ| * |θ|)).summable.congr fun k ↦ by simp
    have hprod := h1.mul h2 (Summable.of_norm (by
      simpa [norm_mul] using hsum1.mul_of_nonneg hsum2 (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)))
    have hexp_rpow : Complex.exp ((l : ℂ) * (log |2 * sin (θ / 2)| : ℂ)) =
        ((|2 * sin (θ / 2)| ^ l : ℝ) : ℂ) := by
      rw [rpow_def_of_pos hpos, Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]
    rw [hexp_rpow] at hprod
    exact hprod.congr_fun fun p ↦ by dsimp only [F]; push_cast; ring
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas hF_bound
    (ae_of_all _ fun θ _ ↦ (hB_hasSum θ).summable) hB_int hlim
  refine hmain.congr_fun fun p ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, logSine_def,
    show p.1 + p.2 + 1 - 1 - p.2 = p.1 by omega]
  push_cast; ring

/-- Exponential generating function for basic log-sine integrals at $\pi$: for every
$|\lambda| < 1$,
$$-\sum_{m=0}^\infty \mathrm{Ls}_{m+1}(\pi) \frac{\lambda^m}{m!}
  = \frac{\pi\,\Gamma(1 + \lambda)}{\Gamma(1 + \lambda / 2)^2}.$$ -/
theorem hasSum_logSine_pi_egf {l : ℝ} (hl : |l| < 1) :
    HasSum (fun m : ℕ ↦ -logSine (m + 1) 0 π * l ^ m / (m.factorial : ℝ))
      (π * Gamma (1 + l) / (Gamma (1 + l / 2)) ^ 2) := by
  have hre := Complex.hasSum_re (hasSum_logSine_double_egf hl 0 π)
  have hrhs : (∫ θ in (0 : ℝ)..π,
      ((|2 * sin (θ / 2)| ^ l : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℝ) * θ)).re =
      π * Gamma (1 + l) / (Gamma (1 + l / 2)) ^ 2 := by
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_ofReal, Complex.ofReal_re]
    rw [← integral_two_sin_half_rpow_pi (by linarith [neg_abs_le l])]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le pi_pos.le] at hθ
    rw [abs_of_nonneg (mul_nonneg zero_le_two
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])))]
  rw [hrhs] at hre
  have hsub : HasSum (fun p : {p : ℕ × ℕ // p.2 = 0} ↦
      (-(logSine (p.val.1 + p.val.2 +
          1) p.val.2 π : ℂ) * (l : ℂ) ^ p.val.1 / (p.val.1.factorial : ℂ) *
        (Complex.I * (0 : ℝ)) ^ p.val.2 / (p.val.2.factorial : ℂ)).re)
      (π * Gamma (1 + l) / (Gamma (1 + l / 2)) ^ 2) := by
    refine (hasSum_subtype_iff_of_support_subset (s := {p : ℕ × ℕ | p.2 = 0}) ?_).mpr hre
    intro p hp; simp only [Function.mem_support, ne_eq] at hp
    by_contra hne; simp only [Set.mem_ofPred_eq] at hne
    exact hp (by simp [zero_pow hne])
  let e : ℕ ≃ {p : ℕ × ℕ // p.2 = 0} :=
    ⟨fun n ↦ ⟨(n, 0), rfl⟩, fun p ↦ p.val.1, fun _ ↦ rfl, fun ⟨⟨_, _⟩, hk⟩ ↦ by cases hk; rfl⟩
  exact (e.hasSum_iff.mpr hsub).congr_fun fun m ↦ by
    dsimp only [Function.comp_apply, e]
    simp [Complex.ofReal_zero, ← Complex.ofReal_pow]

/-- Double exponential generating function for log-sine-cosine integrals at $\pi$: for all
$|x| < 1$ and $|y| < 1$,
$$-\sum_{m, n \ge 0} \mathrm{Lsc}_{m+1, n+1}(\pi) \frac{x^m}{m!} \frac{y^n}{n!}
  = 2^{x + y} \frac{\Gamma\left(\frac{1 + x}{2}\right) \Gamma\left(\frac{1 + y}{2}\right)}
    {\Gamma\left(1 + \frac{x + y}{2}\right)}.$$ -/
theorem hasSum_logSineCosine_pi_egf {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    HasSum
      (fun p : ℕ × ℕ ↦
        -logSineCosine (p.1 + 1) (p.2 + 1) π * x ^ p.1 / (p.1.factorial : ℝ) *
          y ^ p.2 / (p.2.factorial : ℝ))
      (2 ^ (x + y) * Gamma ((1 + x) / 2) * Gamma ((1 + y) / 2) / Gamma (1 + (x + y) / 2)) := by
  let F : ℕ × ℕ → ℝ → ℝ := fun p θ ↦
    (log |2 * sin (θ / 2)|) ^ p.1 * (log |2 * cos (θ / 2)|) ^ p.2 *
      (x ^ p.1 / (p.1.factorial : ℝ) * (y ^ p.2 / (p.2.factorial : ℝ)))
  let B : ℕ × ℕ → ℝ → ℝ := fun p θ ↦
    (|x| * |(log |2 * sin (θ / 2)|)|) ^ p.1 / (p.1.factorial : ℝ) *
      ((|y| * |(log |2 * cos (θ / 2)|)|) ^ p.2 / (p.2.factorial : ℝ))
  have hF_meas (p : ℕ × ℕ) : AEStronglyMeasurable (F p) (volume.restrict (uIoc 0 π)) :=
    (by fun_prop : Measurable (F p)).aestronglyMeasurable
  have hF_bound (p : ℕ × ℕ) : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 π → ‖F p θ‖ ≤ B p θ := by
    filter_upwards with θ _
    dsimp only [F, B]
    have h1 : ‖(log |2 * sin (θ / 2)|) ^ p.1‖ = |(log |2 * sin (θ / 2)|)| ^ p.1 := by
      rw [Real.norm_eq_abs, abs_pow]
    have h2 : ‖(log |2 * cos (θ / 2)|) ^ p.2‖ = |(log |2 * cos (θ / 2)|)| ^ p.2 := by
      rw [Real.norm_eq_abs, abs_pow]
    have h3 : ‖x ^ p.1 / (p.1.factorial : ℝ)‖ = |x| ^ p.1 / (p.1.factorial : ℝ) := by simp
    have h4 : ‖y ^ p.2 / (p.2.factorial : ℝ)‖ = |y| ^ p.2 / (p.2.factorial : ℝ) := by simp
    rw [norm_mul, norm_mul, norm_mul, h1, h2, h3, h4, mul_pow, mul_pow]
    ring_nf; exact le_rfl
  have hB_hasSum (θ : ℝ) : HasSum (fun p : ℕ × ℕ ↦ B p θ)
      (exp (|x| * |(log |2 * sin (θ / 2)|)|) * exp (|y| * |(log |2 * cos (θ / 2)|)|)) :=
    (hasSum_real_exp_series _).mul (hasSum_real_exp_series _)
      ((hasSum_real_exp_series _).summable.mul_of_nonneg (hasSum_real_exp_series _).summable
        (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  have hB_int : IntervalIntegrable (fun θ : ℝ ↦ ∑' p : ℕ × ℕ, B p θ) volume 0 π := by
    rw [show (fun θ : ℝ ↦ ∑' p : ℕ × ℕ, B p θ) = fun θ : ℝ ↦
        exp (|x| * |(log |2 * sin (θ / 2)|)|) * exp (|y| * |(log |2 * cos (θ / 2)|)|) from
      funext fun θ ↦ (hB_hasSum θ).tsum_eq, intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le]
    have hsin_int : IntegrableOn (fun θ : ℝ ↦ |2 * sin (θ / 2)| ^ (-|x|)) (Ioo 0 π) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).mp
        (intervalIntegrable_abs_two_mul_sin_half_rpow (by linarith) 0 π)
    have hcos_int : IntegrableOn (fun θ : ℝ ↦ |2 * cos (θ / 2)| ^ (-|y|)) (Ioo 0 π) volume := by
      have h := (intervalIntegrable_abs_two_mul_sin_half_rpow (by linarith : -1 < -|y|)
        (0 + π) (π + π)).comp_add_right π
      rw [add_sub_cancel_right, add_sub_cancel_right,
        intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le] at h
      exact h.congr_fun (fun θ _ ↦ by dsimp only; rw [add_div, sin_add_pi_div_two])
        measurableSet_Ioo
    let M₁ : ℝ := 2 ^ |x| + (2 * sin (π / 4)) ^ (-|x|)
    let M₂ : ℝ := 2 ^ |y| + (2 * cos (π / 4)) ^ (-|y|)
    have hsp : 0 < 2 * sin (π / 4) := by rw [sin_pi_div_four]; positivity
    have hcp : 0 < 2 * cos (π / 4) := by rw [cos_pi_div_four]; positivity
    have hM1 : 0 ≤ M₁ := by dsimp only [M₁]; positivity
    have hM2 : 0 ≤ M₂ := by dsimp only [M₂]; positivity
    have hdom : IntegrableOn
        (fun θ : ℝ ↦ (2 ^ |x| + |2 * sin (θ / 2)| ^ (-|x|)) * M₂ +
          M₁ * (2 ^ |y| + |2 * cos (θ / 2)| ^ (-|y|))) (Ioo 0 π) volume :=
      (((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add hsin_int).mul_const M₂).add
        (((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add hcos_int).const_mul M₁)
    refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦ ?_)
    have hsin : 0 < 2 * sin (θ / 2) := mul_pos two_pos
      (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos]))
    have hcos : 0 < 2 * cos (θ / 2) := mul_pos two_pos
      (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩)
    have hs_le : |2 * sin (θ / 2)| ^ |x| ≤ 2 ^ |x| := by
      rw [abs_of_pos hsin]
      exact rpow_le_rpow hsin.le (by linarith [sin_le_one (θ / 2)]) (abs_nonneg x)
    have hc_le : |2 * cos (θ / 2)| ^ |y| ≤ 2 ^ |y| := by
      rw [abs_of_pos hcos]
      exact rpow_le_rpow hcos.le (by linarith [cos_le_one (θ / 2)]) (abs_nonneg y)
    have hb1 : exp (|x| * |(log |2 * sin (θ / 2)|)|) ≤ 2 ^ |x| + |2 * sin (θ / 2)| ^ (-|x|) := by
      linarith [abs_log_exp_le_rpow_add (abs_pos.mpr hsin.ne') (r := |x|)]
    have hb2 : exp (|y| * |(log |2 * cos (θ / 2)|)|) ≤ 2 ^ |y| + |2 * cos (θ / 2)| ^ (-|y|) := by
      linarith [abs_log_exp_le_rpow_add (abs_pos.mpr hcos.ne') (r := |y|)]
    rw [Real.norm_of_nonneg (by positivity)]
    rcases le_or_gt θ (π / 2) with hle | hgt
    · have hcos_ge : 2 * cos (π / 4) ≤ |2 * cos (θ / 2)| := by
        rw [abs_of_pos hcos]
        linarith [strictAntiOn_cos.antitoneOn
          (show θ / 2 ∈ Icc 0 π from ⟨by linarith [hθ.1], by linarith [hθ.2, pi_pos]⟩)
          (show π / 4 ∈ Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩) (by linarith)]
      have hcr := rpow_le_rpow_of_nonpos hcp hcos_ge (neg_nonpos.mpr (abs_nonneg y))
      exact (mul_le_mul hb1 (by dsimp only [M₂]; linarith) (exp_pos _).le (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hsin_ge : 2 * sin (π / 4) ≤ |2 * sin (θ / 2)| := by
        rw [abs_of_pos hsin]
        linarith [strictMonoOn_sin.monotoneOn
          (show π / 4 ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
          (show θ / 2 ∈ Icc (-(π / 2)) (π / 2) from
            ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩) (by linarith)]
      have hsr := rpow_le_rpow_of_nonpos hsp hsin_ge (neg_nonpos.mpr (abs_nonneg x))
      exact (mul_le_mul (by dsimp only [M₁]; linarith) hb2 (exp_pos _).le hM1).trans
        (le_add_of_nonneg_left (by positivity))
  have hlim : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 π →
      HasSum (fun p : ℕ × ℕ ↦ F p θ) ((2 * sin (θ / 2)) ^ x * (2 * cos (θ / 2)) ^ y) := by
    have hae_ne : ∀ᵐ θ : ℝ ∂volume, θ ≠ π := by rw [ae_iff]; simp
    filter_upwards [hae_ne] with θ hne hθ
    rw [uIoc_of_le pi_pos.le] at hθ
    have hlt : θ < π := lt_of_le_of_ne hθ.2 hne
    have hsin : 0 < 2 * sin (θ / 2) := mul_pos two_pos
      (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hlt, pi_pos]))
    have hcos : 0 < 2 * cos (θ / 2) := mul_pos two_pos
      (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hlt]⟩)
    have h1 := hasSum_real_exp_series (x * log (2 * sin (θ / 2)))
    have h2 := hasSum_real_exp_series (y * log (2 * cos (θ / 2)))
    have hs1 : Summable fun n : ℕ ↦ ‖(x * log (2 * sin (θ / 2))) ^ n / (n.factorial : ℝ)‖ :=
      (hasSum_real_exp_series (|x| * |log (2 * sin (θ / 2))|)).summable.congr fun n ↦ by simp
    have hs2 : Summable fun k : ℕ ↦ ‖(y * log (2 * cos (θ / 2))) ^ k / (k.factorial : ℝ)‖ :=
      (hasSum_real_exp_series (|y| * |log (2 * cos (θ / 2))|)).summable.congr fun k ↦ by simp
    have hprod := h1.mul h2 (Summable.of_norm (by
      simpa [norm_mul] using hs1.mul_of_nonneg hs2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)))
    have hr1 : exp (x * log (2 * sin (θ / 2))) = (2 * sin (θ / 2)) ^ x := by
      rw [rpow_def_of_pos hsin, mul_comm]
    have hr2 : exp (y * log (2 * cos (θ / 2))) = (2 * cos (θ / 2)) ^ y := by
      rw [rpow_def_of_pos hcos, mul_comm]
    rw [hr1, hr2] at hprod
    exact hprod.congr_fun fun p ↦ by dsimp only [F]; rw [abs_of_pos hsin, abs_of_pos hcos]; ring
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas hF_bound
    (ae_of_all _ fun θ _ ↦ (hB_hasSum θ).summable) hB_int hlim
  rw [integral_two_sin_half_rpow_mul_two_cos_half_rpow (by linarith [neg_abs_le x])
    (by linarith [neg_abs_le y])] at hmain
  refine hmain.congr_fun fun p ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_mul_const, logSineCosine_def, Nat.add_sub_cancel,
    Nat.add_sub_cancel]; ring

/-! ### Special values and recurrence for $\mathrm{Ls}_n(\pi)$ -/

/-- Exact value $\mathrm{Ls}_1(\pi) = -\pi$. -/
theorem logSine_one_pi : logSine 1 0 π = -π := by simp

private lemma hasDerivAt_logSine_egf_rhs {l : ℝ} (hl : -1 < l) :
    HasDerivAt (fun t : ℝ ↦ π * Gamma (1 + t) / (Gamma (1 + t / 2)) ^ 2)
      ((π * Gamma (1 + l) / (Gamma (1 + l / 2)) ^ 2) *
        (digamma (1 + l) - digamma (1 + l / 2))) l := by
  have hd_Gamma : ∀ {x : ℝ}, 0 < x → HasDerivAt Gamma (Gamma x * digamma x) x := fun {x} hx ↦ by
    have hΓ := differentiableAt_Gamma (s := x) fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hC := Complex.differentiableAt_Gamma (x : ℂ) fun m hm ↦ by
      have : (x : ℝ) = -(m : ℝ) := by exact_mod_cast hm
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdg : ((deriv Gamma x : ℝ) : ℂ) = deriv Complex.Gamma (x : ℂ) := by
      have h1 : HasDerivAt (fun y : ℝ ↦ Complex.Gamma (y : ℂ)) ((deriv Gamma x : ℝ) : ℂ) x := by
        simpa [Complex.Gamma_ofReal] using hΓ.hasDerivAt.ofReal_comp
      exact h1.unique hC.hasDerivAt.comp_ofReal
    have hdig : digamma x = deriv Gamma x / Gamma x := Complex.ofReal_injective <| by
      rw [← Complex.digamma_ofReal, Complex.digamma_def, logDeriv_apply, Complex.ofReal_div,
        hdg, Complex.Gamma_ofReal]
    exact (show deriv Gamma x = Gamma x * digamma x by
      rw [hdig]; field_simp [(Gamma_pos_of_pos hx).ne']) ▸ hΓ.hasDerivAt
  have hG2 : Gamma (1 + l / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hlin1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 l := by simpa using (hasDerivAt_id l).const_add 1
  have hlin2 : HasDerivAt (fun t : ℝ ↦ 1 + t / 2) (1 / 2) l := by
    simpa using ((hasDerivAt_id l).div_const 2).const_add 1
  have hd1 : HasDerivAt (fun t : ℝ ↦ Gamma (1 + t)) (Gamma (1 + l) * digamma (1 + l)) l :=
    (((hd_Gamma (x := 1 + l) (by linarith)).comp l hlin1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ Gamma (1 + t / 2))
      (Gamma (1 + l / 2) * digamma (1 + l / 2) * (1 / 2)) l :=
    ((hd_Gamma (x := 1 + l / 2) (by linarith)).comp l hlin2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hdsq : HasDerivAt (fun t : ℝ ↦ (Gamma (1 + t / 2)) ^ 2)
      (Gamma (1 + l / 2) ^ 2 * digamma (1 + l / 2)) l := (hd2.pow 2).congr_deriv (by ring)
  exact ((hd1.const_mul π).div hdsq (pow_ne_zero 2 hG2)).congr_deriv (by field_simp [hG2])

private lemma analyticAt_logSine_egf_rhs :
    AnalyticAt ℝ (fun t : ℝ ↦ π * Gamma (1 + t) / (Gamma (1 + t / 2)) ^ 2) 0 := by
  let gC : ℂ → ℂ := fun z ↦ (π : ℂ) * Complex.Gamma (1 + z) / (Complex.Gamma (1 + z / 2)) ^ 2
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + z)) 0 := by
    have hopen : IsOpen {z : ℂ | ∀ k : ℕ, (1 + z) + k ≠ 0} :=
      Complex.isOpen_forall_add_natCast_ne_zero.preimage (by fun_prop)
    refine (DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hopen) 0 (fun k ↦ by
      simp; norm_cast; omega)
    exact ((Complex.differentiableAt_Gamma (1 + z) fun k hk ↦ hz k (by linear_combination hk)).comp
      z (differentiableAt_id.const_add 1)).differentiableWithinAt
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + z / 2)) 0 := by
    have hopen : IsOpen {z : ℂ | ∀ k : ℕ, (1 + z / 2) + k ≠ 0} :=
      Complex.isOpen_forall_add_natCast_ne_zero.preimage (by fun_prop)
    refine (DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hopen) 0 (fun k ↦ by
      simp; norm_cast; omega)
    exact ((Complex.differentiableAt_Gamma (1 + z / 2) fun k hk ↦
      hz k (by linear_combination hk)).comp z
      ((differentiableAt_id.div_const 2).const_add 1)).differentiableWithinAt
  have hgC : AnalyticAt ℂ gC 0 := (analyticAt_const.mul h1).div (h2.pow 2) (by simp)
  refine hgC.re_ofReal.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only [gC]
  rw [show (π : ℂ) * Complex.Gamma (1 + (t : ℂ)) / (Complex.Gamma (1 + (t : ℂ) / 2)) ^ 2 =
      ((π * Gamma (1 + t) / (Gamma (1 + t / 2)) ^ 2 : ℝ) : ℂ) by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.Gamma_ofReal,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat], Complex.ofReal_re]

private lemma iteratedDeriv_logSine_egf_zero (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ π * Gamma (1 + t) / (Gamma (1 + t / 2)) ^ 2) 0 =
      -logSine (m + 1) 0 π := by
  let f : ℝ → ℝ := fun t ↦ π * Gamma (1 + t) / (Gamma (1 + t / 2)) ^ 2
  let c : ℕ → ℝ := fun k ↦ -logSine (k + 1) 0 π / (k.factorial : ℝ)
  have hp1 : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℝ (fun k ↦ iteratedDeriv k f 0 / (k.factorial : ℝ))) 0 :=
    analyticAt_logSine_egf_rhs.hasFPowerSeriesAt
  have hp2 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
    refine ⟨(1 / 2 : NNReal), ?_, by norm_num, fun {y} hy ↦ ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_summable _ (r := 1 / 2) ?_
      have hdom : ∀ k : ℕ, ‖FormalMultilinearSeries.ofScalars ℝ c k‖ * ((1 / 2 : NNReal) : ℝ) ^ k ≤
          ∫ θ in (0 : ℝ)..π, ((1 / 2 : ℝ) * |(log |2 * sin (θ / 2)|)|) ^ k / (k.factorial : ℝ) :=
        fun k ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
        dsimp only [c]
        have hfac : |(k.factorial : ℝ)| = (k.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_div, abs_neg, hfac, logSine_def, abs_neg]
        simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul, NNReal.coe_div,
          NNReal.coe_one, NNReal.coe_ofNat]
        have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) pi_pos.le
          (f := fun θ : ℝ ↦ (log |2 * sin (θ / 2)|) ^ k)
        rw [Real.norm_eq_abs] at hle
        have hmul : |(∫ θ in (0 : ℝ)..π, (log |2 * sin (θ / 2)|) ^ k)| / (k.factorial : ℝ) *
            (1 / 2 : ℝ) ^ k ≤
            (∫ θ in (0 : ℝ)..π, ‖(log |2 * sin (θ / 2)|) ^ k‖) *
              ((1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) := by
          rw [div_mul_eq_mul_div, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
            (by positivity)
        refine hmul.trans_eq ?_
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun θ _ ↦ by
          rw [Real.norm_eq_abs, abs_pow, mul_pow]; ring
      have hsum_int : HasSum
          (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..π,
            ((1 / 2 : ℝ) * |(log |2 * sin (θ / 2)|)|) ^ k / (k.factorial : ℝ))
          (∫ θ in (0 : ℝ)..π, exp ((1 / 2 : ℝ) * |(log |2 * sin (θ / 2)|)|)) := by
        refine intervalIntegral.hasSum_integral_of_dominated_convergence
          (fun k θ ↦ ((1 / 2 : ℝ) * |(log |2 * sin (θ / 2)|)|) ^ k / (k.factorial : ℝ))
          (fun k ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
          (fun k ↦ ae_of_all _ fun θ _ ↦ by rw [Real.norm_of_nonneg (by positivity)])
          (ae_of_all _ fun θ _ ↦ (hasSum_real_exp_series _).summable) ?_
          (ae_of_all _ fun θ _ ↦ hasSum_real_exp_series _)
        rw [show (fun θ : ℝ ↦ ∑' k : ℕ,
              ((1 / 2 : ℝ) * |(log |2 * sin (θ / 2)|)|) ^ k / (k.factorial : ℝ)) =
            fun θ : ℝ ↦ exp ((1 / 2 : ℝ) * |(log |2 * sin (θ / 2)|)|) from
          funext fun θ ↦ (hasSum_real_exp_series _).tsum_eq]
        exact intervalIntegrable_exp_mul_abs_log_two_sin (by norm_num) (by norm_num) 0 π
      exact hsum_int.summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom
    · simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c]
      have hy1 : |y| < 1 := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff (by norm_num), Real.norm_eq_abs] at hy
        norm_num at hy; linarith
      exact (hasSum_logSine_pi_egf hy1).congr_fun fun k ↦ by ring
  have hcoeff := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q m (fun _ ↦ 1))
    (hp1.eq_formalMultilinearSeries hp2)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, c] at hcoeff
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))).mp hcoeff

/-- Exact value $\mathrm{Ls}_2(\pi) = 0$. -/
@[simp, grind =]
theorem logSine_two_pi : logSine 2 0 π = 0 := by
  have h1 := iteratedDeriv_logSine_egf_zero 1
  rw [iteratedDeriv_one, (hasDerivAt_logSine_egf_rhs (by norm_num : (-1 : ℝ) < 0)).deriv] at h1
  simp only [add_zero, zero_div, sub_self, mul_zero] at h1; linarith

/-- Recurrence for basic log-sine integrals at $\pi$: for every $n \ge 1$,
$$\frac{(-1)^n}{n!} \mathrm{Ls}_{n+2}(\pi)
  = \pi \alpha(n + 1)
    + \sum_{k=1}^{n-2} \frac{(-1)^k}{(k + 1)!} \alpha(n - k)\,\mathrm{Ls}_{k+2}(\pi),$$
where $\alpha(m) = (1 - 2^{1 - m}) \zeta(m) = (1 - 2^{1 - m}) \sum_{r=1}^\infty r^{-m}$. -/
theorem logSine_pi_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ n / (n.factorial : ℝ) * logSine (n + 2) 0 π =
      π * ((1 - (2 : ℝ) ^ (-(n : ℤ))) * (riemannZeta (n + 1 : ℕ)).re) +
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ) *
            ((1 - (2 : ℝ) ^ (1 - ((n - k : ℕ) : ℤ))) * (riemannZeta (n - k : ℕ)).re) *
            logSine (k + 2) 0 π := by
  let f : ℝ → ℝ := fun t ↦ π * Gamma (1 + t) / (Gamma (1 + t / 2)) ^ 2
  let g : ℝ → ℝ := fun t ↦ digamma (1 + t) - digamma (1 + t / 2)
  have hf_cont : ContDiffAt ℝ ∞ f 0 := analyticAt_logSine_egf_rhs.contDiffAt
  have hpg0 : ContDiffAt ℝ ∞ (polygamma 0) 1 := contDiffAt_polygamma 0 fun k ↦ by positivity
  have hg1_cont : ContDiffAt ℝ ∞ (fun t : ℝ ↦ digamma (1 + t)) 0 := by
    simpa [Function.comp_def, polygamma_zero] using
      (show ContDiffAt ℝ ∞ (polygamma 0) (1 + (0 : ℝ)) by simpa using hpg0).comp 0
        (contDiffAt_const.add contDiffAt_id)
  have hg2_cont : ContDiffAt ℝ ∞ (fun t : ℝ ↦ digamma (1 + t / 2)) 0 := by
    simpa [Function.comp_def, polygamma_zero] using
      (show ContDiffAt ℝ ∞ (polygamma 0) (1 + (0 : ℝ) / 2) by simpa using hpg0).comp 0
        (contDiffAt_const.add (contDiffAt_id.div_const 2))
  have hderiv_ev : deriv f =ᶠ[𝓝 0] (fun t ↦ f t * g t) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    exact (hasDerivAt_logSine_egf_rhs ht).deriv
  have hleib : -logSine (n + 2) 0 π =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * iteratedDeriv j f 0 * iteratedDeriv (n - j) g 0 := by
    rw [← iteratedDeriv_logSine_egf_zero (n + 1), iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq n]
    exact iteratedDeriv_fun_mul (hf_cont.of_le (WithTop.coe_le_coe.mpr le_top))
      ((hg1_cont.sub hg2_cont).of_le (WithTop.coe_le_coe.mpr le_top))
  have hg_zero : g 0 = 0 := by dsimp [g]; simp
  have hg_deriv : ∀ {m : ℕ}, 1 ≤ m →
      iteratedDeriv m g 0 = (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) *
        ((1 - (2 : ℝ) ^ (-(m : ℤ))) * (riemannZeta (m + 1 : ℕ)).re) := by
    intro m hm
    have hcomp1 : iteratedDeriv m (fun t : ℝ ↦ digamma (1 + t)) 0 = polygamma m 1 := by
      have hshift : ∀ r : ℕ, ∀ x : ℝ,
          iteratedDeriv r (fun t : ℝ ↦ digamma (1 + t)) x = polygamma r (1 + x) := fun r ↦ by
        induction r with
        | zero => intro x; simp [polygamma_zero]
        | succ r ih =>
          intro x; rw [iteratedDeriv_succ, funext ih, polygamma_succ]
          exact deriv_comp_const_add (polygamma r) 1 x
      simpa using hshift m 0
    have hcomp2 : iteratedDeriv m (fun t : ℝ ↦ digamma (1 + t / 2)) 0 =
        (2 : ℝ) ^ (-(m : ℤ)) * polygamma m 1 := by
      have hscale : ∀ r : ℕ, ∀ x : ℝ, -2 < x →
          iteratedDeriv r (fun t : ℝ ↦ digamma (1 + t / 2)) x =
            (1 / 2 : ℝ) ^ r * polygamma r (1 + x / 2) := fun r ↦ by
        induction r with
        | zero => intro x _; simp [polygamma_zero]
        | succ r ih =>
          intro x hx
          have hev : iteratedDeriv r (fun t : ℝ ↦ digamma (1 + t / 2)) =ᶠ[𝓝 x]
              fun t : ℝ ↦ (1 / 2 : ℝ) ^ r * polygamma r (1 + t / 2) := by
            filter_upwards [Ioi_mem_nhds hx] with t ht; exact ih t ht
          rw [iteratedDeriv_succ, hev.deriv_eq, polygamma_succ]
          have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / 2) (1 / 2) x := by
            simpa using ((hasDerivAt_id x).div_const 2).const_add 1
          have hpgd : HasDerivAt (polygamma r) (deriv (polygamma r) (1 + x / 2)) (1 + x / 2) :=
            (differentiableAt_polygamma r fun k ↦ by
              linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
          have hhd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) ^ r * polygamma r (1 + t / 2))
              ((1 / 2 : ℝ) ^ r * (deriv (polygamma r) (1 + x / 2) * (1 / 2))) x :=
            (hpgd.comp x hlin).const_mul ((1 / 2 : ℝ) ^ r)
          rw [hhd.deriv, pow_succ]; ring
      have h0 := hscale m 0 (by norm_num)
      rwa [zero_div, add_zero, one_div, inv_pow, ← zpow_natCast, ← zpow_neg] at h0
    rw [iteratedDeriv_fun_sub (hg1_cont.of_le (WithTop.coe_le_coe.mpr le_top))
      (hg2_cont.of_le (WithTop.coe_le_coe.mpr le_top)), hcomp1, hcomp2]
    have hpoly_zeta : polygamma m 1 =
        (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * (riemannZeta (m + 1 : ℕ)).re := by
      have hgt1 : 1 < m + 1 := by omega
      have hS : Summable fun k : ℕ ↦ (1 : ℂ) / (k : ℂ) ^ (m + 1) := Summable.of_norm
        (by simpa [norm_div, norm_pow] using Real.summable_one_div_nat_pow.mpr hgt1)
      have hre := Complex.hasSum_re hS.hasSum
      rw [← zeta_nat_eq_tsum_of_gt_one hgt1] at hre
      have hshift := (hasSum_nat_add_iff' 1).mpr hre
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), div_zero,
        Complex.zero_re, sub_zero] at hshift
      have hsum_z : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ (m + 1))
          (riemannZeta (m + 1 : ℕ)).re := hshift.congr_fun fun k ↦ by
        rw [show (1 : ℂ) / (((k + 1 : ℕ) : ℂ)) ^ (m + 1) =
            (((1 : ℝ) / ((k : ℝ) + 1) ^ (m + 1) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      exact (hasSum_polygamma_of_pos hm zero_lt_one).unique
        ((hsum_z.mul_left ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ))).congr_fun fun k ↦ by ring_nf)
    rw [hpoly_zeta]; ring
  have h0f : iteratedDeriv 0 f 0 = π := by simp [f]
  have h1f : iteratedDeriv 1 f 0 = 0 := by
    have h := iteratedDeriv_logSine_egf_zero 1; rwa [logSine_two_pi, neg_zero] at h
  have hsplit_sum :
      (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * iteratedDeriv j f 0 * iteratedDeriv (n - j) g 0) =
      π * iteratedDeriv n g 0 +
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (n.choose (k + 1) : ℝ) * (-logSine (k + 2) 0 π) * iteratedDeriv (n - (k + 1)) g 0 := by
    rw [Finset.sum_range_succ, tsub_self, iteratedDeriv_zero, hg_zero, mul_zero, add_zero]
    rcases le_or_gt n 1 with hn1 | hn2
    · obtain rfl : n = 1 := by omega
      simp [h0f]
    · have hstep1 : ∑ j ∈ Finset.range n,
          (n.choose j : ℝ) * iteratedDeriv j f 0 * iteratedDeriv (n - j) g 0 =
          (∑ j ∈ Finset.range (n - 1),
            (n.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f 0 *
              iteratedDeriv (n - (j + 1)) g 0) + π * iteratedDeriv n g 0 := by
        rw [show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega,
          Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, h0f, tsub_zero]
      have hstep2 : ∑ j ∈ Finset.range (n - 1),
          (n.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f 0 *
            iteratedDeriv (n - (j + 1)) g 0 =
          ∑ k ∈ Finset.range (n - 2),
            (n.choose (k + 2) : ℝ) * iteratedDeriv (k + 2) f 0 *
              iteratedDeriv (n - (k + 2)) g 0 := by
        rw [show Finset.range (n - 1) = Finset.range ((n - 2) + 1) by congr 1; omega,
          Finset.sum_range_succ', Nat.choose_one_right, h1f, mul_zero, zero_mul, add_zero]
      rw [hstep1, hstep2, add_comm]
      congr 1
      refine Finset.sum_nbij (· + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ _ _ h ↦ by dsimp only at h; omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by
            have h1 := (Finset.mem_Icc.mp hk).1; have h2 := (Finset.mem_Icc.mp hk).2; omega),
          by dsimp only; have := (Finset.mem_Icc.mp hk).1; omega⟩)
        (fun k _ ↦ by
          rw [iteratedDeriv_logSine_egf_zero (k + 2), show k + 1 + 1 = k + 2 by omega])
  rw [hsplit_sum, hg_deriv hn] at hleib
  have hterm :
      (∑ k ∈ Finset.Icc 1 (n - 2),
        (n.choose (k + 1) : ℝ) * (-logSine (k + 2) 0 π) * iteratedDeriv (n - (k + 1)) g 0) =
      (n.factorial : ℝ) * (-1 : ℝ) ^ (n + 1) *
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ) *
            ((1 - (2 : ℝ) ^ (1 - ((n - k : ℕ) : ℤ))) * (riemannZeta (n - k : ℕ)).re) *
            logSine (k + 2) 0 π := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
    rw [hg_deriv (by omega : 1 ≤ n - (k + 1)), show n - (k + 1) + 1 = n - k by omega,
      show (1 - ((n - k : ℕ) : ℤ)) = -((n - (k + 1) : ℕ) : ℤ) by omega]
    have hchoose : (n.choose (k + 1) : ℝ) * ((n - (k + 1)).factorial : ℝ) =
        (n.factorial : ℝ) / ((k + 1).factorial : ℝ) := by
      have hmulR : (n.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) *
          ((n - (k + 1)).factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n)
      have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac]; linarith
    have hpow : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ k = -(-1 : ℝ) ^ (n - k) := by
      have h1 : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
        rw [← pow_add, show n - k + k = n by omega]
      have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add]; exact Even.neg_one_pow ⟨k, rfl⟩
      rw [pow_succ, ← h1]; linear_combination -((-1 : ℝ) ^ (n - k)) * h2
    calc
      (n.choose (k + 1) : ℝ) * -logSine (k + 2) 0 π *
          ((-1 : ℝ) ^ (n - k) * ((n - (k + 1)).factorial : ℝ) *
            ((1 - (2 : ℝ) ^ (-((n - (k + 1) : ℕ) : ℤ))) * (riemannZeta (n - k : ℕ)).re))
          = ((n.choose (k + 1) : ℝ) * ((n - (k + 1)).factorial : ℝ)) * (-(-1 : ℝ) ^ (n - k)) *
              ((1 - (2 : ℝ) ^ (-((n - (k + 1) : ℕ) : ℤ))) * (riemannZeta (n - k : ℕ)).re) *
              logSine (k + 2) 0 π := by ring
      _ = (n.factorial : ℝ) / ((k + 1).factorial : ℝ) * ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ k) *
              ((1 - (2 : ℝ) ^ (-((n - (k + 1) : ℕ) : ℤ))) * (riemannZeta (n - k : ℕ)).re) *
              logSine (k + 2) 0 π := by rw [hchoose, hpow]
      _ = _ := by ring
  rw [hterm] at hleib
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hs : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega]; exact Odd.neg_one_pow ⟨n, rfl⟩
  have h1 : ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * ((n.factorial : ℝ) * (-1 : ℝ) ^ (n + 1)) = -1 := by
    field_simp [hfac_ne]; linarith
  have hmul := congrArg (fun x ↦ ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * x) hleib
  set S := ∑ k ∈ Finset.Icc 1 (n - 2), (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ) *
      ((1 - (2 : ℝ) ^ (1 - ((n - k : ℕ) : ℤ))) * (riemannZeta (n - k : ℕ)).re) *
      logSine (k + 2) 0 π
  set A := π * ((1 - (2 : ℝ) ^ (-(n : ℤ))) * (riemannZeta (n + 1 : ℕ)).re)
  have hrew : ((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
      (π * ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) *
        ((1 - (2 : ℝ) ^ (-(n : ℤ))) * (riemannZeta (n + 1 : ℕ)).re)) +
      (n.factorial : ℝ) * (-1 : ℝ) ^ (n + 1) * S) = -(A + S) := by
    have hp : ((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
        (π * ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) *
          ((1 - (2 : ℝ) ^ (-(n : ℤ))) * (riemannZeta (n + 1 : ℕ)).re)) +
        (n.factorial : ℝ) * (-1 : ℝ) ^ (n + 1) * S) =
        (((-1 : ℝ) ^ n / (n.factorial : ℝ)) * ((n.factorial : ℝ) * (-1 : ℝ) ^ (n + 1))) *
          (A + S) := by dsimp only [A]; ring
    rw [hp, h1, neg_one_mul]
  rw [hrew] at hmul; linarith

end Real
