module

public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolPolynomial

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Analytic Exponential Generating Kernels for Apostol–Bernoulli and Apostol–Euler Polynomials

This module develops the complex and real analytic exponential generating kernels of the
Apostol–Bernoulli polynomials (`apostolBernoulliGenKernel`) and Apostol–Euler polynomials
(`apostolEulerGenKernel`), proves Taylor-series convergence on pole-free open disks around $0$ via
Cauchy power-series comparison against `PowerSeries.apostolBernoulliPoly` and
`PowerSeries.apostolEulerPoly`, and establishes explicit positive-parameter real convergence disks.

## Main declarations

- `apostolBernoulliGenKernel`, `apostolBernoulliGenKernel_def`, `apostolBernoulliGenKernel_zero`,
  `apostolBernoulliGenKernel_one_eq`: complex Apostol–Bernoulli exponential generating kernel
- `apostolEulerGenKernel`, `apostolEulerGenKernel_def`, `apostolEulerGenKernel_zero`,
  `apostolEulerGenKernel_one_eq`: complex Apostol–Euler exponential generating kernel
- `hasSum_apostolBernoulli_of_ne_one`, `exists_pos_hasSum_apostolBernoulli`,
  `hasSum_apostolBernoulliFun_of_pos`: complex and real convergent Apostol–Bernoulli generating
  series
- `hasSum_apostolEuler_of_forall_ne_zero`, `exists_pos_hasSum_apostolEuler`,
  `hasSum_apostolEulerFun_of_pos`: complex and real convergent Apostol–Euler generating series

## References

* Hacène Belbachir, Yahia Djemmada, Slimane Hadj-Brahim, *Unified Bernoulli-Euler polynomials of
  Apostol type*, arXiv:2102.00137 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

/-! ### Complex and Real Analytic Generating Kernels -/

section AnalyticApostol

open Complex Topology
open scoped NNReal

/-- The complex Apostol–Bernoulli exponential generating kernel
$K_{\mathfrak{B}}(\lambda, x, z)$, equal to `1` when $\lambda = 1$ and $z = 0$, and
$\frac{z e^{x z}}{\lambda e^z - 1}$ otherwise. -/
noncomputable def apostolBernoulliGenKernel (lam x z : ℂ) : ℂ :=
  if lam = 1 ∧ z = 0 then 1 else z * Complex.exp (x * z) / (lam * Complex.exp z - 1)

/-- Definitional formula for `apostolBernoulliGenKernel`. -/
theorem apostolBernoulliGenKernel_def (lam x z : ℂ) :
    apostolBernoulliGenKernel lam x z =
      if lam = 1 ∧ z = 0 then 1 else z * Complex.exp (x * z) / (lam * Complex.exp z - 1) :=
  rfl

/-- At $z = 0$, `apostolBernoulliGenKernel lam x 0` equals `if lam = 1 then 1 else 0`. -/
@[simp, grind =]
theorem apostolBernoulliGenKernel_zero (lam x : ℂ) :
    apostolBernoulliGenKernel lam x 0 = if lam = 1 then 1 else 0 := by
  rw [apostolBernoulliGenKernel_def]
  by_cases hlam : lam = 1 <;> simp [hlam]

/-- At $\lambda = 1$, `apostolBernoulliGenKernel 1 x z` agrees with
`Bernoulli.bernoulliGenKernel x z`. -/
@[simp, grind =]
theorem apostolBernoulliGenKernel_one_eq (x z : ℂ) :
    apostolBernoulliGenKernel 1 x z = Bernoulli.bernoulliGenKernel x z := by
  rw [apostolBernoulliGenKernel_def, Bernoulli.bernoulliGenKernel_def]
  by_cases hz : z = 0 <;> simp [hz]

/-- The complex Apostol–Euler exponential generating kernel
$K_{\mathfrak{E}}(\lambda, x, z) = \frac{2 e^{x z}}{\lambda e^z + 1}$. -/
noncomputable def apostolEulerGenKernel (lam x z : ℂ) : ℂ :=
  2 * Complex.exp (x * z) / (lam * Complex.exp z + 1)

/-- Definitional formula for `apostolEulerGenKernel`. -/
theorem apostolEulerGenKernel_def (lam x z : ℂ) :
    apostolEulerGenKernel lam x z = 2 * Complex.exp (x * z) / (lam * Complex.exp z + 1) := rfl

/-- At $z = 0$, `apostolEulerGenKernel lam x 0 = 2 / (lam + 1)`. -/
@[simp, grind =]
theorem apostolEulerGenKernel_zero (lam x : ℂ) :
    apostolEulerGenKernel lam x 0 = 2 / (lam + 1) := by
  simp [apostolEulerGenKernel_def]

/-- At $\lambda = 1$, `apostolEulerGenKernel 1 x z` agrees with `eulerGenKernel x z`. -/
@[simp, grind =]
theorem apostolEulerGenKernel_one_eq (x z : ℂ) :
    apostolEulerGenKernel 1 x z = eulerGenKernel x z := by
  simp [apostolEulerGenKernel_def, eulerGenKernel_def]

private lemma choose_eq_fac_div_complex {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℂ) =
      (n.factorial : ℂ) / ((k.factorial : ℂ) * ((n - k).factorial : ℂ)) := by
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hk_ne, hnk_ne]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma iteratedDeriv_mul_exp_at_zero (x : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ ↦ z * Complex.exp (x * z)) 0 =
      if m = 0 then 0 else (m : ℂ) * x ^ (m - 1) := by
  suffices h : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ z * Complex.exp (x * z)) =
      fun z : ℂ ↦ (k : ℂ) * x ^ (k - 1) * Complex.exp (x * z) +
        z * x ^ k * Complex.exp (x * z) by
    rw [h m]; cases m <;> simp
  intro k
  induction k with
  | zero => ext z; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext z
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (x * w)) (Complex.exp (x * z) * x) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul x).cexp
    have h1 := hexp.const_mul ((k : ℂ) * x ^ (k - 1))
    have h2 := ((hasDerivAt_id' z).mul_const (x ^ k)).fun_mul hexp
    refine ((h1.fun_add h2).congr_deriv ?_).deriv
    cases k with
    | zero => simp; ring
    | succ k => simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma iteratedDeriv_exp_at_zero (k : ℕ) :
    iteratedDeriv k Complex.exp 0 = 1 := by
  rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero]

private lemma coeff_taylorSeries_eq_apostolBernoulli {lam x : ℂ} (hlam : lam ≠ 1) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w - 1 ≠ 0) (n : ℕ) :
    iteratedDeriv n (apostolBernoulliGenKernel lam x) 0 =
      (Polynomial.apostolBernoulli lam n).eval x := by
  let f : ℂ → ℂ := apostolBernoulliGenKernel lam x
  let g : ℂ → ℂ := fun z ↦ lam * Complex.exp z - 1
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) := by
    intro w hw
    have hne : g w ≠ 0 := hR w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have heq : f =ᶠ[𝓝 w] fun z : ℂ ↦ z * Complex.exp (x * z) / g z := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z _ ↦ ?_
      simp [f, g, apostolBernoulliGenKernel_def, hlam]
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ heq).differentiableWithinAt
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ z * Complex.exp (x * z)) w := by fun_prop
    have hd2 : DifferentiableAt ℂ g w := by fun_prop
    exact hd1.div hd2 hne
  have hf_at : AnalyticAt ℂ f 0 :=
    (hf_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hR0)
  let F : PowerSeries ℂ := PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
  have hmul : (PowerSeries.C lam * PowerSeries.exp ℂ - 1) * F =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
    ext m
    have hev : (fun z : ℂ ↦ g z * f z) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ z * Complex.exp (x * z) := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR0))
        fun z hz ↦ ?_
      have hne : g z ≠ 0 := hR z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
      simp only [f, g, apostolBernoulliGenKernel_def, hlam, false_and, ↓reduceIte]
      exact mul_div_cancel₀ _ hne
    have hder := hev.iteratedDeriv_eq m
    have hcd_g : ContDiffAt ℂ (m : WithTop ℕ∞) g 0 :=
      ((Complex.contDiff_exp.const_smul lam).sub contDiff_const).contDiffAt
    have hcd_f : ContDiffAt ℂ (m : WithTop ℕ∞) f 0 := hf_at.contDiffAt.of_le le_top
    have hleib := iteratedDeriv_mul (x := (0 : ℂ)) hcd_g hcd_f
    rw [Pi.mul_def] at hleib
    rw [hleib, iteratedDeriv_mul_exp_at_zero] at hder
    have hg0 : iteratedDeriv 0 g 0 = lam - 1 := by simp [g]
    have hg_succ : ∀ j : ℕ, 0 < j → iteratedDeriv j g 0 = lam := fun j hj ↦ by
      cases j with
      | zero => omega
      | succ j =>
        rw [iteratedDeriv_succ']
        have hd : deriv g = fun z : ℂ ↦ lam * Complex.exp z := by
          ext z; exact (((Complex.hasDerivAt_exp z).const_mul lam).sub_const 1).deriv
        rw [hd, iteratedDeriv_const_mul_field, iteratedDeriv_exp_at_zero j, mul_one]
    have hfac_m : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hLHS : ∑ k ∈ range (m + 1),
        PowerSeries.coeff k (PowerSeries.C lam * PowerSeries.exp ℂ - 1) *
          PowerSeries.coeff (m - k) F =
        (m.factorial : ℂ)⁻¹ *
          ∑ k ∈ range (m + 1), (m.choose k : ℂ) * iteratedDeriv k g 0 *
            iteratedDeriv (m - k) f 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range_succ_iff] at hk
      simp only [F, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp,
        PowerSeries.coeff_one, one_div, map_inv₀, map_natCast]
      rw [choose_eq_fac_div_complex hk]
      have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmk_ne : ((m - k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      cases k with
      | zero =>
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, ↓reduceIte, hg0, Nat.sub_zero]
        field_simp [hfac_m]
      | succ k =>
        have hk0 : 0 < k + 1 := Nat.succ_pos k
        simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, hg_succ (k + 1) hk0]
        field_simp [hfac_m, hk_ne, hmk_ne]
    rw [hLHS, hder]
    cases m with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, one_div, map_inv₀, map_natCast]
      have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_succ : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ m
      rw [hm1_succ]; field_simp [hm_ne]
  have hF_eq : F = PowerSeries.apostolBernoulliPoly lam x :=
    PowerSeries.eq_apostolBernoulliPoly_of_mul_eq hmul
  have hc := congr_arg (PowerSeries.coeff n) hF_eq
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_apostolBernoulliPoly] at hc
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ (inv_ne_zero hfac) hc

/-- Convergent complex Apostol–Bernoulli exponential generating series on any pole-free open disk
$\|z\| < R$ around $0$ when $\lambda \ne 1$. -/
theorem hasSum_apostolBernoulli_of_ne_one {lam : ℂ} (hlam : lam ≠ 1) (x : ℂ) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w - 1 ≠ 0) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ ↦ (Polynomial.apostolBernoulli lam n).eval x * z ^ n / (n.factorial : ℂ))
      (apostolBernoulliGenKernel lam x z) := by
  let f : ℂ → ℂ := apostolBernoulliGenKernel lam x
  let g : ℂ → ℂ := fun w ↦ lam * Complex.exp w - 1
  let R' : ℝ := (‖z‖ + R) / 2
  have hR'0 : 0 < R' := by dsimp [R']; linarith [norm_nonneg z]
  have hR'lt : R' < R := by dsimp [R']; linarith
  have hzR' : ‖z‖ < R' := by dsimp [R']; linarith
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall 0 R') := by
    intro w hw
    have hwR : ‖w‖ < R :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hw) hR'lt
    have hball : Metric.ball (0 : ℂ) R ∈ 𝓝 w :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hwR)
    have heq : f =ᶠ[𝓝 w] fun u : ℂ ↦ u * Complex.exp (x * u) / g u := by
      refine Filter.eventually_of_mem hball fun u _ ↦ ?_
      simp [f, g, apostolBernoulliGenKernel_def, hlam]
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ heq).differentiableWithinAt
    have hd1 : DifferentiableAt ℂ (fun u : ℂ ↦ u * Complex.exp (x * u)) w := by fun_prop
    have hd2 : DifferentiableAt ℂ g w := by fun_prop
    exact hd1.div hd2 (hR w hwR)
  let Rnn : ℝ≥0 := ⟨R', hR'0.le⟩
  have hRnn : (0 : ℝ≥0) < Rnn := by exact_mod_cast hR'0
  have hmem : z ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast hzR'
  have hps := hf_diff.hasFPowerSeriesOnBall hRnn
  have hsum := hps.hasSum hmem
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hfac := hps.factorial_smul 1 n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    coeff_taylorSeries_eq_apostolBernoulli hlam hR0 hR n] at hfac
  have hone : cauchyPowerSeries f 0 (Rnn : ℝ) n (fun _ ↦ (1 : ℂ)) =
      (Polynomial.apostolBernoulli lam n).eval x / (n.factorial : ℂ) := by
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [nsmul_eq_mul] at hfac
    rwa [eq_div_iff hfn, mul_comm]
  have hw : cauchyPowerSeries f 0 (Rnn : ℝ) n (fun _ ↦ z) =
      z ^ n * cauchyPowerSeries f 0 (Rnn : ℝ) n (fun _ ↦ (1 : ℂ)) := by
    have hfun : (fun _ : Fin n ↦ z) = fun _ : Fin n ↦ z • (1 : ℂ) := by ext; simp
    conv_lhs => rw [hfun]
    rw [(cauchyPowerSeries f 0 (Rnn : ℝ) n).map_smul_univ]; simp
  rw [hw, hone]; ring

/-- Every complex parameter $\lambda \in \mathbb{C}$ admits a radius $R > 0$ on which the complex
Apostol–Bernoulli generating series converges to `apostolBernoulliGenKernel`. -/
theorem exists_pos_hasSum_apostolBernoulli (lam : ℂ) :
    ∃ R > (0 : ℝ), ∀ (x z : ℂ), ‖z‖ < R →
      HasSum
        (fun n : ℕ ↦ (Polynomial.apostolBernoulli lam n).eval x * z ^ n / (n.factorial : ℂ))
        (apostolBernoulliGenKernel lam x z) := by
  by_cases hlam : lam = 1
  · subst hlam
    refine ⟨2 * Real.pi, Real.two_pi_pos, fun x z hz ↦ ?_⟩
    have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial x hz
    rw [← apostolBernoulliGenKernel_one_eq] at h
    refine h.congr_fun fun n ↦ ?_
    rw [Polynomial.apostolBernoulli_one, Polynomial.eval_map_algebraMap]
  · have hcont : ContinuousAt (fun w : ℂ ↦ lam * Complex.exp w - 1) 0 := by fun_prop
    have hne0 : lam * Complex.exp 0 - 1 ≠ 0 := by simpa [sub_eq_zero] using hlam
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), lam * Complex.exp w - 1 ≠ 0 := hcont.eventually_ne hne0
    rcases Metric.mem_nhds_iff.mp hev with ⟨R, hR0, hR⟩
    refine ⟨R, hR0, fun x z hz ↦ hasSum_apostolBernoulli_of_ne_one hlam x hR0
      (fun w hw ↦ hR (by simpa [Metric.mem_ball, dist_zero_right] using hw)) hz⟩

/-- Convergent real Apostol–Bernoulli generating series for positive $\lambda > 0$: for
$\lambda = 1$ on $\lvert t \rvert < 2\pi$, and for $\lambda \ne 1$ on
$\lvert t \rvert < \lvert \ln \lambda \rvert$. -/
theorem hasSum_apostolBernoulliFun_of_pos {lam : ℝ} (hlam : 0 < lam) (x t : ℝ)
    (ht : if lam = 1 then |t| < 2 * Real.pi else |t| < |Real.log lam|) :
    HasSum (fun n : ℕ ↦ apostolBernoulliFun n x lam * t ^ n / (n.factorial : ℝ))
      (if lam = 1 ∧ t = 0 then 1 else t * Real.exp (x * t) / (lam * Real.exp t - 1)) := by
  by_cases h1 : lam = 1
  · subst h1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at ht
    have hC := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (x : ℂ) (z := (t : ℂ))
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht)
    have hval : Complex.reCLM (Bernoulli.bernoulliGenKernel (x : ℂ) (t : ℂ)) =
        if (1 : ℝ) = 1 ∧ t = 0 then 1
        else t * Real.exp (x * t) / (1 * Real.exp t - 1) := by
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
        have hc : Bernoulli.bernoulliGenKernel (x : ℂ) (t : ℂ) =
            ((t * Real.exp (x * t) / (1 * Real.exp t - 1) : ℝ) : ℂ) := by
          rw [Bernoulli.bernoulliGenKernel_of_ne_zero _ htc]
          push_cast; simp
        rw [hc, Complex.reCLM_apply, Complex.ofReal_re,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 ht0)]
    rw [← hval]
    refine (Complex.reCLM.hasSum hC).congr_fun fun n ↦ ?_
    have hc : Polynomial.aeval (x : ℂ) (Polynomial.bernoulli n) * (t : ℂ) ^ n /
        (n.factorial : ℂ) =
        ((apostolBernoulliFun n x 1 * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      rw [apostolBernoulliFun_one, ← ofReal_bernoulliFun_eq_aeval]; push_cast; rfl
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)] at ht
    have hlog : 0 < |Real.log lam| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hlam h1)
    have hne : ∀ w : ℂ, ‖w‖ < |Real.log lam| → (lam : ℂ) * Complex.exp w - 1 ≠ 0 := by
      intro w hw hzw
      have heqw : Complex.exp w = ((lam⁻¹ : ℝ) : ℂ) := by
        have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
        rw [sub_eq_zero] at hzw
        have hmul := congr_arg (fun z : ℂ ↦ (lam : ℂ)⁻¹ * z) hzw
        simp only [← mul_assoc, inv_mul_cancel₀ hlc, one_mul, mul_one] at hmul
        push_cast; exact hmul
      have hnorm := congr_arg norm heqw
      rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hlam)] at hnorm
      have hre : w.re = -Real.log lam := Real.exp_injective (by
        rw [hnorm, Real.exp_neg, Real.exp_log hlam])
      have hle : |Real.log lam| ≤ ‖w‖ := by
        have := Complex.abs_re_le_norm w
        rw [hre, abs_neg] at this
        exact this
      linarith
    have hlamC : (lam : ℂ) ≠ 1 := fun h ↦ h1 (Complex.ofReal_injective h)
    have htz : ‖(t : ℂ)‖ < |Real.log lam| := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using ht
    have hC := hasSum_apostolBernoulli_of_ne_one hlamC (x : ℂ) hlog hne htz
    have hval : Complex.reCLM (apostolBernoulliGenKernel (lam : ℂ) (x : ℂ) (t : ℂ)) =
        if lam = 1 ∧ t = 0 then 1 else t * Real.exp (x * t) / (lam * Real.exp t - 1) := by
      have hc : apostolBernoulliGenKernel (lam : ℂ) (x : ℂ) (t : ℂ) =
          ((t * Real.exp (x * t) / (lam * Real.exp t - 1) : ℝ) : ℂ) := by
        rw [apostolBernoulliGenKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hlamC)]
        push_cast; simp
      rw [hc, Complex.reCLM_apply, Complex.ofReal_re,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1)]
    rw [← hval]
    refine (Complex.reCLM.hasSum hC).congr_fun fun n ↦ ?_
    have hc : (Polynomial.apostolBernoulli (lam : ℂ) n).eval (x : ℂ) * (t : ℂ) ^ n /
        (n.factorial : ℂ) =
        ((apostolBernoulliFun n x lam * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      rw [← ofReal_apostolBernoulliFun]; push_cast; rfl
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]

private lemma coeff_taylorSeries_eq_apostolEuler {lam x : ℂ} (hlam : lam ≠ -1) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w + 1 ≠ 0) (n : ℕ) :
    iteratedDeriv n (apostolEulerGenKernel lam x) 0 =
      (Polynomial.apostolEuler lam n).eval x := by
  let f : ℂ → ℂ := apostolEulerGenKernel lam x
  let g : ℂ → ℂ := fun z ↦ lam * Complex.exp z + 1
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) := fun w hw ↦ by
    have hne : g w ≠ 0 := hR w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ 2 * Complex.exp (x * z)) w := by fun_prop
    have hd2 : DifferentiableAt ℂ g w := by fun_prop
    exact (hd1.div hd2 hne).differentiableWithinAt
  have hf_at : AnalyticAt ℂ f 0 :=
    (hf_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hR0)
  let F : PowerSeries ℂ := PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
  have hmul : (PowerSeries.C lam * PowerSeries.exp ℂ + 1) * F =
      (2 : PowerSeries ℂ) * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
    ext m
    have hev : (fun z : ℂ ↦ g z * f z) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ 2 * Complex.exp (x * z) := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR0))
        fun z hz ↦ ?_
      have hne : g z ≠ 0 := hR z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
      simp only [f, g, apostolEulerGenKernel_def]
      exact mul_div_cancel₀ _ hne
    have hder := hev.iteratedDeriv_eq m
    have hcd_g : ContDiffAt ℂ (m : WithTop ℕ∞) g 0 :=
      ((Complex.contDiff_exp.const_smul lam).add contDiff_const).contDiffAt
    have hcd_f : ContDiffAt ℂ (m : WithTop ℕ∞) f 0 := hf_at.contDiffAt.of_le le_top
    have hleib := iteratedDeriv_mul (x := (0 : ℂ)) hcd_g hcd_f
    rw [Pi.mul_def] at hleib
    have h2exp : iteratedDeriv m (fun z : ℂ ↦ 2 * Complex.exp (x * z)) 0 = 2 * x ^ m := by
      rw [iteratedDeriv_const_mul_field]
      have hid : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ Complex.exp (x * z)) =
          fun z : ℂ ↦ x ^ k * Complex.exp (x * z) := fun k ↦ by
        induction k with
        | zero => ext z; simp
        | succ k ih =>
          rw [iteratedDeriv_succ, ih]; ext z
          have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (x * w)) (Complex.exp (x * z) * x) z := by
            simpa only [mul_one] using ((hasDerivAt_id' z).const_mul x).cexp
          rw [(hexp.const_mul (x ^ k)).deriv, pow_succ]; ring
      rw [hid m]
      simp only [mul_zero, Complex.exp_zero, mul_one]
    rw [hleib, h2exp] at hder
    have hg0 : iteratedDeriv 0 g 0 = lam + 1 := by simp [g]
    have hg_succ : ∀ j : ℕ, 0 < j → iteratedDeriv j g 0 = lam := fun j hj ↦ by
      cases j with
      | zero => omega
      | succ j =>
        rw [iteratedDeriv_succ']
        have hd : deriv g = fun z : ℂ ↦ lam * Complex.exp z := by
          ext z; exact (((Complex.hasDerivAt_exp z).const_mul lam).add_const 1).deriv
        rw [hd, iteratedDeriv_const_mul_field, iteratedDeriv_exp_at_zero j, mul_one]
    have hfac_m : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hLHS : ∑ k ∈ range (m + 1),
        PowerSeries.coeff k (PowerSeries.C lam * PowerSeries.exp ℂ + 1) *
          PowerSeries.coeff (m - k) F =
        (m.factorial : ℂ)⁻¹ *
          ∑ k ∈ range (m + 1), (m.choose k : ℂ) * iteratedDeriv k g 0 *
            iteratedDeriv (m - k) f 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range_succ_iff] at hk
      simp only [F, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp,
        PowerSeries.coeff_one, one_div, map_inv₀, map_natCast]
      rw [choose_eq_fac_div_complex hk]
      have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmk_ne : ((m - k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      cases k with
      | zero =>
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, ↓reduceIte, hg0, Nat.sub_zero]
        field_simp [hfac_m]
      | succ k =>
        have hk0 : 0 < k + 1 := Nat.succ_pos k
        simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, hg_succ (k + 1) hk0]
        field_simp [hfac_m, hk_ne, hmk_ne]
    rw [hLHS, hder, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [one_div, map_inv₀, map_natCast]
    field_simp [hfac_m]
  have hF_eq : F = PowerSeries.apostolEulerPoly lam x :=
    PowerSeries.eq_apostolEulerPoly_of_mul_eq hlam hmul
  have hc := congr_arg (PowerSeries.coeff n) hF_eq
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_apostolEulerPoly] at hc
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ (inv_ne_zero hfac) hc

/-- Convergent complex Apostol–Euler exponential generating series on any pole-free open disk
$\|z\| < R$ around $0$ ($\lambda \ne -1$). -/
theorem hasSum_apostolEuler_of_forall_ne_zero {lam : ℂ} (hlam : lam ≠ -1) (x : ℂ) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ w : ℂ, ‖w‖ < R → lam * Complex.exp w + 1 ≠ 0) {z : ℂ}
    (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ ↦ (Polynomial.apostolEuler lam n).eval x * z ^ n / (n.factorial : ℂ))
      (apostolEulerGenKernel lam x z) := by
  let f : ℂ → ℂ := apostolEulerGenKernel lam x
  let g : ℂ → ℂ := fun w ↦ lam * Complex.exp w + 1
  let R' : ℝ := (‖z‖ + R) / 2
  have hR'0 : 0 < R' := by dsimp [R']; linarith [norm_nonneg z]
  have hR'lt : R' < R := by dsimp [R']; linarith
  have hzR' : ‖z‖ < R' := by dsimp [R']; linarith
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall 0 R') := fun w hw ↦ by
    have hwR : ‖w‖ < R :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hw) hR'lt
    have hd1 : DifferentiableAt ℂ (fun u : ℂ ↦ 2 * Complex.exp (x * u)) w := by fun_prop
    have hd2 : DifferentiableAt ℂ g w := by fun_prop
    exact (hd1.div hd2 (hR w hwR)).differentiableWithinAt
  let Rnn : ℝ≥0 := ⟨R', hR'0.le⟩
  have hRnn : (0 : ℝ≥0) < Rnn := by exact_mod_cast hR'0
  have hmem : z ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast hzR'
  have hps := hf_diff.hasFPowerSeriesOnBall hRnn
  have hsum := hps.hasSum hmem
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hfac := hps.factorial_smul 1 n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    coeff_taylorSeries_eq_apostolEuler hlam hR0 hR n] at hfac
  have hone : cauchyPowerSeries f 0 (Rnn : ℝ) n (fun _ ↦ (1 : ℂ)) =
      (Polynomial.apostolEuler lam n).eval x / (n.factorial : ℂ) := by
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [nsmul_eq_mul] at hfac
    rwa [eq_div_iff hfn, mul_comm]
  have hw : cauchyPowerSeries f 0 (Rnn : ℝ) n (fun _ ↦ z) =
      z ^ n * cauchyPowerSeries f 0 (Rnn : ℝ) n (fun _ ↦ (1 : ℂ)) := by
    have hfun : (fun _ : Fin n ↦ z) = fun _ : Fin n ↦ z • (1 : ℂ) := by ext; simp
    conv_lhs => rw [hfun]
    rw [(cauchyPowerSeries f 0 (Rnn : ℝ) n).map_smul_univ]; simp
  rw [hw, hone]; ring

/-- Every complex parameter $\lambda \ne -1$ admits a radius $R > 0$ on which the complex
Apostol–Euler generating series converges to `apostolEulerGenKernel`. -/
theorem exists_pos_hasSum_apostolEuler {lam : ℂ} (hlam : lam ≠ -1) :
    ∃ R > (0 : ℝ), ∀ (x z : ℂ), ‖z‖ < R →
      HasSum (fun n : ℕ ↦ (Polynomial.apostolEuler lam n).eval x * z ^ n / (n.factorial : ℂ))
        (apostolEulerGenKernel lam x z) := by
  have hcont : ContinuousAt (fun w : ℂ ↦ lam * Complex.exp w + 1) 0 := by fun_prop
  have hne0 : lam * Complex.exp 0 + 1 ≠ 0 := by
    simpa [Complex.exp_zero, mul_one] using fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), lam * Complex.exp w + 1 ≠ 0 := hcont.eventually_ne hne0
  rcases Metric.mem_nhds_iff.mp hev with ⟨R, hR0, hR⟩
  refine ⟨R, hR0, fun x z hz ↦ hasSum_apostolEuler_of_forall_ne_zero hlam x hR0
    (fun w hw ↦ hR (by simpa [Metric.mem_ball, dist_zero_right] using hw)) hz⟩

/-- Convergent real Apostol–Euler generating series for positive $\lambda > 0$ on
$\lvert t \rvert < \pi$. -/
theorem hasSum_apostolEulerFun_of_pos {lam : ℝ} (hlam : 0 < lam) (x : ℝ) {t : ℝ}
    (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ apostolEulerFun n x lam * t ^ n / (n.factorial : ℝ))
      (2 / (lam * Real.exp t + 1) * Real.exp (x * t)) := by
  have hne : ∀ w : ℂ, ‖w‖ < Real.pi → (lam : ℂ) * Complex.exp w + 1 ≠ 0 := by
    intro w hw hzw
    have heqw : Complex.exp w = ((-lam⁻¹ : ℝ) : ℂ) := by
      have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
      have hsub : (lam : ℂ) * Complex.exp w = -1 := eq_neg_of_add_eq_zero_left hzw
      have hmul := congr_arg (fun z : ℂ ↦ (lam : ℂ)⁻¹ * z) hsub
      simp only [← mul_assoc, inv_mul_cancel₀ hlc, one_mul, mul_neg, mul_one] at hmul
      push_cast; exact hmul
    have him : (Complex.exp w).im = 0 := by rw [heqw, Complex.ofReal_im]
    have hre : (Complex.exp w).re = -lam⁻¹ := by rw [heqw, Complex.ofReal_re]
    rw [Complex.exp_im, mul_eq_zero] at him
    rcases him with hexp0 | hsin0
    · exact (Real.exp_pos w.re).ne' hexp0
    · have hcos_neg : Real.cos w.im < 0 := by
        rw [Complex.exp_re] at hre
        have hmul_neg : Real.exp w.re * Real.cos w.im < 0 := by
          rw [hre]; exact neg_lt_zero.mpr (inv_pos.mpr hlam)
        exact (mul_neg_iff.mp hmul_neg).elim (fun h ↦ h.2)
          (fun h ↦ absurd h.1 (Real.exp_pos w.re).not_gt)
      have hwim_lt : |w.im| < Real.pi := (Complex.abs_im_le_norm w).trans_lt hw
      rcases abs_lt.mp hwim_lt with ⟨hgt, hlt⟩
      rcases lt_trichotomy w.im 0 with hwneg | hw0 | hwpos
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hwneg hgt).ne hsin0
      · rw [hw0, Real.cos_zero] at hcos_neg; linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi hwpos hlt).ne' hsin0
  have hlamR : lam ≠ -1 := by linarith
  have hlamC : (lam : ℂ) ≠ -1 := fun h ↦ by
    have : lam = -1 := Complex.ofReal_injective (by simpa using h)
    linarith
  have htz : ‖(t : ℂ)‖ < Real.pi := by simpa [Complex.norm_real, Real.norm_eq_abs] using ht
  have hC := hasSum_apostolEuler_of_forall_ne_zero hlamC (x : ℂ) Real.pi_pos hne htz
  have hval : Complex.reCLM (apostolEulerGenKernel (lam : ℂ) (x : ℂ) (t : ℂ)) =
      2 / (lam * Real.exp t + 1) * Real.exp (x * t) := by
    have hc : apostolEulerGenKernel (lam : ℂ) (x : ℂ) (t : ℂ) =
        ((2 / (lam * Real.exp t + 1) * Real.exp (x * t) : ℝ) : ℂ) := by
      rw [apostolEulerGenKernel_def]; push_cast; ring
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
  rw [← hval]
  refine (Complex.reCLM.hasSum hC).congr_fun fun n ↦ ?_
  have hc : (Polynomial.apostolEuler (lam : ℂ) n).eval (x : ℂ) * (t : ℂ) ^ n /
      (n.factorial : ℂ) =
      ((apostolEulerFun n x lam * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
    rw [← ofReal_apostolEulerFun _ _ hlamR]; push_cast; rfl
  rw [hc, Complex.reCLM_apply, Complex.ofReal_re]

end AnalyticApostol
