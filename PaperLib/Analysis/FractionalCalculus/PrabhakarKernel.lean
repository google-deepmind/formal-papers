module

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Causal Prabhakar Kernels, Iterated Differentiation, and Complex Laplace Transforms

Develops the complex and real causal Prabhakar kernels
$e_{\rho, \mu}^\gamma(\omega; x) = x^{\mu - 1} E_{\rho, \mu}^\gamma(\omega x^\rho)$ built directly
on `Complex.prabhakar` and `Real.prabhakar`, covering:
1. Definitional reductions, real-to-complex coercion, strict positivity, continuity on $[0, \infty)$
   and $(0, \infty)$, $C^\infty$ smoothness on $(0, \infty)$, and monotonicity on $[0, \infty)$.
2. Explicit closed forms for $(\rho, \mu, \gamma) = (1, 2, 1)$, $(1, 2, 2)$, and $\gamma = -1$,
   together with strict monotonicity and concavity regimes on compact intervals $[0, d]$.
3. Higher-order iterated differentiation on $(0, \infty)$:
   $\frac{\mathrm{d}^n}{\mathrm{d}x^n} e_{\rho, \mu}^\gamma(\omega; x) =
   e_{\rho, \mu - n}^\gamma(\omega; x)$.
4. The complex unilateral Gamma Laplace integral
   $\int_0^\infty \mathrm{e}^{-sx} x^{\mu - 1}\,\mathrm{d}x = \Gamma(\mu) s^{-\mu}$ on
   $\mathrm{Re}(\mu) > 0$, $\mathrm{Re}(s) > 0$, and the complex and real unilateral Laplace
   transforms of the Prabhakar kernel
   $(\mathcal{L} e_{\rho, \mu}^\gamma(\omega; \cdot))(s) = s^{-\mu}(1 - \omega s^{-\rho})^{-\gamma}$
   valid for all complex or real parameters $\gamma$.
5. Positive evaluation and sharpness witnesses demonstrating non-vacuity and sharpness of the
   half-plane dominance condition $\|\omega\| \mathrm{e}^{\pi |\mathrm{Im}(\rho)| / 2} <
   (\mathrm{Re}\,s)^{\mathrm{Re}(\rho)}$.

## Main declarations

- `Complex.prabhakarKernel`, `Real.prabhakarKernel`, `Complex.ofReal_prabhakarKernel`: complex and
  real causal Prabhakar kernels and their coercion bridge.
- `Real.prabhakar_pos_of_nonneg`, `Real.prabhakarKernel_nonneg`, `Real.prabhakarKernel_pos`,
  `Real.continuousOn_prabhakarKernel_Ici`, `Real.continuousOn_prabhakarKernel_Ioi`,
  `Real.contDiffOn_prabhakarKernel_Ioi`, `Complex.contDiffOn_prabhakarKernel_Ioi`,
  `Real.monotoneOn_prabhakarKernel_Ici`: positivity, regularity, and monotonicity.
- `Real.prabhakarKernel_one_two_one_eq`, `Real.strictMonoOn_prabhakarKernel_one_two_one_of_nonpos`,
  `Real.concaveOn_prabhakarKernel_one_two_one_of_nonpos`, `Real.prabhakarKernel_one_two_two_eq`,
  `Real.prabhakar_neg_one_gamma`, `Real.prabhakarKernel_neg_one_gamma_eq`,
  `Real.strictMonoOn_prabhakarKernel_neg_one_gamma`,
  `Real.concaveOn_prabhakarKernel_neg_one_gamma`: closed forms and concave-monotone regimes.
- `Complex.hasDerivAt_prabhakarKernel_of_pos`, `Complex.iteratedDeriv_prabhakarKernel_of_pos`,
  `Real.hasDerivAt_prabhakarKernel_of_pos`, `Real.iteratedDeriv_prabhakarKernel_of_pos`:
  higher-order iterated differentiation on $(0, \infty)$.
- `Complex.integrableOn_cexp_neg_mul_cpow_Ioi`, `Complex.integral_cexp_neg_mul_cpow_Ioi`,
  `Complex.integrableOn_cexp_neg_mul_prabhakarKernel`,
  `PaleyWiener.oneSidedLaplace_prabhakarKernel`,
  `PaleyWiener.oneSidedLaplace_prabhakarKernel_of_pos_real`,
  `Real.integrableOn_exp_neg_mul_prabhakarKernel`,
  `LaplaceTransform.realLaplaceTransform_prabhakarKernel`: complex and real Laplace transforms.
- `Real.prabhakarKernel_one_two_one_at_one`,
  `Complex.not_integrableOn_cexp_neg_mul_prabhakarKernel_example`: non-vacuity and sharpness
  witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Nat Real Topology

namespace Complex

/-! ### Complex Causal Prabhakar Kernel -/

/-- Complex causal Prabhakar kernel
$e_{\rho, \mu}^\gamma(\omega; x) = x^{\mu - 1} E_{\rho, \mu}^\gamma(\omega x^\rho)$ for
$x \in \mathbb{R}$. -/
noncomputable def prabhakarKernel (ρ μ ω γ : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (μ - 1) * prabhakar ρ μ γ (ω * (x : ℂ) ^ ρ)

/-- Definitional unfolding of `Complex.prabhakarKernel`. -/
lemma prabhakarKernel_def (ρ μ ω γ : ℂ) (x : ℝ) :
    prabhakarKernel ρ μ ω γ x =
      (x : ℂ) ^ (μ - 1) * prabhakar ρ μ γ (ω * (x : ℂ) ^ ρ) := rfl

/-- Reduction at $\gamma = 0$: $e_{\rho, \mu}^0(\omega; x) = x^{\mu - 1} / \Gamma(\mu)$. -/
@[simp, grind =]
theorem prabhakarKernel_zero_gamma (ρ μ ω : ℂ) (x : ℝ) :
    prabhakarKernel ρ μ ω 0 x = (x : ℂ) ^ (μ - 1) / Complex.Gamma μ := by
  rw [prabhakarKernel_def, prabhakar_zero_gamma, div_eq_mul_inv]

/-- Reduction at $\omega = 0$: $e_{\rho, \mu}^\gamma(0; x) = x^{\mu - 1} / \Gamma(\mu)$. -/
@[simp, grind =]
theorem prabhakarKernel_zero_omega (ρ μ γ : ℂ) (x : ℝ) :
    prabhakarKernel ρ μ 0 γ x = (x : ℂ) ^ (μ - 1) / Complex.Gamma μ := by
  rw [prabhakarKernel_def, zero_mul, prabhakar_zero, div_eq_mul_inv]

/-- Exponential special case $e_{1, 1}^1(\omega; x) = \mathrm{e}^{\omega x}$. -/
theorem prabhakarKernel_one_one_one (ω : ℂ) (x : ℝ) :
    prabhakarKernel 1 1 ω 1 x = Complex.exp (ω * (x : ℂ)) := by
  rw [prabhakarKernel_def, sub_self, Complex.cpow_zero, one_mul, Complex.cpow_one,
    prabhakar_one_gamma, mittagLeffler_one_one]

private lemma contDiffOn_ofReal_cpow_Ioi (c : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x : ℂ) ^ c) (Ioi (0 : ℝ)) := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.log x) (Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono fun x (hx : 0 < x) ↦ hx.ne'
  have hexp_c : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have hexp :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Complex.exp ((Real.log x : ℂ) * c)) (Ioi (0 : ℝ)) :=
    hexp_c.comp_contDiffOn ((Complex.ofRealCLM.contDiff.comp_contDiffOn hlog).mul contDiffOn_const)
  refine hexp.congr fun x (hx : 0 < x) ↦ ?_
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]

/-- For $\mathrm{Re}(\rho) > 0$, `Complex.prabhakarKernel ρ μ ω γ` is $C^\infty$-smooth on
$(0, \infty)$. -/
theorem contDiffOn_prabhakarKernel_Ioi {ρ : ℂ} (hρ : 0 < ρ.re) (μ ω γ : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (prabhakarKernel ρ μ ω γ) (Ioi (0 : ℝ)) := by
  have hprab : ContDiff ℝ (⊤ : ℕ∞) (prabhakar ρ μ γ) :=
    (contDiff_iff_contDiffAt.mpr fun z ↦
      (analyticOnNhd_prabhakar hρ μ γ z (mem_univ z)).contDiffAt).restrict_scalars ℝ
  have hcomp :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ prabhakar ρ μ γ (ω * (x : ℂ) ^ ρ)) (Ioi (0 : ℝ)) :=
    hprab.comp_contDiffOn (contDiffOn_const.mul (contDiffOn_ofReal_cpow_Ioi ρ))
  exact (contDiffOn_ofReal_cpow_Ioi (μ - 1)).mul hcomp

end Complex

namespace Real

/-! ### Real Causal Prabhakar Kernel -/

/-- Real causal Prabhakar kernel
$e_{\rho, \mu}^\gamma(\omega; x) = x^{\mu - 1} E_{\rho, \mu}^\gamma(\omega x^\rho)$ for
$x \in \mathbb{R}$. -/
noncomputable def prabhakarKernel (ρ μ ω γ x : ℝ) : ℝ :=
  x ^ (μ - 1) * prabhakar ρ μ γ (ω * x ^ ρ)

/-- Definitional unfolding of `Real.prabhakarKernel`. -/
lemma prabhakarKernel_def (ρ μ ω γ x : ℝ) :
    prabhakarKernel ρ μ ω γ x = x ^ (μ - 1) * prabhakar ρ μ γ (ω * x ^ ρ) := rfl

/-- Real reduction at $\gamma = 0$: $e_{\rho, \mu}^0(\omega; x) = x^{\mu - 1} / \Gamma(\mu)$. -/
@[simp, grind =]
theorem prabhakarKernel_zero_gamma (ρ μ ω x : ℝ) :
    prabhakarKernel ρ μ ω 0 x = x ^ (μ - 1) / Real.Gamma μ := by
  rw [prabhakarKernel_def, prabhakar_zero_gamma, div_eq_mul_inv]

/-- Real reduction at $\omega = 0$: $e_{\rho, \mu}^\gamma(0; x) = x^{\mu - 1} / \Gamma(\mu)$. -/
@[simp, grind =]
theorem prabhakarKernel_zero_omega (ρ μ γ x : ℝ) :
    prabhakarKernel ρ μ 0 γ x = x ^ (μ - 1) / Real.Gamma μ := by
  rw [prabhakarKernel_def, zero_mul, prabhakar_zero, div_eq_mul_inv]

/-- Vanishing at the origin when $\mu > 1$: $e_{\rho, \mu}^\gamma(\omega; 0) = 0$. -/
theorem prabhakarKernel_zero_of_one_lt {ρ μ ω γ : ℝ} (hμ : 1 < μ) :
    prabhakarKernel ρ μ ω γ 0 = 0 := by
  rw [prabhakarKernel_def, Real.zero_rpow (sub_ne_zero.mpr hμ.ne'), zero_mul]

/-- Strict positivity of `Real.prabhakar` on $[0, \infty)$ for $\rho > 0$, $\mu > 0$, and
$\gamma \ge 0$. -/
theorem prabhakar_pos_of_nonneg {ρ μ γ z : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hγ : 0 ≤ γ)
    (hz : 0 ≤ z) : 0 < prabhakar ρ μ γ z := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · rw [prabhakar_zero_gamma]
    exact inv_pos.mpr (Real.Gamma_pos_of_pos hμ)
  · exact prabhakar_pos hρ hμ hγ_pos hz

/-- Nonnegativity of `Real.prabhakarKernel` on $[0, \infty)$ when $\rho > 0$, $\mu > 0$,
$\omega \ge 0$, and $\gamma \ge 0$. -/
theorem prabhakarKernel_nonneg {ρ μ ω γ x : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hω : 0 ≤ ω)
    (hγ : 0 ≤ γ) (hx : 0 ≤ x) : 0 ≤ prabhakarKernel ρ μ ω γ x := by
  rw [prabhakarKernel_def]
  exact mul_nonneg (Real.rpow_nonneg hx _)
    (prabhakar_pos_of_nonneg hρ hμ hγ (mul_nonneg hω (Real.rpow_nonneg hx _))).le

/-- Strict positivity of `Real.prabhakarKernel` on $(0, \infty)$ when $\rho > 0$, $\mu > 0$,
$\omega \ge 0$, and $\gamma \ge 0$. -/
theorem prabhakarKernel_pos {ρ μ ω γ x : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hω : 0 ≤ ω)
    (hγ : 0 ≤ γ) (hx : 0 < x) : 0 < prabhakarKernel ρ μ ω γ x := by
  rw [prabhakarKernel_def]
  exact mul_pos (Real.rpow_pos_of_pos hx _)
    (prabhakar_pos_of_nonneg hρ hμ hγ (mul_nonneg hω (Real.rpow_pos_of_pos hx _).le))

/-- Continuity of `Real.prabhakarKernel` on $[0, \infty)$ when $\rho > 0$ and $\mu \ge 1$. -/
theorem continuousOn_prabhakarKernel_Ici {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 1 ≤ μ)
    (ω γ : ℝ) : ContinuousOn (prabhakarKernel ρ μ ω γ) (Ici (0 : ℝ)) := by
  have h1 : Continuous (fun x : ℝ ↦ x ^ (μ - 1)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hμ)
  have h2 : Continuous (fun x : ℝ ↦ prabhakar ρ μ γ (ω * x ^ ρ)) :=
    (contDiff_prabhakar hρ μ γ).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hρ.le))
  exact (h1.mul h2).continuousOn

/-- Smoothness of `Real.prabhakarKernel` on $(0, \infty)$ when $\rho > 0$. -/
theorem contDiffOn_prabhakarKernel_Ioi {ρ : ℝ} (hρ : 0 < ρ) (μ ω γ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (prabhakarKernel ρ μ ω γ) (Ioi (0 : ℝ)) := by
  have hpow (p : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x ^ p) (Ioi (0 : ℝ)) :=
    fun x (hx : 0 < x) ↦ (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt
  exact (hpow (μ - 1)).mul
    ((contDiff_prabhakar hρ μ γ).comp_contDiffOn (contDiffOn_const.mul (hpow ρ)))

/-- Continuity of `Real.prabhakarKernel` on $(0, \infty)$ when $\rho > 0$. -/
theorem continuousOn_prabhakarKernel_Ioi {ρ : ℝ} (hρ : 0 < ρ) (μ ω γ : ℝ) :
    ContinuousOn (prabhakarKernel ρ μ ω γ) (Ioi (0 : ℝ)) :=
  (contDiffOn_prabhakarKernel_Ioi hρ μ ω γ).continuousOn

private lemma ascPochhammer_nonneg_of_nonneg (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ (ascPochhammer ℝ n).eval γ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (add_nonneg hγ (Nat.cast_nonneg n))

/-- Monotonicity of `Real.prabhakarKernel` on $[0, \infty)$ when $\rho > 0$, $\mu \ge 1$,
$\omega \ge 0$, and $\gamma \ge 0$. -/
theorem monotoneOn_prabhakarKernel_Ici {ρ μ ω γ : ℝ} (hρ : 0 < ρ) (hμ : 1 ≤ μ)
    (hω : 0 ≤ ω) (hγ : 0 ≤ γ) : MonotoneOn (prabhakarKernel ρ μ ω γ) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hy0 : 0 ≤ y := mem_Ici.mp hy
  have hμ0 : 0 < μ := by linarith
  have hpow : x ^ (μ - 1) ≤ y ^ (μ - 1) := Real.rpow_le_rpow hx0 hxy (sub_nonneg.mpr hμ)
  have hz_le : ω * x ^ ρ ≤ ω * y ^ ρ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hxy hρ.le) hω
  have hz_nn : 0 ≤ ω * x ^ ρ := mul_nonneg hω (Real.rpow_nonneg hx0 _)
  have hprab : prabhakar ρ μ γ (ω * x ^ ρ) ≤ prabhakar ρ μ γ (ω * y ^ ρ) := by
    refine hasSum_le (fun n ↦ ?_) (hasSum_prabhakar hρ μ γ (ω * x ^ ρ))
      (hasSum_prabhakar hρ μ γ (ω * y ^ ρ))
    have hc : 0 ≤ (ascPochhammer ℝ n).eval γ /
        ((n.factorial : ℝ) * Real.Gamma (ρ * n + μ)) :=
      div_nonneg (ascPochhammer_nonneg_of_nonneg n hγ)
        (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_nn hz_le n) hc
  rw [prabhakarKernel_def, prabhakarKernel_def]
  exact mul_le_mul hpow hprab (prabhakar_pos_of_nonneg hρ hμ0 hγ hz_nn).le
    (Real.rpow_nonneg hy0 _)

end Real

namespace Complex

/-- Coercion bridge between `Real.prabhakarKernel` and `Complex.prabhakarKernel` for $x \ge 0$. -/
theorem ofReal_prabhakarKernel {ρ μ ω γ x : ℝ} (hx : 0 ≤ x) :
    (Real.prabhakarKernel ρ μ ω γ x : ℂ) = prabhakarKernel ρ μ ω γ x := by
  rw [Real.prabhakarKernel_def, prabhakarKernel_def, Complex.ofReal_mul, Complex.ofReal_prabhakar,
    Complex.ofReal_cpow hx, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_cpow hx]

end Complex

namespace Real

/-! ### Special Closed Forms and Concave-Monotone Kernel Regimes -/

/-- Closed form $e_{1, 2}^1(\omega; x) = (\mathrm{e}^{\omega x} - 1) / \omega$ for
$\omega \ne 0$. -/
theorem prabhakarKernel_one_two_one_eq {ω : ℝ} (hω : ω ≠ 0) (x : ℝ) :
    prabhakarKernel 1 2 ω 1 x = (Real.exp (ω * x) - 1) / ω := by
  rw [prabhakarKernel_def, prabhakar_one_gamma, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have h := mul_mittagLeffler_one_two (ω * x)
  rw [mul_assoc] at h
  rw [← h, mul_div_cancel_left₀ _ hω]

/-- Strict monotonicity of $e_{1, 2}^1(\omega; \cdot)$ on $[0, d]$ when $\omega \le 0$. -/
theorem strictMonoOn_prabhakarKernel_one_two_one_of_nonpos {ω : ℝ} (hω : ω ≤ 0) (d : ℝ) :
    StrictMonoOn (prabhakarKernel 1 2 ω 1) (Icc 0 d) := by
  intro x _ y _ hxy
  rcases hω.eq_or_lt with rfl | hω_neg
  · simp [show (2 : ℝ) - 1 = 1 by norm_num, hxy]
  · rw [prabhakarKernel_one_two_one_eq hω_neg.ne, prabhakarKernel_one_two_one_eq hω_neg.ne,
      div_eq_mul_inv, div_eq_mul_inv]
    refine mul_lt_mul_of_neg_right ?_ (inv_lt_zero.mpr hω_neg)
    linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy hω_neg)]

/-- Concavity of $e_{1, 2}^1(\omega; \cdot)$ on $[0, d]$ when $\omega \le 0$. -/
theorem concaveOn_prabhakarKernel_one_two_one_of_nonpos {ω : ℝ} (hω : ω ≤ 0) (d : ℝ) :
    ConcaveOn ℝ (Icc 0 d) (prabhakarKernel 1 2 ω 1) := by
  rcases hω.eq_or_lt with rfl | hω_neg
  · refine (concaveOn_id (convex_Icc 0 d)).congr fun x _ ↦ ?_
    simp [show (2 : ℝ) - 1 = 1 by norm_num]
  · have hexp : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (ω * x)) := by
      simpa [Function.comp_def, LinearMap.mulLeft_apply] using
        convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ ω)
    have hsub : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (ω * x) - 1) :=
      hexp.sub (concaveOn_const 1 convex_univ)
    have hconc : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ (Real.exp (ω * x) - 1) / ω) := by
      refine ((hsub.neg).smul (inv_nonneg.mpr (neg_nonneg.mpr hω_neg.le))).congr fun x _ ↦ ?_
      dsimp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hω_neg.ne]
    exact (hconc.subset (subset_univ _) (convex_Icc 0 d)).congr fun x _ ↦
      (prabhakarKernel_one_two_one_eq hω_neg.ne x).symm

/-- Closed form $e_{1, 2}^2(\omega; x) = x \mathrm{e}^{\omega x}$. -/
theorem prabhakarKernel_one_two_two_eq (ω x : ℝ) :
    prabhakarKernel 1 2 ω 2 x = x * Real.exp (ω * x) := by
  have hd : HasDerivAt (mittagLeffler 1 1) (prabhakar 1 (1 + 1) 2 (ω * x)) (ω * x) :=
    hasDerivAt_mittagLeffler zero_lt_one 1 (ω * x)
  rw [show mittagLeffler 1 1 = Real.exp from funext mittagLeffler_one_one,
    show (1 : ℝ) + 1 = 2 by norm_num] at hd
  have hval : prabhakar 1 2 2 (ω * x) = Real.exp (ω * x) :=
    hd.unique (Real.hasDerivAt_exp (ω * x))
  rw [prabhakarKernel_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hval]

/-- Polynomial truncation at $\gamma = -1$:
$E_{\rho, \mu}^{-1}(z) = \Gamma(\mu)^{-1} - z / \Gamma(\rho + \mu)$. -/
theorem prabhakar_neg_one_gamma (ρ μ z : ℝ) :
    prabhakar ρ μ (-1) z = (Real.Gamma μ)⁻¹ - z / Real.Gamma (ρ + μ) := by
  have hpoch : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) →
      (ascPochhammer ℂ n).eval (-1 : ℂ) = 0 := by
    intro n hn
    have hn2 : 2 ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    rw [show k + 2 = (k + 1) + 1 by omega, ascPochhammer_succ_left]
    simp [ascPochhammer_ne_zero_eval_zero (S := ℂ) (Nat.succ_ne_zero k)]
  have hc : Complex.prabhakar (ρ : ℂ) (μ : ℂ) (-1 : ℂ) (z : ℂ) =
      (Complex.Gamma (μ : ℂ))⁻¹ - (z : ℂ) / Complex.Gamma ((ρ : ℂ) + (μ : ℂ)) := by
    rw [Complex.prabhakar_def, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp only [ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add,
        mul_one, one_mul, pow_zero, pow_one, one_div, neg_div]
      ring
    · intro n hn
      rw [hpoch n hn, zero_div, zero_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prabhakar, Complex.ofReal_neg, Complex.ofReal_one, hc, Complex.ofReal_sub,
    Complex.ofReal_inv, Complex.ofReal_div, Complex.Gamma_ofReal, ← Complex.ofReal_add,
    Complex.Gamma_ofReal]

/-- Closed form of the $\gamma = -1$ Prabhakar kernel on $[0, \infty)$ for $\rho > 0$ and
$\mu > 1$:
$e_{\rho, \mu}^{-1}(\omega; x) = x^{\mu - 1} / \Gamma(\mu) -
\omega x^{\rho + \mu - 1} / \Gamma(\rho + \mu)$. -/
theorem prabhakarKernel_neg_one_gamma_eq {ρ μ ω x : ℝ} (hρ : 0 < ρ) (hμ : 1 < μ)
    (hx : 0 ≤ x) :
    prabhakarKernel ρ μ ω (-1) x =
      x ^ (μ - 1) / Real.Gamma μ - ω * x ^ (ρ + μ - 1) / Real.Gamma (ρ + μ) := by
  have hmul : x ^ (μ - 1) * x ^ ρ = x ^ (ρ + μ - 1) := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
        Real.zero_rpow (by linarith), zero_mul]
    · rw [← Real.rpow_add hx_pos]
      congr 1
      ring
  rw [prabhakarKernel_def, prabhakar_neg_one_gamma, mul_sub, ← div_eq_mul_inv]
  congr 1
  rw [← mul_div_assoc, ← mul_assoc, mul_right_comm, hmul, mul_comm (x ^ _)]

/-- Strict monotonicity of $e_{\rho, \mu}^{-1}(\omega; \cdot)$ on $[0, d]$ when $\rho > 0$,
$\mu > 1$, and $\omega \le 0$. -/
theorem strictMonoOn_prabhakarKernel_neg_one_gamma {ρ μ ω : ℝ} (hρ : 0 < ρ) (hμ : 1 < μ)
    (hω : ω ≤ 0) (d : ℝ) : StrictMonoOn (prabhakarKernel ρ μ ω (-1)) (Icc 0 d) := by
  intro x hx y hy hxy
  rw [prabhakarKernel_neg_one_gamma_eq hρ hμ hx.1, prabhakarKernel_neg_one_gamma_eq hρ hμ hy.1]
  have h1 : x ^ (μ - 1) / Real.Gamma μ < y ^ (μ - 1) / Real.Gamma μ :=
    div_lt_div_of_pos_right (Real.rpow_lt_rpow hx.1 hxy (sub_pos.mpr hμ))
      (Real.Gamma_pos_of_pos (by linarith))
  have h2 : (-ω) * x ^ (ρ + μ - 1) / Real.Gamma (ρ + μ) ≤
      (-ω) * y ^ (ρ + μ - 1) / Real.Gamma (ρ + μ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hxy.le (by linarith)) (neg_nonneg.mpr hω))
      (Real.Gamma_pos_of_pos (by linarith)).le
  simp only [neg_mul, neg_div] at h2
  linarith

/-- Concavity of $e_{\rho, \mu}^{-1}(\omega; \cdot)$ on $[0, d]$ when $\rho > 0$, $\mu > 1$,
$\rho + \mu \le 2$, and $\omega \le 0$. -/
theorem concaveOn_prabhakarKernel_neg_one_gamma {ρ μ ω : ℝ} (hρ : 0 < ρ) (hμ : 1 < μ)
    (hρμ : ρ + μ ≤ 2) (hω : ω ≤ 0) (d : ℝ) :
    ConcaveOn ℝ (Icc 0 d) (prabhakarKernel ρ μ ω (-1)) := by
  have h1 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ (Real.Gamma μ)⁻¹ * x ^ (μ - 1)) :=
    (Real.concaveOn_rpow (by linarith) (by linarith)).smul
      (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
  have h2 : ConcaveOn ℝ (Ici (0 : ℝ))
      (fun x : ℝ ↦ ((-ω) / Real.Gamma (ρ + μ)) * x ^ (ρ + μ - 1)) :=
    (Real.concaveOn_rpow (by linarith) (by linarith)).smul
      (div_nonneg (neg_nonneg.mpr hω) (Real.Gamma_pos_of_pos (by linarith)).le)
  refine ((h1.add h2).subset Icc_subset_Ici_self (convex_Icc 0 d)).congr fun x hx ↦ ?_
  rw [prabhakarKernel_neg_one_gamma_eq hρ hμ hx.1]
  dsimp only [Pi.add_apply]
  ring

end Real

/-! ### Higher-Order Iterated Differentiation on $(0, \infty)$ -/

namespace Complex

/-- First-order derivative of `Complex.prabhakarKernel` on $(0, \infty)$: for $\mathrm{Re}(\rho)
> 0$ and $x > 0$,
$\frac{\mathrm{d}}{\mathrm{d}x} e_{\rho, \mu}^\gamma(\omega; x) =
e_{\rho, \mu - 1}^\gamma(\omega; x)$. -/
theorem hasDerivAt_prabhakarKernel_of_pos {ρ : ℂ} (hρ : 0 < ρ.re) (μ ω γ : ℂ) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (prabhakarKernel ρ μ ω γ) (prabhakarKernel ρ (μ - 1) ω γ x) x := by
  have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hd1 :
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (μ - 1)) ((μ - 1) * (x : ℂ) ^ (μ - 1 - 1)) x :=
    (((hasDerivAt_id (x : ℂ)).cpow_const hslit).comp_ofReal).congr_deriv (by dsimp only [id]; ring)
  have hd_in :
      HasDerivAt (fun t : ℝ ↦ ω * (t : ℂ) ^ ρ) (ω * (ρ * (x : ℂ) ^ (ρ - 1))) x :=
    ((((hasDerivAt_id (x : ℂ)).cpow_const hslit).comp_ofReal).const_mul ω).congr_deriv
      (by dsimp only [id]; ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ prabhakar ρ μ γ (ω * (t : ℂ) ^ ρ))
      ((ω * (ρ * (x : ℂ) ^ (ρ - 1))) *
        (γ * prabhakar ρ (ρ + μ) (γ + 1) (ω * (x : ℂ) ^ ρ))) x := by
    have hp :=
      (hasDerivAt_prabhakar hρ μ γ (ω * (x : ℂ) ^ ρ)).hasFDerivAt.restrictScalars ℝ
    refine (hp.comp_hasDerivAt x hd_in).congr_deriv ?_
    simp [smul_eq_mul]
  refine (hd1.mul hd2).congr_deriv ?_
  have hpow :
      (x : ℂ) ^ (μ - 1) * (x : ℂ) ^ (ρ - 1) = (x : ℂ) ^ (μ - 1 - 1) * (x : ℂ) ^ ρ := by
    rw [← Complex.cpow_add _ _ hx_ne, ← Complex.cpow_add _ _ hx_ne]
    congr 1
    ring
  rw [prabhakarKernel_def, ← sub_one_mul_prabhakar_add hρ μ γ (ω * (x : ℂ) ^ ρ)]
  linear_combination ρ * γ * ω * prabhakar ρ (ρ + μ) (γ + 1) (ω * (x : ℂ) ^ ρ) * hpow

/-- Higher-order iterated differentiation of `Complex.prabhakarKernel` on $(0, \infty)$: for
$\mathrm{Re}(\rho) > 0$, $n \in \mathbb{N}$, and $x > 0$,
$\frac{\mathrm{d}^n}{\mathrm{d}x^n} e_{\rho, \mu}^\gamma(\omega; x) =
e_{\rho, \mu - n}^\gamma(\omega; x)$. -/
theorem iteratedDeriv_prabhakarKernel_of_pos {ρ : ℂ} (hρ : 0 < ρ.re) (μ ω γ : ℂ)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (prabhakarKernel ρ μ ω γ) x = prabhakarKernel ρ (μ - n) ω γ x := by
  induction n generalizing μ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hev :
        deriv (prabhakarKernel ρ μ ω γ) =ᶠ[𝓝 x] prabhakarKernel ρ (μ - 1) ω γ := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact (hasDerivAt_prabhakarKernel_of_pos hρ μ ω γ ht).deriv
    rw [hev.iteratedDeriv_eq n, ih (μ - 1)]
    congr 1
    push_cast
    ring

end Complex

namespace Real

/-- First-order derivative of `Real.prabhakarKernel` on $(0, \infty)$: for $\rho > 0$ and $x > 0$,
$\frac{\mathrm{d}}{\mathrm{d}x} e_{\rho, \mu}^\gamma(\omega; x) =
e_{\rho, \mu - 1}^\gamma(\omega; x)$. -/
theorem hasDerivAt_prabhakarKernel_of_pos {ρ : ℝ} (hρ : 0 < ρ) (μ ω γ : ℝ) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (prabhakarKernel ρ μ ω γ) (prabhakarKernel ρ (μ - 1) ω γ x) x := by
  refine (hasDerivAt_rpow_mul_prabhakar hρ μ γ ω hx).congr_deriv ?_
  rw [prabhakarKernel_def]
  congr 2
  ring

/-- Higher-order iterated differentiation of `Real.prabhakarKernel` on $(0, \infty)$: for
$\rho > 0$, $n \in \mathbb{N}$, and $x > 0$,
$\frac{\mathrm{d}^n}{\mathrm{d}x^n} e_{\rho, \mu}^\gamma(\omega; x) =
e_{\rho, \mu - n}^\gamma(\omega; x)$. -/
theorem iteratedDeriv_prabhakarKernel_of_pos {ρ : ℝ} (hρ : 0 < ρ) (μ ω γ : ℝ)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (prabhakarKernel ρ μ ω γ) x = prabhakarKernel ρ (μ - n) ω γ x := by
  induction n generalizing μ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hev :
        deriv (prabhakarKernel ρ μ ω γ) =ᶠ[𝓝 x] prabhakarKernel ρ (μ - 1) ω γ := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact (hasDerivAt_prabhakarKernel_of_pos hρ μ ω γ ht).deriv
    rw [hev.iteratedDeriv_eq n, ih (μ - 1)]
    congr 1
    push_cast
    ring

end Real

/-! ### Complex Gamma Laplace Integral and Prabhakar Kernel Laplace Transforms -/

namespace Complex

/-- Half-line integrability of $x \mapsto \mathrm{e}^{-sx} x^{\mu - 1}$ on $(0, \infty)$ for
$\mathrm{Re}(\mu) > 0$ and $\mathrm{Re}(s) > 0$. -/
theorem integrableOn_cexp_neg_mul_cpow_Ioi {μ s : ℂ} (hμ : 0 < μ.re) (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ (μ - 1))
      (Ioi (0 : ℝ)) :=
  (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi hμ hs).congr_fun
    (fun x _ ↦ by rw [mul_comm, neg_mul]) measurableSet_Ioi

/-- Complex unilateral Gamma Laplace integral: for $\mathrm{Re}(\mu) > 0$ and $\mathrm{Re}(s) > 0$,
$\int_0^\infty \mathrm{e}^{-sx} x^{\mu - 1}\,\mathrm{d}x = \Gamma(\mu) s^{-\mu}$. -/
theorem integral_cexp_neg_mul_cpow_Ioi {μ s : ℂ} (hμ : 0 < μ.re) (hs : 0 < s.re) :
    (∫ x in Ioi (0 : ℝ), Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ (μ - 1)) =
      Complex.Gamma μ * s ^ (-μ) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [mul_comm, neg_mul],
    Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hμ hs]

private lemma norm_ascPochhammer_le_ofReal (γ : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval γ‖ ≤ (ascPochhammer ℝ n).eval ‖γ‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hadd : ‖γ + (n : ℂ)‖ ≤ ‖γ‖ + (n : ℝ) := by
      simpa using norm_add_le γ (n : ℂ)
    exact mul_le_mul ih hadd (norm_nonneg _)
      (Real.ascPochhammer_nonneg_of_nonneg n (norm_nonneg γ))

private lemma realGamma_re_div_norm_Gamma_le {z : ℂ} (hz : 1 ≤ z.re) :
    Real.Gamma z.re / ‖Complex.Gamma z‖ ≤ Real.exp 4 * Real.exp (π * |z.im| / 2) := by
  have hz_pos : 0 < z.re := by linarith
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
  have hzre_ne : (z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
  have harg_z : |z.arg| ≤ π - π / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)]
  have harg_re : |(z.re : ℂ).arg| ≤ π - π / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hz_pos.le, abs_zero]
    linarith [Real.pi_pos]
  have hst_z := (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (δ := π / 2)
    (by positivity) harg_z hz_ne).le
  have hst_re := (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (δ := π / 2)
    (by positivity) harg_re hzre_ne).le
  have hsin : Real.sin (π / 2 / 2) ^ 2 = 1 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsin] at hst_z hst_re
  have hz_norm_ge : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hz_norm_ge1 : 1 ≤ ‖z‖ := hz.trans hz_norm_ge
  have herr_z : 1 / (12 * (1 / 2) * ‖z‖) ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
  have herr_re : 1 / (12 * (1 / 2) * z.re) ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
  have hlog_re : Real.log ‖Complex.Gamma (z.re : ℂ)‖ = Real.log (Real.Gamma z.re) := by
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hz_pos).le]
  have hlow_z := (abs_le.mp hst_z).1
  have hhigh_re := (abs_le.mp hst_re).2
  rw [hlog_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.norm_real,
    Real.norm_of_nonneg hz_pos.le] at hhigh_re
  have hlog_mono : (z.re - 1 / 2) * Real.log z.re ≤ (z.re - 1 / 2) * Real.log ‖z‖ :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hz_pos hz_norm_ge) (by linarith)
  have him_arg : z.im * z.arg ≤ π * |z.im| / 2 := by
    calc z.im * z.arg ≤ |z.im * z.arg| := le_abs_self _
      _ = |z.im| * |z.arg| := abs_mul _ _
      _ ≤ |z.im| * (π / 2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = π * |z.im| / 2 := by ring
  have hG_pos : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz_pos)
  have hlog_diff : Real.log (Real.Gamma z.re / ‖Complex.Gamma z‖) ≤ 4 + π * |z.im| / 2 := by
    rw [Real.log_div (Real.Gamma_pos_of_pos hz_pos).ne' hG_pos.ne']
    linarith
  rw [← Real.exp_add, ← Real.exp_log (div_pos (Real.Gamma_pos_of_pos hz_pos) hG_pos)]
  exact Real.exp_le_exp.mpr hlog_diff

private noncomputable def complexPrabhakarLaplaceTerm
    (ρ μ ω γ s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-s * (x : ℂ)) * ((x : ℂ) ^ (μ - 1) *
    ((ascPochhammer ℂ n).eval γ / ((n.factorial : ℂ) * Complex.Gamma (ρ * n + μ)) *
      (ω * (x : ℂ) ^ ρ) ^ n))

private lemma complexPrabhakarLaplaceTerm_eq_on {ρ μ ω γ s : ℂ} {x : ℝ}
    (hx : x ∈ Ioi (0 : ℝ)) (n : ℕ) :
    complexPrabhakarLaplaceTerm ρ μ ω γ s n x =
      ((ascPochhammer ℂ n).eval γ /
        ((n.factorial : ℂ) * Complex.Gamma (ρ * n + μ)) * ω ^ n) *
        (Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ (ρ * n + μ - 1)) := by
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  dsimp only [complexPrabhakarLaplaceTerm]
  have hpow : ((x : ℂ) ^ ρ) ^ n = (x : ℂ) ^ (ρ * (n : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hx_ne, ← exp_natCast_mul,
      Complex.cpow_def_of_ne_zero hx_ne]
    congr 1
    ring
  have hmul :
      (x : ℂ) ^ (μ - 1) * (x : ℂ) ^ (ρ * (n : ℂ)) = (x : ℂ) ^ (ρ * (n : ℂ) + μ - 1) := by
    rw [← Complex.cpow_add _ _ hx_ne]
    congr 1
    ring
  rw [mul_pow, hpow]
  linear_combination ((ascPochhammer ℂ n).eval γ /
    ((n.factorial : ℂ) * Complex.Gamma (ρ * n + μ)) * ω ^ n) *
    Complex.exp (-s * (x : ℂ)) * hmul

private lemma integrableOn_complexPrabhakarLaplaceTerm {ρ μ s : ℂ} (hρ : 0 < ρ.re)
    (hμ : 0 < μ.re) (ω γ : ℂ) (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (complexPrabhakarLaplaceTerm ρ μ ω γ s n) (Ioi (0 : ℝ)) := by
  have hpos : 0 < (ρ * (n : ℂ) + μ).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero]
    positivity
  exact IntegrableOn.congr_fun ((integrableOn_cexp_neg_mul_cpow_Ioi hpos hs).const_mul _)
    (fun x hx ↦ (complexPrabhakarLaplaceTerm_eq_on hx n).symm) measurableSet_Ioi

private lemma integral_norm_complexPrabhakarLaplaceTerm {ρ μ s : ℂ} (hρ : 0 < ρ.re)
    (hμ : 0 < μ.re) (ω γ : ℂ) (hs : 0 < s.re) (n : ℕ) :
    (∫ x in Ioi (0 : ℝ), ‖complexPrabhakarLaplaceTerm ρ μ ω γ s n x‖) =
      ‖(ascPochhammer ℂ n).eval γ‖ /
        ((n.factorial : ℝ) * ‖Complex.Gamma (ρ * n + μ)‖) *
        ‖ω‖ ^ n * ((1 / s.re) ^ (ρ.re * n + μ.re) * Real.Gamma (ρ.re * n + μ.re)) := by
  have hpos : 0 < ρ.re * (n : ℝ) + μ.re := by positivity
  have hcongr : (∫ x in Ioi (0 : ℝ), ‖complexPrabhakarLaplaceTerm ρ μ ω γ s n x‖) =
      ∫ x in Ioi (0 : ℝ),
        (‖(ascPochhammer ℂ n).eval γ‖ /
          ((n.factorial : ℝ) * ‖Complex.Gamma (ρ * n + μ)‖) * ‖ω‖ ^ n) *
          (x ^ (ρ.re * n + μ.re - 1) * Real.exp (-(s.re * x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := mem_Ioi.mp hx
    rw [complexPrabhakarLaplaceTerm_eq_on hx n, norm_mul, norm_mul, norm_div, norm_mul,
      Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_exp,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre1 : (-s * (x : ℂ)).re = -(s.re * x) := by simp
    have hre2 : (ρ * (n : ℂ) + μ - 1).re = ρ.re * (n : ℝ) + μ.re - 1 := by simp
    rw [hre1, hre2, mul_comm (Real.exp _)]
  rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hs]

private lemma summable_integral_norm_complexPrabhakarLaplaceTerm {ρ μ ω γ s : ℂ}
    (hρ : 0 < ρ.re) (hμ : 0 < μ.re) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    Summable fun n : ℕ ↦
      ∫ x in Ioi (0 : ℝ), ‖complexPrabhakarLaplaceTerm ρ μ ω γ s n x‖ := by
  have hsρ_pos : 0 < s.re ^ ρ.re := Real.rpow_pos_of_pos hs ρ.re
  let q : ℝ := ‖ω‖ * Real.exp (π * |ρ.im| / 2) / s.re ^ ρ.re
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : |q| < 1 := by
    rwa [abs_of_nonneg hq_nn, div_lt_one hsρ_pos]
  let C : ℝ := Real.exp 4 * Real.exp (π * |μ.im| / 2) * s.re ^ (-μ.re)
  have hC_nn : 0 ≤ C := by positivity
  have hmaj : Summable fun n : ℕ ↦ C * (Ring.multichoose ‖γ‖ n * q ^ n) :=
    (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
      (r := ‖γ‖) hq_lt).summable.mul_left C
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 ≤ ρ.re * (N : ℝ) + μ.re := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - μ.re) / ρ.re)
    refine ⟨N, ?_⟩
    have := (div_lt_iff₀ hρ).mp hN
    linarith
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (hmaj.comp_injective (add_left_injective N))
  set n : ℕ := k + N
  have hn_re : 1 ≤ (ρ * (n : ℂ) + μ).re := by
    have hkN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_left N k
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero]
    nlinarith
  have hgam : Real.Gamma (ρ.re * n + μ.re) / ‖Complex.Gamma (ρ * n + μ)‖ ≤
      Real.exp 4 * Real.exp (π * |μ.im| / 2) * (Real.exp (π * |ρ.im| / 2)) ^ n := by
    have hst := realGamma_re_div_norm_Gamma_le hn_re
    have hre : (ρ * (n : ℂ) + μ).re = ρ.re * (n : ℝ) + μ.re := by simp
    have him : |(ρ * (n : ℂ) + μ).im| ≤ |ρ.im| * (n : ℝ) + |μ.im| := by
      have him_eq : (ρ * (n : ℂ) + μ).im = ρ.im * (n : ℝ) + μ.im := by simp
      rw [him_eq]
      calc |ρ.im * (n : ℝ) + μ.im| ≤ |ρ.im * (n : ℝ)| + |μ.im| := abs_add_le _ _
        _ = |ρ.im| * (n : ℝ) + |μ.im| := by rw [abs_mul, Nat.abs_cast]
    rw [hre] at hst
    refine hst.trans ?_
    rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add (π * |μ.im| / 2)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos 4).le
    nlinarith [Real.pi_pos]
  have hspow : (1 / s.re) ^ (ρ.re * (n : ℝ) + μ.re) = s.re ^ (-μ.re) / (s.re ^ ρ.re) ^ n := by
    rw [one_div, Real.inv_rpow hs.le, Real.rpow_add hs, Real.rpow_mul hs.le, Real.rpow_natCast,
      Real.rpow_neg hs.le]
    field_simp [(pow_pos hsρ_pos n).ne']
  have hpoch :
      ‖(ascPochhammer ℂ n).eval γ‖ / (n.factorial : ℝ) ≤ Ring.multichoose ‖γ‖ n := by
    have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (‖γ‖ : ℝ) n
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_le_iff₀ hfac, mul_comm, hm]
    exact norm_ascPochhammer_le_ofReal γ n
  rw [integral_norm_complexPrabhakarLaplaceTerm hρ hμ ω γ hs n, hspow]
  calc ‖(ascPochhammer ℂ n).eval γ‖ /
          ((n.factorial : ℝ) * ‖Complex.Gamma (ρ * n + μ)‖) *
          ‖ω‖ ^ n * (s.re ^ (-μ.re) / (s.re ^ ρ.re) ^ n * Real.Gamma (ρ.re * n + μ.re))
      = (‖(ascPochhammer ℂ n).eval γ‖ / (n.factorial : ℝ)) *
          (Real.Gamma (ρ.re * n + μ.re) / ‖Complex.Gamma (ρ * n + μ)‖) *
          (s.re ^ (-μ.re) * (‖ω‖ ^ n / (s.re ^ ρ.re) ^ n)) := by ring
    _ ≤ Ring.multichoose ‖γ‖ n *
          (Real.exp 4 * Real.exp (π * |μ.im| / 2) * (Real.exp (π * |ρ.im| / 2)) ^ n) *
          (s.re ^ (-μ.re) * (‖ω‖ ^ n / (s.re ^ ρ.re) ^ n)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hpoch hgam (by positivity) (le_trans (by positivity) hpoch)
    _ = C * (Ring.multichoose ‖γ‖ n * q ^ n) := by
        dsimp only [C, q]
        rw [div_pow, mul_pow]
        ring

/-- Half-line integrability of the damped complex Prabhakar kernel
$x \mapsto \mathrm{e}^{-sx} e_{\rho, \mu}^\gamma(\omega; x)$ on $(0, \infty)$ under
$\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\mu) > 0$, $\mathrm{Re}(s) > 0$, and
$\|\omega\| \mathrm{e}^{\pi |\mathrm{Im}(\rho)| / 2} < (\mathrm{Re}\,s)^{\mathrm{Re}(\rho)}$. -/
theorem integrableOn_cexp_neg_mul_prabhakarKernel {ρ μ ω γ s : ℂ} (hρ : 0 < ρ.re)
    (hμ : 0 < μ.re) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * prabhakarKernel ρ μ ω γ x)
      (Ioi (0 : ℝ)) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := complexPrabhakarLaplaceTerm ρ μ ω γ s
  have hF_int : ∀ n : ℕ, Integrable (F n) ν :=
    fun n ↦ integrableOn_complexPrabhakarLaplaceTerm hρ hμ ω γ hs n
  have hsum_norm : Summable fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂ν :=
    summable_integral_norm_complexPrabhakarLaplaceTerm hρ hμ hs hdom
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * prabhakarKernel ρ μ ω γ x) ν :=
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-s * (x : ℂ))).continuousOn.mul
      (contDiffOn_prabhakarKernel_Ioi hρ μ ω γ).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  refine ⟨hmeas, ?_⟩
  have hae :
      (fun x : ℝ ↦ ‖Complex.exp (-s * (x : ℂ)) * prabhakarKernel ρ μ ω γ x‖ₑ) ≤ᵐ[ν]
        fun x : ℝ ↦ ∑' n : ℕ, ‖F n x‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    dsimp only [F, complexPrabhakarLaplaceTerm]
    rw [prabhakarKernel_def, ← (hasSum_prabhakar hρ μ γ (ω * (x : ℂ) ^ ρ)).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_left]
    exact eNorm_tsum_le_tsum_eNorm (f := fun n ↦ F n x)
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_tsum fun n ↦ (hF_int n).1.eNorm]
  have hl (n : ℕ) : ∫⁻ x, ‖F n x‖ₑ ∂ν = ‖∫ x, ‖F n x‖ ∂ν‖ₑ := by
    dsimp only [eNorm]
    rw [lintegral_coe_eq_integral _ (hF_int n).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [coe_nnNorm]
  simp_rw [hl]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top

end Complex

namespace PaleyWiener

private lemma multichoose_complex_eq_ascPochhammer_div_factorial (γ : ℂ) (n : ℕ) :
    Ring.multichoose γ n = (ascPochhammer ℂ n).eval γ / (n.factorial : ℂ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← h]
  field_simp [hfac]

private lemma norm_mul_cpow_neg_lt_one {ρ ω s : ℂ} (hρ : 0 < ρ.re) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    ‖ω * s ^ (-ρ)‖ < 1 := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hs_norm : s.re ≤ ‖s‖ := Complex.re_le_norm s
  have harg : |s.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  have hsρ_pos : 0 < s.re ^ ρ.re := Real.rpow_pos_of_pos hs ρ.re
  have h1 : ‖s‖ ^ (-ρ.re) ≤ (s.re ^ ρ.re)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg s)]
    exact inv_anti₀ hsρ_pos (Real.rpow_le_rpow hs.le hs_norm hρ.le)
  have h2 : Real.exp (s.arg * ρ.im) ≤ Real.exp (π * |ρ.im| / 2) := by
    refine Real.exp_le_exp.mpr ?_
    calc s.arg * ρ.im ≤ |s.arg * ρ.im| := le_abs_self _
      _ = |s.arg| * |ρ.im| := abs_mul _ _
      _ ≤ (π / 2) * |ρ.im| := mul_le_mul_of_nonneg_right harg.le (abs_nonneg _)
      _ = π * |ρ.im| / 2 := by ring
  have hcpow : ‖s ^ (-ρ)‖ ≤ (s.re ^ ρ.re)⁻¹ * Real.exp (π * |ρ.im| / 2) := by
    rw [Complex.norm_cpow_of_ne_zero hs_ne, Complex.neg_re, Complex.neg_im, mul_neg, Real.exp_neg,
      div_inv_eq_mul]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (inv_nonneg.mpr hsρ_pos.le)
  calc ‖ω * s ^ (-ρ)‖ = ‖ω‖ * ‖s ^ (-ρ)‖ := norm_mul _ _
    _ ≤ ‖ω‖ * ((s.re ^ ρ.re)⁻¹ * Real.exp (π * |ρ.im| / 2)) :=
        mul_le_mul_of_nonneg_left hcpow (norm_nonneg ω)
    _ = ‖ω‖ * Real.exp (π * |ρ.im| / 2) / s.re ^ ρ.re := by ring
    _ < 1 := (div_lt_one hsρ_pos).mpr hdom

/-- Unilateral complex Laplace transform of the complex Prabhakar kernel: for
$\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\mu) > 0$, $\mathrm{Re}(s) > 0$, and
$\|\omega\| \mathrm{e}^{\pi |\mathrm{Im}(\rho)| / 2} < (\mathrm{Re}\,s)^{\mathrm{Re}(\rho)}$,
$(\mathcal{L} e_{\rho, \mu}^\gamma(\omega; \cdot))(s) =
s^{-\mu} (1 - \omega s^{-\rho})^{-\gamma}$ for every $\gamma \in \mathbb{C}$. -/
theorem oneSidedLaplace_prabhakarKernel {ρ μ ω γ s : ℂ} (hρ : 0 < ρ.re) (hμ : 0 < μ.re)
    (hs : 0 < s.re) (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    oneSidedLaplace (Complex.prabhakarKernel ρ μ ω γ) s =
      s ^ (-μ) * (1 - ω * s ^ (-ρ)) ^ (-γ) := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := Complex.complexPrabhakarLaplaceTerm ρ μ ω γ s
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun n ↦ Complex.integrableOn_complexPrabhakarLaplaceTerm hρ hμ ω γ hs n)
    (Complex.summable_integral_norm_complexPrabhakarLaplaceTerm hρ hμ hs hdom)
  have hint_eq : oneSidedLaplace (Complex.prabhakarKernel ρ μ ω γ) s =
      ∫ x, (∑' n : ℕ, F n x) ∂ν := by
    rw [oneSidedLaplace_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [F, Complex.complexPrabhakarLaplaceTerm]
    rw [Complex.prabhakarKernel_def,
      ← (Complex.hasSum_prabhakar hρ μ γ (ω * (x : ℂ) ^ ρ)).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_left]
  have hterm : ∀ n : ℕ, (∫ x, F n x ∂ν) =
      s ^ (-μ) * (Ring.multichoose γ n * (ω * s ^ (-ρ)) ^ n) := fun n ↦ by
    have hpos : 0 < (ρ * (n : ℂ) + μ).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
        sub_zero]
      positivity
    have hG_ne : Complex.Gamma (ρ * (n : ℂ) + μ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hpos
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hspow : s ^ (-(ρ * (n : ℂ) + μ)) = s ^ (-μ) * (s ^ (-ρ)) ^ n := by
      rw [neg_add, add_comm, Complex.cpow_add _ _ hs_ne]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.cpow_def_of_ne_zero hs_ne,
        ← Complex.exp_natCast_mul]
      congr 1
      ring
    dsimp only [F, ν]
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
        Complex.complexPrabhakarLaplaceTerm_eq_on hx n,
      integral_const_mul, Complex.integral_cexp_neg_mul_cpow_Ioi hpos hs, hspow,
      multichoose_complex_eq_ascPochhammer_div_factorial, mul_pow]
    field_simp [hG_ne, hfac]
  have hq : ‖ω * s ^ (-ρ)‖ < 1 := norm_mul_cpow_neg_lt_one hρ hs hdom
  have hbinom := (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
    (r := γ) hq).mul_left (s ^ (-μ))
  rw [funext hterm] at htsum
  rw [hint_eq, htsum.unique hbinom, one_div, ← Complex.cpow_neg]

/-- Unilateral Laplace transform of the complex Prabhakar kernel at positive real parameters
$\rho > 0$ and $s > 0$ with $\|\omega s^{-\rho}\| < 1$. -/
theorem oneSidedLaplace_prabhakarKernel_of_pos_real {ρ s : ℝ} {μ ω γ : ℂ}
    (hρ : 0 < ρ) (hμ : 0 < μ.re) (hs : 0 < s)
    (hdom : ‖ω * (s : ℂ) ^ (-(ρ : ℂ))‖ < 1) :
    oneSidedLaplace (Complex.prabhakarKernel (ρ : ℂ) μ ω γ) (s : ℂ) =
      (s : ℂ) ^ (-μ) * (1 - ω * (s : ℂ) ^ (-(ρ : ℂ))) ^ (-γ) := by
  have hsρ_pos : 0 < s ^ ρ := Real.rpow_pos_of_pos hs ρ
  have hdom' : ‖ω‖ * Real.exp (π * |(ρ : ℂ).im| / 2) < (s : ℂ).re ^ (ρ : ℂ).re := by
    rw [Complex.ofReal_im, abs_zero, mul_zero, zero_div, Real.exp_zero, mul_one,
      Complex.ofReal_re, Complex.ofReal_re]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.neg_re, Complex.ofReal_re,
      Real.rpow_neg hs.le, ← div_eq_mul_inv, div_lt_one hsρ_pos] at hdom
    exact hdom
  exact oneSidedLaplace_prabhakarKernel (by simpa using hρ) hμ (by simpa using hs) hdom'

end PaleyWiener

namespace Real

/-- Half-line integrability of the damped real Prabhakar kernel
$x \mapsto \mathrm{e}^{-sx} e_{\rho, \mu}^\gamma(\omega; x)$ on $(0, \infty)$ for $\rho > 0$,
$\mu > 0$, $s > 0$, $|\omega| < s^\rho$, and arbitrary real $\gamma \in \mathbb{R}$. -/
theorem integrableOn_exp_neg_mul_prabhakarKernel {ρ μ ω γ s : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (hs : 0 < s) (hω : |ω| < s ^ ρ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * prabhakarKernel ρ μ ω γ x)
      (Ioi (0 : ℝ)) := by
  have hdom :
      ‖(ω : ℂ)‖ * Real.exp (π * |(ρ : ℂ).im| / 2) < (s : ℂ).re ^ (ρ : ℂ).re := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hω
  have hc := Complex.integrableOn_cexp_neg_mul_prabhakarKernel (ρ := (ρ : ℂ)) (μ := (μ : ℂ))
    (ω := (ω : ℂ)) (γ := (γ : ℂ)) (s := (s : ℂ))
    (by simpa using hρ) (by simpa using hμ) (by simpa using hs) hdom
  refine hc.re.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  have hcoe : Complex.exp (-(s : ℂ) * (x : ℂ)) * Complex.prabhakarKernel ρ μ ω γ x =
      ((Real.exp (-s * x) * prabhakarKernel ρ μ ω γ x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prabhakarKernel hx.le, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg]
  change (Complex.exp (-(s : ℂ) * (x : ℂ)) * Complex.prabhakarKernel ρ μ ω γ x).re = _
  rw [hcoe, Complex.ofReal_re]

end Real

namespace LaplaceTransform

/-- Unilateral real Laplace transform of the real Prabhakar kernel for $\rho > 0$, $\mu > 0$,
$s > 0$, $|\omega| < s^\rho$, and arbitrary real $\gamma \in \mathbb{R}$:
$\mathcal{L}_{\mathbb{R}}\{e_{\rho, \mu}^\gamma(\omega; \cdot)\}(s) =
s^{-\mu} (1 - \omega s^{-\rho})^{-\gamma}$. -/
theorem realLaplaceTransform_prabhakarKernel {ρ μ ω γ s : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (hs : 0 < s) (hω : |ω| < s ^ ρ) :
    realLaplaceTransform (Real.prabhakarKernel ρ μ ω γ) s =
      s ^ (-μ) * (1 - ω * s ^ (-ρ)) ^ (-γ) := by
  have hsρ_pos : 0 < s ^ ρ := Real.rpow_pos_of_pos hs ρ
  have hsub_pos : 0 < 1 - ω * s ^ (-ρ) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, sub_pos, div_lt_one hsρ_pos]
    exact lt_of_le_of_lt (le_abs_self ω) hω
  have hdom :
      ‖(ω : ℂ)‖ * Real.exp (π * |(ρ : ℂ).im| / 2) < (s : ℂ).re ^ (ρ : ℂ).re := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hω
  have hlap := PaleyWiener.oneSidedLaplace_prabhakarKernel (ρ := (ρ : ℂ)) (μ := (μ : ℂ))
    (ω := (ω : ℂ)) (γ := (γ : ℂ)) (s := (s : ℂ))
    (by simpa using hρ) (by simpa using hμ) (by simpa using hs) hdom
  apply Complex.ofReal_injective
  have hlhs : (realLaplaceTransform (Real.prabhakarKernel ρ μ ω γ) s : ℂ) =
      PaleyWiener.oneSidedLaplace (Complex.prabhakarKernel ρ μ ω γ) (s : ℂ) := by
    rw [realLaplaceTransform_def, PaleyWiener.oneSidedLaplace_def, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_prabhakarKernel hx.le]
  rw [hlhs, hlap, Complex.ofReal_mul, Complex.ofReal_cpow hs.le, Complex.ofReal_neg,
    Complex.ofReal_cpow hsub_pos.le, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_cpow hs.le, Complex.ofReal_neg]

end LaplaceTransform

/-! ### Non-Vacuity and Sharpness Witnesses -/

namespace Real

/-- Positive evaluation witness: $e_{1, 2}^1(1; 1) = \mathrm{e} - 1$. -/
theorem prabhakarKernel_one_two_one_at_one : prabhakarKernel 1 2 1 1 1 = Real.exp 1 - 1 := by
  rw [prabhakarKernel_one_two_one_eq one_ne_zero, one_mul, div_one]

end Real

namespace Complex

/-- Sharpness witness for the half-plane dominance condition: for $\rho = \mu = \omega = \gamma
= 1$ and $s = \tfrac{1}{2} + 2\mathrm{i}$ (where $\|\omega\| < \|s\|$ holds, but
$\|\omega\| = 1 > \tfrac{1}{2} = \mathrm{Re}(s)$), the damped kernel
$x \mapsto \mathrm{e}^{-sx} e_{1, 1}^1(1; x)$ fails to be integrable on $(0, \infty)$. -/
theorem not_integrableOn_cexp_neg_mul_prabhakarKernel_example :
    ¬ IntegrableOn (fun x : ℝ ↦ Complex.exp (-(1 / 2 + 2 * Complex.I) * (x : ℂ)) *
      prabhakarKernel 1 1 1 1 x) (Ioi (0 : ℝ)) := by
  intro hint
  have hle : (1 : ℝ≥0∞) * volume (Ioi (0 : ℝ)) ≤
      ∫⁻ x in Ioi (0 : ℝ), ‖Complex.exp (-(1 / 2 + 2 * Complex.I) * (x : ℂ)) *
        prabhakarKernel 1 1 1 1 x‖ₑ := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [prabhakarKernel_one_one_one, one_mul, ← Complex.exp_add, ← ENNReal.ofReal_one,
      ← ofReal_norm, Complex.norm_exp]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have hre : (-(1 / 2 + 2 * Complex.I) * (x : ℂ) + (x : ℂ)).re = x / 2 := by
      simp
      ring
    rw [hre]
    linarith
  rw [Real.volume_Ioi, ENNReal.mul_top one_ne_zero] at hle
  exact (lt_of_le_of_lt hle hint.2).ne rfl

end Complex
