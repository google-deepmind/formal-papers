module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Mittag-Leffler Resolvent Kernels, Causal Convolutions, and Scalar ODE $L^p$ Estimates

Develops negative-axis reciprocal stability and uniform parameter bounds for two-parameter
Mittag-Leffler functions $E_{\alpha, \beta}(-x)$, causal Abel and Mittag-Leffler Volterra kernels
on $(0, \infty)$ with Young and split-interval causal convolution bounds and exact fractional
resolvent identities, and $L^p$ energy inequalities for first-order linear scalar ordinary
differential equations on $[0, T]$, proved under standard Lean axioms.

See R. Gorenflo, A. A. Kilbas, F. Mainardi, and S. V. Rogosin, *Mittag-Leffler Functions, Related
Topics and Applications*, Springer (2014), and B. Kaltenbacher and W. Rundell, *Inverse Problems
for Fractional Partial Differential Equations*, AMS Graduate Studies in Mathematics 230 (2023).

## Main declarations

* `Real.one_div_mittagLefflerOne_neg_le`, `Real.inv_one_add_gamma_mul_le_mittagLefflerOne_neg`:
  sharp reciprocal bound $1 / E_\alpha(-x) \le 1 + \Gamma(1 - \alpha) x$ ($0 < \alpha < 1$,
  $x \ge 0$).
* `Real.exists_uniform_bound_mittagLeffler_neg`: uniform bound $|E_{\alpha, \beta}(-x)| \le M$
  for $\alpha \in (0, 1]$, $\beta \ge 0$, and $x \ge 0$.
* `Real.abelKernel`, `Real.mittagLefflerKernel`, `Real.causalConv`,
  `Real.eLpNorm_causalConv_Ioo_le`, `Real.abs_causalConv_le_of_split`: causal Volterra kernels
  and causal convolution $L^p$/$L^\infty$ bounds.
* `Real.causalConv_mittagLefflerKernel_abelKernel`,
  `Real.mittagLefflerOne_sub_mittagLefflerKernel_eq_causalConv`,
  `Real.mittagLefflerKernel_self_sub_exp_eq_causalConv`: fractional resolvent identities.
* `Real.rpow_add_mul_integral_rpow_le_of_ode`, `Real.abs_le_rpow_mul_integral_rpow_of_ode`,
  `Real.integral_rpow_le_of_ode`: scalar linear ODE $L^p$ energy and Duhamel inequalities.

## References

* Barbara Kaltenbacher, William Rundell, *Regularising the Cauchy problem for Laplace's equation
  by fractional operators*, arXiv:2309.13617 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Convolution ENNReal Real Topology

namespace Real

private lemma integrableOn_mul_of_continuousOn_Icc {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : IntegrableOn g (Ioo a b)) :
    IntegrableOn (fun x ↦ f x * g x) (Ioo a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hg.norm.const_mul (max M 0)).mono' (((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right
    ((hM x (Ioo_subset_Icc_self hx)).trans (le_max_left M 0)) (norm_nonneg _))

/-! ### Part 1: Negative-Axis Reciprocal Stability Bound on $E_\alpha(-x)$ -/

private lemma integrableOn_beta_mittagLeffler_Ioo {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (x : ℝ) :
    IntegrableOn (fun s ↦ (1 - s) ^ (β - α - 1) * s ^ (α - 1) * mittagLeffler α α (x * s ^ α))
      (Ioo 0 1) :=
  IntegrableOn.congr_fun (integrableOn_mul_of_continuousOn_Icc
    ((contDiff_mittagLeffler hα α).continuous.comp_continuousOn ((continuousOn_const (c := x)).mul
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le)))
    (IntegrableOn.congr_fun (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨hα, sub_pos.mpr hαβ⟩) (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo))
    (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo

/-- Negative-axis Beta-integral comparison $E_{\alpha, \alpha + 1}(-x) \le \Gamma(1 - \alpha)
E_\alpha(-x)$ for $0 < \alpha < 1$ and $x \ge 0$. -/
theorem mittagLeffler_add_one_neg_le_gamma_mul_mittagLefflerOne_neg {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    mittagLeffler α (α + 1) (-x) ≤ Gamma (1 - α) * mittagLefflerOne α (-x) := by
  have h1 : α < α + 1 := by linarith
  rw [mittagLeffler_eq_integral_beta hα0 h1 (-x), mittagLefflerOne_def,
    mittagLeffler_eq_integral_beta hα0 hα1 (-x),
    mul_inv_cancel_left₀ (Gamma_pos_of_pos (sub_pos.mpr hα1)).ne',
    show α + 1 - α = (1 : ℝ) by ring, Gamma_one, inv_one, one_mul,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hint := integrableOn_beta_mittagLeffler_Ioo hα0 h1 (-x)
  rw [show α + 1 - α - 1 = (1 : ℝ) - 1 by ring] at hint
  refine setIntegral_mono_on hint (integrableOn_beta_mittagLeffler_Ioo hα0 hα1 (-x))
    measurableSet_Ioo fun s hs ↦ ?_
  have h1s : 1 ≤ (1 - s) ^ (1 - α - 1) := by
    simpa [show (1 : ℝ) - α - 1 = -α by ring] using
      one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hs.2) (by linarith [hs.1]) (by linarith)
  have hml : 0 < mittagLeffler α α (-x * s ^ α) := (show -x * s ^ α = -(x * s ^ α) by ring) ▸
    mittagLeffler_neg_pos hα0 hα1.le le_rfl (mul_nonneg hx (rpow_nonneg hs.1.le α))
  simpa [sub_self, rpow_zero, one_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right h1s (mul_nonneg (rpow_nonneg hs.1.le _) hml.le)

/-- Sharp linear upper bound $1 / E_\alpha(-x) \le 1 + \Gamma(1 - \alpha) x$ for $0 < \alpha < 1$
and $x \ge 0$. -/
theorem one_div_mittagLefflerOne_neg_le {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    1 / mittagLefflerOne α (-x) ≤ 1 + Gamma (1 - α) * x := by
  rw [div_le_iff₀ (mittagLefflerOne_def α (-x) ▸ mittagLeffler_neg_pos hα0 hα1.le hα1.le hx)]
  have hshift := mul_mittagLeffler_add_left hα0 1 (-x)
  rw [Gamma_one, inv_one, ← mittagLefflerOne_def] at hshift
  linarith [mul_le_mul_of_nonneg_left
    (mittagLeffler_add_one_neg_le_gamma_mul_mittagLefflerOne_neg hα0 hα1 hx) hx]

/-- Lower reciprocal bound $(1 + \Gamma(1 - \alpha) x)^{-1} \le E_\alpha(-x)$ for $0 < \alpha < 1$
and $x \ge 0$. -/
theorem inv_one_add_gamma_mul_le_mittagLefflerOne_neg {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    (1 + Gamma (1 - α) * x)⁻¹ ≤ mittagLefflerOne α (-x) := by
  have hpos := mittagLefflerOne_def α (-x) ▸ mittagLeffler_neg_pos hα0 hα1.le hα1.le hx
  have hden : 0 < 1 + Gamma (1 - α) * x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Gamma_pos_of_pos (sub_pos.mpr hα1)).le hx)
  have h := (div_le_iff₀ hpos).mp (one_div_mittagLefflerOne_neg_le hα0 hα1 hx)
  exact (inv_le_iff_one_le_mul₀' hden).mpr (by linarith)

/-- Equality at $x = 0$ in `Real.one_div_mittagLefflerOne_neg_le`. -/
theorem one_div_mittagLefflerOne_neg_zero (α : ℝ) :
    1 / mittagLefflerOne α (-(0 : ℝ)) = 1 + Gamma (1 - α) * 0 := by simp

/-! ### Part 2: Uniform Bound on $E_{\alpha, \beta}(-x)$ for $\alpha \in (0, 1]$, $\beta \ge 0$ -/

private lemma cos_two_pi_div_three : cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]

private lemma half_le_norm_exp_mul_sub_of_neg {α x u θ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : 0 ≤ x) (hu : 0 ≤ u) (hθ : |θ| ≤ 2 * π / 3) :
    (1 / 2 : ℝ) ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I)) - ((-x : ℝ) : ℂ)‖ := by
  let r : ℝ := exp (α * u); let ψ : ℝ := α * θ
  have hr : 1 ≤ r := one_le_exp (mul_nonneg hα0.le hu)
  have hψ : |ψ| ≤ 2 * π / 3 := by
    dsimp only [ψ]; rw [abs_mul, abs_of_pos hα0]
    exact (mul_le_mul hα1 hθ (abs_nonneg θ) zero_le_one).trans_eq (one_mul _)
  have hcos : -(1 / 2 : ℝ) ≤ cos ψ := by
    rw [← cos_two_pi_div_three, ← cos_abs ψ]
    exact strictAntiOn_cos.antitoneOn ⟨abs_nonneg ψ, by linarith [pi_pos]⟩
      ⟨by positivity, by linarith [pi_pos]⟩ hψ
  have hexp : Complex.exp ((α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I)) - ((-x : ℝ) : ℂ) =
      (((r * cos ψ + x : ℝ) : ℂ) + ((r * sin ψ : ℝ) : ℂ) * Complex.I) := by
    rw [show (α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I) =
      ((α * u : ℝ) : ℂ) + ((ψ : ℝ) : ℂ) * Complex.I by dsimp only [ψ]; push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
    dsimp only [r]; push_cast; ring
  have hsq : (1 / 2 : ℝ) ^ 2 ≤
      ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I)) - ((-x : ℝ) : ℂ)‖ ^ 2 := by
    rw [hexp, ← Complex.normSq_eq_norm_sq, show Complex.normSq
      (((r * cos ψ + x : ℝ) : ℂ) + ((r * sin ψ : ℝ) : ℂ) * Complex.I) =
      (r * cos ψ + x) ^ 2 + (r * sin ψ) ^ 2 by
      simpa [pow_two] using Complex.normSq_add_mul_I (r * cos ψ + x) (r * sin ψ)]
    have hcs : r ^ 2 * (cos ψ ^ 2 + sin ψ ^ 2) = r ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
    nlinarith [mul_nonneg (by linarith : 0 ≤ r) hx, sq_nonneg (x - r / 2)]
  nlinarith [norm_nonneg (Complex.exp ((α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I)) - ((-x : ℝ) : ℂ))]

private lemma norm_hankel_num_ray_le {α β u σ : ℝ}
    (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hu : 0 ≤ u) (hσ : σ = 2 * π / 3 ∨ σ = -(2 * π / 3)) :
    ‖Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * Complex.I) +
        (1 + (α : ℂ) - (β : ℂ)) * ((u : ℂ) + (σ : ℂ) * Complex.I))‖ ≤ exp 12 * exp (-u) := by
  have hcos : cos σ = -(1 / 2) := by rcases hσ with rfl | rfl <;> simp [cos_two_pi_div_three]
  have hre : (Complex.exp ((u : ℂ) + (σ : ℂ) * Complex.I) +
      (1 + (α : ℂ) - (β : ℂ)) * ((u : ℂ) + (σ : ℂ) * Complex.I)).re =
      exp u * cos σ + (1 + α - β) * u := by
    rw [Complex.add_re, Complex.exp_add, ← Complex.ofReal_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; simp [Complex.mul_re]
  have hexp_lb : 1 + u + u ^ 2 / 4 ≤ exp u := by
    have h2 : exp u = exp (u / 2) * exp (u / 2) := by rw [← exp_add]; ring_nf
    nlinarith [add_one_le_exp (u / 2)]
  rw [Complex.norm_exp, hre, hcos, ← exp_add]
  exact exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 + α - β ≤ 2) hu, sq_nonneg (u - 10)])

/-- Uniform bound on $|E_{\alpha, \beta}(-x)|$ across all $\alpha \in (0, 1]$, $\beta \ge 0$,
and $x \ge 0$. -/
theorem exists_uniform_bound_mittagLeffler_neg :
    ∃ M : ℝ, 0 < M ∧ ∀ ⦃α : ℝ⦄, α ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ ⦃β : ℝ⦄, 0 ≤ β → ∀ ⦃x : ℝ⦄, 0 ≤ x → |mittagLeffler α β (-x)| ≤ M := by
  let φ : ℝ := 2 * π / 3
  refine ⟨(2 * π)⁻¹ * (4 * exp 12 + (8 * π / 3) * exp 1), by positivity, fun α hα β hβ x hx ↦ ?_⟩
  have hφ₁ : π / 2 < φ := by dsimp only [φ]; linarith [pi_pos]
  have hφ₂ : φ < π := by dsimp only [φ]; linarith [pi_pos]
  have hφ_pos : 0 < φ := by dsimp only [φ]; positivity
  have hαφ : α * φ < π := by dsimp only [φ]; nlinarith [hα.2, pi_pos]
  let z : ℂ := ((-x : ℝ) : ℂ)
  let num : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 + (α : ℂ) - (β : ℂ)) * w)
  let den : ℂ → ℂ := fun w ↦ Complex.exp ((α : ℂ) * w) - z
  let K : ℂ → ℂ := fun w ↦ num w / den w
  have hnc : Continuous num := by dsimp only [num]; fun_prop
  have hdc : Continuous den := by dsimp only [den]; fun_prop
  have hK_ca : ∀ u θ : ℝ, 0 ≤ u → |θ| ≤ 2 * π / 3 →
      ContinuousAt K ((u : ℂ) + (θ : ℂ) * Complex.I) := fun u θ hu hθ ↦
    hnc.continuousAt.div hdc.continuousAt (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (half_le_norm_exp_mul_sub_of_neg hα.1 hα.2 hx hu hθ)))
  have hz : ‖z‖ < 1 ∨ α * φ < |z.arg| := hx.eq_or_lt.imp (fun h0 ↦ by simp [z, ← h0]) fun hxp ↦ by
    rw [Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hxp), abs_of_pos pi_pos]; exact hαφ
  have hray_bd : ∀ σ : ℝ, σ = φ ∨ σ = -φ →
      ‖∫ u in Ioi (0 : ℝ), K ((u : ℂ) + (σ : ℂ) * Complex.I)‖ ≤ 2 * exp 12 := fun σ hσ ↦ by
    have hσ_abs : |σ| ≤ 2 * π / 3 := by rcases hσ with rfl | rfl <;> simp [φ, abs_of_pos hφ_pos]
    have hle : ∀ u ∈ Ioi (0 : ℝ),
        ‖K ((u : ℂ) + (σ : ℂ) * Complex.I)‖ ≤ 2 * exp 12 * exp (-u) := fun u hu ↦ by
      dsimp only [K]; rw [norm_div]
      linarith [div_le_div₀ (by positivity) (norm_hankel_num_ray_le hα.2 hβ hu.le hσ)
        (by norm_num : (0 : ℝ) < 1 / 2) (half_le_norm_exp_mul_sub_of_neg hα.1 hα.2 hx hu.le hσ_abs)]
    have hcont : ContinuousOn (fun u : ℝ ↦ K ((u : ℂ) + (σ : ℂ) * Complex.I)) (Ioi 0) :=
      fun u hu ↦ (ContinuousAt.comp (g := K) (f := fun u : ℝ ↦ (u : ℂ) + (σ : ℂ) * Complex.I)
        (hK_ca u σ hu.le hσ_abs) (Continuous.continuousAt (by fun_prop))).continuousWithinAt
    have hdom : IntegrableOn (fun u : ℝ ↦ 2 * exp 12 * exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi hle)).norm hdom measurableSet_Ioi hle).trans_eq
      (by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]))
  have harc_bd : ‖Complex.I * ∫ θ in -φ..φ, K ((0 : ℝ) + (θ : ℂ) * Complex.I)‖ ≤
      (8 * π / 3) * exp 1 := by
    have hle_φ : -φ ≤ φ := by linarith
    rw [norm_mul, Complex.norm_I, one_mul, intervalIntegral.integral_of_le hle_φ]
    have hG_le : ∀ θ ∈ Ioc (-φ) φ, ‖K ((0 : ℝ) + (θ : ℂ) * Complex.I)‖ ≤ 2 * exp 1 := fun θ hθ ↦ by
      dsimp only [K]; rw [norm_div]
      have hre : (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
          (1 + (α : ℂ) - (β : ℂ)) * ((0 : ℝ) + (θ : ℂ) * Complex.I)).re = cos θ := by
        simp [Complex.exp_ofReal_mul_I_re, Complex.mul_re]
      have hnum : ‖num ((0 : ℝ) + (θ : ℂ) * Complex.I)‖ ≤ exp 1 := by
        dsimp only [num]; rw [Complex.norm_exp, hre]; exact exp_le_exp.mpr (cos_le_one θ)
      linarith [div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2)
        (half_le_norm_exp_mul_sub_of_neg hα.1 hα.2 hx le_rfl (abs_le.mpr ⟨hθ.1.le, hθ.2⟩))]
    have hG_int : IntegrableOn (fun θ : ℝ ↦ K ((0 : ℝ) + (θ : ℂ) * Complex.I)) (Ioc (-φ) φ) :=
      (ContinuousOn.integrableOn_Icc fun θ hθ ↦ (ContinuousAt.comp (g := K)
        (f := fun θ : ℝ ↦ (0 : ℝ) + (θ : ℂ) * Complex.I)
        (hK_ca 0 θ le_rfl (abs_le.mpr ⟨hθ.1, hθ.2⟩))
        (Continuous.continuousAt (by fun_prop))).continuousWithinAt).mono_set Ioc_subset_Icc_self
    exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hG_int.norm
      (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hG_le).trans_eq
      (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hle_φ, smul_eq_mul]; dsimp [φ]; ring))
  have hlhs : |mittagLeffler α β (-x)| = ‖(2 * (π : ℂ) * Complex.I)⁻¹ *
      Complex.hankelLogPolarIntegral 0 φ K‖ := by
    rw [← Complex.mittagLeffler_eq_hankelLogPolarIntegral hα.1 hφ₁ hφ₂ hαφ (β : ℂ) hz]
    dsimp only [z]; rw [← Complex.ofReal_mittagLeffler, Complex.norm_real, Real.norm_eq_abs]
  rw [hlhs, Complex.hankelLogPolarIntegral_def, norm_mul, norm_inv,
    show ‖(2 : ℂ) * (π : ℂ) * Complex.I‖ = 2 * π by simp [abs_of_pos pi_pos]]
  let Ipos := ∫ u in Ioi (0 : ℝ), K ((u : ℂ) + (φ : ℂ) * Complex.I)
  let Ineg := ∫ u in Ioi (0 : ℝ), K ((u : ℂ) - (φ : ℂ) * Complex.I)
  let Iarc := Complex.I * ∫ θ in -φ..φ, K ((0 : ℝ) + (θ : ℂ) * Complex.I)
  have h1 : ‖Ipos‖ ≤ 2 * exp 12 := hray_bd φ (Or.inl rfl)
  have h2 : ‖Ineg‖ ≤ 2 * exp 12 := by simpa [Ineg, sub_eq_add_neg] using hray_bd (-φ) (Or.inr rfl)
  have h3 : ‖Iarc‖ ≤ (8 * π / 3) * exp 1 := harc_bd
  change (2 * π)⁻¹ * ‖Ipos - Ineg + Iarc‖ ≤ _
  exact mul_le_mul_of_nonneg_left
    (by linarith [norm_add_le (Ipos - Ineg) Iarc, norm_sub_le Ipos Ineg]) (by positivity)

/-! ### Part 3: Causal Abel and Mittag-Leffler Kernels and Causal Convolutions -/

/-- Causal Abel fractional integration kernel
$g_\mu(t) = \Gamma(\mu)^{-1} t^{\mu - 1} \mathbf{1}_{(0, \infty)}(t)$. -/
noncomputable def abelKernel (μ t : ℝ) : ℝ :=
  if 0 < t then (Gamma μ)⁻¹ * t ^ (μ - 1) else 0

lemma abelKernel_def (μ t : ℝ) :
    abelKernel μ t = if 0 < t then (Gamma μ)⁻¹ * t ^ (μ - 1) else 0 := by rfl

@[simp, grind =]
theorem abelKernel_of_pos {μ t : ℝ} (ht : 0 < t) :
    abelKernel μ t = (Gamma μ)⁻¹ * t ^ (μ - 1) := ite_eq_left_iff.mpr fun h ↦ (h ht).elim

@[simp, grind =]
theorem abelKernel_of_nonpos {μ t : ℝ} (ht : t ≤ 0) : abelKernel μ t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht h).elim

/-- Nonnegativity of `Real.abelKernel` for $\mu > 0$. -/
theorem abelKernel_nonneg {μ : ℝ} (hμ : 0 < μ) (t : ℝ) : 0 ≤ abelKernel μ t := by
  rw [abelKernel_def]; split_ifs with ht
  · exact mul_nonneg (inv_nonneg.mpr (Gamma_pos_of_pos hμ).le) (rpow_nonneg ht.le _)
  · exact le_rfl

/-- Integrability of `Real.abelKernel` on $(0, T)$ when $\mu > 0$. -/
theorem integrableOn_abelKernel_Ioo {μ : ℝ} (hμ : 0 < μ) (T : ℝ) :
    IntegrableOn (abelKernel μ) (Set.Ioo 0 T) := by
  by_cases hT : 0 ≤ T
  · exact IntegrableOn.congr_fun (((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul (Gamma μ)⁻¹)
      (fun _ ht ↦ (abelKernel_of_pos ht.1).symm) measurableSet_Ioo
  · rw [Ioo_eq_empty (by linarith)]; exact integrableOn_empty

/-- Causal Mittag-Leffler Volterra kernel
$k_{\alpha, \beta, \lambda}(t) = t^{\beta - 1} E_{\alpha, \beta}(-\lambda t^\alpha)
\mathbf{1}_{(0, \infty)}(t)$. -/
noncomputable def mittagLefflerKernel (α β lam t : ℝ) : ℝ :=
  if 0 < t then t ^ (β - 1) * mittagLeffler α β (-lam * t ^ α) else 0

lemma mittagLefflerKernel_def (α β lam t : ℝ) : mittagLefflerKernel α β lam t =
    if 0 < t then t ^ (β - 1) * mittagLeffler α β (-lam * t ^ α) else 0 := by rfl

@[simp, grind =]
theorem mittagLefflerKernel_of_pos {α β lam t : ℝ} (ht : 0 < t) :
    mittagLefflerKernel α β lam t = t ^ (β - 1) * mittagLeffler α β (-lam * t ^ α) :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

@[simp, grind =]
theorem mittagLefflerKernel_of_nonpos {α β lam t : ℝ} (ht : t ≤ 0) :
    mittagLefflerKernel α β lam t = 0 := ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht h).elim

/-- Classical exponential reduction $k_{1, 1, \lambda}(t) = \mathrm{e}^{-\lambda t}$ for $t > 0$. -/
theorem mittagLefflerKernel_one_one_of_pos {lam t : ℝ} (ht : 0 < t) :
    mittagLefflerKernel 1 1 lam t = exp (-lam * t) := by
  rw [mittagLefflerKernel_of_pos ht, sub_self, rpow_zero, one_mul, rpow_one, mittagLeffler_one_one]

/-- Zero-rate reduction $k_{\alpha, \beta, 0}(t) = g_\beta(t)$ for all $t \in \mathbb{R}$. -/
theorem mittagLefflerKernel_lam_zero (α β t : ℝ) :
    mittagLefflerKernel α β 0 t = abelKernel β t := by
  rw [mittagLefflerKernel_def, abelKernel_def]; split_ifs <;> simp [mul_comm]

/-- Strict positivity of `Real.mittagLefflerKernel` on $(0, \infty)$ for $0 < \alpha \le 1$,
$\beta \ge \alpha$, and $\lambda \ge 0$. -/
theorem mittagLefflerKernel_pos {α β lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) (hlam : 0 ≤ lam) (ht : 0 < t) :
    0 < mittagLefflerKernel α β lam t := by
  rw [mittagLefflerKernel_of_pos ht, show -lam * t ^ α = -(lam * t ^ α) by ring]
  exact mul_pos (rpow_pos_of_pos ht _)
    (mittagLeffler_neg_pos hα0 hα1 hαβ (mul_nonneg hlam (rpow_nonneg ht.le α)))

/-- Integrability of `Real.mittagLefflerKernel` on $(0, T)$ when $\alpha > 0$ and $\beta > 0$. -/
theorem integrableOn_mittagLefflerKernel_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (lam T : ℝ) : IntegrableOn (mittagLefflerKernel α β lam) (Set.Ioo 0 T) := by
  by_cases hT : 0 ≤ T
  · exact IntegrableOn.congr_fun (integrableOn_mul_of_continuousOn_Icc
        ((contDiff_mittagLeffler hα β).continuous.comp_continuousOn
          ((continuousOn_const (c := -lam)).mul
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
          (intervalIntegral.intervalIntegrable_rpow' (r := β - 1) (by linarith))))
      (fun _ ht ↦ by
        dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
        rw [mittagLefflerKernel_of_pos ht.1, mul_comm])
      measurableSet_Ioo
  · rw [Ioo_eq_empty (by linarith)]; exact integrableOn_empty

/-- Finite-horizon causal convolution $(f *_{\mathrm{c}} g)(t) = \int_{(0, t)} f(t - s) g(s)\,ds$.
-/
noncomputable def causalConv (f g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Set.Ioo 0 t, f (t - s) * g s

lemma causalConv_def (f g : ℝ → ℝ) (t : ℝ) :
    causalConv f g t = ∫ s in Set.Ioo 0 t, f (t - s) * g s := by rfl

@[simp, grind =]
theorem causalConv_of_nonpos (f g : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : causalConv f g t = 0 := by
  rw [causalConv_def, Ioo_eq_empty (not_lt.mpr ht), setIntegral_empty]

@[simp, grind =]
theorem causalConv_zero_left (g : ℝ → ℝ) (t : ℝ) : causalConv 0 g t = 0 := by simp [causalConv_def]

@[simp, grind =]
theorem causalConv_zero_right (f : ℝ → ℝ) (t : ℝ) : causalConv f 0 t = 0 := by simp [causalConv_def]

/-- Commutativity of `Real.causalConv` via reflection $s \mapsto t - s$ on $(0, t)$. -/
theorem causalConv_comm (f g : ℝ → ℝ) (t : ℝ) : causalConv f g t = causalConv g f t := by
  by_cases ht : 0 ≤ t
  · have h := intervalIntegral.integral_comp_sub_left (fun s ↦ g (t - s) * f s) t (a := 0) (b := t)
    rw [causalConv_def, causalConv_def, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      ← intervalIntegral.integral_of_le ht]
    simpa [sub_sub_cancel, mul_comm] using h
  · rw [causalConv_of_nonpos f g (le_of_not_ge ht), causalConv_of_nonpos g f (le_of_not_ge ht)]

/-- Causal Young's convolution inequality on $(0, T)$: for $1 \le q, r$ and
$q^{-1} + r^{-1} = 1 + p^{-1}$, $\|f *_{\mathrm{c}} g\|_{L^p(0, T)} \le
\|f\|_{L^q(0, T)} \|g\|_{L^r(0, T)}$. -/
theorem eLpNorm_causalConv_Ioo_le {T : ℝ} {p q r : ℝ≥0∞}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hqrp : q⁻¹ + r⁻¹ = 1 + p⁻¹) {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 T)))
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioo 0 T))) :
    eLpNorm (causalConv f g) p (volume.restrict (Set.Ioo 0 T)) ≤
      eLpNorm f q (volume.restrict (Set.Ioo 0 T)) *
        eLpNorm g r (volume.restrict (Set.Ioo 0 T)) := by
  let F : ℝ → ℝ := (Ioo 0 T).indicator f; let G : ℝ → ℝ := (Ioo 0 T).indicator g
  have hae : causalConv f g =ᵐ[volume.restrict (Ioo 0 T)]
      (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [causalConv_comm, causalConv_def, MeasureTheory.convolution_def,
      ← integral_indicator measurableSet_Ioo]
    congr 1; ext s; simp only [ContinuousLinearMap.mul_apply', F, G]
    by_cases hs : s ∈ Ioo 0 t
    · simp [hs, show s ∈ Ioo 0 T from ⟨hs.1, hs.2.trans ht.2⟩,
        show t - s ∈ Ioo 0 T from ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩, mul_comm]
    · rw [indicator_of_notMem hs]; rcases le_or_gt s 0 with hs0 | hs0
      · simp [show s ∉ Ioo 0 T from fun h ↦ not_lt.mpr hs0 h.1]
      · simp [show t - s ∉ Ioo 0 T from fun h ↦
          not_lt.mpr (sub_nonpos.mpr (not_lt.mp fun hlt ↦ hs ⟨hs0, hlt⟩)) h.1]
  have hL : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := ofReal_norm (ContinuousLinearMap.mul ℝ ℝ) ▸
    ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  calc eLpNorm (causalConv f g) p (volume.restrict (Ioo 0 T))
      ≤ eLpNorm (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) p volume :=
        (eLpNorm_congr_ae hae).trans_le (eLpNorm_restrict_le _ _ _ _)
    _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm F q volume * eLpNorm G r volume :=
        MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.mul ℝ ℝ) hq hr
          hqrp ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hf)
          ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hg)
    _ ≤ 1 * eLpNorm F q volume * eLpNorm G r volume := by gcongr
    _ = eLpNorm f q (volume.restrict (Ioo 0 T)) * eLpNorm g r (volume.restrict (Ioo 0 T)) := by
        rw [one_mul, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]

/-- Split-interval $L^\infty$ bound on `Real.causalConv`: for $0 < l_1 < l_2$ and
$t \in [l_2, l_3]$, if $f$ and $g$ are integrable on $(0, l_3)$ with $|f| \le M_f$ on
$(l_1, l_3)$ and $|g| \le M_g$ on $(l_2 - l_1, l_3)$, then
$|(f *_{\mathrm{c}} g)(t)| \le M_f \int_{(0, l_3 - l_1)} |g| + M_g \int_{(0, l_1)} |f|$. -/
theorem abs_causalConv_le_of_split {l₁ l₂ l₃ Mf Mg t : ℝ} {f g : ℝ → ℝ}
    (hl₁ : 0 < l₁) (hl₁₂ : l₁ < l₂) (ht : t ∈ Set.Icc l₂ l₃)
    (hf_int : IntegrableOn f (Set.Ioo 0 l₃)) (hg_int : IntegrableOn g (Set.Ioo 0 l₃))
    (hf_bd : ∀ u ∈ Set.Ioo l₁ l₃, |f u| ≤ Mf)
    (hg_bd : ∀ s ∈ Set.Ioo (l₂ - l₁) l₃, |g s| ≤ Mg) :
    |causalConv f g t| ≤
      Mf * (∫ s in Set.Ioo 0 (l₃ - l₁), |g s|) + Mg * (∫ u in Set.Ioo 0 l₁, |f u|) := by
  have hMf : 0 ≤ Mf :=
    (abs_nonneg _).trans (hf_bd ((l₁ + l₂) / 2) ⟨by linarith, by linarith [ht.1, ht.2]⟩)
  let c : ℝ := t - l₁; let f₀ : ℝ → ℝ := (Ioo 0 l₃).indicator f
  have hc0 : 0 < c := by dsimp only [c]; linarith [ht.1]
  have hct : c < t := by dsimp only [c]; linarith
  have hf_shift : Integrable (fun s : ℝ ↦ f₀ (t - s)) volume :=
    (Measure.measurePreserving_sub_left volume t).integrable_comp_of_integrable
      ((integrable_indicator_iff measurableSet_Ioo).mpr hf_int)
  have hf_eq : ∀ s ∈ Ioo 0 t, f₀ (t - s) = f (t - s) := fun s hs ↦
    indicator_of_mem (s := Ioo 0 l₃) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩ f
  have hg1 : IntegrableOn g (Ioo 0 c) :=
    hg_int.mono_set fun s (hs : s ∈ Ioo 0 c) ↦
      ⟨hs.1, by dsimp only [c] at hs; linarith [hs.2, ht.2]⟩
  have hint1 : IntegrableOn (fun s ↦ f (t - s) * g s) (Ioo 0 c) :=
    (hg1.norm.const_mul Mf).mono' ((hf_shift.aestronglyMeasurable.restrict.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s (hs : s ∈ Ioo 0 c) ↦
        hf_eq s ⟨hs.1, hs.2.trans hct⟩)).mul hg1.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (hf_bd (t - s) ⟨by dsimp only [c] at hs; linarith [hs.2], by linarith [hs.1, ht.2]⟩)
          (abs_nonneg _))
  have hf2 : IntegrableOn (fun s ↦ f (t - s)) (Ioo c t) :=
    IntegrableOn.congr_fun hf_shift.integrableOn
      (fun s hs ↦ hf_eq s ⟨hc0.trans hs.1, hs.2⟩) measurableSet_Ioo
  have hint2 : IntegrableOn (fun s ↦ f (t - s) * g s) (Ioo c t) :=
    (hf2.norm.const_mul Mg).mono' (hf2.aestronglyMeasurable.mul
      (hg_int.mono_set fun s (hs : s ∈ Ioo c t) ↦
        ⟨hc0.trans hs.1, hs.2.trans_le ht.2⟩).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mg]
        exact mul_le_mul_of_nonneg_left
          (hg_bd s ⟨by dsimp only [c] at hs; linarith [hs.1, ht.1], hs.2.trans_le ht.2⟩)
          (abs_nonneg _))
  have hbd1 : (∫ s in Ioo 0 c, |f (t - s) * g s|) ≤ Mf * ∫ s in Ioo 0 (l₃ - l₁), |g s| :=
    (setIntegral_mono_on hint1.abs (hg1.abs.const_mul Mf) measurableSet_Ioo fun s hs ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right
        (hf_bd (t - s) ⟨by dsimp only [c] at hs; linarith [hs.2], by linarith [hs.1, ht.2]⟩)
        (abs_nonneg _)).trans (by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
        ((hg_int.mono_set fun s (hs : s ∈ Ioo 0 (l₃ - l₁)) ↦ ⟨hs.1, by linarith [hs.2]⟩).abs)
        (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall fun s (hs : s ∈ Ioo 0 c) ↦
          ⟨hs.1, by dsimp only [c] at hs; linarith [hs.2, ht.2]⟩)) hMf)
  have hbd2 : (∫ s in Ioo c t, |f (t - s) * g s|) ≤ Mg * ∫ u in Ioo 0 l₁, |f u| :=
    (setIntegral_mono_on hint2.abs (hf2.abs.const_mul Mg) measurableSet_Ioo fun s hs ↦ by
      rw [abs_mul, mul_comm Mg]; exact mul_le_mul_of_nonneg_left
        (hg_bd s ⟨by dsimp only [c] at hs; linarith [hs.1, ht.1], hs.2.trans_le ht.2⟩)
        (abs_nonneg _)).trans_eq (by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hct.le, ← intervalIntegral.integral_of_le hl₁.le,
        intervalIntegral.integral_comp_sub_left (fun u ↦ |f u|) t,
        show t - c = l₁ by dsimp only [c]; ring, sub_self])
  have hsplit : (∫ s in Ioo 0 t, |f (t - s) * g s|) =
      (∫ s in Ioo 0 c, |f (t - s) * g s|) + (∫ s in Ioo c t, |f (t - s) * g s|) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hc0.le hct.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hint1.abs)
        ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hint2.abs),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  rw [causalConv_def, ← Real.norm_eq_abs]
  exact ((norm_integral_le_integral_norm _).trans_eq
    ((setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ Real.norm_eq_abs _).trans hsplit)).trans
    (add_le_add hbd1 hbd2)

private lemma sub_rpow_mul_rpow_scale {a γ t u : ℝ} (ht : 0 < t) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (t - t * u) ^ (a - 1) * (t * u) ^ (γ - 1) =
      t ^ (a + γ - 2) * (u ^ (γ - 1) * (1 - u) ^ (a - 1)) := by
  rw [show t - t * u = t * (1 - u) by ring, mul_rpow ht.le (sub_pos.mpr hu.2).le,
    mul_rpow ht.le hu.1.le]
  have hpow : t ^ (a - 1) * t ^ (γ - 1) = t ^ (a + γ - 2) := by rw [← rpow_add ht]; congr 1; ring
  linear_combination (1 - u) ^ (a - 1) * u ^ (γ - 1) * hpow

private lemma integrableOn_sub_rpow_mul_rpow_Ioo {a γ t : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (a - 1) * s ^ (γ - 1)) (Ioo 0 t) :=
  IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
    (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 0) (q := t)
      (by linarith : -1 < γ - 1) (by linarith : -1 < a - 1)))
    (fun _ hs ↦ by
      rw [sub_zero, abs_of_pos hs.1, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2), mul_comm])
    measurableSet_Ioo

private lemma integral_sub_rpow_mul_rpow_Ioo {a γ t : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (ht : 0 < t) :
    (∫ s in Ioo 0 t, (t - s) ^ (a - 1) * s ^ (γ - 1)) =
      t ^ (a + γ - 1) * (Gamma a * Gamma γ / Gamma (a + γ)) := by
  have hchg := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ (t - s) ^ (a - 1) * s ^ (γ - 1)) ht.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hchg
  have h0t : (∫ s in (0 : ℝ)..t, (t - s) ^ (a - 1) * s ^ (γ - 1)) =
      t * ∫ u in Ioo (0 : ℝ) 1, (t - t * u) ^ (a - 1) * (t * u) ^ (γ - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hchg,
      ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le, h0t,
    setIntegral_congr_fun measurableSet_Ioo fun _ hu ↦ sub_rpow_mul_rpow_scale ht hu,
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hγ ha, ProbabilityTheory.beta,
    show γ + a = a + γ by ring, mul_comm (Gamma γ)]
  have hpow : t * t ^ (a + γ - 2) = t ^ (a + γ - 1) := by
    nth_rw 1 [← rpow_one t]; rw [← rpow_add ht]; congr 1; ring
  linear_combination (Gamma a * Gamma γ / Gamma (a + γ)) * hpow

private lemma integral_ml_abel_term {α β γ t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ht : 0 < t) (w : ℝ) (n : ℕ) :
    (∫ s in Ioo 0 t, (w ^ n / Gamma (α * n + β)) * (Gamma γ)⁻¹ *
        ((t - s) ^ (α * n + β - 1) * s ^ (γ - 1))) =
      t ^ (β + γ - 1) * ((w * t ^ α) ^ n / Gamma (α * n + (β + γ))) := by
  have ha : 0 < α * (n : ℝ) + β := by positivity
  rw [integral_const_mul, integral_sub_rpow_mul_rpow_Ioo ha hγ ht, mul_pow,
    ← rpow_natCast (t ^ α), ← rpow_mul ht.le,
    show t ^ (α * (n : ℝ) + β + γ - 1) = t ^ (β + γ - 1) * t ^ (α * (n : ℝ)) by
      rw [← rpow_add ht]; congr 1; ring,
    show α * (n : ℝ) + β + γ = α * (n : ℝ) + (β + γ) by ring]
  field_simp [(Gamma_pos_of_pos ha).ne', (Gamma_pos_of_pos hγ).ne']

/-- Fractional Abel semigroup identity $(k_{\alpha, \beta, \lambda} *_{\mathrm{c}} g_\gamma)(t)
= k_{\alpha, \beta + \gamma, \lambda}(t)$ for all $\alpha, \beta, \gamma > 0$ and
$\lambda, t \in \mathbb{R}$. -/
theorem causalConv_mittagLefflerKernel_abelKernel {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (lam t : ℝ) :
    causalConv (mittagLefflerKernel α β lam) (abelKernel γ) t =
      mittagLefflerKernel α (β + γ) lam t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [causalConv_of_nonpos _ _ ht, mittagLefflerKernel_of_nonpos ht]
  · rw [causalConv_def, mittagLefflerKernel_of_pos ht]
    let F : ℕ → ℝ → ℝ := fun n s ↦ ((-lam) ^ n / Gamma (α * n + β)) * (Gamma γ)⁻¹ *
      ((t - s) ^ (α * n + β - 1) * s ^ (γ - 1))
    have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo 0 t) := fun n ↦
      (integrableOn_sub_rpow_mul_rpow_Ioo (by positivity : 0 < α * (n : ℝ) + β) hγ ht).const_mul _
    have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Ioo 0 t, ‖F n s‖ :=
      ((hasSum_mittagLeffler hα (β + γ) (|lam| * t ^ α)).summable.mul_left
        (t ^ (β + γ - 1))).congr fun n ↦ (integral_ml_abel_term hα hβ hγ ht |lam| n).symm.trans
        (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg,
            abs_of_pos (Gamma_pos_of_pos (by positivity)),
            abs_of_pos (inv_pos.mpr (Gamma_pos_of_pos hγ)),
            abs_of_pos (mul_pos (rpow_pos_of_pos (sub_pos.mpr hs.2) _) (rpow_pos_of_pos hs.1 _))])
    have hint_eq : (∫ s in Ioo 0 t, mittagLefflerKernel α β lam (t - s) * abelKernel γ s) =
        ∫ s in Ioo 0 t, ∑' n : ℕ, F n s := setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [mittagLefflerKernel_of_pos hts, abelKernel_of_pos hs.1,
        ← (hasSum_mittagLeffler hα β (-lam * (t - s) ^ α)).tsum_eq, ← tsum_mul_left,
        ← tsum_mul_right]
      congr 1; ext n; dsimp only [F]
      rw [mul_pow, ← rpow_natCast ((t - s) ^ α), ← rpow_mul hts.le]
      have hpow : (t - s) ^ (β - 1) * (t - s) ^ (α * (n : ℝ)) = (t - s) ^ (α * (n : ℝ) + β - 1) :=
        by rw [← rpow_add hts]; congr 1; ring
      linear_combination ((-lam) ^ n / Gamma (α * n + β)) * (Gamma γ)⁻¹ * s ^ (γ - 1) * hpow
    have hsum_val : HasSum (fun n : ℕ ↦ ∫ s in Ioo 0 t, F n s)
        (t ^ (β + γ - 1) * mittagLeffler α (β + γ) (-lam * t ^ α)) := by
      rw [funext (integral_ml_abel_term hα hβ hγ ht (-lam))]
      exact (hasSum_mittagLeffler hα (β + γ) (-lam * t ^ α)).mul_left (t ^ (β + γ - 1))
    rw [hint_eq, (hasSum_integral_of_summable_integral_norm hF_int hsum_norm).unique hsum_val]

private lemma causalConv_sub_right_of_integrableOn {f g₁ g₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : IntegrableOn (fun s ↦ f (t - s) * g₁ s) (Ioo 0 t))
    (h₂ : IntegrableOn (fun s ↦ f (t - s) * g₂ s) (Ioo 0 t)) :
    causalConv f (fun s ↦ g₁ s - g₂ s) t = causalConv f g₁ t - causalConv f g₂ t := by
  rw [causalConv_def, causalConv_def, causalConv_def, ← integral_sub h₁ h₂]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_sub _ _ _

private lemma integrableOn_mittagLefflerKernel_mul_abelKernel {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (lam t : ℝ) :
    IntegrableOn (fun s ↦ mittagLefflerKernel α β lam (t - s) * abelKernel γ s) (Ioo 0 t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioo_eq_empty (not_lt.mpr ht)]; exact integrableOn_empty
  · exact IntegrableOn.congr_fun ((integrableOn_mul_of_continuousOn_Icc
        ((contDiff_mittagLeffler hα β).continuous.comp_continuousOn
          ((continuousOn_const (c := -lam)).mul
            (ContinuousOn.rpow_const ((continuousOn_const (c := t)).sub continuousOn_id)
              fun _ _ ↦ Or.inr hα.le)))
        (integrableOn_sub_rpow_mul_rpow_Ioo hβ hγ ht)).const_mul (Gamma γ)⁻¹)
      (fun _ hs ↦ by
        dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
        rw [mittagLefflerKernel_of_pos (sub_pos.mpr hs.2), abelKernel_of_pos hs.1]; ring)
      measurableSet_Ioo

/-- Exact causal convolution representation of $E_\alpha(-\lambda t^\alpha) -
k_{\alpha, \alpha, \lambda}(t)$ for $0 < \alpha < 1$, $0 < \beta < \alpha$, and $t > 0$. -/
theorem mittagLefflerOne_sub_mittagLefflerKernel_eq_causalConv {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβα : β < α) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    mittagLefflerOne α (-lam * t ^ α) - mittagLefflerKernel α α lam t =
      causalConv (mittagLefflerKernel α β lam)
        (fun s ↦ abelKernel (1 - β) s - abelKernel (α - β) s) t := by
  have h1β : 0 < 1 - β := sub_pos.mpr (hβα.trans hα1); have hαβ : 0 < α - β := sub_pos.mpr hβα
  rw [causalConv_sub_right_of_integrableOn
      (integrableOn_mittagLefflerKernel_mul_abelKernel hα0 hβ0 h1β lam t)
      (integrableOn_mittagLefflerKernel_mul_abelKernel hα0 hβ0 hαβ lam t),
    causalConv_mittagLefflerKernel_abelKernel hα0 hβ0 h1β lam t,
    causalConv_mittagLefflerKernel_abelKernel hα0 hβ0 hαβ lam t,
    show β + (1 - β) = (1 : ℝ) by ring, show β + (α - β) = α by ring,
    mittagLefflerKernel_of_pos (β := 1) ht, sub_self, rpow_zero, one_mul, ← mittagLefflerOne_def]

private lemma integrableOn_expKernel_mul_mittagLefflerKernel {α γ δ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (lam t : ℝ) :
    IntegrableOn (fun s ↦ mittagLefflerKernel 1 γ lam (t - s) * mittagLefflerKernel α δ lam s)
      (Ioo 0 t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioo_eq_empty (not_lt.mpr ht)]; exact integrableOn_empty
  · have hc1 : ContinuousOn (fun s : ℝ ↦ mittagLeffler 1 γ (-lam * (t - s) ^ (1 : ℝ))) (Icc 0 t) :=
      (contDiff_mittagLeffler zero_lt_one γ).continuous.comp_continuousOn
        ((continuousOn_const (c := -lam)).mul (ContinuousOn.rpow_const
          ((continuousOn_const (c := t)).sub continuousOn_id) fun _ _ ↦ Or.inr zero_le_one))
    have hc2 : ContinuousOn (fun s : ℝ ↦ mittagLeffler α δ (-lam * s ^ α)) (Icc 0 t) :=
      (contDiff_mittagLeffler hα δ).continuous.comp_continuousOn
        ((continuousOn_const (c := -lam)).mul
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le))
    exact IntegrableOn.congr_fun (integrableOn_mul_of_continuousOn_Icc (hc1.mul hc2)
        (integrableOn_sub_rpow_mul_rpow_Ioo hγ hδ ht))
      (fun _ hs ↦ by dsimp only [Pi.mul_apply]; rw [mittagLefflerKernel_of_pos (sub_pos.mpr hs.2),
        mittagLefflerKernel_of_pos hs.1]; ring) measurableSet_Ioo

private lemma hasSum_causalConv_expKernel_mittagLefflerKernel {α γ δ lam t : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ (-lam) ^ m * mittagLefflerKernel α (δ + ((m : ℝ) + γ)) lam t)
      (causalConv (mittagLefflerKernel 1 γ lam) (mittagLefflerKernel α δ lam) t) := by
  let G : ℕ → ℝ → ℝ := fun m s ↦
    (-lam) ^ m * abelKernel ((m : ℝ) + γ) (t - s) * mittagLefflerKernel α δ lam s
  have hG_int : ∀ m : ℕ, IntegrableOn (G m) (Ioo 0 t) := fun m ↦ by
    have hpull := ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr
      (integrableOn_mittagLefflerKernel_mul_abelKernel (γ := (m : ℝ) + γ) hα hδ (by positivity)
        lam t)).comp_sub_left t
    rw [sub_zero, sub_self] at hpull
    exact IntegrableOn.congr_fun
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hpull.symm).const_mul ((-lam) ^ m))
      (fun _ _ ↦ by dsimp only [G]; simp [sub_sub_cancel]; ring) measurableSet_Ioo
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_mittagLeffler hα δ).continuous.comp_continuousOn (s := Icc 0 t)
      ((continuousOn_const (c := -lam)).mul
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le)))
  have hsum_norm : Summable fun m : ℕ ↦ ∫ s in Ioo 0 t, ‖G m s‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        norm_nonneg _) (fun m ↦ ?_)
      (((hasSum_mittagLeffler zero_lt_one (γ + δ) (|lam| * t)).summable).mul_left
        (max C 0 * Gamma δ * t ^ (γ + δ - 1)))
    have hmγ : 0 < (m : ℝ) + γ := by positivity
    refine (setIntegral_mono_on (hG_int m).norm ((integrableOn_sub_rpow_mul_rpow_Ioo hmγ hδ
      ht).const_mul (|lam| ^ m * (Gamma ((m : ℝ) + γ))⁻¹ * max C 0)) measurableSet_Ioo
      fun s hs ↦ ?_).trans_eq ?_
    · have hts : 0 < t - s := sub_pos.mpr hs.2
      dsimp only [G]; rw [abelKernel_of_pos hts, mittagLefflerKernel_of_pos hs.1, norm_mul,
        norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_eq_abs lam,
        Real.norm_of_nonneg (inv_nonneg.mpr (Gamma_pos_of_pos hmγ).le),
        Real.norm_of_nonneg (rpow_nonneg hts.le _), Real.norm_of_nonneg (rpow_nonneg hs.1.le _)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((hC s (Ioo_subset_Icc_self hs)).trans (le_max_left C 0)) (rpow_nonneg hs.1.le _))
        (by positivity)).trans_eq (by ring)
    · rw [integral_const_mul, integral_sub_rpow_mul_rpow_Ioo hmγ hδ ht, mul_pow,
        show (m : ℝ) + γ + δ - 1 = (m : ℝ) + (γ + δ - 1) by ring, rpow_add ht, rpow_natCast,
        show (m : ℝ) + γ + δ = 1 * (m : ℝ) + (γ + δ) by ring]
      field_simp [(Gamma_pos_of_pos hmγ).ne']
  have htsum := hasSum_integral_of_summable_integral_norm hG_int hsum_norm
  have hterm_int : (fun m : ℕ ↦ ∫ s in Ioo 0 t, G m s) =
      fun m : ℕ ↦ (-lam) ^ m * mittagLefflerKernel α (δ + ((m : ℝ) + γ)) lam t := by
    ext m; dsimp only [G]; simp_rw [mul_assoc ((-lam) ^ m)]
    rw [integral_const_mul, ← causalConv_def, causalConv_comm,
      causalConv_mittagLefflerKernel_abelKernel (γ := (m : ℝ) + γ) hα hδ (by positivity) lam t]
  have hrhs : causalConv (mittagLefflerKernel 1 γ lam) (mittagLefflerKernel α δ lam) t =
      ∫ s in Ioo 0 t, ∑' m : ℕ, G m s := by
    rw [causalConv_def]; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t - s := sub_pos.mpr hs.2
    dsimp only [G]; rw [tsum_mul_right, mittagLefflerKernel_of_pos hts, rpow_one,
      ← (hasSum_mittagLeffler zero_lt_one γ (-lam * (t - s))).tsum_eq, ← tsum_mul_left]
    congr 1; congr 1; ext m; rw [abelKernel_of_pos hts, mul_pow,
      show (m : ℝ) + γ - 1 = (γ - 1) + (m : ℝ) by ring, rpow_add hts, rpow_natCast, one_mul]; ring
  rwa [hterm_int, ← hrhs] at htsum

/-- Exact iterated causal convolution representation of
$k_{\alpha, \alpha, \lambda}(t) - \mathrm{e}^{-\lambda t}$ for $0 < \alpha < 1$, $\beta, \gamma > 0$
with $\beta + \gamma < \alpha$, and $t > 0$. -/
theorem mittagLefflerKernel_self_sub_exp_eq_causalConv {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hγ0 : 0 < γ) (hβγ : β + γ < α)
    (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    mittagLefflerKernel α α lam t - exp (-lam * t) =
      - causalConv (mittagLefflerKernel 1 γ lam)
          (causalConv (mittagLefflerKernel α β lam)
            (fun s ↦ abelKernel (1 - β - γ) s - abelKernel (α - β - γ) s)) t := by
  have h1βγ : 0 < 1 - β - γ := by linarith
  have hαβγ : 0 < α - β - γ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hαγ : 0 < α - γ := by linarith
  have hinner : causalConv (mittagLefflerKernel α β lam)
      (fun u ↦ abelKernel (1 - β - γ) u - abelKernel (α - β - γ) u) =
      fun s ↦ mittagLefflerKernel α (1 - γ) lam s - mittagLefflerKernel α (α - γ) lam s := by
    ext s; rw [causalConv_sub_right_of_integrableOn
        (integrableOn_mittagLefflerKernel_mul_abelKernel hα0 hβ0 h1βγ lam s)
        (integrableOn_mittagLefflerKernel_mul_abelKernel hα0 hβ0 hαβγ lam s),
      causalConv_mittagLefflerKernel_abelKernel hα0 hβ0 h1βγ lam s,
      causalConv_mittagLefflerKernel_abelKernel hα0 hβ0 hαβγ lam s,
      show β + (1 - β - γ) = 1 - γ by ring, show β + (α - β - γ) = α - γ by ring]
  rw [hinner, causalConv_sub_right_of_integrableOn
    (integrableOn_expKernel_mul_mittagLefflerKernel hα0 hγ0 h1γ lam t)
    (integrableOn_expKernel_mul_mittagLefflerKernel hα0 hγ0 hαγ lam t)]
  have ha : HasSum (fun m : ℕ ↦ (-lam) ^ m * mittagLefflerKernel α ((m : ℝ) + 1) lam t)
      (causalConv (mittagLefflerKernel 1 γ lam) (mittagLefflerKernel α (1 - γ) lam) t) := by
    simpa [show ∀ m : ℕ, 1 - γ + ((m : ℝ) + γ) = (m : ℝ) + 1 from fun _ ↦ by ring] using
      hasSum_causalConv_expKernel_mittagLefflerKernel hα0 hγ0 h1γ ht
  have hb_shift := (hasSum_nat_add_iff' 1).mpr (show
    HasSum (fun m : ℕ ↦ (-lam) ^ m * mittagLefflerKernel α (α + (m : ℝ)) lam t)
      (causalConv (mittagLefflerKernel 1 γ lam) (mittagLefflerKernel α (α - γ) lam) t) by
    simpa [show ∀ m : ℕ, α - γ + ((m : ℝ) + γ) = α + (m : ℝ) from fun _ ↦ by ring] using
      hasSum_causalConv_expKernel_mittagLefflerKernel hα0 hγ0 hαγ ht)
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, add_zero, one_mul] at hb_shift
  have hexp : HasSum (fun m : ℕ ↦ (-lam * t) ^ m / Gamma (1 * (m : ℝ) + 1)) (exp (-lam * t)) :=
    mittagLeffler_one_one (-lam * t) ▸ hasSum_mittagLeffler zero_lt_one 1 (-lam * t)
  have hdiff : ∀ m : ℕ, (-lam) ^ m * mittagLefflerKernel α ((m : ℝ) + 1) lam t -
      (-lam) ^ (m + 1) * mittagLefflerKernel α (α + ((m + 1 : ℕ) : ℝ)) lam t =
      (-lam * t) ^ m / Gamma (1 * (m : ℝ) + 1) := fun m ↦ by
    rw [Nat.cast_add, Nat.cast_one, mittagLefflerKernel_of_pos ht, mittagLefflerKernel_of_pos ht,
      add_sub_cancel_right, rpow_natCast, show α + ((m : ℝ) + 1) - 1 = (m : ℝ) + α by ring,
      rpow_add ht, rpow_natCast, show (-lam) ^ (m + 1) * (t ^ m * t ^ α *
        mittagLeffler α (α + ((m : ℝ) + 1)) (-lam * t ^ α)) = (-lam) ^ m * t ^ m *
        ((-lam * t ^ α) * mittagLeffler α (α + ((m : ℝ) + 1)) (-lam * t ^ α)) by
        rw [pow_succ]; ring,
      mul_mittagLeffler_add_left hα0 ((m : ℝ) + 1) (-lam * t ^ α), mul_pow, one_mul]; ring
  linarith [(ha.sub hb_shift).unique (hexp.congr_fun hdiff)]

/-! ### Part 4: First-Order Linear Scalar ODE $L^p$ Energy Inequality -/

private lemma ode_zero_of_lam_zero {T : ℝ} {v w : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv0 : v 0 = 0)
    (hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (0 * (w t - v t)) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : v t = 0 := by
  rcases ht.1.eq_or_lt with rfl | _
  · exact hv0
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hv_cont.mono (Icc_subset_Icc_right ht.2))
      (fun τ hτ ↦ by simpa using hv_deriv τ ⟨hτ.1, hτ.2.trans_le ht.2⟩) intervalIntegrable_const
    simp [hv0] at hftc; exact hftc.symm

private lemma integrableOn_ode_rhs {T lam p : ℝ} {v w : ℝ → ℝ}
    (hlam : 0 < lam) (hp : 1 ≤ p) (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (lam * (w t - v t)) t)
    (hw_int : IntegrableOn (fun τ ↦ |w τ| ^ p) (Ioo 0 T)) : IntegrableOn w (Ioo 0 T) := by
  refine (hw_int.add (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne)).mono'
    ((((hv_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).add
      ((measurable_deriv v).div_const lam).aestronglyMeasurable).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          dsimp only [Pi.add_apply]; rw [(hv_deriv τ hτ).deriv]; field_simp [hlam.ne']; ring)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  rcases le_or_gt |w τ| 1 with h1 | h1
  · linarith [rpow_nonneg (abs_nonneg (w τ)) p]
  · linarith [rpow_one |w τ| ▸ rpow_le_rpow_of_exponent_le h1.le hp]

private lemma ode_duhamel {T lam : ℝ} {v w : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv0 : v 0 = 0)
    (hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (lam * (w t - v t)) t)
    (hw_int1 : IntegrableOn w (Ioo 0 T)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    v s = ∫ τ in Ioo 0 s, lam * exp (-lam * (s - τ)) * w τ := by
  rcases hs.1.eq_or_lt with rfl | _
  · simp [hv0]
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun τ ↦ exp (lam * τ) * v τ) (f' := fun τ ↦ lam * exp (lam * τ) * w τ) hs.1
      ((Continuous.continuousOn (by fun_prop)).mul (hv_cont.mono (Icc_subset_Icc_right hs.2)))
      (fun τ hτ ↦ (((((hasDerivAt_id τ).const_mul lam).exp.congr_deriv (mul_comm _ _)).mul
        (hv_deriv τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)).congr_deriv (by dsimp only [id_eq]; ring)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
        (integrableOn_mul_of_continuousOn_Icc (f := fun τ ↦ lam * exp (lam * τ))
          (Continuous.continuousOn (by fun_prop)) (hw_int1.mono_set (Ioo_subset_Ioo_right hs.2))))
    rw [hv0, mul_zero, sub_zero, intervalIntegral.integral_of_le hs.1,
      integral_Ioc_eq_integral_Ioo] at hftc
    have hmul := congrArg (fun y ↦ exp (-lam * s) * y) hftc.symm
    rw [← mul_assoc, ← exp_add, show -lam * s + lam * s = 0 by ring, exp_zero,
      one_mul, ← integral_const_mul] at hmul
    exact hmul.trans (setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
      have hexp : exp (-lam * s) * exp (lam * τ) = exp (-lam * (s - τ)) := by
        rw [← exp_add]; congr 1; ring
      linear_combination lam * w τ * hexp)

private lemma integral_exp_kernel_right (lam : ℝ) {s b : ℝ} (hsb : s ≤ b) :
    (∫ τ in Ioo s b, lam * exp (-lam * (b - τ))) = 1 - exp (-lam * (b - s)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun τ ↦ exp (-lam * (b - τ))) hsb
      (Continuous.continuousOn (by fun_prop))
      (fun τ _ ↦ ((((hasDerivAt_const τ b).sub (hasDerivAt_id τ)).const_mul (-lam)).exp).congr_deriv
        (by dsimp only [Pi.sub_apply, id_eq]; ring))
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable),
    sub_self, mul_zero, exp_zero]

private lemma integral_exp_kernel_left (lam : ℝ) {a t : ℝ} (hat : a ≤ t) :
    (∫ s in Ioo a t, lam * exp (-lam * (s - a))) = 1 - exp (-lam * (t - a)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s ↦ -exp (-lam * (s - a))) hat
      (Continuous.continuousOn (by fun_prop))
      (fun s _ ↦ ((((hasDerivAt_id s).sub (hasDerivAt_const s a)).const_mul
        (-lam)).exp.neg).congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring))
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable),
    sub_self, mul_zero, exp_zero]; ring

private lemma ode_rpow_le_duhamel {T lam p : ℝ} {v w : ℝ → ℝ}
    (hlam : 0 < lam) (hp : 1 ≤ p) (hv_cont : ContinuousOn v (Icc 0 T)) (hv0 : v 0 = 0)
    (hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (lam * (w t - v t)) t)
    (hw_int : IntegrableOn (fun τ ↦ |w τ| ^ p) (Ioo 0 T))
    (hw_int1 : IntegrableOn w (Ioo 0 T)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |v s| ^ p ≤ ∫ τ in Ioo 0 s, lam * exp (-lam * (s - τ)) * |w τ| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hvs : v s = 0
  · rw [hvs, abs_zero, zero_rpow hp0.ne']
    exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ mul_nonneg
      (mul_nonneg hlam.le (exp_pos _).le) (by positivity)
  · have hs_pos : 0 < s := hs.1.lt_of_ne' fun h0 ↦ hvs (h0 ▸ hv0)
    let a : ℝ := |v s|; have ha : 0 < a := abs_pos.mpr hvs
    let K : ℝ → ℝ := fun τ ↦ lam * exp (-lam * (s - τ))
    have hKc : ContinuousOn K (Icc 0 s) := Continuous.continuousOn (by dsimp only [K]; fun_prop)
    have hKwp : IntegrableOn (fun τ ↦ K τ * |w τ| ^ p) (Ioo 0 s) :=
      integrableOn_mul_of_continuousOn_Icc hKc (hw_int.mono_set (Ioo_subset_Ioo_right hs.2))
    have hK_int : IntegrableOn K (Ioo 0 s) := hKc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hgm_pt : ∀ u : ℝ, 0 ≤ u → p * (u * a ^ (p - 1)) ≤ u ^ p + (p - 1) * a ^ p := fun u hu ↦ by
      have hgm := geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 / p by positivity)
        (sub_nonneg.mpr (div_le_one_of_le₀ hp hp0.le)) (rpow_nonneg hu p) (rpow_nonneg ha.le p)
        (by ring)
      rw [← rpow_mul hu, mul_one_div_cancel hp0.ne', rpow_one,
        ← rpow_mul ha.le, show p * (1 - 1 / p) = p - 1 by field_simp [hp0.ne']] at hgm
      exact (mul_le_mul_of_nonneg_left hgm hp0.le).trans_eq (by field_simp [hp0.ne'])
    have ha_le : a ≤ ∫ τ in Ioo 0 s, K τ * |w τ| := by
      dsimp only [a]; rw [ode_duhamel hv_cont hv0 hv_deriv hw_int1 hs, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioo
        fun _ _ ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hlam.le
          (exp_pos _).le)])
    have hlhs : p * a ^ p ≤ ∫ τ in Ioo 0 s, p * a ^ (p - 1) * (K τ * |w τ|) := by
      rw [integral_const_mul, show a ^ p = a ^ (p - 1) * a by
        conv_lhs => rw [show p = (p - 1) + 1 by ring, rpow_add ha, rpow_one], ← mul_assoc]
      exact mul_le_mul_of_nonneg_left ha_le (by positivity)
    have hmono : (∫ τ in Ioo 0 s, p * a ^ (p - 1) * (K τ * |w τ|)) ≤
        ∫ τ in Ioo 0 s, K τ * |w τ| ^ p + (p - 1) * a ^ p * K τ :=
      setIntegral_mono_on ((integrableOn_mul_of_continuousOn_Icc hKc
        (hw_int1.mono_set (Ioo_subset_Ioo_right hs.2)).abs).const_mul _)
        (hKwp.add (hK_int.const_mul _)) measurableSet_Ioo fun τ _ ↦ by
          linarith [mul_le_mul_of_nonneg_right (hgm_pt |w τ| (abs_nonneg _))
            (mul_nonneg hlam.le (exp_pos (-lam * (s - τ))).le)]
    rw [integral_add hKwp (hK_int.const_mul _), integral_const_mul ((p - 1) * a ^ p)] at hmono
    have hK_le1 : ∫ τ in Ioo 0 s, K τ ≤ 1 := by
      dsimp only [K]; rw [integral_exp_kernel_right lam hs_pos.le]
      linarith [exp_pos (-lam * (s - 0))]
    have hbd := mul_le_mul_of_nonneg_left hK_le1
      (mul_nonneg (sub_nonneg.mpr hp) (by positivity : 0 ≤ a ^ p))
    dsimp only [a, K] at hlhs hmono hbd; linarith

/-- First-order linear scalar ODE $L^p$ energy inequality: if $v \in C([0, T])$ with $v(0) = 0$
satisfies $v'(t) = \lambda (w(t) - v(t))$ on $(0, T)$ and $|w|^p \in L^1(0, T)$ ($p \ge 1$,
$\lambda \ge 0$), then $|v(t)|^p + \lambda \int_0^t |v(\tau)|^p\,d\tau \le
\lambda \int_0^t |w(\tau)|^p\,d\tau$ for all $t \in [0, T]$. -/
theorem rpow_add_mul_integral_rpow_le_of_ode {T lam p : ℝ} {v w : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hp : 1 ≤ p)
    (hv_cont : ContinuousOn v (Set.Icc 0 T)) (hv0 : v 0 = 0)
    (hv_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt v (lam * (w t - v t)) t)
    (hw_int : IntegrableOn (fun τ ↦ |w τ| ^ p) (Set.Ioo 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |v t| ^ p + lam * (∫ τ in (0 : ℝ)..t, |v τ| ^ p) ≤
      lam * ∫ τ in (0 : ℝ)..t, |w τ| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [ode_zero_of_lam_zero hv_cont hv0 hv_deriv ht, abs_zero, zero_rpow hp0.ne',
      zero_mul, zero_mul, add_zero]
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [hv0, zero_rpow hp0.ne']
    · have hw_int1 := integrableOn_ode_rhs hlam_pos hp hv_cont hv_deriv hw_int
      have hwt : IntegrableOn (fun τ ↦ |w τ| ^ p) (Ioo 0 t) :=
        hw_int.mono_set (Ioo_subset_Ioo_right ht.2)
      let F : ℝ → ℝ := fun s ↦ ∫ τ in Ioo 0 s, lam * exp (-lam * (s - τ)) * |w τ| ^ p
      let e₀ : ℝ → ℝ := (Ioo 0 t).indicator fun _ ↦ lam
      let w₀ : ℝ → ℝ := (Ioo 0 t).indicator fun τ ↦ |w τ| ^ p
      have he₀ : Integrable e₀ volume := (integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (C := lam) measure_Ioo_lt_top.ne)
      have hw₀ : Integrable w₀ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hwt
      let H : ℝ → ℝ → ℝ := fun s τ ↦ if τ < s then e₀ s * exp (-lam * (s - τ)) * w₀ τ else 0
      have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
        refine (he₀.mul_prod hw₀).mono' ?_ ?_
        · rw [show Function.uncurry H = {z : ℝ × ℝ | z.2 < z.1}.indicator
            fun z ↦ e₀ z.1 * exp (-lam * (z.1 - z.2)) * w₀ z.2 by
            ext ⟨s, τ⟩; simp [H, Function.uncurry, indicator_apply]]
          exact (((he₀.aestronglyMeasurable.comp_fst.mul
            (Continuous.aestronglyMeasurable (by fun_prop))).mul
            hw₀.aestronglyMeasurable.comp_snd).indicator
            (measurableSet_lt measurable_snd measurable_fst))
        · filter_upwards with ⟨s, τ⟩; dsimp only [Function.uncurry, H]
          have he_nn : 0 ≤ e₀ s := indicator_nonneg (fun _ _ ↦ hlam_pos.le) _
          have hw_nn : 0 ≤ w₀ τ := indicator_nonneg (fun _ _ ↦ by positivity) _
          split_ifs with hz
          · rw [Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (mul_nonneg he_nn (exp_pos _).le) hw_nn)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right he_nn (exp_le_one_iff.mpr (by nlinarith))) hw_nn
          · rw [norm_zero]; exact mul_nonneg he_nn hw_nn
      have hslice1 : (fun s ↦ ∫ τ : ℝ, H s τ) = (Ioo 0 t).indicator F := by
        ext s; by_cases hs : s ∈ Ioo 0 t
        · rw [indicator_of_mem hs]; dsimp only [F]; rw [← integral_indicator measurableSet_Ioo]
          congr 1; ext τ; dsimp only [H, e₀, w₀]; rw [indicator_of_mem hs]
          by_cases hτ : τ ∈ Ioo 0 s
          · simp [hτ, hτ.2, show τ ∈ Ioo 0 t from ⟨hτ.1, hτ.2.trans hs.2⟩]
          · rw [indicator_of_notMem hτ]; split_ifs with hlt
            · simp [show τ ∉ Ioo 0 t from fun h ↦ hτ ⟨h.1, hlt⟩]
            · rfl
        · rw [show (fun τ ↦ H s τ) = 0 by ext τ; simp [H, e₀, hs], Pi.zero_def, integral_zero,
            indicator_of_notMem hs]
      have hslice2 : (fun τ ↦ ∫ s : ℝ, H s τ) =
          (Ioo 0 t).indicator fun τ ↦ (1 - exp (-lam * (t - τ))) * |w τ| ^ p := by
        ext τ; by_cases hτ : τ ∈ Ioo 0 t
        · rw [indicator_of_mem hτ, show (fun s ↦ H s τ) = (Ioo τ t).indicator
            (fun s ↦ (lam * exp (-lam * (s - τ))) * |w τ| ^ p) by
            ext s; dsimp only [H, e₀, w₀]; rw [indicator_of_mem hτ]
            by_cases hs : s ∈ Ioo τ t
            · simp [hs, hs.1, show s ∈ Ioo 0 t from ⟨hτ.1.trans hs.1, hs.2⟩]
            · rw [indicator_of_notMem hs]; split_ifs with hlt
              · simp [show s ∉ Ioo 0 t from fun h ↦ hs ⟨hlt, h.2⟩]
              · rfl,
            integral_indicator measurableSet_Ioo, integral_mul_const,
            integral_exp_kernel_left lam hτ.2.le]
        · rw [show (fun s ↦ H s τ) = 0 by ext s; simp [H, w₀, hτ], Pi.zero_def, integral_zero,
            indicator_of_notMem hτ]
      have hfub := MeasureTheory.integral_integral_swap hH_int
      rw [hslice1, hslice2, integral_indicator measurableSet_Ioo,
        integral_indicator measurableSet_Ioo] at hfub
      have hFt_int : IntegrableOn (fun τ ↦ lam * exp (-lam * (t - τ)) * |w τ| ^ p) (Ioo 0 t) :=
        integrableOn_mul_of_continuousOn_Icc (Continuous.continuousOn (by fun_prop)) hwt
      have hsum_eq : F t + lam * (∫ s in Ioo 0 t, F s) = lam * ∫ τ in Ioo 0 t, |w τ| ^ p := by
        rw [hfub, ← integral_const_mul]; dsimp only [F]
        rw [← integral_add hFt_int (IntegrableOn.congr_fun ((hwt.const_mul lam).sub hFt_int)
          (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo), ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
      have hvt_le : |v t| ^ p ≤ F t :=
        ode_rpow_le_duhamel hlam_pos hp hv_cont hv0 hv_deriv hw_int hw_int1 ht
      have hvi_le := setIntegral_mono_on (f := fun s ↦ |v s| ^ p) (g := F)
        (((ContinuousOn.rpow_const (continuous_abs.comp_continuousOn
          (hv_cont.mono (Icc_subset_Icc_right ht.2))) fun _ _ ↦ Or.inr hp0.le).integrableOn_Icc
          ).mono_set Ioo_subset_Icc_self)
        ((integrable_indicator_iff measurableSet_Ioo).mp (hslice1 ▸ hH_int.integral_prod_left))
        measurableSet_Ioo fun _ hs ↦ ode_rpow_le_duhamel hlam_pos hp hv_cont hv0 hv_deriv hw_int
          hw_int1 ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      linarith [mul_le_mul_of_nonneg_left hvi_le hlam_pos.le]

/-- Pointwise $L^\infty$ Duhamel bound $|v(t)| \le \lambda^{1/p} (\int_{(0, T)} |w|^p)^{1/p}$ on
$[0, T]$ for the scalar linear ODE $v'(t) = \lambda (w(t) - v(t))$ with $v(0) = 0$. -/
theorem abs_le_rpow_mul_integral_rpow_of_ode {T lam p : ℝ} {v w : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hp : 1 ≤ p)
    (hv_cont : ContinuousOn v (Set.Icc 0 T)) (hv0 : v 0 = 0)
    (hv_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt v (lam * (w t - v t)) t)
    (hw_int : IntegrableOn (fun τ ↦ |w τ| ^ p) (Set.Ioo 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |v t| ≤ lam ^ (1 / p) * (∫ τ in Set.Ioo 0 T, |w τ| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1 := rpow_add_mul_integral_rpow_le_of_ode hlam hp hv_cont hv0 hv_deriv hw_int ht
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h1
  have hv_nn : 0 ≤ lam * ∫ τ in Ioo 0 t, |v τ| ^ p :=
    mul_nonneg hlam (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
  have hvt_p : |v t| ^ p ≤ lam * ∫ τ in Ioo 0 T, |w τ| ^ p :=
    (by linarith : |v t| ^ p ≤ lam * ∫ τ in Ioo 0 t, |w τ| ^ p).trans
      (mul_le_mul_of_nonneg_left (setIntegral_mono_set hw_int (ae_of_all _ fun _ ↦ by positivity)
        (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo_right ht.2 h)) hlam)
  rw [show |v t| = (|v t| ^ p) ^ (1 / p) by
    rw [← rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', rpow_one],
    ← mul_rpow hlam (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)]
  exact rpow_le_rpow (by positivity) hvt_p (by positivity)

/-- Global $L^p(0, T)$ contractivity $\int_{(0, T)} |v|^p \le \int_{(0, T)} |w|^p$ for the scalar
linear ODE $v'(t) = \lambda (w(t) - v(t))$ with $v(0) = 0$ on $[0, T]$ ($T \ge 0$). -/
theorem integral_rpow_le_of_ode {T lam p : ℝ} {v w : ℝ → ℝ}
    (hT : 0 ≤ T) (hlam : 0 ≤ lam) (hp : 1 ≤ p)
    (hv_cont : ContinuousOn v (Set.Icc 0 T)) (hv0 : v 0 = 0)
    (hv_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt v (lam * (w t - v t)) t)
    (hw_int : IntegrableOn (fun τ ↦ |w τ| ^ p) (Set.Ioo 0 T)) :
    (∫ τ in Set.Ioo 0 T, |v τ| ^ p) ≤ ∫ τ in Set.Ioo 0 T, |w τ| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [setIntegral_congr_fun measurableSet_Ioo (fun τ hτ ↦ by
      simp [ode_zero_of_lam_zero hv_cont hv0 hv_deriv ⟨hτ.1.le, hτ.2.le⟩, zero_rpow hp0.ne'] :
      EqOn (fun τ ↦ |v τ| ^ p) 0 (Ioo 0 T)), Pi.zero_def, integral_zero]
    exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity
  · have h1 := rpow_add_mul_integral_rpow_le_of_ode hlam hp hv_cont hv0 hv_deriv hw_int ⟨hT, le_rfl⟩
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h1
    exact le_of_mul_le_mul_left (by linarith [rpow_nonneg (abs_nonneg (v T)) p]) hlam_pos

end Real
