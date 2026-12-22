module

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Analytic.Binomial

/-!
# Fractional Calculus, Prabhakar Reductions, and Left Half-Plane Bounds for Mittag-Leffler Functions

Develops fractional-calculus, Laplace-transform, and complex-analytic properties of the
Mittag-Leffler functions $E_{\alpha, \beta}(z)$, $E_\alpha(z)$, and the three-parameter Prabhakar
function $E_{\alpha, \beta}^\gamma(z)$. All results are proved under standard Lean axioms.

## Main declarations

- `Complex.mul_prabhakar_two_eq`, `Complex.mul_prabhakar_two_add_one`,
  `Complex.mul_prabhakar_two_two_mul`, and `Real` counterparts: $\gamma = 2$ Prabhakar reductions.
- `Complex.integrableOn_exp_neg_mul_rpow_mul_prabhakar`,
  `Complex.integral_exp_neg_mul_rpow_mul_prabhakar`,
  `Complex.integral_exp_neg_mul_rpow_mul_prabhakar_nat`, and `mittagLeffler` counterparts:
  complex-argument Laplace transforms.
- `Complex.riemannLiouvilleIntegral_rpow_mul_prabhakar`,
  `Complex.riemannLiouvilleIntegral_rpow_mul_mittagLeffler`, and
  `Real.riemannLiouvilleIntegral_rpow_mul_prabhakar`: Riemann-Liouville fractional integrals of
  Prabhakar and Mittag-Leffler kernels.
- `Complex.caputoDeriv_mittagLefflerOne_rpow`, `Complex.doubleRoot_mittagLeffler_ode`,
  `Complex.caputoDerivOrder_two_linearComb_mittagLefflerOne`, and classical $\alpha = 1$
  counterparts: Caputo derivatives and double-root ODEs.
- `Complex.exists_norm_mittagLeffler_one_re_nonpos_bound`: uniform left half-plane bound for
  $E_{1, \beta}(w)$ ($\beta \in \mathbb{R}$, $\mathrm{Re}(w) \le 0$).

## References

* Tareq Alodat, Quoc T. Le Gia, *Evolution of time-fractional stochastic hyperbolic diffusion
  equations on the unit sphere*, arXiv:2412.05817 (2024) (source licensed under CC BY 4.0).
-/

open scoped Real Topology
open MeasureTheory Set Filter

public section

namespace Complex

/-! ### Prabhakar Parameter Reduction at $\gamma = 2$ -/

private lemma ascPochhammer_eval_two (n : ℕ) :
    (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1).factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.factorial_succ (k + 1), Nat.cast_mul]; push_cast; ring

/-- Prabhakar parameter reduction at $\gamma = 2$: for $\mathrm{Re}(\alpha) > 0$ and
$\beta, z \in \mathbb{C}$,
$\alpha E_{\alpha, \beta}^2(z) = E_{\alpha, \beta - 1}(z) + (1 - \beta + \alpha)
E_{\alpha, \beta}(z)$. -/
theorem mul_prabhakar_two_eq {α : ℂ} (hα : 0 < α.re) (β z : ℂ) :
    α * prabhakar α β 2 z =
      mittagLeffler α (β - 1) z + (1 - β + α) * mittagLeffler α β z := by
  have hs_m1 := (summable_norm_mittagLeffler_term hα (β - 1) z).of_norm
  have hs_m2 := (summable_norm_mittagLeffler_term hα β z).of_norm
  rw [prabhakar_def, mittagLeffler_def, mittagLeffler_def, ← tsum_mul_left, ← tsum_mul_left,
    ← hs_m1.tsum_add (hs_m2.mul_left (1 - β + α))]
  congr 1; ext n
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (α * (n : ℂ) + (β - 1))
  rw [show α * (n : ℂ) + (β - 1) + 1 = α * (n : ℂ) + β by ring] at hG
  rw [ascPochhammer_eval_two, Nat.factorial_succ, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv, hG]
  field_simp [hfac]; push_cast; ring

/-- Prabhakar reduction at $\beta = \alpha + 1$, $\gamma = 2$:
$\alpha E_{\alpha, \alpha + 1}^2(z) = E_{\alpha, \alpha}(z)$ for $\mathrm{Re}(\alpha) > 0$. -/
theorem mul_prabhakar_two_add_one {α : ℂ} (hα : 0 < α.re) (z : ℂ) :
    α * prabhakar α (α + 1) 2 z = mittagLeffler α α z := by
  simpa [add_sub_cancel_right] using mul_prabhakar_two_eq hα (α + 1) z

/-- Prabhakar reduction at $\beta = 2\alpha$, $\gamma = 2$:
$\alpha E_{\alpha, 2\alpha}^2(z) = E_{\alpha, 2\alpha - 1}(z) + (1 - \alpha) E_{\alpha, 2\alpha}(z)$
for $\mathrm{Re}(\alpha) > 0$. -/
theorem mul_prabhakar_two_two_mul {α : ℂ} (hα : 0 < α.re) (z : ℂ) :
    α * prabhakar α (2 * α) 2 z =
      mittagLeffler α (2 * α - 1) z + (1 - α) * mittagLeffler α (2 * α) z := by
  have h := mul_prabhakar_two_eq hα (2 * α) z
  rwa [show (1 : ℂ) - 2 * α + α = 1 - α by ring] at h

end Complex

namespace Real

/-- Real Prabhakar parameter reduction at $\gamma = 2$: for $\alpha > 0$ and $\beta, x \in
\mathbb{R}$, $\alpha E_{\alpha, \beta}^2(x) = E_{\alpha, \beta - 1}(x) + (1 - \beta + \alpha)
E_{\alpha, \beta}(x)$. -/
theorem mul_prabhakar_two_eq {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    α * prabhakar α β 2 x =
      mittagLeffler α (β - 1) x + (1 - β + α) * mittagLeffler α β x := by
  apply Complex.ofReal_injective; push_cast
  simpa using Complex.mul_prabhakar_two_eq (α := (α : ℂ)) (by simpa using hα) β x

/-- Real Prabhakar reduction at $\beta = \alpha + 1$, $\gamma = 2$:
$\alpha E_{\alpha, \alpha + 1}^2(x) = E_{\alpha, \alpha}(x)$ for $\alpha > 0$. -/
theorem mul_prabhakar_two_add_one {α : ℝ} (hα : 0 < α) (x : ℝ) :
    α * prabhakar α (α + 1) 2 x = mittagLeffler α α x := by
  simpa [add_sub_cancel_right] using mul_prabhakar_two_eq hα (α + 1) x

/-- Real Prabhakar reduction at $\beta = 2\alpha$, $\gamma = 2$:
$\alpha E_{\alpha, 2\alpha}^2(x) = E_{\alpha, 2\alpha - 1}(x) + (1 - \alpha)
E_{\alpha, 2\alpha}(x)$ for $\alpha > 0$. -/
theorem mul_prabhakar_two_two_mul {α : ℝ} (hα : 0 < α) (x : ℝ) :
    α * prabhakar α (2 * α) 2 x =
      mittagLeffler α (2 * α - 1) x + (1 - α) * mittagLeffler α (2 * α) x := by
  have h := mul_prabhakar_two_eq hα (2 * α) x
  rwa [show (1 : ℝ) - 2 * α + α = 1 - α by ring] at h

end Real

namespace Complex

/-! ### Complex-Argument Laplace Transforms of Prabhakar and Mittag-Leffler Kernels -/

private lemma integrableOn_rpow_exp_neg {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (fun y : ℝ ↦ y ^ (a - 1) * Real.exp (-(s * y))) (Ioi 0) := by
  have hsc : IntegrableOn (fun y : ℝ ↦ Real.exp (-s * y) * (s * y) ^ (a - 1)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1)) 0 hs).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent ha)).congr_fun
      (fun y _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hsc.const_mul (s ^ (-(a - 1)))) (fun y hy ↦ ?_) measurableSet_Ioi
  have hinv : s ^ (-(a - 1)) * s ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
  rw [Real.mul_rpow hs.le (mem_Ioi.mp hy).le, neg_mul]
  linear_combination y ^ (a - 1) * Real.exp (-(s * y)) * hinv

private lemma ascPochhammer_eval_ofReal (γ : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval γ : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (γ : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]; push_cast; rw [ih]

private lemma multichoose_ofReal_eq_ascPochhammer_div_factorial (γ : ℝ) (n : ℕ) :
    ((Ring.multichoose γ n : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (γ : ℂ) / (n.factorial : ℂ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) h
  push_cast at hC; rw [ascPochhammer_eval_ofReal] at hC; rw [← hC]
  field_simp [(Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℂ) ≠ 0)]

private noncomputable def complexPrabhakarLaplaceTerm (α β γ s : ℝ) (w : ℂ) (n : ℕ) (t : ℝ) :
    ℂ :=
  Complex.exp (-(s : ℂ) * (t : ℂ)) * (((t ^ (β - 1) : ℝ) : ℂ) *
    ((ascPochhammer ℂ n).eval (γ : ℂ) /
      ((n.factorial : ℂ) * Complex.Gamma ((α : ℂ) * (n : ℂ) + (β : ℂ))) *
      (w * ((t ^ α : ℝ) : ℂ)) ^ n))

private lemma complexPrabhakarLaplaceTerm_eq_on {α β γ s t : ℝ} (w : ℂ) (ht : t ∈ Ioi (0 : ℝ))
    (n : ℕ) :
    complexPrabhakarLaplaceTerm α β γ s w n t =
      ((ascPochhammer ℂ n).eval (γ : ℂ) /
          ((n.factorial : ℂ) * Complex.Gamma ((α : ℂ) * (n : ℂ) + (β : ℂ))) * w ^ n) *
        (((t ^ (α * (n : ℝ) + β - 1) * Real.exp (-(s * t)) : ℝ) : ℂ)) := by
  have ht0 : 0 < t := mem_Ioi.mp ht; dsimp only [complexPrabhakarLaplaceTerm]
  rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht0.le,
    show Complex.exp (-(s : ℂ) * (t : ℂ)) = ((Real.exp (-(s * t)) : ℝ) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
    show t ^ (α * (n : ℝ) + β - 1) = t ^ (β - 1) * t ^ (α * (n : ℝ)) by
      rw [← Real.rpow_add ht0]; congr 1; ring]
  push_cast; ring

private lemma integrableOn_complexPrabhakarLaplaceTerm {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ : ℝ) (w : ℂ) (hs : 0 < s) (n : ℕ) :
    IntegrableOn (complexPrabhakarLaplaceTerm α β γ s w n) (Ioi 0) :=
  IntegrableOn.congr_fun
    (((integrableOn_rpow_exp_neg (a := α * (n : ℝ) + β) (by positivity) hs).ofReal).const_mul _)
    (fun t ht ↦ (complexPrabhakarLaplaceTerm_eq_on w ht n).symm) measurableSet_Ioi

private lemma integral_complexPrabhakarLaplaceTerm {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ : ℝ) (w : ℂ) (hs : 0 < s) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), complexPrabhakarLaplaceTerm α β γ s w n t) =
      ((s ^ (-β) : ℝ) : ℂ) *
        (((Ring.multichoose γ n : ℝ) : ℂ) * (w / ((s ^ α : ℝ) : ℂ)) ^ n) := by
  have hpos : 0 < α * (n : ℝ) + β := by positivity
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ complexPrabhakarLaplaceTerm_eq_on w ht n,
    integral_const_mul, show (∫ t in Ioi (0 : ℝ),
      ((t ^ (α * (n : ℝ) + β - 1) * Real.exp (-(s * t)) : ℝ) : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), t ^ (α * (n : ℝ) + β - 1) * Real.exp (-(s * t)) : ℝ) : ℂ) from
      integral_ofReal, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hs,
    show Complex.Gamma ((α : ℂ) * (n : ℂ) + (β : ℂ)) =
      ((Real.Gamma (α * (n : ℝ) + β) : ℝ) : ℂ) by rw [← Complex.Gamma_ofReal]; push_cast; rfl,
    show ((1 / s) ^ (α * (n : ℝ) + β) : ℝ) = s ^ (-β) / (s ^ α) ^ n by
      rw [one_div, Real.inv_rpow hs.le, Real.rpow_add hs, Real.rpow_mul hs.le, Real.rpow_natCast,
        Real.rpow_neg hs.le]; field_simp [(pow_pos hsα n).ne'],
    multichoose_ofReal_eq_ascPochhammer_div_factorial, div_pow]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hpos).ne',
    pow_ne_zero n (Complex.ofReal_ne_zero.mpr hsα.ne'),
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℂ) ≠ 0)]

private lemma summable_integral_norm_complexPrabhakarLaplaceTerm {α β γ s : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s) (hw : ‖w‖ < s ^ α) :
    Summable fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖complexPrabhakarLaplaceTerm α β γ s w n t‖ := by
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hq : |‖w‖ / s ^ α| < 1 := by
    rwa [abs_of_nonneg (div_nonneg (norm_nonneg w) hsα.le), div_lt_one hsα]
  refine ((TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
    (r := γ) hq).summable.mul_left (s ^ (-β))).congr fun n ↦ ?_
  have hpos : 0 < α * (n : ℝ) + β := by positivity
  have hpoch_pos : 0 ≤ (ascPochhammer ℝ n).eval γ := by
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast]
      exact mul_nonneg (ih (by positivity)) (by positivity)
  have hG_pos : 0 < Real.Gamma (α * (n : ℝ) + β) := Real.Gamma_pos_of_pos hpos
  have hint_eq : (∫ t in Ioi (0 : ℝ), ‖complexPrabhakarLaplaceTerm α β γ s w n t‖) =
      ((ascPochhammer ℝ n).eval γ / ((n.factorial : ℝ) * Real.Gamma (α * (n : ℝ) + β)) *
        ‖w‖ ^ n) * ∫ t in Ioi (0 : ℝ), t ^ (α * (n : ℝ) + β - 1) * Real.exp (-(s * t)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [complexPrabhakarLaplaceTerm_eq_on w ht n, norm_mul, norm_mul, norm_div, norm_mul, norm_pow,
      ← ascPochhammer_eval_ofReal, show Complex.Gamma ((α : ℂ) * (n : ℂ) + (β : ℂ)) =
        ((Real.Gamma (α * (n : ℝ) + β) : ℝ) : ℂ) by rw [← Complex.Gamma_ofReal]; push_cast; rfl,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg hpoch_pos, Real.norm_of_nonneg hG_pos.le,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le)]
  rw [hint_eq, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hs,
    show (1 / s) ^ (α * (n : ℝ) + β) = s ^ (-β) / (s ^ α) ^ n by
      rw [one_div, Real.inv_rpow hs.le, Real.rpow_add hs, Real.rpow_mul hs.le, Real.rpow_natCast,
        Real.rpow_neg hs.le]; field_simp [(pow_pos hsα n).ne'],
    show Ring.multichoose γ n = (ascPochhammer ℝ n).eval γ / (n.factorial : ℝ) by
      have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ n
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
      rw [← h]; field_simp [(Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℝ) ≠ 0)],
    div_pow]
  field_simp [hG_pos.ne', (pow_pos hsα n).ne',
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℝ) ≠ 0)]

/-- Half-line integrability of the damped complex-argument Prabhakar kernel for
$\alpha, \beta, \gamma, s > 0$ and $w \in \mathbb{C}$ with $\|w\| < s^\alpha$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_prabhakar {α β γ s : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s) (hw : ‖w‖ < s ^ α) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
      (((t ^ (β - 1) : ℝ) : ℂ) * prabhakar (α : ℂ) (β : ℂ) (γ : ℂ) (w * ((t ^ α : ℝ) : ℂ))))
      (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := complexPrabhakarLaplaceTerm α β γ s w
  have hF_int : ∀ n : ℕ, Integrable (F n) μ :=
    fun n ↦ integrableOn_complexPrabhakarLaplaceTerm hα hβ γ w hs n
  have hae : (fun t : ℝ ↦ ‖Complex.exp (-(s : ℂ) * (t : ℂ)) *
      (((t ^ (β - 1) : ℝ) : ℂ) * prabhakar (α : ℂ) (β : ℂ) (γ : ℂ) (w * ((t ^ α : ℝ) : ℂ)))‖ₑ)
      ≤ᵐ[μ] fun t : ℝ ↦ ∑' n : ℕ, ‖F n t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [F, complexPrabhakarLaplaceTerm]
    rw [← (hasSum_prabhakar (α := (α : ℂ)) (by simpa using hα) β γ (w * ((t ^ α : ℝ) : ℂ))).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_left]
    exact eNorm_tsum_le_tsum_eNorm (f := fun n ↦ F n t)
  refine ⟨((Continuous.continuousOn (by fun_prop)).mul
      ((Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')).mul
        ((differentiable_prabhakar (α := (α : ℂ)) (by simpa using hα) β γ).continuous
          |>.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
              Or.inl (mem_Ioi.mp ht).ne')))))).aestronglyMeasurable measurableSet_Ioi,
    lt_of_le_of_lt (lintegral_mono_ae hae) ?_⟩
  rw [lintegral_tsum fun n ↦ (hF_int n).1.eNorm]
  have hl (n : ℕ) : ∫⁻ t, ‖F n t‖ₑ ∂μ = ‖∫ t, ‖F n t‖ ∂μ‖ₑ := by
    dsimp only [eNorm]; rw [lintegral_coe_eq_integral _ (hF_int n).norm, ENNReal.coe_nnreal_eq,
      coe_nnNorm, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [coe_nnNorm]
  simp_rw [hl]; exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp
    (summable_integral_norm_complexPrabhakarLaplaceTerm hα hβ hγ hs hw).abs)).lt_top

/-- Exact complex-argument Laplace transform of the Prabhakar power kernel for
$\alpha, \beta, \gamma, s > 0$ and $w \in \mathbb{C}$ with $\|w\| < s^\alpha$:
$\int_0^\infty \mathrm{e}^{-st} t^{\beta - 1} E_{\alpha, \beta}^\gamma(w t^\alpha)\,\mathrm{d}t
= s^{-\beta} (1 - w / s^\alpha)^{-\gamma}$. -/
theorem integral_exp_neg_mul_rpow_mul_prabhakar {α β γ s : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s) (hw : ‖w‖ < s ^ α) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) *
      (((t ^ (β - 1) : ℝ) : ℂ) * prabhakar (α : ℂ) (β : ℂ) (γ : ℂ) (w * ((t ^ α : ℝ) : ℂ)))) =
      ((s ^ (-β) : ℝ) : ℂ) / ((1 : ℂ) - w / ((s ^ α : ℝ) : ℂ)) ^ (γ : ℂ) := by
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hq : ‖w / ((s ^ α : ℝ) : ℂ)‖ < 1 := by
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hsα.le, div_lt_one hsα]
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun n ↦ integrableOn_complexPrabhakarLaplaceTerm hα hβ γ w hs n)
    (summable_integral_norm_complexPrabhakarLaplaceTerm hα hβ hγ hs hw)
  rw [funext (integral_complexPrabhakarLaplaceTerm hα hβ γ w hs)] at htsum
  have hmc_eq : ∀ n : ℕ, Ring.multichoose (γ : ℂ) n = ((Ring.multichoose γ n : ℝ) : ℂ) := fun n ↦ by
    have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (γ : ℂ) n
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h1
    rw [multichoose_ofReal_eq_ascPochhammer_div_factorial, ← h1]
    field_simp [(Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℂ) ≠ 0)]
  have hbinom := ((TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
    (r := (γ : ℂ)) hq).mul_left ((s ^ (-β) : ℝ) : ℂ)).congr_fun fun n ↦ by rw [hmc_eq n]
  have hint_eq : (∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) *
      (((t ^ (β - 1) : ℝ) : ℂ) * prabhakar (α : ℂ) (β : ℂ) (γ : ℂ) (w * ((t ^ α : ℝ) : ℂ)))) =
      ∫ t in Ioi (0 : ℝ), (∑' n : ℕ, complexPrabhakarLaplaceTerm α β γ s w n t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [complexPrabhakarLaplaceTerm]
      rw [← (hasSum_prabhakar (α := (α : ℂ)) (by simpa using hα) β γ
        (w * ((t ^ α : ℝ) : ℂ))).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  rw [hint_eq, htsum.unique hbinom, mul_one_div]

/-- Exact complex-argument Laplace transform of the integer-order Prabhakar kernel for
$\alpha, \beta, s > 0$, $q \in \mathbb{N}$ with $1 \le q$, and $\|w\| < s^\alpha$:
$\int_0^\infty \mathrm{e}^{-st} t^{\beta - 1} E_{\alpha, \beta}^q(w t^\alpha)\,\mathrm{d}t
= s^{\alpha q - \beta} / (s^\alpha - w)^q$. -/
theorem integral_exp_neg_mul_rpow_mul_prabhakar_nat {α β s : ℝ} {q : ℕ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 1 ≤ q) (hs : 0 < s) (hw : ‖w‖ < s ^ α) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) *
      (((t ^ (β - 1) : ℝ) : ℂ) * prabhakar (α : ℂ) (β : ℂ) (q : ℂ) (w * ((t ^ α : ℝ) : ℂ)))) =
      ((s ^ (α * (q : ℝ) - β) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - w) ^ q := by
  have h := integral_exp_neg_mul_rpow_mul_prabhakar (w := w) hα hβ
    (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (q : ℝ)) hs hw
  simp only [Complex.ofReal_natCast, Complex.cpow_natCast] at h
  rw [h, show (1 : ℂ) - w / ((s ^ α : ℝ) : ℂ) = (((s ^ α : ℝ) : ℂ) - w) / ((s ^ α : ℝ) : ℂ) by
      field_simp [Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs α).ne'],
    div_pow, div_div_eq_mul_div, show s ^ (α * (q : ℝ) - β) = s ^ (-β) * (s ^ α) ^ q by
      rw [← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.le, ← Real.rpow_add hs]; congr 1; ring]
  push_cast; ring

/-- Half-line integrability of the damped complex-argument two-parameter Mittag-Leffler kernel for
$\alpha, \beta, s > 0$ and $\|w\| < s^\alpha$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_mittagLeffler {α β s : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (hw : ‖w‖ < s ^ α) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
      (((t ^ (β - 1) : ℝ) : ℂ) * mittagLeffler (α : ℂ) (β : ℂ) (w * ((t ^ α : ℝ) : ℂ))))
      (Ioi 0) := by
  simpa only [Complex.ofReal_one, prabhakar_one_gamma] using
    integrableOn_exp_neg_mul_rpow_mul_prabhakar (w := w) hα hβ zero_lt_one hs hw

/-- Exact complex-argument Laplace transform of the two-parameter Mittag-Leffler kernel for
$\alpha, \beta, s > 0$ and $\|w\| < s^\alpha$:
$\int_0^\infty \mathrm{e}^{-st} t^{\beta - 1} E_{\alpha, \beta}(w t^\alpha)\,\mathrm{d}t
= s^{\alpha - \beta} / (s^\alpha - w)$. -/
theorem integral_exp_neg_mul_rpow_mul_mittagLeffler {α β s : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (hw : ‖w‖ < s ^ α) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) *
      (((t ^ (β - 1) : ℝ) : ℂ) * mittagLeffler (α : ℂ) (β : ℂ) (w * ((t ^ α : ℝ) : ℂ)))) =
      ((s ^ (α - β) : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - w) := by
  simpa only [Nat.cast_one, prabhakar_one_gamma, mul_one, pow_one] using
    integral_exp_neg_mul_rpow_mul_prabhakar_nat (q := 1) (w := w) hα hβ le_rfl hs hw

/-! ### Riemann-Liouville Fractional Integrals of Prabhakar and Mittag-Leffler Kernels -/

private lemma riemannLiouvilleIntegral_const_mul (ν a x : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    riemannLiouvilleIntegral ν a (fun t : ℝ ↦ c * f t) x =
      c * riemannLiouvilleIntegral ν a f x := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
  congr 1; ext t; rw [Complex.real_smul, Complex.real_smul]; ring

private lemma riemannLiouvilleIntegral_ofReal_rpow {ν γ x : ℝ} (hν : 0 < ν) (hγ : -1 < γ)
    (hx : 0 < x) (c : ℂ) :
    riemannLiouvilleIntegral ν 0 (fun t : ℝ ↦ c * ((t ^ γ : ℝ) : ℂ)) x =
      c * (((Real.Gamma (γ + 1) / Real.Gamma (ν + γ + 1) * x ^ (ν + γ) : ℝ) : ℂ)) := by
  rw [riemannLiouvilleIntegral_const_mul, riemannLiouvilleIntegral_def]
  simp_rw [show ∀ t : ℝ, ((x - t) ^ (ν - 1) / Real.Gamma ν) • ((t ^ γ : ℝ) : ℂ) =
    ((((x - t) ^ (ν - 1) / Real.Gamma ν * (t - 0) ^ γ : ℝ) : ℂ)) from fun t ↦ by
      rw [Complex.real_smul, sub_zero]; push_cast; ring]
  rw [show (∫ t in Ioo 0 x, (((x - t) ^ (ν - 1) / Real.Gamma ν * (t - 0) ^ γ : ℝ) : ℂ)) =
      ((∫ t in Ioo 0 x, (x - t) ^ (ν - 1) / Real.Gamma ν * (t - 0) ^ γ : ℝ) : ℂ) from
      integral_ofReal]
  have hreal := riemannLiouvilleIntegral_sub_rpow hν hγ hx
  rw [riemannLiouvilleIntegral_def, sub_zero] at hreal
  simpa only [smul_eq_mul] using congrArg (fun r : ℝ ↦ c * (r : ℂ)) hreal

private lemma riemannLiouvilleIntegral_tsum_rpow {ν α γ x : ℝ} {c : ℕ → ℂ}
    (hν : 0 < ν) (hα : 0 < α) (hγ : -1 < γ) (hx : 0 < x)
    (hc : Summable fun n : ℕ ↦ ‖c n‖ * (x ^ α) ^ n) :
    riemannLiouvilleIntegral ν 0
      (fun t : ℝ ↦ ∑' n : ℕ, c n * ((t ^ (γ + α * (n : ℝ)) : ℝ) : ℂ)) x =
      ∑' n : ℕ, c n * (((Real.Gamma (γ + α * (n : ℝ) + 1) /
        Real.Gamma (ν + (γ + α * (n : ℝ)) + 1) * x ^ (ν + (γ + α * (n : ℝ))) : ℝ) : ℂ)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 x)
  let F : ℕ → ℝ → ℂ := fun n t ↦
    ((x - t) ^ (ν - 1) / Real.Gamma ν) • (c n * ((t ^ (γ + α * (n : ℝ)) : ℝ) : ℂ))
  have hGν : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    have hbase : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (ν - 1) / Real.Gamma ν * (t - 0) ^ (γ + α * n))
        (Ioo 0 x) := by
      simpa only [smul_eq_mul] using riemannLiouvilleIntegrable_iff.mp
        (riemannLiouvilleIntegrable_sub_rpow hν (by linarith [mul_nonneg hα.le (Nat.cast_nonneg n)])
          0 x)
    refine (hbase.ofReal.const_mul (c n)).congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [F]; rw [Complex.real_smul, sub_zero]; push_cast
    simp only [mul_left_comm]; rfl
  have hF_norm_le : ∀ n : ℕ, ∫ t, ‖F n t‖ ∂μ ≤
      (Real.Gamma (γ + 1) / Real.Gamma (ν + γ + 1) * x ^ (ν + γ)) * (‖c n‖ * (x ^ α) ^ n) := by
    intro n
    have hbase : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (ν - 1) / Real.Gamma ν * (t - 0) ^ γ)
        (Ioo 0 x) := by
      simpa only [smul_eq_mul] using
        riemannLiouvilleIntegrable_iff.mp (riemannLiouvilleIntegrable_sub_rpow hν hγ 0 x)
    have hreal : ∫ t in Ioo 0 x, (x - t) ^ (ν - 1) / Real.Gamma ν * (t - 0) ^ γ =
        Real.Gamma (γ + 1) / Real.Gamma (ν + γ + 1) * x ^ (ν + γ) := by
      have h := riemannLiouvilleIntegral_sub_rpow hν hγ hx
      rw [riemannLiouvilleIntegral_def, sub_zero] at h; simpa only [smul_eq_mul] using h
    have hint_le : ∫ t, ‖F n t‖ ∂μ ≤ ∫ t in Ioo 0 x, (‖c n‖ * (x ^ α) ^ n) *
        ((x - t) ^ (ν - 1) / Real.Gamma ν * (t - 0) ^ γ) := by
      refine setIntegral_mono_on (hF_int n).norm (hbase.const_mul _) measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [F]
      rw [norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGν.le),
        Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), Real.rpow_add ht.1, sub_zero]
      have ht_le : t ^ (α * (n : ℝ)) ≤ (x ^ α) ^ n := by
        rw [Real.rpow_mul ht.1.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (Real.rpow_nonneg ht.1.le _)
          (Real.rpow_le_rpow ht.1.le ht.2.le hα.le) n
      have hfac_nn : 0 ≤ (x - t) ^ (ν - 1) / Real.Gamma ν * t ^ γ :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGν.le)
          (Real.rpow_nonneg ht.1.le _)
      calc (x - t) ^ (ν - 1) / Real.Gamma ν * (‖c n‖ * (t ^ γ * t ^ (α * (n : ℝ))))
          = (‖c n‖ * t ^ (α * (n : ℝ))) * ((x - t) ^ (ν - 1) / Real.Gamma ν * t ^ γ) := by ring
        _ ≤ (‖c n‖ * (x ^ α) ^ n) * ((x - t) ^ (ν - 1) / Real.Gamma ν * t ^ γ) := by gcongr
    rw [integral_const_mul, hreal] at hint_le; linarith
  have htsum := hasSum_integral_of_summable_integral_norm hF_int
    (Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hF_norm_le (hc.mul_left _))
  rw [show riemannLiouvilleIntegral ν 0
      (fun t : ℝ ↦ ∑' n : ℕ, c n * ((t ^ (γ + α * (n : ℝ)) : ℝ) : ℂ)) x =
      ∫ t, (∑' n : ℕ, F n t) ∂μ by
    rw [riemannLiouvilleIntegral_def]; exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      dsimp only [F]; rw [tsum_const_smul''], ← htsum.tsum_eq]
  congr 1; ext n
  have h := riemannLiouvilleIntegral_ofReal_rpow hν
    (by linarith [mul_nonneg hα.le (Nat.cast_nonneg n)] : -1 < γ + α * (n : ℝ)) hx (c n)
  rwa [riemannLiouvilleIntegral_def] at h

/-- Riemann-Liouville fractional integral of order $\nu > 0$ of the complex-argument Prabhakar
power kernel $t^{\beta - 1} E_{\alpha, \beta}^\gamma(w t^\alpha)$ for $\alpha, \beta, x > 0$:
$(I_{0+}^\nu [t^{\beta - 1} E_{\alpha, \beta}^\gamma(w t^\alpha)])(x) =
x^{\beta + \nu - 1} E_{\alpha, \beta + \nu}^\gamma(w x^\alpha)$. -/
theorem riemannLiouvilleIntegral_rpow_mul_prabhakar {ν α β x : ℝ} (γ : ℝ) (w : ℂ)
    (hν : 0 < ν) (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    riemannLiouvilleIntegral ν 0
      (fun t : ℝ ↦ ((t ^ (β - 1) : ℝ) : ℂ) *
        prabhakar (α : ℂ) (β : ℂ) (γ : ℂ) (w * ((t ^ α : ℝ) : ℂ))) x =
      ((x ^ (β + ν - 1) : ℝ) : ℂ) *
        prabhakar (α : ℂ) ((β + ν : ℝ) : ℂ) (γ : ℂ) (w * ((x ^ α : ℝ) : ℂ)) := by
  let c : ℕ → ℂ := fun n ↦
    (ascPochhammer ℂ n).eval (γ : ℂ) /
      ((n.factorial : ℂ) * Complex.Gamma ((α : ℂ) * (n : ℂ) + (β : ℂ))) * w ^ n
  have hfun : EqOn
      (fun t : ℝ ↦ ((t ^ (β - 1) : ℝ) : ℂ) *
        prabhakar (α : ℂ) (β : ℂ) (γ : ℂ) (w * ((t ^ α : ℝ) : ℂ)))
      (fun t : ℝ ↦ ∑' n : ℕ, c n * ((t ^ ((β - 1) + α * (n : ℝ)) : ℝ) : ℂ)) (Ioo 0 x) := by
    intro t ht; dsimp only; rw [prabhakar_def, ← tsum_mul_left]; congr 1; ext n; dsimp only [c]
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.1.le,
      Real.rpow_add ht.1]; push_cast; ring
  have hc : Summable fun n : ℕ ↦ ‖c n‖ * (x ^ α) ^ n :=
    (summable_norm_prabhakar_term (α := (α : ℂ)) (by simpa using hα) (β : ℂ) (γ : ℂ)
      (w * ((x ^ α : ℝ) : ℂ))).congr fun n ↦ by
      dsimp only [c]
      rw [mul_pow, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hx.le α)]; ring
  rw [riemannLiouvilleIntegral_congr hfun,
    riemannLiouvilleIntegral_tsum_rpow hν hα (by linarith) hx hc, prabhakar_def, ← tsum_mul_left]
  congr 1; ext n
  have hpos1 : 0 < β - 1 + α * (n : ℝ) + 1 := by linarith [mul_nonneg hα.le (Nat.cast_nonneg n)]
  have hpos2 : 0 < ν + (β - 1 + α * (n : ℝ)) + 1 := by linarith
  dsimp only [c]
  rw [show Complex.Gamma ((α : ℂ) * (n : ℂ) + (β : ℂ)) =
      ((Real.Gamma (β - 1 + α * (n : ℝ) + 1) : ℝ) : ℂ) by
        rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring,
    show Complex.Gamma ((α : ℂ) * (n : ℂ) + ((β + ν : ℝ) : ℂ)) =
      ((Real.Gamma (ν + (β - 1 + α * (n : ℝ)) + 1) : ℝ) : ℂ) by
        rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring,
    show x ^ (ν + (β - 1 + α * (n : ℝ))) = x ^ (β + ν - 1) * (x ^ α) ^ n by
      rw [← Real.rpow_natCast (x ^ α), ← Real.rpow_mul hx.le, ← Real.rpow_add hx]; congr 1; ring,
    mul_pow, ← Complex.ofReal_pow]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hpos1).ne',
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hpos2).ne',
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℂ) ≠ 0)]

/-- Riemann-Liouville fractional integral of order $\nu > 0$ of the complex-argument
two-parameter Mittag-Leffler power kernel $t^{\beta - 1} E_{\alpha, \beta}(w t^\alpha)$. -/
theorem riemannLiouvilleIntegral_rpow_mul_mittagLeffler {ν α β x : ℝ} (w : ℂ)
    (hν : 0 < ν) (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    riemannLiouvilleIntegral ν 0
      (fun t : ℝ ↦ ((t ^ (β - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (β : ℂ) (w * ((t ^ α : ℝ) : ℂ))) x =
      ((x ^ (β + ν - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((β + ν : ℝ) : ℂ) (w * ((x ^ α : ℝ) : ℂ)) := by
  simpa only [Complex.ofReal_one, prabhakar_one_gamma] using
    riemannLiouvilleIntegral_rpow_mul_prabhakar 1 w hν hα hβ hx

end Complex

namespace Real

/-- Real Riemann-Liouville fractional integral of order $\nu > 0$ of the Prabhakar power kernel
$t^{\beta - 1} E_{\alpha, \beta}^\gamma(w t^\alpha)$ for $\alpha, \beta, x > 0$. -/
theorem riemannLiouvilleIntegral_rpow_mul_prabhakar {ν α β x : ℝ} (γ w : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    riemannLiouvilleIntegral ν 0
      (fun t : ℝ ↦ t ^ (β - 1) * prabhakar α β γ (w * t ^ α)) x =
      x ^ (β + ν - 1) * prabhakar α (β + ν) γ (w * x ^ α) := by
  apply Complex.ofReal_injective
  have hC := Complex.riemannLiouvilleIntegral_rpow_mul_prabhakar γ (w : ℂ) hν hα hβ hx
  rw [riemannLiouvilleIntegral_def] at hC ⊢
  rw [show ((∫ t in Ioo 0 x, ((x - t) ^ (ν - 1) / Real.Gamma ν) •
      (t ^ (β - 1) * prabhakar α β γ (w * t ^ α)) : ℝ) : ℂ) =
      ∫ t in Ioo 0 x, ((((x - t) ^ (ν - 1) / Real.Gamma ν) •
        (t ^ (β - 1) * prabhakar α β γ (w * t ^ α)) : ℝ) : ℂ) from
    (integral_ofReal (𝕜 := ℂ)).symm]
  convert hC using 2
  · ext t; rw [Complex.real_smul, smul_eq_mul]; push_cast; ring
  · push_cast; rfl

end Real

namespace Complex

/-! ### Derivatives and Caputo Fractional Derivatives of Mittag-Leffler Functions -/

/-- Derivative on $(0, \infty)$ of $t \mapsto t^{\beta - 1} E_{\alpha, \beta}^\gamma(w t^\alpha)$
with complex argument $w \in \mathbb{C}$:
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl(t^{\beta - 1} E_{\alpha, \beta}^\gamma(w t^\alpha)\bigr) =
t^{\beta - 2} E_{\alpha, \beta - 1}^\gamma(w t^\alpha)$. -/
theorem hasDerivAt_rpow_mul_prabhakar {α t : ℝ} (hα : 0 < α) (β γ : ℝ) (w : ℂ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ((s ^ (β - 1) : ℝ) : ℂ) *
      prabhakar (α : ℂ) (β : ℂ) (γ : ℂ) (w * ((s ^ α : ℝ) : ℂ)))
      (((t ^ (β - 2) : ℝ) : ℂ) *
        prabhakar (α : ℂ) ((β - 1 : ℝ) : ℂ) (γ : ℂ) (w * ((t ^ α : ℝ) : ℂ))) t := by
  have hd1 := (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl ht.ne')).ofReal_comp
  have hd_in := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).ofReal_comp).const_mul w
  have hd2 : HasDerivAt
      (fun s : ℝ ↦ prabhakar (α : ℂ) (β : ℂ) (γ : ℂ) (w * ((s ^ α : ℝ) : ℂ)))
      (((γ : ℂ) * prabhakar (α : ℂ) ((α : ℂ) + (β : ℂ)) ((γ : ℂ) + 1) (w * ((t ^ α : ℝ) : ℂ))) *
        (w * (((α * t ^ (α - 1) : ℝ) : ℂ)))) t := by
    have hp := hasDerivAt_prabhakar (α := (α : ℂ)) (by simpa using hα) (β : ℂ) (γ : ℂ)
      (w * ((t ^ α : ℝ) : ℂ))
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hp.scomp t hd_in
  refine (hd1.mul hd2).congr_deriv ?_
  have hsub := sub_one_mul_prabhakar_add (α := (α : ℂ)) (by simpa using hα) (β : ℂ) (γ : ℂ)
    (w * ((t ^ α : ℝ) : ℂ))
  rw [show t ^ (β - 1 - 1) = t ^ (β - 2) by congr 1; ring,
    show ((β - 1 : ℝ) : ℂ) = (β : ℂ) - 1 by push_cast; ring, ← hsub]
  have hpow2C : ((t ^ (β - 1) : ℝ) : ℂ) * ((t ^ (α - 1) : ℝ) : ℂ) =
      ((t ^ (β - 2) : ℝ) : ℂ) * ((t ^ α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 2; ring
  push_cast; linear_combination (α : ℂ) * (γ : ℂ) * w *
    prabhakar (α : ℂ) ((α : ℂ) + (β : ℂ)) ((γ : ℂ) + 1) (w * ((t ^ α : ℝ) : ℂ)) * hpow2C

/-- Derivative on $(0, \infty)$ of $t \mapsto E_\alpha(w t^\alpha)$ for $\alpha > 0$ and
$w \in \mathbb{C}$:
$\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(w t^\alpha) = w t^{\alpha - 1}
E_{\alpha, \alpha}(w t^\alpha)$. -/
theorem hasDerivAt_mittagLefflerOne_mul_rpow {α t : ℝ} (hα : 0 < α) (w : ℂ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ mittagLefflerOne (α : ℂ) (w * ((s ^ α : ℝ) : ℂ)))
      (w * ((t ^ (α - 1) : ℝ) : ℂ) * mittagLeffler (α : ℂ) (α : ℂ) (w * ((t ^ α : ℝ) : ℂ))) t := by
  have hd := hasDerivAt_rpow_mul_prabhakar hα 1 1 w ht
  simp only [Complex.ofReal_one, sub_self, Real.rpow_zero, one_mul, prabhakar_one_gamma,
    Complex.ofReal_zero] at hd
  rw [show (fun s : ℝ ↦ mittagLeffler (α : ℂ) 1 (w * ((s ^ α : ℝ) : ℂ))) =
    fun s : ℝ ↦ mittagLefflerOne (α : ℂ) (w * ((s ^ α : ℝ) : ℂ)) from
    funext fun _ ↦ (mittagLefflerOne_def _ _).symm] at hd
  refine hd.congr_deriv ?_
  have hshift := mul_mittagLeffler_add_left (α := (α : ℂ)) (by simpa using hα) 0
    (w * ((t ^ α : ℝ) : ℂ))
  rw [add_zero, Complex.Gamma_zero, inv_zero, sub_zero] at hshift
  have hpow : ((t ^ ((1 : ℝ) - 2) : ℝ) : ℂ) * ((t ^ α : ℝ) : ℂ) = ((t ^ (α - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add ht]; congr 2; ring
  rw [← hshift]; linear_combination w * mittagLeffler (α : ℂ) (α : ℂ) (w * ((t ^ α : ℝ) : ℂ)) * hpow

/-- Caputo derivative of order $\alpha \in (0, 1)$ of the one-parameter Mittag-Leffler
eigenfunction $s \mapsto E_\alpha(w s^\alpha)$:
${}^C D_{0+}^\alpha E_\alpha(w s^\alpha)\big|_{s=t} = w E_\alpha(w t^\alpha)$. -/
theorem caputoDeriv_mittagLefflerOne_rpow {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (w : ℂ)
    (ht : 0 < t) :
    caputoDeriv α 0 (fun s : ℝ ↦ mittagLefflerOne (α : ℂ) (w * ((s ^ α : ℝ) : ℂ))) t =
      w * mittagLefflerOne (α : ℂ) (w * ((t ^ α : ℝ) : ℂ)) := by
  rw [caputoDeriv_def]
  have hderiv : EqOn (deriv fun s : ℝ ↦ mittagLefflerOne (α : ℂ) (w * ((s ^ α : ℝ) : ℂ)))
      (fun s : ℝ ↦ w * (((s ^ (α - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (α : ℂ) (w * ((s ^ α : ℝ) : ℂ)))) (Ioo 0 t) :=
    fun s hs ↦ by rw [(hasDerivAt_mittagLefflerOne_mul_rpow hα0 w hs.1).deriv]; ring
  rw [riemannLiouvilleIntegral_congr hderiv, riemannLiouvilleIntegral_const_mul,
    riemannLiouvilleIntegral_rpow_mul_mittagLeffler w (by linarith) hα0 hα0 ht]
  simp only [add_sub_cancel, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul,
    mittagLefflerOne_def]

/-- Caputo derivative of order $2\alpha \in (1, 2)$ of a cancelling linear combination
$c_1 E_\alpha(w_1 s^\alpha) + c_2 E_\alpha(w_2 s^\alpha)$ with $c_1 w_1 + c_2 w_2 = 0$:
${}^C D_{0+}^{2\alpha}\bigl(c_1 E_\alpha(w_1 s^\alpha) + c_2 E_\alpha(w_2 s^\alpha)\bigr)\big|_{s=t}
= c_1 w_1^2 E_\alpha(w_1 t^\alpha) + c_2 w_2^2 E_\alpha(w_2 t^\alpha)$. -/
theorem caputoDerivOrder_two_linearComb_mittagLefflerOne {α t : ℝ} (hα_lo : 1 / 2 < α)
    (hα_hi : α < 1) (c₁ c₂ w₁ w₂ : ℂ) (hcancel : c₁ * w₁ + c₂ * w₂ = 0) (ht : 0 < t) :
    caputoDerivOrder 2 (2 * α) 0
      (fun s : ℝ ↦ c₁ * mittagLefflerOne (α : ℂ) (w₁ * ((s ^ α : ℝ) : ℂ)) +
        c₂ * mittagLefflerOne (α : ℂ) (w₂ * ((s ^ α : ℝ) : ℂ))) t =
      c₁ * w₁ ^ 2 * mittagLefflerOne (α : ℂ) (w₁ * ((t ^ α : ℝ) : ℂ)) +
        c₂ * w₂ ^ 2 * mittagLefflerOne (α : ℂ) (w₂ * ((t ^ α : ℝ) : ℂ)) := by
  have hα0 : 0 < α := by linarith
  let f : ℝ → ℂ := fun s ↦
    c₁ * mittagLefflerOne (α : ℂ) (w₁ * ((s ^ α : ℝ) : ℂ)) +
      c₂ * mittagLefflerOne (α : ℂ) (w₂ * ((s ^ α : ℝ) : ℂ))
  have hf_d2 : ∀ s : ℝ, 0 < s → iteratedDeriv 2 f s =
      c₁ * w₁ ^ 2 * (((s ^ (2 * α - 2) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w₁ * ((s ^ α : ℝ) : ℂ))) +
      c₂ * w₂ ^ 2 * (((s ^ (2 * α - 2) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w₂ * ((s ^ α : ℝ) : ℂ))) := fun s hs ↦ by
    have hev : deriv f =ᶠ[𝓝 s] fun u : ℝ ↦
        c₁ * w₁ * (((u ^ (α - 1) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (α : ℂ) (w₁ * ((u ^ α : ℝ) : ℂ))) +
        c₂ * w₂ * (((u ^ (α - 1) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (α : ℂ) (w₂ * ((u ^ α : ℝ) : ℂ))) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      have hd1 := (((hasDerivAt_mittagLefflerOne_mul_rpow hα0 w₁ hu).const_mul c₁).add
        ((hasDerivAt_mittagLefflerOne_mul_rpow hα0 w₂ hu).const_mul c₂)).deriv
      change deriv f u = _ at hd1; rw [hd1]; ring
    have hd2_1 := (hasDerivAt_rpow_mul_prabhakar hα0 α 1 w₁ hs).const_mul (c₁ * w₁)
    have hd2_2 := (hasDerivAt_rpow_mul_prabhakar hα0 α 1 w₂ hs).const_mul (c₂ * w₂)
    simp only [Complex.ofReal_one, prabhakar_one_gamma] at hd2_1 hd2_2
    rw [iteratedDeriv_succ, iteratedDeriv_one, ((hd2_1.add hd2_2).congr_of_eventuallyEq hev).deriv]
    have hE : ∀ w : ℂ, mittagLeffler (α : ℂ) ((α - 1 : ℝ) : ℂ) (w * ((s ^ α : ℝ) : ℂ)) =
        (Complex.Gamma ((α - 1 : ℝ) : ℂ))⁻¹ + w * ((s ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w * ((s ^ α : ℝ) : ℂ)) := fun w ↦ by
      have hsh := mul_mittagLeffler_add_left (α := (α : ℂ)) (by simpa using hα0)
        ((α - 1 : ℝ) : ℂ) (w * ((s ^ α : ℝ) : ℂ))
      rw [show (α : ℂ) + ((α - 1 : ℝ) : ℂ) = ((2 * α - 1 : ℝ) : ℂ) by push_cast; ring] at hsh
      linear_combination -hsh
    have hpow : ((s ^ (α - 2) : ℝ) : ℂ) * ((s ^ α : ℝ) : ℂ) = ((s ^ (2 * α - 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hs]; congr 2; ring
    rw [hE w₁, hE w₂]
    linear_combination ((s ^ (α - 2) : ℝ) : ℂ) * (Complex.Gamma ((α - 1 : ℝ) : ℂ))⁻¹ * hcancel +
      c₁ * w₁ ^ 2 * mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w₁ * ((s ^ α : ℝ) : ℂ)) * hpow +
      c₂ * w₂ ^ 2 * mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w₂ * ((s ^ α : ℝ) : ℂ)) * hpow
  rw [caputoDerivOrder_def, riemannLiouvilleIntegral_congr (fun s hs ↦ hf_d2 s hs.1),
    show ((2 : ℕ) : ℝ) - 2 * α = 2 - 2 * α by norm_num]
  have hν : 0 < 2 - 2 * α := by linarith
  have hβ : 0 < 2 * α - 1 := by linarith
  have hmul_int : ∀ (a w : ℂ), RiemannLiouvilleIntegrable (2 - 2 * α) 0
      (fun s : ℝ ↦ a * (((s ^ (2 * α - 2) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w * ((s ^ α : ℝ) : ℂ)))) t := fun a w ↦ by
    rw [riemannLiouvilleIntegrable_iff]
    have hcont : ContinuousOn
        (fun s : ℝ ↦ mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w * ((s ^ α : ℝ) : ℂ)))
        (Icc 0 t) :=
      (differentiable_mittagLeffler (α := (α : ℂ)) (by simpa using hα0) _).continuous
        |>.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le)))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hbase : IntegrableOn (fun s : ℝ ↦ (t - s) ^ ((2 - 2 * α) - 1) / Real.Gamma (2 - 2 * α) *
        (s - 0) ^ (2 * α - 2)) (Ioo 0 t) := by
      simpa only [smul_eq_mul] using riemannLiouvilleIntegrable_iff.mp
        (riemannLiouvilleIntegrable_sub_rpow hν (β := 2 * α - 2) (by linarith) 0 t)
    refine (hbase.const_mul (‖a‖ * max M 0)).mono'
      (((ContinuousOn.div_const ((continuousOn_const.sub continuousOn_id).rpow_const
        fun s (hs : s ∈ Ioo 0 t) ↦ Or.inl (sub_pos.mpr hs.2).ne') _).smul
        (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const continuousOn_id fun s (hs : s ∈ Ioo 0 t) ↦
            Or.inl hs.1.ne')).mul (hcont.mono Ioo_subset_Icc_self)))).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hGpos : 0 < Real.Gamma (2 - 2 * α) := Real.Gamma_pos_of_pos hν
    have h1 : 0 ≤ (t - s) ^ (2 - 2 * α - 1) / Real.Gamma (2 - 2 * α) :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hGpos.le
    have h2 : 0 ≤ s ^ (2 * α - 2) := Real.rpow_nonneg hs.1.le _
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1,
      Real.norm_of_nonneg h2, sub_zero]
    have h3 : ‖mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w * ((s ^ α : ℝ) : ℂ))‖ ≤
        max M 0 := le_trans (hM s (Ioo_subset_Icc_self hs)) (le_max_left M 0)
    calc (t - s) ^ (2 - 2 * α - 1) / Real.Gamma (2 - 2 * α) * (‖a‖ * (s ^ (2 * α - 2) *
          ‖mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w * ((s ^ α : ℝ) : ℂ))‖))
        ≤ (t - s) ^ (2 - 2 * α - 1) / Real.Gamma (2 - 2 * α) *
          (‖a‖ * (s ^ (2 * α - 2) * max M 0)) := by gcongr
      _ = ‖a‖ * max M 0 * ((t - s) ^ (2 - 2 * α - 1) / Real.Gamma (2 - 2 * α) * s ^ (2 * α - 2)) :=
          by ring
  have hpull : ∀ (a w : ℂ), riemannLiouvilleIntegral (2 - 2 * α) 0
      (fun s : ℝ ↦ a * (((s ^ (2 * α - 2) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w * ((s ^ α : ℝ) : ℂ)))) t =
      a * mittagLefflerOne (α : ℂ) (w * ((t ^ α : ℝ) : ℂ)) := fun a w ↦ by
    rw [riemannLiouvilleIntegral_const_mul, show (2 * α - 2 : ℝ) = (2 * α - 1) - 1 by ring,
      riemannLiouvilleIntegral_rpow_mul_mittagLeffler w hν hα0 hβ ht,
      show (2 * α - 1) + (2 - 2 * α) = 1 by ring, sub_self, Real.rpow_zero,
      Complex.ofReal_one, one_mul, mittagLefflerOne_def]
  rw [show riemannLiouvilleIntegral (2 - 2 * α) 0 (fun s : ℝ ↦
      c₁ * w₁ ^ 2 * (((s ^ (2 * α - 2) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w₁ * ((s ^ α : ℝ) : ℂ))) +
      c₂ * w₂ ^ 2 * (((s ^ (2 * α - 2) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (w₂ * ((s ^ α : ℝ) : ℂ)))) t = _ from
    riemannLiouvilleIntegral_add (hmul_int (c₁ * w₁ ^ 2) w₁) (hmul_int (c₂ * w₂ ^ 2) w₂),
    hpull, hpull]

/-- Parameter-shift identity for Prabhakar functions at $\gamma = 2$:
$E_{\alpha, \beta}^2(z) - E_{\alpha, \beta}(z) = z E_{\alpha, \alpha + \beta}^2(z)$ for
$\mathrm{Re}(\alpha) > 0$. -/
theorem prabhakar_two_sub_mittagLeffler {α : ℂ} (hα : 0 < α.re) (β z : ℂ) :
    prabhakar α β 2 z - mittagLeffler α β z = z * prabhakar α (α + β) 2 z := by
  have hs2 := (summable_norm_prabhakar_term hα β 2 z).of_norm
  have hs1 := (summable_norm_mittagLeffler_term hα β z).of_norm
  rw [prabhakar_def, mittagLeffler_def, prabhakar_def, ← hs2.tsum_sub hs1,
    (hs2.sub hs1).tsum_eq_zero_add,
    show (ascPochhammer ℂ 0).eval (2 : ℂ) /
      (((0 : ℕ).factorial : ℂ) * Complex.Gamma (α * (0 : ℕ) + β)) * z ^ 0 -
      z ^ 0 / Complex.Gamma (α * (0 : ℕ) + β) = 0 by simp, zero_add, ← tsum_mul_left]
  congr 1; ext n
  rw [ascPochhammer_eval_two (n + 1), ascPochhammer_eval_two n, Nat.factorial_succ (n + 1),
    Nat.factorial_succ n, Nat.cast_mul, Nat.cast_mul, pow_succ',
    show α * ((n + 1 : ℕ) : ℂ) + β = α * (n : ℂ) + (α + β) by push_cast; ring]
  field_simp [(Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℂ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℂ) ≠ 0)]; push_cast; ring

private lemma deriv_doubleRoot_mittagLeffler {α s : ℝ} (hα0 : 0 < α) (w : ℂ) (hs : 0 < s) :
    deriv (fun u : ℝ ↦ mittagLefflerOne (α : ℂ) (w * ((u ^ α : ℝ) : ℂ)) -
      w / (α : ℂ) * ((u ^ α : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (α : ℂ) (w * ((u ^ α : ℝ) : ℂ))) s =
      -w ^ 2 * (((s ^ (2 * α - 1) : ℝ) : ℂ) *
        prabhakar (α : ℂ) ((2 * α : ℝ) : ℂ) (2 : ℝ) (w * ((s ^ α : ℝ) : ℂ))) := by
  have hev : (fun u : ℝ ↦ mittagLefflerOne (α : ℂ) (w * ((u ^ α : ℝ) : ℂ)) -
      w / (α : ℂ) * ((u ^ α : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (α : ℂ) (w * ((u ^ α : ℝ) : ℂ))) =ᶠ[𝓝 s] fun u : ℝ ↦
      mittagLefflerOne (α : ℂ) (w * ((u ^ α : ℝ) : ℂ)) -
        w * (((u ^ ((α + 1) - 1) : ℝ) : ℂ) *
          prabhakar (α : ℂ) ((α + 1 : ℝ) : ℂ) (2 : ℝ) (w * ((u ^ α : ℝ) : ℂ))) := by
    filter_upwards [Ioi_mem_nhds hs] with u _
    have hp := mul_prabhakar_two_add_one (α := (α : ℂ)) (by simpa using hα0) (w * ((u ^ α : ℝ) : ℂ))
    simp only [add_sub_cancel_right, Complex.ofReal_ofNat]
    rw [show ((α + 1 : ℝ) : ℂ) = (α : ℂ) + 1 by push_cast; ring, ← hp]
    field_simp [Complex.ofReal_ne_zero.mpr hα0.ne']
  rw [(((hasDerivAt_mittagLefflerOne_mul_rpow hα0 w hs).sub
    ((hasDerivAt_rpow_mul_prabhakar hα0 (α + 1) 2 w hs).const_mul w)).congr_of_eventuallyEq
      hev).deriv]
  simp only [Complex.ofReal_ofNat, add_sub_cancel_right]; rw [show (α + 1 : ℝ) - 2 = α - 1 by ring]
  have hdiff := prabhakar_two_sub_mittagLeffler (α := (α : ℂ)) (by simpa using hα0) (α : ℂ)
    (w * ((s ^ α : ℝ) : ℂ))
  rw [show (α : ℂ) + (α : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; ring] at hdiff
  have hpow : ((s ^ (α - 1) : ℝ) : ℂ) * ((s ^ α : ℝ) : ℂ) = ((s ^ (2 * α - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hs]; congr 2; ring
  linear_combination -w * ((s ^ (α - 1) : ℝ) : ℂ) * hdiff -
    w ^ 2 * prabhakar (α : ℂ) ((2 * α : ℝ) : ℂ) 2 (w * ((s ^ α : ℝ) : ℂ)) * hpow

/-- Caputo derivative of order $\alpha \in (0, 1)$ of the double-root Mittag-Leffler solution
$g(s) = E_\alpha(w s^\alpha) - \frac{w}{\alpha} s^\alpha E_{\alpha, \alpha}(w s^\alpha)$:
${}^C D_{0+}^\alpha g(t) = -\frac{w^2}{\alpha} t^\alpha E_{\alpha, \alpha}(w t^\alpha)$. -/
theorem caputoDeriv_doubleRoot_mittagLeffler {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (w : ℂ)
    (ht : 0 < t) :
    caputoDeriv α 0 (fun s : ℝ ↦ mittagLefflerOne (α : ℂ) (w * ((s ^ α : ℝ) : ℂ)) -
        w / (α : ℂ) * ((s ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (α : ℂ) (w * ((s ^ α : ℝ) : ℂ))) t =
      -(w ^ 2 / (α : ℂ)) * ((t ^ α : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (α : ℂ) (w * ((t ^ α : ℝ) : ℂ)) := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_congr
      (fun s hs ↦ deriv_doubleRoot_mittagLeffler hα0 w hs.1), riemannLiouvilleIntegral_const_mul,
    riemannLiouvilleIntegral_rpow_mul_prabhakar 2 w (by linarith) hα0 (by linarith) ht]
  simp only [Complex.ofReal_ofNat]
  rw [show 2 * α + (1 - α) - 1 = α by ring,
    show ((2 * α + (1 - α) : ℝ) : ℂ) = (α : ℂ) + 1 by push_cast; ring,
    ← mul_prabhakar_two_add_one (α := (α : ℂ)) (by simpa using hα0) (w * ((t ^ α : ℝ) : ℂ))]
  field_simp [Complex.ofReal_ne_zero.mpr hα0.ne']

/-- Caputo derivative of order $2\alpha \in (1, 2)$ of the double-root Mittag-Leffler solution
$g(s) = E_\alpha(w s^\alpha) - \frac{w}{\alpha} s^\alpha E_{\alpha, \alpha}(w s^\alpha)$:
${}^C D_{0+}^{2\alpha} g(t) = -w^2 E_\alpha(w t^\alpha) - \frac{w^3}{\alpha} t^\alpha
E_{\alpha, \alpha}(w t^\alpha)$. -/
theorem caputoDerivOrder_two_doubleRoot_mittagLeffler {α t : ℝ} (hα_lo : 1 / 2 < α)
    (hα_hi : α < 1) (w : ℂ) (ht : 0 < t) :
    caputoDerivOrder 2 (2 * α) 0 (fun s : ℝ ↦ mittagLefflerOne (α : ℂ) (w * ((s ^ α : ℝ) : ℂ)) -
        w / (α : ℂ) * ((s ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (α : ℂ) (w * ((s ^ α : ℝ) : ℂ))) t =
      -w ^ 2 * mittagLefflerOne (α : ℂ) (w * ((t ^ α : ℝ) : ℂ)) -
        w ^ 3 / (α : ℂ) * ((t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (α : ℂ) (w * ((t ^ α : ℝ) : ℂ)) := by
  have hα0 : 0 < α := by linarith
  have hg_d2 : ∀ s : ℝ, 0 < s → iteratedDeriv 2 (fun u : ℝ ↦
      mittagLefflerOne (α : ℂ) (w * ((u ^ α : ℝ) : ℂ)) -
        w / (α : ℂ) * ((u ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (α : ℂ) (w * ((u ^ α : ℝ) : ℂ))) s =
      -w ^ 2 * (((s ^ ((2 * α - 1) - 1) : ℝ) : ℂ) *
        prabhakar (α : ℂ) ((2 * α - 1 : ℝ) : ℂ) (2 : ℝ) (w * ((s ^ α : ℝ) : ℂ))) := fun s hs ↦ by
    have hev : deriv (fun u : ℝ ↦ mittagLefflerOne (α : ℂ) (w * ((u ^ α : ℝ) : ℂ)) -
        w / (α : ℂ) * ((u ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (α : ℂ) (w * ((u ^ α : ℝ) : ℂ))) =ᶠ[𝓝 s] fun u : ℝ ↦
        -w ^ 2 * (((u ^ (2 * α - 1) : ℝ) : ℂ) *
          prabhakar (α : ℂ) ((2 * α : ℝ) : ℂ) (2 : ℝ) (w * ((u ^ α : ℝ) : ℂ))) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu using deriv_doubleRoot_mittagLeffler hα0 w hu
    rw [iteratedDeriv_succ, iteratedDeriv_one, (((hasDerivAt_rpow_mul_prabhakar hα0 (2 * α) 2 w
      hs).const_mul (-w ^ 2)).congr_of_eventuallyEq hev).deriv,
      show (2 * α - 1 : ℝ) - 1 = 2 * α - 2 by ring]
  rw [caputoDerivOrder_def, riemannLiouvilleIntegral_congr (fun s hs ↦ hg_d2 s hs.1),
    show ((2 : ℕ) : ℝ) - 2 * α = 2 - 2 * α by norm_num, riemannLiouvilleIntegral_const_mul,
    riemannLiouvilleIntegral_rpow_mul_prabhakar 2 w (by linarith) hα0 (by linarith) ht]
  simp only [Complex.ofReal_ofNat]
  rw [show (2 * α - 1) + (2 - 2 * α) - 1 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul,
    show (((2 * α - 1) + (2 - 2 * α) : ℝ) : ℂ) = 1 by push_cast; ring,
    show prabhakar (α : ℂ) 1 2 (w * ((t ^ α : ℝ) : ℂ)) =
        mittagLefflerOne (α : ℂ) (w * ((t ^ α : ℝ) : ℂ)) + w / (α : ℂ) * ((t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (α : ℂ) (w * ((t ^ α : ℝ) : ℂ)) by
      have hdiff := prabhakar_two_sub_mittagLeffler (α := (α : ℂ)) (by simpa using hα0) 1
        (w * ((t ^ α : ℝ) : ℂ))
      rw [mittagLefflerOne_def, ← mul_prabhakar_two_add_one (α := (α : ℂ)) (by simpa using hα0)
        (w * ((t ^ α : ℝ) : ℂ)), show prabhakar (α : ℂ) 1 2 (w * ((t ^ α : ℝ) : ℂ)) =
          mittagLeffler (α : ℂ) 1 (w * ((t ^ α : ℝ) : ℂ)) + w * ((t ^ α : ℝ) : ℂ) *
            prabhakar (α : ℂ) ((α : ℂ) + 1) 2 (w * ((t ^ α : ℝ) : ℂ)) by linear_combination hdiff]
      field_simp [Complex.ofReal_ne_zero.mpr hα0.ne']]; ring

/-- Fractional differential equation for the double-root Mittag-Leffler solution
$g(s) = E_\alpha(w s^\alpha) - \frac{w}{\alpha} s^\alpha E_{\alpha, \alpha}(w s^\alpha)$:
for $1 / 2 < \alpha < 1$, $w \in \mathbb{C}$, and $t > 0$,
${}^C D_{0+}^{2\alpha} g(t) - 2w\,{}^C D_{0+}^\alpha g(t) + w^2 g(t) = 0$. -/
theorem doubleRoot_mittagLeffler_ode {α t : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (w : ℂ)
    (ht : 0 < t) :
    let g : ℝ → ℂ := fun s ↦ mittagLefflerOne (α : ℂ) (w * ((s ^ α : ℝ) : ℂ)) -
      w / (α : ℂ) * ((s ^ α : ℝ) : ℂ) * mittagLeffler (α : ℂ) (α : ℂ) (w * ((s ^ α : ℝ) : ℂ))
    caputoDerivOrder 2 (2 * α) 0 g t - 2 * w * caputoDeriv α 0 g t + w ^ 2 * g t = 0 := by
  dsimp only; rw [caputoDerivOrder_two_doubleRoot_mittagLeffler hα_lo hα_hi w ht,
    caputoDeriv_doubleRoot_mittagLeffler (by linarith) hα_hi w ht]; ring

/-- Classical ($\alpha = 1$) first derivative of a linear combination of complex exponentials
$c_1 \mathrm{e}^{w_1 s} + c_2 \mathrm{e}^{w_2 s}$. -/
theorem deriv_linearComb_exp (c₁ c₂ w₁ w₂ : ℂ) (t : ℝ) :
    deriv (fun s : ℝ ↦ c₁ * Complex.exp (w₁ * (s : ℂ)) + c₂ * Complex.exp (w₂ * (s : ℂ))) t =
      c₁ * w₁ * Complex.exp (w₁ * (t : ℂ)) + c₂ * w₂ * Complex.exp (w₂ * (t : ℂ)) := by
  have hd : ∀ (c w : ℂ), HasDerivAt (fun s : ℝ ↦ c * Complex.exp (w * (s : ℂ)))
      (c * w * Complex.exp (w * (t : ℂ))) t := fun c w ↦
    (((by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w :
      HasDerivAt (fun s : ℝ ↦ w * (s : ℂ)) w t).cexp).const_mul c).congr_deriv (by ring)
  exact ((hd c₁ w₁).add (hd c₂ w₂)).deriv

/-- Classical ($\alpha = 1$) second derivative of a linear combination of complex exponentials
$c_1 \mathrm{e}^{w_1 s} + c_2 \mathrm{e}^{w_2 s}$. -/
theorem iteratedDeriv_two_linearComb_exp (c₁ c₂ w₁ w₂ : ℂ) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ c₁ * Complex.exp (w₁ * (s : ℂ)) +
        c₂ * Complex.exp (w₂ * (s : ℂ))) t =
      c₁ * w₁ ^ 2 * Complex.exp (w₁ * (t : ℂ)) + c₂ * w₂ ^ 2 * Complex.exp (w₂ * (t : ℂ)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show (deriv fun s : ℝ ↦ c₁ * Complex.exp (w₁ * (s : ℂ)) + c₂ * Complex.exp (w₂ * (s : ℂ))) =
      fun s : ℝ ↦ (c₁ * w₁) * Complex.exp (w₁ * (s : ℂ)) +
        (c₂ * w₂) * Complex.exp (w₂ * (s : ℂ)) from funext (deriv_linearComb_exp c₁ c₂ w₁ w₂),
    deriv_linearComb_exp]; ring

/-- Classical ($\alpha = 1$) first derivative of the double-root exponential solution
$g(s) = (1 - w s)\mathrm{e}^{w s}$: $g'(t) = -w^2 t \mathrm{e}^{w t}$. -/
theorem deriv_doubleRoot_exp (w : ℂ) (t : ℝ) :
    deriv (fun s : ℝ ↦ Complex.exp (w * (s : ℂ)) - w * (s : ℂ) * Complex.exp (w * (s : ℂ))) t =
      -w ^ 2 * (t : ℂ) * Complex.exp (w * (t : ℂ)) := by
  have hin : HasDerivAt (fun s : ℝ ↦ w * (s : ℂ)) w t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w
  exact ((hin.cexp.sub (hin.mul hin.cexp)).congr_deriv (by ring)).deriv

/-- Classical ($\alpha = 1$) second derivative of the double-root exponential solution
$g(s) = (1 - w s)\mathrm{e}^{w s}$: $g''(t) = -w^2 \mathrm{e}^{w t} - w^3 t \mathrm{e}^{w t}$. -/
theorem iteratedDeriv_two_doubleRoot_exp (w : ℂ) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Complex.exp (w * (s : ℂ)) -
        w * (s : ℂ) * Complex.exp (w * (s : ℂ))) t =
      -w ^ 2 * Complex.exp (w * (t : ℂ)) - w ^ 3 * (t : ℂ) * Complex.exp (w * (t : ℂ)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show (deriv fun s : ℝ ↦ Complex.exp (w * (s : ℂ)) - w * (s : ℂ) * Complex.exp (w * (s : ℂ))) =
      fun s : ℝ ↦ (-w ^ 2 * (s : ℂ)) * Complex.exp (w * (s : ℂ)) from
        funext (deriv_doubleRoot_exp w)]
  exact (((by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-w ^ 2) :
      HasDerivAt (fun s : ℝ ↦ -w ^ 2 * (s : ℂ)) (-w ^ 2) t).mul
    (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w :
      HasDerivAt (fun s : ℝ ↦ w * (s : ℂ)) w t).cexp).congr_deriv (by ring)).deriv

/-- Classical ($\alpha = 1$) second-order ODE for the double-root exponential solution
$g(s) = (1 - w s)\mathrm{e}^{w s}$: $g''(t) - 2 w g'(t) + w^2 g(t) = 0$. -/
theorem doubleRoot_exp_ode (w : ℂ) (t : ℝ) :
    let g : ℝ → ℂ := fun s ↦ Complex.exp (w * (s : ℂ)) - w * (s : ℂ) * Complex.exp (w * (s : ℂ))
    iteratedDeriv 2 g t - 2 * w * deriv g t + w ^ 2 * g t = 0 := by
  dsimp only; rw [iteratedDeriv_two_doubleRoot_exp w t, deriv_doubleRoot_exp w t]; ring

/-! ### Uniform Left Half-Plane Bounds for $E_{1, \beta}(w)$ -/

private lemma mittagLeffler_one_eq_exp_mul_integral {b : ℝ} (hb : 1 < b) (w : ℂ) :
    mittagLeffler 1 (b : ℂ) w = (Complex.Gamma ((b - 1 : ℝ) : ℂ))⁻¹ * Complex.exp w *
        ∫ s in Ioo (0 : ℝ) 1, ((s ^ (b - 2) : ℝ) : ℂ) * Complex.exp (-w * (s : ℂ)) := by
  have hrl := riemannLiouvilleIntegral_rpow_mul_mittagLeffler (ν := b - 1) (α := 1) (β := 1)
    (x := 1) w (by linarith) zero_lt_one zero_lt_one zero_lt_one
  simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul, Real.one_rpow, Real.rpow_one,
    mul_one, show (1 : ℝ) + (b - 1) = b by ring, mittagLeffler_one_one] at hrl
  rw [← hrl, riemannLiouvilleIntegral_def, show (∫ t in Ioo (0 : ℝ) 1,
      ((1 - t) ^ (b - 1 - 1) / Real.Gamma (b - 1)) • Complex.exp (w * (t : ℂ))) =
      (Complex.Gamma ((b - 1 : ℝ) : ℂ))⁻¹ *
        ∫ t in Ioo (0 : ℝ) 1, (((1 - t) ^ (b - 2) : ℝ) : ℂ) * Complex.exp (w * (t : ℂ)) by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [Complex.real_smul, Complex.ofReal_div, Complex.Gamma_ofReal,
        show b - 1 - 1 = b - 2 by ring]; ring, mul_assoc]
  congr 1
  rw [← integral_const_mul, show (∫ t in Ioo (0 : ℝ) 1,
        (((1 - t) ^ (b - 2) : ℝ) : ℂ) * Complex.exp (w * (t : ℂ))) =
      ∫ s in Ioo (0 : ℝ) 1, ((s ^ (b - 2) : ℝ) : ℂ) * Complex.exp (w * ((1 - s : ℝ) : ℂ)) by
      simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      simpa [sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
        (f := fun s : ℝ ↦ ((s ^ (b - 2) : ℝ) : ℂ) * Complex.exp (w * ((1 - s : ℝ) : ℂ)))
        (a := (0 : ℝ)) (b := 1) 1]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma norm_exp_neg_mul_rect {w : ℂ} {x y ε : ℝ} :
    ‖Complex.exp (-w * ((x : ℂ) + (ε * y : ℝ) * I))‖ =
      Real.exp (-w.re * x) * Real.exp ((ε * w.im) * y) := by
  rw [Complex.norm_exp, ← Real.exp_add]; congr 1
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma norm_cpow_rect_le {x y a : ℝ} (ha : a ≤ 0) {m : ℝ} (hm : 0 < m)
    (hle : m ≤ ‖(x : ℂ) + (y : ℝ) * I‖) : ‖((x : ℂ) + (y : ℝ) * I) ^ (a : ℂ)‖ ≤ m ^ a := by
  rw [Complex.norm_cpow_of_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le hm hle)), Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  exact Real.rpow_le_rpow_of_nonpos hm hle ha

private lemma norm_ray_shifted_le {a ε y : ℝ} {w : ℂ} (ha : a ≤ 0) :
    ‖((1 : ℂ) + (ε * y : ℝ) * I) ^ (a : ℂ) * Complex.exp (-w * ((ε * y : ℝ) * I))‖ ≤
      Real.exp ((ε * w.im) * y) := by
  have h1 : 1 ≤ ‖((1 : ℝ) : ℂ) + (ε * y : ℝ) * I‖ := by
    simpa using Complex.abs_re_le_norm (((1 : ℝ) : ℂ) + (ε * y : ℝ) * I)
  have hcp := norm_cpow_rect_le (x := 1) (y := ε * y) ha zero_lt_one h1
  have hex := norm_exp_neg_mul_rect (w := w) (x := 0) (y := y) (ε := ε)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_add, mul_zero, Real.exp_zero, one_mul,
    Real.one_rpow] at hcp hex
  rw [norm_mul, hex]; exact mul_le_of_le_one_left (Real.exp_pos _).le hcp

private lemma integrableOn_ray_shifted {a ε : ℝ} {w : ℂ} (ha : a < 0) (hw : ε * w.im < 0) :
    IntegrableOn (fun y : ℝ ↦
      ((1 : ℂ) + (ε * y : ℝ) * I) ^ (a : ℂ) * Complex.exp (-w * ((ε * y : ℝ) * I))) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi hw 0).mono'
    (((ContinuousOn.cpow_const (Continuous.continuousOn (by fun_prop))
      fun _ _ ↦ Or.inl (by simp)).mul (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable
      measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _ using norm_ray_shifted_le ha.le)

private lemma integral_Ioo_rpow_exp_eq_vertical_rays {b ε : ℝ} {w : ℂ} (hb1 : 1 < b) (hb2 : b < 2)
    (hε : ε = 1 ∨ ε = -1) (hw_re : w.re ≤ 0) (hw : ε * w.im < 0) :
    (∫ s in Ioo (0 : ℝ) 1, ((s ^ (b - 2) : ℝ) : ℂ) * Complex.exp (-w * (s : ℂ))) =
      ((ε : ℂ) * I) * (∫ y in Ioi (0 : ℝ),
        ((ε * y : ℝ) * I) ^ ((b - 2 : ℝ) : ℂ) * Complex.exp (-w * ((ε * y : ℝ) * I))) -
      ((ε : ℂ) * I) * (∫ y in Ioi (0 : ℝ),
        ((1 : ℂ) + (ε * y : ℝ) * I) ^ ((b - 2 : ℝ) : ℂ) *
          Complex.exp (-w * ((1 : ℂ) + (ε * y : ℝ) * I))) := by
  let f : ℂ → ℂ := fun z ↦ z ^ ((b - 2 : ℝ) : ℂ) * Complex.exp (-w * z)
  have hf_le : ∀ {x y m : ℝ}, 0 < m → m ≤ ‖(x : ℂ) + (ε * y : ℝ) * I‖ →
      ‖f ((x : ℂ) + (ε * y : ℝ) * I)‖ ≤
        m ^ (b - 2) * Real.exp (-w.re * x) * Real.exp ((ε * w.im) * y) := fun {x y m} hm hle ↦ by
    dsimp only [f]; rw [norm_mul, norm_exp_neg_mul_rect, mul_assoc (m ^ (b - 2))]
    exact mul_le_mul_of_nonneg_right (norm_cpow_rect_le (by linarith : b - 2 ≤ 0) hm hle)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hrect_δ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (∫ s in δ..1, f (s : ℂ)) =
      ((ε : ℂ) * I) * (∫ y in Ioi (0 : ℝ), f ((δ : ℂ) + (ε * y : ℝ) * I)) -
      ((ε : ℂ) * I) * (∫ y in Ioi (0 : ℝ), f ((1 : ℂ) + (ε * y : ℝ) * I)) := fun δ hδ hδ1 ↦ by
    have h_int_ray : ∀ x : ℝ, 0 < x → IntegrableOn (fun y : ℝ ↦ f ((x : ℂ) + (ε * y : ℝ) * I))
        (Ioi 0) := fun x hx ↦
      ((integrableOn_exp_mul_Ioi hw 0).const_mul (x ^ (b - 2) * Real.exp (-w.re * x))).mono'
        (((ContinuousOn.cpow_const (Continuous.continuousOn (by fun_prop))
          fun _ _ ↦ Or.inl (by simpa using hx)).mul
          (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioi)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _ using
          hf_le hx (by simpa [abs_of_pos hx] using
            Complex.abs_re_le_norm ((x : ℂ) + (ε * y : ℝ) * I)))
    have hrect_R : ∀ R : ℝ, 0 < R → (∫ s in δ..1, f (s : ℂ)) =
        (∫ s in δ..1, f ((s : ℂ) + (ε * R : ℝ) * I)) +
        ((ε : ℂ) * I) * (∫ y in (0 : ℝ)..R, f ((δ : ℂ) + (ε * y : ℝ) * I)) -
        ((ε : ℂ) * I) * (∫ y in (0 : ℝ)..R, f ((1 : ℂ) + (ε * y : ℝ) * I)) := fun R _ ↦ by
      have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (δ : ℂ)
        ((1 : ℂ) + (ε * R : ℝ) * I) fun z hz ↦ by
          have hz1 : z.re ∈ Icc δ 1 := by simpa [uIcc_of_le hδ1] using hz.1
          exact ((differentiableAt_id.cpow_const (Or.inl (lt_of_lt_of_le hδ hz1.1))).mul
            (by fun_prop)).differentiableWithinAt
      simp only [Complex.ofReal_re, Complex.ofReal_im, add_zero, Complex.add_re, Complex.one_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, sub_zero, Complex.add_im,
        Complex.one_im, Complex.mul_im, mul_one, zero_add, Complex.ofReal_zero, zero_mul,
        Complex.ofReal_one, smul_eq_mul] at hC
      have hchg : ∀ x : ℝ, (∫ y in (0 : ℝ)..(ε * R), f ((x : ℂ) + (y : ℂ) * I)) =
          (ε : ℂ) * ∫ y in (0 : ℝ)..R, f ((x : ℂ) + (ε * y : ℝ) * I) := fun x ↦ by
        have hc := intervalIntegral.integral_comp_mul_left
          (f := fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) (a := (0 : ℝ)) (b := R)
          (c := ε) (by rcases hε with rfl | rfl <;> norm_num)
        simp only [mul_zero, Complex.real_smul, Complex.ofReal_inv] at hc
        rw [hc]; rcases hε with rfl | rfl <;> simp
      have hchg1 := hchg 1; simp only [Complex.ofReal_one] at hchg1
      rw [hchg1, hchg δ] at hC; linear_combination hC
    have htop_lim : Tendsto (fun R : ℝ ↦ ∫ s in δ..1, f ((s : ℂ) + (ε * R : ℝ) * I))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R : ℝ ↦
        (δ ^ (b - 2) * Real.exp (-w.re)) * Real.exp ((ε * w.im) * R) * (1 - δ)) ?_
        (by simpa using (((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hw))
          |>.const_mul (δ ^ (b - 2) * Real.exp (-w.re))).mul_const (1 - δ)))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans
        (by rw [abs_of_nonneg (sub_nonneg.mpr hδ1)])
      rw [uIoc_of_le hδ1] at hs
      have hδle : δ ≤ ‖(s : ℂ) + (ε * R : ℝ) * I‖ := le_trans hs.1.le (by
        simpa [abs_of_pos (lt_of_lt_of_le hδ hs.1.le)] using
          Complex.abs_re_le_norm ((s : ℂ) + (ε * R : ℝ) * I))
      have hre_le : Real.exp (-w.re * s) ≤ Real.exp (-w.re) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2])
      exact (hf_le hδ hδle).trans (by gcongr)
    have hrhs := ((htop_lim.add ((intervalIntegral_tendsto_integral_Ioi 0 (h_int_ray δ hδ)
      tendsto_id).const_mul ((ε : ℂ) * I))).sub ((intervalIntegral_tendsto_integral_Ioi 0
        (h_int_ray 1 zero_lt_one) tendsto_id).const_mul ((ε : ℂ) * I)))
    rw [zero_add] at hrhs; exact tendsto_nhds_unique tendsto_const_nhds (hrhs.congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using (hrect_R R hR).symm))
  have h0_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)).congr
      fun n ↦ by simp [Nat.cast_add]
  have hlhs_tendsto : Tendsto (fun n : ℕ ↦ ∫ s in (1 / ((n : ℝ) + 2))..1, f (s : ℂ)) atTop
      (𝓝 (∫ s in Ioo (0 : ℝ) 1, ((s ^ (b - 2) : ℝ) : ℂ) * Complex.exp (-w * (s : ℂ)))) := by
    have hint : IntegrableOn (fun s : ℝ ↦ ((s ^ (b - 2) : ℝ) : ℂ) * Complex.exp (-w * (s : ℂ)))
        (Ioo 0 1) := by
      have hbase : IntegrableOn (fun s : ℝ ↦ s ^ (b - 2)) (Ioo 0 1) :=
        ((intervalIntegral.intervalIntegrable_rpow' (r := b - 2) (a := 0) (b := 1)
          (by linarith)).1).mono_set Ioo_subset_Ioc_self
      refine (hbase.const_mul (Real.exp (-w.re))).mono'
        (((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun s (hs : s ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hs.1.ne')).mul
          (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _),
        Complex.norm_exp, show (-w * (s : ℂ)).re = -w.re * s by simp, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.2]))
        (Real.rpow_nonneg hs.1.le _)
    refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun (n : ℕ) (s : ℝ) ↦ Set.indicator (Ioc (1 / ((n : ℝ) + 2)) 1)
        (fun t ↦ ((t ^ (b - 2) : ℝ) : ℂ) * Complex.exp (-w * (t : ℂ))) s)
      (bound := fun s : ℝ ↦ ‖((s ^ (b - 2) : ℝ) : ℂ) * Complex.exp (-w * (s : ℂ))‖)
      (Eventually.of_forall fun _ ↦ hint.1.indicator measurableSet_Ioc)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      hint.norm ?_).congr fun n ↦ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h0_seq.eventually (gt_mem_nhds hs.1)] with n hn using
        (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hn, hs.2.le⟩)
          (fun t ↦ ((t ^ (b - 2) : ℝ) : ℂ) * Complex.exp (-w * (t : ℂ)))).symm
    · have hδ1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        show Ioc (1 / ((n : ℝ) + 2)) 1 ∩ Ioo (0 : ℝ) 1 = Ioo (1 / ((n : ℝ) + 2)) 1 by
          ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
          exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, ⟨lt_trans (by positivity) h1, h2⟩⟩⟩,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ1]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hδ1] at hs; dsimp only [f]
      rw [Complex.ofReal_cpow (lt_trans (by positivity) hs.1).le]
  have hleft_tendsto : Tendsto (fun n : ℕ ↦
      ∫ y in Ioi (0 : ℝ), f (((1 / ((n : ℝ) + 2) : ℝ) : ℂ) + (ε * y : ℝ) * I)) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ),
        ((ε * y : ℝ) * I) ^ ((b - 2 : ℝ) : ℂ) * Complex.exp (-w * ((ε * y : ℝ) * I)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y : ℝ ↦ Real.exp (-w.re) * (y ^ (b - 2) * Real.exp ((ε * w.im) * y)))
      (Eventually.of_forall fun n ↦ ((ContinuousOn.cpow_const
        (Continuous.continuousOn (by fun_prop)) fun y _ ↦ Or.inl (by
          rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          positivity)).mul
        (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioi)
      (Eventually.of_forall fun n ↦ ?_)
      (((integrableOn_rpow_exp_neg (a := b - 1) (s := -(ε * w.im)) (by linarith)
        (by linarith)).const_mul (Real.exp (-w.re))).congr (Eventually.of_forall fun y ↦ by
        dsimp only; rw [show b - 1 - 1 = b - 2 by ring, neg_mul, neg_neg])) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      set δ : ℝ := 1 / ((n : ℝ) + 2)
      have hyle : y ≤ ‖(δ : ℂ) + (ε * y : ℝ) * I‖ := by
        have h := Complex.abs_im_le_norm ((δ : ℂ) + (ε * y : ℝ) * I)
        rw [show ((δ : ℂ) + (ε * y : ℝ) * I).im = ε * y by simp, abs_mul, abs_of_pos hy] at h
        rcases hε with rfl | rfl <;> simpa using h
      have hre_le : Real.exp (-w.re * δ) ≤ Real.exp (-w.re) :=
        Real.exp_le_exp.mpr (by nlinarith [show δ ≤ 1 by rw [div_le_one (by positivity)]; linarith])
      have hnn : 0 ≤ y ^ (b - 2) := Real.rpow_nonneg hy.le _
      exact (hf_le hy hyle).trans (by
        rw [show Real.exp (-w.re) * (y ^ (b - 2) * Real.exp ((ε * w.im) * y)) =
          y ^ (b - 2) * Real.exp (-w.re) * Real.exp ((ε * w.im) * y) by ring]; gcongr)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hlim_arg : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) + (ε * y : ℝ) * I)
          atTop (𝓝 ((ε * y : ℝ) * I)) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0_seq).add
          tendsto_const_nhds
      have hslit : ((ε * y : ℝ) * I : ℂ) ∈ Complex.slitPlane := by
        right; rw [show ((ε * y : ℝ) * I).im = ε * y by simp]
        rcases hε with rfl | rfl <;> [simpa using hy.ne'; simpa using hy.ne']
      exact ((continuousAt_cpow_const hslit).tendsto.comp hlim_arg).mul
        (Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlim_arg))
  exact tendsto_nhds_unique hlhs_tendsto
    (((hleft_tendsto.const_mul ((ε : ℂ) * I)).sub tendsto_const_nhds).congr fun n ↦
      (hrect_δ (1 / ((n : ℝ) + 2)) (by positivity)
        (by rw [div_le_one (by positivity)]; linarith)).symm)

private lemma mul_ray_shifted_integral_eq {a ε : ℝ} {w : ℂ} (ha : a < 0) (hw : ε * w.im < 0) :
    w * (((ε : ℂ) * I) * ∫ y in Ioi (0 : ℝ),
        ((1 : ℂ) + (ε * y : ℝ) * I) ^ (a : ℂ) * Complex.exp (-w * ((ε * y : ℝ) * I))) =
      1 + (a : ℂ) * (((ε : ℂ) * I) * ∫ y in Ioi (0 : ℝ),
        ((1 : ℂ) + (ε * y : ℝ) * I) ^ ((a - 1 : ℝ) : ℂ) *
          Complex.exp (-w * ((ε * y : ℝ) * I))) := by
  let g : ℝ → ℂ := fun y ↦
    ((1 : ℂ) + (ε * y : ℝ) * I) ^ (a : ℂ) * Complex.exp (-w * ((ε * y : ℝ) * I))
  let g' : ℝ → ℂ := fun y ↦
    ((a : ℂ) * ((ε : ℂ) * I) * ((1 : ℂ) + (ε * y : ℝ) * I) ^ ((a - 1 : ℝ) : ℂ) -
      w * ((ε : ℂ) * I) * ((1 : ℂ) + (ε * y : ℝ) * I) ^ (a : ℂ)) *
      Complex.exp (-w * ((ε * y : ℝ) * I))
  have h_int1 := integrableOn_ray_shifted ha hw
  have h_int2 := integrableOn_ray_shifted (by linarith : a - 1 < 0) hw
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (f := g) (f' := g')
    (fun y _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + (ε * t : ℝ) * I) ((ε : ℂ) * I) y := by
        simpa using (((hasDerivAt_id y).const_mul ε).ofReal_comp.mul_const I).const_add (1 : ℂ)
      have hcp : HasDerivAt (fun t : ℝ ↦ ((1 : ℂ) + (ε * t : ℝ) * I) ^ (a : ℂ))
          ((a : ℂ) * ((1 : ℂ) + (ε * y : ℝ) * I) ^ ((a : ℂ) - 1) * ((ε : ℂ) * I)) y := by
        simpa [Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
          (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp) :
            (1 : ℂ) + (ε * y : ℝ) * I ∈ Complex.slitPlane) (c := (a : ℂ))).hasDerivAt.scomp y hlin
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-w * ((ε * t : ℝ) * I)))
          (Complex.exp (-w * ((ε * y : ℝ) * I)) * (-w * ((ε : ℂ) * I))) y := by
        simpa using ((((hasDerivAt_id y).const_mul ε).ofReal_comp.mul_const I).const_mul (-w)).cexp
      refine (hcp.mul hexp).congr_deriv ?_
      dsimp only [g']; rw [show ((a - 1 : ℝ) : ℂ) = (a : ℂ) - 1 by push_cast; ring]; ring)
    (IntegrableOn.congr_fun ((h_int2.const_mul ((a : ℂ) * ((ε : ℂ) * I))).sub
      (h_int1.const_mul (w * ((ε : ℂ) * I))))
      (fun y _ ↦ by dsimp only [g', Pi.sub_apply]; ring) measurableSet_Ioi)
    (squeeze_zero_norm' (a := fun y : ℝ ↦ Real.exp ((ε * w.im) * y))
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _ using norm_ray_shifted_le ha.le)
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hw)))
  rw [show g 0 = 1 by simp [g], zero_sub, show (∫ y in Ioi (0 : ℝ), g' y) =
      (a : ℂ) * ((ε : ℂ) * I) * (∫ y in Ioi (0 : ℝ), ((1 : ℂ) + (ε * y : ℝ) * I) ^
          ((a - 1 : ℝ) : ℂ) * Complex.exp (-w * ((ε * y : ℝ) * I))) -
      w * ((ε : ℂ) * I) * (∫ y in Ioi (0 : ℝ), ((1 : ℂ) + (ε * y : ℝ) * I) ^ (a : ℂ) *
          Complex.exp (-w * ((ε * y : ℝ) * I))) by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (h_int2.const_mul _) (h_int1.const_mul _)]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp only [g']; ring] at hftc
  linear_combination -hftc

private lemma mittagLeffler_one_sub_nat_eq_vertical_rays {γ ε : ℝ} {w : ℂ} (hγ1 : 1 < γ)
    (hγ2 : γ < 2) (hε : ε = 1 ∨ ε = -1) (hw_re : w.re ≤ 0) (hw : ε * w.im < 0) (m : ℕ) :
    mittagLeffler 1 ((γ - (m : ℝ) : ℝ) : ℂ) w =
      (Complex.Gamma ((γ - 1 : ℝ) : ℂ))⁻¹ * w ^ m * Complex.exp w * (((ε : ℂ) * I) *
        ∫ y in Ioi (0 : ℝ),
          ((ε * y : ℝ) * I) ^ ((γ - 2 : ℝ) : ℂ) * Complex.exp (-w * ((ε * y : ℝ) * I))) -
      (Complex.Gamma ((γ - (m : ℝ) - 1 : ℝ) : ℂ))⁻¹ * (((ε : ℂ) * I) *
        ∫ y in Ioi (0 : ℝ),
          ((1 : ℂ) + (ε * y : ℝ) * I) ^ ((γ - (m : ℝ) - 2 : ℝ) : ℂ) *
            Complex.exp (-w * ((ε * y : ℝ) * I))) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one]
    have hexp_cancel : Complex.exp w * Complex.exp (-w) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [mittagLeffler_one_eq_exp_mul_integral hγ1 w,
      integral_Ioo_rpow_exp_eq_vertical_rays hγ1 hγ2 hε hw_re hw,
      show (∫ y in Ioi (0 : ℝ), ((1 : ℂ) + (ε * y : ℝ) * I) ^ ((γ - 2 : ℝ) : ℂ) *
            Complex.exp (-w * ((1 : ℂ) + (ε * y : ℝ) * I))) =
          Complex.exp (-w) * ∫ y in Ioi (0 : ℝ), ((1 : ℂ) + (ε * y : ℝ) * I) ^ ((γ - 2 : ℝ) : ℂ) *
            Complex.exp (-w * ((ε * y : ℝ) * I)) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
          rw [mul_add, mul_one, Complex.exp_add]; ring]
    linear_combination -(Complex.Gamma ((γ - 1 : ℝ) : ℂ))⁻¹ * (((ε : ℂ) * I) *
      ∫ y in Ioi (0 : ℝ), ((1 : ℂ) + (ε * y : ℝ) * I) ^ ((γ - 2 : ℝ) : ℂ) *
        Complex.exp (-w * ((ε * y : ℝ) * I))) * hexp_cancel
  | succ k ih =>
    have hshift := mul_mittagLeffler_add_left (α := (1 : ℂ)) (by simp)
      ((γ - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) w
    rw [show (1 : ℂ) + ((γ - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) = ((γ - (k : ℝ) : ℝ) : ℂ) by
      push_cast; ring] at hshift
    have hibp := mul_ray_shifted_integral_eq (a := γ - (k : ℝ) - 2) (ε := ε) (w := w)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) hw
    rw [show γ - (k : ℝ) - 2 - 1 = γ - ((k + 1 : ℕ) : ℝ) - 2 by push_cast; ring] at hibp
    have hG_step : (Complex.Gamma ((γ - ((k + 1 : ℕ) : ℝ) - 1 : ℝ) : ℂ))⁻¹ =
        ((γ - (k : ℝ) - 2 : ℝ) : ℂ) * (Complex.Gamma ((γ - (k : ℝ) - 1 : ℝ) : ℂ))⁻¹ := by
      have hG' := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
        ((γ - (k : ℝ) - 2 : ℝ) : ℂ)
      rw [show ((γ - (k : ℝ) - 2 : ℝ) : ℂ) + 1 = ((γ - (k : ℝ) - 1 : ℝ) : ℂ) by
        push_cast; ring] at hG'
      rwa [show ((γ - ((k + 1 : ℕ) : ℝ) - 1 : ℝ) : ℂ) = ((γ - (k : ℝ) - 2 : ℝ) : ℂ) by
        push_cast; ring]
    have hG_eq : (Complex.Gamma ((γ - (k : ℝ) - 1 : ℝ) : ℂ))⁻¹ =
        (Complex.Gamma ((γ - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ := by congr 2; push_cast; ring
    have hE : mittagLeffler 1 ((γ - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) w =
        (Complex.Gamma ((γ - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ +
          w * mittagLeffler 1 ((γ - (k : ℝ) : ℝ) : ℂ) w := by linear_combination -hshift
    rw [hE, ih, pow_succ']
    linear_combination -(Complex.Gamma ((γ - (k : ℝ) - 1 : ℝ) : ℂ))⁻¹ * hibp -
      (((ε : ℂ) * I) * ∫ y in Ioi (0 : ℝ),
        ((1 : ℂ) + (ε * y : ℝ) * I) ^ ((γ - ((k + 1 : ℕ) : ℝ) - 2 : ℝ) : ℂ) *
          Complex.exp (-w * ((ε * y : ℝ) * I))) * hG_step.symm - hG_eq

private lemma norm_mittagLeffler_one_le_of_closedBall {β A₁ A₂ : ℝ} (hA₁ : 0 < A₁) {w : ℂ}
    (hw : ‖w‖ ≤ 1) {M : ℝ} (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖mittagLeffler 1 (β : ℂ) z‖ ≤ M)
    (hA₂ : 2 * max M 0 ≤ A₂) :
    ‖mittagLeffler 1 (β : ℂ) w‖ ≤
      A₁ * (1 + ‖w‖) ^ (1 - β) * Real.exp w.re + A₂ / (1 + ‖w‖) := by
  have h1 : max M 0 ≤ (2 * max M 0) / (1 + ‖w‖) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [le_max_right M 0]
  linarith [le_trans (hM w (by simpa using hw)) (le_max_left M 0),
    div_le_div_of_nonneg_right hA₂ (by positivity : (0 : ℝ) ≤ 1 + ‖w‖),
    show 0 ≤ A₁ * (1 + ‖w‖) ^ (1 - β) * Real.exp w.re by positivity]

private lemma exists_norm_mittagLeffler_one_re_nonpos_of_lt_two_not_int {β : ℝ} (hβ2 : β < 2)
    (hβ_int : ∀ k : ℤ, β ≠ (k : ℝ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ w : ℂ, w.re ≤ 0 →
      ‖mittagLeffler 1 (β : ℂ) w‖ ≤
        C₁ * (1 + ‖w‖) ^ (1 - β) * Real.exp w.re + C₂ / (1 + ‖w‖) := by
  let m : ℕ := Int.toNat (⌈(1 : ℝ) - β⌉)
  let γ : ℝ := β + (m : ℝ)
  have hm_ge : (1 : ℝ) - β ≤ (m : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast (by dsimp only [m]; omega : ⌈(1 : ℝ) - β⌉ ≤ (m : ℤ)))
  have hγ1 : 1 < γ := lt_of_le_of_ne (by dsimp only [γ]; linarith) fun h ↦
    hβ_int (1 - (m : ℤ)) (by push_cast; dsimp only [γ] at h; linarith)
  have hγ2 : γ < 2 := by
    by_cases hle : (1 : ℝ) - β ≤ 0
    · have hm0 : m = 0 := Int.toNat_eq_zero.mpr (Int.ceil_le.mpr (by simpa using hle))
      dsimp only [γ]; rw [hm0, Nat.cast_zero, add_zero]; exact hβ2
    push Not at hle
    have hc : (m : ℝ) = ((⌈(1 : ℝ) - β⌉ : ℤ) : ℝ) := by
      dsimp only [m]; exact_mod_cast Int.toNat_of_nonneg
        (by exact_mod_cast le_trans hle.le (Int.le_ceil _))
    dsimp only [γ]; linarith [Int.ceil_lt_add_one ((1 : ℝ) - β)]
  obtain ⟨Cs, _, hsec⟩ := exists_norm_mittagLeffler_le_div_one_add_norm (α := 1) zero_lt_one
    (β : ℂ) (r := 3 * π / 4) (by linarith [Real.pi_pos])
    (lt_min (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (differentiable_mittagLeffler (α := (1 : ℂ)) (by simp) (β : ℂ)).continuous.continuousOn
  have hγ_pos : 0 < γ - 1 := by linarith
  let A₁ : ℝ := (2 : ℝ) ^ (γ - 1) * 2
  let A₂ : ℝ := max (max Cs (2 * max M 0)) (4 * ‖(Complex.Gamma ((β - 1 : ℝ) : ℂ))⁻¹‖ + 1)
  refine ⟨A₁, by positivity, A₂, by positivity, fun w hw_re ↦ ?_⟩
  by_cases harg : 3 * π / 4 ≤ |w.arg|
  · have hCs : Cs / (1 + ‖w‖) ≤ A₂ / (1 + ‖w‖) :=
      div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)
    linarith [show ‖mittagLeffler 1 (β : ℂ) w‖ ≤ Cs / (1 + ‖w‖) by simpa using hsec w harg,
      show 0 ≤ A₁ * (1 + ‖w‖) ^ (1 - β) * Real.exp w.re by positivity]
  push Not at harg
  by_cases hw_sm : ‖w‖ ≤ 1
  · exact norm_mittagLeffler_one_le_of_closedBall (by positivity) hw_sm hM
      (le_trans (le_max_right _ _) (le_max_left _ _))
  push Not at hw_sm
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw_sm; linarith
  have him_ge : ‖w‖ / 2 ≤ |w.im| := by
    have hcos : -Real.sqrt 2 / 2 ≤ Real.cos w.arg := by
      have h1 := Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ harg.le
      rw [Real.cos_abs, show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four] at h1; linarith
    rw [Complex.cos_arg hw0, le_div_iff₀ (norm_pos_iff.mpr hw0)] at hcos
    have h3 := pow_le_pow_left₀ (neg_nonneg.mpr hw_re)
      (by linarith : -w.re ≤ Real.sqrt 2 / 2 * ‖w‖) 2
    have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have : (‖w‖ / 2) ^ 2 ≤ |w.im| ^ 2 := by
      rw [sq_abs]; nlinarith [h3, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [sq_nonneg (|w.im| - ‖w‖ / 2), abs_nonneg w.im, norm_nonneg w]
  have him_pos : 0 < |w.im| := by linarith
  let ε : ℝ := if 0 < w.im then -1 else 1
  have hε : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
  have hε_abs : |ε| = 1 := by rcases hε with h | h <;> simp [h]
  have hε_im : ε * w.im = -|w.im| := by
    dsimp only [ε]; split_ifs with h
    · rw [neg_one_mul, abs_of_pos h]
    · push Not at h; rw [one_mul, abs_of_nonpos h, neg_neg]
  have hw_neg : ε * w.im < 0 := by linarith
  have hrep := mittagLeffler_one_sub_nat_eq_vertical_rays hγ1 hγ2 hε hw_re hw_neg m
  rw [show γ - (m : ℝ) = β by dsimp only [γ]; ring] at hrep; rw [hrep]
  have hεI : ‖(ε : ℂ) * I‖ = 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hε_abs]
  have hI1_le : ‖∫ y in Ioi (0 : ℝ), ((ε * y : ℝ) * I) ^ ((γ - 2 : ℝ) : ℂ) *
      Complex.exp (-w * ((ε * y : ℝ) * I))‖ ≤ Real.Gamma (γ - 1) * |w.im| ^ (1 - γ) := by
    have hdom : IntegrableOn (fun y : ℝ ↦ y ^ (γ - 2) * Real.exp (-(|w.im| * y))) (Ioi 0) := by
      simpa [show γ - 1 - 1 = γ - 2 by ring] using integrableOn_rpow_exp_neg hγ_pos him_pos
    have hpt : ∀ y ∈ Ioi (0 : ℝ), ‖((ε * y : ℝ) * I) ^ ((γ - 2 : ℝ) : ℂ) *
        Complex.exp (-w * ((ε * y : ℝ) * I))‖ ≤
        y ^ (γ - 2) * Real.exp (-(|w.im| * y)) := fun y hy ↦ by
      have hcp := norm_cpow_rect_le (x := 0) (y := ε * y) (by linarith : γ - 2 ≤ 0) hy (by
        rw [Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, hε_abs, one_mul, abs_of_pos hy])
      have hex := norm_exp_neg_mul_rect (w := w) (x := 0) (y := y) (ε := ε)
      simp only [Complex.ofReal_zero, zero_add, mul_zero, Real.exp_zero, one_mul, hε_im] at hcp hex
      rw [norm_mul, hex, neg_mul]; exact mul_le_mul_of_nonneg_right hcp (Real.exp_pos _).le
    have hcont1 : ContinuousOn (fun y : ℝ ↦ ((ε * y : ℝ) * I) ^ ((γ - 2 : ℝ) : ℂ) *
        Complex.exp (-w * ((ε * y : ℝ) * I))) (Ioi 0) :=
      (ContinuousOn.cpow_const (Continuous.continuousOn (by fun_prop)) fun y hy ↦ by
        right; rw [show ((ε * y : ℝ) * I).im = ε * y by simp]
        exact mul_ne_zero (by rcases hε with h | h <;> rw [h] <;> norm_num) hy.ne').mul
        (Continuous.continuousOn (by fun_prop))
    have hle := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hdom.mono'
      (hcont1.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hpt y hy)).norm
      hdom measurableSet_Ioi hpt)
    have heval := Real.integral_rpow_mul_exp_neg_mul_Ioi hγ_pos him_pos
    rw [show γ - 1 - 1 = γ - 2 by ring, one_div, Real.inv_rpow him_pos.le,
      ← Real.rpow_neg him_pos.le, show -(γ - 1) = 1 - γ by ring, mul_comm] at heval; linarith
  have hI2_le : ‖∫ y in Ioi (0 : ℝ), ((1 : ℂ) + (ε * y : ℝ) * I) ^ ((β - 2 : ℝ) : ℂ) *
      Complex.exp (-w * ((ε * y : ℝ) * I))‖ ≤ 1 / |w.im| := by
    have hle := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (integrableOn_ray_shifted (by linarith : β - 2 < 0) hw_neg).norm
        (integrableOn_exp_mul_Ioi (by linarith : -|w.im| < 0) 0) measurableSet_Ioi fun y _ ↦ by
        simpa [hε_im] using norm_ray_shifted_le (w := w) (ε := ε) (y := y)
          (by linarith : β - 2 ≤ 0))
    rw [integral_exp_mul_Ioi (by linarith : -|w.im| < 0) 0] at hle
    simpa [mul_zero, Real.exp_zero, neg_div_neg_eq] using hle
  have hGγ_pos : 0 < Real.Gamma (γ - 1) := Real.Gamma_pos_of_pos hγ_pos
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, Complex.Gamma_ofReal,
      Complex.norm_real, Real.norm_of_nonneg hGγ_pos.le, Complex.norm_exp, hεI, one_mul]
    have him_pow : |w.im| ^ (1 - γ) ≤ (2 : ℝ) ^ (γ - 1) * ‖w‖ ^ (1 - γ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) him_ge (by linarith : 1 - γ ≤ 0)
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num), show -(1 - γ) = γ - 1 by ring] at h1; linarith
    have hcomb : ‖w‖ ^ m * ‖w‖ ^ (1 - γ) = ‖w‖ ^ (1 - β) := by
      rw [← Real.rpow_natCast ‖w‖ m, ← Real.rpow_add (by linarith : 0 < ‖w‖)]
      congr 1; dsimp only [γ]; ring
    have hcmp : ‖w‖ ^ (1 - β) ≤ 2 * (1 + ‖w‖) ^ (1 - β) := by
      by_cases h1β : 0 ≤ 1 - β
      · linarith [Real.rpow_le_rpow (by positivity) (by linarith : ‖w‖ ≤ 1 + ‖w‖) h1β,
          show 0 ≤ (1 + ‖w‖) ^ (1 - β) by positivity]
      push Not at h1β
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith : 1 + ‖w‖ ≤ 2 * ‖w‖) h1β.le
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
      have hinv := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 : ℝ) ^ (β - 1))
      rw [← mul_assoc, ← Real.rpow_add (by norm_num), show (β - 1) + (1 - β) = 0 by ring,
        Real.rpow_zero, one_mul] at hinv
      have h2b : (2 : ℝ) ^ (β - 1) ≤ 2 := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ))
          (by norm_num) (by linarith : β - 1 ≤ 1)
      nlinarith [show 0 ≤ (1 + ‖w‖) ^ (1 - β) by positivity]
    calc (Real.Gamma (γ - 1))⁻¹ * ‖w‖ ^ m * Real.exp w.re *
          ‖∫ y in Ioi (0 : ℝ), ((ε * y : ℝ) * I) ^ ((γ - 2 : ℝ) : ℂ) *
            Complex.exp (-w * ((ε * y : ℝ) * I))‖
        ≤ (Real.Gamma (γ - 1))⁻¹ * ‖w‖ ^ m * Real.exp w.re *
            (Real.Gamma (γ - 1) * |w.im| ^ (1 - γ)) := by gcongr
      _ = ‖w‖ ^ m * Real.exp w.re * |w.im| ^ (1 - γ) := by field_simp [hGγ_pos.ne']
      _ ≤ (2 : ℝ) ^ (γ - 1) * (‖w‖ ^ m * ‖w‖ ^ (1 - γ)) * Real.exp w.re := by
          have := mul_le_mul_of_nonneg_left him_pow (by positivity : 0 ≤ ‖w‖ ^ m * Real.exp w.re)
          linarith
      _ ≤ A₁ * (1 + ‖w‖) ^ (1 - β) * Real.exp w.re := by
          rw [hcomb]; dsimp only [A₁]
          have := mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤ (2 : ℝ) ^ (γ - 1))
          have := mul_le_mul_of_nonneg_right this (Real.exp_pos w.re).le
          linarith
  · rw [norm_mul, norm_mul, hεI, one_mul]
    have h1 : 1 / |w.im| ≤ 4 / (1 + ‖w‖) := by
      rw [div_le_div_iff₀ him_pos (by positivity)]; linarith
    have h2 := mul_le_mul_of_nonneg_left (hI2_le.trans h1)
      (norm_nonneg (Complex.Gamma ((β - 1 : ℝ) : ℂ))⁻¹)
    rw [show ‖(Complex.Gamma ((β - 1 : ℝ) : ℂ))⁻¹‖ * (4 / (1 + ‖w‖)) =
      (4 * ‖(Complex.Gamma ((β - 1 : ℝ) : ℂ))⁻¹‖) / (1 + ‖w‖) by ring] at h2
    have h3 : (4 * ‖(Complex.Gamma ((β - 1 : ℝ) : ℂ))⁻¹‖) / (1 + ‖w‖) ≤ A₂ / (1 + ‖w‖) :=
      div_le_div_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (by positivity)
    exact h2.trans h3

/-- Uniform left half-plane estimate for $E_{1, \beta}(w)$: for every $\beta \in \mathbb{R}$,
there exist $C_1, C_2 > 0$ such that for all $w \in \mathbb{C}$ with $\mathrm{Re}(w) \le 0$,
$\|E_{1, \beta}(w)\| \le C_1 (1 + \|w\|)^{1 - \beta} \mathrm{e}^{\mathrm{Re}(w)} +
C_2 / (1 + \|w\|)$. -/
theorem exists_norm_mittagLeffler_one_re_nonpos_bound (β : ℝ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ w : ℂ, w.re ≤ 0 →
      ‖mittagLeffler 1 (β : ℂ) w‖ ≤
        C₁ * (1 + ‖w‖) ^ (1 - β) * Real.exp w.re + C₂ / (1 + ‖w‖) := by
  have hstep : ∀ (b : ℝ) (j : ℕ),
      (∃ C₁ > 0, ∃ C₂ > 0, ∀ w : ℂ, w.re ≤ 0 → ‖mittagLeffler 1 (b : ℂ) w‖ ≤
        C₁ * (1 + ‖w‖) ^ (1 - b) * Real.exp w.re + C₂ / (1 + ‖w‖)) →
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ w : ℂ, w.re ≤ 0 → ‖mittagLeffler 1 ((b + (j : ℝ) : ℝ) : ℂ) w‖ ≤
        C₁ * (1 + ‖w‖) ^ (1 - (b + (j : ℝ))) * Real.exp w.re + C₂ / (1 + ‖w‖) := by
    intro b j hb0
    induction j with
    | zero => simpa using hb0
    | succ r ihr =>
      rcases ihr with ⟨C₁, hC₁, C₂, hC₂, hb⟩
      set c : ℝ := b + (r : ℝ)
      rw [show b + ((r + 1 : ℕ) : ℝ) = c + 1 by dsimp only [c]; push_cast; ring]
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        (differentiable_mittagLeffler (α := (1 : ℂ)) (by simp) _).continuous.continuousOn
      let D₁ : ℝ := 2 * C₁
      let D₂ : ℝ := max (2 * max M 0) (C₂ + 2 * ‖(Complex.Gamma (c : ℂ))⁻¹‖ + 1)
      refine ⟨D₁, by positivity, D₂, by positivity, fun w hw_re ↦ ?_⟩
      by_cases hw_sm : ‖w‖ ≤ 1
      · exact norm_mittagLeffler_one_le_of_closedBall (by positivity) hw_sm hM (le_max_left _ _)
      push Not at hw_sm
      have hw0 : w ≠ 0 := by intro h; simp [h] at hw_sm; linarith
      have hrel := mul_mittagLeffler_add_left (α := (1 : ℂ)) (by simp) (c : ℂ) w
      rw [show (1 : ℂ) + (c : ℂ) = ((c + 1 : ℝ) : ℂ) by push_cast; ring] at hrel
      rw [show mittagLeffler 1 ((c + 1 : ℝ) : ℂ) w =
          (mittagLeffler 1 (c : ℂ) w - (Complex.Gamma (c : ℂ))⁻¹) / w by
          rw [← hrel, mul_div_cancel_left₀ _ hw0], norm_div]
      have hdiv : ‖mittagLeffler 1 (c : ℂ) w - (Complex.Gamma (c : ℂ))⁻¹‖ / ‖w‖ ≤
          C₁ * (1 + ‖w‖) ^ (1 - c) * Real.exp w.re / ‖w‖ +
            (C₂ / (1 + ‖w‖) + ‖(Complex.Gamma (c : ℂ))⁻¹‖) / ‖w‖ := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by
          linarith [norm_sub_le (mittagLeffler 1 (c : ℂ) w) (Complex.Gamma (c : ℂ))⁻¹, hb w hw_re])
          (by positivity)
      have ht1 : C₁ * (1 + ‖w‖) ^ (1 - c) * Real.exp w.re / ‖w‖ ≤
          D₁ * (1 + ‖w‖) ^ (1 - (c + 1)) * Real.exp w.re := by
        rw [show (1 : ℝ) - c = (1 - (c + 1)) + 1 by ring, Real.rpow_add (by positivity),
          Real.rpow_one, show C₁ * ((1 + ‖w‖) ^ (1 - (c + 1)) * (1 + ‖w‖)) * Real.exp w.re /
            ‖w‖ = (C₁ * (1 + ‖w‖) ^ (1 - (c + 1)) * Real.exp w.re) * ((1 + ‖w‖) / ‖w‖) by ring]
        have h2 : (1 + ‖w‖) / ‖w‖ ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
        calc _ ≤ (C₁ * (1 + ‖w‖) ^ (1 - (c + 1)) * Real.exp w.re) * 2 := by gcongr
          _ = D₁ * (1 + ‖w‖) ^ (1 - (c + 1)) * Real.exp w.re := by dsimp only [D₁]; ring
      have ht2 : (C₂ / (1 + ‖w‖) + ‖(Complex.Gamma (c : ℂ))⁻¹‖) / ‖w‖ ≤ D₂ / (1 + ‖w‖) := by
        have hinv1 : C₂ / (1 + ‖w‖) / ‖w‖ ≤ C₂ / (1 + ‖w‖) :=
          (div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right (by positivity) hw_sm.le)
        have hinv2 : ‖(Complex.Gamma (c : ℂ))⁻¹‖ / ‖w‖ ≤
            (2 * ‖(Complex.Gamma (c : ℂ))⁻¹‖) / (1 + ‖w‖) :=
          (div_le_div_iff₀ (by positivity) (by positivity)).mpr
            (by nlinarith [norm_nonneg (Complex.Gamma (c : ℂ))⁻¹])
        have hD2 : (C₂ + 2 * ‖(Complex.Gamma (c : ℂ))⁻¹‖) / (1 + ‖w‖) ≤ D₂ / (1 + ‖w‖) :=
          div_le_div_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (by positivity)
        rw [add_div] at hD2 ⊢; linarith
      linarith
  by_cases hint : ∃ k : ℤ, β = (k : ℝ)
  · rcases hint with ⟨k, rfl⟩
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = 1 + (n : ℤ) := ⟨(k - 1).toNat, by omega⟩
      simpa [hn] using hstep 1 n ⟨1, zero_lt_one, 1, zero_lt_one, fun w _ ↦ by
        rw [Complex.ofReal_one, mittagLeffler_one_one, Complex.norm_exp, sub_self, Real.rpow_zero,
          mul_one, one_mul]; linarith [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 1 + ‖w‖)]⟩
    push Not at hk; obtain ⟨n, hn⟩ : ∃ n : ℕ, k = 1 - (n : ℤ) := ⟨(1 - k).toNat, by omega⟩
    have hE_eq : ∀ (j : ℕ) (w : ℂ),
        mittagLeffler 1 (((1 - (j : ℤ) : ℤ) : ℝ) : ℂ) w = w ^ j * Complex.exp w := fun j w ↦ by
      induction j with
      | zero => simp [mittagLeffler_one_one]
      | succ r ihr =>
        have hsh := mul_mittagLeffler_add_left (α := (1 : ℂ)) (by simp) (-((r : ℕ) : ℂ)) w
        rw [show (1 : ℂ) + -((r : ℕ) : ℂ) = (((1 - (r : ℤ) : ℤ) : ℝ) : ℂ) by push_cast; ring,
          Complex.Gamma_neg_nat_eq_zero, inv_zero, sub_zero] at hsh
        rw [show (((1 - ((r + 1 : ℕ) : ℤ) : ℤ) : ℝ) : ℂ) = -((r : ℕ) : ℂ) by push_cast; ring,
          ← hsh, ihr, pow_succ']; ring
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun w _ ↦ ?_⟩
    rw [show ((k : ℝ) : ℂ) = (((1 - (n : ℤ) : ℤ) : ℝ) : ℂ) by rw [hn], hE_eq n w, norm_mul,
      norm_pow, Complex.norm_exp, one_mul,
      show (1 : ℝ) - (k : ℝ) = (n : ℝ) by rw [hn]; push_cast; ring, Real.rpow_natCast]
    linarith [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg w) (by linarith : ‖w‖ ≤ 1 + ‖w‖) n) (Real.exp_pos w.re).le,
      div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 1 + ‖w‖)]
  push Not at hint
  by_cases hβ2 : β < 2
  · exact exists_norm_mittagLeffler_one_re_nonpos_of_lt_two_not_int hβ2 hint
  push Not at hβ2; let n : ℕ := Int.toNat (⌊β - 1⌋)
  have hcast_n : (n : ℝ) = ((⌊β - 1⌋ : ℤ) : ℝ) := by
    dsimp only [n]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
  simpa [show (β - (n : ℝ)) + (n : ℝ) = β by ring] using hstep (β - (n : ℝ)) n
    (exists_norm_mittagLeffler_one_re_nonpos_of_lt_two_not_int
      (by rw [hcast_n]; linarith [Int.lt_floor_add_one (β - 1)])
      (fun k h ↦ hint (k + (n : ℤ)) (by push_cast; linarith)))

end Complex
