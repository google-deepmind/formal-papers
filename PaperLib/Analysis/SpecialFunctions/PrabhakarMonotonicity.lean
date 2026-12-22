module

public import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power

/-!
# Complete Monotonicity, Extended Laplace Transforms, and Decay of Prabhakar Functions

Establishes higher-order iterated differentiation and global Taylor shift identities for
`Complex.prabhakar` and `Real.prabhakar`, proves Mainardi--Garrappa's complete monotonicity theorem
for $x \mapsto E_{\alpha, \beta}^\gamma(-x)$ on $[0, \infty)$ under $0 < \alpha \le 1$,
$\gamma > 0$, and $\alpha\gamma \le \beta$, extends the unilateral real Laplace transform of the
causal kernel $e_{\alpha, \beta}^\gamma(-1; \cdot)$ to all $s > 0$, derives explicit algebraic
decay bounds $O((1 + x)^{-\gamma})$ and the vanishing limit at $+\infty$, establishes the
Prabhakar-to-Mittag-Leffler shift identity $\alpha E_{\alpha, \alpha + 1}^2(x) =
E_{\alpha, \alpha}(x)$, and provides positive and sharpness witnesses for the threshold
$\alpha\gamma \le \beta$.

## Main declarations

- `Complex.iteratedDeriv_prabhakar`, `Real.iteratedDeriv_prabhakar`,
  `Real.iteratedDeriv_prabhakar_neg`, `Real.iteratedDerivWithin_prabhakar_neg_Ici`: higher-order
  iterated derivatives of Prabhakar functions and reflected Prabhakar functions.
- `Complex.hasSum_taylor_prabhakar`, `Complex.hasSum_neg_sub_taylor_prabhakar`,
  `Real.hasSum_taylor_prabhakar`, `Real.hasSum_neg_sub_taylor_prabhakar`,
  `Real.hasSum_taylor_prabhakar_neg_zero`: global Taylor shift series and origin evaluations.
- `Real.prabhakarKernel_neg_one_nonneg`, `Real.prabhakar_neg_nonneg`,
  `Real.isCompletelyMonotone_prabhakar_neg`, `Real.antitoneOn_prabhakar_neg`,
  `Real.prabhakar_neg_le_inv_Gamma`, `Real.prabhakar_neg_pos`: nonnegativity, complete
  monotonicity, antitonicity, origin upper bound, and strict positivity on $[0, \infty)$.
- `Real.integrableOn_exp_neg_mul_prabhakarKernel_neg_one`,
  `LaplaceTransform.realLaplaceTransform_prabhakarKernel_neg_one`,
  `Real.prabhakar_neg_le_mul_one_add_rpow_neg`, `Real.tendsto_prabhakar_neg_atTop`,
  `Real.prabhakar_shift_eq_mittagLeffler`: extended half-line Laplace transform for all $s > 0$,
  uniform $(1 + x)^{-\gamma}$ algebraic decay, limit at $+\infty$, and shift identity.
- `Real.isCompletelyMonotone_prabhakar_neg_half`, `Real.prabhakar_one_one_two_eq`,
  `Real.not_isCompletelyMonotone_prabhakar_neg_one_one_two`: positive and sharpness witnesses.

## References

* Nick Laskin, *A New Family of Fractional Counting Probability Distributions*, arXiv:2301.07100
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace Complex

/-! ### Complex Iterated Derivatives and Taylor Shift -/

/-- Higher-order complex differentiation of `Complex.prabhakar`: for $\mathrm{Re}(\alpha) > 0$,
$\frac{\mathrm{d}^n}{\mathrm{d}z^n} E_{\alpha, \beta}^\gamma(z) =
(\gamma)_n E_{\alpha, \beta + n\alpha}^{\gamma + n}(z)$. -/
theorem iteratedDeriv_prabhakar {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (prabhakar α β γ) z =
      (ascPochhammer ℂ n).eval γ * prabhakar α (β + n * α) (γ + n) z := by
  induction n generalizing β γ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (prabhakar α β γ) = fun w ↦ γ * prabhakar α (α + β) (γ + 1) w :=
      funext fun w ↦ (hasDerivAt_prabhakar hα β γ w).deriv
    rw [hderiv, iteratedDeriv_const_mul_field, ih (α + β) (γ + 1), ascPochhammer_succ_left,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have hβ : α + β + (n : ℂ) * α = β + ((n + 1 : ℕ) : ℂ) * α := by push_cast; ring
    have hγ : γ + 1 + (n : ℂ) = γ + ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hβ, hγ, mul_assoc]

/-- Global Taylor series expansion of `Complex.prabhakar` around $z_0 \in \mathbb{C}$ for
$\mathrm{Re}(\alpha) > 0$. -/
theorem hasSum_taylor_prabhakar {α : ℂ} (hα : 0 < α.re) (β γ z₀ w : ℂ) :
    HasSum (fun n : ℕ ↦
      (w - z₀) ^ n / (n.factorial : ℂ) * iteratedDeriv n (prabhakar α β γ) z₀)
      (prabhakar α β γ w) := by
  have h := hasSum_taylorSeries_of_entire (differentiable_prabhakar hα β γ) z₀ w
  refine h.congr_fun fun n ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Global Taylor origin identity for `Complex.prabhakar` when $\mathrm{Re}(\alpha) > 0$:
$\sum_{n=0}^\infty \frac{(-z)^n}{n!} \frac{\mathrm{d}^n}{\mathrm{d}z^n}
E_{\alpha, \beta}^\gamma(z) = \Gamma(\beta)^{-1}$. -/
theorem hasSum_neg_sub_taylor_prabhakar {α : ℂ} (hα : 0 < α.re) (β γ z : ℂ) :
    HasSum (fun n : ℕ ↦
      (-z) ^ n / (n.factorial : ℂ) * iteratedDeriv n (prabhakar α β γ) z)
      (Complex.Gamma β)⁻¹ := by
  simpa only [zero_sub, prabhakar_zero] using hasSum_taylor_prabhakar hα β γ z 0

end Complex

namespace Real

/-! ### Real Iterated Derivatives and Taylor Shift -/

/-- Higher-order real differentiation of `Real.prabhakar`: for $\alpha > 0$,
$\frac{\mathrm{d}^n}{\mathrm{d}x^n} E_{\alpha, \beta}^\gamma(x) =
(\gamma)_n E_{\alpha, \beta + n\alpha}^{\gamma + n}(x)$. -/
theorem iteratedDeriv_prabhakar {α : ℝ} (hα : 0 < α) (β γ : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (prabhakar α β γ) x =
      (ascPochhammer ℝ n).eval γ * prabhakar α (β + n * α) (γ + n) x := by
  induction n generalizing β γ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (prabhakar α β γ) = fun t ↦ γ * prabhakar α (α + β) (γ + 1) t :=
      funext fun t ↦ (hasDerivAt_prabhakar hα β γ t).deriv
    rw [hderiv, iteratedDeriv_const_mul_field, ih (α + β) (γ + 1), ascPochhammer_succ_left,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have hβ : α + β + (n : ℝ) * α = β + ((n + 1 : ℕ) : ℝ) * α := by push_cast; ring
    have hγ : γ + 1 + (n : ℝ) = γ + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hβ, hγ, mul_assoc]

/-- Higher-order ordinary derivative of the reflected Prabhakar function $t \mapsto
E_{\alpha, \beta}^\gamma(-t)$ for $\alpha > 0$. -/
theorem iteratedDeriv_prabhakar_neg {α : ℝ} (hα : 0 < α) (β γ : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ prabhakar α β γ (-t)) x =
      (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval γ * prabhakar α (β + n * α) (γ + n) (-x) := by
  rw [iteratedDeriv_comp_neg, smul_eq_mul, iteratedDeriv_prabhakar hα, mul_assoc]

/-- Higher-order derivative within $[0, \infty)$ of $t \mapsto E_{\alpha, \beta}^\gamma(-t)$
for $\alpha > 0$ and $x \ge 0$. -/
theorem iteratedDerivWithin_prabhakar_neg_Ici {α : ℝ} (hα : 0 < α) (β γ : ℝ) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    iteratedDerivWithin n (fun t : ℝ ↦ prabhakar α β γ (-t)) (Ici 0) x =
      (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval γ * prabhakar α (β + n * α) (γ + n) (-x) := by
  have hsmooth : ContDiffAt ℝ n (fun t : ℝ ↦ prabhakar α β γ (-t)) x :=
    (((contDiff_prabhakar hα β γ).comp contDiff_neg).contDiffAt).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hsmooth (mem_Ici.mpr hx),
    iteratedDeriv_prabhakar_neg hα]

private lemma ofReal_ascPochhammer_eval (γ : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval γ : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (γ : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih,
      Complex.ofReal_add, Complex.ofReal_natCast]

private lemma ofReal_iteratedDeriv_prabhakar {α : ℝ} (hα : 0 < α) (β γ : ℝ) (n : ℕ) (x : ℝ) :
    ((iteratedDeriv n (prabhakar α β γ) x : ℝ) : ℂ) =
      iteratedDeriv n (Complex.prabhakar (α : ℂ) (β : ℂ) (γ : ℂ)) (x : ℂ) := by
  rw [iteratedDeriv_prabhakar hα, Complex.iteratedDeriv_prabhakar (by simpa using hα),
    Complex.ofReal_mul, ofReal_ascPochhammer_eval, Complex.ofReal_prabhakar]
  push_cast
  rfl

/-- Global Taylor series expansion of `Real.prabhakar` around $x_0 \in \mathbb{R}$ for
$\alpha > 0$. -/
theorem hasSum_taylor_prabhakar {α : ℝ} (hα : 0 < α) (β γ x₀ x : ℝ) :
    HasSum (fun n : ℕ ↦
      (x - x₀) ^ n / (n.factorial : ℝ) * iteratedDeriv n (prabhakar α β γ) x₀)
      (prabhakar α β γ x) := by
  refine Complex.hasSum_ofReal.mp ?_
  rw [Complex.ofReal_prabhakar]
  refine (Complex.hasSum_taylor_prabhakar (by simpa using hα) (β : ℂ) (γ : ℂ) (x₀ : ℂ)
    (x : ℂ)).congr_fun fun n ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_natCast, ofReal_iteratedDeriv_prabhakar hα]

/-- Global Taylor origin identity for `Real.prabhakar` when $\alpha > 0$. -/
theorem hasSum_neg_sub_taylor_prabhakar {α : ℝ} (hα : 0 < α) (β γ x : ℝ) :
    HasSum (fun n : ℕ ↦
      (-x) ^ n / (n.factorial : ℝ) * iteratedDeriv n (prabhakar α β γ) x)
      (Real.Gamma β)⁻¹ := by
  simpa only [zero_sub, prabhakar_zero] using hasSum_taylor_prabhakar hα β γ x 0

/-- Global Taylor origin identity for the reflected Prabhakar function
$t \mapsto E_{\alpha, \beta}^\gamma(-t)$ when $\alpha > 0$. -/
theorem hasSum_taylor_prabhakar_neg_zero {α : ℝ} (hα : 0 < α) (β γ x : ℝ) :
    HasSum (fun n : ℕ ↦
      (-x) ^ n / (n.factorial : ℝ) * iteratedDeriv n (fun t : ℝ ↦ prabhakar α β γ (-t)) x)
      (Real.Gamma β)⁻¹ := by
  refine (hasSum_neg_sub_taylor_prabhakar hα β γ (-x)).congr_fun fun n ↦ ?_
  rw [iteratedDeriv_prabhakar hα, iteratedDeriv_prabhakar_neg hα, neg_neg]
  have hpow : x ^ n = (-x) ^ n * (-1 : ℝ) ^ n := by
    rw [← mul_pow]
    simp
  rw [hpow]
  ring

/-! ### Nonnegativity, Complete Monotonicity, and Strict Positivity -/

private noncomputable def prabhakarMonoLaplace (α β γ s : ℝ) : ℝ :=
  s ^ (α * γ - β) * (s ^ α + 1) ^ (-γ)

private lemma isCompletelyMonotoneOnIoi_prabhakarMonoLaplace {α β γ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hγ : 0 < γ) (hβ : α * γ ≤ β) :
    TauCeti.IsCompletelyMonotoneOnIoi (prabhakarMonoLaplace α β γ) := by
  have h1 : TauCeti.IsCompletelyMonotoneOnIoi fun s : ℝ ↦ s ^ (α * γ - β) := by
    simpa [sub_eq_add_neg, neg_sub] using
      TauCeti.isCompletelyMonotoneOnIoi_rpow_neg (by linarith : 0 ≤ β - α * γ)
  have hbern : TauCeti.IsBernsteinFunction fun s : ℝ ↦ 1 + s ^ α :=
    (TauCeti.isBernsteinFunction_rpow hα.le hα1).const_add zero_le_one
  have h2 : TauCeti.IsCompletelyMonotoneOnIoi fun s : ℝ ↦ (s ^ α + 1) ^ (-γ) := by
    have hcomp := (TauCeti.isCompletelyMonotoneOnIoi_rpow_neg hγ.le).comp_isBernsteinFunction
      hbern (fun s hs ↦ by positivity)
    refine hcomp.congr fun s _ ↦ ?_
    simp [Function.comp_apply, add_comm]
  exact (h1.mul h2).congr fun s _ ↦ by simp [prabhakarMonoLaplace, Pi.mul_apply]

private lemma realLaplaceTransform_prabhakarKernel_neg_one_of_one_lt {α β γ s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 1 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * prabhakarKernel α β (-1) γ t =
      prabhakarMonoLaplace α β γ s := by
  have hs0 : 0 < s := by linarith
  have hdom : |(-1 : ℝ)| < s ^ α := by
    rw [abs_neg, abs_one]
    exact Real.one_lt_rpow hs hα
  have hlap := LaplaceTransform.realLaplaceTransform_prabhakarKernel hα hβ hs0 hdom (γ := γ)
  rw [LaplaceTransform.realLaplaceTransform_def] at hlap
  rw [hlap, prabhakarMonoLaplace]
  have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs0 α
  have hsα1_pos : 0 < s ^ α + 1 := by positivity
  have hsub : 1 - (-1 : ℝ) * s ^ (-α) = (s ^ α + 1) / s ^ α := by
    rw [Real.rpow_neg hs0.le]
    field_simp [hsα_pos.ne']
    ring
  have h1 : (s ^ α + 1) ^ (-γ) / s ^ (α * -γ) = (s ^ α + 1) ^ (-γ) * s ^ (α * γ) := by
    rw [mul_neg, Real.rpow_neg hs0.le, div_inv_eq_mul]
  rw [hsub, Real.div_rpow hsα1_pos.le hsα_pos.le, ← Real.rpow_mul hs0.le, h1,
    mul_left_comm, ← Real.rpow_add hs0, mul_comm, show -β + α * γ = α * γ - β by ring]

private lemma integrableOn_exp_neg_mul_prabhakarKernel_neg_one_of_one_lt {α β γ s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 1 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * prabhakarKernel α β (-1) γ t) (Ioi 0) :=
  integrableOn_exp_neg_mul_prabhakarKernel hα hβ (by linarith) (by
    rw [abs_neg, abs_one]
    exact Real.one_lt_rpow hs hα)

private lemma integral_exp_neg_two_mul_comp_exp_eq {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {σ : Measure ℝ≥0} (hσ : TauCeti.RepresentsLaplaceOnIoi σ (prabhakarMonoLaplace α β γ))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    (∫ t in Ioi (0 : ℝ),
        Real.exp (-(2 * t)) * ψ (Real.exp (-t)) * prabhakarKernel α β (-1) γ t) =
      ∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) ∂σ := by
  let f : ℝ → ℝ := prabhakarKernel α β (-1) γ
  have hint_f2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(2 * t)) * f t) (Ioi 0) := by
    simpa only [neg_mul] using
      integrableOn_exp_neg_mul_prabhakarKernel_neg_one_of_one_lt hα hβ (γ := γ) (s := 2)
        (by norm_num)
  have hσ2 : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(2 * (p : ℝ)))) σ :=
    hσ.integrable (by positivity)
  have hint_poly : ∀ P : Polynomial ℝ,
      (∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) * P.eval (Real.exp (-t)) * f t) =
        ∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) ∂σ := by
    intro P
    have hlhs :
        (∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) * P.eval (Real.exp (-t)) * f t) =
          ∑ n ∈ Finset.range (P.natDegree + 1),
            P.coeff n * ∫ t in Ioi (0 : ℝ), Real.exp (-((2 + (n : ℝ)) * t)) * f t := by
      simp_rw [laplace_shift_polynomial_integrand_eq]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [MeasureTheory.integral_const_mul]
      · intro n _
        exact (integrableOn_exp_neg_mul_of_le hint_f2
          (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul _
    have hrhs_eq : ∀ p : ℝ≥0,
        Real.exp (-(2 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) =
          ∑ n ∈ Finset.range (P.natDegree + 1),
            P.coeff n * Real.exp (-((2 + (n : ℝ)) * (p : ℝ))) := fun p ↦ by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hexp : Real.exp (-(2 * (p : ℝ))) * Real.exp (-(p : ℝ)) ^ n =
          Real.exp (-((2 + (n : ℝ)) * (p : ℝ))) := by
        rw [← exp_natCast_mul, ← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-(2 * (p : ℝ))) * (P.coeff n * Real.exp (-(p : ℝ)) ^ n)
          = P.coeff n * (Real.exp (-(2 * (p : ℝ))) * Real.exp (-(p : ℝ)) ^ n) := by ring
        _ = P.coeff n * Real.exp (-((2 + (n : ℝ)) * (p : ℝ))) := by rw [hexp]
    have hrhs :
        (∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) ∂σ) =
          ∑ n ∈ Finset.range (P.natDegree + 1),
            P.coeff n * ∫ p : ℝ≥0, Real.exp (-((2 + (n : ℝ)) * (p : ℝ))) ∂σ := by
      simp_rw [hrhs_eq]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_const_mul]
      · intro n _
        exact (hσ.integrable (by positivity : (0 : ℝ) < 2 + (n : ℝ))).const_mul _
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn1 : (1 : ℝ) < 2 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hl := realLaplaceTransform_prabhakarKernel_neg_one_of_one_lt hα hβ (γ := γ) hn1
    have hr := hσ.eq_laplaceTransform (by positivity : (0 : ℝ) < 2 + (n : ℝ))
    rw [TauCeti.laplaceTransform_apply] at hr
    simp_rw [neg_mul] at hl
    rw [hl, ← hr]
  have hint_lhs :
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(2 * t)) * ψ (Real.exp (-t)) * f t) (Ioi 0) :=
    integrableOn_exp_neg_mul_comp_exp_of_continuous hψ hint_f2
  have hint_comp : ∀ φ : ℝ → ℝ, Continuous φ →
      Integrable (fun p : ℝ≥0 ↦ Real.exp (-(2 * (p : ℝ))) * φ (Real.exp (-(p : ℝ)))) σ := by
    intro φ hφ
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) hφ.continuousOn
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ≥0 ↦ Real.exp (-(2 * (p : ℝ))) * φ (Real.exp (-(p : ℝ)))) σ :=
      (by fun_prop : Continuous
        (fun p : ℝ≥0 ↦ Real.exp (-(2 * (p : ℝ))) * φ (Real.exp (-(p : ℝ))))).aestronglyMeasurable
    refine (hσ2.norm.const_mul (max C 0)).mono' hmeas ?_
    refine Eventually.of_forall fun p ↦ ?_
    have hexp_mem : Real.exp (-(p : ℝ)) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by simp)⟩
    have hφ_le : ‖φ (Real.exp (-(p : ℝ)))‖ ≤ max C 0 := (hC _ hexp_mem).trans (le_max_left C 0)
    rw [norm_mul, mul_comm (max C 0)]
    exact mul_le_mul_of_nonneg_left hφ_le (norm_nonneg _)
  have hint_rhs :
      Integrable (fun p : ℝ≥0 ↦ Real.exp (-(2 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ)))) σ :=
    hint_comp ψ hψ
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M₁ : ℝ := ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(2 * t)) * f t‖
  let M₂ : ℝ := ∫ p : ℝ≥0, ‖Real.exp (-(2 * (p : ℝ)))‖ ∂σ
  let M : ℝ := M₁ + M₂ + 1
  have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun _ ↦ norm_nonneg _
  have hM_pos : 0 < M := by linarith
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 ψ hψ.continuousOn
    (ε / M) (div_pos hε hM_pos)
  have hint_lhs_P : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(2 * t)) * P.eval (Real.exp (-t)) * f t) (Ioi 0) :=
    integrableOn_laplace_shift_polynomial hint_f2 P
  have hint_rhs_P : Integrable
      (fun p : ℝ≥0 ↦ Real.exp (-(2 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ)))) σ :=
    hint_comp (fun u ↦ P.eval u) P.continuous
  have hL_le : ‖(∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) * ψ (Real.exp (-t)) * f t) -
      (∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) * P.eval (Real.exp (-t)) * f t)‖ ≤
      (ε / M) * M₁ := by
    rw [← integral_sub hint_lhs hint_lhs_P]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : (∫ t in Ioi (0 : ℝ),
        ‖Real.exp (-(2 * t)) * ψ (Real.exp (-t)) * f t -
          Real.exp (-(2 * t)) * P.eval (Real.exp (-t)) * f t‖) ≤
        ∫ t in Ioi (0 : ℝ), (ε / M) * ‖Real.exp (-(2 * t)) * f t‖ := by
      refine integral_mono_ae (hint_lhs.sub hint_lhs_P).norm (hint_f2.norm.const_mul (ε / M)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hexp_mem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])⟩
      have hdiff : Real.exp (-(2 * t)) * ψ (Real.exp (-t)) * f t -
          Real.exp (-(2 * t)) * P.eval (Real.exp (-t)) * f t =
          (ψ (Real.exp (-t)) - P.eval (Real.exp (-t))) * (Real.exp (-(2 * t)) * f t) := by ring
      rw [hdiff, norm_mul, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hP _ hexp_mem).le (norm_nonneg _)
    refine hle.trans ?_
    rw [MeasureTheory.integral_const_mul]
  have hR_le : ‖(∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) ∂σ) -
      (∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) ∂σ)‖ ≤
      (ε / M) * M₂ := by
    rw [← integral_sub hint_rhs_P hint_rhs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : (∫ p : ℝ≥0,
        ‖Real.exp (-(2 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) -
          Real.exp (-(2 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ)))‖ ∂σ) ≤
        ∫ p : ℝ≥0, (ε / M) * ‖Real.exp (-(2 * (p : ℝ)))‖ ∂σ := by
      refine integral_mono_ae (hint_rhs_P.sub hint_rhs).norm (hσ2.norm.const_mul (ε / M)) ?_
      refine Eventually.of_forall fun p ↦ ?_
      have hexp_mem : Real.exp (-(p : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by simp)⟩
      have hdiff : Real.exp (-(2 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) -
          Real.exp (-(2 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) =
          (P.eval (Real.exp (-(p : ℝ))) - ψ (Real.exp (-(p : ℝ)))) *
            Real.exp (-(2 * (p : ℝ))) := by ring
      dsimp only
      rw [hdiff, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hP _ hexp_mem).le (norm_nonneg _)
    refine hle.trans ?_
    rw [integral_const_mul]
  calc ‖(∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) * ψ (Real.exp (-t)) * f t) -
          (∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) ∂σ)‖
      = ‖((∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) * ψ (Real.exp (-t)) * f t) -
            (∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) * P.eval (Real.exp (-t)) * f t)) +
          ((∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) ∂σ) -
            (∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) ∂σ))‖ := by
        rw [hint_poly P, sub_add_sub_cancel]
    _ ≤ ‖(∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) * ψ (Real.exp (-t)) * f t) -
            (∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) * P.eval (Real.exp (-t)) * f t)‖ +
          ‖(∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) ∂σ) -
            (∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) ∂σ)‖ := norm_add_le _ _
    _ ≤ (ε / M) * M₁ + (ε / M) * M₂ := add_le_add hL_le hR_le
    _ = ε * ((M₁ + M₂) / M) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM_pos).mpr (by linarith)) hε.le
    _ = ε := mul_one ε

/-- Nonnegativity of the causal Prabhakar kernel $e_{\alpha, \beta}^\gamma(-1; t)$ on
$(0, \infty)$ for $0 < \alpha \le 1$, $\gamma > 0$, and $\alpha\gamma \le \beta$. -/
theorem prabhakarKernel_neg_one_nonneg {α β γ t : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hγ : 0 < γ) (hβ : α * γ ≤ β) (ht : 0 < t) :
    0 ≤ prabhakarKernel α β (-1) γ t := by
  have hβpos : 0 < β := by nlinarith
  obtain ⟨σ, hσ⟩ := TauCeti.exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi
    (isCompletelyMonotoneOnIoi_prabhakarMonoLaplace hα hα1 hγ hβ)
  by_contra! hneg
  have hcont : ContinuousOn (prabhakarKernel α β (-1) γ) (Ioi 0) :=
    continuousOn_prabhakarKernel_Ioi hα β (-1) γ
  have h_nhds : {u : ℝ | prabhakarKernel α β (-1) γ u < 0} ∩ Ioi 0 ∈ 𝓝 t :=
    Filter.inter_mem
      ((hcont.continuousAt (Ioi_mem_nhds ht)).preimage_mem_nhds (Iio_mem_nhds hneg))
      (Ioi_mem_nhds ht)
  obtain ⟨a, b, ht_ab, hab_sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h_nhds
  let ψ : ℝ → ℝ := laplaceBump a b
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(2 * u)) * ψ (Real.exp (-u)) * prabhakarKernel α β (-1) γ u
  have hg_eq := integral_exp_neg_two_mul_comp_exp_eq hα hβpos (γ := γ) hσ
    (continuous_laplaceBump a b)
  have hrhs_nn : 0 ≤ ∫ p : ℝ≥0, Real.exp (-(2 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) ∂σ :=
    integral_nonneg fun p ↦ mul_nonneg (Real.exp_pos _).le (laplaceBump_nonneg a b _)
  have hg_nn_int : 0 ≤ ∫ u in Ioi (0 : ℝ), g u := by
    dsimp only [g]
    rw [hg_eq]
    exact hrhs_nn
  have hint_f2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(2 * u)) * prabhakarKernel α β (-1) γ u)
      (Ioi 0) := by
    simpa only [neg_mul] using
      integrableOn_exp_neg_mul_prabhakarKernel_neg_one_of_one_lt hα hβpos (γ := γ) (s := 2)
        (by norm_num)
  have hg_int : IntegrableOn g (Ioi 0) :=
    integrableOn_exp_neg_mul_comp_exp_of_continuous (continuous_laplaceBump a b) hint_f2
  have hg_nonpos : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi 0)] fun u ↦ -g u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Pi.zero_apply, neg_nonneg]
    by_cases hu : u ∈ Ioo a b
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos _).le (laplaceBump_nonneg a b _)) (hab_sub hu).1.le
    · simp only [g, ψ, laplaceBump_exp_eq_zero_of_notMem_Ioo (ht_ab.1.trans ht_ab.2).le hu,
        mul_zero, zero_mul, le_refl]
  have hneg_int_zero : ∫ u in Ioi (0 : ℝ), -g u = 0 := by
    have hnonpos_int : ∫ u in Ioi (0 : ℝ), g u ≤ 0 := by
      have hle : 0 ≤ ∫ u in Ioi (0 : ℝ), -g u :=
        integral_nonneg_of_ae hg_nonpos
      rw [integral_neg] at hle
      linarith
    rw [integral_neg]
    linarith
  have hg_ae := (setIntegral_eq_zero_iff_of_nonneg_ae hg_nonpos hg_int.neg).mp hneg_int_zero
  have hg_cont : ContinuousOn (-g) (Ioi 0) :=
    (((Continuous.continuousOn (by fun_prop)).mul
      ((continuous_laplaceBump a b).comp (by fun_prop)).continuousOn).mul hcont).neg
  have hg_t : (-g) t = 0 :=
    Measure.eqOn_open_of_ae_eq hg_ae isOpen_Ioi hg_cont continuousOn_const ht
  have hg_t_neg : g t < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _) (laplaceBump_exp_pos_of_mem_Ioo ht_ab)) hneg
  simp only [Pi.neg_apply, neg_eq_zero] at hg_t
  linarith

/-- Nonnegativity of `Real.prabhakar α β γ (-x)` for $x \ge 0$, $0 < \alpha \le 1$, $\gamma > 0$,
and $\alpha\gamma \le \beta$. -/
theorem prabhakar_neg_nonneg {α β γ x : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ)
    (hβ : α * γ ≤ β) (hx : 0 ≤ x) : 0 ≤ prabhakar α β γ (-x) := by
  have hβpos : 0 < β := by nlinarith
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [neg_zero, prabhakar_zero]
    exact (inv_pos.mpr (Real.Gamma_pos_of_pos hβpos)).le
  · set t : ℝ := x ^ (1 / α)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hx_pos (1 / α)
    have htα : t ^ α = x := by
      dsimp only [t]
      rw [← Real.rpow_mul hx_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hk := prabhakarKernel_neg_one_nonneg hα hα1 hγ hβ ht_pos
    rw [prabhakarKernel_def, neg_one_mul, htα] at hk
    exact nonneg_of_mul_nonneg_right hk (Real.rpow_pos_of_pos ht_pos (β - 1))

/-- Mainardi--Garrappa complete monotonicity theorem: for $0 < \alpha \le 1$, $\gamma > 0$, and
$\alpha\gamma \le \beta$, the function $x \mapsto E_{\alpha, \beta}^\gamma(-x)$ is completely
monotone on $[0, \infty)$. -/
theorem isCompletelyMonotone_prabhakar_neg {α β γ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hγ : 0 < γ) (hβ : α * γ ≤ β) :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ prabhakar α β γ (-x)) := by
  refine TauCeti.isCompletelyMonotone_iff.mpr ⟨?_, fun n t ht ↦ ?_⟩
  · exact ((contDiff_prabhakar hα β γ).comp contDiff_neg).contDiffOn
  · rw [iteratedDerivWithin_prabhakar_neg_Ici hα β γ n ht]
    have hsign : (-1 : ℝ) ^ n *
        ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval γ * prabhakar α (β + n * α) (γ + n) (-t)) =
        (ascPochhammer ℝ n).eval γ * prabhakar α (β + n * α) (γ + n) (-t) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_pow]
      simp
    rw [hsign]
    have hγn : 0 < γ + (n : ℝ) := by positivity
    have hβn : α * (γ + (n : ℝ)) ≤ β + (n : ℝ) * α := by nlinarith
    exact mul_nonneg (ascPochhammer_pos n γ hγ).le
      (prabhakar_neg_nonneg hα hα1 hγn hβn ht)

/-- Antitonicity of $x \mapsto E_{\alpha, \beta}^\gamma(-x)$ on $[0, \infty)$ under
$0 < \alpha \le 1$, $\gamma > 0$, and $\alpha\gamma \le \beta$. -/
theorem antitoneOn_prabhakar_neg {α β γ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ)
    (hβ : α * γ ≤ β) : AntitoneOn (fun x : ℝ ↦ prabhakar α β γ (-x)) (Ici 0) :=
  (isCompletelyMonotone_prabhakar_neg hα hα1 hγ hβ).antitoneOn

/-- Origin upper bound $E_{\alpha, \beta}^\gamma(-x) \le \Gamma(\beta)^{-1}$ for $x \ge 0$ under
$0 < \alpha \le 1$, $\gamma > 0$, and $\alpha\gamma \le \beta$. -/
theorem prabhakar_neg_le_inv_Gamma {α β γ x : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ)
    (hβ : α * γ ≤ β) (hx : 0 ≤ x) : prabhakar α β γ (-x) ≤ (Real.Gamma β)⁻¹ := by
  have hle := antitoneOn_prabhakar_neg hα hα1 hγ hβ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simpa only [neg_zero, prabhakar_zero] using hle

/-- Strict positivity $E_{\alpha, \beta}^\gamma(-x) > 0$ for all $x \ge 0$ when
$0 < \alpha \le 1$, $\gamma > 0$, and $\alpha\gamma \le \beta$. -/
theorem prabhakar_neg_pos {α β γ x : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ)
    (hβ : α * γ ≤ β) (hx : 0 ≤ x) : 0 < prabhakar α β γ (-x) := by
  have hβpos : 0 < β := by nlinarith
  by_contra! hle
  have hx0 : prabhakar α β γ (-x) = 0 :=
    le_antisymm hle (prabhakar_neg_nonneg hα hα1 hγ hβ hx)
  have hvanish : ∀ y : ℝ, x ≤ y → prabhakar α β γ (-y) = 0 := fun y hy ↦ by
    have h1 := prabhakar_neg_nonneg hα hα1 hγ hβ (hx.trans hy)
    have h2 := antitoneOn_prabhakar_neg hα hα1 hγ hβ (mem_Ici.mpr hx)
      (mem_Ici.mpr (hx.trans hy)) hy
    linarith
  let z₀ : ℂ := ((-(x + 1) : ℝ) : ℂ)
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀,
      Complex.prabhakar (α : ℂ) (β : ℂ) (γ : ℂ) z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) one_pos
    let z : ℂ := ((-(x + 1 + δ) : ℝ) : ℂ)
    have hz_ne : z ≠ z₀ := by
      intro heq
      have hreal := Complex.ofReal_injective heq
      linarith
    have hz_dist : dist z z₀ < ε := by
      rw [Complex.dist_eq, show z - z₀ = ((-δ : ℝ) : ℂ) by
        dsimp only [z, z₀]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_of_pos hδ_pos]
      exact (min_le_left (ε / 2) 1).trans_lt (half_lt_self hε)
    refine ⟨z, hball ⟨hz_dist, hz_ne⟩, ?_⟩
    rw [← Complex.ofReal_prabhakar, hvanish (x + 1 + δ) (by linarith), Complex.ofReal_zero]
  have hzero := (Complex.analyticOnNhd_prabhakar (α := (α : ℂ)) (by simpa using hα)
    (β : ℂ) (γ : ℂ)).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ z₀) hfreq (mem_univ (0 : ℂ))
  rw [Complex.prabhakar_zero, Complex.Gamma_ofReal] at hzero
  exact (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hβpos).ne')) hzero

/-! ### Extended Half-Line Laplace Transform, Algebraic Decay, and Shift Identity -/

private lemma integrableOn_and_integral_prabhakarKernel_neg_one {α β γ s : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hβ : α * γ ≤ β) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * prabhakarKernel α β (-1) γ t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * prabhakarKernel α β (-1) γ t) =
        prabhakarMonoLaplace α β γ s := by
  have hβpos : 0 < β := by nlinarith
  obtain ⟨σ, hσ⟩ := TauCeti.exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi
    (isCompletelyMonotoneOnIoi_prabhakarMonoLaplace hα hα1 hγ hβ)
  let f : ℝ → ℝ := prabhakarKernel α β (-1) γ
  have hf_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun t ht ↦
    prabhakarKernel_neg_one_nonneg hα hα1 hγ hβ (mem_Ioi.mp ht)
  let w₂ : ℝ → ℝ≥0 := fun t ↦ (Real.exp (-(2 * t)) * f t).toNNReal
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (continuousOn_prabhakarKernel_Ioi hα β (-1) γ).aestronglyMeasurable measurableSet_Ioi
  have hw₂_meas : AEMeasurable w₂ (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(2 * t))).aemeasurable.mul
      hf_meas.aemeasurable).real_toNNReal
  have hw₂_coe : ∀ t ∈ Ioi (0 : ℝ), ((w₂ t : ℝ≥0) : ℝ) = Real.exp (-(2 * t)) * f t :=
    fun t ht ↦ Real.coe_toNNReal _ (mul_nonneg (Real.exp_pos _).le (hf_nn t ht))
  have hint_f2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(2 * t)) * f t) (Ioi 0) := by
    simpa only [neg_mul] using
      integrableOn_exp_neg_mul_prabhakarKernel_neg_one_of_one_lt hα hβpos (γ := γ) (s := 2)
        (by norm_num)
  let ν₂ : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ (w₂ t : ℝ≥0∞))
  let μ₂ : Measure ℝ≥0 := ν₂.map Real.toNNReal
  have hν₂_fin : IsFiniteMeasure ν₂ := by
    refine ⟨?_⟩
    dsimp only [ν₂]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlt : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * t)) * f t) < ⊤ := by
      have hae_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi 0)]
          fun t ↦ Real.exp (-(2 * t)) * f t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (Real.exp_pos _).le (hf_nn t ht)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_f2 hae_nn]
      exact ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    rfl
  have hμ₂_fin : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map ν₂ Real.toNNReal
  let v₂ : ℝ≥0 → ℝ≥0 := fun p ↦ (Real.exp (-(2 * (p : ℝ)))).toNNReal
  have hv₂_meas : Measurable v₂ :=
    (by fun_prop : Continuous fun p : ℝ≥0 ↦ Real.exp (-(2 * (p : ℝ)))).measurable.real_toNNReal
  let σ₂ : Measure ℝ≥0 := σ.withDensity (fun p ↦ (v₂ p : ℝ≥0∞))
  have hσ2 : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(2 * (p : ℝ)))) σ :=
    hσ.integrable (by positivity)
  have hσ₂_fin : IsFiniteMeasure σ₂ := by
    refine ⟨?_⟩
    dsimp only [σ₂]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlt : ∫⁻ p : ℝ≥0, ENNReal.ofReal (Real.exp (-(2 * (p : ℝ)))) ∂σ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hσ2 (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    rfl
  have hμ₂_eq_σ₂ : μ₂ = σ₂ := by
    refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ ?_
    have hn1 : (1 : ℝ) < 2 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlap_lhs : TauCeti.laplaceTransform μ₂ n = prabhakarMonoLaplace α β γ (2 + (n : ℝ)) := by
      rw [TauCeti.laplaceTransform_apply]
      dsimp only [μ₂]
      rw [integral_map continuous_real_toNNReal.measurable.aemeasurable
        (by fun_prop : AEStronglyMeasurable
          (fun p : ℝ≥0 ↦ Real.exp (-((n : ℝ) * (p : ℝ)))) μ₂)]
      dsimp only [ν₂]
      rw [integral_withDensity_eq_integral_smul₀ hw₂_meas]
      calc (∫ t in Ioi (0 : ℝ), w₂ t • Real.exp (-((n : ℝ) * (Real.toNNReal t : ℝ))))
          = ∫ t in Ioi (0 : ℝ), Real.exp (-((2 + (n : ℝ)) * t)) * f t := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
            rw [NNReal.smul_def, hw₂_coe t ht, Real.coe_toNNReal _ (mem_Ioi.mp ht).le, smul_eq_mul]
            have hexp : Real.exp (-(2 * t)) * f t * Real.exp (-((n : ℝ) * t)) =
                Real.exp (-((2 + (n : ℝ)) * t)) * f t := by
              rw [mul_right_comm, ← Real.exp_add]
              congr 2
              ring
            exact hexp
        _ = prabhakarMonoLaplace α β γ (2 + (n : ℝ)) := by
            simpa only [neg_mul] using
              realLaplaceTransform_prabhakarKernel_neg_one_of_one_lt hα hβpos (γ := γ) hn1
    have hlap_rhs : TauCeti.laplaceTransform σ₂ n = prabhakarMonoLaplace α β γ (2 + (n : ℝ)) := by
      rw [TauCeti.laplaceTransform_apply]
      dsimp only [σ₂]
      rw [integral_withDensity_eq_integral_smul hv₂_meas]
      calc (∫ p : ℝ≥0, v₂ p • Real.exp (-((n : ℝ) * (p : ℝ))) ∂σ)
          = ∫ p : ℝ≥0, Real.exp (-((2 + (n : ℝ)) * (p : ℝ))) ∂σ := by
            refine integral_congr_ae (.of_forall fun p ↦ ?_)
            dsimp only
            rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul,
              ← Real.exp_add]
            congr 2
            ring
        _ = prabhakarMonoLaplace α β γ (2 + (n : ℝ)) := by
            have hr := hσ.eq_laplaceTransform (by positivity : (0 : ℝ) < 2 + (n : ℝ))
            rw [TauCeti.laplaceTransform_apply] at hr
            exact hr.symm
    rw [hlap_lhs, hlap_rhs]
  let φ : ℝ≥0 → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp ((2 - s) * (p : ℝ)))
  have hφ_meas : Measurable φ :=
    (Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe)).measurable.ennreal_ofReal
  have hlint_σ₂ : ∫⁻ p : ℝ≥0, φ p ∂σ₂ = ENNReal.ofReal (prabhakarMonoLaplace α β γ s) := by
    dsimp only [σ₂]
    rw [lintegral_withDensity_eq_lintegral_mul _ hv₂_meas.coe_nnreal_ennreal hφ_meas]
    simp only [Pi.mul_apply]
    have hcongr : (∫⁻ p : ℝ≥0, (v₂ p : ℝ≥0∞) * φ p ∂σ) =
        ∫⁻ p : ℝ≥0, ENNReal.ofReal (Real.exp (-(s * (p : ℝ)))) ∂σ := by
      refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only [φ]
      change ENNReal.ofReal (Real.exp (-(2 * (p : ℝ)))) *
          ENNReal.ofReal (Real.exp ((2 - s) * (p : ℝ))) =
        ENNReal.ofReal (Real.exp (-(s * (p : ℝ))))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hσ.integrable hs)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    have hval := hσ.eq_laplaceTransform hs
    rw [TauCeti.laplaceTransform_apply] at hval
    rw [← hval]
  have hlint_μ₂ : ∫⁻ p : ℝ≥0, φ p ∂μ₂ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t) * f t) := by
    dsimp only [μ₂]
    rw [lintegral_map hφ_meas continuous_real_toNNReal.measurable]
    dsimp only [ν₂]
    change (∫⁻ a : ℝ, (φ ∘ Real.toNNReal) a
        ∂(volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ (w₂ t : ℝ≥0∞))) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀' hw₂_meas.coe_nnreal_ennreal
      (hφ_meas.comp continuous_real_toNNReal.measurable).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [φ, Pi.mul_apply, Function.comp_apply]
    change ENNReal.ofReal (Real.exp (-(2 * t)) * f t) *
        ENNReal.ofReal (Real.exp ((2 - s) * (Real.toNNReal t : ℝ))) =
      ENNReal.ofReal (Real.exp (-s * t) * f t)
    rw [Real.coe_toNNReal _ (mem_Ioi.mp ht).le, mul_comm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hlint_eq : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t) * f t)) =
      ENNReal.ofReal (prabhakarMonoLaplace α β γ s) := by
    rw [← hlint_μ₂, hμ₂_eq_σ₂, hlint_σ₂]
  have hmeas_s : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-s * t) * f t)
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_prabhakarKernel_Ioi hα β (-1) γ)).aestronglyMeasurable measurableSet_Ioi
  have hae_nn_s : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi 0)] fun t ↦ Real.exp (-s * t) * f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (hf_nn t ht)
  have hint_s : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0) := by
    refine ⟨hmeas_s, ?_⟩
    have heq : (∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-s * t) * f t‖ₑ) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t) * f t) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn t ht))]
    dsimp only [HasFiniteIntegral]
    rw [heq, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_s, ?_⟩
  have hmono_nn : 0 ≤ prabhakarMonoLaplace α β γ s := by
    dsimp only [prabhakarMonoLaplace]
    positivity
  have h_ofReal : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t) =
      ENNReal.ofReal (prabhakarMonoLaplace α β γ s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_s hae_nn_s, hlint_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (hf_nn t ht)) hmono_nn).mp h_ofReal

/-- Half-line integrability of $t \mapsto \mathrm{e}^{-st} e_{\alpha, \beta}^\gamma(-1; t)$ on
$(0, \infty)$ for every $s > 0$ when $0 < \alpha \le 1$, $\gamma > 0$, and
$\alpha\gamma \le \beta$. -/
theorem integrableOn_exp_neg_mul_prabhakarKernel_neg_one {α β γ s : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hγ : 0 < γ) (hβ : α * γ ≤ β) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * prabhakarKernel α β (-1) γ t) (Ioi 0) :=
  (integrableOn_and_integral_prabhakarKernel_neg_one hα hα1 hγ hβ hs).1

end Real

namespace LaplaceTransform

/-- Extended unilateral real Laplace transform of the causal Prabhakar kernel at $\omega = -1$:
for $0 < \alpha \le 1$, $\gamma > 0$, $\alpha\gamma \le \beta$, and every $s > 0$,
$\mathcal{L}_{\mathbb{R}}\{e_{\alpha, \beta}^\gamma(-1; \cdot)\}(s) =
s^{\alpha\gamma - \beta} (s^\alpha + 1)^{-\gamma}$. -/
theorem realLaplaceTransform_prabhakarKernel_neg_one {α β γ s : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hγ : 0 < γ) (hβ : α * γ ≤ β) (hs : 0 < s) :
    realLaplaceTransform (Real.prabhakarKernel α β (-1) γ) s =
      s ^ (α * γ - β) * (s ^ α + 1) ^ (-γ) := by
  rw [realLaplaceTransform_def]
  exact (Real.integrableOn_and_integral_prabhakarKernel_neg_one hα hα1 hγ hβ hs).2

end LaplaceTransform

namespace Real

private lemma exp_neg_one_le_Gamma_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    Real.exp (-1) ≤ Real.Gamma u := by
  have hu0 : 0 < u := by linarith
  rw [Real.Gamma_eq_integral hu0]
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) :=
    integrableOn_exp_neg_Ioi 1
  have hint_gam : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (u - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hu0
  calc Real.exp (-1)
      = ∫ t in Ioi (1 : ℝ), Real.exp (-t) := (integral_exp_neg_Ioi 1).symm
    _ ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (u - 1) := by
        refine setIntegral_mono_on hint_exp (hint_gam.mono_set (Ioi_subset_Ioi zero_le_one))
          measurableSet_Ioi fun t ht ↦ ?_
        have ht1 : 1 ≤ t := (mem_Ioi.mp ht).le
        have hpow : 1 ≤ t ^ (u - 1) := Real.one_le_rpow ht1 (sub_nonneg.mpr hu)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-t)).le
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (u - 1) := by
        refine setIntegral_mono_set hint_gam ?_ (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)

private lemma inv_Gamma_le_mul_exp_one {β : ℝ} (hβ : 0 < β) :
    (Real.Gamma β)⁻¹ ≤ β * Real.exp 1 := by
  have hexp_inv : (Real.exp (-1))⁻¹ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
  rcases le_or_gt 1 β with h1 | h1
  · have hle : (Real.Gamma β)⁻¹ ≤ Real.exp 1 := by
      rw [← hexp_inv]
      exact inv_anti₀ (Real.exp_pos _) (exp_neg_one_le_Gamma_of_one_le h1)
    exact hle.trans (le_mul_of_one_le_left (Real.exp_pos 1).le h1)
  · have h1' : 1 ≤ β + 1 := by linarith
    have hle : (Real.Gamma (β + 1))⁻¹ ≤ Real.exp 1 := by
      rw [← hexp_inv]
      exact inv_anti₀ (Real.exp_pos _) (exp_neg_one_le_Gamma_of_one_le h1')
    have heq : (Real.Gamma β)⁻¹ = β * (Real.Gamma (β + 1))⁻¹ := by
      rw [Real.Gamma_add_one hβ.ne', mul_inv]
      field_simp [hβ.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hle hβ.le

/-- Uniform algebraic decay bound for $0 < \alpha \le 1$, $\gamma > 0$, $\alpha\gamma \le \beta$,
and all $x \ge 0$: $E_{\alpha, \beta}^\gamma(-x) \le \beta \mathrm{e} (1 + x)^{-\gamma}$. -/
theorem prabhakar_neg_le_mul_one_add_rpow_neg {α β γ x : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hγ : 0 < γ) (hβ : α * γ ≤ β) (hx : 0 ≤ x) :
    prabhakar α β γ (-x) ≤ β * Real.exp 1 * (1 + x) ^ (-γ) := by
  have hβpos : 0 < β := by nlinarith
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [neg_zero, prabhakar_zero, add_zero, Real.one_rpow, mul_one]
    exact inv_Gamma_le_mul_exp_one hβpos
  · set T : ℝ := x ^ (1 / α)
    have hT_pos : 0 < T := Real.rpow_pos_of_pos hx_pos (1 / α)
    have hTα : T ^ α = x := by
      dsimp only [T]
      rw [← Real.rpow_mul hx_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    set s : ℝ := 1 / T
    have hs_pos : 0 < s := one_div_pos.mpr hT_pos
    have hlap := integrableOn_and_integral_prabhakarKernel_neg_one hα hα1 hγ hβ hs_pos
    have hint : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-s * t) * prabhakarKernel α β (-1) γ t) (Ioi 0) := hlap.1
    have hlap_eq : prabhakarMonoLaplace α β γ s = T ^ β * (1 + x) ^ (-γ) := by
      dsimp only [prabhakarMonoLaplace]
      have hs_inv : s = T⁻¹ := one_div T
      have h1 : s ^ (α * γ - β) = T ^ β * x ^ (-γ) := by
        rw [hs_inv, Real.inv_rpow hT_pos.le, ← Real.rpow_neg hT_pos.le,
          show -(α * γ - β) = β + -(α * γ) by ring, Real.rpow_add hT_pos]
        congr 1
        rw [← hTα, ← Real.rpow_mul hT_pos.le, mul_neg]
      have h2 : (s ^ α + 1) ^ (-γ) = (1 + x) ^ (-γ) * x ^ γ := by
        have hsα : s ^ α = x⁻¹ := by
          rw [hs_inv, Real.inv_rpow hT_pos.le, hTα]
        have hx1 : 0 < 1 + x := by linarith
        have hadd : x⁻¹ + 1 = (1 + x) / x := by field_simp [hx_pos.ne']
        rw [hsα, hadd, Real.div_rpow hx1.le hx_pos.le, Real.rpow_neg hx_pos.le, div_inv_eq_mul]
      rw [h1, h2]
      have hxγ : x ^ (-γ) * x ^ γ = 1 := by
        rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
      linear_combination T ^ β * (1 + x) ^ (-γ) * hxγ
    have hmono_set : (∫ t in Ioo 0 T, Real.exp (-s * t) * prabhakarKernel α β (-1) γ t) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * prabhakarKernel α β (-1) γ t := by
      refine setIntegral_mono_set hint ?_ (Eventually.of_forall Ioo_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.exp_pos _).le
        (prabhakarKernel_neg_one_nonneg hα hα1 hγ hβ (mem_Ioi.mp ht))
    let c : ℝ := (Real.exp 1)⁻¹ * prabhakar α β γ (-x)
    have hint_pow : IntegrableOn (fun t : ℝ ↦ c * t ^ (β - 1)) (Ioo 0 T) := by
      have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (β - 1)) volume 0 T :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β - 1)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT_pos.le).mp hi).const_mul c
    have hlow : (∫ t in Ioo 0 T, c * t ^ (β - 1)) ≤
        ∫ t in Ioo 0 T, Real.exp (-s * t) * prabhakarKernel α β (-1) γ t := by
      refine setIntegral_mono_on hint_pow (hint.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo
        fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1
      have htT : t < T := ht.2
      have hexp_le : (Real.exp 1)⁻¹ ≤ Real.exp (-s * t) := by
        rw [← Real.exp_neg]
        refine Real.exp_le_exp.mpr ?_
        have hst : s * t ≤ 1 := by
          dsimp only [s]
          rw [one_div_mul_eq_div, div_le_one hT_pos]
          exact htT.le
        linarith
      have htα_le : t ^ α ≤ x := by
        rw [← hTα]
        exact Real.rpow_le_rpow ht0.le htT.le hα.le
      have hprab_le : prabhakar α β γ (-x) ≤ prabhakar α β γ (-t ^ α) :=
        antitoneOn_prabhakar_neg hα hα1 hγ hβ (mem_Ici.mpr (Real.rpow_nonneg ht0.le α))
          (mem_Ici.mpr hx_pos.le) htα_le
      have hprab_nn : 0 ≤ prabhakar α β γ (-x) :=
        prabhakar_neg_nonneg hα hα1 hγ hβ hx_pos.le
      rw [prabhakarKernel_def, neg_one_mul]
      calc c * t ^ (β - 1)
          = (Real.exp 1)⁻¹ * prabhakar α β γ (-x) * t ^ (β - 1) := rfl
        _ ≤ Real.exp (-s * t) * prabhakar α β γ (-t ^ α) * t ^ (β - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
            exact mul_le_mul hexp_le hprab_le hprab_nn (Real.exp_pos _).le
        _ = Real.exp (-s * t) * (t ^ (β - 1) * prabhakar α β γ (-t ^ α)) := by ring
    have hint_pow_val : ∫ t in Ioo 0 T, c * t ^ (β - 1) = c * (T ^ β / β) := by
      rw [MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hT_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < β - 1)),
        sub_add_cancel, Real.zero_rpow hβpos.ne', sub_zero]
    have hmain : c * (T ^ β / β) ≤ T ^ β * (1 + x) ^ (-γ) := by
      calc c * (T ^ β / β) = ∫ t in Ioo 0 T, c * t ^ (β - 1) := hint_pow_val.symm
        _ ≤ ∫ t in Ioo 0 T, Real.exp (-s * t) * prabhakarKernel α β (-1) γ t := hlow
        _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * prabhakarKernel α β (-1) γ t := hmono_set
        _ = T ^ β * (1 + x) ^ (-γ) := by rw [hlap.2, hlap_eq]
    have hTβ_pos : 0 < T ^ β := Real.rpow_pos_of_pos hT_pos β
    have hdiv : c / β ≤ (1 + x) ^ (-γ) := by
      refine le_of_mul_le_mul_left ?_ hTβ_pos
      linarith [show T ^ β * (c / β) = c * (T ^ β / β) by ring]
    dsimp only [c] at hdiv
    rw [inv_mul_eq_div, div_div, div_le_iff₀ (mul_pos (Real.exp_pos 1) hβpos)] at hdiv
    calc prabhakar α β γ (-x) ≤ (1 + x) ^ (-γ) * (Real.exp 1 * β) := hdiv
      _ = β * Real.exp 1 * (1 + x) ^ (-γ) := by ring

/-- Asymptotic vanishing $\lim_{x \to \infty} E_{\alpha, \beta}^\gamma(-x) = 0$ for
$0 < \alpha \le 1$, $\gamma > 0$, and $\alpha\gamma \le \beta$. -/
theorem tendsto_prabhakar_neg_atTop {α β γ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ)
    (hβ : α * γ ≤ β) : Tendsto (fun x : ℝ ↦ prabhakar α β γ (-x)) atTop (𝓝 0) := by
  have hup : Tendsto (fun x : ℝ ↦ β * Real.exp 1 * (1 + x) ^ (-γ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ (1 + x) ^ (-γ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hγ).comp (tendsto_const_nhds.add_atTop tendsto_id)
    simpa only [mul_zero] using hpow.const_mul (β * Real.exp 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact prabhakar_neg_nonneg hα hα1 hγ hβ hx
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact prabhakar_neg_le_mul_one_add_rpow_neg hα hα1 hγ hβ hx

private lemma ascPochhammer_eval_two (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, show n + 1 + 1 = (n + 1) + 1 from rfl,
      Nat.factorial_succ (n + 1), Nat.cast_mul]
    push_cast
    ring

/-- Prabhakar-to-Mittag-Leffler shift identity $\alpha E_{\alpha, \alpha + 1}^2(x) =
E_{\alpha, \alpha}(x)$ for $\alpha > 0$ and all $x \in \mathbb{R}$. -/
theorem prabhakar_shift_eq_mittagLeffler {α : ℝ} (hα : 0 < α) (x : ℝ) :
    α * prabhakar α (α + 1) 2 x = mittagLeffler α α x := by
  have hs := (hasSum_prabhakar hα (α + 1) 2 x).mul_left α
  refine hs.unique ((hasSum_mittagLeffler hα α x).congr_fun fun n ↦ ?_)
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hαn1 : α * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hG : Real.Gamma (α * (n : ℝ) + (α + 1)) =
      α * ((n : ℝ) + 1) * Real.Gamma (α * (n : ℝ) + α) := by
    rw [show α * (n : ℝ) + (α + 1) = α * ((n : ℝ) + 1) + 1 by ring,
      Real.Gamma_add_one hαn1, show α * ((n : ℝ) + 1) = α * (n : ℝ) + α by ring]
  have hG_ne : Real.Gamma (α * (n : ℝ) + α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [ascPochhammer_eval_two n, Nat.factorial_succ, Nat.cast_mul, hG]
  push_cast
  field_simp [hα.ne', hfac, hG_ne, (by positivity : (n : ℝ) + 1 ≠ 0)]

/-! ### Positive and Sharpness Witnesses -/

/-- Positive complete-monotonicity witness at $\alpha = \tfrac{1}{2}$, $\beta = 1$, $\gamma = 2$
(equality case $\alpha\gamma = \beta$): $x \mapsto E_{1/2, 1}^2(-x)$ is completely monotone on
$[0, \infty)$. -/
theorem isCompletelyMonotone_prabhakar_neg_half :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ prabhakar (1 / 2) 1 2 (-x)) :=
  isCompletelyMonotone_prabhakar_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Closed form $E_{1, 1}^2(x) = (1 + x)\mathrm{e}^x$ for all $x \in \mathbb{R}$. -/
theorem prabhakar_one_one_two_eq (x : ℝ) : prabhakar 1 1 2 x = (1 + x) * Real.exp x := by
  have hexp : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable x).hasSum
  have htail : HasSum (fun n : ℕ ↦ (n : ℝ) * (x ^ n / (n.factorial : ℝ))) (x * Real.exp x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine (hexp.mul_left x).congr_fun fun n ↦ ?_
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp [hfac, (by positivity : (n : ℝ) + 1 ≠ 0)]
  have hsum : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * (x ^ n / (n.factorial : ℝ)))
      ((1 + x) * Real.exp x) := by
    have hadd := htail.add hexp
    rw [show (1 + x) * Real.exp x = x * Real.exp x + Real.exp x by ring]
    refine hadd.congr_fun fun n ↦ ?_
    ring
  refine ((hasSum_prabhakar zero_lt_one 1 2 x).congr_fun fun n ↦ ?_).unique hsum
  rw [ascPochhammer_eval_two n, one_mul, show (n : ℝ) + 1 = ((n : ℕ) : ℝ) + 1 by rfl,
    Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast
  field_simp [hfac]

/-- Sharpness witness for $\alpha\gamma \le \beta$: at $\alpha = 1$, $\beta = 1$, $\gamma = 2$
(where $0 < \alpha \le 1$ and $\gamma > 0$, but $\alpha\gamma = 2 > 1 = \beta$),
$E_{1, 1}^2(-2) = -\mathrm{e}^{-2} < 0$, so $x \mapsto E_{1, 1}^2(-x)$ is not completely
monotone on $[0, \infty)$. -/
theorem not_isCompletelyMonotone_prabhakar_neg_one_one_two :
    ¬ TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ prabhakar 1 1 2 (-x)) := by
  intro hcm
  have hnn := hcm.nonneg (by norm_num : (0 : ℝ) ≤ 2)
  rw [prabhakar_one_one_two_eq] at hnn
  have hneg : (1 + (-2 : ℝ)) * Real.exp (-2) < 0 := by
    have hexp : 0 < Real.exp (-2) := Real.exp_pos (-2)
    linarith
  linarith

end Real
