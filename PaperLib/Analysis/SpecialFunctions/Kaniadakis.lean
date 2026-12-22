module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Kaniadakis $\kappa$-Deformed Special Functions and Algebra

This module formalizes the one-parameter Kaniadakis $\kappa$-deformation of the exponential,
logarithmic, algebraic, and integral calculus on $\mathbb{R}$, extended continuously at
$\kappa = 0$ to the standard exponential, natural logarithm, and Euclidean operations:

1. **$\kappa$-numbers and dual $\kappa$-numbers**:
   $x_{\{\kappa\}} = \kappa^{-1}\mathrm{arsinh}(\kappa x)$ (`Real.kNum`) and
   $u^{\{\kappa\}} = \kappa^{-1}\sinh(\kappa u)$ (`Real.kDualNum`), forming
   mutually inverse smooth order-isomorphisms and homeomorphisms of $\mathbb{R}$, with derivatives
   $(1 + \kappa^2 x^2)^{-1/2}$ and $\cosh(\kappa u) = \sqrt{1 + \kappa^2 (u^{\{\kappa\}})^2}$
   and limits $x_{\{\kappa\}} \to x$, $u^{\{\kappa\}} \to u$ as $\kappa \to 0$.
2. **$\kappa$-exponential and $\kappa$-logarithm**:
   $\exp_\kappa(x) = \exp(x_{\{\kappa\}}) = (\sqrt{1 + \kappa^2 x^2} + \kappa x)^{1/\kappa}$
   (`Real.kExp`) and $\ln_\kappa(x) = (\ln x)^{\{\kappa\}} = (x^\kappa - x^{-\kappa})/(2\kappa)$
   (`Real.kLog`), mutually inverse on $\mathbb{R}$ and $(0, \infty)$, with exact first and
   second derivatives, measurability, power scaling, polynomial growth bounds, symmetric integral
   representation, $\kappa \to 0$ limits, small-argument comparison at $0$ and $1$, and power-law
   tail asymptotics as $x \to \pm \infty$ and $x \to 0^+$.
3. **$\kappa$-deformed arithmetic and $\kappa$-integral substitution**:
   $x \oplus_\kappa y = x\sqrt{1 + \kappa^2 y^2} + y\sqrt{1 + \kappa^2 x^2}$ (`Real.kAdd`) and
   $x \otimes_\kappa y = (x_{\{\kappa\}} y_{\{\kappa\}})^{\{\kappa\}}$ (`Real.kMul`), satisfying
   commutative ring laws transported by `Real.kNumEquiv`, the exponential homomorphism law
   $\exp_\kappa(x \oplus_\kappa y) = \exp_\kappa(x)\exp_\kappa(y)$, and the $\kappa$-differential
   substitution rule $\int_a^b f(x)\,(1 + \kappa^2 x^2)^{-1/2}\,\mathrm{d}x =
   \int_{a_{\{\kappa\}}}^{b_{\{\kappa\}}} f(u^{\{\kappa\}})\,\mathrm{d}u$.
4. **$\kappa$-Taylor polynomials and Taylor series**:
   Kaniadakis Taylor polynomials $P_n(\kappa)$ (`Real.kExpPoly`), exact higher derivatives
   $\exp_\kappa^{(n)}(0) = P_n(\kappa)$ (`Real.iteratedDeriv_kExp_zero`) via the second-order
   ODE $(1 + \kappa^2 x^2) E''(x) + \kappa^2 x E'(x) = E(x)$, and convergence of the Taylor
   series $\sum_{n=0}^\infty \frac{P_n(\kappa)}{n!} x^n = \exp_\kappa(x)$ for
   $(\kappa x)^2 < 1$ (`Real.hasSum_kExp`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Real.kNum`, `Real.kDualNum`, `Real.kNumEquiv`, `Real.kNumOrderIso`, `Real.kNumHomeomorph`,
  `Real.hasDerivAt_kNum`, `Real.hasDerivAt_kDualNum`, `Real.tendsto_kNum_param_zero`,
  `Real.tendsto_kDualNum_param_zero`: Kaniadakis $\kappa$-numbers and their duals.
* `Real.kExp`, `Real.kExp_eq_rpow`, `Real.kExp_pos`, `Real.kExp_neg`, `Real.range_kExp`,
  `Real.hasDerivAt_kExp`, `Real.deriv_kExp`, `Real.hasDerivAt_deriv_kExp`,
  `Real.hasDerivAt_kExp_neg`, `Real.measurable_kExp`, `Real.kExp_rpow`, `Real.kExp_pow`,
  `Real.kExp_le_two_rpow`, `Real.tendsto_kExp_atTop`, `Real.tendsto_kExp_atBot`,
  `Real.tendsto_kExp_param_zero`, `Real.tendsto_kExp_div_exp_zero`,
  `Real.tendsto_kExp_div_rpow_atTop`, `Real.tendsto_kExp_div_rpow_atBot`: the $\kappa$-exponential
  and its calculus and asymptotic properties.
* `Real.kLog`, `Real.kLog_eq_rpow_div`, `Real.kLog_inv`, `Real.kLog_kExp`, `Real.kExp_kLog`,
  `Real.kLog_eq_iff`, `Real.kLog_le_iff`, `Real.le_kLog_iff`, `Real.hasDerivAt_kLog`,
  `Real.deriv_kLog`, `Real.contDiffOn_kLog`, `Real.measurable_kLog`,
  `Real.kLog_eq_half_integral`, `Real.tendsto_kLog_param_zero`, `Real.tendsto_kLog_div_log_one`,
  `Real.tendsto_kLog_atTop`, `Real.tendsto_kLog_nhdsGT_zero`, `Real.tendsto_kLog_atTop_atTop`,
  `Real.tendsto_kLog_nhdsGT_zero_atBot`: the $\kappa$-logarithm.
* `Real.kAdd`, `Real.kAdd_eq_sqrt`, `Real.kMul`, `Real.kExp_kAdd`, `Real.kLog_mul`,
  `Real.intervalIntegral_div_sqrt_eq_kNum_sub`, `Real.intervalIntegral_mul_div_sqrt_eq`:
  $\kappa$-algebra operations and $\kappa$-integral change of variables.
* `Real.kExpPoly`, `Real.kExpPoly_def`, `Real.kExpPoly_zero`, `Real.kExpPoly_one`,
  `Real.kExpPoly_two`, `Real.kExpPoly_zero_param`, `Real.kExpPoly_add_two`,
  `Real.iteratedDeriv_kExp_zero`, `Real.hasSum_kExp`: Kaniadakis Taylor polynomials and series.

## References

* G. Kaniadakis, *Non-linear kinetics underlying generalized statistics*, Physica A **296**
  (2001), 405–425, doi:10.1016/S0378-4371(01)00184-4.
* G. Kaniadakis, *Statistical mechanics in the context of special relativity*, Phys. Rev. E **66**
  (2002), 056125, doi:10.1103/PhysRevE.66.056125.
* G. Kaniadakis, *Statistical mechanics in the context of special relativity. II*, Phys. Rev. E
  **72** (2005), 036108, doi:10.1103/PhysRevE.72.036108.
* Rohan Bolle, Ibrahim Jarra, Jeffery A. Secrest, *An Exposition on the Kaniadakis
  \kappa-Deformed Decay Differential Equation*, arXiv:2409.16372 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set
open scoped Nat Topology intervalIntegral ContDiff

namespace Real

/-! ### 1. Kaniadakis $\kappa$-Numbers and Dual $\kappa$-Numbers -/

/-- The Kaniadakis $\kappa$-number $x_{\{\kappa\}} = \kappa^{-1}\mathrm{arsinh}(\kappa x)$ for
$\kappa \ne 0$, extended continuously at $\kappa = 0$ by $x_{\{0\}} = x$. -/
@[expose]
noncomputable def kNum (κ x : ℝ) : ℝ :=
  if κ = 0 then x else arsinh (κ * x) / κ

/-- Function-level unfolding of `Real.kNum`. -/
theorem kNum_def (κ : ℝ) :
    kNum κ = fun x ↦ if κ = 0 then x else arsinh (κ * x) / κ :=
  rfl

/-- At $\kappa = 0$, $x_{\{0\}} = x$. -/
@[simp]
theorem kNum_zero_param (x : ℝ) : kNum 0 x = x := by
  simp [kNum_def]

/-- At $x = 0$, $0_{\{\kappa\}} = 0$. -/
@[simp]
theorem kNum_zero (κ : ℝ) : kNum κ 0 = 0 := by
  by_cases hκ : κ = 0 <;> simp [kNum_def, hκ]

/-- Evenness in the deformation parameter: $x_{\{-\kappa\}} = x_{\{\kappa\}}$. -/
@[simp]
theorem kNum_neg_param (κ x : ℝ) : kNum (-κ) x = kNum κ x := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kNum_def, hκ, neg_mul, arsinh_neg, neg_div_neg_eq]

/-- Oddness in the argument: $(-x)_{\{\kappa\}} = -x_{\{\kappa\}}$. -/
@[simp]
theorem kNum_neg (κ x : ℝ) : kNum κ (-x) = -kNum κ x := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kNum_def, hκ, mul_neg, arsinh_neg, neg_div]

/-- The dual Kaniadakis $\kappa$-number $u^{\{\kappa\}} = \kappa^{-1}\sinh(\kappa u)$ for
$\kappa \ne 0$, extended continuously at $\kappa = 0$ by $u^{\{0\}} = u$. -/
@[expose]
noncomputable def kDualNum (κ u : ℝ) : ℝ :=
  if κ = 0 then u else sinh (κ * u) / κ

/-- Function-level unfolding of `Real.kDualNum`. -/
theorem kDualNum_def (κ : ℝ) :
    kDualNum κ = fun u ↦ if κ = 0 then u else sinh (κ * u) / κ :=
  rfl

/-- At $\kappa = 0$, $u^{\{0\}} = u$. -/
@[simp]
theorem kDualNum_zero_param (u : ℝ) : kDualNum 0 u = u := by
  simp [kDualNum_def]

/-- At $u = 0$, $0^{\{\kappa\}} = 0$. -/
@[simp]
theorem kDualNum_zero (κ : ℝ) : kDualNum κ 0 = 0 := by
  by_cases hκ : κ = 0 <;> simp [kDualNum_def, hκ]

/-- Evenness in the deformation parameter: $u^{\{-\kappa\}} = u^{\{\kappa\}}$. -/
@[simp]
theorem kDualNum_neg_param (κ u : ℝ) : kDualNum (-κ) u = kDualNum κ u := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kDualNum_def, hκ, neg_mul, sinh_neg, neg_div_neg_eq]

/-- Oddness in the argument: $(-u)^{\{\kappa\}} = -u^{\{\kappa\}}$. -/
@[simp]
theorem kDualNum_neg (κ u : ℝ) : kDualNum κ (-u) = -kDualNum κ u := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kDualNum_def, hκ, mul_neg, sinh_neg, neg_div]

/-- Left inversion: $(x_{\{\kappa\}})^{\{\kappa\}} = x$. -/
@[simp]
theorem kDualNum_kNum (κ x : ℝ) : kDualNum κ (kNum κ x) = x := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kDualNum_def, kNum_def, hκ, mul_div_cancel₀ _ hκ, sinh_arsinh]

/-- Right inversion: $(u^{\{\kappa\}})_{\{\kappa\}} = u$. -/
@[simp]
theorem kNum_kDualNum (κ u : ℝ) : kNum κ (kDualNum κ u) = u := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kDualNum_def, kNum_def, hκ, mul_div_cancel₀ _ hκ, arsinh_sinh]

/-- Equivalence `ℝ ≃ ℝ` pairing `kNum κ` and `kDualNum κ`. -/
noncomputable def kNumEquiv (κ : ℝ) : ℝ ≃ ℝ where
  toFun := kNum κ
  invFun := kDualNum κ
  left_inv := kDualNum_kNum κ
  right_inv := kNum_kDualNum κ

/-- Pointwise evaluation of `Real.kNumEquiv`. -/
@[simp]
theorem kNumEquiv_apply (κ x : ℝ) : kNumEquiv κ x = kNum κ x := by rfl

/-- Pointwise inverse evaluation of `Real.kNumEquiv`. -/
@[simp]
theorem kNumEquiv_symm_apply (κ u : ℝ) : (kNumEquiv κ).symm u = kDualNum κ u := by rfl

private lemma kNum_strictMono_pos {κ : ℝ} (hκ : 0 < κ) : StrictMono (kNum κ) := by
  intro x y hxy
  simp only [kNum_def, hκ.ne', ↓reduceIte]
  exact div_lt_div_of_pos_right (arsinh_lt_arsinh.mpr (mul_lt_mul_of_pos_left hxy hκ)) hκ

/-- Strict monotonicity of $x \mapsto x_{\{\kappa\}}$ on $\mathbb{R}$. -/
theorem strictMono_kNum (κ : ℝ) : StrictMono (kNum κ) := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · intro x y hxy
    rw [← kNum_neg_param κ x, ← kNum_neg_param κ y]
    exact kNum_strictMono_pos (neg_pos.mpr hκ) hxy
  · intro x y hxy
    simpa only [kNum_zero_param] using hxy
  · exact kNum_strictMono_pos hκ

private lemma kDualNum_strictMono_pos {κ : ℝ} (hκ : 0 < κ) : StrictMono (kDualNum κ) := by
  intro u v huv
  simp only [kDualNum_def, hκ.ne', ↓reduceIte]
  exact div_lt_div_of_pos_right (sinh_strictMono (mul_lt_mul_of_pos_left huv hκ)) hκ

/-- Strict monotonicity of $u \mapsto u^{\{\kappa\}}$ on $\mathbb{R}$. -/
theorem strictMono_kDualNum (κ : ℝ) : StrictMono (kDualNum κ) := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · intro u v huv
    rw [← kDualNum_neg_param κ u, ← kDualNum_neg_param κ v]
    exact kDualNum_strictMono_pos (neg_pos.mpr hκ) huv
  · intro u v huv
    simpa only [kDualNum_zero_param] using huv
  · exact kDualNum_strictMono_pos hκ

/-- Order isomorphism `ℝ ≃o ℝ` pairing `kNum κ` and `kDualNum κ`. -/
noncomputable def kNumOrderIso (κ : ℝ) : ℝ ≃o ℝ where
  toEquiv := kNumEquiv κ
  map_rel_iff' := (strictMono_kNum κ).le_iff_le

/-- Pointwise evaluation of `Real.kNumOrderIso`. -/
@[simp]
theorem kNumOrderIso_apply (κ x : ℝ) : kNumOrderIso κ x = kNum κ x := by rfl

/-- Pointwise inverse evaluation of `Real.kNumOrderIso`. -/
@[simp]
theorem kNumOrderIso_symm_apply (κ u : ℝ) : (kNumOrderIso κ).symm u = kDualNum κ u := by rfl

/-- Continuity of $x \mapsto x_{\{\kappa\}}$ on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_kNum (κ : ℝ) : Continuous (kNum κ) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kNum 0 = id := by ext x; simp
    rw [hfun]
    exact continuous_id
  · have hfun : kNum κ = fun x ↦ arsinh (κ * x) / κ := by
      ext x; simp [kNum_def, hκ]
    rw [hfun]
    exact (continuous_arsinh.comp (continuous_const.mul continuous_id)).div_const κ

/-- Continuity of $u \mapsto u^{\{\kappa\}}$ on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_kDualNum (κ : ℝ) : Continuous (kDualNum κ) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kDualNum 0 = id := by ext u; simp
    rw [hfun]
    exact continuous_id
  · have hfun : kDualNum κ = fun u ↦ sinh (κ * u) / κ := by
      ext u; simp [kDualNum_def, hκ]
    rw [hfun]
    exact (continuous_sinh.comp (continuous_const.mul continuous_id)).div_const κ

/-- Smoothness ($C^n$, including $n = \omega$) of $x \mapsto x_{\{\kappa\}}$. -/
@[fun_prop]
theorem contDiff_kNum (κ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (kNum κ) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kNum 0 = id := by ext x; simp
    rw [hfun]
    exact contDiff_id
  · have hfun : kNum κ = fun x ↦ arsinh (κ * x) / κ := by
      ext x; simp [kNum_def, hκ]
    rw [hfun]
    exact (contDiff_arsinh.comp (contDiff_const.mul contDiff_id)).div_const κ

/-- Smoothness ($C^n$, including $n = \omega$) of $u \mapsto u^{\{\kappa\}}$. -/
@[fun_prop]
theorem contDiff_kDualNum (κ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (kDualNum κ) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kDualNum 0 = id := by ext u; simp
    rw [hfun]
    exact contDiff_id
  · have hfun : kDualNum κ = fun u ↦ sinh (κ * u) / κ := by
      ext u; simp [kDualNum_def, hκ]
    rw [hfun]
    exact ((contDiff_const.mul contDiff_id).sinh).div_const κ

/-- Homeomorphism `ℝ ≃ₜ ℝ` pairing `kNum κ` and `kDualNum κ`. -/
noncomputable def kNumHomeomorph (κ : ℝ) : ℝ ≃ₜ ℝ where
  toEquiv := kNumEquiv κ
  continuous_toFun := continuous_kNum κ
  continuous_invFun := continuous_kDualNum κ

/-- Pointwise evaluation of `Real.kNumHomeomorph`. -/
@[simp]
theorem kNumHomeomorph_apply (κ x : ℝ) : kNumHomeomorph κ x = kNum κ x := by rfl

/-- Pointwise inverse evaluation of `Real.kNumHomeomorph`. -/
@[simp]
theorem kNumHomeomorph_symm_apply (κ u : ℝ) : (kNumHomeomorph κ).symm u = kDualNum κ u := by rfl

/-- Hyperbolic identity $\sqrt{1 + \kappa^2 (u^{\{\kappa\}})^2} = \cosh(\kappa u)$. -/
theorem sqrt_one_add_sq_kDualNum (κ u : ℝ) :
    √(1 + κ ^ 2 * kDualNum κ u ^ 2) = cosh (κ * u) := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · have hsq : κ ^ 2 * kDualNum κ u ^ 2 = sinh (κ * u) ^ 2 := by
      simp only [kDualNum_def, hκ, ↓reduceIte]
      field_simp [hκ]
    rw [hsq, ← cosh_sq' (κ * u), sqrt_sq (cosh_pos _).le]

/-- Derivative of the $\kappa$-number: $\frac{\mathrm{d}}{\mathrm{d}x} x_{\{\kappa\}} =
(1 + \kappa^2 x^2)^{-1/2}$. -/
theorem hasDerivAt_kNum (κ x : ℝ) :
    HasDerivAt (kNum κ) (1 / √(1 + κ ^ 2 * x ^ 2)) x := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kNum 0 = fun t ↦ t := by ext t; simp
    rw [hfun]
    simpa using hasDerivAt_id' x
  · have hmul : HasDerivAt (fun t ↦ κ * t) κ x := by
      simpa using (hasDerivAt_id' x).const_mul κ
    have hdiv := (hmul.arsinh).div_const κ
    have hfun : (fun t ↦ arsinh (κ * t) / κ) = kNum κ := by
      ext t; simp [kNum_def, hκ]
    rw [hfun] at hdiv
    refine hdiv.congr_deriv ?_
    simp only [smul_eq_mul]
    rw [show 1 + (κ * x) ^ 2 = 1 + κ ^ 2 * x ^ 2 by ring]
    field_simp [hκ]

/-- Derivative of the dual $\kappa$-number: $\frac{\mathrm{d}}{\mathrm{d}u} u^{\{\kappa\}} =
\cosh(\kappa u)$. -/
theorem hasDerivAt_kDualNum (κ u : ℝ) :
    HasDerivAt (kDualNum κ) (cosh (κ * u)) u := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kDualNum 0 = fun t ↦ t := by ext t; simp
    rw [hfun]
    simpa using hasDerivAt_id' u
  · have hmul : HasDerivAt (fun t ↦ κ * t) κ u := by
      simpa using (hasDerivAt_id' u).const_mul κ
    have hdiv := (hmul.sinh).div_const κ
    have hfun : (fun t ↦ sinh (κ * t) / κ) = kDualNum κ := by
      ext t; simp [kDualNum_def, hκ]
    rw [hfun] at hdiv
    refine hdiv.congr_deriv ?_
    field_simp [hκ]

/-- Classical limit $\lim_{\kappa \to 0} x_{\{\kappa\}} = x$. -/
theorem tendsto_kNum_param_zero (x : ℝ) :
    Tendsto (fun κ ↦ kNum κ x) (𝓝 0) (𝓝 x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hslope : Tendsto (fun z : ℝ ↦ arsinh z / z) (𝓝[≠] 0) (𝓝 1) := by
      have hs := (hasDerivAt_arsinh 0).tendsto_slope
      have hfun : slope arsinh 0 = fun z ↦ arsinh z / z := by
        ext z; simp [slope_def_field, arsinh_zero]
      rw [hfun] at hs
      simpa using hs
    have hprod : Tendsto (fun κ : ℝ ↦ κ * x) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Tendsto (fun κ : ℝ ↦ κ * x) (𝓝 0) (𝓝 (0 * x)) :=
          (continuous_id.mul_const x).tendsto 0
        rw [zero_mul] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with κ hκ
        exact mul_ne_zero hκ hx
    have hlim : Tendsto (fun κ : ℝ ↦ arsinh (κ * x) / (κ * x) * x) (𝓝[≠] 0) (𝓝 (1 * x)) :=
      (hslope.comp hprod).mul_const x
    rw [one_mul] at hlim
    have heq : (fun κ ↦ kNum κ x) =ᶠ[𝓝[≠] 0] fun κ ↦ arsinh (κ * x) / (κ * x) * x := by
      filter_upwards [self_mem_nhdsWithin] with κ hκ
      have hk : κ ≠ 0 := hκ
      simp only [kNum_def, hk, ↓reduceIte]
      field_simp [hk, hx]
    have hcw : ContinuousWithinAt (fun κ ↦ kNum κ x) {0}ᶜ 0 := by
      rw [ContinuousWithinAt, kNum_zero_param]
      exact hlim.congr' heq.symm
    have hca : ContinuousAt (fun κ ↦ kNum κ x) 0 := continuousWithinAt_compl_self.mp hcw
    simpa [ContinuousAt] using hca.tendsto

private lemma tendsto_sinh_div_zero :
    Tendsto (fun z : ℝ ↦ sinh z / z) (𝓝[≠] 0) (𝓝 1) := by
  have hs := (hasDerivAt_sinh 0).tendsto_slope
  have hfun : slope sinh 0 = fun z ↦ sinh z / z := by
    ext z; simp [slope_def_field, sinh_zero]
  rw [hfun, cosh_zero] at hs
  exact hs

/-- Classical limit $\lim_{\kappa \to 0} u^{\{\kappa\}} = u$. -/
theorem tendsto_kDualNum_param_zero (u : ℝ) :
    Tendsto (fun κ ↦ kDualNum κ u) (𝓝 0) (𝓝 u) := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hprod : Tendsto (fun κ : ℝ ↦ κ * u) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Tendsto (fun κ : ℝ ↦ κ * u) (𝓝 0) (𝓝 (0 * u)) :=
          (continuous_id.mul_const u).tendsto 0
        rw [zero_mul] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with κ hκ
        exact mul_ne_zero hκ hu
    have hlim : Tendsto (fun κ : ℝ ↦ sinh (κ * u) / (κ * u) * u) (𝓝[≠] 0) (𝓝 (1 * u)) :=
      (tendsto_sinh_div_zero.comp hprod).mul_const u
    rw [one_mul] at hlim
    have heq : (fun κ ↦ kDualNum κ u) =ᶠ[𝓝[≠] 0] fun κ ↦ sinh (κ * u) / (κ * u) * u := by
      filter_upwards [self_mem_nhdsWithin] with κ hκ
      have hk : κ ≠ 0 := hκ
      simp only [kDualNum_def, hk, ↓reduceIte]
      field_simp [hk, hu]
    have hcw : ContinuousWithinAt (fun κ ↦ kDualNum κ u) {0}ᶜ 0 := by
      rw [ContinuousWithinAt, kDualNum_zero_param]
      exact hlim.congr' heq.symm
    have hca : ContinuousAt (fun κ ↦ kDualNum κ u) 0 := continuousWithinAt_compl_self.mp hcw
    simpa [ContinuousAt] using hca.tendsto

/-! ### 2. Kaniadakis $\kappa$-Exponential and $\kappa$-Logarithm -/

/-- The Kaniadakis $\kappa$-exponential $\exp_\kappa(x) = \exp(x_{\{\kappa\}})$, equal to
$(\sqrt{1 + \kappa^2 x^2} + \kappa x)^{1/\kappa}$ for $\kappa \ne 0$ and $\exp(x)$ at
$\kappa = 0$. -/
@[expose]
noncomputable def kExp (κ x : ℝ) : ℝ :=
  exp (kNum κ x)

/-- Function-level unfolding of `Real.kExp`. -/
theorem kExp_def (κ : ℝ) : kExp κ = fun x ↦ exp (kNum κ x) :=
  rfl

/-- At $\kappa = 0$, $\exp_0(x) = \exp(x)$. -/
@[simp]
theorem kExp_zero_param (x : ℝ) : kExp 0 x = exp x := by
  simp [kExp_def]

/-- At $x = 0$, $\exp_\kappa(0) = 1$. -/
@[simp]
theorem kExp_zero (κ : ℝ) : kExp κ 0 = 1 := by
  simp [kExp_def]

/-- Evenness in the deformation parameter: $\exp_{-\kappa}(x) = \exp_\kappa(x)$. -/
@[simp]
theorem kExp_neg_param (κ x : ℝ) : kExp (-κ) x = kExp κ x := by
  simp [kExp_def]

/-- Power representation $\exp_\kappa(x) = (\sqrt{1 + \kappa^2 x^2} + \kappa x)^{1/\kappa}$ for
$\kappa \ne 0$. -/
theorem kExp_eq_rpow {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    kExp κ x = (√(1 + κ ^ 2 * x ^ 2) + κ * x) ^ (1 / κ) := by
  have hbase : √(1 + κ ^ 2 * x ^ 2) + κ * x = exp (arsinh (κ * x)) := by
    rw [exp_arsinh, show 1 + (κ * x) ^ 2 = 1 + κ ^ 2 * x ^ 2 by ring, add_comm]
  rw [hbase, rpow_def_of_pos (exp_pos _), log_exp]
  simp [kExp_def, kNum_def, hκ, div_eq_mul_inv]

/-- Strict positivity $\exp_\kappa(x) > 0$. -/
theorem kExp_pos (κ x : ℝ) : 0 < kExp κ x :=
  exp_pos _

/-- Nonvanishing $\exp_\kappa(x) \ne 0$. -/
theorem kExp_ne_zero (κ x : ℝ) : kExp κ x ≠ 0 :=
  (kExp_pos κ x).ne'

/-- Reciprocal identity $\exp_\kappa(-x) = (\exp_\kappa(x))^{-1}$. -/
theorem kExp_neg (κ x : ℝ) : kExp κ (-x) = (kExp κ x)⁻¹ := by
  simp [kExp_def, exp_neg]

/-- Strict monotonicity of $x \mapsto \exp_\kappa(x)$ on $\mathbb{R}$. -/
theorem strictMono_kExp (κ : ℝ) : StrictMono (kExp κ) :=
  exp_strictMono.comp (strictMono_kNum κ)

/-- Continuity of $x \mapsto \exp_\kappa(x)$ on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_kExp (κ : ℝ) : Continuous (kExp κ) :=
  continuous_exp.comp (continuous_kNum κ)

/-- Smoothness ($C^n$, including $n = \omega$) of $x \mapsto \exp_\kappa(x)$. -/
@[fun_prop]
theorem contDiff_kExp (κ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (kExp κ) :=
  contDiff_exp.comp (contDiff_kNum κ)

/-- Measurability of $x \mapsto \exp_\kappa(x)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_kExp (κ : ℝ) : Measurable (kExp κ) :=
  (continuous_kExp κ).measurable

/-- Derivative of the $\kappa$-exponential: $\frac{\mathrm{d}}{\mathrm{d}x}\exp_\kappa(x) =
\frac{\exp_\kappa(x)}{\sqrt{1 + \kappa^2 x^2}}$. -/
theorem hasDerivAt_kExp (κ x : ℝ) :
    HasDerivAt (kExp κ) (kExp κ x / √(1 + κ ^ 2 * x ^ 2)) x := by
  have h := (hasDerivAt_kNum κ x).exp
  refine h.congr_deriv ?_
  rw [kExp_def, mul_one_div]

/-- Evaluation of `deriv (Real.kExp κ) x`. -/
theorem deriv_kExp (κ x : ℝ) :
    deriv (kExp κ) x = kExp κ x / √(1 + κ ^ 2 * x ^ 2) :=
  (hasDerivAt_kExp κ x).deriv

/-- Derivative of $t \mapsto \exp_\kappa(t) / \sqrt{1 + \kappa^2 t^2}$, giving the second
derivative of `Real.kExp κ`. -/
theorem hasDerivAt_deriv_kExp (κ x : ℝ) :
    HasDerivAt (fun t ↦ kExp κ t / √(1 + κ ^ 2 * t ^ 2))
      (kExp κ x * (√(1 + κ ^ 2 * x ^ 2) - κ ^ 2 * x) /
        (1 + κ ^ 2 * x ^ 2) ^ ((3 : ℝ) / 2)) x := by
  have hpos : 0 < 1 + κ ^ 2 * x ^ 2 := by positivity
  have hrpos : 0 < √(1 + κ ^ 2 * x ^ 2) := sqrt_pos.mpr hpos
  have hrad : HasDerivAt (fun t ↦ 1 + κ ^ 2 * t ^ 2) (2 * κ ^ 2 * x) x := by
    refine (((hasDerivAt_pow 2 x).const_mul (κ ^ 2)).const_add 1).congr_deriv ?_
    simp
    ring
  have hsqrt : HasDerivAt (fun t ↦ √(1 + κ ^ 2 * t ^ 2))
      (2 * κ ^ 2 * x / (2 * √(1 + κ ^ 2 * x ^ 2))) x := by
    refine ((hasDerivAt_sqrt hpos.ne').comp x hrad).congr_deriv ?_
    ring
  refine ((hasDerivAt_kExp κ x).div hsqrt hrpos.ne').congr_deriv ?_
  have hcube : (1 + κ ^ 2 * x ^ 2) ^ ((3 : ℝ) / 2) = √(1 + κ ^ 2 * x ^ 2) ^ 3 := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, rpow_mul hpos.le,
      ← sqrt_eq_rpow, rpow_natCast]
  rw [hcube]
  have hsq : √(1 + κ ^ 2 * x ^ 2) ^ 2 = 1 + κ ^ 2 * x ^ 2 := sq_sqrt hpos.le
  field_simp [hrpos.ne']

/-- Derivative of the decaying $\kappa$-exponential:
$\frac{\mathrm{d}}{\mathrm{d}x}\exp_\kappa(-x) =
-\frac{\exp_\kappa(-x)}{\sqrt{1 + \kappa^2 x^2}}$. -/
theorem hasDerivAt_kExp_neg (κ x : ℝ) :
    HasDerivAt (fun t ↦ kExp κ (-t)) (-(kExp κ (-x)) / √(1 + κ ^ 2 * x ^ 2)) x := by
  have h := (hasDerivAt_kExp κ (-x)).comp x (hasDerivAt_neg x)
  refine h.congr_deriv ?_
  simp only [neg_sq]
  ring

/-- Classical limit $\lim_{\kappa \to 0} \exp_\kappa(x) = \exp(x)$. -/
theorem tendsto_kExp_param_zero (x : ℝ) :
    Tendsto (fun κ ↦ kExp κ x) (𝓝 0) (𝓝 (exp x)) := by
  have h := (continuous_exp.tendsto x).comp (tendsto_kNum_param_zero x)
  simpa [Function.comp_def, kExp_def] using h

/-- Small-argument equivalence $\lim_{x \to 0} \exp_\kappa(x)/\exp(x) = 1$. -/
theorem tendsto_kExp_div_exp_zero (κ : ℝ) :
    Tendsto (fun x ↦ kExp κ x / exp x) (𝓝 0) (𝓝 1) := by
  have hlim := ((continuous_kExp κ).tendsto 0).div (continuous_exp.tendsto 0) (exp_pos 0).ne'
  simpa [Pi.div_def] using hlim

private lemma tendsto_sqrt_add_div_two_mul_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x : ℝ ↦ (√(1 + κ ^ 2 * x ^ 2) + κ * x) / (2 * κ * x)) atTop (𝓝 1) := by
  have hid : Tendsto (fun x : ℝ ↦ (κ * x)⁻¹ ^ 2) atTop (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ κ * x) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop hκ tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp hmul).pow 2
  have hsqrt : Tendsto (fun x : ℝ ↦ √(1 + (κ * x)⁻¹ ^ 2)) atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hid).sqrt
    simpa using h1
  have hlim : Tendsto (fun x : ℝ ↦ (√(1 + (κ * x)⁻¹ ^ 2) + 1) / 2) atTop (𝓝 1) := by
    simpa using (hsqrt.add_const 1).div_const 2
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hkx : 0 < κ * x := mul_pos hκ hx
  have hfactor : √(1 + κ ^ 2 * x ^ 2) = (κ * x) * √(1 + (κ * x)⁻¹ ^ 2) := by
    have hmul_eq : 1 + κ ^ 2 * x ^ 2 = (κ * x) ^ 2 * (1 + (κ * x)⁻¹ ^ 2) := by
      field_simp [hkx.ne']
      ring
    rw [hmul_eq, sqrt_mul (sq_nonneg _), sqrt_sq hkx.le]
  rw [hfactor]
  field_simp [hkx.ne']

/-- Right power-law tail of $\exp_\kappa(x)$ as $x \to +\infty$ for $\kappa \ne 0$:
$\exp_\kappa(x) / |2\kappa x|^{1/|\kappa|} \to 1$. -/
theorem tendsto_kExp_div_rpow_atTop {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ kExp κ x / |2 * κ * x| ^ (1 / |κ|)) atTop (𝓝 1) := by
  wlog hκ_pos : 0 < κ generalizing κ
  · have hneg : 0 < -κ := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hκ_pos) hκ)
    simpa [kExp_neg_param, abs_neg, mul_neg] using this (neg_ne_zero.mpr hκ) hneg
  have hrpow : Tendsto (fun x : ℝ ↦ ((√(1 + κ ^ 2 * x ^ 2) + κ * x) /
      (2 * κ * x)) ^ (1 / κ)) atTop (𝓝 1) := by
    have hcomp := (tendsto_sqrt_add_div_two_mul_atTop hκ_pos).rpow_const (p := 1 / κ)
      (Or.inl one_ne_zero)
    simpa only [one_rpow] using hcomp
  refine hrpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hkx : 0 < κ * x := mul_pos hκ_pos hx
  have h2kx : 0 < 2 * κ * x := by positivity
  have hnum : 0 < √(1 + κ ^ 2 * x ^ 2) + κ * x := by positivity
  rw [kExp_eq_rpow hκ_pos.ne', abs_of_pos hκ_pos, abs_of_pos h2kx,
    div_rpow hnum.le h2kx.le]

/-- Left power-law tail of $\exp_\kappa(x)$ as $x \to -\infty$ for $\kappa \ne 0$:
$\exp_\kappa(x) / |2\kappa x|^{-1/|\kappa|} \to 1$. -/
theorem tendsto_kExp_div_rpow_atBot {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ kExp κ x / |2 * κ * x| ^ (-(1 / |κ|))) atBot (𝓝 1) := by
  have htop := ((tendsto_kExp_div_rpow_atTop hκ).comp tendsto_neg_atBot_atTop).inv₀ one_ne_zero
  rw [inv_one] at htop
  refine htop.congr fun x ↦ ?_
  simp only [Function.comp_def, kExp_neg, mul_neg, abs_neg]
  rw [rpow_neg (abs_nonneg _), inv_div, div_inv_eq_mul, div_inv_eq_mul, mul_comm]

/-- Real power law $\exp_\kappa(x)^r = \exp_{\kappa / r}(r x)$ for $r \ne 0$. -/
theorem kExp_rpow (κ : ℝ) {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    kExp κ x ^ r = kExp (κ / r) (r * x) := by
  by_cases hκ : κ = 0
  · subst hκ
    rw [zero_div, kExp_zero_param, kExp_zero_param, ← exp_mul, mul_comm x r]
  · have hkr : κ / r ≠ 0 := div_ne_zero hκ hr
    simp only [kExp_def, kNum_def, hκ, hkr, ↓reduceIte, ← exp_mul]
    congr 1
    rw [show κ / r * (r * x) = κ * x by field_simp [hr]]
    field_simp [hκ, hr]

/-- Natural power law $\exp_\kappa(x)^n = \exp_{\kappa / n}(n x)$ for $n \ne 0$. -/
theorem kExp_pow (κ : ℝ) {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    kExp κ x ^ n = kExp (κ / n) (n * x) := by
  rw [← rpow_natCast]
  exact kExp_rpow κ (Nat.cast_ne_zero.mpr hn) x

private lemma sqrt_one_add_sq_add_pos (κ x : ℝ) : 0 < √(1 + κ ^ 2 * x ^ 2) + κ * x := by
  have hbase : √(1 + κ ^ 2 * x ^ 2) + κ * x = exp (arsinh (κ * x)) := by
    rw [exp_arsinh, show 1 + (κ * x) ^ 2 = 1 + κ ^ 2 * x ^ 2 by ring, add_comm]
  rw [hbase]
  exact exp_pos _

/-- Polynomial growth bound $\exp_\kappa(x) \le 2^{1/\kappa}(1 + \kappa^2 x^2)^{1/(2\kappa)}$
for $\kappa > 0$. -/
theorem kExp_le_two_rpow {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    kExp κ x ≤ 2 ^ (1 / κ) * (1 + κ ^ 2 * x ^ 2) ^ (1 / (2 * κ)) := by
  rw [kExp_eq_rpow hκ.ne']
  have hpos : 0 < 1 + κ ^ 2 * x ^ 2 := by positivity
  have hle : √(1 + κ ^ 2 * x ^ 2) + κ * x ≤ 2 * √(1 + κ ^ 2 * x ^ 2) := by
    have hsq : (κ * x) ^ 2 ≤ √(1 + κ ^ 2 * x ^ 2) ^ 2 := by
      rw [sq_sqrt hpos.le]
      linarith [sq_nonneg (κ * x)]
    have habs := abs_le_of_sq_le_sq' hsq (sqrt_nonneg _)
    linarith [habs.2]
  calc
    (√(1 + κ ^ 2 * x ^ 2) + κ * x) ^ (1 / κ)
      ≤ (2 * √(1 + κ ^ 2 * x ^ 2)) ^ (1 / κ) :=
        rpow_le_rpow (sqrt_one_add_sq_add_pos κ x).le hle (by positivity)
    _ = 2 ^ (1 / κ) * √(1 + κ ^ 2 * x ^ 2) ^ (1 / κ) :=
        mul_rpow (by positivity) (sqrt_nonneg _)
    _ = 2 ^ (1 / κ) * (1 + κ ^ 2 * x ^ 2) ^ (1 / (2 * κ)) := by
        rw [sqrt_eq_rpow, ← rpow_mul hpos.le]
        congr 2
        ring

private lemma tendsto_arsinh_atTop : Tendsto arsinh atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦
    ⟨sinh M, fun _ hx ↦ arsinh_sinh M ▸ arsinh_le_arsinh.mpr hx⟩

private lemma tendsto_arsinh_atBot : Tendsto arsinh atBot atBot :=
  tendsto_atBot_atBot.mpr fun M ↦
    ⟨sinh M, fun _ hx ↦ arsinh_sinh M ▸ arsinh_le_arsinh.mpr hx⟩

private lemma tendsto_kNum_atTop (κ : ℝ) : Tendsto (kNum κ) atTop atTop := by
  wlog hκ_pos : 0 ≤ κ generalizing κ
  · have hneg : 0 ≤ -κ := neg_nonneg.mpr (le_of_not_ge hκ_pos)
    rw [show kNum κ = kNum (-κ) from funext fun x ↦ (kNum_neg_param κ x).symm]
    exact this (-κ) hneg
  rcases eq_or_lt_of_le hκ_pos with rfl | hκ
  · rw [show kNum 0 = id from funext kNum_zero_param]
    exact tendsto_id
  · have hfun : kNum κ = fun x ↦ arsinh (κ * x) / κ := by
      ext x; simp [kNum_def, hκ.ne']
    rw [hfun]
    exact (tendsto_arsinh_atTop.comp (tendsto_id.const_mul_atTop hκ)).atTop_div_const hκ

private lemma tendsto_kNum_atBot (κ : ℝ) : Tendsto (kNum κ) atBot atBot := by
  wlog hκ_pos : 0 ≤ κ generalizing κ
  · have hneg : 0 ≤ -κ := neg_nonneg.mpr (le_of_not_ge hκ_pos)
    rw [show kNum κ = kNum (-κ) from funext fun x ↦ (kNum_neg_param κ x).symm]
    exact this (-κ) hneg
  rcases eq_or_lt_of_le hκ_pos with rfl | hκ
  · rw [show kNum 0 = id from funext kNum_zero_param]
    exact tendsto_id
  · have hfun : kNum κ = fun x ↦ arsinh (κ * x) / κ := by
      ext x; simp [kNum_def, hκ.ne']
    rw [hfun]
    exact (tendsto_arsinh_atBot.comp (tendsto_id.const_mul_atBot hκ)).atBot_div_const hκ

/-- Asymptotic limit $\lim_{x \to +\infty} \exp_\kappa(x) = +\infty$. -/
theorem tendsto_kExp_atTop (κ : ℝ) : Tendsto (kExp κ) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_kNum_atTop κ)

/-- Asymptotic limit $\lim_{x \to -\infty} \exp_\kappa(x) = 0$. -/
theorem tendsto_kExp_atBot (κ : ℝ) : Tendsto (kExp κ) atBot (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_kNum_atBot κ)

/-- The Kaniadakis $\kappa$-logarithm $\ln_\kappa(x) = (\ln x)^{\{\kappa\}}$, equal to
$\frac{x^\kappa - x^{-\kappa}}{2\kappa}$ for $x > 0, \kappa \ne 0$, and $\ln x$ at
$\kappa = 0$. Extended to all $x \in \mathbb{R}$ via Mathlib's totalized `Real.log`. -/
@[expose]
noncomputable def kLog (κ x : ℝ) : ℝ :=
  kDualNum κ (log x)

/-- Function-level unfolding of `Real.kLog`. -/
theorem kLog_def (κ : ℝ) : kLog κ = fun x ↦ kDualNum κ (log x) :=
  rfl

/-- At $\kappa = 0$, $\ln_0(x) = \ln x$. -/
@[simp]
theorem kLog_zero_param (x : ℝ) : kLog 0 x = log x := by
  simp [kLog_def]

/-- At $x = 1$, $\ln_\kappa(1) = 0$. -/
@[simp]
theorem kLog_one (κ : ℝ) : kLog κ 1 = 0 := by
  simp [kLog_def]

/-- Evenness in the deformation parameter: $\ln_{-\kappa}(x) = \ln_\kappa(x)$. -/
@[simp]
theorem kLog_neg_param (κ x : ℝ) : kLog (-κ) x = kLog κ x := by
  simp [kLog_def]

/-- Power representation $\ln_\kappa(x) = \frac{x^\kappa - x^{-\kappa}}{2\kappa}$ for $x > 0$
and $\kappa \ne 0$. -/
theorem kLog_eq_rpow_div {κ x : ℝ} (hκ : κ ≠ 0) (hx : 0 < x) :
    kLog κ x = (x ^ κ - x ^ (-κ)) / (2 * κ) := by
  simp only [kLog_def, kDualNum_def, hκ, ↓reduceIte]
  rw [sinh_eq, rpow_def_of_pos hx, rpow_def_of_pos hx,
    mul_comm (log x) κ, mul_comm (log x) (-κ), neg_mul]
  ring

/-- Reciprocal antisymmetry $\ln_\kappa(x^{-1}) = -\ln_\kappa(x)$, holding for all
$x \in \mathbb{R}$ via Mathlib's totalized `Real.log`. -/
theorem kLog_inv (κ x : ℝ) : kLog κ x⁻¹ = -kLog κ x := by
  simp [kLog_def, log_inv]

/-- Left inverse law $\ln_\kappa(\exp_\kappa(x)) = x$. -/
@[simp]
theorem kLog_kExp (κ x : ℝ) : kLog κ (kExp κ x) = x := by
  simp [kLog_def, kExp_def]

/-- Right inverse law $\exp_\kappa(\ln_\kappa(x)) = x$ for $x > 0$. -/
theorem kExp_kLog {κ x : ℝ} (hx : 0 < x) : kExp κ (kLog κ x) = x := by
  simp [kLog_def, kExp_def, exp_log hx]

/-- Equation equivalence $\ln_\kappa(x) = y \iff \exp_\kappa(y) = x$ for $x > 0$. -/
theorem kLog_eq_iff (κ : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    kLog κ x = y ↔ kExp κ y = x := by
  constructor
  · rintro rfl
    exact kExp_kLog hx
  · rintro rfl
    exact kLog_kExp κ y

/-- Order equivalence $\ln_\kappa(x) \le y \iff x \le \exp_\kappa(y)$ for $x > 0$. -/
theorem kLog_le_iff (κ : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    kLog κ x ≤ y ↔ x ≤ kExp κ y := by
  rw [← (strictMono_kExp κ).le_iff_le, kExp_kLog hx]

/-- Order equivalence $y \le \ln_\kappa(x) \iff \exp_\kappa(y) \le x$ for $x > 0$. -/
theorem le_kLog_iff (κ : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    y ≤ kLog κ x ↔ kExp κ y ≤ x := by
  rw [← (strictMono_kExp κ).le_iff_le, kExp_kLog hx]

/-- The range of `Real.kExp κ` is $(0, \infty)$ for every $\kappa \in \mathbb{R}$. -/
theorem range_kExp (κ : ℝ) : Set.range (kExp κ) = Set.Ioi 0 :=
  Set.ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ kExp_pos κ y, fun hx ↦ ⟨kLog κ x, kExp_kLog hx⟩⟩

/-- Strict monotonicity of $\ln_\kappa$ on $(0, \infty)$. -/
theorem strictMonoOn_kLog (κ : ℝ) : StrictMonoOn (kLog κ) (Set.Ioi 0) :=
  fun _ hx _ _ hxy ↦ strictMono_kDualNum κ (log_lt_log hx hxy)

/-- Continuity of $\ln_\kappa$ on $(0, \infty)$. -/
theorem continuousOn_kLog (κ : ℝ) : ContinuousOn (kLog κ) (Set.Ioi 0) :=
  (continuous_kDualNum κ).comp_continuousOn (continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)

/-- Smoothness ($C^\infty$) of $\ln_\kappa$ on $(0, \infty)$. -/
theorem contDiffOn_kLog (κ : ℝ) : ContDiffOn ℝ ∞ (kLog κ) (Set.Ioi 0) :=
  (contDiff_kDualNum κ).comp_contDiffOn (contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx)

/-- Measurability of $\ln_\kappa$ on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_kLog (κ : ℝ) : Measurable (kLog κ) :=
  (continuous_kDualNum κ).measurable.comp measurable_log

/-- Derivative of $\ln_\kappa$ at $x > 0$: $\frac{\mathrm{d}}{\mathrm{d}x}\ln_\kappa(x) =
\frac{\cosh(\kappa \ln x)}{x}$. -/
theorem hasDerivAt_kLog {κ x : ℝ} (hx : 0 < x) :
    HasDerivAt (kLog κ) (cosh (κ * log x) / x) x := by
  have h := (hasDerivAt_kDualNum κ (log x)).comp x (hasDerivAt_log hx.ne')
  refine h.congr_deriv ?_
  rw [← div_eq_mul_inv]

/-- Evaluation of `deriv (Real.kLog κ) x` for $x > 0$. -/
theorem deriv_kLog (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kLog κ) x = cosh (κ * log x) / x :=
  (hasDerivAt_kLog hx).deriv

/-- Classical limit $\lim_{\kappa \to 0} \ln_\kappa(x) = \ln x$, holding for all
$x \in \mathbb{R}$ via Mathlib's totalized `Real.log`. -/
theorem tendsto_kLog_param_zero (x : ℝ) :
    Tendsto (fun κ ↦ kLog κ x) (𝓝 0) (𝓝 (log x)) :=
  tendsto_kDualNum_param_zero (log x)

/-- Behavior near $x = 1$: $\lim_{x \to 1, x \ne 1} \ln_\kappa(x) / \ln x = 1$. -/
theorem tendsto_kLog_div_log_one (κ : ℝ) :
    Tendsto (fun x ↦ kLog κ x / log x) (𝓝[≠] 1) (𝓝 1) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hlog_ne : ∀ᶠ x in 𝓝[≠] (1 : ℝ), log x ≠ 0 := by
      have hpos : {x : ℝ | 0 < x} ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds zero_lt_one
      filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with x hx hx1
      exact log_ne_zero_of_pos_of_ne_one hx hx1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlog_ne] with x hlogx
    simp [kLog_zero_param, div_self hlogx]
  · have harg : Tendsto (fun x : ℝ ↦ κ * log x) (𝓝[≠] 1) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun x : ℝ ↦ κ * log x) 1 :=
          continuousAt_const.mul (continuousAt_log one_ne_zero)
        simpa [log_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · have hpos : {x : ℝ | 0 < x} ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds zero_lt_one
        filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with x hx hx1
        exact mul_ne_zero hκ (log_ne_zero_of_pos_of_ne_one hx hx1)
    refine (tendsto_sinh_div_zero.comp harg).congr fun x ↦ ?_
    simp only [Function.comp_def, kLog_def, kDualNum_def, hκ, ↓reduceIte]
    ring

/-- Upper power-law tail of $\ln_\kappa(x)$ as $x \to +\infty$ for $\kappa \ne 0$:
$\ln_\kappa(x) / \big(\frac{1}{2|\kappa|} x^{|\kappa|}\big) \to 1$. -/
theorem tendsto_kLog_atTop {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ kLog κ x / ((2 * |κ|)⁻¹ * x ^ |κ|)) atTop (𝓝 1) := by
  wlog hκ_pos : 0 < κ generalizing κ
  · have hneg : 0 < -κ := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hκ_pos) hκ)
    simpa [kLog_neg_param, abs_neg] using this (neg_ne_zero.mpr hκ) hneg
  have hneg2k : Tendsto (fun x : ℝ ↦ x ^ (-(2 * κ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have hlim : Tendsto (fun x : ℝ ↦ 1 - x ^ (-(2 * κ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hneg2k
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [kLog_eq_rpow_div hκ_pos.ne' hx, abs_of_pos hκ_pos]
  have hrpos : 0 < x ^ κ := rpow_pos_of_pos hx κ
  have hr2 : x ^ (-(2 * κ)) = x ^ (-κ) / x ^ κ := by
    rw [rpow_neg hx.le, two_mul, rpow_add hx, mul_inv, div_eq_mul_inv, rpow_neg hx.le]
  rw [hr2]
  field_simp [hκ_pos.ne', hrpos.ne']

/-- Lower power-law tail of $\ln_\kappa(x)$ as $x \to 0^+$ for $\kappa \ne 0$:
$\ln_\kappa(x) / \big(-\frac{1}{2|\kappa|} x^{-|\kappa|}\big) \to 1$. -/
theorem tendsto_kLog_nhdsGT_zero {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ kLog κ x / (-(2 * |κ|)⁻¹ * x ^ (-|κ|))) (𝓝[>] 0) (𝓝 1) := by
  have hinv : Tendsto Inv.inv (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hcomp := (tendsto_kLog_atTop hκ).comp hinv
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_def, kLog_inv, inv_rpow hx.le, rpow_neg hx.le]
  ring

/-- Symmetric integral representation $\ln_\kappa(x) = \frac{1}{2} \int_{x^{-1}}^x t^{-\kappa - 1}
\,\mathrm{d}t$ for $x > 0$. -/
theorem kLog_eq_half_integral (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    kLog κ x = (1 / 2) * ∫ t in x⁻¹..x, t ^ (-κ - 1) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc x⁻¹ x := by
    intro hmem
    exact (lt_min (inv_pos.mpr hx) hx).not_ge hmem.1
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : (fun t : ℝ ↦ t ^ (-(0 : ℝ) - 1)) = fun t : ℝ ↦ t⁻¹ := by
      ext t
      rw [neg_zero, zero_sub, rpow_neg_one]
    rw [kLog_zero_param, hfun, _root_.integral_inv hzero, div_inv_eq_mul, ← sq,
      log_pow, Nat.cast_ofNat]
    ring
  · have hne : -κ - 1 ≠ -1 := fun h ↦ hκ (by linarith)
    rw [kLog_eq_rpow_div hκ hx, _root_.integral_rpow (Or.inr ⟨hne, hzero⟩)]
    have hexp : -κ - 1 + 1 = -κ := by ring
    rw [hexp, inv_rpow hx.le, ← rpow_neg hx.le, neg_neg]
    ring

private lemma tendsto_sinh_atTop : Tendsto sinh atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ ⟨arsinh M, fun _ hx ↦ sinh_arsinh M ▸ sinh_le_sinh.mpr hx⟩

private lemma tendsto_sinh_atBot : Tendsto sinh atBot atBot :=
  tendsto_atBot_atBot.mpr fun M ↦ ⟨arsinh M, fun _ hx ↦ sinh_arsinh M ▸ sinh_le_sinh.mpr hx⟩

private lemma tendsto_kDualNum_atTop (κ : ℝ) : Tendsto (kDualNum κ) atTop atTop := by
  wlog hκ_pos : 0 ≤ κ generalizing κ
  · have hneg : 0 ≤ -κ := neg_nonneg.mpr (le_of_not_ge hκ_pos)
    rw [show kDualNum κ = kDualNum (-κ) from funext fun u ↦ (kDualNum_neg_param κ u).symm]
    exact this (-κ) hneg
  rcases eq_or_lt_of_le hκ_pos with rfl | hκ
  · rw [show kDualNum 0 = id from funext kDualNum_zero_param]
    exact tendsto_id
  · have hfun : kDualNum κ = fun u ↦ sinh (κ * u) / κ := by
      ext u; simp [kDualNum_def, hκ.ne']
    rw [hfun]
    exact (tendsto_sinh_atTop.comp (tendsto_id.const_mul_atTop hκ)).atTop_div_const hκ

private lemma tendsto_kDualNum_atBot (κ : ℝ) : Tendsto (kDualNum κ) atBot atBot := by
  wlog hκ_pos : 0 ≤ κ generalizing κ
  · have hneg : 0 ≤ -κ := neg_nonneg.mpr (le_of_not_ge hκ_pos)
    rw [show kDualNum κ = kDualNum (-κ) from funext fun u ↦ (kDualNum_neg_param κ u).symm]
    exact this (-κ) hneg
  rcases eq_or_lt_of_le hκ_pos with rfl | hκ
  · rw [show kDualNum 0 = id from funext kDualNum_zero_param]
    exact tendsto_id
  · have hfun : kDualNum κ = fun u ↦ sinh (κ * u) / κ := by
      ext u; simp [kDualNum_def, hκ.ne']
    rw [hfun]
    exact (tendsto_sinh_atBot.comp (tendsto_id.const_mul_atBot hκ)).atBot_div_const hκ

/-- Asymptotic limit $\lim_{x \to +\infty} \ln_\kappa(x) = +\infty$. -/
theorem tendsto_kLog_atTop_atTop (κ : ℝ) : Tendsto (kLog κ) atTop atTop :=
  (tendsto_kDualNum_atTop κ).comp tendsto_log_atTop

/-- Boundary limit $\lim_{x \to 0^+} \ln_\kappa(x) = -\infty$. -/
theorem tendsto_kLog_nhdsGT_zero_atBot (κ : ℝ) : Tendsto (kLog κ) (𝓝[>] 0) atBot :=
  (tendsto_kDualNum_atBot κ).comp tendsto_log_nhdsGT_zero

/-! ### 3. Kaniadakis $\kappa$-Arithmetic and $\kappa$-Integral Substitution -/

/-- The Kaniadakis $\kappa$-sum
$x \oplus_\kappa y = (x_{\{\kappa\}} + y_{\{\kappa\}})^{\{\kappa\}}$. -/
@[expose]
noncomputable def kAdd (κ x y : ℝ) : ℝ :=
  kDualNum κ (kNum κ x + kNum κ y)

/-- Unfolding of `Real.kAdd`. -/
theorem kAdd_def (κ x y : ℝ) :
    kAdd κ x y = kDualNum κ (kNum κ x + kNum κ y) :=
  rfl

/-- Explicit algebraic formula $x \oplus_\kappa y =
x\sqrt{1 + \kappa^2 y^2} + y\sqrt{1 + \kappa^2 x^2}$. -/
theorem kAdd_eq_sqrt (κ x y : ℝ) :
    kAdd κ x y = x * √(1 + κ ^ 2 * y ^ 2) + y * √(1 + κ ^ 2 * x ^ 2) := by
  by_cases hκ : κ = 0
  · simp [kAdd_def, hκ]
  · simp only [kAdd_def, kDualNum_def, kNum_def, hκ, ↓reduceIte]
    have harg : κ * (arsinh (κ * x) / κ + arsinh (κ * y) / κ) =
        arsinh (κ * x) + arsinh (κ * y) := by
      field_simp [hκ]
    rw [harg, sinh_add, sinh_arsinh, sinh_arsinh, cosh_arsinh, cosh_arsinh]
    rw [show 1 + (κ * x) ^ 2 = 1 + κ ^ 2 * x ^ 2 by ring,
      show 1 + (κ * y) ^ 2 = 1 + κ ^ 2 * y ^ 2 by ring]
    field_simp [hκ]

/-- Commutativity of `Real.kAdd`. -/
theorem kAdd_comm (κ x y : ℝ) : kAdd κ x y = kAdd κ y x := by
  simp only [kAdd_def, add_comm]

/-- Associativity of `Real.kAdd`. -/
theorem kAdd_assoc (κ x y z : ℝ) : kAdd κ (kAdd κ x y) z = kAdd κ x (kAdd κ y z) := by
  simp only [kAdd_def, kNum_kDualNum, add_assoc]

/-- Right identity $x \oplus_\kappa 0 = x$. -/
@[simp]
theorem kAdd_zero (κ x : ℝ) : kAdd κ x 0 = x := by
  simp [kAdd_def]

/-- Left identity $0 \oplus_\kappa x = x$. -/
@[simp]
theorem zero_kAdd (κ x : ℝ) : kAdd κ 0 x = x := by
  simp [kAdd_def]

/-- Additive inverse $x \oplus_\kappa (-x) = 0$. -/
@[simp]
theorem kAdd_neg (κ x : ℝ) : kAdd κ x (-x) = 0 := by
  simp [kAdd_def]

/-- The Kaniadakis $\kappa$-product $x \otimes_\kappa y =
(x_{\{\kappa\}} y_{\{\kappa\}})^{\{\kappa\}}$. -/
@[expose]
noncomputable def kMul (κ x y : ℝ) : ℝ :=
  kDualNum κ (kNum κ x * kNum κ y)

/-- Unfolding of `Real.kMul`. -/
theorem kMul_def (κ x y : ℝ) :
    kMul κ x y = kDualNum κ (kNum κ x * kNum κ y) :=
  rfl

/-- Commutativity of `Real.kMul`. -/
theorem kMul_comm (κ x y : ℝ) : kMul κ x y = kMul κ y x := by
  simp only [kMul_def, mul_comm]

/-- Associativity of `Real.kMul`. -/
theorem kMul_assoc (κ x y z : ℝ) : kMul κ (kMul κ x y) z = kMul κ x (kMul κ y z) := by
  simp only [kMul_def, kNum_kDualNum, mul_assoc]

/-- Multiplicative identity $x \otimes_\kappa 1^{\{\kappa\}} = x$. -/
@[simp]
theorem kMul_one (κ x : ℝ) : kMul κ x (kDualNum κ 1) = x := by
  simp [kMul_def]

/-- Distributivity of `Real.kMul` over `Real.kAdd`. -/
theorem kMul_kAdd (κ x y z : ℝ) :
    kMul κ x (kAdd κ y z) = kAdd κ (kMul κ x y) (kMul κ x z) := by
  simp only [kMul_def, kAdd_def, kNum_kDualNum, mul_add]

/-- Exponential homomorphism law $\exp_\kappa(x \oplus_\kappa y) = \exp_\kappa(x)\exp_\kappa(y)$. -/
theorem kExp_kAdd (κ x y : ℝ) : kExp κ (kAdd κ x y) = kExp κ x * kExp κ y := by
  simp only [kExp_def, kAdd_def, kNum_kDualNum, exp_add]

/-- Logarithmic homomorphism law $\ln_\kappa(xy) = \ln_\kappa(x) \oplus_\kappa \ln_\kappa(y)$
for $x, y > 0$. -/
theorem kLog_mul {κ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    kLog κ (x * y) = kAdd κ (kLog κ x) (kLog κ y) := by
  simp only [kLog_def, kAdd_def, kNum_kDualNum, log_mul hx.ne' hy.ne']

/-- Fundamental integral of the $\kappa$-differential:
$\int_a^b (1 + \kappa^2 t^2)^{-1/2}\,\mathrm{d}t = b_{\{\kappa\}} - a_{\{\kappa\}}$. -/
theorem intervalIntegral_div_sqrt_eq_kNum_sub (κ a b : ℝ) :
    (∫ t in a..b, (√(1 + κ ^ 2 * t ^ 2))⁻¹) = kNum κ b - kNum κ a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ ?_) ?_
  · simpa only [one_div] using hasDerivAt_kNum κ x
  · refine Continuous.intervalIntegrable ?_ a b
    exact (Continuous.sqrt (by fun_prop)).inv₀ fun x ↦ (sqrt_pos.mpr (by positivity)).ne'

/-- Change of variables for the $\kappa$-integral:
$\int_a^b f(x)\,(1 + \kappa^2 x^2)^{-1/2}\,\mathrm{d}x =
\int_{a_{\{\kappa\}}}^{b_{\{\kappa\}}} f(u^{\{\kappa\}})\,\mathrm{d}u$. -/
theorem intervalIntegral_mul_div_sqrt_eq (κ a b : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (uIcc a b)) :
    (∫ x in a..b, f x / √(1 + κ ^ 2 * x ^ 2)) =
      ∫ u in kNum κ a..kNum κ b, f (kDualNum κ u) := by
  let g : ℝ → ℝ := fun x ↦ f x / √(1 + κ ^ 2 * x ^ 2)
  have himage : kDualNum κ '' uIcc (kNum κ a) (kNum κ b) ⊆ uIcc a b := by
    rintro _ ⟨u, hu, rfl⟩
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le ((strictMono_kNum κ).monotone hab)] at hu
      rw [uIcc_of_le hab]
      exact ⟨by simpa only [kDualNum_kNum] using (strictMono_kDualNum κ).monotone hu.1,
        by simpa only [kDualNum_kNum] using (strictMono_kDualNum κ).monotone hu.2⟩
    · rw [uIcc_of_ge ((strictMono_kNum κ).monotone hba)] at hu
      rw [uIcc_of_ge hba]
      exact ⟨by simpa only [kDualNum_kNum] using (strictMono_kDualNum κ).monotone hu.1,
        by simpa only [kDualNum_kNum] using (strictMono_kDualNum κ).monotone hu.2⟩
  have hg_cont : ContinuousOn g (kDualNum κ '' uIcc (kNum κ a) (kNum κ b)) :=
    (hf.div (Continuous.sqrt (by fun_prop)).continuousOn
      fun x _ ↦ (sqrt_pos.mpr (by positivity)).ne').mono himage
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := kNum κ a) (b := kNum κ b) (f := kDualNum κ) (f' := fun u ↦ cosh (κ * u)) (g := g)
    (fun u _ ↦ hasDerivAt_kDualNum κ u)
    ((continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn)
    hg_cont
  simp only [kDualNum_kNum] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  change f (kDualNum κ u) / √(1 + κ ^ 2 * kDualNum κ u ^ 2) * cosh (κ * u) = f (kDualNum κ u)
  rw [sqrt_one_add_sq_kDualNum, div_mul_cancel₀ _ (cosh_pos _).ne']

/-! ### 4. Kaniadakis Taylor Polynomials and Taylor Series -/

/-- Kaniadakis Taylor polynomial $P_n(\kappa)$: $1$ for $n < 2$ and
$\prod_{j=1}^{n-1} (1 - (2j - n)\kappa)$ for $n \ge 2$. -/
@[expose]
noncomputable def kExpPoly (n : ℕ) (κ : ℝ) : ℝ :=
  if n < 2 then 1 else ∏ j ∈ Finset.Ico 1 n, (1 - (2 * (j : ℝ) - n) * κ)

/-- Unfolding formula for `Real.kExpPoly`. -/
theorem kExpPoly_def (n : ℕ) (κ : ℝ) :
    kExpPoly n κ =
      if n < 2 then 1 else ∏ j ∈ Finset.Ico 1 n, (1 - (2 * (j : ℝ) - n) * κ) :=
  rfl

/-- Evaluation $P_0(\kappa) = 1$. -/
@[simp]
theorem kExpPoly_zero (κ : ℝ) : kExpPoly 0 κ = 1 := by
  simp [kExpPoly_def]

/-- Evaluation $P_1(\kappa) = 1$. -/
@[simp]
theorem kExpPoly_one (κ : ℝ) : kExpPoly 1 κ = 1 := by
  simp [kExpPoly_def]

/-- Evaluation $P_2(\kappa) = 1$. -/
@[simp]
theorem kExpPoly_two (κ : ℝ) : kExpPoly 2 κ = 1 := by
  simp [kExpPoly_def]

/-- At $\kappa = 0$, $P_n(0) = 1$ for every $n \in \mathbb{N}$. -/
@[simp]
theorem kExpPoly_zero_param (n : ℕ) : kExpPoly n 0 = 1 := by
  rw [kExpPoly_def]
  split_ifs
  · rfl
  · exact Finset.prod_eq_one fun j _ ↦ by ring

/-- Two-step recurrence $P_{n+2}(\kappa) = (1 - n^2\kappa^2) P_n(\kappa)$. -/
theorem kExpPoly_add_two (n : ℕ) (κ : ℝ) :
    kExpPoly (n + 2) κ = (1 - (n : ℝ) ^ 2 * κ ^ 2) * kExpPoly n κ := by
  rcases n with _ | _ | m
  · simp [kExpPoly_def]
  · simp [kExpPoly_def, Finset.prod_Ico_succ_top]
    ring
  · set n := m + 2
    have hn2 : ¬ (n < 2) := by omega
    have hn4 : ¬ (n + 2 < 2) := by omega
    simp only [kExpPoly_def, hn2, hn4, ↓reduceIte]
    have hshift :
        (∏ j ∈ Finset.Ico 1 (n + 2), (1 - (2 * (j : ℝ) - (n + 2 : ℕ)) * κ)) =
          ∏ k ∈ Finset.Ico 0 (n + 1), (1 - (2 * (k : ℝ) - n) * κ) := by
      refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ hEq
        rw [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        refine ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub hj.1, Nat.cast_one]
        rw [hcast, Nat.cast_add, Nat.cast_ofNat]
        ring
    rw [hshift, Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < n + 1),
      Finset.prod_Ico_succ_top (by omega : 1 ≤ n)]
    have h0 : 1 - (2 * ((0 : ℕ) : ℝ) - n) * κ = 1 + (n : ℝ) * κ := by simp
    have hn : 1 - (2 * (n : ℝ) - n) * κ = 1 - (n : ℝ) * κ := by ring
    rw [h0, hn]
    ring

private lemma iteratedDeriv_iteratedDeriv (f : ℝ → ℝ) (m k : ℕ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

private lemma contDiffAt_iteratedDeriv_kExp (κ : ℝ) (k n : ℕ) (x : ℝ) :
    ContDiffAt ℝ n (iteratedDeriv k (kExp κ)) x := by
  have hcd : ContDiff ℝ ∞ (iteratedDeriv k (kExp κ)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (contDiff_kExp κ).iterate_deriv k
  exact hcd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma ode_kExp (κ x : ℝ) :
    (1 + κ ^ 2 * x ^ 2) * iteratedDeriv 2 (kExp κ) x +
      κ ^ 2 * x * iteratedDeriv 1 (kExp κ) x = kExp κ x := by
  have hderiv1 : deriv (kExp κ) = fun t ↦ kExp κ t / √(1 + κ ^ 2 * t ^ 2) :=
    funext (deriv_kExp κ)
  have h1 : iteratedDeriv 1 (kExp κ) x = kExp κ x / √(1 + κ ^ 2 * x ^ 2) := by
    rw [iteratedDeriv_one, deriv_kExp]
  have h2 : iteratedDeriv 2 (kExp κ) x =
      kExp κ x * (√(1 + κ ^ 2 * x ^ 2) - κ ^ 2 * x) /
        (1 + κ ^ 2 * x ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    exact (hasDerivAt_deriv_kExp κ x).deriv
  have hpos : 0 < 1 + κ ^ 2 * x ^ 2 := by positivity
  have hrpos : 0 < √(1 + κ ^ 2 * x ^ 2) := sqrt_pos.mpr hpos
  have hcube : (1 + κ ^ 2 * x ^ 2) ^ ((3 : ℝ) / 2) = √(1 + κ ^ 2 * x ^ 2) ^ 3 := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, rpow_mul hpos.le,
      ← sqrt_eq_rpow, rpow_natCast]
  have hsq : 1 + κ ^ 2 * x ^ 2 = √(1 + κ ^ 2 * x ^ 2) ^ 2 := (sq_sqrt hpos.le).symm
  rw [h1, h2, hcube]
  conv_lhs => lhs; lhs; rw [hsq]
  field_simp [hrpos.ne']
  ring

private lemma iteratedDeriv_quad_zero (κ : ℝ) :
    ∀ i : ℕ, iteratedDeriv i (fun x : ℝ ↦ 1 + κ ^ 2 * x ^ 2) 0 =
      if i = 0 then 1 else if i = 2 then 2 * κ ^ 2 else 0
  | 0 => by simp
  | 1 => by
    rw [iteratedDeriv_const_add (by norm_num : 0 < 1), iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero]
    simp
  | 2 => by
    rw [iteratedDeriv_const_add (by norm_num : 0 < 2), iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero]
    norm_num [Nat.factorial]
    ring
  | k + 3 => by
    rw [iteratedDeriv_const_add (by omega : 0 < k + 3), iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero]
    simp [show k + 3 ≠ 2 by omega]

private lemma iteratedDeriv_lin_zero (κ : ℝ) :
    ∀ i : ℕ, iteratedDeriv i (fun x : ℝ ↦ κ ^ 2 * x) 0 =
      if i = 1 then κ ^ 2 else 0
  | 0 => by simp
  | 1 => by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
    simp
  | k + 2 => by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
    simp

private lemma iteratedDeriv_kExp_add_two_zero (n : ℕ) (κ : ℝ) :
    iteratedDeriv (n + 2) (kExp κ) 0 =
      (1 - (n : ℝ) ^ 2 * κ ^ 2) * iteratedDeriv n (kExp κ) 0 := by
  let E := kExp κ
  let p : ℝ → ℝ := fun x ↦ 1 + κ ^ 2 * x ^ 2
  let q : ℝ → ℝ := fun x ↦ κ ^ 2 * x
  have hp : ContDiffAt ℝ n p 0 :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hq : ContDiffAt ℝ n q 0 := contDiffAt_const.mul contDiffAt_id
  have hE1 : ContDiffAt ℝ n (iteratedDeriv 1 E) 0 := contDiffAt_iteratedDeriv_kExp κ 1 n 0
  have hE2 : ContDiffAt ℝ n (iteratedDeriv 2 E) 0 := contDiffAt_iteratedDeriv_kExp κ 2 n 0
  have hode : (fun x ↦ p x * iteratedDeriv 2 E x + q x * iteratedDeriv 1 E x) = E :=
    funext (ode_kExp κ)
  have hstep := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv n f 0) hode
  change iteratedDeriv n ((fun x ↦ p x * iteratedDeriv 2 E x) +
    (fun x ↦ q x * iteratedDeriv 1 E x)) 0 = iteratedDeriv n E 0 at hstep
  rw [iteratedDeriv_add (hp.mul hE2) (hq.mul hE1)] at hstep
  change iteratedDeriv n (p * iteratedDeriv 2 E) 0 +
    iteratedDeriv n (q * iteratedDeriv 1 E) 0 = iteratedDeriv n E 0 at hstep
  rw [iteratedDeriv_mul hp hE2, iteratedDeriv_mul hq hE1] at hstep
  have hmul_p :
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i p 0 * iteratedDeriv (n - i) (iteratedDeriv 2 E) 0) =
      iteratedDeriv (n + 2) E 0 + (n.choose 2 : ℝ) * (2 * κ ^ 2) * iteratedDeriv n E 0 := by
    rcases n with _ | _ | m
    · simp [p, iteratedDeriv_quad_zero]
    · simp [p, Finset.sum_range_succ, iteratedDeriv_quad_zero, iteratedDeriv_iteratedDeriv]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      have htail :
          (∑ x ∈ Finset.range m,
            ((m + 2).choose (x + 3) : ℝ) * iteratedDeriv (x + 3) p 0 *
              iteratedDeriv (m + 2 - (x + 3)) (iteratedDeriv 2 E) 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [p, iteratedDeriv_quad_zero]
      rw [htail]
      simp [p, iteratedDeriv_quad_zero, iteratedDeriv_iteratedDeriv]
      ring
  have hmul_q :
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i q 0 * iteratedDeriv (n - i) (iteratedDeriv 1 E) 0) =
      (n : ℝ) * κ ^ 2 * iteratedDeriv n E 0 := by
    rcases n with _ | m
    · simp [q, iteratedDeriv_lin_zero]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail :
          (∑ x ∈ Finset.range m,
            ((m + 1).choose (x + 2) : ℝ) * iteratedDeriv (x + 2) q 0 *
              iteratedDeriv (m + 1 - (x + 2)) (iteratedDeriv 1 E) 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [q, iteratedDeriv_lin_zero]
      rw [htail]
      simp [q, iteratedDeriv_lin_zero, ← iteratedDeriv_succ']
  rw [hmul_p, hmul_q] at hstep
  have hchoose2 : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    rcases n with _ | k
    · simp
    · rw [Nat.choose_two_right]
      have hdvd : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨r, _⟩ | ⟨r, _⟩
        · exact dvd_mul_of_dvd_right ⟨r, by omega⟩ _
        · exact dvd_mul_of_dvd_left ⟨r + 1, by omega⟩ _
      have hnat : ((k + 1) * k / 2) * 2 = (k + 1) * k := Nat.div_mul_cancel hdvd
      have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
      push_cast at hcast ⊢
      linarith
  linear_combination hstep - (κ ^ 2 * iteratedDeriv n E 0) * hchoose2

/-- Exact formula for the $n$-th derivative of `Real.kExp κ` at $0$:
$\exp_\kappa^{(n)}(0) = P_n(\kappa)$. -/
theorem iteratedDeriv_kExp_zero (n : ℕ) (κ : ℝ) :
    iteratedDeriv n (kExp κ) 0 = kExpPoly n κ := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [iteratedDeriv_one, deriv_kExp]
    simp
  | more m ih0 _ =>
    rw [iteratedDeriv_kExp_add_two_zero, kExpPoly_add_two, ih0]

private lemma csqrt_add_mem_slitPlane (w : ℂ) :
    (1 + w ^ 2) ^ (1 / 2 : ℂ) + w ∈ Complex.slitPlane := by
  set s : ℂ := (1 + w ^ 2) ^ (1 / 2 : ℂ)
  have hs2 : s ^ 2 = 1 + w ^ 2 := by
    dsimp only [s]
    rw [← Complex.cpow_nat_mul]
    norm_num
  by_contra hnot
  rw [Complex.mem_slitPlane_iff] at hnot
  push Not at hnot
  set t : ℝ := -(s + w).re
  have ht_nonneg : 0 ≤ t := neg_nonneg.mpr hnot.1
  have hsw : s + w = -(t : ℂ) := by
    apply Complex.ext
    · simp [t]
    · simp [hnot.2]
  have hs_eq : s = -w - (t : ℂ) := by linear_combination hsw
  have hquad : 2 * (t : ℂ) * w = 1 - (t : ℂ) ^ 2 := by
    have hsq := congrArg (· ^ 2) hs_eq
    rw [hs2] at hsq
    linear_combination -hsq
  have ht_ne : t ≠ 0 := by
    intro h0
    rw [h0] at hquad
    simp at hquad
  have hw_real : w = (((1 - t ^ 2) / (2 * t) : ℝ) : ℂ) := by
    have ht_c : (2 * (t : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero ht_ne)
    rw [Complex.ofReal_div]
    push_cast
    rw [eq_div_iff ht_c]
    linear_combination hquad
  set u : ℝ := (1 - t ^ 2) / (2 * t)
  have hs_real : s = (√(1 + u ^ 2) : ℂ) := by
    dsimp only [s]
    rw [hw_real]
    have hpos : 0 ≤ 1 + u ^ 2 := by positivity
    rw [show (1 : ℂ) + (u : ℂ) ^ 2 = ((1 + u ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hpos (1 / 2 : ℝ)]
    rw [sqrt_eq_rpow]
  have hre := congrArg Complex.re hsw
  rw [hs_real, hw_real] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re] at hre
  have hpos_sum : 0 < √(1 + u ^ 2) + u := by
    simpa using sqrt_one_add_sq_add_pos 1 u
  linarith

private lemma hasSum_kExp_ne_zero {κ x : ℝ} (hκ : κ ≠ 0) (h : (κ * x) ^ 2 < 1) :
    HasSum (fun n : ℕ ↦ kExpPoly n κ * x ^ n / (n ! : ℝ)) (kExp κ x) := by
  let r : ℝ := |κ|⁻¹
  have hrpos : 0 < r := inv_pos.mpr (abs_pos.mpr hκ)
  let F : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.log ((1 + ((κ : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ) + (κ : ℂ) * z) / (κ : ℂ))
  have hnorm_mul : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖(κ : ℂ) * z‖ < 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |κ| * ‖z‖ < |κ| * r := mul_lt_mul_of_pos_left hz (abs_pos.mpr hκ)
      _ = 1 := mul_inv_cancel₀ (abs_ne_zero.mpr hκ)
  have hdiffF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) r) := by
    have hlin : DifferentiableOn ℂ (fun z : ℂ ↦ (κ : ℂ) * z) (Metric.ball 0 r) :=
      (differentiable_id.const_mul (κ : ℂ)).differentiableOn
    have hrad : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + ((κ : ℂ) * z) ^ 2) (Metric.ball 0 r) :=
      (differentiableOn_const 1).add (hlin.pow 2)
    have hrad_slit : ∀ z ∈ Metric.ball (0 : ℂ) r, 1 + ((κ : ℂ) * z) ^ 2 ∈ Complex.slitPlane := by
      intro z hz
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      rw [norm_pow]
      nlinarith [norm_nonneg ((κ : ℂ) * z), hnorm_mul z hz]
    have hsqrt : DifferentiableOn ℂ (fun z : ℂ ↦ (1 + ((κ : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ))
        (Metric.ball 0 r) :=
      hrad.cpow_const hrad_slit
    have harg : DifferentiableOn ℂ
        (fun z : ℂ ↦ (1 + ((κ : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ) + (κ : ℂ) * z)
        (Metric.ball 0 r) :=
      hsqrt.add hlin
    have harg_slit : ∀ z ∈ Metric.ball (0 : ℂ) r,
        (1 + ((κ : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ) + (κ : ℂ) * z ∈ Complex.slitPlane :=
      fun z _ ↦ csqrt_add_mem_slitPlane ((κ : ℂ) * z)
    exact ((harg.clog harg_slit).div_const (κ : ℂ)).cexp
  have hF_real : ∀ t : ℝ, F (t : ℂ) = (kExp κ t : ℂ) := by
    intro t
    dsimp only [F]
    have hpos1 : 0 ≤ 1 + κ ^ 2 * t ^ 2 := by positivity
    have hpos2 : 0 < √(1 + κ ^ 2 * t ^ 2) + κ * t := sqrt_one_add_sq_add_pos κ t
    have h1 : (1 + ((κ : ℂ) * (t : ℂ)) ^ 2) ^ (1 / 2 : ℂ) = (√(1 + κ ^ 2 * t ^ 2) : ℂ) := by
      rw [show (1 : ℂ) + ((κ : ℂ) * (t : ℂ)) ^ 2 = ((1 + κ ^ 2 * t ^ 2 : ℝ) : ℂ) by
        push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hpos1 (1 / 2 : ℝ), sqrt_eq_rpow]
    rw [h1]
    rw [show (√(1 + κ ^ 2 * t ^ 2) : ℂ) + (κ : ℂ) * (t : ℂ) =
      ((√(1 + κ ^ 2 * t ^ 2) + κ * t : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log hpos2.le]
    rw [show ((log (√(1 + κ ^ 2 * t ^ 2) + κ * t) : ℝ) : ℂ) / (κ : ℂ) =
      ((log (√(1 + κ ^ 2 * t ^ 2) + κ * t) / κ : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_exp]
    congr 1
    rw [kExp_eq_rpow hκ, rpow_def_of_pos hpos2, div_eq_mul_inv, one_div]
  have hdiffF_iter : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n F) (Metric.ball 0 r) := by
    intro n
    induction n with
    | zero => simpa using hdiffF
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv Metric.isOpen_ball
  have hiter_real : ∀ (n : ℕ) (t : ℝ), |t| < r →
      iteratedDeriv n F (t : ℂ) = ((iteratedDeriv n (kExp κ) t : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero =>
      intro t _
      simpa using hF_real t
    | succ k ih =>
      intro t ht
      have hmemC : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht
      have hdC : HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F (t : ℂ)) (t : ℂ) := by
        rw [iteratedDeriv_succ]
        exact ((hdiffF_iter k) (t : ℂ) hmemC).differentiableAt
          (Metric.isOpen_ball.mem_nhds hmemC) |>.hasDerivAt
      have hdFC : HasDerivAt (fun s : ℝ ↦ iteratedDeriv k F (s : ℂ))
          (iteratedDeriv (k + 1) F (t : ℂ)) t :=
        hdC.comp_ofReal
      have hdR : HasDerivAt (iteratedDeriv k (kExp κ))
          (iteratedDeriv (k + 1) (kExp κ) t) t := by
        rw [iteratedDeriv_succ]
        have hdiffR : Differentiable ℝ (iteratedDeriv k (kExp κ)) := by
          rw [iteratedDeriv_eq_iterate]
          exact ((contDiff_kExp κ).iterate_deriv k).differentiable (by simp)
        exact (hdiffR t).hasDerivAt
      have hdRC : HasDerivAt (fun s : ℝ ↦ ((iteratedDeriv k (kExp κ) s : ℝ) : ℂ))
          ((iteratedDeriv (k + 1) (kExp κ) t : ℝ) : ℂ) t :=
        hdR.ofReal_comp
      have hev : (fun s : ℝ ↦ iteratedDeriv k F (s : ℂ)) =ᶠ[𝓝 t]
          fun s : ℝ ↦ ((iteratedDeriv k (kExp κ) s : ℝ) : ℂ) := by
        have hopen : IsOpen {s : ℝ | |s| < r} := by
          simpa [Real.norm_eq_abs, Metric.ball, dist_zero_right] using
            (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℝ) r))
        filter_upwards [hopen.mem_nhds ht] with s hs
        exact ih s hs
      exact (hdFC.congr_of_eventuallyEq hev.symm).unique hdRC
  have hx_abs : |x| < r := by
    have habs' := abs_lt_of_sq_lt_sq' (show (κ * x) ^ 2 < (1 : ℝ) ^ 2 by simpa using h) zero_le_one
    have habs : |x| * |κ| < 1 := by
      rw [mul_comm, ← abs_mul]
      exact abs_lt.mpr habs'
    simpa [r, one_div] using (lt_div_iff₀ (abs_pos.mpr hκ)).mpr habs
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hx_abs
  have htsum := Complex.hasSum_taylorSeries_on_ball hdiffF hx_ball
  rw [← Complex.hasSum_ofReal, ← hF_real x]
  refine htsum.congr_fun fun n ↦ ?_
  have h0 : iteratedDeriv n F 0 = (kExpPoly n κ : ℂ) := by
    have h0' := hiter_real n 0 (by simpa using hrpos)
    rw [Complex.ofReal_zero, iteratedDeriv_kExp_zero] at h0'
    exact h0'
  rw [sub_zero, h0, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Convergent Kaniadakis Taylor series
$\sum_{n=0}^\infty \frac{P_n(\kappa)}{n!} x^n = \exp_\kappa(x)$ whenever $(\kappa x)^2 < 1$. -/
theorem hasSum_kExp {κ x : ℝ} (h : (κ * x) ^ 2 < 1) :
    HasSum (fun n : ℕ ↦ kExpPoly n κ * x ^ n / (n ! : ℝ)) (kExp κ x) := by
  by_cases hκ : κ = 0
  · subst hκ
    simp only [kExpPoly_zero_param, one_mul, kExp_zero_param]
    simpa [exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  · exact hasSum_kExp_ne_zero hκ h

end Real
