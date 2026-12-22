module

public import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Basic

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay

/-!
# Linear Caputo Fractional Cauchy Problems: Existence, Integral Equivalence, and Uniqueness

Develops the linear constant-coefficient scalar-damped Caputo fractional Cauchy problem
$${}^C D_{0^+}^\rho y(t) + \lambda\,y(t) = c \qquad (0 < \rho < 1,\ t > 0), \qquad
y(0) = y_0,$$
on normed and Banach spaces $E$ over $\mathbb{R}$, together with its classical $\rho = 1$
counterpart $y'(t) + \lambda\,y(t) = c$, building on
`PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Basic`:

1. **Explicit Mittag-Leffler solution operator**: defines
   `PaperLib.MeasureTheory.caputoCauchySol ρ lam y₀ c t =
   E_ρ(-lam * t^ρ) • y₀ + (t^ρ E_{ρ, ρ+1}(-lam * t^ρ)) • c`
   with origin evaluation `y(0) = y₀`, additivity in `(y₀, c)`, homogeneity, steady-state
   collapse at `c = lam • y₀`, continuity on $[0, \infty)$, differentiability on $(0, \infty)$,
   Riemann–Liouville integrability of its derivative, and exact satisfaction of the Caputo ODE
   for $0 < \rho < 1$ and the classical ODE for $\rho = 1$.
2. **Caputo–Volterra inversion under minimal regularity**: proves
   $I_{0^+}^\rho ({}^C D_{0^+}^\rho y)(t) = y(t) - y(0)$ on $[0, T]$ for any Banach-valued function
   continuous on $[0, T]$, differentiable on $(0, T]$, and having $(1 - \rho)$-Riemann–Liouville
   integrable derivative on $(0, T]$, via Fubini's theorem and the Beta power rule.
3. **Global uniqueness**: proves uniqueness on $[0, T]$ for both the Caputo problem ($0 < \rho < 1$)
   via iterated fractional integral bounds and Mittag-Leffler series tail vanishing, and the
   $\rho = 1$ classical problem via integrating factors.
4. **Concrete positive and sharpness witnesses**: explicit $\rho = 1$ exponential forms, nonzero
   steady state, failure of uniqueness when the initial condition $y(0) = y_0$ is dropped, and
   failure of `caputoDeriv 1 0` at $\rho = 1$.

## Main declarations

- `PaperLib.MeasureTheory.caputoCauchySol`, `PaperLib.MeasureTheory.caputoCauchySol_def`,
  `PaperLib.MeasureTheory.caputoCauchySol_zero`, `PaperLib.MeasureTheory.caputoCauchySol_add`,
  `PaperLib.MeasureTheory.caputoCauchySol_smul`, `PaperLib.MeasureTheory.caputoCauchySol_steady`:
  explicit Mittag-Leffler variation-of-constants solution operator and algebraic properties.
- `PaperLib.MeasureTheory.continuousOn_caputoCauchySol`,
  `PaperLib.MeasureTheory.hasDerivAt_caputoCauchySol`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegrable_deriv_caputoCauchySol`,
  `PaperLib.MeasureTheory.caputoDeriv_caputoCauchySol_add_smul`,
  `PaperLib.MeasureTheory.deriv_caputoCauchySol_add_smul`: regularity and ODE verification for
  $0 < \rho < 1$ and $\rho = 1$.
- `PaperLib.MeasureTheory.riemannLiouvilleIntegral_caputoDeriv_of_continuousOn_Icc`:
  Caputo–Volterra right-inversion under continuity on $[0, T]$ and pointwise differentiability
  on $(0, T]$.
- `PaperLib.MeasureTheory.eq_caputoCauchySol_of_caputoDeriv_eq`,
  `PaperLib.MeasureTheory.eq_caputoCauchySol_of_deriv_eq`: uniqueness on $[0, T]$ for
  $0 < \rho < 1$ and $\rho = 1$.
- `PaperLib.MeasureTheory.caputoCauchySol_one`,
  `PaperLib.MeasureTheory.caputoCauchySol_one_of_ne_zero`,
  `PaperLib.MeasureTheory.caputoCauchySol_steady_half_one`,
  `PaperLib.MeasureTheory.not_eq_caputoCauchySol_of_init_dropped`,
  `PaperLib.MeasureTheory.not_eq_caputoCauchySol_one_of_init_dropped`,
  `PaperLib.MeasureTheory.caputoDeriv_one_caputoCauchySol_add_smul_ne`: positive and sharpness
  witnesses.

## References

* O. T. Muhiddinova, *Inverse problem for a subdiffusion equation with the Caputo derivative*,
  arXiv:2204.00355 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set _root_.MeasureTheory
open scoped Real Topology

namespace PaperLib.MeasureTheory

/-! ### Explicit Mittag-Leffler Cauchy Solution Operator and Basic Properties -/

section CaputoCauchySolDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit Mittag-Leffler solution operator for the linear Caputo Cauchy problem
$${}^C D_{0^+}^\rho y(t) + \lambda\,y(t) = c, \qquad y(0) = y_0,$$
given by
$y(t) = E_\rho(-\lambda t^\rho)\,y_0 + t^\rho E_{\rho, \rho + 1}(-\lambda t^\rho)\,c$. -/
noncomputable def caputoCauchySol (ρ lam : ℝ) (y₀ c : E) (t : ℝ) : E :=
  Real.mittagLefflerOne ρ (-lam * t ^ ρ) • y₀ +
    (t ^ ρ * Real.mittagLeffler ρ (ρ + 1) (-lam * t ^ ρ)) • c

/-- Definitional unfolding of `PaperLib.MeasureTheory.caputoCauchySol`. -/
lemma caputoCauchySol_def (ρ lam : ℝ) (y₀ c : E) (t : ℝ) :
    caputoCauchySol ρ lam y₀ c t =
      Real.mittagLefflerOne ρ (-lam * t ^ ρ) • y₀ +
        (t ^ ρ * Real.mittagLeffler ρ (ρ + 1) (-lam * t ^ ρ)) • c := by
  rfl

/-- Initial-value evaluation: for $\rho > 0$, `caputoCauchySol ρ lam y₀ c 0 = y₀`. -/
@[simp, grind =] theorem caputoCauchySol_zero {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) (y₀ c : E) :
    caputoCauchySol ρ lam y₀ c 0 = y₀ := by
  rw [caputoCauchySol_def, Real.zero_rpow hρ.ne', mul_zero, Real.mittagLefflerOne_zero, one_smul,
    zero_mul, zero_smul, add_zero]

/-- Additivity of `caputoCauchySol` in the initial value and forcing `(y₀, c)`. -/
theorem caputoCauchySol_add (ρ lam : ℝ) (y₁ y₂ c₁ c₂ : E) (t : ℝ) :
    caputoCauchySol ρ lam (y₁ + y₂) (c₁ + c₂) t =
      caputoCauchySol ρ lam y₁ c₁ t + caputoCauchySol ρ lam y₂ c₂ t := by
  simp only [caputoCauchySol_def, smul_add]
  abel

/-- Scalar homogeneity of `caputoCauchySol` in `(y₀, c)`. -/
theorem caputoCauchySol_smul (ρ lam a : ℝ) (y₀ c : E) (t : ℝ) :
    caputoCauchySol ρ lam (a • y₀) (a • c) t = a • caputoCauchySol ρ lam y₀ c t := by
  simp only [caputoCauchySol_def, smul_add, smul_comm _ a]

/-- Steady-state collapse: for $\rho > 0$ and $c = \lambda \cdot y_0$,
`caputoCauchySol ρ lam y₀ (lam • y₀) t = y₀` for all $t \in \mathbb{R}$. -/
theorem caputoCauchySol_steady {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) (y₀ : E) (t : ℝ) :
    caputoCauchySol ρ lam y₀ (lam • y₀) t = y₀ := by
  have hshift := Real.mul_mittagLeffler_add_left hρ 1 (-lam * t ^ ρ)
  rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at hshift
  rw [caputoCauchySol_def, smul_smul, ← add_smul]
  have hcoef : Real.mittagLefflerOne ρ (-lam * t ^ ρ) +
      t ^ ρ * Real.mittagLeffler ρ (ρ + 1) (-lam * t ^ ρ) * lam = 1 := by
    linear_combination -hshift
  rw [hcoef, one_smul]

/-! ### Regularity, Integrability, and Differential Equation Verification -/

/-- Continuity of `caputoCauchySol ρ lam y₀ c` on $[0, \infty)$ for $\rho > 0$. -/
theorem continuousOn_caputoCauchySol {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) (y₀ c : E) :
    ContinuousOn (caputoCauchySol ρ lam y₀ c) (Set.Ici 0) := by
  have hrpow : ContinuousOn (fun t : ℝ ↦ t ^ ρ) (Set.Ici 0) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hρ.le
  have h1 : ContinuousOn (fun t : ℝ ↦ Real.mittagLefflerOne ρ (-lam * t ^ ρ)) (Set.Ici 0) :=
    (Real.contDiff_mittagLefflerOne hρ).continuous.comp_continuousOn (continuousOn_const.mul hrpow)
  have h2 : ContinuousOn
      (fun t : ℝ ↦ t ^ ρ * Real.mittagLeffler ρ (ρ + 1) (-lam * t ^ ρ)) (Set.Ici 0) :=
    hrpow.mul ((Real.contDiff_mittagLeffler hρ (ρ + 1)).continuous.comp_continuousOn
      (continuousOn_const.mul hrpow))
  have hfun : caputoCauchySol ρ lam y₀ c = fun t : ℝ ↦
      Real.mittagLefflerOne ρ (-lam * t ^ ρ) • y₀ +
        (t ^ ρ * Real.mittagLeffler ρ (ρ + 1) (-lam * t ^ ρ)) • c :=
    funext (caputoCauchySol_def ρ lam y₀ c)
  rw [hfun]
  exact (h1.smul continuousOn_const).add (h2.smul continuousOn_const)

/-- Explicit derivative of `caputoCauchySol ρ lam y₀ c` on $(0, \infty)$ for $\rho > 0$:
$$\frac{\mathrm{d}}{\mathrm{d}t}\bigl(\mathrm{caputoCauchySol}\ \rho\ \lambda\ y_0\ c\ t\bigr)
  = t^{\rho - 1} E_{\rho, \rho}(-\lambda t^\rho)\,(c - \lambda y_0).$$ -/
theorem hasDerivAt_caputoCauchySol {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) (y₀ c : E)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (caputoCauchySol ρ lam y₀ c)
      ((t ^ (ρ - 1) * Real.mittagLeffler ρ ρ (-lam * t ^ ρ)) • (c - lam • y₀)) t := by
  have hd1 := (Real.hasDerivAt_mittagLefflerOne_mul_rpow hρ (-lam) ht).smul_const y₀
  have hd2 := (Real.hasDerivAt_rpow_mul_mittagLeffler_add_one hρ (-lam) ht).smul_const c
  have hfun : caputoCauchySol ρ lam y₀ c = fun s : ℝ ↦
      Real.mittagLefflerOne ρ (-lam * s ^ ρ) • y₀ +
        (s ^ ρ * Real.mittagLeffler ρ (ρ + 1) (-lam * s ^ ρ)) • c :=
    funext (caputoCauchySol_def ρ lam y₀ c)
  rw [hfun]
  refine (hd1.add hd2).congr_deriv ?_
  rw [smul_sub, smul_smul]
  module

/-- Riemann–Liouville integrability of order $1 - \rho$ for the derivative of `caputoCauchySol`
when $0 < \rho < 1$ and $t > 0$. -/
theorem riemannLiouvilleIntegrable_deriv_caputoCauchySol {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (lam : ℝ) (y₀ c : E) {t : ℝ} (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv (caputoCauchySol ρ lam y₀ c)) t := by
  have hbase := Real.riemannLiouvilleIntegrable_rpow_mul_mittagLeffler_self
    hρ0 (sub_pos.mpr hρ1) (-lam) ht.le
  rw [riemannLiouvilleIntegrable_iff] at hbase ⊢
  have hsmul : IntegrableOn (fun s : ℝ ↦
      (((t - s) ^ ((1 - ρ) - 1) / Real.Gamma (1 - ρ)) *
        (s ^ (ρ - 1) * Real.mittagLeffler ρ ρ (-lam * s ^ ρ))) • (c - lam • y₀))
      (Set.Ioo 0 t) :=
    hbase.smul_const (c - lam • y₀)
  refine hsmul.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  rw [(hasDerivAt_caputoCauchySol hρ0 lam y₀ c hs.1).deriv, smul_smul]

/-- Order-$1$ ODE verification: for $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{caputoCauchySol}\ 1\ \lambda\ y_0\ c\ t +
\lambda\,\mathrm{caputoCauchySol}\ 1\ \lambda\ y_0\ c\ t = c$. -/
theorem deriv_caputoCauchySol_add_smul (lam : ℝ) (y₀ c : E) {t : ℝ} (ht : 0 < t) :
    deriv (caputoCauchySol 1 lam y₀ c) t + lam • caputoCauchySol 1 lam y₀ c t = c := by
  have hderiv : deriv (caputoCauchySol 1 lam y₀ c) t =
      Real.exp (-lam * t) • (c - lam • y₀) := by
    rw [(hasDerivAt_caputoCauchySol one_pos lam y₀ c ht).deriv, sub_self, Real.rpow_zero, one_mul,
      Real.rpow_one, Real.mittagLeffler_one_one]
  have hshift := Real.mul_mittagLeffler_one_two (-lam * t)
  rw [hderiv, caputoCauchySol_def, Real.rpow_one, Real.mittagLefflerOne_one, one_add_one_eq_two,
    smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
  have hcoef : Real.exp (-lam * t) + lam * (t * Real.mittagLeffler 1 2 (-lam * t)) = 1 := by
    linear_combination -hshift
  calc (Real.exp (-lam * t) • c - (Real.exp (-lam * t) * lam) • y₀) +
        ((lam * Real.exp (-lam * t)) • y₀ +
          (lam * (t * Real.mittagLeffler 1 2 (-lam * t))) • c)
      = (Real.exp (-lam * t) + lam * (t * Real.mittagLeffler 1 2 (-lam * t))) • c := by
          module
    _ = c := by rw [hcoef, one_smul]

end CaputoCauchySolDefs

section CaputoCauchyBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Fractional ODE verification: on a real Banach space $E$, for $0 < \rho < 1$ and $t > 0$,
${}^C D_{0^+}^\rho (\mathrm{caputoCauchySol}\ \rho\ \lambda\ y_0\ c)(t) +
\lambda\,\mathrm{caputoCauchySol}\ \rho\ \lambda\ y_0\ c\ t = c$. -/
theorem caputoDeriv_caputoCauchySol_add_smul {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (lam : ℝ) (y₀ c : E) {t : ℝ} (ht : 0 < t) :
    caputoDeriv ρ 0 (caputoCauchySol ρ lam y₀ c) t + lam • caputoCauchySol ρ lam y₀ c t = c := by
  rw [caputoDeriv_def]
  have hcongr : riemannLiouvilleIntegral (1 - ρ) 0 (deriv (caputoCauchySol ρ lam y₀ c)) t =
      riemannLiouvilleIntegral (1 - ρ) 0
        (fun s : ℝ ↦ (s ^ (ρ - 1) * Real.mittagLeffler ρ ρ (-lam * s ^ ρ)) • (c - lam • y₀)) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ (hasDerivAt_caputoCauchySol hρ0 lam y₀ c hs.1).deriv
  have hpull : riemannLiouvilleIntegral (1 - ρ) 0
        (fun s : ℝ ↦ (s ^ (ρ - 1) * Real.mittagLeffler ρ ρ (-lam * s ^ ρ)) • (c - lam • y₀)) t =
      (riemannLiouvilleIntegral (1 - ρ) 0
        (fun s : ℝ ↦ s ^ (ρ - 1) * Real.mittagLeffler ρ ρ (-lam * s ^ ρ)) t) • (c - lam • y₀) := by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_smul, smul_eq_mul]
  rw [hcongr, hpull,
    Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self hρ0 (sub_pos.mpr hρ1) (-lam) ht,
    show ρ + (1 - ρ) - 1 = 0 by ring, Real.rpow_zero, one_mul,
    show ρ + (1 - ρ) = 1 by ring, ← Real.mittagLefflerOne_def,
    caputoCauchySol_def, smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
  have hshift := Real.mul_mittagLeffler_add_left hρ0 1 (-lam * t ^ ρ)
  rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at hshift
  have hcoef : Real.mittagLefflerOne ρ (-lam * t ^ ρ) +
      lam * (t ^ ρ * Real.mittagLeffler ρ (ρ + 1) (-lam * t ^ ρ)) = 1 := by
    linear_combination -hshift
  calc (Real.mittagLefflerOne ρ (-lam * t ^ ρ) • c -
          (Real.mittagLefflerOne ρ (-lam * t ^ ρ) * lam) • y₀) +
        ((lam * Real.mittagLefflerOne ρ (-lam * t ^ ρ)) • y₀ +
          (lam * (t ^ ρ * Real.mittagLeffler ρ (ρ + 1) (-lam * t ^ ρ))) • c)
      = (Real.mittagLefflerOne ρ (-lam * t ^ ρ) +
          lam * (t ^ ρ * Real.mittagLeffler ρ (ρ + 1) (-lam * t ^ ρ))) • c := by
          module
    _ = c := by rw [hcoef, one_smul]

end CaputoCauchyBanach

private lemma integrableOn_deriv_of_riemannLiouvilleIntegrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ t : ℝ} {y : ℝ → E}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hy_rl : RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv y) t) :
    IntegrableOn (deriv y) (Set.Ioo 0 t) := by
  rw [riemannLiouvilleIntegrable_iff] at hy_rl
  let φ : ℝ → ℝ := fun τ ↦ Real.Gamma (1 - ρ) * (t - τ) ^ ρ
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioo 0 t)) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  have hsmul_meas : AEStronglyMeasurable (deriv y) (volume.restrict (Set.Ioo 0 t)) := by
    refine (hφ_meas.smul hy_rl.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have htτ : 0 < t - τ := sub_pos.mpr hτ.2
    have hG : Real.Gamma (1 - ρ) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hρ1)).ne'
    change (Real.Gamma (1 - ρ) * (t - τ) ^ ρ) •
        (((t - τ) ^ (1 - ρ - 1) / Real.Gamma (1 - ρ)) • deriv y τ) = deriv y τ
    rw [smul_smul, show (1 - ρ) - 1 = -ρ by ring]
    have hpow : (t - τ) ^ ρ * (t - τ) ^ (-ρ) = 1 := by
      rw [← Real.rpow_add htτ, add_neg_cancel, Real.rpow_zero]
    rw [show Real.Gamma (1 - ρ) * (t - τ) ^ ρ * ((t - τ) ^ (-ρ) / Real.Gamma (1 - ρ)) = 1 by
      calc _ = (Real.Gamma (1 - ρ) / Real.Gamma (1 - ρ)) * ((t - τ) ^ ρ * (t - τ) ^ (-ρ)) := by
              ring
        _ = 1 := by rw [div_self hG, hpow, mul_one], one_smul]
  refine (hy_rl.norm.const_mul (Real.Gamma (1 - ρ) * t ^ ρ)).mono' hsmul_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have htτ : 0 < t - τ := sub_pos.mpr hτ.2
  have hG_pos : 0 < Real.Gamma (1 - ρ) := Real.Gamma_pos_of_pos (sub_pos.mpr hρ1)
  have hrpow_le : (t - τ) ^ ρ ≤ t ^ ρ := Real.rpow_le_rpow htτ.le (by linarith [hτ.1]) hρ0.le
  rw [show (1 - ρ) - 1 = -ρ by ring, norm_smul,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg htτ.le _) hG_pos.le)]
  have hpow : (t - τ) ^ ρ * (t - τ) ^ (-ρ) = 1 := by
    rw [← Real.rpow_add htτ, add_neg_cancel, Real.rpow_zero]
  have hcancel : Real.Gamma (1 - ρ) * (t - τ) ^ ρ * ((t - τ) ^ (-ρ) / Real.Gamma (1 - ρ)) = 1 := by
    calc _ = (Real.Gamma (1 - ρ) / Real.Gamma (1 - ρ)) * ((t - τ) ^ ρ * (t - τ) ^ (-ρ)) := by
            ring
      _ = 1 := by rw [div_self hG_pos.ne', hpow, mul_one]
  calc ‖deriv y τ‖
      = (Real.Gamma (1 - ρ) * (t - τ) ^ ρ) *
          (((t - τ) ^ (-ρ) / Real.Gamma (1 - ρ)) * ‖deriv y τ‖) := by
          rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (Real.Gamma (1 - ρ) * t ^ ρ) *
          (((t - τ) ^ (-ρ) / Real.Gamma (1 - ρ)) * ‖deriv y τ‖) := by gcongr

private lemma integrableOn_sub_rpow_mul_sub_rpow_Ioo {α β a x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hax : a < x) :
    IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1) * (s - a) ^ β) (Set.Ioo a x) := by
  let m : ℝ := (a + x) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmx : m < x := by dsimp only [m]; linarith
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (x - s) ^ (α - 1) * (s - a) ^ β)
      (volume.restrict (Set.Ioo a x)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).mul
      (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).1.ne'))
  have h1 : IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1) * (s - a) ^ β) (Set.Ioc a m) := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ β) volume 0 (m - a) :=
      intervalIntegral.intervalIntegrable_rpow' hβ
    have hsub : IntervalIntegrable (fun s : ℝ ↦ (s - a) ^ β) volume a m := by
      simpa [sub_self] using h0.comp_sub_right a
    have hpow : IntegrableOn (fun s : ℝ ↦ (s - a) ^ β) (Set.Ioo a m) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ham.le).mp hsub
    have hcont : ContinuousOn (fun s : ℝ ↦ |(x - s) ^ (α - 1)|) (Set.Icc a m) :=
      (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (show x - s ≠ 0 by linarith [(mem_Icc.mp hs).2, hmx])).abs
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hIoo : IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1) * (s - a) ^ β) (Set.Ioo a m) := by
      refine (hpow.const_mul (max M 0)).mono' (hmeas.mono_set (Ioo_subset_Ioo_right hmx.le)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsa : 0 < s - a := sub_pos.mpr hs.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hsa _)]
      have hbd := hM s (Ioo_subset_Icc_self hs)
      rw [Real.norm_eq_abs, abs_abs] at hbd
      exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (Real.rpow_nonneg hsa.le _)
    exact hIoo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have h2 : IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1) * (s - a) ^ β) (Set.Ioo m x) := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - m) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hsub : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ (α - 1)) volume m x := by
      simpa [sub_self] using (h0.comp_sub_left x).symm
    have hpow : IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1)) (Set.Ioo m x) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hmx.le).mp hsub
    have hcont : ContinuousOn (fun s : ℝ ↦ |(s - a) ^ β|) (Set.Icc m x) :=
      (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
        fun s hs ↦ Or.inl (show s - a ≠ 0 by linarith [(mem_Icc.mp hs).1, ham])).abs
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (hpow.const_mul (max M 0)).mono' (hmeas.mono_set (Ioo_subset_Ioo_left ham.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hxs : 0 < x - s := sub_pos.mpr hs.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hxs _)]
    have hbd := hM s (Ioo_subset_Icc_self hs)
    rw [Real.norm_eq_abs, abs_abs] at hbd
    calc (x - s) ^ (α - 1) * |(s - a) ^ β|
        ≤ (x - s) ^ (α - 1) * max M 0 :=
          mul_le_mul_of_nonneg_left (hbd.trans (le_max_left _ _)) (Real.rpow_nonneg hxs.le _)
      _ = max M 0 * (x - s) ^ (α - 1) := mul_comm _ _
  refine (h1.union h2).mono_set fun s hs ↦ ?_
  rcases le_or_gt s m with hsm | hms
  · exact Or.inl ⟨hs.1, hsm⟩
  · exact Or.inr ⟨hms, hs.2⟩

private lemma integral_beta_kernel_eq_one {ρ τ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτt : τ < t) :
    ∫ s in Set.Ioo τ t,
      ((t - s) ^ (ρ - 1) / Real.Gamma ρ) * ((s - τ) ^ (-ρ) / Real.Gamma (1 - ρ)) = 1 := by
  have hG1 : 0 < Real.Gamma (1 - ρ) := Real.Gamma_pos_of_pos (sub_pos.mpr hρ1)
  have hrl := riemannLiouvilleIntegral_sub_rpow hρ0 (by linarith : -1 < -ρ) hτt
  rw [riemannLiouvilleIntegral_def] at hrl
  have hpull : ∫ s in Set.Ioo τ t,
        ((t - s) ^ (ρ - 1) / Real.Gamma ρ) * ((s - τ) ^ (-ρ) / Real.Gamma (1 - ρ)) =
      (Real.Gamma (1 - ρ))⁻¹ *
        ∫ s in Set.Ioo τ t, ((t - s) ^ (ρ - 1) / Real.Gamma ρ) • (s - τ) ^ (-ρ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul]; ring
  rw [hpull, hrl, show -ρ + 1 = 1 - ρ by ring, show ρ + -ρ + 1 = 1 by ring,
    show ρ + -ρ = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
    inv_mul_cancel₀ hG1.ne']

section CaputoCauchyInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ### Caputo–Volterra Inversion and Uniqueness -/

/-- **Caputo–Volterra right-inversion under minimal regularity**: on a real Banach space $E$,
for $0 < \rho < 1$, if $y : \mathbb{R} \to E$ is continuous on $[0, T]$, differentiable at every
point of $(0, T]$, and has $(1 - \rho)$-Riemann–Liouville integrable derivative at every point of
$(0, T]$, then $(I_{0^+}^\rho ({}^C D_{0^+}^\rho y))(t) = y(t) - y(0)$ for all $t \in [0, T]$. -/
theorem riemannLiouvilleIntegral_caputoDeriv_of_continuousOn_Icc {ρ T : ℝ} {y : ℝ → E}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_diff : ∀ s ∈ Set.Ioc 0 T, DifferentiableAt ℝ y s)
    (hy_rl : ∀ s ∈ Set.Ioc 0 T, RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv y) s) :
    ∀ t ∈ Set.Icc 0 T, riemannLiouvilleIntegral ρ 0 (caputoDeriv ρ 0 y) t = y t - y 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  · have htT : t ≤ T := ht.2
    have hdy_int : IntegrableOn (deriv y) (Set.Ioo 0 t) :=
      integrableOn_deriv_of_riemannLiouvilleIntegrable hρ0 hρ1 (hy_rl t ⟨ht0, htT⟩)
    have hftc : ∫ τ in Set.Ioo 0 t, deriv y τ = y t - y 0 := by
      have hint_iv : IntervalIntegrable (deriv y) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mpr hdy_int
      have hderiv_Ioo : ∀ x ∈ Set.Ioo 0 t, HasDerivAt y (deriv y x) x := fun x hx ↦
        (hy_diff x ⟨hx.1, hx.2.le.trans htT⟩).hasDerivAt
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0.le
        (hy_cont.mono (Icc_subset_Icc_right htT)) hderiv_Ioo hint_iv
      rwa [intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo] at heq
    let μ : Measure ℝ := volume.restrict (Set.Ioo 0 t)
    have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    let κ : ℝ → ℝ → ℝ := fun s τ ↦
      ((t - s) ^ (ρ - 1) / Real.Gamma ρ) * ((s - τ) ^ (-ρ) / Real.Gamma (1 - ρ))
    let K : ℝ × ℝ → E := {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦ κ p.1 p.2 • deriv y p.2
    have hGρ : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ0
    have hG1ρ : 0 < Real.Gamma (1 - ρ) := Real.Gamma_pos_of_pos (sub_pos.mpr hρ1)
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (ρ - 1) / Real.Gamma ρ :=
        ((measurable_const.sub measurable_fst).pow_const _).div_const _
      have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (-ρ) / Real.Gamma (1 - ρ) :=
        ((measurable_fst.sub measurable_snd).pow_const _).div_const _
      exact (hm1.mul hm2).aestronglyMeasurable.smul hdy_int.aestronglyMeasurable.comp_snd
    have hK_slice_τ : ∀ τ ∈ Set.Ioo 0 t, ∀ s ∈ Set.Ioo 0 t,
        K (s, τ) = (Set.Ioo τ t).indicator (fun s ↦ κ s τ • deriv y τ) s := by
      intro τ hτ s hs
      by_cases hτs : τ < s
      · simp [K, hτs, indicator_of_mem (show s ∈ Set.Ioo τ t from ⟨hτs, hs.2⟩)]
      · simp [K, hτs]
    have hK_int : Integrable K (μ.prod μ) := by
      rw [integrable_prod_iff' hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hsub : Set.Ioo τ t ⊆ Set.Ioo 0 t := Ioo_subset_Ioo_left hτ.1.le
        have hκ_int : IntegrableOn (fun s ↦ κ s τ) (Set.Ioo τ t) := by
          have hbase := integrableOn_sub_rpow_mul_sub_rpow_Ioo hρ0 (by linarith : -1 < -ρ) hτ.2
          have hcongr : IntegrableOn
              (fun s : ℝ ↦ (Real.Gamma ρ * Real.Gamma (1 - ρ))⁻¹ *
                ((t - s) ^ (ρ - 1) * (s - τ) ^ (-ρ))) (Set.Ioo τ t) :=
            hbase.const_mul _
          refine hcongr.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
          dsimp only [κ]
          field_simp [hGρ.ne', hG1ρ.ne']
        have hint : Integrable ((Set.Ioo τ t).indicator (fun s ↦ κ s τ • deriv y τ)) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          exact hκ_int.smul_const (deriv y τ)
        exact hint.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact (hK_slice_τ τ hτ s hs).symm)
      · refine hdy_int.norm.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hsub : Set.Ioo τ t ⊆ Set.Ioo 0 t := Ioo_subset_Ioo_left hτ.1.le
        calc ‖deriv y τ‖
            = (∫ s in Set.Ioo τ t, κ s τ) * ‖deriv y τ‖ := by
              rw [integral_beta_kernel_eq_one hρ0 hρ1 hτ.2, one_mul]
          _ = ∫ s, (Set.Ioo τ t).indicator (fun s ↦ κ s τ * ‖deriv y τ‖) s ∂μ := by
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
                integral_mul_const]
          _ = ∫ s, ‖K (s, τ)‖ ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [hK_slice_τ τ hτ s hs, norm_indicator_eq_indicator_norm]
              by_cases hsτ : s ∈ Set.Ioo τ t
              · have hκ_nn : 0 ≤ κ s τ :=
                  mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hsτ.2).le _) hGρ.le)
                    (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hsτ.1).le _) hG1ρ.le)
                rw [indicator_of_mem hsτ, indicator_of_mem hsτ, norm_smul,
                  Real.norm_of_nonneg hκ_nn]
              · simp [indicator_of_notMem hsτ]
    have hlhs : riemannLiouvilleIntegral ρ 0 (caputoDeriv ρ 0 y) t = ∫ s, ∫ τ, K (s, τ) ∂μ ∂μ := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Set.Ioo 0 s ⊆ Set.Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
      have hslice : ∫ τ, K (s, τ) ∂μ = ∫ τ, (Set.Ioo 0 s).indicator
          (fun τ ↦ ((t - s) ^ (ρ - 1) / Real.Gamma ρ) •
            (((s - τ) ^ (-ρ) / Real.Gamma (1 - ρ)) • deriv y τ)) τ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        by_cases hτs : τ < s
        · simp [K, κ, hτs, indicator_of_mem (show τ ∈ Set.Ioo 0 s from ⟨hτ.1, hτs⟩), smul_smul]
        · simp [K, hτs]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul, caputoDeriv_def, riemannLiouvilleIntegral_def,
        show (1 - ρ) - 1 = -ρ by ring]
    have hrhs : ∫ τ, ∫ s, K (s, τ) ∂μ ∂μ = y t - y 0 := by
      rw [← hftc]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hsub : Set.Ioo τ t ⊆ Set.Ioo 0 t := Ioo_subset_Ioo_left hτ.1.le
      have hslice : ∫ s, K (s, τ) ∂μ =
          ∫ s, (Set.Ioo τ t).indicator (fun s ↦ κ s τ • deriv y τ) s ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hK_slice_τ τ hτ s hs
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul_const, integral_beta_kernel_eq_one hρ0 hρ1 hτ.2, one_smul]
    rw [hlhs, ← integral_prod K hK_int, integral_prod_symm K hK_int, hrhs]

/-- **Global uniqueness for the linear Caputo Cauchy problem** ($0 < \rho < 1$): on a real Banach
space $E$, if $y : \mathbb{R} \to E$ is continuous on $[0, T]$, satisfies $y(0) = y_0$, is
differentiable on $(0, T]$ with $(1 - \rho)$-Riemann–Liouville integrable derivative, and solves
${}^C D_{0^+}^\rho y(t) + \lambda\,y(t) = c$ on $(0, T]$, then $y(t) =
\mathrm{caputoCauchySol}\ \rho\ \lambda\ y_0\ c\ t$ for all $t \in [0, T]$. -/
theorem eq_caputoCauchySol_of_caputoDeriv_eq {ρ T lam : ℝ} {y : ℝ → E} {y₀ c : E}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hy0 : y 0 = y₀)
    (hy_diff : ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ y t)
    (hy_rl : ∀ t ∈ Set.Ioc 0 T, RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv y) t)
    (hy_eq : ∀ t ∈ Set.Ioc 0 T, caputoDeriv ρ 0 y t + lam • y t = c) :
    ∀ t ∈ Set.Icc 0 T, y t = caputoCauchySol ρ lam y₀ c t := by
  let v : ℝ → E := fun t ↦ y t - caputoCauchySol ρ lam y₀ c t
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    hy_cont.sub ((continuousOn_caputoCauchySol hρ0 lam y₀ c).mono fun _ h ↦ h.1)
  have hv0 : v 0 = 0 := by simp [v, hy0, hρ0]
  have hv_diff : ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ v t := fun t ht ↦
    (hy_diff t ht).sub (hasDerivAt_caputoCauchySol hρ0 lam y₀ c ht.1).differentiableAt
  have hv_rl : ∀ t ∈ Set.Ioc 0 T, RiemannLiouvilleIntegrable (1 - ρ) 0 (deriv v) t := by
    intro t ht
    have hsub := (hy_rl t ht).sub
      (riemannLiouvilleIntegrable_deriv_caputoCauchySol hρ0 hρ1 lam y₀ c ht.1)
    rw [riemannLiouvilleIntegrable_iff] at hsub ⊢
    refine hsub.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hsT : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hds : deriv v s = deriv y s - deriv (caputoCauchySol ρ lam y₀ c) s :=
      deriv_sub (hy_diff s hsT) (hasDerivAt_caputoCauchySol hρ0 lam y₀ c hs.1).differentiableAt
    dsimp only
    rw [Pi.sub_apply, hds]
  have hv_caputo : ∀ t ∈ Set.Ioc 0 T, caputoDeriv ρ 0 v t = (-lam) • v t := by
    intro t ht
    rw [caputoDeriv_def]
    have hcongr : riemannLiouvilleIntegral (1 - ρ) 0 (deriv v) t =
        riemannLiouvilleIntegral (1 - ρ) 0
          (deriv y - deriv (caputoCauchySol ρ lam y₀ c)) t := by
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hsT : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      exact deriv_sub (hy_diff s hsT)
        (hasDerivAt_caputoCauchySol hρ0 lam y₀ c hs.1).differentiableAt
    rw [hcongr, riemannLiouvilleIntegral_sub (hy_rl t ht)
        (riemannLiouvilleIntegrable_deriv_caputoCauchySol hρ0 hρ1 lam y₀ c ht.1),
      ← caputoDeriv_def, ← caputoDeriv_def]
    have h1 : caputoDeriv ρ 0 y t = c - lam • y t := eq_sub_of_add_eq (hy_eq t ht)
    have h2 : caputoDeriv ρ 0 (caputoCauchySol ρ lam y₀ c) t =
        c - lam • caputoCauchySol ρ lam y₀ c t :=
      eq_sub_of_add_eq (caputoDeriv_caputoCauchySol_add_smul hρ0 hρ1 lam y₀ c ht.1)
    rw [h1, h2]
    dsimp only [v]
    module
  have hv_int : ∀ t ∈ Set.Icc 0 T, v t = (-lam) • riemannLiouvilleIntegral ρ 0 v t := by
    intro t ht
    have hinv := riemannLiouvilleIntegral_caputoDeriv_of_continuousOn_Icc hρ0 hρ1 hv_cont hv_diff
      hv_rl t ht
    rw [hv0, sub_zero] at hinv
    rw [← hinv, ← riemannLiouvilleIntegral_const_smul]
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    exact hv_caputo s ⟨hs.1, hs.2.le.trans ht.2⟩
  have hv_norm_le : ∀ t ∈ Set.Icc 0 T,
      ‖v t‖ ≤ |lam| * riemannLiouvilleIntegral ρ 0 (fun s ↦ ‖v s‖) t := by
    intro t ht
    rw [hv_int t ht, norm_smul, Real.norm_eq_abs, abs_neg]
    gcongr
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hGρ : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ0
    rw [norm_smul, Real.norm_of_nonneg
      (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGρ.le), smul_eq_mul]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont.norm
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_bd : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ M := fun t ht ↦ by
    have h := hM₀ t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left M₀ 0)
  have hiter : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T,
      ‖v t‖ ≤ M * (|lam| * t ^ ρ) ^ k / Real.Gamma (k * ρ + 1) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simpa using hM_bd t ht
    | succ k ih =>
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht0
      · rw [hv0, norm_zero, Real.zero_rpow hρ0.ne', mul_zero, zero_pow (Nat.succ_ne_zero k),
          mul_zero, zero_div]
      · have hcont_rpow : ContinuousOn (fun s : ℝ ↦ s ^ ((k : ℝ) * ρ)) (Set.Icc 0 t) :=
          ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by positivity)
        have hmono := riemannLiouvilleIntegral_mono_on hρ0
          (ContinuousOn.riemannLiouvilleIntegrable hρ0
            (hv_cont.norm.mono (Icc_subset_Icc_right ht.2)))
          (ContinuousOn.riemannLiouvilleIntegrable hρ0
            (continuousOn_const.mul hcont_rpow))
          (fun s hs ↦ by
            have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
            have hpow : (s ^ ρ) ^ k = s ^ ((k : ℝ) * ρ) := by
              rw [← Real.rpow_natCast (s ^ ρ), ← Real.rpow_mul hs.1.le, mul_comm]
            calc ‖v s‖ ≤ M * (|lam| * s ^ ρ) ^ k / Real.Gamma (k * ρ + 1) := ih s hs_mem
              _ = (M * |lam| ^ k / Real.Gamma (k * ρ + 1)) * s ^ ((k : ℝ) * ρ) := by
                  rw [mul_pow, hpow]; ring)
        have hmono' : riemannLiouvilleIntegral ρ 0 (fun s ↦ ‖v s‖) t ≤
            riemannLiouvilleIntegral ρ 0
              ((M * |lam| ^ k / Real.Gamma (k * ρ + 1)) • fun s ↦ (s - 0) ^ ((k : ℝ) * ρ)) t := by
          refine hmono.trans_eq ?_
          refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
          simp [smul_eq_mul]
        rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
          riemannLiouvilleIntegral_sub_rpow hρ0
            (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hρ0.le] : -1 < (k : ℝ) * ρ) ht0,
          sub_zero] at hmono'
        have hG_pos : 0 < Real.Gamma ((k : ℝ) * ρ + 1) := Real.Gamma_pos_of_pos (by positivity)
        have hpow_t : (t ^ ρ) ^ (k + 1) = t ^ (ρ + (k : ℝ) * ρ) := by
          rw [← Real.rpow_natCast (t ^ ρ), ← Real.rpow_mul ht0.le]
          congr 1; push_cast; ring
        have hcalc : |lam| * riemannLiouvilleIntegral ρ 0 (fun s ↦ ‖v s‖) t ≤
            M * (|lam| * t ^ ρ) ^ (k + 1) / Real.Gamma ((↑(k + 1) : ℝ) * ρ + 1) := by
          calc |lam| * riemannLiouvilleIntegral ρ 0 (fun s ↦ ‖v s‖) t
              ≤ |lam| * ((M * |lam| ^ k / Real.Gamma (k * ρ + 1)) *
                  (Real.Gamma (k * ρ + 1) / Real.Gamma (ρ + k * ρ + 1) * t ^ (ρ + k * ρ))) :=
                mul_le_mul_of_nonneg_left hmono' (abs_nonneg lam)
            _ = M * (|lam| ^ (k + 1) * t ^ (ρ + k * ρ)) / Real.Gamma (ρ + k * ρ + 1) := by
                rw [pow_succ']
                field_simp [hG_pos.ne']
            _ = M * (|lam| * t ^ ρ) ^ (k + 1) / Real.Gamma ((↑(k + 1) : ℝ) * ρ + 1) := by
                rw [mul_pow, hpow_t, show (↑(k + 1) : ℝ) * ρ + 1 = ρ + k * ρ + 1 by
                  push_cast; ring]
        exact (hv_norm_le t ht).trans hcalc
  intro t ht
  have hsum := Complex.summable_pow_div_norm_Gamma (α := (ρ : ℂ)) (by simpa using hρ0)
    (1 : ℂ) (R := |lam| * t ^ ρ) (mul_nonneg (abs_nonneg lam) (Real.rpow_nonneg ht.1 ρ))
  have hcongr : (fun k : ℕ ↦ (|lam| * t ^ ρ) ^ k / Real.Gamma (k * ρ + 1)) =
      fun k : ℕ ↦ (|lam| * t ^ ρ) ^ k / ‖Complex.Gamma ((ρ : ℂ) * k + 1)‖ := by
    ext k
    have hG_pos : 0 < Real.Gamma (k * ρ + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hcast : (ρ : ℂ) * (k : ℂ) + 1 = (((k : ℝ) * ρ + 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG_pos.le]
  have htend : Tendsto (fun k : ℕ ↦ M * (|lam| * t ^ ρ) ^ k / Real.Gamma (k * ρ + 1))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (|lam| * t ^ ρ) ^ k / Real.Gamma (k * ρ + 1)) atTop (𝓝 0) := by
      rw [hcongr]
      exact hsum.tendsto_atTop_zero
    simpa [mul_zero, mul_div_assoc] using (tendsto_const_nhds (x := M)).mul h0
  have hv_le_zero : ‖v t‖ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k t ht)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hv_le_zero)

end CaputoCauchyInversion

section CaputoCauchyOrderOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Global uniqueness for the order-$1$ linear Cauchy problem**: on a normed space $E$ over
$\mathbb{R}$, if $y : \mathbb{R} \to E$ is continuous on $[0, T]$, satisfies $y(0) = y_0$, is
differentiable on $(0, T]$, and solves $y'(t) + \lambda\,y(t) = c$ on $(0, T]$, then
$y(t) = \mathrm{caputoCauchySol}\ 1\ \lambda\ y_0\ c\ t$ for all $t \in [0, T]$. -/
theorem eq_caputoCauchySol_of_deriv_eq {T lam : ℝ} {y : ℝ → E} {y₀ c : E}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hy0 : y 0 = y₀)
    (hy_diff : ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ y t)
    (hy_eq : ∀ t ∈ Set.Ioc 0 T, deriv y t + lam • y t = c) :
    ∀ t ∈ Set.Icc 0 T, y t = caputoCauchySol 1 lam y₀ c t := by
  let v : ℝ → E := fun t ↦ y t - caputoCauchySol 1 lam y₀ c t
  let w : ℝ → E := fun t ↦ Real.exp (lam * t) • v t
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).smul
      (hy_cont.sub ((continuousOn_caputoCauchySol one_pos lam y₀ c).mono fun _ h ↦ h.1))
  have hw0 : w 0 = 0 := by simp [w, v, hy0]
  have hw_deriv : ∀ t ∈ Set.Ioc 0 T, HasDerivAt w 0 t := by
    intro t ht
    have hv_d : HasDerivAt v (deriv y t - deriv (caputoCauchySol 1 lam y₀ c) t) t :=
      (hy_diff t ht).hasDerivAt.sub
        (hasDerivAt_caputoCauchySol one_pos lam y₀ c ht.1).differentiableAt.hasDerivAt
    have hv_val : deriv y t - deriv (caputoCauchySol 1 lam y₀ c) t = (-lam) • v t := by
      have h1 : deriv y t = c - lam • y t := eq_sub_of_add_eq (hy_eq t ht)
      have h2 : deriv (caputoCauchySol 1 lam y₀ c) t = c - lam • caputoCauchySol 1 lam y₀ c t :=
        eq_sub_of_add_eq (deriv_caputoCauchySol_add_smul lam y₀ c ht.1)
      rw [h1, h2]
      dsimp only [v]
      module
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul lam).exp
    rw [hv_val] at hv_d
    refine (hexp.smul hv_d).congr_deriv ?_
    rw [smul_smul]
    module
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [hy0, caputoCauchySol_zero one_pos]
  · have hconst : ∀ ε ∈ Set.Ioo 0 t, w ε = w t := fun ε hε ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Ioc 0 t) (f := w) (C := 0)
        (fun s hs ↦ (hw_deriv s ⟨hs.1, hs.2.trans ht.2⟩).differentiableAt)
        (fun s hs ↦ by rw [(hw_deriv s ⟨hs.1, hs.2.trans ht.2⟩).deriv, norm_zero])
        (convex_Ioc 0 t) ⟨hε.1, hε.2.le⟩ ⟨ht0, le_rfl⟩
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
      exact hmvt.symm
    have htend0 : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) := by
      have hcw : ContinuousWithinAt w (Set.Icc 0 T) 0 := hw_cont 0 ⟨le_rfl, ht0.le.trans ht.2⟩
      exact hcw.tendsto.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT ht0) fun ε hε ↦ ⟨hε.1.le, hε.2.le.trans ht.2⟩))
    have htendt : Tendsto w (𝓝[>] 0) (𝓝 (w t)) :=
      tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsGT ht0) fun ε hε ↦ (hconst ε hε).symm)
    have hwt0 : w t = 0 := (tendsto_nhds_unique htendt htend0).trans hw0
    have hvt0 : v t = 0 := (smul_eq_zero.mp hwt0).resolve_left (Real.exp_pos _).ne'
    exact sub_eq_zero.mp hvt0

end CaputoCauchyOrderOne

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Concrete positive $\rho = 1$ specialization:
`caputoCauchySol 1 lam y₀ c t = exp (-lam * t) • y₀ + (t * E_{1, 2}(-lam * t)) • c`. -/
theorem caputoCauchySol_one (lam : ℝ) (y₀ c : E) (t : ℝ) :
    caputoCauchySol 1 lam y₀ c t =
      Real.exp (-lam * t) • y₀ + (t * Real.mittagLeffler 1 2 (-lam * t)) • c := by
  rw [caputoCauchySol_def, Real.rpow_one, Real.mittagLefflerOne_one, one_add_one_eq_two]

/-- Concrete positive $\rho = 1$ closed form for $\lambda \ne 0$:
`caputoCauchySol 1 lam y₀ c t = exp (-lam * t) • y₀ + ((1 - exp (-lam * t)) / lam) • c`. -/
theorem caputoCauchySol_one_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (y₀ c : E) (t : ℝ) :
    caputoCauchySol 1 lam y₀ c t =
      Real.exp (-lam * t) • y₀ + ((1 - Real.exp (-lam * t)) / lam) • c := by
  rw [caputoCauchySol_one]
  congr 2
  have hshift := Real.mul_mittagLeffler_one_two (-lam * t)
  have hmul : (-lam) * (t * Real.mittagLeffler 1 2 (-lam * t)) = Real.exp (-lam * t) - 1 := by
    linear_combination hshift
  field_simp [hlam]
  rw [show -(t * lam) = -lam * t by ring]
  linear_combination -hmul

/-- Concrete positive nonzero steady-state witness at $\rho = 1/2$, $\lambda = 1$, $y_0 = c = 1$:
`caputoCauchySol (1 / 2) 1 (1 : ℝ) 1 t = 1` for all $t \in \mathbb{R}$. -/
theorem caputoCauchySol_steady_half_one (t : ℝ) :
    caputoCauchySol (1 / 2) 1 (1 : ℝ) 1 t = 1 := by
  simpa using caputoCauchySol_steady (E := ℝ) (by norm_num) 1 1 t

/-- Sharpness witness for the initial condition $y(0) = y_0$ in
`eq_caputoCauchySol_of_caputoDeriv_eq`: at $\rho = 1/2$, $\lambda = 1$, $c = 0$, $T = 1$,
$y(t) = E_{1/2}(-t^{1/2})$ satisfies every regularity, integrability, and fractional ODE
hypothesis of `eq_caputoCauchySol_of_caputoDeriv_eq` on $[0, 1]$, yet
$y(1) \ne \mathrm{caputoCauchySol}\ (1/2)\ 1\ 0\ 0\ 1 = 0$ when $y(0) = 0$ is omitted. -/
theorem not_eq_caputoCauchySol_of_init_dropped :
    let y : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne (1 / 2) (-t ^ (1 / 2 : ℝ))
    ContinuousOn y (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Ioc 0 1, DifferentiableAt ℝ y t) ∧
      (∀ t ∈ Set.Ioc 0 1, RiemannLiouvilleIntegrable (1 - 1 / 2) 0 (deriv y) t) ∧
      (∀ t ∈ Set.Ioc 0 1, caputoDeriv (1 / 2) 0 y t + (1 : ℝ) • y t = 0) ∧
      y 1 ≠ caputoCauchySol (1 / 2) 1 (0 : ℝ) 0 1 := by
  have hy_eq_sol : (fun t : ℝ ↦ Real.mittagLefflerOne (1 / 2) (-t ^ (1 / 2 : ℝ))) =
      caputoCauchySol (1 / 2) 1 (1 : ℝ) 0 := by
    ext t
    rw [caputoCauchySol_def, neg_one_mul, smul_eq_mul, mul_one, smul_eq_mul, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hy_eq_sol]
    exact (continuousOn_caputoCauchySol (by norm_num) 1 (1 : ℝ) 0).mono fun _ h ↦ h.1
  · intro t ht
    rw [hy_eq_sol]
    exact (hasDerivAt_caputoCauchySol (by norm_num) 1 (1 : ℝ) 0 ht.1).differentiableAt
  · intro t ht
    rw [hy_eq_sol]
    exact riemannLiouvilleIntegrable_deriv_caputoCauchySol (by norm_num) (by norm_num) 1 (1 : ℝ) 0
      ht.1
  · intro t ht
    rw [hy_eq_sol]
    exact caputoDeriv_caputoCauchySol_add_smul (by norm_num) (by norm_num) 1 (1 : ℝ) 0 ht.1
  · dsimp only
    rw [Real.one_rpow, Real.mittagLefflerOne_def, caputoCauchySol_def, smul_eq_mul, mul_zero,
      smul_eq_mul, mul_zero, add_zero]
    exact (Real.mittagLeffler_neg_pos (by norm_num) (by norm_num) (by norm_num) zero_le_one).ne'

/-- Sharpness witness for the initial condition $y(0) = y_0$ in `eq_caputoCauchySol_of_deriv_eq`:
$y(t) = \mathrm{e}^{-t}$ satisfies every regularity and ODE hypothesis for $y' + y = 0$ on
$[0, 1]$, yet $y(1) \ne \mathrm{caputoCauchySol}\ 1\ 1\ 0\ 0\ 1 = 0$ when $y(0) = 0$ is omitted. -/
theorem not_eq_caputoCauchySol_one_of_init_dropped :
    let y : ℝ → ℝ := fun t ↦ Real.exp (-t)
    ContinuousOn y (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Ioc 0 1, DifferentiableAt ℝ y t) ∧
      (∀ t ∈ Set.Ioc 0 1, deriv y t + (1 : ℝ) • y t = 0) ∧
      y 1 ≠ caputoCauchySol 1 1 (0 : ℝ) 0 1 := by
  refine ⟨(Continuous.continuousOn (by fun_prop)), fun t _ ↦ (by fun_prop), fun t _ ↦ ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    rw [hd.deriv, one_smul, neg_add_cancel]
  · simp [caputoCauchySol_def, (Real.exp_pos _).ne']

/-- Sharpness witness for $\rho < 1$ in `caputoDeriv_caputoCauchySol_add_smul`: at $\rho = 1$,
$\lambda = 1$, $y_0 = 1$, $c = 0$, $t = 1$, `caputoDeriv 1 0` vanishes identically (since
`Real.Gamma 0 = 0`), leaving `0 + exp (-1) ≠ 0`. -/
theorem caputoDeriv_one_caputoCauchySol_add_smul_ne :
    caputoDeriv 1 0 (caputoCauchySol 1 1 (1 : ℝ) 0) 1 +
      (1 : ℝ) • caputoCauchySol 1 1 (1 : ℝ) 0 1 ≠ 0 := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def, sub_self, Real.Gamma_zero,
    caputoCauchySol_one]
  simp [(Real.exp_pos _).ne']

end Witnesses

end PaperLib.MeasureTheory
