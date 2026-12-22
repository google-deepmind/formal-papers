module

public import PaperLib.Probability.Diffusion.Generator

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Characteristic Roots and Kummer Integral Building Blocks for Affine Resolvent ODEs

This module develops the characteristic quadratic and Kummer confluent hypergeometric integral
machinery for the one-dimensional affine-coefficient resolvent differential equation
$$\mathcal{L}^0 \psi(u) - \lambda \psi(u)
  := \frac{1}{2}\sigma^2 u^2 \psi''(u) + (a u + c)\psi'(u) - \lambda \psi(u) = 0$$
on $(0, \infty)$ for $a, c \in \mathbb{R}$, $\sigma > 0$, and $\lambda > 0$:

1. **Characteristic quadratic, roots, and differential operator**:
   `affineCharPoly`, `affineCharDisc`, `affineCharRootPos`, `affineCharRootNeg`,
   `affineCharRootStar`, `affineBoundaryExp`, `affineDriftScale`, `affineDriftParam`, and
   `affineDiffOp`, together with root ordering $\rho_- < \rho^* < \rho_+$ and Vieta identities.
2. **Beta and Gamma Kummer moments** (`kummerBetaMom`, `kummerGammaNegMom`, `kummerGammaPosMom`):
   global integrability on $(0, 1)$ and $(0, \infty)$, parametric differentiation under the
   integral sign for all moment orders $k \in \mathbb{N}$, exact Kummer ODE identities via
   integration by parts, and the unified inverse-scale chain rule `kummer_inv_chain_rule`
   transforming Kummer solutions $w$ into $C^2(0, \infty)$ solutions $u^{\rho_-} w(\kappa/u)$ of
   $\mathcal{L}^0\psi - \lambda\psi = 0$.

## Main declarations

* `ProbabilityTheory.affineCharPoly`, `ProbabilityTheory.affineCharDisc`,
  `ProbabilityTheory.affineCharRootPos`, `ProbabilityTheory.affineCharRootNeg`,
  `ProbabilityTheory.affineCharRootStar`, `ProbabilityTheory.affineBoundaryExp`,
  `ProbabilityTheory.affineDriftScale`, `ProbabilityTheory.affineDriftParam`,
  `ProbabilityTheory.affineDiffOp`.
* `ProbabilityTheory.kummerBetaMom`, `ProbabilityTheory.kummerGammaNegMom`,
  `ProbabilityTheory.kummerGammaPosMom`.
* `ProbabilityTheory.integrableOn_Ioo_rpow_one_sub`,
  `ProbabilityTheory.integrableOn_Ioi_rpow_mul_exp`,
  `ProbabilityTheory.integrableOn_Ioi_rpow_one_add_exp`,
  `ProbabilityTheory.hasDerivAt_kummerBetaMom`, `ProbabilityTheory.hasDerivAt_kummerGammaNegMom`,
  `ProbabilityTheory.hasDerivAt_kummerGammaPosMom`, `ProbabilityTheory.kummerBetaMom_ode`,
  `ProbabilityTheory.kummerGammaNegMom_ode`, `ProbabilityTheory.kummerGammaPosMom_ode`,
  `ProbabilityTheory.kummer_inv_chain_rule`.

## References

* Platon Promyslov, *Smoothness of the survival probability in models with a random environment:
  the annuity and mixed cases*, arXiv:2608.06565 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Characteristic quadratic, roots, exponents, and differential operator -/

section ParametersAndCharacteristic

/-- Characteristic quadratic $Q(\rho) = \frac{1}{2}\sigma^2 \rho^2 + (a - \frac{1}{2}\sigma^2)\rho
- \lambda$ of the affine resolvent operator $\mathcal{L}^0 - \lambda$. -/
@[expose] def affineCharPoly (a σ lam ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ ^ 2 * ρ ^ 2 + (a - (1 / 2 : ℝ) * σ ^ 2) * ρ - lam

lemma affineCharPoly_def (a σ lam ρ : ℝ) :
    affineCharPoly a σ lam ρ =
      (1 / 2 : ℝ) * σ ^ 2 * ρ ^ 2 + (a - (1 / 2 : ℝ) * σ ^ 2) * ρ - lam := rfl

/-- Discriminant $(a - \frac{1}{2}\sigma^2)^2 + 2\sigma^2\lambda$ of `affineCharPoly`. -/
@[expose] def affineCharDisc (a σ lam : ℝ) : ℝ :=
  (a - (1 / 2 : ℝ) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam

lemma affineCharDisc_def (a σ lam : ℝ) :
    affineCharDisc a σ lam = (a - (1 / 2 : ℝ) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam := rfl

/-- Larger characteristic root $\rho_+ > 0$ of `affineCharPoly`. -/
@[expose] def affineCharRootPos (a σ lam : ℝ) : ℝ :=
  (-(a - (1 / 2 : ℝ) * σ ^ 2) + Real.sqrt (affineCharDisc a σ lam)) / σ ^ 2

lemma affineCharRootPos_def (a σ lam : ℝ) :
    affineCharRootPos a σ lam =
      (-(a - (1 / 2 : ℝ) * σ ^ 2) + Real.sqrt (affineCharDisc a σ lam)) / σ ^ 2 := rfl

/-- Smaller characteristic root $\rho_- < 0$ of `affineCharPoly`. -/
@[expose] def affineCharRootNeg (a σ lam : ℝ) : ℝ :=
  (-(a - (1 / 2 : ℝ) * σ ^ 2) - Real.sqrt (affineCharDisc a σ lam)) / σ ^ 2

lemma affineCharRootNeg_def (a σ lam : ℝ) :
    affineCharRootNeg a σ lam =
      (-(a - (1 / 2 : ℝ) * σ ^ 2) - Real.sqrt (affineCharDisc a σ lam)) / σ ^ 2 := rfl

/-- Integrability threshold $\rho^* = 1 - 2a/\sigma^2 = \rho_+ + \rho_-$. -/
@[expose] def affineCharRootStar (a σ : ℝ) : ℝ := 1 - 2 * a / σ ^ 2

lemma affineCharRootStar_def (a σ : ℝ) : affineCharRootStar a σ = 1 - 2 * a / σ ^ 2 := rfl

/-- Boundary exponent $\beta = 2 - 2a/\sigma^2 = 1 + \rho^*$. -/
@[expose] def affineBoundaryExp (a σ : ℝ) : ℝ := 2 - 2 * a / σ ^ 2

lemma affineBoundaryExp_def (a σ : ℝ) : affineBoundaryExp a σ = 2 - 2 * a / σ ^ 2 := rfl

/-- Drift exponential scale $\kappa = 2|c|/\sigma^2$. -/
@[expose] def affineDriftScale (c σ : ℝ) : ℝ := 2 * |c| / σ ^ 2

lemma affineDriftScale_def (c σ : ℝ) : affineDriftScale c σ = 2 * |c| / σ ^ 2 := rfl

/-- Signed drift parameter $2c/\sigma^2$ in Liouville's Wronskian formula. -/
@[expose] def affineDriftParam (c σ : ℝ) : ℝ := 2 * c / σ ^ 2

lemma affineDriftParam_def (c σ : ℝ) : affineDriftParam c σ = 2 * c / σ ^ 2 := rfl

/-- Affine-coefficient diffusion generator
$\mathcal{L}^0\psi(u) = \frac{1}{2}\sigma^2 u^2 \psi''(u) + (a u + c)\psi'(u)$. -/
@[expose] def affineDiffOp (a c σ : ℝ) (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  diffusionGenerator (fun x ↦ a * x + c) (fun x ↦ σ ^ 2 * x ^ 2) ψ u

lemma affineDiffOp_def (a c σ : ℝ) (ψ : ℝ → ℝ) :
    affineDiffOp a c σ ψ =
      diffusionGenerator (fun x ↦ a * x + c) (fun x ↦ σ ^ 2 * x ^ 2) ψ := rfl

@[simp, grind =]
lemma affineDiffOp_apply (a c σ : ℝ) (ψ : ℝ → ℝ) (u : ℝ) :
    affineDiffOp a c σ ψ u =
      (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * deriv (deriv ψ) u + (a * u + c) * deriv ψ u := by
  rw [affineDiffOp, diffusionGenerator_apply]; ring

/-- Discriminant of `affineCharPoly` is strictly positive for $\sigma > 0$, $\lambda > 0$. -/
theorem affineCharDisc_pos (a : ℝ) {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    0 < affineCharDisc a σ lam := by
  rw [affineCharDisc_def]; positivity

private lemma abs_lt_sqrt_affineCharDisc (a : ℝ) {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    |a - (1 / 2 : ℝ) * σ ^ 2| < Real.sqrt (affineCharDisc a σ lam) := by
  rw [← Real.sqrt_sq_eq_abs, affineCharDisc_def]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))

/-- Larger characteristic root $\rho_+ = \mathrm{affineCharRootPos}(a, \sigma, \lambda)$ is strictly
positive for $\sigma > 0$, $\lambda > 0$. -/
theorem affineCharRootPos_pos (a : ℝ) {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    0 < affineCharRootPos a σ lam := by
  rw [affineCharRootPos_def]
  have hlt := abs_lt.mp (abs_lt_sqrt_affineCharDisc a hσ hlam)
  exact div_pos (by linarith) (sq_pos_of_pos hσ)

/-- Smaller characteristic root $\rho_- = \mathrm{affineCharRootNeg}(a, \sigma, \lambda)$ is
strictly negative for $\sigma > 0$, $\lambda > 0$. -/
theorem affineCharRootNeg_lt_zero (a : ℝ) {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    affineCharRootNeg a σ lam < 0 := by
  rw [affineCharRootNeg_def]
  have hlt := abs_lt.mp (abs_lt_sqrt_affineCharDisc a hσ hlam)
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hσ)

/-- Root sum identity $\rho_- + \rho_+ = \rho^* = 1 - 2a/\sigma^2$. -/
theorem affineCharRootNeg_add_affineCharRootPos (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (lam : ℝ) :
    affineCharRootNeg a σ lam + affineCharRootPos a σ lam = affineCharRootStar a σ := by
  rw [affineCharRootNeg_def, affineCharRootPos_def, affineCharRootStar_def]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]; ring

private lemma affineCharRoot_sq_simplify (a σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    σ ^ 2 ≠ 0 ∧ Real.sqrt (affineCharDisc a σ lam) ^ 2 = affineCharDisc a σ lam ∧
      affineCharDisc a σ lam = (a - (1 / 2 : ℝ) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam :=
  ⟨(sq_pos_of_pos hσ).ne', Real.sq_sqrt (affineCharDisc_pos a hσ hlam).le,
    affineCharDisc_def a σ lam⟩

/-- Vieta product identity $\rho_- \rho_+ = -2\lambda/\sigma^2$. -/
theorem affineCharRootNeg_mul_affineCharRootPos (a : ℝ) {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    affineCharRootNeg a σ lam * affineCharRootPos a σ lam = -2 * lam / σ ^ 2 := by
  rw [affineCharRootNeg_def, affineCharRootPos_def]
  obtain ⟨hσ2, hsq, hdisc⟩ := affineCharRoot_sq_simplify a σ lam hσ hlam
  field_simp [hσ2]; nlinarith [hsq, hdisc]

/-- Strict ordering $\rho_- < \rho^* < \rho_+$ for $\sigma > 0$, $\lambda > 0$. -/
theorem affineCharRootNeg_lt_rootStar_lt_rootPos (a : ℝ) {σ lam : ℝ} (hσ : 0 < σ)
    (hlam : 0 < lam) :
    affineCharRootNeg a σ lam < affineCharRootStar a σ ∧
      affineCharRootStar a σ < affineCharRootPos a σ lam := by
  rw [← affineCharRootNeg_add_affineCharRootPos a hσ.ne' lam]
  exact ⟨lt_add_of_pos_right _ (affineCharRootPos_pos a hσ hlam),
    by linarith [affineCharRootNeg_lt_zero a hσ hlam]⟩

/-- $\rho_+$ annihilates the characteristic quadratic `affineCharPoly`. -/
theorem affineCharPoly_rootPos (a : ℝ) {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    affineCharPoly a σ lam (affineCharRootPos a σ lam) = 0 := by
  rw [affineCharPoly_def, affineCharRootPos_def]
  obtain ⟨hσ2, hsq, hdisc⟩ := affineCharRoot_sq_simplify a σ lam hσ hlam
  field_simp [hσ2]; nlinarith [hsq, hdisc]

/-- $\rho_-$ annihilates the characteristic quadratic `affineCharPoly`. -/
theorem affineCharPoly_rootNeg (a : ℝ) {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    affineCharPoly a σ lam (affineCharRootNeg a σ lam) = 0 := by
  rw [affineCharPoly_def, affineCharRootNeg_def]
  obtain ⟨hσ2, hsq, hdisc⟩ := affineCharRoot_sq_simplify a σ lam hσ hlam
  field_simp [hσ2]; nlinarith [hsq, hdisc]

/-- Evaluating `affineCharPoly` at $\rho^* = 1 - 2a/\sigma^2$ yields $-\lambda < 0$. -/
theorem affineCharPoly_rootStar (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (lam : ℝ) :
    affineCharPoly a σ lam (affineCharRootStar a σ) = -lam := by
  rw [affineCharPoly_def, affineCharRootStar_def]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]; ring

end ParametersAndCharacteristic

/-! ### 2. Integrability helpers and Kummer Beta/Gamma moments -/

section KummerMoments

private lemma setIntegral_three_comb {s : Set ℝ} {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : IntegrableOn f₀ s) (h₁ : IntegrableOn f₁ s) (h₂ : IntegrableOn f₂ s) (c₀ c₁ c₂ : ℝ) :
    ∫ x in s, (c₂ * f₂ x + c₁ * f₁ x + c₀ * f₀ x) =
      c₂ * (∫ x in s, f₂ x) + c₁ * (∫ x in s, f₁ x) + c₀ * (∫ x in s, f₀ x) := by
  have hi21 : IntegrableOn (fun x ↦ c₂ * f₂ x + c₁ * f₁ x) s :=
    (h₂.const_mul c₂).add (h₁.const_mul c₁)
  have hi0 : IntegrableOn (fun x ↦ c₀ * f₀ x) s := h₀.const_mul c₀
  rw [integral_add hi21 hi0, integral_add (h₂.const_mul c₂) (h₁.const_mul c₁),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Beta kernel $s \mapsto s^{p-1}(1-s)^q$ is integrable on $(0, 1)$ whenever $p > 0$ and
$q > -1$. -/
theorem integrableOn_Ioo_rpow_one_sub {p q : ℝ} (hp : 0 < p) (hq : -1 < q) :
    IntegrableOn (fun s : ℝ ↦ s ^ (p - 1) * (1 - s) ^ q) (Ioo 0 1) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (p - 1) * (1 - s) ^ q) (Ioc 0 (1 / 2)) := by
    have hrpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (p - 1)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hcont : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ q) (uIcc 0 (1 / 2)) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs; simp only [Pi.sub_apply, id_eq]; left; linarith [hs.2]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (hrpow.mul_continuousOn hcont)
  have h2 : IntegrableOn (fun s : ℝ ↦ s ^ (p - 1) * (1 - s) ^ q) (Ioc (1 / 2) 1) := by
    have hrpow : IntervalIntegrable (fun t : ℝ ↦ t ^ q) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' hq
    have hsub : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ q) volume (1 / 2) 1 := by
      have hsym := (hrpow.comp_sub_left 1).symm
      rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at hsym
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (p - 1)) (uIcc (1 / 2) 1) :=
      continuousOn_id.rpow_const fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs; simp only [id_eq]; left; linarith [hs.1]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (hsub.continuousOn_mul hcont)
  refine (h1.union h2).mono_set fun s hs ↦ ?_
  rcases le_or_gt s (1 / 2) with hs1 | hs1
  · exact Or.inl ⟨hs.1, hs1⟩
  · exact Or.inr ⟨hs1, hs.2.le⟩

/-- Exponentially damped power $t \mapsto t^m e^{-r t}$ is integrable on $(0, \infty)$ for
$m > -1$ and $r > 0$. -/
theorem integrableOn_Ioi_rpow_mul_exp {m r : ℝ} (hm : -1 < m) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-r * t)) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-r * t)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow' hm).mul_continuousOn
        ((continuous_const.mul continuous_id).rexp).continuousOn)
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-r * t)) (Ioi 1) := by
    let M : ℝ := max m 0
    have hG := Real.GammaIntegral_convergent (s := M + 1) (by linarith [le_max_right m 0])
    have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * (r * t) ^ M) (Ioi 0) := by
      have hG' : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ M) (Ioi (r * 0)) := by
        simpa [mul_zero, add_sub_cancel_right] using hG
      exact (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x ^ M) 0 hr).mpr hG'
    have hdom : IntegrableOn (fun t : ℝ ↦ r ^ (-M) * (Real.exp (-(r * t)) * (r * t) ^ M))
        (Ioi 1) := (hcomp.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
    refine hdom.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    · exact ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_trans zero_lt_one ht).ne').mul
        ((continuous_const.mul continuous_id).rexp).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hr_pow : r ^ (-M) * (r * t) ^ M = t ^ M := by
        rw [mul_rpow hr.le ht0.le, ← mul_assoc, ← rpow_add hr, neg_add_cancel, rpow_zero, one_mul]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le)]
      calc t ^ m * Real.exp (-r * t)
          ≤ t ^ M * Real.exp (-r * t) :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le ht1 (le_max_left m 0))
              (exp_pos _).le
        _ = r ^ (-M) * (Real.exp (-(r * t)) * (r * t) ^ M) := by
            rw [← hr_pow, neg_mul]; ring
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)
  exact hunion ▸ h1.union h2

/-- Exponentially damped shifted Beta integrand $t \mapsto t^\alpha (1+t)^\beta e^{-r t}$ is
integrable on $(0, \infty)$ for $\alpha > -1$, $\beta \in \mathbb{R}$, and $r > 0$. -/
theorem integrableOn_Ioi_rpow_one_add_exp {α β r : ℝ} (hα : -1 < α) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ α * (1 + t) ^ β * Real.exp (-r * t)) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ α * (1 + t) ^ β * Real.exp (-r * t)) (Ioc 0 1) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ β * Real.exp (-r * t)) (uIcc 0 1) := by
      refine ContinuousOn.mul ?_ ((continuous_const.mul continuous_id).rexp).continuousOn
      exact (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; simp only [Pi.add_apply, id_eq]; left; linarith [ht.1]
    have hmul : IntegrableOn (fun t : ℝ ↦ t ^ α * ((1 + t) ^ β * Real.exp (-r * t))) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((intervalIntegral.intervalIntegrable_rpow' hα).mul_continuousOn hcont)
    exact hmul.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioc
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ α * (1 + t) ^ β * Real.exp (-r * t)) (Ioi 1) := by
    let B : ℝ := max β 0
    have hB0 : 0 ≤ B := le_max_right β 0
    have hdom := (integrableOn_Ioi_rpow_mul_exp (m := α + B) (by linarith) hr).mono_set
      (Ioi_subset_Ioi zero_le_one)
    refine (hdom.const_mul ((2 : ℝ) ^ B)).mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono
        fun t ht ↦ ?_)
    · have ht_pos : ∀ t ∈ Ioi (1 : ℝ), 0 < t := fun _ h ↦ lt_trans zero_lt_one h
      refine (((continuousOn_id.rpow_const fun t h ↦ Or.inl (ht_pos t h).ne').mul
        ((continuousOn_const.add continuousOn_id).rpow_const fun t h ↦ ?_)).mul
        ((continuous_const.mul continuous_id).rexp).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
      simp only [Pi.add_apply, id_eq]; exact Or.inl (by linarith [ht_pos t h])
    · have ht1 : (1 : ℝ) < t := ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      have h1t : (1 + t) ^ β ≤ (2 * t) ^ B :=
        (rpow_le_rpow_of_exponent_le (by linarith) (le_max_left β 0)).trans
          (rpow_le_rpow (by linarith) (by linarith) hB0)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (rpow_nonneg (by linarith) _))
          (exp_pos _).le)]
      calc t ^ α * (1 + t) ^ β * Real.exp (-r * t)
          ≤ t ^ α * (2 * t) ^ B * Real.exp (-r * t) := by gcongr
        _ = (2 : ℝ) ^ B * (t ^ (α + B) * Real.exp (-r * t)) := by
            rw [mul_rpow zero_le_two ht0.le, rpow_add ht0]; ring
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)
  exact hunion ▸ h1.union h2

private lemma hasDerivAt_integral_Ioi_exp_neg {L g : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hL_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ L t)
    (hg_meas : ∀ x ∈ Ioo (x₀ / 2) (2 * x₀),
      AEStronglyMeasurable (fun t ↦ Real.exp (-x * L t) * g t) (volume.restrict (Ioi 0)))
    (hd_meas : AEStronglyMeasurable (fun t ↦ -L t * Real.exp (-x₀ * L t) * g t)
      (volume.restrict (Ioi 0)))
    (hint₀ : IntegrableOn (fun t ↦ Real.exp (-x₀ * L t) * g t) (Ioi 0))
    (hbound : IntegrableOn (fun t ↦ L t * |g t| * Real.exp (-(x₀ / 2) * L t)) (Ioi 0)) :
    HasDerivAt (fun x ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-x * L t) * g t)
      (∫ t in Ioi (0 : ℝ), -L t * Real.exp (-x₀ * L t) * g t) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-x * L t) * g t
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -L t * Real.exp (-x * L t) * g t
  let s := Ioo (x₀ / 2) (2 * x₀)
  have hs : s ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) :=
    eventually_of_mem hs hg_meas
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∀ x ∈ s, ‖F' x t‖ ≤ L t * |g t| * Real.exp (-(x₀ / 2) * L t) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht x hx ↦ ?_
    have hLt := hL_nonneg t ht
    rw [Real.norm_eq_abs, show F' x t = (-L t) * Real.exp (-x * L t) * g t from rfl,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg hLt, abs_of_pos (exp_pos _)]
    have hexp : Real.exp (-x * L t) ≤ Real.exp (-(x₀ / 2) * L t) :=
      Real.exp_le_exp.mpr (by nlinarith [hx.1])
    calc L t * Real.exp (-x * L t) * |g t|
        = L t * |g t| * Real.exp (-x * L t) := by ring
      _ ≤ L t * |g t| * Real.exp (-(x₀ / 2) * L t) := by gcongr
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ x ∈ s, HasDerivAt (F · t) (F' x t) x :=
    .of_forall fun t x _ ↦ by
      have hd := ((hasDerivAt_neg x).mul_const (L t)).exp.mul_const (g t)
      exact hd.congr_deriv (by dsimp [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hint₀ hd_meas h_bound
    hbound h_diff).2

/-- Kummer Beta moment $\int_0^1 s^k e^{\varepsilon x s} s^{p-1}(1-s)^q\,\mathrm{d}s$. -/
@[expose] def kummerBetaMom (k : ℕ) (ε p q x : ℝ) : ℝ :=
  ∫ s in Ioo (0 : ℝ) 1, s ^ k * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q

lemma kummerBetaMom_def (k : ℕ) (ε p q x : ℝ) :
    kummerBetaMom k ε p q x =
      ∫ s in Ioo (0 : ℝ) 1, s ^ k * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q := rfl

/-- Kummer Gamma moment on $(1, \infty)$:
$\int_0^\infty (1+t)^k e^{-x(1+t)} (1+t)^{p-1} t^q\,\mathrm{d}t$. -/
@[expose] def kummerGammaNegMom (k : ℕ) (p q x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (1 + t) ^ k * Real.exp (-x * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q

lemma kummerGammaNegMom_def (k : ℕ) (p q x : ℝ) :
    kummerGammaNegMom k p q x =
      ∫ t in Ioi (0 : ℝ), (1 + t) ^ k * Real.exp (-x * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q := rfl

/-- Kummer Gamma moment on $(0, \infty)$:
$\int_0^\infty t^k e^{-x t} t^{p-1} (1+t)^q\,\mathrm{d}t$. -/
@[expose] def kummerGammaPosMom (k : ℕ) (p q x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-x * t) * t ^ (p - 1) * (1 + t) ^ q

lemma kummerGammaPosMom_def (k : ℕ) (p q x : ℝ) :
    kummerGammaPosMom k p q x =
      ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-x * t) * t ^ (p - 1) * (1 + t) ^ q := rfl

/-- Integrability of the `kummerBetaMom` integrand on $(0, 1)$. -/
theorem integrableOn_kummerBetaMom (k : ℕ) (ε : ℝ) {p q : ℝ} (hp : 0 < p) (hq : -1 < q)
    (x : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q)
      (Ioo 0 1) := by
  have hbeta := (integrableOn_Ioo_rpow_one_sub hp hq).const_mul (Real.exp (|ε * x|))
  refine hbeta.mono' ?_ ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  · have hcont : ContinuousOn
        (fun s : ℝ ↦ s ^ k * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q) (Ioo 0 1) :=
      (((continuousOn_pow k).mul ((continuous_const.mul continuous_id).rexp).continuousOn).mul
        (continuousOn_id.rpow_const fun (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hr.1.ne')).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const
          fun (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) ↦
            Or.inl (by simp only [Pi.sub_apply, id_eq]; exact (sub_pos.mpr hr.2).ne'))
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · have hsk : s ^ k ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
    have hexp : Real.exp (ε * x * s) ≤ Real.exp |ε * x| :=
      Real.exp_le_exp.mpr (by nlinarith [le_abs_self (ε * x), neg_le_abs (ε * x), hs.1, hs.2])
    have hnn : 0 ≤ s ^ k * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (exp_pos _).le)
        (rpow_nonneg hs.1.le _)) (rpow_nonneg (sub_pos.mpr hs.2).le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc s ^ k * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q
        ≤ 1 * Real.exp |ε * x| * (s ^ (p - 1) * (1 - s) ^ q) := by
          rw [mul_assoc (s ^ k * Real.exp _)]
          exact mul_le_mul (mul_le_mul hsk hexp (exp_pos _).le zero_le_one) le_rfl
            (mul_nonneg (rpow_nonneg hs.1.le _) (rpow_nonneg (sub_pos.mpr hs.2).le _))
            (by positivity)
      _ = Real.exp |ε * x| * (s ^ (p - 1) * (1 - s) ^ q) := by rw [one_mul]

/-- Integrability of the `kummerGammaNegMom` integrand on $(0, \infty)$. -/
theorem integrableOn_kummerGammaNegMom (k : ℕ) {p q x : ℝ} (hq : -1 < q) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ k * Real.exp (-x * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q)
      (Ioi 0) := by
  have hbase : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-x) * (t ^ q * (1 + t) ^ ((k : ℝ) + p - 1) * Real.exp (-x * t)))
      (Ioi 0) :=
    (integrableOn_Ioi_rpow_one_add_exp (α := q) (β := (k : ℝ) + p - 1) hq hx).const_mul
      (Real.exp (-x))
  refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have h1t : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
  have hrp : (1 + t) ^ ((k : ℝ) + p - 1) = (1 + t) ^ (k : ℝ) * (1 + t) ^ (p - 1) := by
    rw [show (k : ℝ) + p - 1 = (k : ℝ) + (p - 1) by ring, rpow_add h1t]
  dsimp only
  rw [← rpow_natCast (1 + t) k, mul_add, mul_one, Real.exp_add, hrp]
  ring

/-- Integrability of the `kummerGammaPosMom` integrand on $(0, \infty)$. -/
theorem integrableOn_kummerGammaPosMom (k : ℕ) {p q x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-x * t) * t ^ (p - 1) * (1 + t) ^ q) (Ioi 0) := by
  have hbase : IntegrableOn
      (fun t : ℝ ↦ t ^ ((k : ℝ) + p - 1) * (1 + t) ^ q * Real.exp (-x * t)) (Ioi 0) :=
    integrableOn_Ioi_rpow_one_add_exp (α := (k : ℝ) + p - 1) (β := q) (by linarith) hx
  refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  have hrp : t ^ ((k : ℝ) + p - 1) = t ^ (k : ℝ) * t ^ (p - 1) := by
    rw [show (k : ℝ) + p - 1 = (k : ℝ) + (p - 1) by ring, rpow_add ht0]
  dsimp only
  rw [← rpow_natCast t k, hrp]
  ring

/-- Derivative of `kummerBetaMom k` with respect to $x \in \mathbb{R}$. -/
theorem hasDerivAt_kummerBetaMom (k : ℕ) (ε : ℝ) {p q : ℝ} (hp : 0 < p) (hq : -1 < q)
    (x₀ : ℝ) :
    HasDerivAt (kummerBetaMom k ε p q) (ε * kummerBetaMom (k + 1) ε p q x₀) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x s ↦ s ^ k * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q
  let F' : ℝ → ℝ → ℝ :=
    fun x s ↦ ε * (s ^ (k + 1) * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q)
  have hs : Ioo (x₀ - 1) (x₀ + 1) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ioo 0 1)) :=
    eventually_of_mem hs fun x _ ↦ (integrableOn_kummerBetaMom k ε hp hq x).aestronglyMeasurable
  have hint₀ : IntegrableOn (F x₀) (Ioo 0 1) := integrableOn_kummerBetaMom k ε hp hq x₀
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ioo 0 1)) :=
    ((integrableOn_kummerBetaMom (k + 1) ε hp hq x₀).const_mul ε).aestronglyMeasurable
  let B : ℝ := |ε| * Real.exp (|ε| * (|x₀| + 1))
  have hbound : IntegrableOn (fun s : ℝ ↦ B * (s ^ (p - 1) * (1 - s) ^ q)) (Ioo 0 1) :=
    (integrableOn_Ioo_rpow_one_sub hp hq).const_mul B
  have h_bound : ∀ᵐ s ∂(volume.restrict (Ioo 0 1)),
      ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ‖F' x s‖ ≤ B * (s ^ (p - 1) * (1 - s) ^ q) := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs x hx ↦ ?_
    have hx_abs : |x| ≤ |x₀| + 1 := abs_le.mpr ⟨by linarith [neg_le_abs x₀, hx.1],
      by linarith [le_abs_self x₀, hx.2]⟩
    have hexp : Real.exp (ε * x * s) ≤ Real.exp (|ε| * (|x₀| + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul_le : |ε| * |x| * s ≤ |ε| * (|x₀| + 1) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx_abs (abs_nonneg _)) hs.2.le hs.1.le
          (mul_nonneg (abs_nonneg _) (by positivity))
      calc ε * x * s ≤ |ε * x * s| := le_abs_self _
        _ = |ε| * |x| * s := by rw [abs_mul, abs_mul, abs_of_pos hs.1]
        _ ≤ |ε| * (|x₀| + 1) * 1 := hmul_le
        _ = |ε| * (|x₀| + 1) := mul_one _
    have hsk1 : s ^ (k + 1) ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
    have hnn1 : 0 ≤ (1 - s) ^ q := rpow_nonneg (sub_pos.mpr hs.2).le _
    have hnn2 : 0 ≤ s ^ (p - 1) := rpow_nonneg hs.1.le _
    rw [Real.norm_eq_abs, show F' x s = ε * (s ^ (k + 1) * Real.exp (ε * x * s) * s ^ (p - 1) *
        (1 - s) ^ q) from rfl, abs_mul,
      abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (exp_pos _).le)
        hnn2) hnn1)]
    have hprod : s ^ (k + 1) * Real.exp (ε * x * s) ≤ 1 * Real.exp (|ε| * (|x₀| + 1)) :=
      mul_le_mul hsk1 hexp (exp_pos _).le zero_le_one
    calc |ε| * (s ^ (k + 1) * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q)
        = |ε| * ((s ^ (k + 1) * Real.exp (ε * x * s)) * (s ^ (p - 1) * (1 - s) ^ q)) := by ring
      _ ≤ |ε| * ((1 * Real.exp (|ε| * (|x₀| + 1))) * (s ^ (p - 1) * (1 - s) ^ q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (mul_nonneg hnn2 hnn1))
              (abs_nonneg _)
      _ = B * (s ^ (p - 1) * (1 - s) ^ q) := by dsimp [B]; ring
  have h_diff : ∀ᵐ s ∂(volume.restrict (Ioo 0 1)),
      ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), HasDerivAt (F · s) (F' x s) x :=
    .of_forall fun s x _ ↦ by
      have hd := (((hasDerivAt_id x).const_mul ε).mul_const s).exp
      have hd2 := ((hd.const_mul (s ^ k)).mul_const (s ^ (p - 1))).mul_const ((1 - s) ^ q)
      refine hd2.congr_deriv ?_
      dsimp [F']; rw [pow_succ]; ring
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hint₀ hF'_meas
    h_bound hbound h_diff).2
  change HasDerivAt (kummerBetaMom k ε p q) (∫ s in Ioo 0 1, F' x₀ s) x₀ at hder
  simpa only [F', integral_const_mul, kummerBetaMom] using hder

/-- Derivative of `kummerGammaNegMom k` with respect to $x > 0$. -/
theorem hasDerivAt_kummerGammaNegMom (k : ℕ) {p q x₀ : ℝ} (hq : -1 < q) (hx₀ : 0 < x₀) :
    HasDerivAt (kummerGammaNegMom k p q) (-kummerGammaNegMom (k + 1) p q x₀) x₀ := by
  let L : ℝ → ℝ := fun t ↦ 1 + t
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ k * (1 + t) ^ (p - 1) * t ^ q
  have hL : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ L t := fun t ht ↦ by dsimp [L]; linarith [mem_Ioi.mp ht]
  have hrew (x : ℝ) : (fun t ↦ Real.exp (-x * L t) * g t) =
      fun t ↦ (1 + t) ^ k * Real.exp (-x * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q := by
    ext t; dsimp [L, g]; ring
  have hd_rew : (fun t ↦ -L t * Real.exp (-x₀ * L t) * g t) =
      fun t ↦ -((1 + t) ^ (k + 1) * Real.exp (-x₀ * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q) := by
    ext t; dsimp [L, g]; rw [pow_succ]; ring
  have hbound : IntegrableOn (fun t ↦ L t * |g t| * Real.exp (-(x₀ / 2) * L t)) (Ioi 0) := by
    refine (integrableOn_kummerGammaNegMom (k + 1) (p := p) hq (half_pos hx₀)).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := mem_Ioi.mp ht
    have h1t : 0 < 1 + t := by linarith
    dsimp [L, g]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1t.le _) (rpow_nonneg h1t.le _))
      (rpow_nonneg ht0.le _)), pow_succ]; ring
  have hres := hasDerivAt_integral_Ioi_exp_neg hx₀ hL
    (fun x hx ↦ (hrew x ▸ integrableOn_kummerGammaNegMom k hq
      (lt_trans (half_pos hx₀) hx.1)).aestronglyMeasurable)
    (hd_rew ▸ ((integrableOn_kummerGammaNegMom (k + 1) hq hx₀).neg).aestronglyMeasurable)
    (hrew x₀ ▸ integrableOn_kummerGammaNegMom k hq hx₀) hbound
  simp_rw [hrew] at hres
  rw [hd_rew, integral_neg] at hres
  exact hres

/-- Derivative of `kummerGammaPosMom k` with respect to $x > 0$. -/
theorem hasDerivAt_kummerGammaPosMom (k : ℕ) {p q x₀ : ℝ} (hp : 0 < p) (hx₀ : 0 < x₀) :
    HasDerivAt (kummerGammaPosMom k p q) (-kummerGammaPosMom (k + 1) p q x₀) x₀ := by
  let L : ℝ → ℝ := fun t ↦ t
  let g : ℝ → ℝ := fun t ↦ t ^ k * t ^ (p - 1) * (1 + t) ^ q
  have hL : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ L t := fun _ ht ↦ (mem_Ioi.mp ht).le
  have hrew (x : ℝ) : (fun t ↦ Real.exp (-x * L t) * g t) =
      fun t ↦ t ^ k * Real.exp (-x * t) * t ^ (p - 1) * (1 + t) ^ q := by
    ext t; dsimp [L, g]; ring
  have hd_rew : (fun t ↦ -L t * Real.exp (-x₀ * L t) * g t) =
      fun t ↦ -(t ^ (k + 1) * Real.exp (-x₀ * t) * t ^ (p - 1) * (1 + t) ^ q) := by
    ext t; dsimp [L, g]; rw [pow_succ]; ring
  have hbound : IntegrableOn (fun t ↦ L t * |g t| * Real.exp (-(x₀ / 2) * L t)) (Ioi 0) := by
    refine (integrableOn_kummerGammaPosMom (k + 1) (q := q) hp (half_pos hx₀)).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp [L, g]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht0.le _) (rpow_nonneg ht0.le _))
      (rpow_nonneg (by linarith) _)), pow_succ]; ring
  have hres := hasDerivAt_integral_Ioi_exp_neg hx₀ hL
    (fun x hx ↦ (hrew x ▸ integrableOn_kummerGammaPosMom k hp
      (lt_trans (half_pos hx₀) hx.1)).aestronglyMeasurable)
    (hd_rew ▸ ((integrableOn_kummerGammaPosMom (k + 1) hp hx₀).neg).aestronglyMeasurable)
    (hrew x₀ ▸ integrableOn_kummerGammaPosMom k hp hx₀) hbound
  simp_rw [hrew] at hres
  rw [hd_rew, integral_neg] at hres
  exact hres

/-- Kummer differential identity for `kummerBetaMom` when $\varepsilon^2 = 1$. -/
theorem kummerBetaMom_ode {ε p q x : ℝ} (hε : ε ^ 2 = 1) (hp : 0 < p) (hq : 0 < q) :
    x * kummerBetaMom 2 ε p q x + (1 + p + q - ε * x) * (ε * kummerBetaMom 1 ε p q x) -
      ε * p * kummerBetaMom 0 ε p q x = 0 := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (ε * x * s) * s ^ p * (1 - s) ^ (q + 1)
  let F' : ℝ → ℝ := fun s ↦ Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q *
    (-ε * x * s ^ 2 - (1 + p + q - ε * x) * s + p)
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' s) s := fun s hs ↦ by
    have hd1 : HasDerivAt (fun r ↦ Real.exp (ε * x * r)) (ε * x * Real.exp (ε * x * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (ε * x)).exp
    have hd2 : HasDerivAt (fun r ↦ r ^ p) (p * s ^ (p - 1)) s :=
      hasDerivAt_rpow_const (Or.inl hs.1.ne')
    have hd3 : HasDerivAt (fun r ↦ (1 - r) ^ (q + 1)) (-(q + 1) * (1 - s) ^ q) s := by
      have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (q + 1)) ((q + 1) * (1 - s) ^ (q + 1 - 1)) (1 - s) :=
        hasDerivAt_rpow_const (Or.inl (sub_pos.mpr hs.2).ne')
      exact (HasDerivAt.comp s hpow hsub).congr_deriv (by rw [add_sub_cancel_right]; ring)
    refine ((hd1.mul hd2).mul hd3).congr_deriv ?_
    have hs1 : (1 - s) ^ (q + 1) = (1 - s) ^ q * (1 - s) := by
      rw [rpow_add (sub_pos.mpr hs.2), rpow_one]
    have hsp : s ^ p = s ^ (p - 1) * s := by
      conv_lhs => rw [← sub_add_cancel p 1]
      rw [rpow_add hs.1, rpow_one]
    dsimp [F']
    calc (ε * x * Real.exp (ε * x * s) * s ^ p + Real.exp (ε * x * s) * (p * s ^ (p - 1))) *
            (1 - s) ^ (q + 1) +
          Real.exp (ε * x * s) * s ^ p * (-(q + 1) * (1 - s) ^ q)
        = (ε * x * Real.exp (ε * x * s) * (s ^ (p - 1) * s) +
            Real.exp (ε * x * s) * (p * s ^ (p - 1))) * ((1 - s) ^ q * (1 - s)) +
          Real.exp (ε * x * s) * (s ^ (p - 1) * s) * (-(q + 1) * (1 - s) ^ q) := by
            rw [hs1, hsp]
      _ = Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q *
            (-ε * x * s ^ 2 - (1 + p + q - ε * x) * s + p) := by ring
  have h0 := integrableOn_kummerBetaMom 0 ε hp (by linarith) x
  have h1 := integrableOn_kummerBetaMom 1 ε hp (by linarith) x
  have h2 := integrableOn_kummerBetaMom 2 ε hp (by linarith) x
  have hF'_int_oo : IntegrableOn F' (Ioo 0 1) :=
    IntegrableOn.congr_fun
      (((h2.const_mul (-ε * x)).add (h1.const_mul (-(1 + p + q - ε * x)))).add (h0.const_mul p))
      (fun s _ ↦ by dsimp [F', Pi.add_apply]; ring) measurableSet_Ioo
  have hF'_int : IntervalIntegrable F' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_Ioc_iff_integrableOn_Ioo' (by simp)).mpr hF'_int_oo
  have ha : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1' : Tendsto (fun s : ℝ ↦ Real.exp (ε * x * s)) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((continuous_const.mul continuous_id).rexp.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2' : Tendsto (fun s : ℝ ↦ s ^ p) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp.ne'] using
        ((Real.continuous_rpow_const hp.le).tendsto 0).mono_left nhdsWithin_le_nhds
    have h3' : Tendsto (fun s : ℝ ↦ (1 - s) ^ (q + 1)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ ↦ (1 - s) ^ (q + 1)) :=
        (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (h1'.mul h2').mul h3'
  have hb : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have h1' : Tendsto (fun s : ℝ ↦ Real.exp (ε * x * s)) (𝓝[<] 1) (𝓝 (Real.exp (ε * x))) := by
      simpa using ((continuous_const.mul continuous_id).rexp.tendsto 1).mono_left nhdsWithin_le_nhds
    have h2' : Tendsto (fun s : ℝ ↦ s ^ p) (𝓝[<] 1) (𝓝 1) := by
      simpa using ((Real.continuous_rpow_const hp.le).tendsto 1).mono_left nhdsWithin_le_nhds
    have h3' : Tendsto (fun s : ℝ ↦ (1 - s) ^ (q + 1)) (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ (1 - s) ^ (q + 1)) :=
        (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow (by linarith : q + 1 ≠ 0)] using
        (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using (h1'.mul h2').mul h3'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hF'_int
    ha hb
  rw [sub_zero, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
  have hcongr : ∫ s in Ioo (0 : ℝ) 1, F' s = ∫ s in Ioo (0 : ℝ) 1,
      ((-ε * x) * (s ^ 2 * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q) +
        (-(1 + p + q - ε * x)) * (s ^ 1 * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q) +
        p * (s ^ 0 * Real.exp (ε * x * s) * s ^ (p - 1) * (1 - s) ^ q)) :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp [F']; ring
  rw [hcongr, setIntegral_three_comb h0 h1 h2 p (-(1 + p + q - ε * x)) (-ε * x)] at hftc
  rw [← kummerBetaMom_def 2, ← kummerBetaMom_def 1, ← kummerBetaMom_def 0] at hftc
  have hcomb : -ε * ((-ε * x) * kummerBetaMom 2 ε p q x +
      (-(1 + p + q - ε * x)) * kummerBetaMom 1 ε p q x +
      p * kummerBetaMom 0 ε p q x) = 0 := by rw [hftc, mul_zero]
  linear_combination hcomb - (x * kummerBetaMom 2 ε p q x) * hε

/-- Kummer differential identity for `kummerGammaNegMom` when $x > 0$. -/
theorem kummerGammaNegMom_ode {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    x * kummerGammaNegMom 2 p q x - (1 + p + q + x) * kummerGammaNegMom 1 p q x +
      p * kummerGammaNegMom 0 p q x = 0 := by
  let G : ℝ → ℝ := fun t ↦ Real.exp (-x * (1 + t)) * (1 + t) ^ p * t ^ (q + 1)
  let G' : ℝ → ℝ := fun t ↦ Real.exp (-x * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q *
    (-x * (1 + t) ^ 2 + (1 + p + q + x) * (1 + t) - p)
  have hcont : ContinuousWithinAt G (Ici 0) 0 := by
    have hc : Continuous G :=
      (((continuous_const.mul (continuous_const.add continuous_id)).rexp).mul
        ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hp.le)).mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
    exact hc.continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (G' t) t := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have h1t : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun r ↦ Real.exp (-x * (1 + r)))
        (-x * Real.exp (-x * (1 + t))) t := by
      have ha : HasDerivAt (fun r : ℝ ↦ -x * (1 + r)) (-x) t :=
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).const_mul (-x)).congr_deriv (by ring)
      simpa [mul_comm] using ha.exp
    have hd2 : HasDerivAt (fun r ↦ (1 + r) ^ p) (p * (1 + t) ^ (p - 1)) t := by
      have ha : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
      have hp' : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * (1 + t) ^ (p - 1)) (1 + t) :=
        hasDerivAt_rpow_const (Or.inl h1t.ne')
      exact (HasDerivAt.comp t hp' ha).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun r ↦ r ^ (q + 1)) ((q + 1) * t ^ q) t := by
      simpa [add_sub_cancel_right] using hasDerivAt_rpow_const (p := q + 1) (Or.inl ht0.ne')
    refine ((hd1.mul hd2).mul hd3).congr_deriv ?_
    have h1tp : (1 + t) ^ p = (1 + t) ^ (p - 1) * (1 + t) := by
      conv_lhs => rw [← sub_add_cancel p 1]
      rw [rpow_add h1t, rpow_one]
    have htq : t ^ (q + 1) = t ^ q * t := by rw [rpow_add ht0, rpow_one]
    dsimp [G']
    calc (-x * Real.exp (-x * (1 + t)) * (1 + t) ^ p +
            Real.exp (-x * (1 + t)) * (p * (1 + t) ^ (p - 1))) * t ^ (q + 1) +
          Real.exp (-x * (1 + t)) * (1 + t) ^ p * ((q + 1) * t ^ q)
        = (-x * Real.exp (-x * (1 + t)) * ((1 + t) ^ (p - 1) * (1 + t)) +
            Real.exp (-x * (1 + t)) * (p * (1 + t) ^ (p - 1))) * (t ^ q * t) +
          Real.exp (-x * (1 + t)) * ((1 + t) ^ (p - 1) * (1 + t)) * ((q + 1) * t ^ q) := by
            rw [h1tp, htq]
      _ = Real.exp (-x * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q *
            (-x * (1 + t) ^ 2 + (1 + p + q + x) * (1 + t) - p) := by ring
  have h0 := integrableOn_kummerGammaNegMom 0 (p := p) (q := q) (by linarith) hx
  have h1 := integrableOn_kummerGammaNegMom 1 (p := p) (q := q) (by linarith) hx
  have h2 := integrableOn_kummerGammaNegMom 2 (p := p) (q := q) (by linarith) hx
  have hG'_int : IntegrableOn G' (Ioi 0) :=
    IntegrableOn.congr_fun
      (((h2.const_mul (-x)).add (h1.const_mul (1 + p + q + x))).add (h0.const_mul (-p)))
      (fun t _ ↦ by dsimp [G', Pi.add_apply]; ring) measurableSet_Ioi
  have htop : Tendsto G atTop (𝓝 0) := by
    have hbound : ∀ᶠ t in atTop, ‖G t‖ ≤ (2 : ℝ) ^ p * (t ^ (p + q + 1) * Real.exp (-x * t)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := by linarith
      have h1t : (1 + t) ^ p ≤ (2 * t) ^ p := rpow_le_rpow (by linarith) (by linarith) hp.le
      have hexp : Real.exp (-x * (1 + t)) ≤ Real.exp (-x * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hnn : 0 ≤ G t := mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg (by linarith) _))
        (rpow_nonneg ht0.le _)
      have htp_q : (2 * t) ^ p * t ^ (q + 1) = (2 : ℝ) ^ p * t ^ (p + q + 1) := by
        rw [mul_rpow zero_le_two ht0.le, mul_assoc, ← rpow_add ht0, add_assoc]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc Real.exp (-x * (1 + t)) * (1 + t) ^ p * t ^ (q + 1)
          ≤ Real.exp (-x * t) * (2 * t) ^ p * t ^ (q + 1) := by gcongr
        _ = (2 : ℝ) ^ p * (t ^ (p + q + 1) * Real.exp (-x * t)) := by
            linear_combination Real.exp (-x * t) * htp_q
    have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + q + 1) x hx).const_mul
      ((2 : ℝ) ^ p))
    rw [mul_zero] at hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      hbound hlim)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hG'_int htop
  have hG0 : G 0 = 0 := by simp [G, Real.zero_rpow (by linarith : q + 1 ≠ 0)]
  rw [hG0, sub_zero] at hftc
  have hcongr : ∫ t in Ioi (0 : ℝ), G' t = ∫ t in Ioi (0 : ℝ),
      ((-x) * ((1 + t) ^ 2 * Real.exp (-x * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q) +
        (1 + p + q + x) * ((1 + t) ^ 1 * Real.exp (-x * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q) +
        (-p) * ((1 + t) ^ 0 * Real.exp (-x * (1 + t)) * (1 + t) ^ (p - 1) * t ^ q)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [G']; ring
  rw [hcongr, setIntegral_three_comb h0 h1 h2 (-p) (1 + p + q + x) (-x)] at hftc
  rw [← kummerGammaNegMom_def 2, ← kummerGammaNegMom_def 1, ← kummerGammaNegMom_def 0] at hftc
  linarith

/-- Kummer differential identity for `kummerGammaPosMom` when $x > 0$. -/
theorem kummerGammaPosMom_ode {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    x * kummerGammaPosMom 2 p q x - (1 + p + q - x) * kummerGammaPosMom 1 p q x -
      p * kummerGammaPosMom 0 p q x = 0 := by
  let K : ℝ → ℝ := fun t ↦ Real.exp (-x * t) * t ^ p * (1 + t) ^ (q + 1)
  let K' : ℝ → ℝ := fun t ↦ Real.exp (-x * t) * t ^ (p - 1) * (1 + t) ^ q *
    (-x * t ^ 2 + (1 + p + q - x) * t + p)
  have hcont : ContinuousWithinAt K (Ici 0) 0 := by
    have hc : Continuous K :=
      (((continuous_const.mul continuous_id).rexp).mul
        (continuous_id.rpow_const fun _ ↦ Or.inr hp.le)).mul
        ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))
    exact hc.continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt K (K' t) t := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have h1t : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun r ↦ Real.exp (-x * r)) (-x * Real.exp (-x * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-x)).exp
    have hd2 : HasDerivAt (fun r ↦ r ^ p) (p * t ^ (p - 1)) t :=
      hasDerivAt_rpow_const (Or.inl ht0.ne')
    have hd3 : HasDerivAt (fun r ↦ (1 + r) ^ (q + 1)) ((q + 1) * (1 + t) ^ q) t := by
      have ha : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
      have hp' : HasDerivAt (fun u : ℝ ↦ u ^ (q + 1)) ((q + 1) * (1 + t) ^ (q + 1 - 1)) (1 + t) :=
        hasDerivAt_rpow_const (Or.inl h1t.ne')
      exact (HasDerivAt.comp t hp' ha).congr_deriv (by rw [add_sub_cancel_right]; ring)
    refine ((hd1.mul hd2).mul hd3).congr_deriv ?_
    have htp : t ^ p = t ^ (p - 1) * t := by
      conv_lhs => rw [← sub_add_cancel p 1]
      rw [rpow_add ht0, rpow_one]
    have h1tq : (1 + t) ^ (q + 1) = (1 + t) ^ q * (1 + t) := by rw [rpow_add h1t, rpow_one]
    dsimp [K']
    calc (-x * Real.exp (-x * t) * t ^ p + Real.exp (-x * t) * (p * t ^ (p - 1))) *
            (1 + t) ^ (q + 1) +
          Real.exp (-x * t) * t ^ p * ((q + 1) * (1 + t) ^ q)
        = (-x * Real.exp (-x * t) * (t ^ (p - 1) * t) +
            Real.exp (-x * t) * (p * t ^ (p - 1))) * ((1 + t) ^ q * (1 + t)) +
          Real.exp (-x * t) * (t ^ (p - 1) * t) * ((q + 1) * (1 + t) ^ q) := by
            rw [htp, h1tq]
      _ = Real.exp (-x * t) * t ^ (p - 1) * (1 + t) ^ q *
            (-x * t ^ 2 + (1 + p + q - x) * t + p) := by ring
  have h0 := integrableOn_kummerGammaPosMom 0 (p := p) (q := q) hp hx
  have h1 := integrableOn_kummerGammaPosMom 1 (p := p) (q := q) hp hx
  have h2 := integrableOn_kummerGammaPosMom 2 (p := p) (q := q) hp hx
  have hK'_int : IntegrableOn K' (Ioi 0) :=
    IntegrableOn.congr_fun
      (((h2.const_mul (-x)).add (h1.const_mul (1 + p + q - x))).add (h0.const_mul p))
      (fun t _ ↦ by dsimp [K', Pi.add_apply]; ring) measurableSet_Ioi
  have htop : Tendsto K atTop (𝓝 0) := by
    have hbound : ∀ᶠ t in atTop,
        ‖K t‖ ≤ (2 : ℝ) ^ (q + 1) * (t ^ (p + q + 1) * Real.exp (-x * t)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := by linarith
      have h1t : (1 + t) ^ (q + 1) ≤ (2 * t) ^ (q + 1) :=
        rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have hnn : 0 ≤ K t := mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg ht0.le _))
        (rpow_nonneg (by linarith) _)
      have htp_q : t ^ p * (2 * t) ^ (q + 1) = (2 : ℝ) ^ (q + 1) * t ^ (p + q + 1) := by
        rw [mul_rpow zero_le_two ht0.le, mul_left_comm, ← rpow_add ht0, add_assoc]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc Real.exp (-x * t) * t ^ p * (1 + t) ^ (q + 1)
          ≤ Real.exp (-x * t) * t ^ p * (2 * t) ^ (q + 1) := by gcongr
        _ = (2 : ℝ) ^ (q + 1) * (t ^ (p + q + 1) * Real.exp (-x * t)) := by
            linear_combination Real.exp (-x * t) * htp_q
    have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + q + 1) x hx).const_mul
      ((2 : ℝ) ^ (q + 1)))
    rw [mul_zero] at hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      hbound hlim)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hK'_int htop
  have hK0 : K 0 = 0 := by simp [K, Real.zero_rpow hp.ne']
  rw [hK0, sub_zero] at hftc
  have hcongr : ∫ t in Ioi (0 : ℝ), K' t = ∫ t in Ioi (0 : ℝ),
      ((-x) * (t ^ 2 * Real.exp (-x * t) * t ^ (p - 1) * (1 + t) ^ q) +
        (1 + p + q - x) * (t ^ 1 * Real.exp (-x * t) * t ^ (p - 1) * (1 + t) ^ q) +
        p * (t ^ 0 * Real.exp (-x * t) * t ^ (p - 1) * (1 + t) ^ q)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [K']; ring
  rw [hcongr, setIntegral_three_comb h0 h1 h2 p (1 + p + q - x) (-x)] at hftc
  rw [← kummerGammaPosMom_def 2, ← kummerGammaPosMom_def 1, ← kummerGammaPosMom_def 0] at hftc
  linarith

/-- Unified inverse-scale Kummer-to-affine-resolvent ODE reduction: for any $C^2(0, \infty)$
solution $w$ of $x w'' + (1 + p + q - \varepsilon x)w' - \varepsilon p w = 0$, the pullback
$\psi(u) = u^{-p} w(\kappa/u)$ belongs to $C^2(0, \infty)$ and solves
$\mathcal{L}^0\psi - \lambda\psi = 0$. -/
theorem kummer_inv_chain_rule {a c σ lam ε : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : c ≠ 0) (hc_eq : c = ε * |c|)
    {w w₁ w₂ : ℝ → ℝ}
    (hw₁ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w (w₁ x) x)
    (hw₂ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₁ (w₂ x) x)
    (hw₁_cont : ContinuousOn w₁ (Ioi 0))
    (hw₂_cont : ContinuousOn w₂ (Ioi 0))
    (hode : ∀ x ∈ Ioi (0 : ℝ),
      x * w₂ x + (1 + (-affineCharRootNeg a σ lam) + affineCharRootPos a σ lam - ε * x) * w₁ x -
        ε * (-affineCharRootNeg a σ lam) * w x = 0) :
    let p := -affineCharRootNeg a σ lam
    let κ := affineDriftScale c σ
    let ψ : ℝ → ℝ := fun u ↦ u ^ (-p) * w (κ / u)
    ContDiffOn ℝ 2 ψ (Ioi 0) ∧
      (∀ u ∈ Ioi (0 : ℝ),
        deriv ψ u = -p * u ^ (-p - 1) * w (κ / u) - κ * u ^ (-p - 2) * w₁ (κ / u)) ∧
      (∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ u - lam * ψ u = 0) := by
  intro p κ ψ
  have hκ : 0 < κ := div_pos (mul_pos two_pos (abs_pos.mpr hc)) (sq_pos_of_pos hσ)
  have hderiv1 : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt ψ (-p * u ^ (-p - 1) * w (κ / u) - κ * u ^ (-p - 2) * w₁ (κ / u)) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (-p)) (-p * u ^ (-p - 1)) u :=
      hasDerivAt_rpow_const (Or.inl hu0.ne')
    have hinv : HasDerivAt (fun r : ℝ ↦ κ / r) (-κ / u ^ 2) u := by
      simpa only [div_eq_mul_inv] using
        ((hasDerivAt_inv hu0.ne').const_mul κ).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun r : ℝ ↦ w (κ / r)) (w₁ (κ / u) * (-κ / u ^ 2)) u :=
      (hw₁ (κ / u) (div_pos hκ hu0)).comp u hinv
    refine (hpow.mul hcomp).congr_deriv ?_
    have hu_exp : u ^ (-p) * u ^ (-2 : ℝ) = u ^ (-p - 2) := by
      rw [← rpow_add hu0]; ring_nf
    have hdiv_sq : -κ / u ^ 2 = -κ * u ^ (-2 : ℝ) := by
      rw [div_eq_mul_inv, ← rpow_natCast u 2, ← rpow_neg hu0.le]; norm_num
    rw [hdiv_sq]
    calc -p * u ^ (-p - 1) * w (κ / u) + u ^ (-p) * (w₁ (κ / u) * (-κ * u ^ (-2 : ℝ)))
        = -p * u ^ (-p - 1) * w (κ / u) - κ * (u ^ (-p) * u ^ (-2 : ℝ)) * w₁ (κ / u) := by ring
      _ = -p * u ^ (-p - 1) * w (κ / u) - κ * u ^ (-p - 2) * w₁ (κ / u) := by rw [hu_exp]
  let d1 : ℝ → ℝ := fun u ↦ -p * u ^ (-p - 1) * w (κ / u) - κ * u ^ (-p - 2) * w₁ (κ / u)
  let d2 : ℝ → ℝ := fun u ↦
    p * (p + 1) * u ^ (-p - 2) * w (κ / u) +
      (2 * p + 2) * κ * u ^ (-p - 3) * w₁ (κ / u) +
      κ ^ 2 * u ^ (-p - 4) * w₂ (κ / u)
  have hderiv2 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt d1 (d2 u) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have hinv : HasDerivAt (fun r : ℝ ↦ κ / r) (-κ / u ^ 2) u := by
      simpa only [div_eq_mul_inv] using
        ((hasDerivAt_inv hu0.ne').const_mul κ).congr_deriv (by ring)
    have hw_comp : HasDerivAt (fun r : ℝ ↦ w (κ / r)) (w₁ (κ / u) * (-κ / u ^ 2)) u :=
      (hw₁ (κ / u) (div_pos hκ hu0)).comp u hinv
    have hw1_comp : HasDerivAt (fun r : ℝ ↦ w₁ (κ / r)) (w₂ (κ / u) * (-κ / u ^ 2)) u :=
      (hw₂ (κ / u) (div_pos hκ hu0)).comp u hinv
    have hp1 : HasDerivAt (fun r : ℝ ↦ -p * r ^ (-p - 1))
        (-p * ((-p - 1) * u ^ (-p - 1 - 1))) u :=
      (hasDerivAt_rpow_const (Or.inl hu0.ne')).const_mul (-p)
    have hp2 : HasDerivAt (fun r : ℝ ↦ κ * r ^ (-p - 2))
        (κ * ((-p - 2) * u ^ (-p - 2 - 1))) u :=
      (hasDerivAt_rpow_const (Or.inl hu0.ne')).const_mul κ
    refine ((hp1.mul hw_comp).sub (hp2.mul hw1_comp)).congr_deriv ?_
    have h_u12 : u ^ (-p - 1) * u ^ (-2 : ℝ) = u ^ (-p - 3) := by
      rw [← rpow_add hu0]; ring_nf
    have h_u22 : u ^ (-p - 2) * u ^ (-2 : ℝ) = u ^ (-p - 4) := by
      rw [← rpow_add hu0]; ring_nf
    have h_11 : -p - 1 - 1 = -p - 2 := by ring
    have h_21 : -p - 2 - 1 = -p - 3 := by ring
    have hdiv_sq : -κ / u ^ 2 = -κ * u ^ (-2 : ℝ) := by
      rw [div_eq_mul_inv, ← rpow_natCast u 2, ← rpow_neg hu0.le]; norm_num
    rw [hdiv_sq, h_11, h_21]
    dsimp [d2]
    calc -p * ((-p - 1) * u ^ (-p - 2)) * w (κ / u) +
            (-p * u ^ (-p - 1)) * (w₁ (κ / u) * (-κ * u ^ (-2 : ℝ))) -
          (κ * ((-p - 2) * u ^ (-p - 3)) * w₁ (κ / u) +
            (κ * u ^ (-p - 2)) * (w₂ (κ / u) * (-κ * u ^ (-2 : ℝ))))
        = p * (p + 1) * u ^ (-p - 2) * w (κ / u) +
            (p * κ * (u ^ (-p - 1) * u ^ (-2 : ℝ)) + (p + 2) * κ * u ^ (-p - 3)) * w₁ (κ / u) +
            κ ^ 2 * (u ^ (-p - 2) * u ^ (-2 : ℝ)) * w₂ (κ / u) := by ring
      _ = p * (p + 1) * u ^ (-p - 2) * w (κ / u) +
            (2 * p + 2) * κ * u ^ (-p - 3) * w₁ (κ / u) +
            κ ^ 2 * u ^ (-p - 4) * w₂ (κ / u) := by rw [h_u12, h_u22]; ring
  have hd_eq : ∀ u ∈ Ioi (0 : ℝ), deriv ψ u = d1 u := fun u hu ↦ (hderiv1 u hu).deriv
  have hd2_eq : ∀ u ∈ Ioi (0 : ℝ), deriv (deriv ψ) u = d2 u := fun u hu ↦ by
    have hev : deriv ψ =ᶠ[𝓝 u] d1 := Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) hd_eq
    rw [hev.deriv_eq]
    exact (hderiv2 u hu).deriv
  have hd2_cont : ContinuousOn d2 (Ioi 0) := by
    have hw_cont : ContinuousOn w (Ioi 0) := fun x hx ↦
      (hw₁ x hx).continuousAt.continuousWithinAt
    have hdiv : ContinuousOn (fun u : ℝ ↦ κ / u) (Ioi 0) :=
      continuousOn_const.div continuousOn_id fun _ hu ↦ hu.ne'
    have hmaps : MapsTo (fun u : ℝ ↦ κ / u) (Ioi 0) (Ioi 0) := fun _ hu ↦ div_pos hκ hu
    refine ((ContinuousOn.mul ?_ (hw_cont.comp hdiv hmaps)).add
      (ContinuousOn.mul ?_ (hw₁_cont.comp hdiv hmaps))).add
      (ContinuousOn.mul ?_ (hw₂_cont.comp hdiv hmaps))
    · exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ hu ↦ Or.inl hu.ne')
    · exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ hu ↦ Or.inl hu.ne')
    · exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ hu ↦ Or.inl hu.ne')
  have hcd2 : ContDiffOn ℝ 2 ψ (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl]
    refine contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi |>.mpr
      ⟨fun u hu ↦ (hderiv1 u hu).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    rw [show ((1 : ℕ∞) : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 from rfl]
    refine contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi |>.mpr ⟨fun u hu ↦ ?_,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    · have hev : deriv ψ =ᶠ[𝓝 u] d1 := Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) hd_eq
      exact (hev.differentiableAt_iff.mpr (hderiv2 u hu).differentiableAt).differentiableWithinAt
    · exact (contDiffOn_zero.mpr (hd2_cont.congr fun u hu ↦ hd2_eq u hu))
  refine ⟨hcd2, hd_eq, fun u hu ↦ ?_⟩
  have hu0 : 0 < u := hu
  rw [affineDiffOp_apply, hd_eq u hu, hd2_eq u hu]
  have hp_neg : -p = affineCharRootNeg a σ lam := neg_neg _
  have hQ : affineCharPoly a σ lam (-p) = 0 := hp_neg ▸ affineCharPoly_rootNeg a hσ hlam
  have hs := affineCharRootNeg_add_affineCharRootPos a hσ.ne' lam
  rw [affineCharRootStar_def] at hs
  have hpoly : (1 / 2 : ℝ) * σ ^ 2 * p * (p + 1) - a * p - lam = 0 := by
    rw [affineCharPoly_def] at hQ; linarith
  have hpow2 : u ^ 2 * u ^ (-p - 2) = u ^ (-p) := by
    rw [← rpow_natCast u 2, ← rpow_add hu0]; ring_nf
  have hpow1 : u * u ^ (-p - 1) = u ^ (-p) := by
    rw [show u * u ^ (-p - 1) = u ^ (1 : ℝ) * u ^ (-p - 1) by rw [rpow_one],
      ← rpow_add hu0]; ring_nf
  have hpow23 : u ^ 2 * u ^ (-p - 3) = u ^ (-p - 1) := by
    rw [← rpow_natCast u 2, ← rpow_add hu0]; ring_nf
  have hpow24 : u ^ 2 * u ^ (-p - 4) = u ^ (-p - 2) := by
    rw [← rpow_natCast u 2, ← rpow_add hu0]; ring_nf
  have hpow12 : u * u ^ (-p - 2) = u ^ (-p - 1) := by
    rw [show u * u ^ (-p - 2) = u ^ (1 : ℝ) * u ^ (-p - 2) by rw [rpow_one],
      ← rpow_add hu0]; ring_nf
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hc_val : c = ε * (σ ^ 2 / 2 * κ) := by
    rw [hc_eq]; dsimp [κ]; rw [affineDriftScale_def]; field_simp [hσ2]
  have hode_x := hode (κ / u) (div_pos hκ hu0)
  have hu_inv : u ^ (-p - 2) = u ^ (-p - 1) * u⁻¹ := by
    rw [← rpow_neg_one u, ← rpow_add hu0]; ring_nf
  have hcoef1 : (1 / 2 : ℝ) * σ ^ 2 * (2 * p + 2) - a =
      (1 / 2 : ℝ) * σ ^ 2 * (1 + p + affineCharRootPos a σ lam) := by
    have hsp : 1 + p + affineCharRootPos a σ lam = 2 - 2 * a / σ ^ 2 + 2 * p := by
      dsimp [p]; linarith
    rw [hsp]; field_simp [hσ2]; ring
  dsimp [d1, d2, ψ]
  calc (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 *
        (p * (p + 1) * u ^ (-p - 2) * w (κ / u) +
          (2 * p + 2) * κ * u ^ (-p - 3) * w₁ (κ / u) +
          κ ^ 2 * u ^ (-p - 4) * w₂ (κ / u)) +
      (a * u + c) * (-p * u ^ (-p - 1) * w (κ / u) - κ * u ^ (-p - 2) * w₁ (κ / u)) -
      lam * (u ^ (-p) * w (κ / u))
      = ((1 / 2 : ℝ) * σ ^ 2 * p * (p + 1) - a * p - lam) * u ^ (-p) * w (κ / u) +
          (-c * p * u ^ (-p - 1)) * w (κ / u) +
          ((1 / 2 : ℝ) * σ ^ 2 * (2 * p + 2) - a) * κ * u ^ (-p - 1) * w₁ (κ / u) -
          c * κ * u ^ (-p - 2) * w₁ (κ / u) +
          (1 / 2 : ℝ) * σ ^ 2 * κ ^ 2 * u ^ (-p - 2) * w₂ (κ / u) := by
            linear_combination
              ((1 / 2 : ℝ) * σ ^ 2 * p * (p + 1) * w (κ / u)) * hpow2 +
              ((1 / 2 : ℝ) * σ ^ 2 * (2 * p + 2) * κ * w₁ (κ / u)) * hpow23 +
              ((1 / 2 : ℝ) * σ ^ 2 * κ ^ 2 * w₂ (κ / u)) * hpow24 +
              (-a * p * w (κ / u)) * hpow1 + (-a * κ * w₁ (κ / u)) * hpow12
    _ = (1 / 2 : ℝ) * σ ^ 2 * κ * u ^ (-p - 1) *
          (κ / u * w₂ (κ / u) +
            (1 + p + affineCharRootPos a σ lam - ε * (κ / u)) * w₁ (κ / u) -
            ε * p * w (κ / u)) := by
            rw [hpoly, zero_mul, zero_mul, zero_add, hcoef1, hc_val, hu_inv]
            ring
    _ = 0 := by rw [hode_x, mul_zero]

end KummerMoments

end ProbabilityTheory
end
end
