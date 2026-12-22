module

public import PaperLib.Analysis.LaplaceTransform.Quadrant.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Anisotropic Quadrant Elliptic Operators and Covariance Shear Reduction

This module develops constant-coefficient planar anisotropic elliptic operators
$\mathcal{G}_\Sigma = \frac{1}{2}\sigma_{11}\partial_1^2 + \sigma_{12}\partial_1\partial_2 +
\frac{1}{2}\sigma_{22}\partial_2^2$, their quadratic symbols $\gamma_\Sigma(x, y)$ and complex
characteristic roots $c_\pm(\Sigma)$ (together with singular coalescence at $\det \Sigma = 0$),
and the linear covariance shear isomorphism mapping $(0, \infty)^2$ onto the open polar wedge
$K_{\theta_\Sigma}$ and intertwining $\mathcal{G}_\Sigma$ with $\frac{1}{2}\Delta$.

## Main declarations

- `anisotropicGen`, `anisotropicKernel`, `complexAnisotropicKernel`, `covDet`, `covAngle`:
  anisotropic second-order generator, real and complex quadratic symbols, covariance determinant,
  and wedge opening angle
- `kernelRootPlus`, `kernelRootMinus`, `kernelDualRootPlus`, `kernelDualRootMinus`: complex
  characteristic root slopes for $\gamma_\Sigma(x, Y(x)) = 0$ and $\gamma_\Sigma(X(y), y) = 0$
- `covShearMap`, `covShearInvMap`, `covShearCLE`, `covPolarWedge`: linear covariance shear
  equivalence mapping $(0, \infty)^2$ onto $K_{\theta_\Sigma}$, mapping the positive coordinate
  axes onto the boundary rays $\eta = 0$ and $\eta = \theta_\Sigma$, and intertwining
  $\mathcal{G}_\Sigma$ with $\frac{1}{2}(\partial_1^2 + \partial_2^2)$
-/

@[expose] public section

section AnisotropicGeneratorDefs

/-- Planar constant-coefficient anisotropic elliptic generator
$\mathcal{G}_\Sigma f(u, v) = \frac{1}{2}\sigma_{11}\partial_1^2 f(u, v) +
\sigma_{12}\partial_1\partial_2 f(u, v) + \frac{1}{2}\sigma_{22}\partial_2^2 f(u, v)$ on a real
normed space $E$. -/
noncomputable def anisotropicGen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ₁₁ σ₁₂ σ₂₂ : ℝ) (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  (σ₁₁ / 2) • deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1 +
    σ₁₂ • deriv (fun u ↦ deriv (fun v ↦ f (u, v)) p.2) p.1 +
    (σ₂₂ / 2) • deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2

/-- Unfolding equality for `anisotropicGen`. -/
lemma anisotropicGen_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ₁₁ σ₁₂ σ₂₂ : ℝ) (f : ℝ × ℝ → E) :
    anisotropicGen σ₁₁ σ₁₂ σ₂₂ f = fun p ↦
      (σ₁₁ / 2) • deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1 +
        σ₁₂ • deriv (fun u ↦ deriv (fun v ↦ f (u, v)) p.2) p.1 +
        (σ₂₂ / 2) • deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2 :=
  rfl

/-- Pointwise evaluation of `anisotropicGen` in terms of iterated coordinate derivatives. -/
@[simp, grind =]
lemma anisotropicGen_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ₁₁ σ₁₂ σ₂₂ : ℝ) (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    anisotropicGen σ₁₁ σ₁₂ σ₂₂ f p =
      (σ₁₁ / 2) • deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1 +
        σ₁₂ • deriv (fun u ↦ deriv (fun v ↦ f (u, v)) p.2) p.1 +
        (σ₂₂ / 2) • deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2 :=
  (rfl)

/-- Applying `anisotropicGen` to the zero function yields zero at every point
$p \in \mathbb{R}^2$. -/
lemma anisotropicGen_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ₁₁ σ₁₂ σ₂₂ : ℝ) (p : ℝ × ℝ) :
    anisotropicGen σ₁₁ σ₁₂ σ₂₂ (0 : ℝ × ℝ → E) p = 0 := by
  simp [anisotropicGen_apply]

/-- For the standard identity covariance $(1, 0, 1)$, `anisotropicGen` reduces to half the planar
Laplacian $\frac{1}{2}(\partial_1^2 + \partial_2^2)$. -/
lemma anisotropicGen_std {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    anisotropicGen 1 0 1 f p =
      (1 / 2 : ℝ) • (deriv (fun u ↦ deriv (fun u' ↦ f (u', p.2)) u) p.1 +
        deriv (fun v ↦ deriv (fun v' ↦ f (p.1, v')) v) p.2) := by
  rw [anisotropicGen_apply, zero_smul, add_zero, smul_add]

/-- Real quadratic symbol $\gamma_\Sigma(x, y) = \frac{1}{2}(\sigma_{11} x^2 + 2\sigma_{12} x y +
\sigma_{22} y^2)$. -/
noncomputable def anisotropicKernel (σ₁₁ σ₁₂ σ₂₂ x y : ℝ) : ℝ :=
  (σ₁₁ * x ^ 2 + 2 * σ₁₂ * x * y + σ₂₂ * y ^ 2) / 2

/-- Unfolding equality for `anisotropicKernel`. -/
lemma anisotropicKernel_def (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    anisotropicKernel σ₁₁ σ₁₂ σ₂₂ =
      fun x y ↦ (σ₁₁ * x ^ 2 + 2 * σ₁₂ * x * y + σ₂₂ * y ^ 2) / 2 :=
  rfl

/-- Pointwise evaluation of `anisotropicKernel`. -/
@[simp, grind =]
lemma anisotropicKernel_apply (σ₁₁ σ₁₂ σ₂₂ x y : ℝ) :
    anisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y =
      (σ₁₁ * x ^ 2 + 2 * σ₁₂ * x * y + σ₂₂ * y ^ 2) / 2 :=
  (rfl)

/-- For the standard identity covariance $(1, 0, 1)$, `anisotropicKernel` evaluates to
$(x^2 + y^2) / 2$. -/
lemma anisotropicKernel_std (x y : ℝ) :
    anisotropicKernel 1 0 1 x y = (x ^ 2 + y ^ 2) / 2 := by
  rw [anisotropicKernel_apply]; ring

/-- Complex quadratic symbol $\gamma_\Sigma(x, y) = \frac{1}{2}(\sigma_{11} x^2 + 2\sigma_{12} x y
+ \sigma_{22} y^2)$ for $x, y \in \mathbb{C}$. -/
noncomputable def complexAnisotropicKernel (σ₁₁ σ₁₂ σ₂₂ : ℝ) (x y : ℂ) : ℂ :=
  ((σ₁₁ : ℂ) * x ^ 2 + 2 * (σ₁₂ : ℂ) * x * y + (σ₂₂ : ℂ) * y ^ 2) / 2

/-- Unfolding equality for `complexAnisotropicKernel`. -/
lemma complexAnisotropicKernel_def (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    complexAnisotropicKernel σ₁₁ σ₁₂ σ₂₂ = fun x y ↦
      ((σ₁₁ : ℂ) * x ^ 2 + 2 * (σ₁₂ : ℂ) * x * y + (σ₂₂ : ℂ) * y ^ 2) / 2 :=
  rfl

/-- Pointwise evaluation of `complexAnisotropicKernel`. -/
@[simp, grind =]
lemma complexAnisotropicKernel_apply (σ₁₁ σ₁₂ σ₂₂ : ℝ) (x y : ℂ) :
    complexAnisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y =
      ((σ₁₁ : ℂ) * x ^ 2 + 2 * (σ₁₂ : ℂ) * x * y + (σ₂₂ : ℂ) * y ^ 2) / 2 :=
  (rfl)

/-- On real frequencies $x, y \in \mathbb{R}$, `complexAnisotropicKernel` agrees with the complex
coercion of `anisotropicKernel`. -/
lemma complexAnisotropicKernel_ofReal (σ₁₁ σ₁₂ σ₂₂ x y : ℝ) :
    complexAnisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y =
      Complex.ofReal (anisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y) := by
  rw [complexAnisotropicKernel_apply, anisotropicKernel_apply]
  push_cast
  rfl

/-- Covariance determinant $D_\Sigma = \sigma_{11}\sigma_{22} - \sigma_{12}^2$. -/
noncomputable def covDet (σ₁₁ σ₁₂ σ₂₂ : ℝ) : ℝ :=
  σ₁₁ * σ₂₂ - σ₁₂ ^ 2

/-- Unfolding equality for `covDet`. -/
lemma covDet_def : covDet = fun (σ₁₁ σ₁₂ σ₂₂ : ℝ) ↦ σ₁₁ * σ₂₂ - σ₁₂ ^ 2 :=
  rfl

/-- Evaluation formula for `covDet`: $D_\Sigma = \sigma_{11} \sigma_{22} - \sigma_{12}^2$. -/
@[simp, grind =]
lemma covDet_apply (σ₁₁ σ₁₂ σ₂₂ : ℝ) : covDet σ₁₁ σ₁₂ σ₂₂ = σ₁₁ * σ₂₂ - σ₁₂ ^ 2 :=
  (rfl)

/-- Wedge opening angle $\theta_\Sigma = \arccos(-\sigma_{12} / \sqrt{\sigma_{11}\sigma_{22}})$. -/
noncomputable def covAngle (σ₁₁ σ₁₂ σ₂₂ : ℝ) : ℝ :=
  Real.arccos (-σ₁₂ / Real.sqrt (σ₁₁ * σ₂₂))

/-- Unfolding equality for `covAngle`. -/
lemma covAngle_def :
    covAngle = fun (σ₁₁ σ₁₂ σ₂₂ : ℝ) ↦ Real.arccos (-σ₁₂ / Real.sqrt (σ₁₁ * σ₂₂)) :=
  rfl

/-- Evaluation formula for `covAngle`. -/
@[simp, grind =]
lemma covAngle_apply (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    covAngle σ₁₁ σ₁₂ σ₂₂ = Real.arccos (-σ₁₂ / Real.sqrt (σ₁₁ * σ₂₂)) :=
  (rfl)

/-- For the standard identity covariance $(1, 0, 1)$, `covAngle` equals $\pi / 2$. -/
lemma covAngle_std : covAngle 1 0 1 = Real.pi / 2 := by
  simp [covAngle_apply]

/-- Upper complex characteristic slope $c_+(\Sigma) = (-\sigma_{12} + i\sqrt{D_\Sigma}) /
\sigma_{22}$. -/
noncomputable def kernelRootPlus (σ₁₁ σ₁₂ σ₂₂ : ℝ) : ℂ :=
  (-(σ₁₂ : ℂ) + Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₂₂ : ℂ)

/-- Unfolding equality for `kernelRootPlus`. -/
lemma kernelRootPlus_def :
    kernelRootPlus = fun (σ₁₁ σ₁₂ σ₂₂ : ℝ) ↦
      (-(σ₁₂ : ℂ) + Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₂₂ : ℂ) :=
  rfl

/-- Evaluation formula for `kernelRootPlus`. -/
@[simp, grind =]
lemma kernelRootPlus_apply (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    kernelRootPlus σ₁₁ σ₁₂ σ₂₂ =
      (-(σ₁₂ : ℂ) + Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₂₂ : ℂ) :=
  (rfl)

/-- Lower complex characteristic slope $c_-(\Sigma) = (-\sigma_{12} - i\sqrt{D_\Sigma}) /
\sigma_{22}$. -/
noncomputable def kernelRootMinus (σ₁₁ σ₁₂ σ₂₂ : ℝ) : ℂ :=
  (-(σ₁₂ : ℂ) - Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₂₂ : ℂ)

/-- Unfolding equality for `kernelRootMinus`. -/
lemma kernelRootMinus_def :
    kernelRootMinus = fun (σ₁₁ σ₁₂ σ₂₂ : ℝ) ↦
      (-(σ₁₂ : ℂ) - Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₂₂ : ℂ) :=
  rfl

/-- Evaluation formula for `kernelRootMinus`. -/
@[simp, grind =]
lemma kernelRootMinus_apply (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    kernelRootMinus σ₁₁ σ₁₂ σ₂₂ =
      (-(σ₁₂ : ℂ) - Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₂₂ : ℂ) :=
  (rfl)

/-- Dual upper complex characteristic slope $\tilde{c}_+(\Sigma) = (-\sigma_{12} +
i\sqrt{D_\Sigma}) / \sigma_{11}$ solving $\gamma_\Sigma(X, y) = 0$. -/
noncomputable def kernelDualRootPlus (σ₁₁ σ₁₂ σ₂₂ : ℝ) : ℂ :=
  (-(σ₁₂ : ℂ) + Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₁₁ : ℂ)

/-- Unfolding equality for `kernelDualRootPlus`. -/
lemma kernelDualRootPlus_def :
    kernelDualRootPlus = fun (σ₁₁ σ₁₂ σ₂₂ : ℝ) ↦
      (-(σ₁₂ : ℂ) + Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₁₁ : ℂ) :=
  rfl

/-- Evaluation formula for `kernelDualRootPlus`. -/
@[simp, grind =]
lemma kernelDualRootPlus_apply (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    kernelDualRootPlus σ₁₁ σ₁₂ σ₂₂ =
      (-(σ₁₂ : ℂ) + Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₁₁ : ℂ) :=
  (rfl)

/-- Dual lower complex characteristic slope $\tilde{c}_-(\Sigma) = (-\sigma_{12} -
i\sqrt{D_\Sigma}) / \sigma_{11}$ solving $\gamma_\Sigma(X, y) = 0$. -/
noncomputable def kernelDualRootMinus (σ₁₁ σ₁₂ σ₂₂ : ℝ) : ℂ :=
  (-(σ₁₂ : ℂ) - Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₁₁ : ℂ)

/-- Unfolding equality for `kernelDualRootMinus`. -/
lemma kernelDualRootMinus_def :
    kernelDualRootMinus = fun (σ₁₁ σ₁₂ σ₂₂ : ℝ) ↦
      (-(σ₁₂ : ℂ) - Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₁₁ : ℂ) :=
  rfl

/-- Evaluation formula for `kernelDualRootMinus`. -/
@[simp, grind =]
lemma kernelDualRootMinus_apply (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    kernelDualRootMinus σ₁₁ σ₁₂ σ₂₂ =
      (-(σ₁₂ : ℂ) - Complex.I * (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) / (σ₁₁ : ℂ) :=
  (rfl)

end AnisotropicGeneratorDefs

section CharacteristicRootFactorization

open scoped ComplexConjugate

/-- Complex conjugation exchanges `kernelRootMinus` and `kernelRootPlus`:
$\overline{c_-(\Sigma)} = c_+(\Sigma)$. -/
theorem conj_kernelRootMinus (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    conj (kernelRootMinus σ₁₁ σ₁₂ σ₂₂) = kernelRootPlus σ₁₁ σ₁₂ σ₂₂ := by
  simp only [kernelRootMinus_apply, kernelRootPlus_apply, map_div₀, map_sub, map_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Product of the characteristic slopes `kernelRootPlus` and `kernelRootMinus`: when
$D_\Sigma \ge 0$ and $\sigma_{22} \ne 0$, $c_+(\Sigma) c_-(\Sigma) = \sigma_{11} / \sigma_{22}$. -/
theorem kernelRootPlus_mul_kernelRootMinus {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : 0 ≤ covDet σ₁₁ σ₁₂ σ₂₂) (hσ₂₂ : σ₂₂ ≠ 0) :
    kernelRootPlus σ₁₁ σ₁₂ σ₂₂ * kernelRootMinus σ₁₁ σ₁₂ σ₂₂ = (σ₁₁ : ℂ) / (σ₂₂ : ℂ) := by
  have hσ₂₂C : (σ₂₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ₂₂
  have hsq : ((Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) : ℂ)) ^ 2 =
      ((σ₁₁ * σ₂₂ - σ₁₂ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hD, covDet_apply]
  rw [kernelRootPlus_apply, kernelRootMinus_apply]
  field_simp [hσ₂₂C]
  calc (-(σ₁₂ : ℂ) + Complex.I * ↑√(covDet σ₁₁ σ₁₂ σ₂₂)) *
        (-(σ₁₂ : ℂ) - Complex.I * ↑√(covDet σ₁₁ σ₁₂ σ₂₂))
      = (σ₁₂ : ℂ) ^ 2 - Complex.I ^ 2 * (↑√(covDet σ₁₁ σ₁₂ σ₂₂)) ^ 2 := by ring
    _ = (σ₁₂ : ℂ) ^ 2 + ((σ₁₁ * σ₂₂ - σ₁₂ ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq, hsq]; ring
    _ = (σ₂₂ : ℂ) * (σ₁₁ : ℂ) := by push_cast; ring

/-- Factorization of $\gamma_\Sigma(x, y)$ in $y$ over $\mathbb{C}$ when $D_\Sigma \ge 0$ and
$\sigma_{22} \ne 0$. -/
theorem complexAnisotropicKernel_factor_y {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : 0 ≤ covDet σ₁₁ σ₁₂ σ₂₂) (hσ₂₂ : σ₂₂ ≠ 0) (x y : ℂ) :
    complexAnisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y =
      ((σ₂₂ : ℂ) / 2) * (y - kernelRootPlus σ₁₁ σ₁₂ σ₂₂ * x) *
        (y - kernelRootMinus σ₁₁ σ₁₂ σ₂₂ * x) := by
  have hσ₂₂C : (σ₂₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ₂₂
  have hprod := kernelRootPlus_mul_kernelRootMinus hD hσ₂₂
  have hsum : kernelRootPlus σ₁₁ σ₁₂ σ₂₂ + kernelRootMinus σ₁₁ σ₁₂ σ₂₂ =
      -2 * (σ₁₂ : ℂ) / (σ₂₂ : ℂ) := by
    rw [kernelRootPlus_apply, kernelRootMinus_apply]
    ring
  calc complexAnisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y
      = ((σ₂₂ : ℂ) / 2) * (y ^ 2 - (-(2 * (σ₁₂ : ℂ) / (σ₂₂ : ℂ))) * x * y +
          ((σ₁₁ : ℂ) / (σ₂₂ : ℂ)) * x ^ 2) := by
        rw [complexAnisotropicKernel_apply]; field_simp [hσ₂₂C]; ring
    _ = ((σ₂₂ : ℂ) / 2) * (y ^ 2 -
          (kernelRootPlus σ₁₁ σ₁₂ σ₂₂ + kernelRootMinus σ₁₁ σ₁₂ σ₂₂) * x * y +
          (kernelRootPlus σ₁₁ σ₁₂ σ₂₂ * kernelRootMinus σ₁₁ σ₁₂ σ₂₂) * x ^ 2) := by
        rw [hsum, hprod]; ring_nf
    _ = ((σ₂₂ : ℂ) / 2) * (y - kernelRootPlus σ₁₁ σ₁₂ σ₂₂ * x) *
          (y - kernelRootMinus σ₁₁ σ₁₂ σ₂₂ * x) := by ring

/-- Factorization of $\gamma_\Sigma(x, y)$ in $x$ over $\mathbb{C}$ when $D_\Sigma \ge 0$ and
$\sigma_{11} \ne 0$. -/
theorem complexAnisotropicKernel_factor_x {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : 0 ≤ covDet σ₁₁ σ₁₂ σ₂₂) (hσ₁₁ : σ₁₁ ≠ 0) (x y : ℂ) :
    complexAnisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y =
      ((σ₁₁ : ℂ) / 2) * (x - kernelDualRootPlus σ₁₁ σ₁₂ σ₂₂ * y) *
        (x - kernelDualRootMinus σ₁₁ σ₁₂ σ₂₂ * y) := by
  have hswap_D : 0 ≤ covDet σ₂₂ σ₁₂ σ₁₁ := by rw [covDet_apply] at hD ⊢; linarith
  have hsymm : complexAnisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y =
      complexAnisotropicKernel σ₂₂ σ₁₂ σ₁₁ y x := by
    rw [complexAnisotropicKernel_apply, complexAnisotropicKernel_apply]; ring
  have hrp : kernelDualRootPlus σ₁₁ σ₁₂ σ₂₂ = kernelRootPlus σ₂₂ σ₁₂ σ₁₁ := by
    simp only [kernelDualRootPlus_apply, kernelRootPlus_apply, covDet_apply, mul_comm σ₁₁ σ₂₂]
  have hrm : kernelDualRootMinus σ₁₁ σ₁₂ σ₂₂ = kernelRootMinus σ₂₂ σ₁₂ σ₁₁ := by
    simp only [kernelDualRootMinus_apply, kernelRootMinus_apply, covDet_apply, mul_comm σ₁₁ σ₂₂]
  rw [hsymm, hrp, hrm]
  exact complexAnisotropicKernel_factor_y hswap_D hσ₁₁ y x

/-- The upper characteristic line $Y_+(x) = c_+(\Sigma) x$ annihilates `complexAnisotropicKernel`
when $D_\Sigma \ge 0$ and $\sigma_{22} \ne 0$: $\gamma_\Sigma(x, c_+(\Sigma) x) = 0$. -/
theorem complexAnisotropicKernel_rootPlus_right {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : 0 ≤ covDet σ₁₁ σ₁₂ σ₂₂) (hσ₂₂ : σ₂₂ ≠ 0) (x : ℂ) :
    complexAnisotropicKernel σ₁₁ σ₁₂ σ₂₂ x (kernelRootPlus σ₁₁ σ₁₂ σ₂₂ * x) = 0 := by
  rw [complexAnisotropicKernel_factor_y hD hσ₂₂, sub_self, mul_zero, zero_mul]

/-- The lower characteristic line $Y_-(x) = c_-(\Sigma) x$ annihilates `complexAnisotropicKernel`
when $D_\Sigma \ge 0$ and $\sigma_{22} \ne 0$: $\gamma_\Sigma(x, c_-(\Sigma) x) = 0$. -/
theorem complexAnisotropicKernel_rootMinus_right {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : 0 ≤ covDet σ₁₁ σ₁₂ σ₂₂) (hσ₂₂ : σ₂₂ ≠ 0) (x : ℂ) :
    complexAnisotropicKernel σ₁₁ σ₁₂ σ₂₂ x (kernelRootMinus σ₁₁ σ₁₂ σ₂₂ * x) = 0 := by
  rw [complexAnisotropicKernel_factor_y hD hσ₂₂, sub_self, mul_zero]

/-- The dual upper characteristic line $X_+(y) = \tilde{c}_+(\Sigma) y$ annihilates
`complexAnisotropicKernel` when $D_\Sigma \ge 0$ and $\sigma_{11} \ne 0$:
$\gamma_\Sigma(\tilde{c}_+(\Sigma) y, y) = 0$. -/
theorem complexAnisotropicKernel_dualRootPlus_left {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : 0 ≤ covDet σ₁₁ σ₁₂ σ₂₂) (hσ₁₁ : σ₁₁ ≠ 0) (y : ℂ) :
    complexAnisotropicKernel σ₁₁ σ₁₂ σ₂₂ (kernelDualRootPlus σ₁₁ σ₁₂ σ₂₂ * y) y = 0 := by
  rw [complexAnisotropicKernel_factor_x hD hσ₁₁, sub_self, mul_zero, zero_mul]

/-- The dual lower characteristic line $X_-(y) = \tilde{c}_-(\Sigma) y$ annihilates
`complexAnisotropicKernel` when $D_\Sigma \ge 0$ and $\sigma_{11} \ne 0$:
$\gamma_\Sigma(\tilde{c}_-(\Sigma) y, y) = 0$. -/
theorem complexAnisotropicKernel_dualRootMinus_left {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : 0 ≤ covDet σ₁₁ σ₁₂ σ₂₂) (hσ₁₁ : σ₁₁ ≠ 0) (y : ℂ) :
    complexAnisotropicKernel σ₁₁ σ₁₂ σ₂₂ (kernelDualRootMinus σ₁₁ σ₁₂ σ₂₂ * y) y = 0 := by
  rw [complexAnisotropicKernel_factor_x hD hσ₁₁, sub_self, mul_zero]

/-- Strict positivity of $\gamma_\Sigma(x, y)$ on $\mathbb{R}^2 \setminus \{(0, 0)\}$ for
positive-definite $\Sigma$. -/
theorem anisotropicKernel_pos {σ₁₁ σ₁₂ σ₂₂ x y : ℝ}
    (hσ₁₁ : 0 < σ₁₁) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (hxy : (x, y) ≠ (0, 0)) :
    0 < anisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y := by
  have hsq : 2 * σ₁₁ * anisotropicKernel σ₁₁ σ₁₂ σ₂₂ x y =
      (σ₁₁ * x + σ₁₂ * y) ^ 2 + covDet σ₁₁ σ₁₂ σ₂₂ * y ^ 2 := by
    rw [anisotropicKernel_apply, covDet_apply]; ring
  have hpos : 0 < (σ₁₁ * x + σ₁₂ * y) ^ 2 + covDet σ₁₁ σ₁₂ σ₂₂ * y ^ 2 := by
    rcases eq_or_ne y 0 with rfl | hy
    · have hx : x ≠ 0 := fun hx0 ↦ hxy (Prod.ext hx0 rfl)
      have hx2 : 0 < (σ₁₁ * x) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hσ₁₁.ne' hx)
      linarith
    · have hy2 : 0 < covDet σ₁₁ σ₁₂ σ₂₂ * y ^ 2 := mul_pos hD (sq_pos_of_ne_zero hy)
      linarith [sq_nonneg (σ₁₁ * x + σ₁₂ * y)]
  rw [← hsq] at hpos
  nlinarith

end CharacteristicRootFactorization

section CovarianceAngleAndDegeneracy

open scoped ComplexConjugate

/-- Positivity of $\sigma_{22}$ and of the covariance determinant $D_\Sigma = \sigma_{11}\sigma_{22}
- \sigma_{12}^2$ implies $\sigma_{11} > 0$. -/
lemma pos_fst_of_pos_covDet {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    0 < σ₁₁ := by
  rw [covDet_apply] at hD
  nlinarith [sq_nonneg σ₁₂]

private lemma abs_lt_sqrt_mul_of_pos_covDet {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    |σ₁₂| < Real.sqrt (σ₁₁ * σ₂₂) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rw [covDet_apply] at hD
  linarith

/-- When $\sigma_{22} > 0$ and $D_\Sigma > 0$, the wedge opening angle $\theta_\Sigma$ lies
strictly in $(0, \pi)$. -/
theorem covAngle_mem_Ioo {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    covAngle σ₁₁ σ₁₂ σ₂₂ ∈ Set.Ioo 0 Real.pi := by
  have hsqrt : 0 < Real.sqrt (σ₁₁ * σ₂₂) :=
    Real.sqrt_pos.mpr (mul_pos (pos_fst_of_pos_covDet hσ₂₂ hD) hσ₂₂)
  have habs := abs_lt_sqrt_mul_of_pos_covDet hD
  have hlt1 : -σ₁₂ / Real.sqrt (σ₁₁ * σ₂₂) < 1 := by
    rw [div_lt_one hsqrt]; linarith [(abs_lt.mp habs).1]
  have hgt1 : -1 < -σ₁₂ / Real.sqrt (σ₁₁ * σ₂₂) := by
    rw [lt_div_iff₀ hsqrt]; linarith [(abs_lt.mp habs).2]
  rw [covAngle_apply]
  exact ⟨Real.arccos_pos.mpr hlt1, Real.arccos_lt_pi.mpr hgt1⟩

/-- Cosine of `covAngle` when $\sigma_{22} > 0$ and $D_\Sigma > 0$:
$\cos\theta_\Sigma = -\sigma_{12} / \sqrt{\sigma_{11}\sigma_{22}}$. -/
theorem cos_covAngle {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    Real.cos (covAngle σ₁₁ σ₁₂ σ₂₂) = -σ₁₂ / Real.sqrt (σ₁₁ * σ₂₂) := by
  have hsqrt : 0 < Real.sqrt (σ₁₁ * σ₂₂) :=
    Real.sqrt_pos.mpr (mul_pos (pos_fst_of_pos_covDet hσ₂₂ hD) hσ₂₂)
  have habs := abs_lt_sqrt_mul_of_pos_covDet hD
  rw [covAngle_apply, Real.cos_arccos]
  · rw [le_div_iff₀ hsqrt]; linarith [(abs_lt.mp habs).2]
  · rw [div_le_one hsqrt]; linarith [(abs_lt.mp habs).1]

/-- Sine of `covAngle` when $\sigma_{22} > 0$ and $D_\Sigma > 0$:
$\sin\theta_\Sigma = \sqrt{D_\Sigma} / \sqrt{\sigma_{11}\sigma_{22}}$. -/
theorem sin_covAngle {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂) =
      Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) / Real.sqrt (σ₁₁ * σ₂₂) := by
  have hσ₁₁ := pos_fst_of_pos_covDet hσ₂₂ hD
  have hprod : 0 < σ₁₁ * σ₂₂ := mul_pos hσ₁₁ hσ₂₂
  rw [covAngle_apply, Real.sin_arccos]
  have h1 : 1 - (-σ₁₂ / Real.sqrt (σ₁₁ * σ₂₂)) ^ 2 =
      covDet σ₁₁ σ₁₂ σ₂₂ / (σ₁₁ * σ₂₂) := by
    rw [div_pow, Real.sq_sqrt hprod.le, covDet_apply]
    field_simp [hprod.ne']
  rw [h1, Real.sqrt_div hD.le]

/-- When $\sigma_{22} > 0$ and $D_\Sigma > 0$, the characteristic slopes `kernelRootPlus` and
`kernelRootMinus` are distinct: $c_+(\Sigma) \ne c_-(\Sigma)$. -/
theorem kernelRootPlus_ne_kernelRootMinus {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    kernelRootPlus σ₁₁ σ₁₂ σ₂₂ ≠ kernelRootMinus σ₁₁ σ₁₂ σ₂₂ := by
  intro heq
  have hdiff : kernelRootPlus σ₁₁ σ₁₂ σ₂₂ - kernelRootMinus σ₁₁ σ₁₂ σ₂₂ = 0 :=
    sub_eq_zero.mpr heq
  have him : (kernelRootPlus σ₁₁ σ₁₂ σ₂₂ - kernelRootMinus σ₁₁ σ₁₂ σ₂₂).im =
      2 * Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) / σ₂₂ := by
    have hval : kernelRootPlus σ₁₁ σ₁₂ σ₂₂ - kernelRootMinus σ₁₁ σ₁₂ σ₂₂ =
        ((2 * Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) / σ₂₂ : ℝ) : ℂ) * Complex.I := by
      rw [kernelRootPlus_apply, kernelRootMinus_apply]; push_cast; ring
    rw [hval, Complex.mul_I_im, Complex.ofReal_re]
  rw [hdiff, Complex.zero_im] at him
  have hpos : 0 < 2 * Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) / σ₂₂ :=
    div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hD)) hσ₂₂
  linarith

/-- Polar form $c_+(\Sigma) = \sqrt{\sigma_{11}/\sigma_{22}}\,\mathrm{e}^{i\theta_\Sigma}$ for
positive-definite $\Sigma$. -/
theorem kernelRootPlus_eq_polar {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    kernelRootPlus σ₁₁ σ₁₂ σ₂₂ =
      (Real.sqrt (σ₁₁ / σ₂₂) : ℂ) * Complex.exp ((covAngle σ₁₁ σ₁₂ σ₂₂ : ℂ) * Complex.I) := by
  have hσ₁₁ := pos_fst_of_pos_covDet hσ₂₂ hD
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_covAngle hσ₂₂ hD, sin_covAngle hσ₂₂ hD, Real.sqrt_div hσ₁₁.le,
    Real.sqrt_mul hσ₁₁.le, kernelRootPlus_apply]
  have h1 : (Real.sqrt σ₁₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hσ₁₁).ne'
  have h2 : (Real.sqrt σ₂₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hσ₂₂).ne'
  have h2sq : ((Real.sqrt σ₂₂ : ℂ)) ^ 2 = (σ₂₂ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hσ₂₂.le]
  push_cast
  field_simp [h1, h2, hσ₂₂.ne']
  rw [h2sq]

/-- Polar form $c_-(\Sigma) = \sqrt{\sigma_{11}/\sigma_{22}}\,\mathrm{e}^{-i\theta_\Sigma}$ for
positive-definite $\Sigma$. -/
theorem kernelRootMinus_eq_polar {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    kernelRootMinus σ₁₁ σ₁₂ σ₂₂ =
      (Real.sqrt (σ₁₁ / σ₂₂) : ℂ) * Complex.exp (-((covAngle σ₁₁ σ₁₂ σ₂₂ : ℂ) * Complex.I)) := by
  have hc := congr_arg conj (kernelRootPlus_eq_polar hσ₂₂ hD)
  have hconj_plus : conj (kernelRootPlus σ₁₁ σ₁₂ σ₂₂) = kernelRootMinus σ₁₁ σ₁₂ σ₂₂ := by
    rw [← conj_kernelRootMinus, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [hconj_plus, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg] at hc
  exact hc

/-- At the singular boundary $D_\Sigma = 0$, the upper characteristic slope `kernelRootPlus`
coalesces to $-(\sigma_{12} : \mathbb{C}) / (\sigma_{22} : \mathbb{C})$. -/
theorem kernelRootPlus_eq_neg_div_of_covDet_eq_zero {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : covDet σ₁₁ σ₁₂ σ₂₂ = 0) :
    kernelRootPlus σ₁₁ σ₁₂ σ₂₂ = -(σ₁₂ : ℂ) / (σ₂₂ : ℂ) := by
  rw [kernelRootPlus_apply, hD, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, add_zero]

/-- At the singular boundary $D_\Sigma = 0$, the lower characteristic slope `kernelRootMinus`
coalesces to $-(\sigma_{12} : \mathbb{C}) / (\sigma_{22} : \mathbb{C})$. -/
theorem kernelRootMinus_eq_neg_div_of_covDet_eq_zero {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : covDet σ₁₁ σ₁₂ σ₂₂ = 0) :
    kernelRootMinus σ₁₁ σ₁₂ σ₂₂ = -(σ₁₂ : ℂ) / (σ₂₂ : ℂ) := by
  rw [kernelRootMinus_apply, hD, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, sub_zero]

/-- Singular coalescence at $D_\Sigma = 0$: `kernelRootPlus` and `kernelRootMinus` coincide. -/
theorem kernelRootPlus_eq_kernelRootMinus_of_covDet_eq_zero {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : covDet σ₁₁ σ₁₂ σ₂₂ = 0) :
    kernelRootPlus σ₁₁ σ₁₂ σ₂₂ = kernelRootMinus σ₁₁ σ₁₂ σ₂₂ :=
  (kernelRootPlus_eq_neg_div_of_covDet_eq_zero hD).trans
    (kernelRootMinus_eq_neg_div_of_covDet_eq_zero hD).symm

/-- At $D_\Sigma = 0$, the squared root gap $(c_+(\Sigma) - c_-(\Sigma))^2$ vanishes. -/
theorem sub_sq_kernelRoot_eq_zero_of_covDet_eq_zero {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hD : covDet σ₁₁ σ₁₂ σ₂₂ = 0) :
    (kernelRootPlus σ₁₁ σ₁₂ σ₂₂ - kernelRootMinus σ₁₁ σ₁₂ σ₂₂) ^ 2 = 0 := by
  rw [kernelRootPlus_eq_kernelRootMinus_of_covDet_eq_zero hD, sub_self, zero_pow two_ne_zero]

/-- At the singular boundary $\sigma_{12} = -\sqrt{\sigma_{11}\sigma_{22}} < 0$ ($\det\Sigma = 0$),
the wedge opening angle degenerates to $\theta_\Sigma = 0$. -/
theorem covAngle_eq_zero_of_covDet_eq_zero_of_neg {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₁₁ : 0 < σ₁₁) (hσ₂₂ : 0 < σ₂₂) (hσ₁₂ : σ₁₂ = -Real.sqrt (σ₁₁ * σ₂₂)) :
    covAngle σ₁₁ σ₁₂ σ₂₂ = 0 := by
  have hsqrt : Real.sqrt (σ₁₁ * σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hσ₁₁ hσ₂₂)).ne'
  rw [covAngle_apply, hσ₁₂, neg_neg, div_self hsqrt, Real.arccos_one]

/-- At the singular boundary $\sigma_{12} = \sqrt{\sigma_{11}\sigma_{22}} > 0$ ($\det\Sigma = 0$),
the wedge opening angle degenerates to $\theta_\Sigma = \pi$. -/
theorem covAngle_eq_pi_of_covDet_eq_zero_of_pos {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hσ₁₁ : 0 < σ₁₁) (hσ₂₂ : 0 < σ₂₂) (hσ₁₂ : σ₁₂ = Real.sqrt (σ₁₁ * σ₂₂)) :
    covAngle σ₁₁ σ₁₂ σ₂₂ = Real.pi := by
  have hsqrt : Real.sqrt (σ₁₁ * σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hσ₁₁ hσ₂₂)).ne'
  rw [covAngle_apply, hσ₁₂, neg_div, div_self hsqrt, Real.arccos_neg_one]

end CovarianceAngleAndDegeneracy

section CovarianceShearEquiv

open Set MeasureTheory

/-- Forward covariance shear map $\Phi_\Sigma(u, v) =
\bigl((\sigma_{22} u - \sigma_{12} v) / \sqrt{\sigma_{22} D_\Sigma},\; v / \sqrt{\sigma_{22}}\bigr)$
as a continuous linear map on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def covShearMap (σ₁₁ σ₁₂ σ₂₂ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  planarLinMap (Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂))
    (-σ₁₂ / Real.sqrt (σ₂₂ * covDet σ₁₁ σ₁₂ σ₂₂)) 0 (1 / Real.sqrt σ₂₂)

/-- Unfolding equality for `covShearMap` as a `planarLinMap`. -/
lemma covShearMap_def (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    covShearMap σ₁₁ σ₁₂ σ₂₂ =
      planarLinMap (Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂))
        (-σ₁₂ / Real.sqrt (σ₂₂ * covDet σ₁₁ σ₁₂ σ₂₂)) 0 (1 / Real.sqrt σ₂₂) :=
  rfl

/-- Coordinate evaluation of the forward covariance shear `covShearMap`. -/
@[simp, grind =]
lemma covShearMap_apply (σ₁₁ σ₁₂ σ₂₂ : ℝ) (p : ℝ × ℝ) :
    covShearMap σ₁₁ σ₁₂ σ₂₂ p =
      (Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂) * p.1 +
        (-σ₁₂ / Real.sqrt (σ₂₂ * covDet σ₁₁ σ₁₂ σ₂₂)) * p.2,
        (1 / Real.sqrt σ₂₂) * p.2) := by
  simp [covShearMap_def]

/-- Inverse covariance shear map $\Phi_\Sigma^{-1}(\xi, \zeta) =
\bigl(\sqrt{D_\Sigma / \sigma_{22}}\,\xi + (\sigma_{12} / \sqrt{\sigma_{22}})\,\zeta,\;
\sqrt{\sigma_{22}}\,\zeta\bigr)$ as a continuous linear map on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def covShearInvMap (σ₁₁ σ₁₂ σ₂₂ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  planarLinMap (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂ / σ₂₂)) (σ₁₂ / Real.sqrt σ₂₂) 0 (Real.sqrt σ₂₂)

/-- Unfolding equality for `covShearInvMap` as a `planarLinMap`. -/
lemma covShearInvMap_def (σ₁₁ σ₁₂ σ₂₂ : ℝ) :
    covShearInvMap σ₁₁ σ₁₂ σ₂₂ =
      planarLinMap (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂ / σ₂₂)) (σ₁₂ / Real.sqrt σ₂₂) 0
        (Real.sqrt σ₂₂) :=
  rfl

/-- Coordinate evaluation of the inverse covariance shear `covShearInvMap`. -/
@[simp, grind =]
lemma covShearInvMap_apply (σ₁₁ σ₁₂ σ₂₂ : ℝ) (q : ℝ × ℝ) :
    covShearInvMap σ₁₁ σ₁₂ σ₂₂ q =
      (Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂ / σ₂₂) * q.1 + (σ₁₂ / Real.sqrt σ₂₂) * q.2,
        Real.sqrt σ₂₂ * q.2) := by
  simp [covShearInvMap_def]

/-- When $\sigma_{22} > 0$ and $D_\Sigma > 0$, the Jacobian determinant of `covShearInvMap`
equals $\sqrt{D_\Sigma}$. -/
theorem det_covShearInvMap {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂) (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    (covShearInvMap σ₁₁ σ₁₂ σ₂₂).det = Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) := by
  rw [covShearInvMap_def, det_planarLinMap, mul_zero, sub_zero, Real.sqrt_div hD.le,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hσ₂₂).ne']

/-- Left-inverse identity $\Phi_\Sigma^{-1}(\Phi_\Sigma(p)) = p$ for positive-definite $\Sigma$. -/
lemma covShearInvMap_covShearMap {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (p : ℝ × ℝ) :
    covShearInvMap σ₁₁ σ₁₂ σ₂₂ (covShearMap σ₁₁ σ₁₂ σ₂₂ p) = p := by
  have hs2 : Real.sqrt σ₂₂ ≠ 0 := (Real.sqrt_pos.mpr hσ₂₂).ne'
  have hsD : Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  ext
  · simp only [covShearInvMap_apply, covShearMap_apply, Real.sqrt_div hD.le,
      Real.sqrt_div hσ₂₂.le, Real.sqrt_mul hσ₂₂.le]
    field_simp [hs2, hsD]
    ring
  · simp only [covShearInvMap_apply, covShearMap_apply]
    field_simp [hs2]

/-- Right-inverse identity $\Phi_\Sigma(\Phi_\Sigma^{-1}(q)) = q$ for positive-definite
$\Sigma$. -/
lemma covShearMap_covShearInvMap {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (q : ℝ × ℝ) :
    covShearMap σ₁₁ σ₁₂ σ₂₂ (covShearInvMap σ₁₁ σ₁₂ σ₂₂ q) = q := by
  have hs2 : Real.sqrt σ₂₂ ≠ 0 := (Real.sqrt_pos.mpr hσ₂₂).ne'
  have hsD : Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  ext
  · simp only [covShearMap_apply, covShearInvMap_apply, Real.sqrt_div hD.le,
      Real.sqrt_div hσ₂₂.le, Real.sqrt_mul hσ₂₂.le]
    field_simp [hs2, hsD]
    ring
  · simp only [covShearMap_apply, covShearInvMap_apply]
    field_simp [hs2]

/-- Continuous linear equivalence $\Phi_\Sigma : \mathbb{R}^2 \simeq_L \mathbb{R}^2$ for
positive-definite $\Sigma$. -/
noncomputable def covShearCLE {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (covShearMap σ₁₁ σ₁₂ σ₂₂)
    (covShearInvMap σ₁₁ σ₁₂ σ₂₂)
    (ContinuousLinearMap.ext (covShearMap_covShearInvMap hσ₂₂ hD))
    (ContinuousLinearMap.ext (covShearInvMap_covShearMap hσ₂₂ hD))

/-- Unfolding equality for `covShearCLE` via `ContinuousLinearEquiv.ofContinuousLinearMap`. -/
lemma covShearCLE_def {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    covShearCLE hσ₂₂ hD =
      ContinuousLinearEquiv.ofContinuousLinearMap (covShearMap σ₁₁ σ₁₂ σ₂₂)
        (covShearInvMap σ₁₁ σ₁₂ σ₂₂)
        (ContinuousLinearMap.ext (covShearMap_covShearInvMap hσ₂₂ hD))
        (ContinuousLinearMap.ext (covShearInvMap_covShearMap hσ₂₂ hD)) :=
  rfl

/-- Applying `covShearCLE` agrees with `covShearMap`. -/
@[simp, grind =]
lemma covShearCLE_apply {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (p : ℝ × ℝ) :
    covShearCLE hσ₂₂ hD p = covShearMap σ₁₁ σ₁₂ σ₂₂ p :=
  rfl

/-- Applying the inverse of `covShearCLE` agrees with `covShearInvMap`. -/
@[simp, grind =]
lemma covShearCLE_symm_apply {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (q : ℝ × ℝ) :
    (covShearCLE hσ₂₂ hD).symm q = covShearInvMap σ₁₁ σ₁₂ σ₂₂ q :=
  rfl

end CovarianceShearEquiv

section CovarianceShearPolarWedge

open Set MeasureTheory

/-- Open planar polar wedge $K_\theta = \{(\rho\cos\eta, \rho\sin\eta) : \rho > 0,\; 0 < \eta <
\theta\}$. -/
noncomputable def covPolarWedge (θ : ℝ) : Set (ℝ × ℝ) :=
  polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ Ioo 0 θ)

/-- Unfolding equality for `covPolarWedge` as the image of $(0, \infty) \times (0, \theta)$ under
`polarCoord.symm`. -/
lemma covPolarWedge_def (θ : ℝ) :
    covPolarWedge θ = polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ Ioo 0 θ) :=
  rfl

/-- Membership characterization of `covPolarWedge`: $q \in K_\theta$ if and only if $q$ is the
polar image of some $(\rho, \eta)$ with $0 < \rho$ and $0 < \eta < \theta$. -/
@[simp, grind =]
lemma mem_covPolarWedge_iff {θ : ℝ} {q : ℝ × ℝ} :
    q ∈ covPolarWedge θ ↔
      ∃ p : ℝ × ℝ, (0 < p.1 ∧ 0 < p.2 ∧ p.2 < θ) ∧ polarCoord.symm p = q := by
  simp only [covPolarWedge_def, mem_image, mem_prod, mem_Ioi, mem_Ioo, and_assoc]

/-- Polar action of the inverse shear map $\Phi_\Sigma^{-1}(\rho\cos\eta, \rho\sin\eta) =
(\rho\sqrt{\sigma_{11}}\sin(\theta_\Sigma - \eta),\; \rho\sqrt{\sigma_{22}}\sin\eta)$. -/
theorem covShearInvMap_polar {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) (r η : ℝ) :
    covShearInvMap σ₁₁ σ₁₂ σ₂₂ (r * Real.cos η, r * Real.sin η) =
      (r * Real.sqrt σ₁₁ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - η),
        r * Real.sqrt σ₂₂ * Real.sin η) := by
  have hσ₁₁ := pos_fst_of_pos_covDet hσ₂₂ hD
  have hs1 : Real.sqrt σ₁₁ ≠ 0 := (Real.sqrt_pos.mpr hσ₁₁).ne'
  have hs2 : Real.sqrt σ₂₂ ≠ 0 := (Real.sqrt_pos.mpr hσ₂₂).ne'
  ext
  · rw [covShearInvMap_apply, Real.sin_sub, cos_covAngle hσ₂₂ hD, sin_covAngle hσ₂₂ hD,
      Real.sqrt_div hD.le, Real.sqrt_mul hσ₁₁.le]
    field_simp [hs1, hs2]
    ring
  · simp only [covShearInvMap_apply]
    ring

/-- The inverse covariance shear $\Phi_\Sigma^{-1}$ maps $K_{\theta_\Sigma}$ onto the open first
quadrant $(0, \infty)^2$. -/
theorem covShearCLE_symm_image_wedge {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    (covShearCLE hσ₂₂ hD).symm '' covPolarWedge (covAngle σ₁₁ σ₁₂ σ₂₂) = posQuadrant := by
  have hσ₁₁ := pos_fst_of_pos_covDet hσ₂₂ hD
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  ext ⟨u, v⟩
  simp only [mem_image, mem_covPolarWedge_iff, covShearCLE_symm_apply, mem_posQuadrant_iff]
  constructor
  · rintro ⟨_, ⟨⟨r, η⟩, ⟨hr, hη0, hηθ⟩, rfl⟩, hmap⟩
    dsimp only at hr hη0 hηθ
    simp only [polarCoord_symm_apply, covShearInvMap_polar hσ₂₂ hD, Prod.mk.injEq] at hmap
    rw [← hmap.1, ← hmap.2]
    have hsin1 : 0 < Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - η) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hηθ) (by linarith [hθ.2])
    have hsin2 : 0 < Real.sin η :=
      Real.sin_pos_of_pos_of_lt_pi hη0 (lt_trans hηθ hθ.2)
    exact ⟨mul_pos (mul_pos hr (Real.sqrt_pos.mpr hσ₁₁)) hsin1,
      mul_pos (mul_pos hr (Real.sqrt_pos.mpr hσ₂₂)) hsin2⟩
  · rintro ⟨hu, hv⟩
    let q := covShearMap σ₁₁ σ₁₂ σ₂₂ (u, v)
    have hq2_pos : 0 < q.2 := by
      simp only [q, covShearMap_apply]
      exact mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hσ₂₂)) hv
    have hq_src : q ∈ polarCoord.source := Or.inr hq2_pos.ne'
    let rη := polarCoord q
    have hrη_tgt : rη ∈ polarCoord.target := polarCoord.map_source hq_src
    have hrη_symm : polarCoord.symm rη = q := polarCoord.left_inv hq_src
    rcases hrη_tgt with ⟨hr_pos, hη_Ioo⟩
    change 0 < rη.1 at hr_pos
    change -Real.pi < rη.2 ∧ rη.2 < Real.pi at hη_Ioo
    have hsin_η_pos : 0 < Real.sin rη.2 := by
      have h2 : rη.1 * Real.sin rη.2 = q.2 := by
        simpa [polarCoord_symm_apply] using congr_arg Prod.snd hrη_symm
      nlinarith
    have hη_pos : 0 < rη.2 := by
      by_contra hle
      push Not at hle
      have hsin_nonpos : Real.sin rη.2 ≤ 0 := by
        have hneg : 0 ≤ -rη.2 := neg_nonneg.mpr hle
        have hlt_pi : -rη.2 < Real.pi := by linarith [hη_Ioo.1]
        rcases eq_or_lt_of_le hneg with h0 | hpos
        · have hz : rη.2 = 0 := by linarith
          simp [hz]
        · have := Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
          rw [Real.sin_neg] at this
          linarith
      linarith
    have hq_inv : covShearInvMap σ₁₁ σ₁₂ σ₂₂ q = (u, v) :=
      covShearInvMap_covShearMap hσ₂₂ hD (u, v)
    have hu_eq : rη.1 * Real.sqrt σ₁₁ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - rη.2) = u := by
      have h1 := congr_arg Prod.fst (hrη_symm.symm ▸ hq_inv)
      simpa [polarCoord_symm_apply, covShearInvMap_polar hσ₂₂ hD] using h1
    have hsin_diff_pos : 0 < Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - rη.2) := by
      have hfac : 0 < rη.1 * Real.sqrt σ₁₁ := mul_pos hr_pos (Real.sqrt_pos.mpr hσ₁₁)
      nlinarith
    have hη_lt_θ : rη.2 < covAngle σ₁₁ σ₁₂ σ₂₂ := by
      by_contra hge
      push Not at hge
      have hsub_nonneg : 0 ≤ rη.2 - covAngle σ₁₁ σ₁₂ σ₂₂ := sub_nonneg.mpr hge
      have hsub_lt_pi : rη.2 - covAngle σ₁₁ σ₁₂ σ₂₂ < Real.pi := by linarith [hη_Ioo.2, hθ.1]
      rcases eq_or_lt_of_le hsub_nonneg with h0 | hpos
      · have hz : covAngle σ₁₁ σ₁₂ σ₂₂ - rη.2 = 0 := by linarith
        rw [hz, Real.sin_zero] at hsin_diff_pos
        linarith
      · have hpos_sin := Real.sin_pos_of_pos_of_lt_pi hpos hsub_lt_pi
        have hneg_eq : Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂ - rη.2) =
            -Real.sin (rη.2 - covAngle σ₁₁ σ₁₂ σ₂₂) := by
          rw [← Real.sin_neg]; congr 1; ring
        linarith
    exact ⟨q, ⟨rη, ⟨hr_pos, hη_pos, hη_lt_θ⟩, hrη_symm⟩, hq_inv⟩

/-- Under `covShearCLE`, the open first quadrant $(0, \infty)^2$ maps bijectively onto the open
polar wedge $K_{\theta_\Sigma}$. -/
theorem covShearCLE_image_posQuadrant {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    covShearCLE hσ₂₂ hD '' posQuadrant = covPolarWedge (covAngle σ₁₁ σ₁₂ σ₂₂) := by
  rw [← covShearCLE_symm_image_wedge hσ₂₂ hD, ContinuousLinearEquiv.image_symm_image]

/-- Under `covShearCLE`, the open positive horizontal axis $(0, \infty) \times \{0\}$ maps onto
the polar ray $\eta = 0$, namely $\{(\rho \cos 0, \rho \sin 0) : \rho > 0\}$. -/
theorem covShearCLE_image_posAxisFst {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    covShearCLE hσ₂₂ hD '' (Ioi (0 : ℝ) ×ˢ {(0 : ℝ)}) =
      polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ {(0 : ℝ)}) := by
  have hσ₁₁ := pos_fst_of_pos_covDet hσ₂₂ hD
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  set c := Real.sqrt σ₁₁ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂)
  have hc : 0 < c :=
    mul_pos (Real.sqrt_pos.mpr hσ₁₁) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hsymm : (covShearCLE hσ₂₂ hD).symm '' (polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ {(0 : ℝ)})) =
      Ioi (0 : ℝ) ×ˢ {(0 : ℝ)} := by
    ext ⟨u, v⟩
    simp only [mem_image, mem_prod, mem_Ioi, mem_singleton_iff, covShearCLE_symm_apply]
    constructor
    · rintro ⟨_, ⟨⟨r, η⟩, ⟨hr, hη⟩, rfl⟩, hmap⟩
      dsimp only at hr hη
      subst hη
      rw [polarCoord_symm_apply, covShearInvMap_polar hσ₂₂ hD, sub_zero, Real.sin_zero,
        mul_zero, Prod.mk.injEq] at hmap
      exact ⟨hmap.1 ▸ by simpa only [c, mul_assoc] using mul_pos hr hc, hmap.2.symm⟩
    · rintro ⟨hu, rfl⟩
      refine ⟨((u / c) * Real.cos 0, (u / c) * Real.sin 0),
        ⟨(u / c, 0), ⟨div_pos hu hc, rfl⟩, rfl⟩, ?_⟩
      rw [covShearInvMap_polar hσ₂₂ hD, sub_zero, Real.sin_zero, mul_zero, mul_assoc,
        div_mul_cancel₀ u hc.ne']
  conv_lhs => rw [← hsymm]
  exact ContinuousLinearEquiv.image_symm_image _ _

/-- Under `covShearCLE`, the open positive vertical axis $\{0\} \times (0, \infty)$ maps onto the
polar ray $\eta = \theta_\Sigma$, namely
$\{(\rho \cos\theta_\Sigma, \rho \sin\theta_\Sigma) : \rho > 0\}$. -/
theorem covShearCLE_image_posAxisSnd {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) :
    covShearCLE hσ₂₂ hD '' ({(0 : ℝ)} ×ˢ Ioi (0 : ℝ)) =
      polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ {covAngle σ₁₁ σ₁₂ σ₂₂}) := by
  have hθ := covAngle_mem_Ioo hσ₂₂ hD
  set d := Real.sqrt σ₂₂ * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂)
  have hd : 0 < d :=
    mul_pos (Real.sqrt_pos.mpr hσ₂₂) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hsymm :
      (covShearCLE hσ₂₂ hD).symm ''
          (polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ {covAngle σ₁₁ σ₁₂ σ₂₂})) =
        {(0 : ℝ)} ×ˢ Ioi (0 : ℝ) := by
    ext ⟨u, v⟩
    simp only [mem_image, mem_prod, mem_Ioi, mem_singleton_iff, covShearCLE_symm_apply]
    constructor
    · rintro ⟨_, ⟨⟨r, η⟩, ⟨hr, hη⟩, rfl⟩, hmap⟩
      dsimp only at hr hη
      subst hη
      simp only [polarCoord_symm_apply, covShearInvMap_polar hσ₂₂ hD, sub_self, Real.sin_zero,
        mul_zero, Prod.mk.injEq] at hmap
      exact ⟨hmap.1.symm, hmap.2 ▸ by simpa only [d, mul_assoc] using mul_pos hr hd⟩
    · rintro ⟨rfl, hv⟩
      refine ⟨((v / d) * Real.cos (covAngle σ₁₁ σ₁₂ σ₂₂),
        (v / d) * Real.sin (covAngle σ₁₁ σ₁₂ σ₂₂)),
        ⟨(v / d, covAngle σ₁₁ σ₁₂ σ₂₂), ⟨div_pos hv hd, rfl⟩, rfl⟩, ?_⟩
      rw [covShearInvMap_polar hσ₂₂ hD, sub_self, Real.sin_zero, mul_zero, mul_assoc,
        div_mul_cancel₀ v hd.ne']
  conv_lhs => rw [← hsymm]
  exact ContinuousLinearEquiv.image_symm_image _ _

end CovarianceShearPolarWedge

section CovarianceShearIntertwining

private lemma second_slice_eq_fderiv {h : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hh : ContDiffAt ℝ 2 h q) :
    deriv (fun u ↦ deriv (fun u' ↦ h (u', q.2)) u) q.1 =
        fderiv ℝ (fderiv ℝ h) q (1, 0) (1, 0) ∧
      deriv (fun u ↦ deriv (fun v ↦ h (u, v)) q.2) q.1 =
        fderiv ℝ (fderiv ℝ h) q (1, 0) (0, 1) ∧
      deriv (fun v ↦ deriv (fun v' ↦ h (q.1, v')) v) q.2 =
        fderiv ℝ (fderiv ℝ h) q (0, 1) (0, 1) := by
  have hh_ev : ∀ᶠ z in nhds q, ContDiffAt ℝ 2 h z := hh.eventually (by simp)
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ h) q :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hinj1 : ∀ u : ℝ, HasDerivAt (fun u' : ℝ ↦ (u', q.2)) (1, 0) u := fun u ↦
    (hasDerivAt_id u).prodMk (hasDerivAt_const u q.2)
  have hinj2 : ∀ v : ℝ, HasDerivAt (fun v' : ℝ ↦ (q.1, v')) (0, 1) v := fun v ↦
    (hasDerivAt_const v q.1).prodMk (hasDerivAt_id v)
  have hev_u1 : (fun u ↦ deriv (fun u' ↦ h (u', q.2)) u) =ᶠ[nhds q.1]
      fun u ↦ fderiv ℝ h (u, q.2) (1, 0) := by
    filter_upwards [(hinj1 q.1).continuousAt.eventually hh_ev] with u hu
    exact ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u (hinj1 u)).deriv
  have hev_u2 : (fun u ↦ deriv (fun v ↦ h (u, v)) q.2) =ᶠ[nhds q.1]
      fun u ↦ fderiv ℝ h (u, q.2) (0, 1) := by
    filter_upwards [(hinj1 q.1).continuousAt.eventually hh_ev] with u hu
    have hinj_u : HasDerivAt (fun v' : ℝ ↦ (u, v')) (0, 1) q.2 :=
      (hasDerivAt_const q.2 u).prodMk (hasDerivAt_id q.2)
    exact ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2 hinj_u).deriv
  have hev_v2 : (fun v ↦ deriv (fun v' ↦ h (q.1, v')) v) =ᶠ[nhds q.2]
      fun v ↦ fderiv ℝ h (q.1, v) (0, 1) := by
    filter_upwards [(hinj2 q.2).continuousAt.eventually hh_ev] with v hv
    exact ((hv.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt v (hinj2 v)).deriv
  have heval : ∀ w : ℝ × ℝ, ∀ (φ : ℝ → ℝ × ℝ) (w₀ : ℝ × ℝ) (t : ℝ),
      HasDerivAt φ w₀ t → φ t = q →
      HasDerivAt (fun s ↦ fderiv ℝ h (φ s) w) (fderiv ℝ (fderiv ℝ h) q w₀ w) t := by
    intro w φ w₀ t hφ hφt
    let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    have hdiff_φ : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (φ t)) (φ t) := by
      rw [hφt]; exact hdiff1.hasFDerivAt
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ h (φ s))
        (fderiv ℝ (fderiv ℝ h) (φ t) w₀) t := hdiff_φ.comp_hasDerivAt t hφ
    have hev_comp : HasDerivAt (fun s ↦ ev (fderiv ℝ h (φ s)))
        (ev (fderiv ℝ (fderiv ℝ h) (φ t) w₀)) t := ev.hasFDerivAt.comp_hasDerivAt t hcomp
    rw [hφt] at hev_comp
    exact hev_comp
  refine ⟨?_, ?_, ?_⟩
  · rw [hev_u1.deriv_eq, (heval (1, 0) _ (1, 0) q.1 (hinj1 q.1) rfl).deriv]
  · rw [hev_u2.deriv_eq, (heval (0, 1) _ (1, 0) q.1 (hinj1 q.1) rfl).deriv]
  · rw [hev_v2.deriv_eq, (heval (0, 1) _ (0, 1) q.2 (hinj2 q.2) rfl).deriv]

/-- Elliptic operator intertwining under the covariance shear $\Phi_\Sigma$:
$\mathcal{G}_\Sigma(g \circ \Phi_\Sigma)(p) = \frac{1}{2}(\partial_1^2 g + \partial_2^2 g)
(\Phi_\Sigma(p))$ for every $g : \mathbb{R}^2 \to \mathbb{R}$ that is $C^2$ at $\Phi_\Sigma(p)$. -/
theorem anisotropicGen_comp_covShearMap {σ₁₁ σ₁₂ σ₂₂ : ℝ} (hσ₂₂ : 0 < σ₂₂)
    (hD : 0 < covDet σ₁₁ σ₁₂ σ₂₂) {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ 2 g (covShearMap σ₁₁ σ₁₂ σ₂₂ p)) :
    anisotropicGen σ₁₁ σ₁₂ σ₂₂ (g ∘ covShearMap σ₁₁ σ₁₂ σ₂₂) p =
      (1 / 2 : ℝ) *
        (deriv (fun ξ ↦ deriv (fun ξ' ↦ g (ξ', (covShearMap σ₁₁ σ₁₂ σ₂₂ p).2)) ξ)
            (covShearMap σ₁₁ σ₁₂ σ₂₂ p).1 +
          deriv (fun ζ ↦ deriv (fun ζ' ↦ g ((covShearMap σ₁₁ σ₁₂ σ₂₂ p).1, ζ')) ζ)
            (covShearMap σ₁₁ σ₁₂ σ₂₂ p).2) := by
  let L := covShearMap σ₁₁ σ₁₂ σ₂₂
  have hcomp_c2 : ContDiffAt ℝ 2 (g ∘ L) p := hg.comp p L.contDiff.contDiffAt
  obtain ⟨hf11, hf12, hf22⟩ := second_slice_eq_fderiv hcomp_c2
  obtain ⟨hg11, _, hg22⟩ := second_slice_eq_fderiv hg
  have hg_ev : ∀ᶠ z in nhds (L p), ContDiffAt ℝ 2 g z := hg.eventually (by simp)
  have hfderiv_ev : fderiv ℝ (g ∘ L) =ᶠ[nhds p]
      fun q ↦ (fderiv ℝ g (L q)).comp L := by
    filter_upwards [L.continuous.continuousAt.eventually hg_ev] with q hq
    exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp q L.hasFDerivAt).fderiv
  have hg_diff1 : DifferentiableAt ℝ (fderiv ℝ g) (L p) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let postL : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ).flip L
  have h2nd : HasFDerivAt (fun q ↦ (fderiv ℝ g (L q)).comp L)
      (postL.comp ((fderiv ℝ (fderiv ℝ g) (L p)).comp L)) p :=
    postL.hasFDerivAt.comp p (hg_diff1.hasFDerivAt.comp p L.hasFDerivAt)
  have hfderiv2 : fderiv ℝ (fderiv ℝ (g ∘ L)) p =
      postL.comp ((fderiv ℝ (fderiv ℝ g) (L p)).comp L) :=
    (h2nd.congr_of_eventuallyEq hfderiv_ev).fderiv
  set B := fderiv ℝ (fderiv ℝ g) (L p)
  have hsymm : B (1, 0) (0, 1) = B (0, 1) (1, 0) :=
    (hg.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq (1, 0) (0, 1)
  rw [anisotropicGen_apply, hf11, hf12, hf22, hg11, hg22, hfderiv2]
  simp only [postL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, smul_eq_mul]
  set b₁₁ := Real.sqrt (σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂)
  set b₁₂ := -σ₁₂ / Real.sqrt (σ₂₂ * covDet σ₁₁ σ₁₂ σ₂₂)
  set b₂₂ := 1 / Real.sqrt σ₂₂
  have hL10 : L (1, 0) = b₁₁ • (1, 0) := by
    ext <;> simp [L, covShearMap_apply, b₁₁]
  have hL01 : L (0, 1) = b₁₂ • (1, 0) + b₂₂ • (0, 1) := by
    ext <;> simp [L, covShearMap_apply, b₁₂, b₂₂]
  rw [hL10, hL01]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]
  have hb11_sq : b₁₁ ^ 2 = σ₂₂ / covDet σ₁₁ σ₁₂ σ₂₂ := Real.sq_sqrt (div_nonneg hσ₂₂.le hD.le)
  have hb22_sq : b₂₂ ^ 2 = 1 / σ₂₂ := by
    simp only [b₂₂, div_pow, one_pow, Real.sq_sqrt hσ₂₂.le]
  have hb12_sq : b₁₂ ^ 2 = σ₁₂ ^ 2 / (σ₂₂ * covDet σ₁₁ σ₁₂ σ₂₂) := by
    simp only [b₁₂, div_pow, neg_sq, Real.sq_sqrt (mul_nonneg hσ₂₂.le hD.le)]
  have hb11_b12 : b₁₁ * b₁₂ = -σ₁₂ / covDet σ₁₁ σ₁₂ σ₂₂ := by
    simp only [b₁₁, b₁₂, Real.sqrt_div hσ₂₂.le, Real.sqrt_mul hσ₂₂.le]
    have hs2 : Real.sqrt σ₂₂ ≠ 0 := (Real.sqrt_pos.mpr hσ₂₂).ne'
    have hsD : Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    have hD_sq : Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) * Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) =
        covDet σ₁₁ σ₁₂ σ₂₂ := Real.mul_self_sqrt hD.le
    field_simp [hs2, hsD]
    rw [sq, hD_sq]
    ring
  have hb11_b22 : b₁₁ * b₂₂ = 1 / Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) := by
    simp only [b₁₁, b₂₂, Real.sqrt_div hσ₂₂.le]
    have hs2 : Real.sqrt σ₂₂ ≠ 0 := (Real.sqrt_pos.mpr hσ₂₂).ne'
    have hsD : Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    field_simp [hs2, hsD]
  have hb12_b22 : b₁₂ * b₂₂ = -σ₁₂ / (σ₂₂ * Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂)) := by
    simp only [b₁₂, b₂₂, Real.sqrt_mul hσ₂₂.le]
    have hs2 : Real.sqrt σ₂₂ ≠ 0 := (Real.sqrt_pos.mpr hσ₂₂).ne'
    have hsD : Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    have h2_sq : Real.sqrt σ₂₂ * Real.sqrt σ₂₂ = σ₂₂ := Real.mul_self_sqrt hσ₂₂.le
    field_simp [hs2, hsD]
    rw [sq, h2_sq]
  have hcoef1 : (σ₁₁ / 2) * b₁₁ ^ 2 + σ₁₂ * (b₁₁ * b₁₂) + (σ₂₂ / 2) * b₁₂ ^ 2 = 1 / 2 := by
    rw [hb11_sq, hb11_b12, hb12_sq, covDet_apply]
    have hD_ne : σ₁₁ * σ₂₂ - σ₁₂ ^ 2 ≠ 0 := by rw [← covDet_apply]; exact hD.ne'
    field_simp [hσ₂₂.ne', hD_ne]
    ring
  have hcoef12 : σ₁₂ * (b₁₁ * b₂₂) + (σ₂₂ / 2) * (2 * (b₁₂ * b₂₂)) = 0 := by
    rw [hb11_b22, hb12_b22]
    have hsD : Real.sqrt (covDet σ₁₁ σ₁₂ σ₂₂) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    field_simp [hσ₂₂.ne', hsD]
    ring
  have hcoef2 : (σ₂₂ / 2) * b₂₂ ^ 2 = 1 / 2 := by
    rw [hb22_sq]; field_simp [hσ₂₂.ne']
  linear_combination B (1, 0) (1, 0) * hcoef1 + B (0, 1) (1, 0) * hcoef12 +
    B (0, 1) (0, 1) * hcoef2

end CovarianceShearIntertwining
