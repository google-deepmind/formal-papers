module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polytropic Thermodynamics, Radial Field Calculus, and Compressible Euler Reduction

Foundational theory of the multi-dimensional full compressible Euler equations for a
polytropic ideal gas under radial symmetry:

1. **Polytropic ideal gas thermodynamics**: equation of state $p = (\gamma - 1)\rho e$, sound
   speed $c^2 = \gamma p / \rho$, sound-speed parametrizations of $e$ and $p$, specific total
   energy $E = e + u^2 / 2$, and specific entropy factor $c^2 \rho^{1 - \gamma}$.
2. **Multivariable Fréchet calculus for radial fields on `EuclideanSpace ℝ (Fin d)`**: radial unit
   direction $\boldsymbol{\omega}(\mathbf{x}) = \|\mathbf{x}\|^{-1}\mathbf{x}$, radial scalar
   and vector fields, exact Fréchet derivatives at $\mathbf{x} \ne 0$, coordinate partials, and
   radial divergence $\mathrm{div}_{\mathbf{x}}(u(r)\boldsymbol{\omega}) = u'(r) + \frac{d-1}{r}u$.
3. **Multi-D and radial compressible Euler residuals**: conservative multi-D residuals, exact
   radial reduction with $m = d - 1$ (both on jets and on Fréchet derivatives of radial fields),
   and equivalence of conservative and non-conservative radial Euler systems.
4. **Scale-invariant power-law ODE**: $\mu(t) = |t / t_0|^{\alpha}$, linear ODE differentiation
   and uniqueness $\dot{\mu}(t) = \frac{\alpha}{t}\mu(t)$ on $(-\infty, 0)$, and collapse
   asymptotics as $t \to 0^-$.

## Main declarations

- `PaperLib.CompressibleEuler.polytropicPressure`,
  `PaperLib.CompressibleEuler.polytropicSoundSpeedSq`,
  `PaperLib.CompressibleEuler.polytropicInternalEnergyOfSoundSpeed`,
  `PaperLib.CompressibleEuler.polytropicPressureOfSoundSpeed`,
  `PaperLib.CompressibleEuler.specificTotalEnergy`,
  `PaperLib.CompressibleEuler.specificEntropyFactor`
- `PaperLib.CompressibleEuler.radialUnitDir`,
  `PaperLib.CompressibleEuler.radialScalarField`,
  `PaperLib.CompressibleEuler.radialVectorField`,
  `PaperLib.CompressibleEuler.hasFDerivAt_radialScalarField`,
  `PaperLib.CompressibleEuler.radialScalarField_partial`,
  `PaperLib.CompressibleEuler.hasFDerivAt_radialVectorField`,
  `PaperLib.CompressibleEuler.radialVectorField_partial_entry`,
  `PaperLib.CompressibleEuler.radialVectorField_div`
- `PaperLib.CompressibleEuler.multiDSpecificTotalEnergy`,
  `PaperLib.CompressibleEuler.multiDMassResidual`,
  `PaperLib.CompressibleEuler.multiDMomentumResidual`,
  `PaperLib.CompressibleEuler.multiDEnergyResidual`,
  `PaperLib.CompressibleEuler.radialMassResidual`,
  `PaperLib.CompressibleEuler.radialMomentumResidual`,
  `PaperLib.CompressibleEuler.radialSoundSpeedResidual`,
  `PaperLib.CompressibleEuler.radialConservativeMassResidual`,
  `PaperLib.CompressibleEuler.radialConservativeMomentumResidual`,
  `PaperLib.CompressibleEuler.radialConservativeEnergyResidual`,
  `PaperLib.CompressibleEuler.IsRadialEulerSolution`,
  `PaperLib.CompressibleEuler.isRadialEulerSolution_iff_conservative`
- `PaperLib.CompressibleEuler.charDensityPowerLaw`,
  `PaperLib.CompressibleEuler.hasDerivAt_charDensityPowerLaw`,
  `PaperLib.CompressibleEuler.eq_charDensityPowerLaw_of_hasDerivAt`,
  `PaperLib.CompressibleEuler.tendsto_charDensityPowerLaw_nhdsWithin_zero_iff`,
  `PaperLib.CompressibleEuler.tendsto_charDensityPowerLaw_nhdsWithin_zero_atTop_of_neg`

## References

* Rafael Bailo, Thomas Rey, *Projective and Telescopic Projective Integration for Non-Linear
  Kinetic Mixtures*, arXiv:2106.08811 (2021) (source licensed under CC BY 4.0).
-/

namespace PaperLib.CompressibleEuler

public section

noncomputable section

/-! ### Polytropic Ideal Gas Thermodynamics -/

section PolytropicThermodynamics

/-- Polytropic ideal gas equation of state $p(\gamma, \rho, e) = (\gamma - 1) \rho e$. -/
@[expose] def polytropicPressure (γ ρ e : ℝ) : ℝ := (γ - 1) * ρ * e

theorem polytropicPressure_def (γ ρ e : ℝ) : polytropicPressure γ ρ e = (γ - 1) * ρ * e := rfl

/-- Squared local sound speed $c^2 = \gamma p / \rho$ for a polytropic gas. -/
@[expose] def polytropicSoundSpeedSq (γ ρ p : ℝ) : ℝ := γ * p / ρ

theorem polytropicSoundSpeedSq_def (γ ρ p : ℝ) : polytropicSoundSpeedSq γ ρ p = γ * p / ρ := rfl

/-- Specific internal energy $e = c^2 / (\gamma (\gamma - 1))$ parametrized by sound speed $c$. -/
@[expose] def polytropicInternalEnergyOfSoundSpeed (γ c : ℝ) : ℝ := c ^ 2 / (γ * (γ - 1))

theorem polytropicInternalEnergyOfSoundSpeed_def (γ c : ℝ) :
    polytropicInternalEnergyOfSoundSpeed γ c = c ^ 2 / (γ * (γ - 1)) := rfl

@[simp]
theorem polytropicInternalEnergyOfSoundSpeed_zero_right (γ : ℝ) :
    polytropicInternalEnergyOfSoundSpeed γ 0 = 0 := by
  simp [polytropicInternalEnergyOfSoundSpeed_def]

/-- Pressure $p = \rho c^2 / \gamma$ of a polytropic ideal gas parametrized by sound speed $c$. -/
@[expose] def polytropicPressureOfSoundSpeed (γ ρ c : ℝ) : ℝ := ρ * c ^ 2 / γ

theorem polytropicPressureOfSoundSpeed_def (γ ρ c : ℝ) :
    polytropicPressureOfSoundSpeed γ ρ c = ρ * c ^ 2 / γ := rfl

@[simp]
theorem polytropicPressureOfSoundSpeed_zero_right (γ ρ : ℝ) :
    polytropicPressureOfSoundSpeed γ ρ 0 = 0 := by
  simp [polytropicPressureOfSoundSpeed_def]

/-- Specific total energy $E = e + \frac{1}{2} u^2$ for internal energy $e$ and velocity $u$. -/
@[expose] def specificTotalEnergy (e u : ℝ) : ℝ := e + u ^ 2 / 2

theorem specificTotalEnergy_def (e u : ℝ) : specificTotalEnergy e u = e + u ^ 2 / 2 := rfl

@[simp]
theorem specificTotalEnergy_zero_right (e : ℝ) : specificTotalEnergy e 0 = e := by
  simp [specificTotalEnergy_def]

/-- Specific entropy factor $c^2 \rho^{1 - \gamma}$ for a polytropic ideal gas. -/
@[expose] def specificEntropyFactor (γ ρ c : ℝ) : ℝ := c ^ 2 * ρ ^ (1 - γ)

theorem specificEntropyFactor_def (γ ρ c : ℝ) :
    specificEntropyFactor γ ρ c = c ^ 2 * ρ ^ (1 - γ) := rfl

@[simp]
theorem specificEntropyFactor_zero_right (γ ρ : ℝ) : specificEntropyFactor γ ρ 0 = 0 := by
  simp [specificEntropyFactor_def]

/-- For $\gamma > 1$, $\rho > 0$, and $e > 0$, the polytropic ideal gas pressure is positive. -/
theorem polytropicPressure_pos {γ ρ e : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (he : 0 < e) :
    0 < polytropicPressure γ ρ e := by
  rw [polytropicPressure_def]
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  positivity

/-- For $\gamma > 0$, $\rho > 0$, and $c \ne 0$, the pressure $\rho c^2 / \gamma$ is positive. -/
theorem polytropicPressureOfSoundSpeed_pos {γ ρ c : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hc : c ≠ 0) :
    0 < polytropicPressureOfSoundSpeed γ ρ c := by
  rw [polytropicPressureOfSoundSpeed_def]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  positivity

/-- For $\rho \ne 0$, substituting $p = (\gamma - 1)\rho e$ into $\gamma p / \rho$ yields
$\gamma(\gamma - 1)e$. -/
theorem polytropicSoundSpeedSq_polytropicPressure {γ ρ e : ℝ} (hρ : ρ ≠ 0) :
    polytropicSoundSpeedSq γ ρ (polytropicPressure γ ρ e) = γ * (γ - 1) * e := by
  rw [polytropicSoundSpeedSq_def, polytropicPressure_def]; field_simp [hρ]

/-- For $\rho \ne 0$, the local sound speed $\sqrt{\gamma p / \rho}$ of a polytropic gas with
$p = (\gamma - 1)\rho e$ equals $\sqrt{\gamma(\gamma - 1)e}$. -/
theorem sqrt_polytropicSoundSpeedSq_polytropicPressure {γ ρ e : ℝ} (hρ : ρ ≠ 0) :
    Real.sqrt (polytropicSoundSpeedSq γ ρ (polytropicPressure γ ρ e)) =
      Real.sqrt (γ * (γ - 1) * e) := by
  rw [polytropicSoundSpeedSq_polytropicPressure hρ]

/-- For $\gamma \ne 0$ and $\gamma \ne 1$, evaluating `polytropicPressure` at
$e = c^2 / (\gamma(\gamma - 1))$ recovers $p = \rho c^2 / \gamma$. -/
theorem polytropicPressure_polytropicInternalEnergyOfSoundSpeed {γ ρ c : ℝ}
    (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    polytropicPressure γ ρ (polytropicInternalEnergyOfSoundSpeed γ c) =
      polytropicPressureOfSoundSpeed γ ρ c := by
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  rw [polytropicPressure_def, polytropicInternalEnergyOfSoundSpeed_def,
    polytropicPressureOfSoundSpeed_def]
  field_simp [hγ0, hγ1']

/-- For $\gamma \ne 0$ and $\rho \ne 0$, evaluating `polytropicSoundSpeedSq` at
$p = \rho c^2 / \gamma$ recovers $c^2$. -/
theorem polytropicSoundSpeedSq_polytropicPressureOfSoundSpeed {γ ρ c : ℝ}
    (hγ : γ ≠ 0) (hρ : ρ ≠ 0) :
    polytropicSoundSpeedSq γ ρ (polytropicPressureOfSoundSpeed γ ρ c) = c ^ 2 := by
  rw [polytropicSoundSpeedSq_def, polytropicPressureOfSoundSpeed_def]; field_simp [hγ, hρ]

/-- For $\gamma \ne 0$, $\rho \ne 0$, and $c \ge 0$, taking the square root of the squared sound
speed at $p = \rho c^2 / \gamma$ recovers $c$. -/
theorem sqrt_polytropicSoundSpeedSq_polytropicPressureOfSoundSpeed {γ ρ c : ℝ}
    (hγ : γ ≠ 0) (hρ : ρ ≠ 0) (hc : 0 ≤ c) :
    Real.sqrt (polytropicSoundSpeedSq γ ρ (polytropicPressureOfSoundSpeed γ ρ c)) = c := by
  rw [polytropicSoundSpeedSq_polytropicPressureOfSoundSpeed hγ hρ, Real.sqrt_sq hc]

/-- For $\rho > 0$ and $c \ne 0$, the specific entropy factor $c^2 \rho^{1 - \gamma}$ is strictly
positive. -/
theorem specificEntropyFactor_pos {γ ρ c : ℝ} (hρ : 0 < ρ) (hc : c ≠ 0) :
    0 < specificEntropyFactor γ ρ c := by
  rw [specificEntropyFactor_def]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hpow : 0 < ρ ^ (1 - γ) := Real.rpow_pos_of_pos hρ (1 - γ)
  positivity

end PolytropicThermodynamics

/-! ### Multivariable Calculus for Radial Fields on `EuclideanSpace ℝ (Fin d)` -/

section RadialFieldCalculus

/-- The radial unit direction $\boldsymbol{\omega}(\mathbf{x}) = \|\mathbf{x}\|^{-1} \mathbf{x}$
on $\mathbb{R}^d$, equal to $0$ at the origin. -/
@[expose] def radialUnitDir {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖x‖⁻¹ • x

theorem radialUnitDir_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialUnitDir x = ‖x‖⁻¹ • x := rfl

@[simp]
theorem radialUnitDir_zero {d : ℕ} :
    radialUnitDir (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [radialUnitDir_def]

/-- For $\mathbf{x} \ne 0$, the radial unit direction has Euclidean norm $1$. -/
theorem norm_radialUnitDir {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖radialUnitDir x‖ = 1 := by
  rw [radialUnitDir_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- For $\mathbf{x} \ne 0$, $\langle \boldsymbol{\omega}(\mathbf{x}),
\boldsymbol{\omega}(\mathbf{x}) \rangle = 1$. -/
theorem inner_self_radialUnitDir {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    inner ℝ (radialUnitDir x) (radialUnitDir x) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_radialUnitDir hx, one_pow]

/-- For $\mathbf{x} \ne 0$, the squared coordinates of the radial unit direction sum to $1$. -/
theorem sum_sq_radialUnitDir {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ∑ i : Fin d, (radialUnitDir x i) ^ 2 = 1 := by
  have h := inner_self_radialUnitDir hx
  rw [PiLp.inner_apply] at h
  simpa [sq, mul_comm] using h

/-- The radial scalar field $\mathbf{x} \mapsto f(\|\mathbf{x}\|)$ on $\mathbb{R}^d$. -/
@[expose] def radialScalarField {d : ℕ} (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := f ‖x‖

theorem radialScalarField_def {d : ℕ} (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialScalarField f x = f ‖x‖ := rfl

@[simp]
theorem radialScalarField_zero {d : ℕ} (f : ℝ → ℝ) :
    radialScalarField f (0 : EuclideanSpace ℝ (Fin d)) = f 0 := by
  simp [radialScalarField_def]

/-- The radial vector field $\mathbf{x} \mapsto u(\|\mathbf{x}\|)\boldsymbol{\omega}(\mathbf{x})$
on $\mathbb{R}^d$. -/
@[expose] def radialVectorField {d : ℕ} (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  u ‖x‖ • radialUnitDir x

theorem radialVectorField_def {d : ℕ} (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialVectorField u x = u ‖x‖ • radialUnitDir x := rfl

@[simp]
theorem radialVectorField_zero {d : ℕ} (u : ℝ → ℝ) :
    radialVectorField u (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [radialVectorField_def]

/-- For $\mathbf{x} \ne 0$, the Euclidean norm has Fréchet derivative
$\mathbf{v} \mapsto \langle \boldsymbol{\omega}(\mathbf{x}), \mathbf{v} \rangle$ at
$\mathbf{x}$. -/
theorem hasFDerivAt_norm_radialUnitDir {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      (innerSL ℝ (radialUnitDir x)) x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnx)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have heq : ((fun t : ℝ ↦ √t) ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, add_apply, innerSL_apply_apply, radialUnitDir_def, real_inner_smul_left,
    Real.sqrt_sq (norm_nonneg x), smul_eq_mul, two_smul]
  field_simp [hnx]; ring

/-- For $\mathbf{x} \ne 0$, if $f$ has derivative $f'$ at $\|\mathbf{x}\|$, then
`radialScalarField f` has Fréchet derivative
$\mathbf{v} \mapsto f' \langle \boldsymbol{\omega}(\mathbf{x}), \mathbf{v} \rangle$. -/
theorem hasFDerivAt_radialScalarField {d : ℕ} {f : ℝ → ℝ} {f' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hf : HasDerivAt f f' ‖x‖) :
    HasFDerivAt (radialScalarField f) (f' • innerSL ℝ (radialUnitDir x)) x :=
  hf.comp_hasFDerivAt x (hasFDerivAt_norm_radialUnitDir hx)

/-- Pointwise Fréchet derivative of a radial scalar field at $\mathbf{x} \ne 0$. -/
theorem fderiv_radialScalarField_apply {d : ℕ} {f : ℝ → ℝ} {f' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hf : HasDerivAt f f' ‖x‖)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (radialScalarField f) x v = f' * inner ℝ (radialUnitDir x) v := by
  rw [(hasFDerivAt_radialScalarField hx hf).fderiv]; simp [smul_eq_mul]

/-- The $i$-th coordinate partial derivative of a radial scalar field at $\mathbf{x} \ne 0$ equals
$f'(\|\mathbf{x}\|) \omega_i(\mathbf{x})$. -/
theorem radialScalarField_partial {d : ℕ} {f : ℝ → ℝ} {f' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hf : HasDerivAt f f' ‖x‖) (i : Fin d) :
    fderiv ℝ (radialScalarField f) x (EuclideanSpace.single i 1) = f' * radialUnitDir x i := by
  rw [fderiv_radialScalarField_apply hx hf, EuclideanSpace.inner_single_right]; simp

/-- For $\mathbf{x} \ne 0$, if $u$ has derivative $u'$ at $\|\mathbf{x}\|$, then
`radialVectorField u` has Fréchet derivative
$\mathbf{v} \mapsto ((u' - u(\|\mathbf{x}\|)/\|\mathbf{x}\|)
\langle \boldsymbol{\omega}(\mathbf{x}), \mathbf{v} \rangle) \boldsymbol{\omega}(\mathbf{x}) +
(u(\|\mathbf{x}\|)/\|\mathbf{x}\|)\mathbf{v}$ at $\mathbf{x}$. -/
theorem hasFDerivAt_radialVectorField {d : ℕ} {u : ℝ → ℝ} {u' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hu : HasDerivAt u u' ‖x‖) :
    HasFDerivAt (radialVectorField u)
      (((u' - u ‖x‖ / ‖x‖) •
        (innerSL ℝ (radialUnitDir x)).smulRight (radialUnitDir x)) +
        (u ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hcoeff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ u ‖y‖ / ‖y‖)
      (((u' * ‖x‖ - u ‖x‖ * 1) / ‖x‖ ^ 2) • innerSL ℝ (radialUnitDir x)) x :=
    hasFDerivAt_radialScalarField hx (hu.div (hasDerivAt_id ‖x‖) hnx)
  have hsmul := hcoeff.smul (hasFDerivAt_id x)
  have hfun : ((fun y : EuclideanSpace ℝ (Fin d) ↦ u ‖y‖ / ‖y‖) •
      (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) = radialVectorField u := by
    ext y i; simp [radialVectorField_def, radialUnitDir_def, div_eq_mul_inv, smul_smul]
  rw [hfun] at hsmul
  convert hsmul using 1
  ext v i
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, radialUnitDir_def, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, id_eq]
  field_simp [hnx]; ring

/-- Pointwise Fréchet derivative of a radial vector field at $\mathbf{x} \ne 0$. -/
theorem fderiv_radialVectorField_apply {d : ℕ} {u : ℝ → ℝ} {u' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hu : HasDerivAt u u' ‖x‖)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (radialVectorField u) x v =
      ((u' - u ‖x‖ / ‖x‖) * inner ℝ (radialUnitDir x) v) • radialUnitDir x +
        (u ‖x‖ / ‖x‖) • v := by
  rw [(hasFDerivAt_radialVectorField hx hu).fderiv]; simp [mul_smul]

/-- The $(i, j)$-entry of the Jacobian matrix of a radial vector field at $\mathbf{x} \ne 0$:
$\partial_{x_j}(u(r)\omega_i) = u'(r)\omega_i \omega_j + \frac{u(r)}{r}(\delta_{ij} -
\omega_i \omega_j)$. -/
theorem radialVectorField_partial_entry {d : ℕ} {u : ℝ → ℝ} {u' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hu : HasDerivAt u u' ‖x‖)
    (i j : Fin d) :
    (fderiv ℝ (radialVectorField u) x (EuclideanSpace.single j 1)).ofLp i =
      u' * (radialUnitDir x).ofLp i * (radialUnitDir x).ofLp j +
        (u ‖x‖ / ‖x‖) *
          ((if i = j then 1 else 0) - (radialUnitDir x).ofLp i * (radialUnitDir x).ofLp j) := by
  rw [fderiv_radialVectorField_apply hx hu, EuclideanSpace.inner_single_right]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    RCLike.conj_to_real, one_mul]
  ring

private theorem sum_unit_sq_add_const {d : ℕ} (ω : Fin d → ℝ)
    (hω : ∑ i : Fin d, (ω i) ^ 2 = 1) (a b : ℝ) :
    ∑ i : Fin d, (a * (ω i) ^ 2 + b) = a + (d : ℝ) * b := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hω, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- The Euclidean divergence of a radial vector field at $\mathbf{x} \ne 0$ equals
$u'(\|\mathbf{x}\|) + \frac{d - 1}{\|\mathbf{x}\|} u(\|\mathbf{x}\|)$. -/
theorem radialVectorField_div {d : ℕ} {u : ℝ → ℝ} {u' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hu : HasDerivAt u u' ‖x‖) :
    ∑ i : Fin d, (fderiv ℝ (radialVectorField u) x (EuclideanSpace.single i 1)).ofLp i =
      u' + ((d : ℝ) - 1) / ‖x‖ * u ‖x‖ := by
  have hcongr : (∑ i : Fin d,
      (fderiv ℝ (radialVectorField u) x (EuclideanSpace.single i 1)).ofLp i) =
      ∑ i : Fin d, ((u' - u ‖x‖ / ‖x‖) * (radialUnitDir x i) ^ 2 + u ‖x‖ / ‖x‖) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [radialVectorField_partial_entry hx hu i i]
    simp only [↓reduceIte]
    change _ = (u' - u ‖x‖ / ‖x‖) * ((radialUnitDir x).ofLp i) ^ 2 + u ‖x‖ / ‖x‖
    ring
  rw [hcongr, sum_unit_sq_add_const _ (sum_sq_radialUnitDir hx)]
  ring

end RadialFieldCalculus

/-! ### Multi-Dimensional and Radial Compressible Euler Conservation Residuals -/

section CompressibleEulerResiduals

/-- Multi-dimensional specific total energy $E = e + \frac{1}{2}\sum_{i=1}^d u_i^2$. -/
@[expose] def multiDSpecificTotalEnergy {d : ℕ} (e : ℝ) (u : Fin d → ℝ) : ℝ :=
  e + (∑ i : Fin d, (u i) ^ 2) / 2

theorem multiDSpecificTotalEnergy_def {d : ℕ} (e : ℝ) (u : Fin d → ℝ) :
    multiDSpecificTotalEnergy e u = e + (∑ i : Fin d, (u i) ^ 2) / 2 := rfl

/-- Multi-dimensional mass conservation residual
$\rho_t + \sum_{i=1}^d (u_i \partial_{x_i}\rho + \rho \partial_{x_i} u_i)$. -/
@[expose] def multiDMassResidual {d : ℕ} (ρ ρt : ℝ) (u gradRho : Fin d → ℝ)
    (du : Fin d → Fin d → ℝ) : ℝ :=
  ρt + ∑ i : Fin d, (u i * gradRho i + ρ * du i i)

theorem multiDMassResidual_def {d : ℕ} (ρ ρt : ℝ) (u gradRho : Fin d → ℝ)
    (du : Fin d → Fin d → ℝ) :
    multiDMassResidual ρ ρt u gradRho du = ρt + ∑ i : Fin d, (u i * gradRho i + ρ * du i i) := rfl

/-- The $i$-th component of the multi-dimensional momentum conservation residual
$(\rho u_i)_t + \sum_{j=1}^d \partial_{x_j}(\rho u_i u_j) + \partial_{x_i} p$. -/
@[expose] def multiDMomentumResidual {d : ℕ} (ρ ρt : ℝ) (u ut gradRho gradP : Fin d → ℝ)
    (du : Fin d → Fin d → ℝ) (i : Fin d) : ℝ :=
  (ρt * u i + ρ * ut i) +
    (∑ j : Fin d, (gradRho j * u i * u j + ρ * du i j * u j + ρ * u i * du j j)) +
    gradP i

theorem multiDMomentumResidual_def {d : ℕ} (ρ ρt : ℝ) (u ut gradRho gradP : Fin d → ℝ)
    (du : Fin d → Fin d → ℝ) (i : Fin d) :
    multiDMomentumResidual ρ ρt u ut gradRho gradP du i =
      (ρt * u i + ρ * ut i) +
        (∑ j : Fin d, (gradRho j * u i * u j + ρ * du i j * u j + ρ * u i * du j j)) +
        gradP i := rfl

/-- Multi-dimensional total energy conservation residual
$(\rho E)_t + \sum_{i=1}^d \partial_{x_i}((\rho E + p) u_i)$. -/
@[expose] def multiDEnergyResidual {d : ℕ} (ρ E p ρt Et : ℝ)
    (u gradRho gradE gradP : Fin d → ℝ) (du : Fin d → Fin d → ℝ) : ℝ :=
  (ρt * E + ρ * Et) +
    ∑ i : Fin d, ((gradRho i * E + ρ * gradE i + gradP i) * u i + (ρ * E + p) * du i i)

theorem multiDEnergyResidual_def {d : ℕ} (ρ E p ρt Et : ℝ)
    (u gradRho gradE gradP : Fin d → ℝ) (du : Fin d → Fin d → ℝ) :
    multiDEnergyResidual ρ E p ρt Et u gradRho gradE gradP du =
      (ρt * E + ρ * Et) +
        ∑ i : Fin d, ((gradRho i * E + ρ * gradE i + gradP i) * u i + (ρ * E + p) * du i i) := rfl

/-- Non-conservative radial mass residual $\rho_t + u \rho_r + \rho (u_r + \frac{m}{r} u)$. -/
@[expose] def radialMassResidual (m r ρ u ρt ρr ur : ℝ) : ℝ :=
  ρt + u * ρr + ρ * (ur + m / r * u)

theorem radialMassResidual_def (m r ρ u ρt ρr ur : ℝ) :
    radialMassResidual m r ρ u ρt ρr ur = ρt + u * ρr + ρ * (ur + m / r * u) := rfl

/-- Non-conservative radial momentum residual
$u_t + u u_r + \frac{\rho_r c^2 + 2 \rho c c_r}{\gamma \rho}$. -/
@[expose] def radialMomentumResidual (γ ρ u c ut ur ρr cr : ℝ) : ℝ :=
  ut + u * ur + (ρr * c ^ 2 + 2 * ρ * c * cr) / (γ * ρ)

theorem radialMomentumResidual_def (γ ρ u c ut ur ρr cr : ℝ) :
    radialMomentumResidual γ ρ u c ut ur ρr cr =
      ut + u * ur + (ρr * c ^ 2 + 2 * ρ * c * cr) / (γ * ρ) := rfl

/-- Non-conservative radial sound-speed residual
$c_t + u c_r + \frac{\gamma - 1}{2} c (u_r + \frac{m}{r} u)$. -/
@[expose] def radialSoundSpeedResidual (m γ r u c ct cr ur : ℝ) : ℝ :=
  ct + u * cr + ((γ - 1) / 2) * c * (ur + m / r * u)

theorem radialSoundSpeedResidual_def (m γ r u c ct cr ur : ℝ) :
    radialSoundSpeedResidual m γ r u c ct cr ur =
      ct + u * cr + ((γ - 1) / 2) * c * (ur + m / r * u) := rfl

/-- Radial conservation-form mass residual $\rho_t + (\rho u)_r + \frac{m}{r} \rho u$. -/
@[expose] def radialConservativeMassResidual (m r ρ u ρt ρr ur : ℝ) : ℝ :=
  ρt + (ρr * u + ρ * ur) + m / r * (ρ * u)

theorem radialConservativeMassResidual_def (m r ρ u ρt ρr ur : ℝ) :
    radialConservativeMassResidual m r ρ u ρt ρr ur =
      ρt + (ρr * u + ρ * ur) + m / r * (ρ * u) := rfl

/-- Radial conservation-form momentum residual
$(\rho u)_t + (\rho u^2)_r + \frac{m}{r} \rho u^2 + p_r$. -/
@[expose] def radialConservativeMomentumResidual (m r ρ u ρt ρr ut ur pr : ℝ) : ℝ :=
  (ρt * u + ρ * ut) + (ρr * u ^ 2 + 2 * ρ * u * ur) + m / r * (ρ * u ^ 2) + pr

theorem radialConservativeMomentumResidual_def (m r ρ u ρt ρr ut ur pr : ℝ) :
    radialConservativeMomentumResidual m r ρ u ρt ρr ut ur pr =
      (ρt * u + ρ * ut) + (ρr * u ^ 2 + 2 * ρ * u * ur) + m / r * (ρ * u ^ 2) + pr := rfl

/-- Radial conservation-form total energy residual
$(\rho E)_t + ((\rho E + p) u)_r + \frac{m}{r} (\rho E + p) u$. -/
@[expose] def radialConservativeEnergyResidual (m r ρ u E p ρt ρr Et Er pr ur : ℝ) : ℝ :=
  (ρt * E + ρ * Et) + ((ρr * E + ρ * Er + pr) * u + (ρ * E + p) * ur) +
    m / r * ((ρ * E + p) * u)

theorem radialConservativeEnergyResidual_def (m r ρ u E p ρt ρr Et Er pr ur : ℝ) :
    radialConservativeEnergyResidual m r ρ u E p ρt ρr Et Er pr ur =
      (ρt * E + ρ * Et) + ((ρr * E + ρ * Er + pr) * u + (ρ * E + p) * ur) +
        m / r * ((ρ * E + p) * u) := rfl

/-- Predicate asserting that the state and first partial derivatives satisfy the non-conservative
radial compressible Euler system with geometric parameter $m$ and adiabatic index $\gamma$. -/
@[expose] def IsRadialEulerSolution (m γ r ρ u c ρt ρr ut ur ct cr : ℝ) : Prop :=
  radialMassResidual m r ρ u ρt ρr ur = 0 ∧
    radialMomentumResidual γ ρ u c ut ur ρr cr = 0 ∧
    radialSoundSpeedResidual m γ r u c ct cr ur = 0

@[grind =]
theorem isRadialEulerSolution_iff {m γ r ρ u c ρt ρr ut ur ct cr : ℝ} :
    IsRadialEulerSolution m γ r ρ u c ρt ρr ut ur ct cr ↔
      radialMassResidual m r ρ u ρt ρr ur = 0 ∧
        radialMomentumResidual γ ρ u c ut ur ρr cr = 0 ∧
        radialSoundSpeedResidual m γ r u c ct cr ur = 0 := Iff.rfl

/-- Positive non-vacuity witness for `IsRadialEulerSolution` on $\mathbb{R}$ with unit state
$(\rho, u, c) = (1, 1, 1)$ and non-zero time derivatives. -/
theorem exists_isRadialEulerSolution :
    ∃ m γ r ρt ρr ut ur ct cr : ℝ,
      IsRadialEulerSolution m γ r 1 1 1 ρt ρr ut ur ct cr := by
  refine ⟨2, 2, 1, -2, 0, 0, 0, -1, 0, ?_⟩
  rw [isRadialEulerSolution_iff, radialMassResidual_def, radialMomentumResidual_def,
    radialSoundSpeedResidual_def]
  norm_num

/-- Negative non-tautology witness for `IsRadialEulerSolution` on $\mathbb{R}$. -/
theorem exists_not_isRadialEulerSolution :
    ∃ m γ r ρ u c ρt ρr ut ur ct cr : ℝ,
      ¬ IsRadialEulerSolution m γ r ρ u c ρt ρr ut ur ct cr := by
  refine ⟨2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, ?_⟩
  rw [isRadialEulerSolution_iff, radialMassResidual_def]; norm_num

/-- Every constant quiescent state ($u = 0$ and vanishing first partials) satisfies the radial
compressible Euler system. -/
theorem isRadialEulerSolution_quiescent (m γ r ρ c : ℝ) :
    IsRadialEulerSolution m γ r ρ 0 c 0 0 0 0 0 0 := by
  rw [isRadialEulerSolution_iff, radialMassResidual_def, radialMomentumResidual_def,
    radialSoundSpeedResidual_def]
  simp

/-- For a radial velocity $\mathbf{u} = u_{\mathrm{rad}}\boldsymbol{\omega}$ with
$\sum_i \omega_i^2 = 1$, `multiDSpecificTotalEnergy` equals `specificTotalEnergy`. -/
theorem multiDSpecificTotalEnergy_radial {d : ℕ} (e uRad : ℝ) (ω : Fin d → ℝ)
    (hω : ∑ i : Fin d, (ω i) ^ 2 = 1) :
    multiDSpecificTotalEnergy e (fun i ↦ uRad * ω i) = specificTotalEnergy e uRad := by
  rw [multiDSpecificTotalEnergy_def, specificTotalEnergy_def]
  have hsum : (∑ i : Fin d, (uRad * ω i) ^ 2) = uRad ^ 2 * ∑ i : Fin d, (ω i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, hω, mul_one]

/-- Radial reduction of the multi-dimensional mass conservation residual along a unit vector
$\boldsymbol{\omega}$ ($\sum_i \omega_i^2 = 1$), yielding `radialMassResidual` with $m = d - 1$.
-/
theorem multiDMassResidual_radial_eq_radialMassResidual {d : ℕ} (r ρ u ρt ρr ur : ℝ)
    (ω : Fin d → ℝ) (hω : ∑ i : Fin d, (ω i) ^ 2 = 1) :
    multiDMassResidual ρ ρt (fun i ↦ u * ω i) (fun i ↦ ρr * ω i)
      (fun i j ↦ ur * ω i * ω j + (u / r) * ((if i = j then 1 else 0) - ω i * ω j)) =
      radialMassResidual ((d : ℝ) - 1) r ρ u ρt ρr ur := by
  rw [multiDMassResidual_def, radialMassResidual_def]
  have hcongr : (∑ i : Fin d, (u * ω i * (ρr * ω i) +
      ρ * (ur * ω i * ω i + u / r * ((if i = i then (1 : ℝ) else 0) - ω i * ω i)))) =
      ∑ i : Fin d, ((u * ρr + ρ * ur - ρ * (u / r)) * (ω i) ^ 2 + ρ * (u / r)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [↓reduceIte]; ring
  rw [hcongr, sum_unit_sq_add_const ω hω]; ring

/-- Radial reduction of the $i$-th component of the multi-dimensional momentum conservation
residual along a unit vector $\boldsymbol{\omega}$ ($\sum_j \omega_j^2 = 1$), yielding $\omega_i$
times `radialConservativeMomentumResidual` with $m = d - 1$. -/
theorem multiDMomentumResidual_radial_eq_radialConservativeMomentumResidual
    {d : ℕ} (r ρ u ρt ρr ut ur pr : ℝ) (ω : Fin d → ℝ)
    (hω : ∑ j : Fin d, (ω j) ^ 2 = 1) (i : Fin d) :
    multiDMomentumResidual ρ ρt (fun j ↦ u * ω j) (fun j ↦ ut * ω j)
      (fun j ↦ ρr * ω j) (fun j ↦ pr * ω j)
      (fun k j ↦ ur * ω k * ω j + (u / r) * ((if k = j then 1 else 0) - ω k * ω j)) i =
      ω i * radialConservativeMomentumResidual ((d : ℝ) - 1) r ρ u ρt ρr ut ur pr := by
  rw [multiDMomentumResidual_def, radialConservativeMomentumResidual_def]
  have hcongr : (∑ j : Fin d,
      (ρr * ω j * (u * ω i) * (u * ω j) +
        ρ * (ur * ω i * ω j + u / r * ((if i = j then (1 : ℝ) else 0) - ω i * ω j)) *
          (u * ω j) +
        ρ * (u * ω i) *
          (ur * ω j * ω j + u / r * ((if j = j then (1 : ℝ) else 0) - ω j * ω j)))) =
      ∑ j : Fin d,
        ((ω i * (ρr * u ^ 2 + 2 * ρ * u * ur - 2 * ρ * u * (u / r)) * (ω j) ^ 2 +
          ω i * (ρ * u * (u / r))) +
          ω i * (ρ * u * (u / r)) * (if i = j then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [↓reduceIte]; split_ifs with hij
    · subst hij; ring
    · ring
  have hite : (∑ j : Fin d, (if i = j then (1 : ℝ) else 0)) = 1 := by simp
  rw [hcongr, Finset.sum_add_distrib, sum_unit_sq_add_const ω hω, ← Finset.mul_sum, hite]
  ring

/-- Radial reduction of the multi-dimensional total energy conservation residual along a unit
vector $\boldsymbol{\omega}$ ($\sum_i \omega_i^2 = 1$), yielding
`radialConservativeEnergyResidual` with $m = d - 1$. -/
theorem multiDEnergyResidual_radial_eq_radialConservativeEnergyResidual
    {d : ℕ} (r ρ u E p ρt ρr Et Er pr ur : ℝ) (ω : Fin d → ℝ)
    (hω : ∑ i : Fin d, (ω i) ^ 2 = 1) :
    multiDEnergyResidual ρ E p ρt Et (fun i ↦ u * ω i) (fun i ↦ ρr * ω i)
      (fun i ↦ Er * ω i) (fun i ↦ pr * ω i)
      (fun i j ↦ ur * ω i * ω j + (u / r) * ((if i = j then 1 else 0) - ω i * ω j)) =
      radialConservativeEnergyResidual ((d : ℝ) - 1) r ρ u E p ρt ρr Et Er pr ur := by
  rw [multiDEnergyResidual_def, radialConservativeEnergyResidual_def]
  have hcongr : (∑ i : Fin d,
      ((ρr * ω i * E + ρ * (Er * ω i) + pr * ω i) * (u * ω i) +
        (ρ * E + p) *
          (ur * ω i * ω i + u / r * ((if i = i then (1 : ℝ) else 0) - ω i * ω i)))) =
      ∑ i : Fin d,
        (((ρr * E + ρ * Er + pr) * u + (ρ * E + p) * ur - (ρ * E + p) * (u / r)) * (ω i) ^ 2 +
          (ρ * E + p) * (u / r)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [↓reduceIte]; ring
  rw [hcongr, sum_unit_sq_add_const ω hω]; ring

/-- Evaluating `multiDMassResidual` on the Fréchet partial derivatives of radial density and
velocity fields at $\mathbf{x} \ne 0$ yields `radialMassResidual` at $r = \|\mathbf{x}\|$ with
$m = d - 1$. -/
theorem multiDMassResidual_fderiv_radial_eq {d : ℕ} {ρ u : ℝ → ℝ} {ρt ρr ur : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (hρ : HasDerivAt ρ ρr ‖x‖) (hu : HasDerivAt u ur ‖x‖) :
    multiDMassResidual (ρ ‖x‖) ρt (fun i ↦ (radialVectorField u x).ofLp i)
      (fun i ↦ fderiv ℝ (radialScalarField ρ) x (EuclideanSpace.single i 1))
      (fun i j ↦ (fderiv ℝ (radialVectorField u) x (EuclideanSpace.single j 1)).ofLp i) =
      radialMassResidual ((d : ℝ) - 1) ‖x‖ (ρ ‖x‖) (u ‖x‖) ρt ρr ur := by
  simp only [radialVectorField_def, PiLp.smul_apply, smul_eq_mul,
    radialScalarField_partial hx hρ, radialVectorField_partial_entry hx hu]
  exact multiDMassResidual_radial_eq_radialMassResidual ‖x‖ (ρ ‖x‖) (u ‖x‖) ρt ρr ur
    (fun i ↦ (radialUnitDir x).ofLp i) (sum_sq_radialUnitDir hx)

/-- Evaluating `multiDMomentumResidual` on the Fréchet partial derivatives of radial density,
velocity, and pressure fields at $\mathbf{x} \ne 0$ yields $\omega_i(\mathbf{x})$ times
`radialConservativeMomentumResidual` with $m = d - 1$. -/
theorem multiDMomentumResidual_fderiv_radial_eq {d : ℕ} {ρ u p : ℝ → ℝ} {ρt ρr ut ur pr : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (hρ : HasDerivAt ρ ρr ‖x‖) (hu : HasDerivAt u ur ‖x‖) (hp : HasDerivAt p pr ‖x‖)
    (i : Fin d) :
    multiDMomentumResidual (ρ ‖x‖) ρt (fun j ↦ (radialVectorField u x).ofLp j)
      (fun j ↦ ut * (radialUnitDir x).ofLp j)
      (fun j ↦ fderiv ℝ (radialScalarField ρ) x (EuclideanSpace.single j 1))
      (fun j ↦ fderiv ℝ (radialScalarField p) x (EuclideanSpace.single j 1))
      (fun k j ↦ (fderiv ℝ (radialVectorField u) x (EuclideanSpace.single j 1)).ofLp k) i =
      (radialUnitDir x).ofLp i *
        radialConservativeMomentumResidual ((d : ℝ) - 1) ‖x‖ (ρ ‖x‖) (u ‖x‖) ρt ρr ut ur pr := by
  simp only [radialVectorField_def, PiLp.smul_apply, smul_eq_mul,
    radialScalarField_partial hx hρ, radialScalarField_partial hx hp,
    radialVectorField_partial_entry hx hu]
  exact multiDMomentumResidual_radial_eq_radialConservativeMomentumResidual ‖x‖ (ρ ‖x‖) (u ‖x‖)
    ρt ρr ut ur pr (fun j ↦ (radialUnitDir x).ofLp j) (sum_sq_radialUnitDir hx) i

/-- Evaluating `multiDEnergyResidual` on the Fréchet partial derivatives of radial density,
energy, pressure, and velocity fields at $\mathbf{x} \ne 0$ yields
`radialConservativeEnergyResidual` at $r = \|\mathbf{x}\|$ with $m = d - 1$. -/
theorem multiDEnergyResidual_fderiv_radial_eq {d : ℕ} {ρ E p u : ℝ → ℝ}
    {ρt ρr Et Er pr ur : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (hρ : HasDerivAt ρ ρr ‖x‖) (hE : HasDerivAt E Er ‖x‖)
    (hp : HasDerivAt p pr ‖x‖) (hu : HasDerivAt u ur ‖x‖) :
    multiDEnergyResidual (ρ ‖x‖) (E ‖x‖) (p ‖x‖) ρt Et (fun i ↦ (radialVectorField u x).ofLp i)
      (fun i ↦ fderiv ℝ (radialScalarField ρ) x (EuclideanSpace.single i 1))
      (fun i ↦ fderiv ℝ (radialScalarField E) x (EuclideanSpace.single i 1))
      (fun i ↦ fderiv ℝ (radialScalarField p) x (EuclideanSpace.single i 1))
      (fun i j ↦ (fderiv ℝ (radialVectorField u) x (EuclideanSpace.single j 1)).ofLp i) =
      radialConservativeEnergyResidual ((d : ℝ) - 1) ‖x‖ (ρ ‖x‖) (u ‖x‖) (E ‖x‖) (p ‖x‖)
        ρt ρr Et Er pr ur := by
  simp only [radialVectorField_def, PiLp.smul_apply, smul_eq_mul,
    radialScalarField_partial hx hρ, radialScalarField_partial hx hE,
    radialScalarField_partial hx hp, radialVectorField_partial_entry hx hu]
  exact multiDEnergyResidual_radial_eq_radialConservativeEnergyResidual ‖x‖ (ρ ‖x‖) (u ‖x‖)
    (E ‖x‖) (p ‖x‖) ρt ρr Et Er pr ur (fun i ↦ (radialUnitDir x).ofLp i) (sum_sq_radialUnitDir hx)

/-- The radial conservation-form mass residual coincides with `radialMassResidual`. -/
theorem radialConservativeMassResidual_eq_radialMassResidual (m r ρ u ρt ρr ur : ℝ) :
    radialConservativeMassResidual m r ρ u ρt ρr ur =
      radialMassResidual m r ρ u ρt ρr ur := by
  rw [radialConservativeMassResidual_def, radialMassResidual_def]; ring

/-- For $\gamma \ne 0$ and $\rho \ne 0$, with $p_r = (\rho_r c^2 + 2 \rho c c_r) / \gamma$, the
radial conservation-form momentum residual decomposes as
$u \cdot (\text{mass residual}) + \rho \cdot (\text{momentum residual})$. -/
theorem radialConservativeMomentumResidual_eq_linear_comb
    {m γ r ρ u c ρt ρr ut ur cr : ℝ} (hγ : γ ≠ 0) (hρ : ρ ≠ 0) :
    radialConservativeMomentumResidual m r ρ u ρt ρr ut ur
      ((ρr * c ^ 2 + 2 * ρ * c * cr) / γ) =
      u * radialMassResidual m r ρ u ρt ρr ur +
        ρ * radialMomentumResidual γ ρ u c ut ur ρr cr := by
  rw [radialConservativeMomentumResidual_def, radialMassResidual_def, radialMomentumResidual_def]
  field_simp [hγ, hρ]; ring

/-- For $\gamma \ne 0$, $\gamma \ne 1$, and $\rho \ne 0$, the radial conservation-form energy
residual decomposes as a linear combination of the mass, momentum, and sound-speed residuals. -/
theorem radialConservativeEnergyResidual_eq_linear_comb
    {m γ r ρ u c ρt ρr ut ur ct cr : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (hρ : ρ ≠ 0) :
    radialConservativeEnergyResidual m r ρ u
      (specificTotalEnergy (polytropicInternalEnergyOfSoundSpeed γ c) u)
      (polytropicPressureOfSoundSpeed γ ρ c) ρt ρr
      (2 * c * ct / (γ * (γ - 1)) + u * ut)
      (2 * c * cr / (γ * (γ - 1)) + u * ur)
      ((ρr * c ^ 2 + 2 * ρ * c * cr) / γ) ur =
      specificTotalEnergy (polytropicInternalEnergyOfSoundSpeed γ c) u *
        radialMassResidual m r ρ u ρt ρr ur +
      ρ * u * radialMomentumResidual γ ρ u c ut ur ρr cr +
      (2 * ρ * c / (γ * (γ - 1))) * radialSoundSpeedResidual m γ r u c ct cr ur := by
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  rw [radialConservativeEnergyResidual_def, specificTotalEnergy_def,
    polytropicInternalEnergyOfSoundSpeed_def, polytropicPressureOfSoundSpeed_def,
    radialMassResidual_def, radialMomentumResidual_def, radialSoundSpeedResidual_def]
  field_simp [hγ0, hγ1', hρ]; ring

/-- For $\gamma \ne 0$, $\gamma \ne 1$, $\rho \ne 0$, and $c \ne 0$, `IsRadialEulerSolution` is
equivalent to vanishing of the radial conservation-form mass, momentum, and energy residuals. -/
theorem isRadialEulerSolution_iff_conservative
    {m γ r ρ u c ρt ρr ut ur ct cr : ℝ}
    (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (hρ : ρ ≠ 0) (hc : c ≠ 0) :
    IsRadialEulerSolution m γ r ρ u c ρt ρr ut ur ct cr ↔
      radialConservativeMassResidual m r ρ u ρt ρr ur = 0 ∧
        radialConservativeMomentumResidual m r ρ u ρt ρr ut ur
          ((ρr * c ^ 2 + 2 * ρ * c * cr) / γ) = 0 ∧
        radialConservativeEnergyResidual m r ρ u
          (specificTotalEnergy (polytropicInternalEnergyOfSoundSpeed γ c) u)
          (polytropicPressureOfSoundSpeed γ ρ c) ρt ρr
          (2 * c * ct / (γ * (γ - 1)) + u * ut)
          (2 * c * cr / (γ * (γ - 1)) + u * ur)
          ((ρr * c ^ 2 + 2 * ρ * c * cr) / γ) ur = 0 := by
  rw [isRadialEulerSolution_iff, radialConservativeMassResidual_eq_radialMassResidual,
    radialConservativeMomentumResidual_eq_linear_comb hγ0 hρ,
    radialConservativeEnergyResidual_eq_linear_comb hγ0 hγ1 hρ]
  have hcoeff : 2 * ρ * c / (γ * (γ - 1)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hρ) hc)
      (mul_ne_zero hγ0 (sub_ne_zero.mpr hγ1))
  constructor
  · rintro ⟨hmass, hmom, hener⟩
    exact ⟨hmass, by rw [hmass, hmom]; ring, by rw [hmass, hmom, hener]; ring⟩
  · rintro ⟨hmass, hmom, hener⟩
    rw [hmass, mul_zero, zero_add] at hmom hener
    have hmom' := (mul_eq_zero.mp hmom).resolve_left hρ
    rw [hmom', mul_zero, zero_add] at hener
    exact ⟨hmass, hmom', (mul_eq_zero.mp hener).resolve_left hcoeff⟩

end CompressibleEulerResiduals

/-! ### Scale-Invariant Power-Law ODE and Collapse Asymptotics -/

section CharacteristicDensityPowerLaw

/-- Scale-invariant power-law function $\mu(t) = |t / t_0|^{\alpha}$, normalized to $1$ at
$t = t_0$. -/
@[expose] def charDensityPowerLaw (t₀ α t : ℝ) : ℝ := |t / t₀| ^ α

theorem charDensityPowerLaw_def (t₀ α t : ℝ) :
    charDensityPowerLaw t₀ α t = |t / t₀| ^ α := rfl

/-- For $t_0 \ne 0$, the normalized power-law function satisfies $\mu(t_0) = 1$. -/
theorem charDensityPowerLaw_self {t₀ α : ℝ} (ht₀ : t₀ ≠ 0) :
    charDensityPowerLaw t₀ α t₀ = 1 := by
  rw [charDensityPowerLaw_def, div_self ht₀, abs_one, Real.one_rpow]

/-- For $t_0 \ne 0$ and $t \ne 0$, `charDensityPowerLaw t₀ α t` is strictly positive. -/
theorem charDensityPowerLaw_pos {t₀ α t : ℝ} (ht₀ : t₀ ≠ 0) (ht : t ≠ 0) :
    0 < charDensityPowerLaw t₀ α t := by
  rw [charDensityPowerLaw_def]
  exact Real.rpow_pos_of_pos (abs_pos.mpr (div_ne_zero ht ht₀)) α

/-- For $t_0 < 0$ and $t < 0$, $\log(|t / t_0|^{\alpha}) = \alpha \log(t / t_0)$. -/
theorem log_charDensityPowerLaw {t₀ α t : ℝ} (ht₀ : t₀ < 0) (ht : t < 0) :
    Real.log (charDensityPowerLaw t₀ α t) = α * Real.log (t / t₀) := by
  rw [charDensityPowerLaw_def]
  have hpos : 0 < t / t₀ := div_pos_of_neg_of_neg ht ht₀
  rw [abs_of_pos hpos, Real.log_rpow hpos]

/-- For $t_0 < 0$ and $t < 0$, $\frac{d}{dt} \log \mu(t) = \frac{\alpha}{t}$. -/
theorem hasDerivAt_log_charDensityPowerLaw {t₀ α t : ℝ} (ht₀ : t₀ < 0) (ht : t < 0) :
    HasDerivAt (fun s ↦ Real.log (charDensityPowerLaw t₀ α s)) (α / t) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / t₀) (1 / t₀) t := (hasDerivAt_id t).div_const t₀
  have hmul := (hdiv.log (div_ne_zero ht.ne ht₀.ne)).const_mul α
  have hval : α * ((1 / t₀) / (t / t₀)) = α / t := by field_simp [ht₀.ne, ht.ne]
  rw [hval] at hmul
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds ht] with s hs
  exact log_charDensityPowerLaw ht₀ hs

/-- For $t_0 < 0$ and $t < 0$, `charDensityPowerLaw t₀ α` satisfies the linear ODE
$\dot{\mu}(t) = \frac{\alpha}{t} \mu(t)$. -/
theorem hasDerivAt_charDensityPowerLaw {t₀ α t : ℝ} (ht₀ : t₀ < 0) (ht : t < 0) :
    HasDerivAt (charDensityPowerLaw t₀ α) (α / t * charDensityPowerLaw t₀ α t) t := by
  have hlog := (hasDerivAt_log_charDensityPowerLaw (α := α) ht₀ ht).exp
  rw [Real.exp_log (charDensityPowerLaw_pos ht₀.ne ht.ne), mul_comm] at hlog
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds ht] with s hs
  exact (Real.exp_log (charDensityPowerLaw_pos ht₀.ne hs.ne)).symm

/-- Uniqueness for the singular linear ODE on $(-\infty, 0)$: any $\mu$ with $\mu(t_0) = 1$
($t_0 < 0$) and $\dot{\mu}(s) = \frac{\alpha}{s}\mu(s)$ for all $s < 0$ coincides with
`charDensityPowerLaw t₀ α` on $(-\infty, 0)$. -/
theorem eq_charDensityPowerLaw_of_hasDerivAt {t₀ α t : ℝ} {μ : ℝ → ℝ}
    (ht₀ : t₀ < 0) (ht : t ∈ Set.Iio 0) (hμ₀ : μ t₀ = 1)
    (hμ : ∀ s ∈ Set.Iio 0, HasDerivAt μ (α / s * μ s) s) :
    μ t = charDensityPowerLaw t₀ α t := by
  have hquot : ∀ s ∈ Set.Iio (0 : ℝ),
      HasDerivAt (fun τ ↦ μ τ / charDensityPowerLaw t₀ α τ) 0 s := by
    intro s (hs : s < 0)
    have hpos : 0 < charDensityPowerLaw t₀ α s := charDensityPowerLaw_pos ht₀.ne hs.ne
    have hdiv := (hμ s hs).div (hasDerivAt_charDensityPowerLaw (α := α) ht₀ hs) hpos.ne'
    have hval : (α / s * μ s * charDensityPowerLaw t₀ α s -
        μ s * (α / s * charDensityPowerLaw t₀ α s)) /
        charDensityPowerLaw t₀ α s ^ 2 = 0 := by ring
    rwa [hval] at hdiv
  have hconst : μ t / charDensityPowerLaw t₀ α t = μ t₀ / charDensityPowerLaw t₀ α t₀ :=
    Convex.is_const_of_fderivWithin_eq_zero (convex_Iio 0)
      (fun s hs ↦ (hquot s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [fderivWithin_eq_fderiv (isOpen_Iio.uniqueDiffWithinAt hs)
          (hquot s hs).differentiableAt, (hquot s hs).hasFDerivAt.fderiv]
        ext; simp)
      ht ht₀
  rw [hμ₀, charDensityPowerLaw_self ht₀.ne, div_one] at hconst
  exact (div_eq_one_iff_eq (charDensityPowerLaw_pos ht₀.ne (Set.mem_Iio.mp ht).ne).ne').mp hconst

private theorem charDensityPowerLaw_eventuallyEq_mul_rpow {t₀ α : ℝ} (ht₀ : t₀ < 0) :
    Filter.EventuallyEq (nhdsWithin 0 (Set.Iio 0))
      (charDensityPowerLaw t₀ α)
      (fun t ↦ ((-t₀)⁻¹ ^ α) * (-t) ^ α) := by
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  rw [charDensityPowerLaw_def]
  have hdiv : |t / t₀| = (-t₀)⁻¹ * (-t) := by rw [abs_of_pos (div_pos_of_neg_of_neg ht ht₀)]; ring
  rw [hdiv, Real.mul_rpow (inv_nonneg.mpr (neg_pos.mpr ht₀).le) (neg_nonneg.mpr ht.le)]

private theorem tendsto_neg_nhdsWithin_Iio_zero :
    Filter.Tendsto (fun t : ℝ ↦ -t) (nhdsWithin 0 (Set.Iio 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨by simpa using (tendsto_neg (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  exact neg_pos.mpr ht

/-- For $t_0 < 0$ and negative exponent $\alpha < 0$, `charDensityPowerLaw t₀ α` diverges to
$+\infty$ as $t \to 0^-$. -/
theorem tendsto_charDensityPowerLaw_nhdsWithin_zero_atTop_of_neg
    {t₀ α : ℝ} (ht₀ : t₀ < 0) (hα : α < 0) :
    Filter.Tendsto (charDensityPowerLaw t₀ α)
      (nhdsWithin 0 (Set.Iio 0)) Filter.atTop := by
  rw [Filter.tendsto_congr' (charDensityPowerLaw_eventuallyEq_mul_rpow ht₀)]
  exact Filter.Tendsto.const_mul_atTop
    (Real.rpow_pos_of_pos (inv_pos.mpr (neg_pos.mpr ht₀)) α)
    ((tendsto_rpow_neg_nhdsGT_zero hα).comp tendsto_neg_nhdsWithin_Iio_zero)

/-- For $t_0 < 0$, `charDensityPowerLaw t₀ α` converges to $0$ as $t \to 0^-$ if and only if
the exponent $\alpha$ is strictly positive. -/
theorem tendsto_charDensityPowerLaw_nhdsWithin_zero_iff
    {t₀ α : ℝ} (ht₀ : t₀ < 0) :
    Filter.Tendsto (charDensityPowerLaw t₀ α) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) ↔
      0 < α := by
  constructor
  · intro hlim
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact not_tendsto_nhds_of_tendsto_atTop
        (tendsto_charDensityPowerLaw_nhdsWithin_zero_atTop_of_neg ht₀ hlt) 0 hlim
    · have hconst : Filter.Tendsto (charDensityPowerLaw t₀ α)
          (nhdsWithin 0 (Set.Iio 0)) (nhds 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        rw [charDensityPowerLaw_def, heq, Real.rpow_zero]
      have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim hconst
      norm_num at h01
  · intro hpos
    rw [Filter.tendsto_congr' (charDensityPowerLaw_eventuallyEq_mul_rpow ht₀)]
    have hneg : Filter.Tendsto (fun t : ℝ ↦ -t) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
      simpa using (tendsto_neg (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hc : Filter.Tendsto (fun t : ℝ ↦ (-t) ^ α)
        (nhdsWithin 0 (Set.Iio 0)) (nhds ((0 : ℝ) ^ α)) :=
      (Real.continuous_rpow_const hpos.le).continuousAt.tendsto.comp hneg
    rw [Real.zero_rpow hpos.ne'] at hc
    simpa using hc.const_mul ((-t₀)⁻¹ ^ α)

end CharacteristicDensityPowerLaw

end

end

end PaperLib.CompressibleEuler
