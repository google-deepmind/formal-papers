module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Cahn--Hilliard Stationary Soliton and Sharp-Interface Concentration

This module formalizes the one-dimensional stationary Cahn--Hilliard soliton profile, equipartition
of gradient and potential energy, the $\mathrm{sech}^4$ regularized Dirac-delta kernel, and the
sharp-interface concentration limit of the tubular Ginzburg--Landau energy functional over a finite
measure space.

## Main declarations

* `CahnHilliard.doubleWellPotential`: the quartic double-well potential
  $\Psi(\varphi) = \frac{1}{4}(\varphi^2 - 1)^2$, with `_def` / `_apply` lemmas, nonnegativity,
  zero-locus characterization at $\pm 1$, derivative `φ * (φ ^ 2 - 1)`, and smoothness.
* `CahnHilliard.solitonProfile`: the 1D stationary soliton
  $\varphi^\varepsilon(x) = \tanh(x / (\sqrt{2}\varepsilon))$, with bounds in $(-1, 1)$, far-field
  limits $\pm 1$, first and second derivatives, satisfaction of the 1D stationary Cahn--Hilliard
  equation `solitonProfile_satisfies_cahnHilliard_1d`, and pointwise equipartition
  `solitonProfile_equipartition`.
* `CahnHilliard.sech4Kernel`: the $\mathrm{sech}^4$ kernel
  $\delta_\varepsilon(s) = \frac{3}{4\sqrt{2}\varepsilon}\cosh^{-4}(s/(\sqrt{2}\varepsilon))$,
  with positivity, energy density identity `ginzburgLandau_eq_sech4Kernel`, global integrability
  `integrable_sech4Kernel`, and unit mass `integral_univ_sech4Kernel`.
* `CahnHilliard.tendsto_integral_Icc_sech4Kernel_mul`: 1D Dirac-delta concentration against
  `sech4Kernel` over symmetric intervals `-(a ε)..(a ε)` with `ε / a ε → 0⁺`.
* `CahnHilliard.tendsto_tubular_ginzburgLandau_integral`: sharp-interface concentration of the
  tubular Ginzburg--Landau energy integral over a finite measure space `(Γ, μΓ)`.

## References

* T. H. B. Demont, S. K. F. Stoter, C. Diddens, E. H. van Brummelen, *On the Consistency of
  Dynamic Wetting Boundary Conditions for the Navier-Stokes-Cahn-Hilliard Equations*,
  arXiv:2407.06049 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace CahnHilliard

/-! ### Double-well potential -/

/-- The quartic double-well potential $\Psi(\varphi) = \frac{1}{4}(\varphi^2 - 1)^2$. -/
def doubleWellPotential (φ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (φ ^ 2 - 1) ^ 2

theorem doubleWellPotential_def (φ : ℝ) :
    doubleWellPotential φ = (1 / 4 : ℝ) * (φ ^ 2 - 1) ^ 2 := rfl

@[simp, grind =]
theorem doubleWellPotential_apply (φ : ℝ) :
    doubleWellPotential φ = (1 / 4 : ℝ) * (φ ^ 2 - 1) ^ 2 := rfl

/-- The quartic double-well potential is nonnegative everywhere. -/
theorem doubleWellPotential_nonneg (φ : ℝ) : 0 ≤ doubleWellPotential φ := by
  rw [doubleWellPotential_apply]
  positivity

/-- The quartic double-well potential is even. -/
theorem doubleWellPotential_neg (φ : ℝ) :
    doubleWellPotential (-φ) = doubleWellPotential φ := by
  simp [doubleWellPotential_apply]

theorem doubleWellPotential_one : doubleWellPotential 1 = 0 := by
  simp [doubleWellPotential_apply]

theorem doubleWellPotential_neg_one : doubleWellPotential (-1) = 0 := by
  simp [doubleWellPotential_apply]

/-- The quartic double-well potential vanishes if and only if $\varphi = \pm 1$. -/
theorem doubleWellPotential_eq_zero_iff (φ : ℝ) :
    doubleWellPotential φ = 0 ↔ φ = 1 ∨ φ = -1 := by
  rw [doubleWellPotential_apply, mul_eq_zero]
  constructor
  · rintro (h | h)
    · norm_num at h
    · have hsq : φ ^ 2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h)
      exact sq_eq_one_iff.mp hsq
  · rintro (rfl | rfl) <;> norm_num

/-- The quartic double-well potential is strictly positive away from $\pm 1$. -/
theorem doubleWellPotential_pos_iff (φ : ℝ) :
    0 < doubleWellPotential φ ↔ φ ≠ 1 ∧ φ ≠ -1 := by
  rw [lt_iff_le_and_ne, and_iff_right (doubleWellPotential_nonneg φ), ne_comm,
    ne_eq, doubleWellPotential_eq_zero_iff, not_or]

/-- Derivative certificate $\Psi'(\varphi) = \varphi(\varphi^2 - 1)$ for `doubleWellPotential`. -/
theorem hasDerivAt_doubleWellPotential (φ : ℝ) :
    HasDerivAt doubleWellPotential (φ * (φ ^ 2 - 1)) φ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * φ) φ := by
    simpa using ((hasDerivAt_pow 2 φ).sub_const 1)
  have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (2 * (φ ^ 2 - 1) ^ 1 * (2 * φ)) φ :=
    h1.pow 2
  have h3 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (t ^ 2 - 1) ^ 2)
      ((1 / 4 : ℝ) * (2 * (φ ^ 2 - 1) ^ 1 * (2 * φ))) φ :=
    h2.const_mul (1 / 4 : ℝ)
  change HasDerivAt doubleWellPotential _ φ at h3
  refine h3.congr_deriv ?_
  ring

@[simp]
theorem deriv_doubleWellPotential (φ : ℝ) :
    deriv doubleWellPotential φ = φ * (φ ^ 2 - 1) :=
  (hasDerivAt_doubleWellPotential φ).deriv

/-- Smoothness of the quartic double-well potential. -/
@[fun_prop]
theorem contDiff_doubleWellPotential {n : WithTop ℕ∞} :
    ContDiff ℝ n doubleWellPotential := by
  unfold doubleWellPotential
  fun_prop

/-- Continuity of the quartic double-well potential. -/
@[continuity, fun_prop]
theorem continuous_doubleWellPotential : Continuous doubleWellPotential :=
  (contDiff_doubleWellPotential (n := 0)).continuous

/-! ### One-dimensional stationary soliton profile -/

/-- The 1D stationary Cahn--Hilliard soliton profile
$\varphi^\varepsilon(x) = \tanh(x / (\sqrt{2}\varepsilon))$. -/
def solitonProfile (ε x : ℝ) : ℝ :=
  Real.tanh (x / (Real.sqrt 2 * ε))

theorem solitonProfile_def (ε x : ℝ) :
    solitonProfile ε x = Real.tanh (x / (Real.sqrt 2 * ε)) := rfl

@[simp, grind =]
theorem solitonProfile_apply (ε x : ℝ) :
    solitonProfile ε x = Real.tanh (x / (Real.sqrt 2 * ε)) := rfl

theorem solitonProfile_zero (ε : ℝ) : solitonProfile ε 0 = 0 := by
  simp [solitonProfile_apply]

/-- The 1D stationary soliton profile is odd. -/
theorem solitonProfile_neg (ε x : ℝ) :
    solitonProfile ε (-x) = -solitonProfile ε x := by
  simp [solitonProfile_apply, neg_div, Real.tanh_neg]

/-- The 1D stationary soliton profile takes values strictly inside $(-1, 1)$ in absolute value. -/
theorem abs_solitonProfile_lt_one (ε x : ℝ) : |solitonProfile ε x| < 1 :=
  Real.abs_tanh_lt_one _

/-- Lower bound $-1 < \varphi^\varepsilon(x)$ for the stationary soliton profile. -/
theorem neg_one_lt_solitonProfile (ε x : ℝ) : -1 < solitonProfile ε x :=
  Real.neg_one_lt_tanh _

/-- Upper bound $\varphi^\varepsilon(x) < 1$ for the stationary soliton profile. -/
theorem solitonProfile_lt_one (ε x : ℝ) : solitonProfile ε x < 1 :=
  Real.tanh_lt_one _

/-- Right far-field limit $\lim_{x \to +\infty} \varphi^\varepsilon(x) = 1$ for
$\varepsilon > 0$. -/
theorem tendsto_solitonProfile_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (solitonProfile ε) atTop (𝓝 1) := by
  have hpos : 0 < (Real.sqrt 2 * ε)⁻¹ := inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr two_pos) hε)
  have hlin : Tendsto (fun x : ℝ ↦ x / (Real.sqrt 2 * ε)) atTop atTop := by
    simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const hpos
  exact Real.tendsto_tanh_atTop.comp hlin

/-- Left far-field limit $\lim_{x \to -\infty} \varphi^\varepsilon(x) = -1$ for
$\varepsilon > 0$. -/
theorem tendsto_solitonProfile_atBot {ε : ℝ} (hε : 0 < ε) :
    Tendsto (solitonProfile ε) atBot (𝓝 (-1)) := by
  have hpos : 0 < (Real.sqrt 2 * ε)⁻¹ := inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr two_pos) hε)
  have hlin : Tendsto (fun x : ℝ ↦ x / (Real.sqrt 2 * ε)) atBot atBot := by
    simpa [div_eq_mul_inv] using tendsto_id.atBot_mul_const hpos
  exact Real.tendsto_tanh_atBot.comp hlin

/-- Smoothness of the 1D stationary soliton profile. -/
@[fun_prop]
theorem contDiff_solitonProfile {n : WithTop ℕ∞} (ε : ℝ) :
    ContDiff ℝ n (solitonProfile ε) := by
  unfold solitonProfile
  exact Real.contDiff_tanh.comp (contDiff_id.div_const _)

/-- Continuity of the 1D stationary soliton profile. -/
@[continuity, fun_prop]
theorem continuous_solitonProfile (ε : ℝ) : Continuous (solitonProfile ε) :=
  (contDiff_solitonProfile (n := 0) ε).continuous

/-- First-derivative certificate for `solitonProfile`. -/
theorem hasDerivAt_solitonProfile (ε x : ℝ) :
    HasDerivAt (solitonProfile ε)
      ((Real.sqrt 2 * ε)⁻¹ * (Real.cosh (x / (Real.sqrt 2 * ε)))⁻¹ ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y / (Real.sqrt 2 * ε)) ((Real.sqrt 2 * ε)⁻¹) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const (Real.sqrt 2 * ε)
  have hcomp := (Real.hasDerivAt_tanh (x / (Real.sqrt 2 * ε))).comp x hlin
  refine hcomp.congr_deriv ?_
  rw [one_div, inv_pow, mul_comm]

/-- Explicit formula for the first derivative of `solitonProfile`. -/
theorem deriv_solitonProfile_eq (ε x : ℝ) :
    deriv (solitonProfile ε) x =
      (Real.sqrt 2 * ε)⁻¹ * (Real.cosh (x / (Real.sqrt 2 * ε)))⁻¹ ^ 2 :=
  (hasDerivAt_solitonProfile ε x).deriv

/-- Second-derivative certificate for `solitonProfile`. -/
theorem hasDerivAt_deriv_solitonProfile (ε x : ℝ) :
    HasDerivAt (deriv (solitonProfile ε))
      (-2 * (Real.sqrt 2 * ε)⁻¹ ^ 2 * solitonProfile ε x *
        (Real.cosh (x / (Real.sqrt 2 * ε)))⁻¹ ^ 2) x := by
  have heq : deriv (solitonProfile ε) =
      fun y ↦ (Real.sqrt 2 * ε)⁻¹ * (Real.cosh (y / (Real.sqrt 2 * ε)))⁻¹ ^ 2 :=
    funext (deriv_solitonProfile_eq ε)
  rw [heq]
  have hlin : HasDerivAt (fun y : ℝ ↦ y / (Real.sqrt 2 * ε)) ((Real.sqrt 2 * ε)⁻¹) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const (Real.sqrt 2 * ε)
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (y / (Real.sqrt 2 * ε)))
      (Real.sinh (x / (Real.sqrt 2 * ε)) * (Real.sqrt 2 * ε)⁻¹) x :=
    hlin.cosh
  have hsech : HasDerivAt (fun y : ℝ ↦ (Real.cosh (y / (Real.sqrt 2 * ε)))⁻¹)
      (-(Real.sinh (x / (Real.sqrt 2 * ε)) * (Real.sqrt 2 * ε)⁻¹) /
        Real.cosh (x / (Real.sqrt 2 * ε)) ^ 2) x :=
    hcosh.inv (Real.cosh_pos _).ne'
  have hsech2 : HasDerivAt (fun y : ℝ ↦ (Real.cosh (y / (Real.sqrt 2 * ε)))⁻¹ ^ 2)
      (2 * (Real.cosh (x / (Real.sqrt 2 * ε)))⁻¹ ^ 1 *
        (-(Real.sinh (x / (Real.sqrt 2 * ε)) * (Real.sqrt 2 * ε)⁻¹) /
          Real.cosh (x / (Real.sqrt 2 * ε)) ^ 2)) x :=
    hsech.pow 2
  refine (hsech2.const_mul (Real.sqrt 2 * ε)⁻¹).congr_deriv ?_
  rw [solitonProfile_apply, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh (x / (Real.sqrt 2 * ε)) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hc]

/-- Second derivative of `solitonProfile` expressed via `deriv doubleWellPotential` for
$\varepsilon \neq 0$. -/
theorem second_deriv_solitonProfile_eq {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    deriv (deriv (solitonProfile ε)) x =
      (1 / ε ^ 2) * deriv doubleWellPotential (solitonProfile ε x) := by
  rw [(hasDerivAt_deriv_solitonProfile ε x).deriv, deriv_doubleWellPotential, solitonProfile_apply]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2 : (Real.sqrt 2 * ε)⁻¹ ^ 2 = (2 * ε ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow, hsq]
  have hcosh : (Real.cosh (x / (Real.sqrt 2 * ε)))⁻¹ ^ 2 =
      1 - Real.tanh (x / (Real.sqrt 2 * ε)) ^ 2 := by
    rw [Real.one_sub_tanh_sq, one_div, inv_pow]
  rw [hcosh, hsqrt2]
  field_simp [hε]
  ring

/-- For $\varepsilon \neq 0$, `solitonProfile` solves the one-dimensional stationary
Cahn--Hilliard ordinary differential equation
$\sigma\varepsilon\,\varphi'' - (\sigma/\varepsilon)\,\Psi'(\varphi) = 0$. -/
theorem solitonProfile_satisfies_cahnHilliard_1d {ε : ℝ} (hε : ε ≠ 0) (σ x : ℝ) :
    σ * ε * deriv (deriv (solitonProfile ε)) x -
      (σ / ε) * deriv doubleWellPotential (solitonProfile ε x) = 0 := by
  rw [second_deriv_solitonProfile_eq hε x]
  field_simp [hε]
  ring

/-- Pointwise equipartition of gradient and potential energy along `solitonProfile` for
$\varepsilon \neq 0$. -/
theorem solitonProfile_equipartition {ε : ℝ} (hε : ε ≠ 0) (σ x : ℝ) :
    (σ * ε / 2) * deriv (solitonProfile ε) x ^ 2 =
      (σ / ε) * doubleWellPotential (solitonProfile ε x) := by
  rw [deriv_solitonProfile_eq, doubleWellPotential_apply, solitonProfile_apply]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2 : (Real.sqrt 2 * ε)⁻¹ ^ 2 = (2 * ε ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow, hsq]
  have hcosh : (Real.cosh (x / (Real.sqrt 2 * ε)))⁻¹ ^ 2 =
      1 - Real.tanh (x / (Real.sqrt 2 * ε)) ^ 2 := by
    rw [Real.one_sub_tanh_sq, one_div, inv_pow]
  rw [mul_pow, hcosh, hsqrt2]
  field_simp [hε]
  ring

/-! ### Regularized sech⁴ delta kernel -/

/-- The $\mathrm{sech}^4$ regularized Dirac-delta kernel
$\delta_\varepsilon(s) = \frac{3}{4\sqrt{2}\varepsilon}
\cosh^{-4}(s / (\sqrt{2}\varepsilon))$. -/
def sech4Kernel (ε s : ℝ) : ℝ :=
  (3 / (4 * Real.sqrt 2 * ε)) * (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 4

theorem sech4Kernel_def (ε s : ℝ) :
    sech4Kernel ε s =
      (3 / (4 * Real.sqrt 2 * ε)) * (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 4 := rfl

@[simp, grind =]
theorem sech4Kernel_apply (ε s : ℝ) :
    sech4Kernel ε s =
      (3 / (4 * Real.sqrt 2 * ε)) * (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 4 := rfl

/-- The $\mathrm{sech}^4$ kernel is even. -/
theorem sech4Kernel_neg (ε s : ℝ) : sech4Kernel ε (-s) = sech4Kernel ε s := by
  simp [sech4Kernel_apply, neg_div, Real.cosh_neg]

/-- Nonnegativity of `sech4Kernel` for $\varepsilon \ge 0$. -/
theorem sech4Kernel_nonneg {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) : 0 ≤ sech4Kernel ε s := by
  rw [sech4Kernel_apply]
  have h1 : 0 ≤ 3 / (4 * Real.sqrt 2 * ε) := by positivity
  have h2 : 0 ≤ (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 4 := by positivity
  exact mul_nonneg h1 h2

/-- Strict positivity of `sech4Kernel` for $\varepsilon > 0$. -/
theorem sech4Kernel_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 < sech4Kernel ε s := by
  rw [sech4Kernel_apply]
  have h1 : 0 < 3 / (4 * Real.sqrt 2 * ε) := by positivity
  have h2 : 0 < (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 4 :=
    pow_pos (inv_pos.mpr (Real.cosh_pos _)) 4
  exact mul_pos h1 h2

/-- Continuity of `sech4Kernel`. -/
@[continuity, fun_prop]
theorem continuous_sech4Kernel (ε : ℝ) : Continuous (sech4Kernel ε) := by
  unfold sech4Kernel
  refine continuous_const.mul ((Continuous.inv₀ (Real.continuous_cosh.comp
    (continuous_id.div_const _)) fun s ↦ (Real.cosh_pos _).ne').pow 4)

/-- For $\varepsilon \neq 0$, the 1D Ginzburg--Landau energy density of `solitonProfile` equals
$(2\sqrt{2}\sigma/3)$ times `sech4Kernel`. -/
theorem ginzburgLandau_eq_sech4Kernel {ε : ℝ} (hε : ε ≠ 0) (σ s : ℝ) :
    (σ * ε / 2) * deriv (solitonProfile ε) s ^ 2 +
      (σ / ε) * doubleWellPotential (solitonProfile ε s) =
      (2 * Real.sqrt 2 * σ / 3) * sech4Kernel ε s := by
  rw [← solitonProfile_equipartition hε σ s, deriv_solitonProfile_eq, sech4Kernel_apply]
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow : ((Real.sqrt 2 * ε)⁻¹ * (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 2) ^ 2 =
      (2 * ε ^ 2)⁻¹ * (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 4 := by
    rw [mul_pow, inv_pow, mul_pow, hsq, ← pow_mul]
  rw [hpow]
  field_simp [hε, hsqrt]
  ring

private noncomputable def sech4Primitive (ε s : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (solitonProfile ε s - (1 / 3 : ℝ) * solitonProfile ε s ^ 3)

private lemma hasDerivAt_sech4Primitive (ε s : ℝ) :
    HasDerivAt (sech4Primitive ε) (sech4Kernel ε s) s := by
  have hφ := hasDerivAt_solitonProfile ε s
  have hφ3 : HasDerivAt (fun y : ℝ ↦ solitonProfile ε y ^ 3)
      (3 * solitonProfile ε s ^ 2 *
        ((Real.sqrt 2 * ε)⁻¹ * (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 2)) s :=
    hφ.pow 3
  have hdiff : HasDerivAt (sech4Primitive ε)
      ((3 / 4 : ℝ) * (((Real.sqrt 2 * ε)⁻¹ * (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 2) -
        (1 / 3 : ℝ) * (3 * solitonProfile ε s ^ 2 *
          ((Real.sqrt 2 * ε)⁻¹ * (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 2)))) s :=
    (hφ.sub (hφ3.const_mul (1 / 3 : ℝ))).const_mul (3 / 4 : ℝ)
  refine hdiff.congr_deriv ?_
  have hcosh : 1 - solitonProfile ε s ^ 2 = (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 2 := by
    rw [solitonProfile_apply, Real.one_sub_tanh_sq, one_div, inv_pow]
  calc
    (3 / 4 : ℝ) * ((Real.sqrt 2 * ε)⁻¹ * (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 2 -
        (1 / 3 : ℝ) * (3 * solitonProfile ε s ^ 2 *
          ((Real.sqrt 2 * ε)⁻¹ * (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 2)))
      = (3 / 4 : ℝ) * (Real.sqrt 2 * ε)⁻¹ * (1 - solitonProfile ε s ^ 2) *
          (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 2 := by ring
    _ = (3 / 4 : ℝ) * (Real.sqrt 2 * ε)⁻¹ *
          ((Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 2 *
            (Real.cosh (s / (Real.sqrt 2 * ε)))⁻¹ ^ 2) := by rw [hcosh]; ring
    _ = sech4Kernel ε s := by
          rw [sech4Kernel_apply]
          ring

private lemma tendsto_sech4Primitive_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (sech4Primitive ε) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hφ := tendsto_solitonProfile_atTop hε
  have hlim : Tendsto (sech4Primitive ε) atTop
      (𝓝 ((3 / 4 : ℝ) * (1 - (1 / 3 : ℝ) * (1 : ℝ) ^ 3))) :=
    ((hφ.sub ((hφ.pow 3).const_mul (1 / 3 : ℝ))).const_mul (3 / 4 : ℝ))
  convert hlim using 2
  norm_num

private lemma tendsto_sech4Primitive_atBot {ε : ℝ} (hε : 0 < ε) :
    Tendsto (sech4Primitive ε) atBot (𝓝 (-1 / 2 : ℝ)) := by
  have hφ := tendsto_solitonProfile_atBot hε
  have hlim : Tendsto (sech4Primitive ε) atBot
      (𝓝 ((3 / 4 : ℝ) * (-1 - (1 / 3 : ℝ) * (-1 : ℝ) ^ 3))) :=
    ((hφ.sub ((hφ.pow 3).const_mul (1 / 3 : ℝ))).const_mul (3 / 4 : ℝ))
  convert hlim using 2
  norm_num

/-- Global Lebesgue integrability of `sech4Kernel` on $\mathbb{R}$ for $\varepsilon > 0$. -/
theorem integrable_sech4Kernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (sech4Kernel ε) := by
  have hIoi : IntegrableOn (sech4Kernel ε) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hasDerivAt_sech4Primitive ε s)
      (fun s _ ↦ sech4Kernel_nonneg hε.le s) (tendsto_sech4Primitive_atTop hε)
  have hmp : IntegrableOn (fun s ↦ sech4Kernel ε (-s)) ((Homeomorph.neg ℝ) ⁻¹' Ioi 0) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := sech4Kernel ε) (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))).mpr hIoi
  have hIio : IntegrableOn (sech4Kernel ε) (Iio 0) := by
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
      ext s
      simp
    rw [hpre] at hmp
    exact hmp.congr_fun (fun s _ ↦ sech4Kernel_neg ε s) measurableSet_Iio
  have hIic : IntegrableOn (sech4Kernel ε) (Iic 0) := by
    rw [show (Iic (0 : ℝ)) = Iio 0 ∪ {0} from Iio_union_right.symm]
    exact hIio.union (integrableOn_singleton (f := sech4Kernel ε) (x := 0) (hx := by simp))
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- Unit normalization $\int_{\mathbb{R}} \delta_\varepsilon(s)\,ds = 1$ for $\varepsilon > 0$. -/
theorem integral_univ_sech4Kernel {ε : ℝ} (hε : 0 < ε) :
    ∫ s : ℝ, sech4Kernel ε s = 1 := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_sech4Primitive ε)
    (integrable_sech4Kernel hε) (tendsto_sech4Primitive_atBot hε)
    (tendsto_sech4Primitive_atTop hε)]
  norm_num

/-- Closed-form integral of `sech4Kernel` over a symmetric interval $[-R, R]$. -/
theorem integral_symm_sech4Kernel (ε R : ℝ) :
    ∫ s in -R..R, sech4Kernel ε s =
      (3 / 2 : ℝ) * (Real.tanh (R / (Real.sqrt 2 * ε)) -
        (1 / 3 : ℝ) * Real.tanh (R / (Real.sqrt 2 * ε)) ^ 3) := by
  have hint : IntervalIntegrable (sech4Kernel ε) volume (-R) R :=
    (continuous_sech4Kernel ε).intervalIntegrable (-R) R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_sech4Primitive ε s) hint]
  rw [sech4Primitive, sech4Primitive, solitonProfile_neg, solitonProfile_apply]
  ring

/-- Upper bound $\int_{-R}^R \delta_\varepsilon(s)\,ds \le 1$ for $\varepsilon > 0$ and
$R \ge 0$. -/
theorem integral_symm_sech4Kernel_le_one {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) :
    ∫ s in -R..R, sech4Kernel ε s ≤ 1 := by
  have hle : -R ≤ R := by linarith
  rw [intervalIntegral.integral_of_le hle, ← integral_univ_sech4Kernel hε]
  exact setIntegral_le_integral (integrable_sech4Kernel hε)
    (Eventually.of_forall fun s ↦ sech4Kernel_nonneg hε.le s)

/-! ### One-dimensional Dirac-delta concentration -/

/-- The integral of `sech4Kernel` over $[-a(\varepsilon), a(\varepsilon)]$ converges to $1$ as
$\varepsilon \to 0^+$ whenever $a(\varepsilon) > 0$ eventually and
$\varepsilon / a(\varepsilon) \to 0$. -/
theorem tendsto_integral_symm_sech4Kernel {a : ℝ → ℝ}
    (ha_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < a ε)
    (ha_lim : Tendsto (fun ε ↦ ε / a ε) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ∫ s in -(a ε)..(a ε), sech4Kernel ε s) (𝓝[>] 0) (𝓝 1) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hmul_zero : Tendsto (fun ε ↦ Real.sqrt 2 * (ε / a ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ha_lim.const_mul (Real.sqrt 2)
  have hmul_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < Real.sqrt 2 * (ε / a ε) := by
    filter_upwards [self_mem_nhdsWithin, ha_pos] with ε hε ha
    exact mul_pos hsqrt (div_pos hε ha)
  have hgt : Tendsto (fun ε ↦ Real.sqrt 2 * (ε / a ε)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hmul_zero, hmul_pos⟩
  have hratio_top : Tendsto (fun ε ↦ a ε / (Real.sqrt 2 * ε)) (𝓝[>] 0) atTop := by
    have hinv := hgt.inv_tendsto_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ha_pos] with ε hε ha
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have ha0 : a ε ≠ 0 := ne_of_gt ha
    change (Real.sqrt 2 * (ε / a ε))⁻¹ = a ε / (Real.sqrt 2 * ε)
    field_simp [hε0, ha0, hsqrt.ne']
  have htanh : Tendsto (fun ε ↦ Real.tanh (a ε / (Real.sqrt 2 * ε))) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_tanh_atTop.comp hratio_top
  have hlim : Tendsto (fun ε ↦ (3 / 2 : ℝ) * (Real.tanh (a ε / (Real.sqrt 2 * ε)) -
      (1 / 3 : ℝ) * Real.tanh (a ε / (Real.sqrt 2 * ε)) ^ 3)) (𝓝[>] 0)
      (𝓝 ((3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) * (1 : ℝ) ^ 3))) :=
    ((htanh.sub ((htanh.pow 3).const_mul (1 / 3 : ℝ))).const_mul (3 / 2 : ℝ))
  refine (hlim.congr fun ε ↦ (integral_symm_sech4Kernel ε (a ε)).symm).trans ?_
  norm_num

/-- One-dimensional Dirac-delta concentration against `sech4Kernel` over symmetric windows
$[-a(\varepsilon), a(\varepsilon)]$ with $\varepsilon / a(\varepsilon) \to 0$ for any measurable,
uniformly bounded test function $\psi$ continuous at $0$. -/
theorem tendsto_integral_Icc_sech4Kernel_mul {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousAt ψ 0)
    (hψ_meas : AEStronglyMeasurable ψ volume)
    (hψ_bound : ∃ C, ∀ s, |ψ s| ≤ C)
    {a : ℝ → ℝ} (ha_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < a ε)
    (ha_lim : Tendsto (fun ε ↦ ε / a ε) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ∫ s in -(a ε)..(a ε), ψ s * sech4Kernel ε s) (𝓝[>] 0) (𝓝 (ψ 0)) := by
  obtain ⟨C, hC⟩ := hψ_bound
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg (ψ 0)) (hC 0)
  have h1 : Tendsto (fun ε ↦ ∫ s in -(a ε)..(a ε), sech4Kernel ε s) (𝓝[>] 0) (𝓝 1) :=
    tendsto_integral_symm_sech4Kernel ha_pos ha_lim
  rw [Metric.tendsto_nhds]
  intro η hη
  have hη4 : 0 < η / 4 := by linarith
  have hcont_ball : ∀ᶠ s in 𝓝 (0 : ℝ), |ψ s - ψ 0| < η / 4 := by
    simpa [Real.dist_eq] using hψ_cont.tendsto.eventually (Metric.ball_mem_nhds (ψ 0) hη4)
  obtain ⟨r', hr'pos, hr'⟩ := Metric.mem_nhds_iff.mp hcont_ball
  set r : ℝ := r' / 2 with hr_def
  have hr_pos : 0 < r := half_pos hr'pos
  have hr_bound : ∀ s ∈ Ioc (-r) r, |ψ s - ψ 0| ≤ η / 4 := by
    intro s hs
    have hdist : dist s 0 < r' := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2, hr_def]
    exact (hr' hdist).le
  set M : ℝ := C + |ψ 0|
  have hM_nonneg : 0 ≤ M := add_nonneg hC_nonneg (abs_nonneg (ψ 0))
  have hdiv_r : Tendsto (fun ε : ℝ ↦ ε / r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).div_const r
  have hfixed_lim : Tendsto (fun ε ↦ ∫ s in -r..r, sech4Kernel ε s) (𝓝[>] 0) (𝓝 1) :=
    tendsto_integral_symm_sech4Kernel (Eventually.of_forall fun _ ↦ hr_pos) hdiv_r
  have hterm1 : ∀ᶠ ε in 𝓝[>] 0,
      |ψ 0| * |(∫ s in -(a ε)..(a ε), sech4Kernel ε s) - 1| < η / 4 := by
    have hsub := h1.sub_const 1
    have hnorm : Tendsto (fun ε ↦ |ψ 0| * |(∫ s in -(a ε)..(a ε), sech4Kernel ε s) - 1|)
        (𝓝[>] 0) (𝓝 (|ψ 0| * |(1 : ℝ) - 1|)) :=
      ((hsub.abs).const_mul |ψ 0|)
    simp only [sub_self, abs_zero, mul_zero] at hnorm
    exact hnorm.eventually (gt_mem_nhds hη4)
  have hterm2 : ∀ᶠ ε in 𝓝[>] 0,
      M * (1 - ∫ s in -r..r, sech4Kernel ε s) < η / 4 := by
    have hsub : Tendsto (fun ε ↦ M * (1 - ∫ s in -r..r, sech4Kernel ε s))
        (𝓝[>] 0) (𝓝 (M * (1 - 1))) :=
      ((tendsto_const_nhds.sub hfixed_lim).const_mul M)
    simp only [sub_self, mul_zero] at hsub
    exact hsub.eventually (gt_mem_nhds hη4)
  filter_upwards [self_mem_nhdsWithin, ha_pos, hterm1, hterm2] with ε hε ha ht1 ht2
  have hint_kern : Integrable (sech4Kernel ε) := integrable_sech4Kernel hε
  have hint_prod : Integrable (fun s ↦ ψ s * sech4Kernel ε s) :=
    hint_kern.bdd_mul hψ_meas (Eventually.of_forall hC)
  have hint_diff : Integrable (fun s ↦ (ψ s - ψ 0) * sech4Kernel ε s) :=
    (hint_prod.sub (hint_kern.const_mul (ψ 0))).congr (Eventually.of_forall fun s ↦ by
      rw [Pi.sub_apply]
      ring)
  have hsplit : (∫ s in -(a ε)..(a ε), ψ s * sech4Kernel ε s) - ψ 0 =
      ψ 0 * ((∫ s in -(a ε)..(a ε), sech4Kernel ε s) - 1) +
        ∫ s in -(a ε)..(a ε), (ψ s - ψ 0) * sech4Kernel ε s := by
    have h1_int : IntervalIntegrable (fun s ↦ ψ s * sech4Kernel ε s) volume (-(a ε)) (a ε) :=
      hint_prod.intervalIntegrable
    have h2_int : IntervalIntegrable (fun s ↦ ψ 0 * sech4Kernel ε s) volume (-(a ε)) (a ε) :=
      (hint_kern.const_mul (ψ 0)).intervalIntegrable
    have hsub := intervalIntegral.integral_sub h1_int h2_int
    have hcongr : (∫ s in -(a ε)..(a ε), ψ s * sech4Kernel ε s - ψ 0 * sech4Kernel ε s) =
        ∫ s in -(a ε)..(a ε), (ψ s - ψ 0) * sech4Kernel ε s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    rw [hcongr] at hsub
    rw [hsub, intervalIntegral.integral_const_mul]
    ring
  have hle_a : -(a ε) ≤ a ε := by linarith
  have hpwise : ∀ s : ℝ, |(ψ s - ψ 0) * sech4Kernel ε s| ≤
      (η / 4) * sech4Kernel ε s +
        M * ((Ioc (-r) r)ᶜ.indicator (sech4Kernel ε) s) := by
    intro s
    have hk : 0 ≤ sech4Kernel ε s := sech4Kernel_nonneg hε.le s
    rw [abs_mul, abs_of_nonneg hk]
    by_cases hs : s ∈ Ioc (-r) r
    · have hnot : s ∉ (Ioc (-r) r)ᶜ := fun hc ↦ hc hs
      rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (hr_bound s hs) hk
    · have hmem : s ∈ (Ioc (-r) r)ᶜ := hs
      rw [Set.indicator_of_mem hmem]
      have hM_le : |ψ s - ψ 0| ≤ M := by
        calc
          |ψ s - ψ 0| ≤ |ψ s| + |ψ 0| := abs_sub _ _
          _ ≤ C + |ψ 0| := by gcongr; exact hC s
      have h1_le : |ψ s - ψ 0| * sech4Kernel ε s ≤ M * sech4Kernel ε s :=
        mul_le_mul_of_nonneg_right hM_le hk
      have h2_nonneg : 0 ≤ (η / 4) * sech4Kernel ε s := mul_nonneg hη4.le hk
      linarith
  have hint_ind : Integrable ((Ioc (-r) r)ᶜ.indicator (sech4Kernel ε)) :=
    hint_kern.indicator measurableSet_Ioc.compl
  have hint_rhs : Integrable (fun s ↦ (η / 4) * sech4Kernel ε s +
      M * (Ioc (-r) r)ᶜ.indicator (sech4Kernel ε) s) :=
    (hint_kern.const_mul (η / 4)).add (hint_ind.const_mul M)
  have hrem_le : |∫ s in -(a ε)..(a ε), (ψ s - ψ 0) * sech4Kernel ε s| ≤
      η / 4 + M * (1 - ∫ s in -r..r, sech4Kernel ε s) := by
    calc
      |∫ s in -(a ε)..(a ε), (ψ s - ψ 0) * sech4Kernel ε s|
        = ‖∫ s in -(a ε)..(a ε), (ψ s - ψ 0) * sech4Kernel ε s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in -(a ε)..(a ε), ‖(ψ s - ψ 0) * sech4Kernel ε s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle_a
      _ = ∫ s in -(a ε)..(a ε), |(ψ s - ψ 0) * sech4Kernel ε s| := by
            simp only [Real.norm_eq_abs]
      _ ≤ ∫ s in -(a ε)..(a ε), ((η / 4) * sech4Kernel ε s +
            M * (Ioc (-r) r)ᶜ.indicator (sech4Kernel ε) s) := by
            refine intervalIntegral.integral_mono_on hle_a
              hint_diff.abs.intervalIntegrable hint_rhs.intervalIntegrable
              (fun s _ ↦ hpwise s)
      _ ≤ ∫ s : ℝ, ((η / 4) * sech4Kernel ε s +
            M * (Ioc (-r) r)ᶜ.indicator (sech4Kernel ε) s) := by
            rw [intervalIntegral.integral_of_le hle_a]
            refine setIntegral_le_integral hint_rhs (Eventually.of_forall fun s ↦ ?_)
            exact add_nonneg (mul_nonneg hη4.le (sech4Kernel_nonneg hε.le s))
              (mul_nonneg hM_nonneg
                (Set.indicator_nonneg (fun t _ ↦ sech4Kernel_nonneg hε.le t) s))
      _ = (η / 4) * (∫ s : ℝ, sech4Kernel ε s) +
            M * (∫ s : ℝ, (Ioc (-r) r)ᶜ.indicator (sech4Kernel ε) s) := by
            rw [integral_add (hint_kern.const_mul (η / 4)) (hint_ind.const_mul M),
              integral_const_mul, integral_const_mul]
      _ = η / 4 + M * (1 - ∫ s in -r..r, sech4Kernel ε s) := by
            rw [integral_univ_sech4Kernel hε, mul_one]
            have hcomp : ∫ s : ℝ, (Ioc (-r) r)ᶜ.indicator (sech4Kernel ε) s =
                1 - ∫ s in -r..r, sech4Kernel ε s := by
              rw [integral_indicator measurableSet_Ioc.compl,
                setIntegral_compl measurableSet_Ioc hint_kern,
                integral_univ_sech4Kernel hε,
                ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
            rw [hcomp]
  rw [Real.dist_eq, hsplit]
  calc
    |ψ 0 * ((∫ s in -(a ε)..(a ε), sech4Kernel ε s) - 1) +
        ∫ s in -(a ε)..(a ε), (ψ s - ψ 0) * sech4Kernel ε s|
      ≤ |ψ 0 * ((∫ s in -(a ε)..(a ε), sech4Kernel ε s) - 1)| +
          |∫ s in -(a ε)..(a ε), (ψ s - ψ 0) * sech4Kernel ε s| := abs_add_le _ _
    _ = |ψ 0| * |(∫ s in -(a ε)..(a ε), sech4Kernel ε s) - 1| +
          |∫ s in -(a ε)..(a ε), (ψ s - ψ 0) * sech4Kernel ε s| := by rw [abs_mul]
    _ < η / 4 + (η / 4 + η / 4) := by linarith
    _ < η := by linarith

/-! ### Sharp-interface concentration of tubular Ginzburg--Landau integrals -/

/-- Sharp-interface concentration of the tubular Ginzburg--Landau integral over a finite measure
space $(\Gamma, \mu_\Gamma)$ for measurable maps $x, n : \Gamma \to E$ and any continuous,
uniformly bounded test function $\psi : E \to \mathbb{R}$. -/
theorem tendsto_tubular_ginzburgLandau_integral
    {Γ : Type*} [MeasurableSpace Γ] (μΓ : Measure Γ) [IsFiniteMeasure μΓ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x n : Γ → E} (hx : AEStronglyMeasurable x μΓ) (hn : AEStronglyMeasurable n μΓ)
    {ψ : E → ℝ} (hψ_cont : Continuous ψ) (hψ_bound : ∃ C, ∀ y, |ψ y| ≤ C)
    (σ : ℝ) {a : ℝ → ℝ} (ha_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < a ε)
    (ha_lim : Tendsto (fun ε ↦ ε / a ε) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ∫ γ, (∫ s in -(a ε)..(a ε),
      ψ (x γ + s • n γ) * ((σ * ε / 2) * deriv (solitonProfile ε) s ^ 2 +
        (σ / ε) * doubleWellPotential (solitonProfile ε s))) ∂μΓ)
      (𝓝[>] 0) (𝓝 ((2 * Real.sqrt 2 * σ / 3) * ∫ γ, ψ (x γ) ∂μΓ)) := by
  obtain ⟨C, hC⟩ := hψ_bound
  set c : ℝ := 2 * Real.sqrt 2 * σ / 3
  let F : ℝ → Γ → ℝ := fun ε γ ↦ ∫ s in -(a ε)..(a ε),
    ψ (x γ + s • n γ) * ((σ * ε / 2) * deriv (solitonProfile ε) s ^ 2 +
      (σ / ε) * doubleWellPotential (solitonProfile ε s))
  let F_lim : Γ → ℝ := fun γ ↦ c * ψ (x γ)
  have hF_meas : ∀ᶠ ε in 𝓝[>] 0, AEStronglyMeasurable (F ε) μΓ := by
    filter_upwards [self_mem_nhdsWithin, ha_pos] with ε hε ha
    have hle : -(a ε) ≤ a ε := by linarith
    have heq : F ε = fun γ ↦ c * ∫ s in Ioc (-(a ε)) (a ε),
        ψ (x γ + s • n γ) * sech4Kernel ε s := by
      ext γ
      simp only [F]
      rw [intervalIntegral.integral_of_le hle, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [ginzburgLandau_eq_sech4Kernel hε.ne' σ s]
      dsimp only [c]
      ring
    rw [heq]
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (-(a ε)) (a ε))
    have hprod_meas : AEStronglyMeasurable
        (fun p : Γ × ℝ ↦ ψ (x p.1 + p.2 • n p.1) * sech4Kernel ε p.2)
        (μΓ.prod ν) := by
      have hx_p : AEStronglyMeasurable (fun p : Γ × ℝ ↦ x p.1) (μΓ.prod ν) := hx.comp_fst
      have hn_p : AEStronglyMeasurable (fun p : Γ × ℝ ↦ n p.1) (μΓ.prod ν) := hn.comp_fst
      have hs_p : AEStronglyMeasurable (fun p : Γ × ℝ ↦ p.2) (μΓ.prod ν) :=
        measurable_snd.aestronglyMeasurable
      have harg : AEStronglyMeasurable (fun p : Γ × ℝ ↦ x p.1 + p.2 • n p.1) (μΓ.prod ν) :=
        hx_p.add (hs_p.smul hn_p)
      have hψ_p : AEStronglyMeasurable (fun p : Γ × ℝ ↦ ψ (x p.1 + p.2 • n p.1))
          (μΓ.prod ν) :=
        hψ_cont.comp_aestronglyMeasurable harg
      have hk_p : AEStronglyMeasurable (fun p : Γ × ℝ ↦ sech4Kernel ε p.2) (μΓ.prod ν) :=
        (continuous_sech4Kernel ε).comp_aestronglyMeasurable hs_p
      exact hψ_p.mul hk_p
    exact (hprod_meas.integral_prod_right').const_mul c
  have hF_bound : ∀ᶠ ε in 𝓝[>] 0, ∀ᵐ γ ∂μΓ, ‖F ε γ‖ ≤ |c| * C := by
    filter_upwards [self_mem_nhdsWithin, ha_pos] with ε hε ha
    refine Eventually.of_forall fun γ ↦ ?_
    have hle : -(a ε) ≤ a ε := by linarith
    have hint_rhs : IntervalIntegrable (fun s ↦ C * sech4Kernel ε s) volume (-(a ε)) (a ε) :=
      ((integrable_sech4Kernel hε).const_mul C).intervalIntegrable
    have hint_lhs : IntervalIntegrable
        (fun s ↦ |ψ (x γ + s • n γ) * sech4Kernel ε s|) volume (-(a ε)) (a ε) := by
      have hcont_line : Continuous fun s : ℝ ↦ ψ (x γ + s • n γ) :=
        hψ_cont.comp (by fun_prop)
      exact ((integrable_sech4Kernel hε).bdd_mul hcont_line.aestronglyMeasurable
        (Eventually.of_forall fun s ↦ hC _)).abs.intervalIntegrable
    have hF_eq : F ε γ = c * ∫ s in -(a ε)..(a ε), ψ (x γ + s • n γ) * sech4Kernel ε s := by
      simp only [F, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [ginzburgLandau_eq_sech4Kernel hε.ne' σ s]
      dsimp only [c]
      ring
    rw [hF_eq, Real.norm_eq_abs, abs_mul]
    calc
      |c| * |∫ s in -(a ε)..(a ε), ψ (x γ + s • n γ) * sech4Kernel ε s|
        = |c| * ‖∫ s in -(a ε)..(a ε), ψ (x γ + s • n γ) * sech4Kernel ε s‖ := by
            rw [Real.norm_eq_abs]
      _ ≤ |c| * ∫ s in -(a ε)..(a ε), ‖ψ (x γ + s • n γ) * sech4Kernel ε s‖ := by
            gcongr
            exact intervalIntegral.norm_integral_le_integral_norm hle
      _ = |c| * ∫ s in -(a ε)..(a ε), |ψ (x γ + s • n γ) * sech4Kernel ε s| := by
            simp only [Real.norm_eq_abs]
      _ ≤ |c| * ∫ s in -(a ε)..(a ε), C * sech4Kernel ε s := by
            gcongr
            refine intervalIntegral.integral_mono_on hle hint_lhs hint_rhs fun s _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (sech4Kernel_nonneg hε.le s)]
            exact mul_le_mul_of_nonneg_right (hC _) (sech4Kernel_nonneg hε.le s)
      _ = |c| * C * ∫ s in -(a ε)..(a ε), sech4Kernel ε s := by
            rw [intervalIntegral.integral_const_mul]
            ring
      _ ≤ |c| * C * 1 :=
            mul_le_mul_of_nonneg_left (integral_symm_sech4Kernel_le_one hε ha.le)
              (mul_nonneg (abs_nonneg c) (le_trans (abs_nonneg (ψ 0)) (hC 0)))
      _ = |c| * C := mul_one _
  have hF_lim : ∀ᵐ γ ∂μΓ, Tendsto (fun ε ↦ F ε γ) (𝓝[>] 0) (𝓝 (F_lim γ)) := by
    refine Eventually.of_forall fun γ ↦ ?_
    let ψγ : ℝ → ℝ := fun s ↦ ψ (x γ + s • n γ)
    have hψγ_cont : Continuous ψγ := hψ_cont.comp (by fun_prop)
    have h1d := tendsto_integral_Icc_sech4Kernel_mul hψγ_cont.continuousAt
      hψγ_cont.aestronglyMeasurable ⟨C, fun s ↦ hC _⟩ ha_pos ha_lim
    have h1d_c : Tendsto (fun ε ↦ c * ∫ s in -(a ε)..(a ε), ψγ s * sech4Kernel ε s)
        (𝓝[>] 0) (𝓝 (c * ψγ 0)) := h1d.const_mul c
    have hψγ0 : ψγ 0 = ψ (x γ) := by simp [ψγ]
    rw [hψγ0] at h1d_c
    refine h1d_c.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [F]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [ginzburgLandau_eq_sech4Kernel hε.ne' σ s]
    dsimp only [c, ψγ]
    ring
  have hdom := tendsto_integral_filter_of_dominated_convergence (fun _ : Γ ↦ |c| * C)
    hF_meas hF_bound (integrable_const (|c| * C)) hF_lim
  simpa [F, F_lim, integral_const_mul] using hdom

end CahnHilliard
