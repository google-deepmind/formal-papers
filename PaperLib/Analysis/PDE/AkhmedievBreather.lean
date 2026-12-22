module

public import PaperLib.Analysis.PDE.DispersiveSolitaryModulation.VirialIdentity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Akhmediev Breather of the Focusing Cubic Nonlinear Schrödinger Equation

Space-time profile, strict denominator positivity, joint smoothness, spatial periodicity,
rogue-wave peak amplification, exact focusing cubic nonlinear Schrödinger solution property, and
exponential homoclinic localization over the unstable Stokes wave for the Akhmediev breather.

## Main declarations

- `PDE.akhmedievWavenumber`, `PDE.akhmedievGrowth`, `PDE.akhmedievDenom`,
  `PDE.akhmedievShiftedNumer`, `PDE.akhmedievShiftedBreather`, `PDE.akhmedievBreather`.
- `PDE.one_sub_abs_sin_le_akhmedievDenom`, `PDE.akhmedievDenom_pos`,
  `PDE.akhmedievDenom_eq_zero_of_sin_eq_one`, `PDE.akhmedievDenom_eq_two_of_sin_eq_neg_one`.
- `PDE.contDiff_uncurry_akhmedievShiftedBreather`, `PDE.contDiff_uncurry_akhmedievBreather`,
  `PDE.contDiff_akhmedievShiftedBreather_space`, `PDE.contDiff_akhmedievBreather_space`.
- `PDE.akhmedievPeriod_pos`, `PDE.periodic_akhmedievBreather`,
  `PDE.akhmedievBreather_add_int_mul_period_right`, `PDE.akhmedievBreather_add_int_mul_period`,
  `PDE.akhmedievBreather_at_peak`, `PDE.norm_akhmedievBreather_at_peak`.
- `PDE.isNLSSolution_akhmedievShiftedBreather`, `PDE.isNLSSolution_akhmedievBreather`.
- `PDE.norm_akhmedievShiftedBreather_sub_pos_le`, `PDE.norm_akhmedievShiftedBreather_sub_neg_le`,
  `PDE.norm_akhmedievBreather_sub_pos_asymptote_le`,
  `PDE.norm_akhmedievBreather_sub_neg_asymptote_le`.

## References

* P. G. Grinevich, P. M. Santini, *The linear and nonlinear instability of the Akhmediev
  breather*, arXiv:2011.11402 (2020) (source licensed under CC0 1.0).
-/

public section
noncomputable section

namespace PDE

open PaperLib.PDE
open scoped ContDiff

/-! ### Akhmediev breather parameters and space-time profile -/

/-- Akhmediev spatial modulation wavenumber $k(\theta) = 2 \cos \theta$. -/
def akhmedievWavenumber (θ : ℝ) : ℝ := 2 * Real.cos θ

lemma akhmedievWavenumber_def (θ : ℝ) : akhmedievWavenumber θ = 2 * Real.cos θ := by rfl

@[simp, grind =] lemma akhmedievWavenumber_zero : akhmedievWavenumber 0 = 2 := by
  simp [akhmedievWavenumber_def]

@[simp, grind =] lemma akhmedievWavenumber_neg (θ : ℝ) :
    akhmedievWavenumber (-θ) = akhmedievWavenumber θ := by
  simp [akhmedievWavenumber_def]

@[simp, grind =] lemma akhmedievWavenumber_pi_div_two :
    akhmedievWavenumber (Real.pi / 2) = 0 := by
  simp [akhmedievWavenumber_def]

/-- Strict positivity of `PDE.akhmedievWavenumber` on $(0, \pi / 2)$. -/
theorem akhmedievWavenumber_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    0 < akhmedievWavenumber θ :=
  mul_pos zero_lt_two (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩)

/-- Akhmediev temporal modulational growth rate $\sigma(\theta) = 2 \sin(2\theta)$. -/
def akhmedievGrowth (θ : ℝ) : ℝ := 2 * Real.sin (2 * θ)

lemma akhmedievGrowth_def (θ : ℝ) : akhmedievGrowth θ = 2 * Real.sin (2 * θ) := by rfl

/-- Double-angle factorization $\sigma(\theta) = 4 \sin\theta \cos\theta$. -/
theorem akhmedievGrowth_eq_four_sin_cos (θ : ℝ) :
    akhmedievGrowth θ = 4 * Real.sin θ * Real.cos θ := by
  rw [akhmedievGrowth_def, Real.sin_two_mul]; ring

@[simp, grind =] lemma akhmedievGrowth_zero : akhmedievGrowth 0 = 0 := by
  simp [akhmedievGrowth_def]

@[simp, grind =] lemma akhmedievGrowth_neg (θ : ℝ) :
    akhmedievGrowth (-θ) = -akhmedievGrowth θ := by
  simp [akhmedievGrowth_def]

@[simp, grind =] lemma akhmedievGrowth_pi_div_two : akhmedievGrowth (Real.pi / 2) = 0 := by
  rw [akhmedievGrowth_eq_four_sin_cos, Real.cos_pi_div_two]; ring

/-- Strict positivity of `PDE.akhmedievGrowth` on $(0, \pi / 2)$. -/
theorem akhmedievGrowth_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    0 < akhmedievGrowth θ :=
  mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- Akhmediev breather denominator
$\cosh(\sigma(\theta)(t - T)) - \sin\theta \cos(k(\theta)(x - X))$. -/
def akhmedievDenom (θ X T t x : ℝ) : ℝ :=
  Real.cosh (akhmedievGrowth θ * (t - T)) -
    Real.sin θ * Real.cos (akhmedievWavenumber θ * (x - X))

lemma akhmedievDenom_def (θ X T t x : ℝ) :
    akhmedievDenom θ X T t x = Real.cosh (akhmedievGrowth θ * (t - T)) -
      Real.sin θ * Real.cos (akhmedievWavenumber θ * (x - X)) := by rfl

@[simp, grind =] lemma akhmedievDenom_at_peak (θ X T : ℝ) :
    akhmedievDenom θ X T T X = 1 - Real.sin θ := by
  simp [akhmedievDenom_def]

@[simp, grind =] lemma akhmedievDenom_zero_angle (X T t x : ℝ) :
    akhmedievDenom 0 X T t x = 1 := by
  simp [akhmedievDenom_def]

/-- Numerator of the background-shifted Akhmediev breather profile. -/
def akhmedievShiftedNumer (θ X T t x : ℝ) : ℂ :=
  (Real.cos (2 * θ) * Real.cosh (akhmedievGrowth θ * (t - T)) : ℝ) +
    Complex.I * (Real.sin (2 * θ) * Real.sinh (akhmedievGrowth θ * (t - T)) : ℝ) +
    (Real.sin θ * Real.cos (akhmedievWavenumber θ * (x - X)) : ℝ)

lemma akhmedievShiftedNumer_def (θ X T t x : ℝ) :
    akhmedievShiftedNumer θ X T t x =
      (Real.cos (2 * θ) * Real.cosh (akhmedievGrowth θ * (t - T)) : ℝ) +
        Complex.I * (Real.sin (2 * θ) * Real.sinh (akhmedievGrowth θ * (t - T)) : ℝ) +
        (Real.sin θ * Real.cos (akhmedievWavenumber θ * (x - X)) : ℝ) := by rfl

@[simp, grind =] lemma akhmedievShiftedNumer_zero_angle (X T t x : ℝ) :
    akhmedievShiftedNumer 0 X T t x = 1 := by
  simp [akhmedievShiftedNumer_def]

/-- Background-shifted Akhmediev breather profile
$\tilde{u}_{\mathrm{AB}} = N_{\mathrm{AB}} / D_{\mathrm{AB}}$. -/
def akhmedievShiftedBreather (θ X T t x : ℝ) : ℂ :=
  akhmedievShiftedNumer θ X T t x / (akhmedievDenom θ X T t x : ℂ)

lemma akhmedievShiftedBreather_def (θ X T t x : ℝ) :
    akhmedievShiftedBreather θ X T t x =
      akhmedievShiftedNumer θ X T t x / (akhmedievDenom θ X T t x : ℂ) := by rfl

@[simp, grind =] lemma akhmedievShiftedBreather_zero_angle (X T t x : ℝ) :
    akhmedievShiftedBreather 0 X T t x = 1 := by
  simp [akhmedievShiftedBreather_def]

/-- Space-time Akhmediev breather profile
$u_{\mathrm{AB}}(\theta, X, T; t, x) = e^{2 i t} \tilde{u}_{\mathrm{AB}}$. -/
def akhmedievBreather (θ X T t x : ℝ) : ℂ :=
  Complex.exp (2 * Complex.I * t) * akhmedievShiftedBreather θ X T t x

lemma akhmedievBreather_def (θ X T t x : ℝ) :
    akhmedievBreather θ X T t x =
      Complex.exp (2 * Complex.I * t) * akhmedievShiftedBreather θ X T t x := by rfl

@[simp, grind =] lemma akhmedievBreather_zero_angle (X T t x : ℝ) :
    akhmedievBreather 0 X T t x = Complex.exp (2 * Complex.I * t) := by
  simp [akhmedievBreather_def]

/-- Explicit quotient representation of `PDE.akhmedievBreather`. -/
theorem akhmedievBreather_eq (θ X T t x : ℝ) :
    akhmedievBreather θ X T t x = Complex.exp (2 * Complex.I * t) *
      (((Real.cos (2 * θ) * Real.cosh (akhmedievGrowth θ * (t - T)) : ℝ) +
        Complex.I * (Real.sin (2 * θ) * Real.sinh (akhmedievGrowth θ * (t - T)) : ℝ) +
        (Real.sin θ * Real.cos (akhmedievWavenumber θ * (x - X)) : ℝ)) /
        (akhmedievDenom θ X T t x : ℂ)) := by rfl

/-! ### Strict denominator positivity, sharpness, smoothness, and symmetries -/

/-- Uniform lower bound $1 - |\sin\theta| \le D_{\mathrm{AB}}(\theta, X, T; t, x)$ on
$\mathbb{R}^2$. -/
theorem one_sub_abs_sin_le_akhmedievDenom (θ X T t x : ℝ) :
    1 - |Real.sin θ| ≤ akhmedievDenom θ X T t x := by
  rw [akhmedievDenom_def]
  have hcos : Real.sin θ * Real.cos (akhmedievWavenumber θ * (x - X)) ≤ |Real.sin θ| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
  linarith [Real.one_le_cosh (akhmedievGrowth θ * (t - T))]

private lemma cos_eq_zero_of_sin_sq_eq_one {θ : ℝ} (h : Real.sin θ ^ 2 = 1) :
    Real.cos θ = 0 :=
  sq_eq_zero_iff.mp (by linear_combination Real.sin_sq_add_cos_sq θ - h)

private lemma akhmedievDenom_of_cos_eq_zero {θ : ℝ} (hcos : Real.cos θ = 0)
    (X T t x : ℝ) : akhmedievDenom θ X T t x = 1 - Real.sin θ := by
  rw [akhmedievDenom_def, akhmedievGrowth_eq_four_sin_cos, akhmedievWavenumber_def, hcos]
  simp

/-- At $\sin\theta = -1$, the Akhmediev breather denominator equals $2$ identically on
$\mathbb{R}^2$. -/
theorem akhmedievDenom_eq_two_of_sin_eq_neg_one {θ : ℝ} (hθ : Real.sin θ = -1)
    (X T t x : ℝ) : akhmedievDenom θ X T t x = 2 := by
  rw [akhmedievDenom_of_cos_eq_zero (cos_eq_zero_of_sin_sq_eq_one (by rw [hθ]; norm_num)), hθ]
  norm_num

/-- Sharpness counterexample: when $\sin\theta = 1$, the Akhmediev breather denominator vanishes
identically across all $(t, x) \in \mathbb{R}^2$. -/
theorem akhmedievDenom_eq_zero_of_sin_eq_one {θ : ℝ} (hθ : Real.sin θ = 1)
    (X T t x : ℝ) : akhmedievDenom θ X T t x = 0 := by
  rw [akhmedievDenom_of_cos_eq_zero (cos_eq_zero_of_sin_sq_eq_one (by rw [hθ]; norm_num)),
    hθ, sub_self]

@[simp, grind =] lemma akhmedievDenom_pi_div_two (X T t x : ℝ) :
    akhmedievDenom (Real.pi / 2) X T t x = 0 :=
  akhmedievDenom_eq_zero_of_sin_eq_one Real.sin_pi_div_two X T t x

/-- Strict space-time positivity $D_{\mathrm{AB}}(\theta, X, T; t, x) > 0$ whenever
$\sin\theta \neq 1$. -/
theorem akhmedievDenom_pos {θ : ℝ} (hθ : Real.sin θ ≠ 1) (X T t x : ℝ) :
    0 < akhmedievDenom θ X T t x := by
  by_cases hneg : Real.sin θ = -1
  · rw [akhmedievDenom_eq_two_of_sin_eq_neg_one hneg]; exact zero_lt_two
  · have habs : |Real.sin θ| < 1 := abs_lt.mpr
      ⟨lt_of_le_of_ne (Real.neg_one_le_sin θ) (Ne.symm hneg),
        lt_of_le_of_ne (Real.sin_le_one θ) hθ⟩
    linarith [one_sub_abs_sin_le_akhmedievDenom θ X T t x]

/-- Nonvanishing of `PDE.akhmedievDenom` whenever $\sin\theta \neq 1$. -/
theorem akhmedievDenom_ne_zero {θ : ℝ} (hθ : Real.sin θ ≠ 1) (X T t x : ℝ) :
    akhmedievDenom θ X T t x ≠ 0 := (akhmedievDenom_pos hθ X T t x).ne'

/-- Joint $C^\infty(\mathbb{R}^2, \mathbb{C})$ smoothness of `PDE.akhmedievShiftedBreather`
whenever $\sin\theta \neq 1$. -/
theorem contDiff_uncurry_akhmedievShiftedBreather {θ : ℝ} (hθ : Real.sin θ ≠ 1) (X T : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (akhmedievShiftedBreather θ X T)) := by
  have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ akhmedievGrowth θ * (p.1 - T)) :=
    contDiff_const.mul (contDiff_fst.sub contDiff_const)
  have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ akhmedievWavenumber θ * (p.2 - X)) :=
    contDiff_const.mul (contDiff_snd.sub contDiff_const)
  have hden : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ akhmedievDenom θ X T p.1 p.2) :=
    (Real.contDiff_cosh.comp h1).sub (contDiff_const.mul (Real.contDiff_cos.comp h2))
  have hc1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      ((Real.cos (2 * θ) * Real.cosh (akhmedievGrowth θ * (p.1 - T)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_cosh.comp h1))
  have hc2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      Complex.I * ((Real.sin (2 * θ) * Real.sinh (akhmedievGrowth θ * (p.1 - T)) : ℝ) : ℂ)) :=
    contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sinh.comp h1)))
  have hc3 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      ((Real.sin θ * Real.cos (akhmedievWavenumber θ * (p.2 - X)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_cos.comp h2))
  rw [show Function.uncurry (akhmedievShiftedBreather θ X T) =
      fun p : ℝ × ℝ ↦ (akhmedievDenom θ X T p.1 p.2)⁻¹ • akhmedievShiftedNumer θ X T p.1 p.2 by
    ext p; rw [Function.uncurry_apply_pair, akhmedievShiftedBreather_def, Complex.real_smul,
      Complex.ofReal_inv, div_eq_inv_mul]]
  exact (hden.inv (fun p ↦ akhmedievDenom_ne_zero hθ X T p.1 p.2)).smul ((hc1.add hc2).add hc3)

/-- Joint $C^\infty(\mathbb{R}^2, \mathbb{C})$ smoothness of `PDE.akhmedievBreather` whenever
$\sin\theta \neq 1$. -/
theorem contDiff_uncurry_akhmedievBreather {θ : ℝ} (hθ : Real.sin θ ≠ 1) (X T : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (akhmedievBreather θ X T)) := by
  have hexp : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Complex.exp (2 * Complex.I * p.1)) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
    Complex.exp (2 * Complex.I * p.1) * Function.uncurry (akhmedievShiftedBreather θ X T) p)
  exact hexp.mul (contDiff_uncurry_akhmedievShiftedBreather hθ X T)

/-- Spatial $C^\infty(\mathbb{R}, \mathbb{C})$ smoothness of `PDE.akhmedievShiftedBreather` at
each time $t$ whenever $\sin\theta \neq 1$. -/
theorem contDiff_akhmedievShiftedBreather_space {θ : ℝ} (hθ : Real.sin θ ≠ 1) (X T t : ℝ) :
    ContDiff ℝ ⊤ (akhmedievShiftedBreather θ X T t) := by
  change ContDiff ℝ ⊤ (fun x : ℝ ↦ Function.uncurry (akhmedievShiftedBreather θ X T) (t, x))
  exact (contDiff_uncurry_akhmedievShiftedBreather hθ X T).comp (contDiff_const.prodMk contDiff_id)

/-- Spatial $C^\infty(\mathbb{R}, \mathbb{C})$ smoothness of `PDE.akhmedievBreather` at each
time $t$ whenever $\sin\theta \neq 1$. -/
theorem contDiff_akhmedievBreather_space {θ : ℝ} (hθ : Real.sin θ ≠ 1) (X T t : ℝ) :
    ContDiff ℝ ⊤ (akhmedievBreather θ X T t) := by
  change ContDiff ℝ ⊤ (fun x : ℝ ↦ Function.uncurry (akhmedievBreather θ X T) (t, x))
  exact (contDiff_uncurry_akhmedievBreather hθ X T).comp (contDiff_const.prodMk contDiff_id)

/-- Reflection symmetry of `PDE.akhmedievShiftedBreather` across the spatial center $X$. -/
theorem akhmedievShiftedBreather_sub_eq_add (θ X T t y : ℝ) :
    akhmedievShiftedBreather θ X T t (X - y) = akhmedievShiftedBreather θ X T t (X + y) := by
  simp only [akhmedievShiftedBreather_def, akhmedievShiftedNumer_def, akhmedievDenom_def,
    show akhmedievWavenumber θ * (X - y - X) = -(akhmedievWavenumber θ * (X + y - X)) by ring,
    Real.cos_neg]

/-- Reflection symmetry of `PDE.akhmedievBreather` across the spatial center $X$. -/
theorem akhmedievBreather_sub_eq_add (θ X T t y : ℝ) :
    akhmedievBreather θ X T t (X - y) = akhmedievBreather θ X T t (X + y) := by
  rw [akhmedievBreather_def, akhmedievBreather_def, akhmedievShiftedBreather_sub_eq_add]

@[simp, grind =] lemma akhmedievShiftedBreather_zero_neg (θ T t x : ℝ) :
    akhmedievShiftedBreather θ 0 T t (-x) = akhmedievShiftedBreather θ 0 T t x := by
  simpa using akhmedievShiftedBreather_sub_eq_add θ 0 T t x

@[simp, grind =] lemma akhmedievBreather_zero_neg (θ T t x : ℝ) :
    akhmedievBreather θ 0 T t (-x) = akhmedievBreather θ 0 T t x := by
  simpa using akhmedievBreather_sub_eq_add θ 0 T t x

/-- Positivity of the fundamental spatial period $L(\phi) = \pi / \cos\phi$ for
$0 < \phi < \pi / 2$. -/
theorem akhmedievPeriod_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    0 < Real.pi / Real.cos φ :=
  div_pos Real.pi_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩)

/-- Spatial periodicity of `PDE.akhmedievShiftedBreather` with period $\pi / \cos\theta$
whenever $\cos\theta \neq 0$. -/
theorem periodic_akhmedievShiftedBreather {θ : ℝ} (hcos : Real.cos θ ≠ 0) (X T t : ℝ) :
    Function.Periodic (akhmedievShiftedBreather θ X T t) (Real.pi / Real.cos θ) := fun x ↦ by
  have harg : akhmedievWavenumber θ * (x + Real.pi / Real.cos θ - X) =
      akhmedievWavenumber θ * (x - X) + 2 * Real.pi := by
    rw [akhmedievWavenumber_def]; field_simp [hcos]; ring
  simp only [akhmedievShiftedBreather_def, akhmedievShiftedNumer_def, akhmedievDenom_def, harg,
    Real.cos_add_two_pi]

/-- Spatial periodicity of `PDE.akhmedievBreather` with period $\pi / \cos\theta$ whenever
$\cos\theta \neq 0$. -/
theorem periodic_akhmedievBreather {θ : ℝ} (hcos : Real.cos θ ≠ 0) (X T t : ℝ) :
    Function.Periodic (akhmedievBreather θ X T t) (Real.pi / Real.cos θ) := fun x ↦ by
  rw [akhmedievBreather_def, akhmedievBreather_def,
    periodic_akhmedievShiftedBreather hcos X T t x]

/-- Integer-multiple spatial period invariance of `PDE.akhmedievBreather` in $x$. -/
theorem akhmedievBreather_add_int_mul_period_right {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (X T t x : ℝ) (m : ℤ) :
    akhmedievBreather θ X T t (x + m * (Real.pi / Real.cos θ)) = akhmedievBreather θ X T t x :=
  (periodic_akhmedievBreather hcos X T t).int_mul m x

/-- Integer-multiple period shift invariance of `PDE.akhmedievBreather` in the center $X$. -/
theorem akhmedievBreather_add_int_mul_period {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (X T t x : ℝ) (m : ℤ) :
    akhmedievBreather θ (X + m * (Real.pi / Real.cos θ)) T t x = akhmedievBreather θ X T t x := by
  have harg : akhmedievWavenumber θ * (x - (X + m * (Real.pi / Real.cos θ))) =
      akhmedievWavenumber θ * (x - X) - m * (2 * Real.pi) := by
    rw [akhmedievWavenumber_def]; field_simp [hcos]; ring
  simp only [akhmedievBreather_eq, akhmedievDenom_def, harg, Real.cos_sub_int_mul_two_pi]

/-- Rogue-wave peak evaluation of `PDE.akhmedievShiftedBreather` at $(t, x) = (T, X)$. -/
theorem akhmedievShiftedBreather_at_peak {θ : ℝ} (hθ : Real.sin θ ≠ 1) (X T : ℝ) :
    akhmedievShiftedBreather θ X T T X = ((1 + 2 * Real.sin θ : ℝ) : ℂ) := by
  have hne : (1 - Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hθ.symm
  have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul']; linear_combination Real.sin_sq_add_cos_sq θ
  rw [akhmedievShiftedBreather_def, akhmedievDenom_at_peak, show akhmedievShiftedNumer θ X T T X =
      (1 - Real.sin θ : ℂ) * ((1 + 2 * Real.sin θ : ℝ) : ℂ) by
    rw [akhmedievShiftedNumer_def]
    simp only [sub_self, mul_zero, Real.cosh_zero, Real.sinh_zero, Real.cos_zero, mul_one,
      Complex.ofReal_zero, add_zero, hcos2, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]; ring,
    Complex.ofReal_sub, Complex.ofReal_one, mul_div_cancel_left₀ _ hne]

/-- Rogue-wave peak evaluation $u_{\mathrm{AB}}(\theta, X, T; T, X) = e^{2 i T}(1 + 2\sin\theta)$
whenever $\sin\theta \neq 1$. -/
theorem akhmedievBreather_at_peak {θ : ℝ} (hθ : Real.sin θ ≠ 1) (X T : ℝ) :
    akhmedievBreather θ X T T X =
      Complex.exp (2 * Complex.I * T) * ((1 + 2 * Real.sin θ : ℝ) : ℂ) := by
  rw [akhmedievBreather_def, akhmedievShiftedBreather_at_peak hθ]

/-- Rogue-wave peak modulus $\|u_{\mathrm{AB}}(\theta, X, T; T, X)\| = |1 + 2\sin\theta|$
whenever $\sin\theta \neq 1$. -/
theorem norm_akhmedievBreather_at_peak {θ : ℝ} (hθ : Real.sin θ ≠ 1) (X T : ℝ) :
    ‖akhmedievBreather θ X T T X‖ = |1 + 2 * Real.sin θ| := by
  rw [akhmedievBreather_at_peak hθ, norm_mul,
    show (2 * Complex.I * (T : ℂ)) = ((2 * T : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Concrete rogue-wave witness at $\theta = \pi / 6$, where the peak amplitude reaches twice the
unit Stokes background. -/
theorem norm_akhmedievBreather_pi_div_six_at_peak (X T : ℝ) :
    ‖akhmedievBreather (Real.pi / 6) X T T X‖ = 2 := by
  rw [norm_akhmedievBreather_at_peak (by rw [Real.sin_pi_div_six]; norm_num), Real.sin_pi_div_six]
  norm_num

/-! ### Exact focusing cubic NLS solution property -/

private def akhmedievSpatialConst (θ T t : ℝ) : ℂ :=
  (((1 + Real.cos (2 * θ)) * Real.cosh (akhmedievGrowth θ * (t - T)) : ℝ) : ℂ) +
    Complex.I * ((Real.sin (2 * θ) * Real.sinh (akhmedievGrowth θ * (t - T)) : ℝ) : ℂ)

private lemma akhmedievShiftedBreather_eq_neg_one_add {θ : ℝ} (hθ : Real.sin θ ≠ 1)
    (X T t x : ℝ) :
    akhmedievShiftedBreather θ X T t x =
      -1 + akhmedievSpatialConst θ T t * (((akhmedievDenom θ X T t x)⁻¹ : ℝ) : ℂ) := by
  have hd : (akhmedievDenom θ X T t x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (akhmedievDenom_ne_zero hθ X T t x)
  rw [akhmedievShiftedBreather_def, akhmedievSpatialConst, Complex.ofReal_inv]
  field_simp [hd]
  simp only [akhmedievShiftedNumer_def, akhmedievDenom_def,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]; ring

private lemma hasDerivAt_akhmedievDenom_space (θ X T t x : ℝ) :
    HasDerivAt (akhmedievDenom θ X T t)
      (akhmedievWavenumber θ * Real.sin θ * Real.sin (akhmedievWavenumber θ * (x - X))) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ akhmedievWavenumber θ * (y - X))
      (akhmedievWavenumber θ) x := by
    simpa [mul_one] using ((hasDerivAt_id x).sub_const X).const_mul (akhmedievWavenumber θ)
  exact ((hasDerivAt_const x (Real.cosh (akhmedievGrowth θ * (t - T)))).fun_sub
    (((Real.hasDerivAt_cos _).comp x harg).const_mul (Real.sin θ))).congr_deriv (by ring)

private lemma hasDerivAt_akhmedievDenom_space_deriv (θ X x : ℝ) :
    HasDerivAt (fun y : ℝ ↦
        akhmedievWavenumber θ * Real.sin θ * Real.sin (akhmedievWavenumber θ * (y - X)))
      (akhmedievWavenumber θ ^ 2 * Real.sin θ * Real.cos (akhmedievWavenumber θ * (x - X))) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ akhmedievWavenumber θ * (y - X))
      (akhmedievWavenumber θ) x := by
    simpa [mul_one] using ((hasDerivAt_id x).sub_const X).const_mul (akhmedievWavenumber θ)
  exact (((Real.hasDerivAt_sin _).comp x harg).const_mul
    (akhmedievWavenumber θ * Real.sin θ)).congr_deriv (by ring)

private lemma iteratedDeriv_two_akhmedievShiftedBreather {θ : ℝ} (hθ : Real.sin θ ≠ 1)
    (X T t x : ℝ) :
    iteratedDeriv 2 (akhmedievShiftedBreather θ X T t) x = akhmedievSpatialConst θ T t *
      (((2 * (akhmedievWavenumber θ * Real.sin θ *
            Real.sin (akhmedievWavenumber θ * (x - X))) ^ 2 -
          akhmedievDenom θ X T t x * (akhmedievWavenumber θ ^ 2 * Real.sin θ *
            Real.cos (akhmedievWavenumber θ * (x - X)))) /
        akhmedievDenom θ X T t x ^ 3 : ℝ) : ℂ) := by
  let d := akhmedievDenom θ X T t
  let d₁ := fun y ↦ akhmedievWavenumber θ * Real.sin θ * Real.sin (akhmedievWavenumber θ * (y - X))
  have hd_ne : ∀ y, d y ≠ 0 := fun y ↦ akhmedievDenom_ne_zero hθ X T t y
  have hfirst : ∀ y, HasDerivAt (akhmedievShiftedBreather θ X T t)
      (akhmedievSpatialConst θ T t * ((-d₁ y / d y ^ 2 : ℝ) : ℂ)) y := fun y ↦ by
    have hinv : HasDerivAt (fun z ↦ (d z)⁻¹) (-d₁ y / d y ^ 2) y :=
      ((hasDerivAt_akhmedievDenom_space θ X T t y).fun_inv (hd_ne y)).congr_deriv (by ring)
    have hc := ((hasDerivAt_const y (-1 : ℂ)).fun_add
      (hinv.ofReal_comp.const_mul (akhmedievSpatialConst θ T t))).congr_deriv (zero_add _)
    rwa [← funext (akhmedievShiftedBreather_eq_neg_one_add hθ X T t)] at hc
  have hd_x := hasDerivAt_akhmedievDenom_space θ X T t x
  have hd_sq : HasDerivAt (fun y ↦ d y ^ 2) (2 * d x * d₁ x) x := by
    simpa only [sq] using (hd_x.fun_mul hd_x).congr_deriv (by ring)
  have hquot : HasDerivAt (fun y ↦ -d₁ y / d y ^ 2)
      ((2 * d₁ x ^ 2 - d x * (akhmedievWavenumber θ ^ 2 * Real.sin θ *
        Real.cos (akhmedievWavenumber θ * (x - X)))) / d x ^ 3) x :=
    ((hasDerivAt_akhmedievDenom_space_deriv θ X x).fun_neg.fun_div hd_sq
      (pow_ne_zero 2 (hd_ne x))).congr_deriv (by have hdx := hd_ne x; field_simp [hdx]; ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun y ↦ (hfirst y).deriv,
    (hquot.ofReal_comp.const_mul (akhmedievSpatialConst θ T t)).deriv]

private lemma hasDerivAt_akhmedievShiftedBreather_time {θ : ℝ} (hθ : Real.sin θ ≠ 1)
    (X T t x : ℝ) :
    HasDerivAt (fun s ↦ akhmedievShiftedBreather θ X T s x)
      (((((akhmedievGrowth θ * Real.cos (2 * θ) *
              Real.sinh (akhmedievGrowth θ * (t - T)) : ℝ) : ℂ) +
            Complex.I * ((akhmedievGrowth θ * Real.sin (2 * θ) *
              Real.cosh (akhmedievGrowth θ * (t - T)) : ℝ) : ℂ)) *
          (akhmedievDenom θ X T t x : ℂ) -
        akhmedievShiftedNumer θ X T t x *
          ((akhmedievGrowth θ * Real.sinh (akhmedievGrowth θ * (t - T)) : ℝ) : ℂ)) /
        (akhmedievDenom θ X T t x : ℂ) ^ 2) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ akhmedievGrowth θ * (s - T)) (akhmedievGrowth θ) t := by
    simpa [mul_one] using ((hasDerivAt_id t).sub_const T).const_mul (akhmedievGrowth θ)
  have hch := (Real.hasDerivAt_cosh _).comp t harg
  have hsh := (Real.hasDerivAt_sinh _).comp t harg
  have hd_real := (hch.fun_sub (hasDerivAt_const t
    (Real.sin θ * Real.cos (akhmedievWavenumber θ * (x - X))))).congr_deriv
    (show _ = akhmedievGrowth θ * Real.sinh (akhmedievGrowth θ * (t - T)) by ring)
  have hn1 := (hch.const_mul (Real.cos (2 * θ))).ofReal_comp.congr_deriv
    (show _ = (((akhmedievGrowth θ * Real.cos (2 * θ) *
      Real.sinh (akhmedievGrowth θ * (t - T)) : ℝ)) : ℂ) by simp only [Complex.ofReal_mul]; ring)
  have hn2 := ((hsh.const_mul (Real.sin (2 * θ))).ofReal_comp.const_mul Complex.I).congr_deriv
    (show _ = Complex.I * (((akhmedievGrowth θ * Real.sin (2 * θ) *
      Real.cosh (akhmedievGrowth θ * (t - T)) : ℝ)) : ℂ) by simp only [Complex.ofReal_mul]; ring)
  exact (((hn1.fun_add hn2).fun_add (hasDerivAt_const t
    ((Real.sin θ * Real.cos (akhmedievWavenumber θ * (x - X)) : ℝ) : ℂ))).congr_deriv
    (add_zero _)).fun_div hd_real.ofReal_comp
    (Complex.ofReal_ne_zero.mpr (akhmedievDenom_ne_zero hθ X T t x))

private lemma akhmediev_nls_numerator_eq_zero {s c ch sh cx sx : ℝ}
    (hc2 : c ^ 2 = 1 - s ^ 2) (hsh2 : sh ^ 2 = ch ^ 2 - 1) (hsx2 : sx ^ 2 = 1 - cx ^ 2) :
    let D : ℝ := ch - s * cx
    let N : ℂ := (((1 - 2 * s ^ 2) * ch + s * cx : ℝ) : ℂ) + Complex.I * ((2 * s * c * sh : ℝ) : ℂ)
    let C : ℂ := ((2 * (1 - s ^ 2) * ch : ℝ) : ℂ) + Complex.I * ((2 * s * c * sh : ℝ) : ℂ)
    let Nt : ℂ := ((4 * s * c * (1 - 2 * s ^ 2) * sh : ℝ) : ℂ) +
      Complex.I * ((8 * s ^ 2 * c ^ 2 * ch : ℝ) : ℂ)
    Complex.I * (D : ℂ) * (Nt * (D : ℂ) - N * ((4 * s * c * sh : ℝ) : ℂ)) +
      C * (((2 * (2 * c * s * sx) ^ 2 - D * (4 * c ^ 2 * s * cx)) : ℝ) : ℂ) +
      (((2 * ((((1 - 2 * s ^ 2) * ch + s * cx) ^ 2 + (2 * s * c * sh) ^ 2) - D ^ 2)) : ℝ) : ℂ) *
        N = 0 := by
  intro D N C Nt
  apply Complex.ext
  · simp only [D, N, C, Nt, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re]
    ring_nf; rw [hc2, hsh2, hsx2]; ring
  · simp only [D, N, C, Nt, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_im]
    ring_nf
    rw [show c ^ 3 = c * c ^ 2 by ring, show sh ^ 3 = sh * sh ^ 2 by ring, hc2, hsh2, hsx2]; ring

/-- The background-shifted Akhmediev breather solves the focusing cubic NLS equation
$i\,\partial_t \tilde{u} + \partial_x^2 \tilde{u} + 2(|\tilde{u}|^2 - 1)\tilde{u} = 0$ on
$\mathbb{R}^2$ whenever $\sin\theta \neq 1$. -/
theorem isNLSSolution_akhmedievShiftedBreather {θ : ℝ} (hθ : Real.sin θ ≠ 1) (X T : ℝ) :
    IsNLSSolution 2 (fun s ↦ s - 1) (akhmedievShiftedBreather θ X T) := by
  refine isNLSSolution_iff.mpr ⟨fun t x ↦
    (hasDerivAt_akhmedievShiftedBreather_time hθ X T t x).differentiableAt,
    fun t ↦ (contDiff_akhmedievShiftedBreather_space hθ X T t).of_le le_top, fun t x ↦ ?_⟩
  rw [(hasDerivAt_akhmedievShiftedBreather_time hθ X T t x).deriv,
    iteratedDeriv_two_akhmedievShiftedBreather hθ X T t x]
  have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linear_combination Real.sin_sq_add_cos_sq θ
  have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul']; linear_combination Real.sin_sq_add_cos_sq θ
  have hsh2 : Real.sinh (akhmedievGrowth θ * (t - T)) ^ 2 =
      Real.cosh (akhmedievGrowth θ * (t - T)) ^ 2 - 1 := by
    linear_combination -(Real.cosh_sq_sub_sinh_sq (akhmedievGrowth θ * (t - T)))
  have hsx2 : Real.sin (akhmedievWavenumber θ * (x - X)) ^ 2 =
      1 - Real.cos (akhmedievWavenumber θ * (x - X)) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (akhmedievWavenumber θ * (x - X))
  have hd_cplx : (akhmedievDenom θ X T t x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (akhmedievDenom_ne_zero hθ X T t x)
  have hnorm_sq : ‖akhmedievShiftedBreather θ X T t x‖ ^ 2 =
      (((1 - 2 * Real.sin θ ^ 2) * Real.cosh (akhmedievGrowth θ * (t - T)) +
        Real.sin θ * Real.cos (akhmedievWavenumber θ * (x - X))) ^ 2 +
        (2 * Real.sin θ * Real.cos θ * Real.sinh (akhmedievGrowth θ * (t - T))) ^ 2) /
        akhmedievDenom θ X T t x ^ 2 := by
    rw [akhmedievShiftedBreather_def, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp only [akhmedievShiftedNumer_def, hcos2, Real.sin_two_mul, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im]; ring
  rw [hnorm_sq, akhmedievShiftedBreather_def]
  have hpoly := akhmediev_nls_numerator_eq_zero hc2 hsh2 hsx2
  dsimp only at hpoly
  refine ((mul_eq_zero (a := (akhmedievDenom θ X T t x : ℂ) ^ 3)).mp ?_).resolve_left
    (pow_ne_zero 3 hd_cplx)
  rw [← hpoly]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [hd_cplx]
  simp only [akhmedievSpatialConst, akhmedievShiftedNumer_def, akhmedievDenom_def,
    akhmedievGrowth_eq_four_sin_cos, akhmedievWavenumber_def, hcos2, Real.sin_two_mul,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]; ring

/-- The Akhmediev breather $u_{\mathrm{AB}}(\theta, X, T)$ is a global classical solution of the
focusing cubic NLS equation $i\,\partial_t u + \partial_x^2 u + 2 |u|^2 u = 0$ whenever
$\sin\theta \neq 1$. -/
theorem isNLSSolution_akhmedievBreather {θ : ℝ} (hθ : Real.sin θ ≠ 1) (X T : ℝ) :
    IsNLSSolution 2 id (akhmedievBreather θ X T) := by
  obtain ⟨hdiff, hspace, hpde⟩ :=
    isNLSSolution_iff.mp (isNLSSolution_akhmedievShiftedBreather hθ X T)
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * Complex.I * s))
      (2 * Complex.I * Complex.exp (2 * Complex.I * t)) t := fun t ↦ by
    simpa [mul_comm, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Complex.I)).cexp
  refine isNLSSolution_iff.mpr ⟨fun t x ↦ ((hexp_deriv t).fun_mul
    (hdiff t x).hasDerivAt).differentiableAt, fun t ↦ contDiff_const.mul (hspace t), fun t x ↦ ?_⟩
  have ht_eq : deriv (fun s ↦ akhmedievBreather θ X T s x) t =
      2 * Complex.I * Complex.exp (2 * Complex.I * t) * akhmedievShiftedBreather θ X T t x +
        Complex.exp (2 * Complex.I * t) * deriv (fun s ↦ akhmedievShiftedBreather θ X T s x) t :=
    ((hexp_deriv t).fun_mul (hdiff t x).hasDerivAt).deriv
  have hd1 : deriv (akhmedievBreather θ X T t) = fun y ↦
      Complex.exp (2 * Complex.I * t) * iteratedDeriv 1 (akhmedievShiftedBreather θ X T t) y := by
    ext y; rw [iteratedDeriv_one]; exact deriv_const_mul _ ((hspace t).differentiable (by decide) y)
  have hx_eq : iteratedDeriv 2 (akhmedievBreather θ X T t) x =
      Complex.exp (2 * Complex.I * t) * iteratedDeriv 2 (akhmedievShiftedBreather θ X T t) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1,
      deriv_const_mul _ ((hspace t).differentiable_iteratedDeriv 1 (by decide) x),
      ← iteratedDeriv_succ]
  have hnorm : ‖akhmedievBreather θ X T t x‖ = ‖akhmedievShiftedBreather θ X T t x‖ := by
    rw [akhmedievBreather_def, norm_mul,
      show (2 * Complex.I * (t : ℂ)) = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  change Complex.I * deriv (fun s ↦ akhmedievBreather θ X T s x) t +
    iteratedDeriv 2 (akhmedievBreather θ X T t) x +
    ((2 * ‖akhmedievBreather θ X T t x‖ ^ 2 : ℝ) : ℂ) * akhmedievBreather θ X T t x = 0
  rw [ht_eq, hx_eq, hnorm, akhmedievBreather_def]
  have hmul := congrArg (Complex.exp (2 * Complex.I * t) * ·) (hpde t x)
  simp only [mul_zero, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
    Complex.ofReal_one] at hmul ⊢
  linear_combination
    hmul + 2 * Complex.exp (2 * Complex.I * t) * akhmedievShiftedBreather θ X T t x * Complex.I_sq

/-! ### Exponential homoclinic localization as $t \to \pm\infty$ -/

private lemma akhmedievShiftedBreather_time_reflect (θ X T t x : ℝ) :
    akhmedievShiftedBreather θ X T (2 * T - t) x =
      starRingEnd ℂ (akhmedievShiftedBreather θ X T t x) := by
  rw [akhmedievShiftedBreather_def, akhmedievShiftedBreather_def, map_div₀, Complex.conj_ofReal,
    akhmedievDenom_def, akhmedievDenom_def, akhmedievShiftedNumer_def, akhmedievShiftedNumer_def,
    show akhmedievGrowth θ * (2 * T - t - T) = -(akhmedievGrowth θ * (t - T)) by ring,
    Real.cosh_neg, Real.sinh_neg]
  congr 1; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul,
    Complex.ofReal_neg]; ring

private lemma sin_lt_one_of_mem_Ioo {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    Real.sin θ < 1 := by
  have hc : 0 < Real.cos θ ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩)
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_le_one θ]

/-- Exponential forward-time localization of the background-shifted Akhmediev breather to
$e^{2 i \theta}$ for $t \ge T$ and $0 < \theta < \pi / 2$. -/
theorem norm_akhmedievShiftedBreather_sub_pos_le {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (X : ℝ) {T t : ℝ} (ht : T ≤ t) (x : ℝ) :
    ‖akhmedievShiftedBreather θ X T t x - Complex.exp (2 * Complex.I * θ)‖ ≤
      4 / (1 - Real.sin θ) * Real.exp (-akhmedievGrowth θ * (t - T)) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith)
  have hsin_lt : Real.sin θ < 1 := sin_lt_one_of_mem_Ioo hθ₀ hθ₁
  have h1s_pos : 0 < 1 - Real.sin θ := sub_pos.mpr hsin_lt
  have hd_pos : 0 < akhmedievDenom θ X T t x := akhmedievDenom_pos hsin_lt.ne X T t x
  let τ := akhmedievGrowth θ * (t - T)
  have hτ_nonneg : 0 ≤ τ := mul_nonneg (akhmedievGrowth_pos hθ₀ hθ₁).le (sub_nonneg.mpr ht)
  have hnum_split : akhmedievShiftedNumer θ X T t x -
      Complex.exp (2 * Complex.I * θ) * (akhmedievDenom θ X T t x : ℂ) =
      -Complex.I * ((Real.sin (2 * θ) * Real.exp (-τ) : ℝ) : ℂ) +
        ((Real.sin (2 * θ) * Real.cos (akhmedievWavenumber θ * (x - X)) : ℝ) : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) := by
    have hhyp : Real.cosh (akhmedievGrowth θ * (t - T)) -
        Real.sinh (akhmedievGrowth θ * (t - T)) = Real.exp (-(akhmedievGrowth θ * (t - T))) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hc2 : 1 + Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 := by rw [Real.cos_two_mul]; ring
    rw [akhmedievShiftedNumer_def, akhmedievDenom_def,
      show (2 * Complex.I * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.add_im,
        Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      linear_combination (Real.sin θ * Real.cos (akhmedievWavenumber θ * (x - X))) * hc2 -
        (Real.cos θ * Real.cos (akhmedievWavenumber θ * (x - X))) * Real.sin_two_mul θ
    · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.add_im, Complex.sub_im,
        Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      dsimp only [τ]; linear_combination -Real.sin (2 * θ) * hhyp
  have hsin2_nonneg : 0 ≤ Real.sin (2 * θ) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hnum_le : ‖akhmedievShiftedNumer θ X T t x -
      Complex.exp (2 * Complex.I * θ) * (akhmedievDenom θ X T t x : ℂ)‖ ≤ 2 := by
    rw [hnum_split]
    have hb1 : ‖-Complex.I * ((Real.sin (2 * θ) * Real.exp (-τ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hsin2_nonneg (Real.exp_pos _).le)]
      nlinarith [Real.sin_le_one (2 * θ), Real.exp_pos (-τ),
        Real.exp_le_one_iff.mpr (by linarith : -τ ≤ 0)]
    have hb2 : ‖((Real.sin (2 * θ) * Real.cos (akhmedievWavenumber θ * (x - X)) : ℝ) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg hsin2_nonneg]
      nlinarith [Real.sin_le_one (2 * θ), abs_nonneg (Real.cos (akhmedievWavenumber θ * (x - X))),
        Real.abs_cos_le_one (akhmedievWavenumber θ * (x - X))]
    exact (norm_add_le _ _).trans (by linarith)
  have hd_ge : (1 - Real.sin θ) / 2 * Real.exp τ ≤ akhmedievDenom θ X T t x := by
    have h1 : (1 - Real.sin θ) * Real.cosh τ ≤ akhmedievDenom θ X T t x := by
      rw [akhmedievDenom_def]
      have hcos_le := mul_le_of_le_one_right hsin_pos.le
        (Real.cos_le_one (akhmedievWavenumber θ * (x - X)))
      have hch_ge := le_mul_of_one_le_right hsin_pos.le (Real.one_le_cosh τ)
      dsimp only [τ] at hch_ge ⊢; linarith
    have h2 : Real.exp τ / 2 ≤ Real.cosh τ := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-τ)]
    exact (by ring : (1 - Real.sin θ) / 2 * Real.exp τ =
      (1 - Real.sin θ) * (Real.exp τ / 2)).trans_le
      ((mul_le_mul_of_nonneg_left h2 h1s_pos.le).trans h1)
  rw [show akhmedievShiftedBreather θ X T t x - Complex.exp (2 * Complex.I * θ) =
      (akhmedievShiftedNumer θ X T t x -
        Complex.exp (2 * Complex.I * θ) * (akhmedievDenom θ X T t x : ℂ)) /
        (akhmedievDenom θ X T t x : ℂ) by
    rw [akhmedievShiftedBreather_def, sub_div,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hd_pos.ne')],
    norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
  refine (div_le_div₀ zero_le_two hnum_le (mul_pos (half_pos h1s_pos) (Real.exp_pos τ))
    hd_ge).trans_eq ?_
  dsimp only [τ]
  rw [show -akhmedievGrowth θ * (t - T) = -(akhmedievGrowth θ * (t - T)) by ring, Real.exp_neg]
  field_simp [h1s_pos.ne', (Real.exp_pos (akhmedievGrowth θ * (t - T))).ne']; ring

/-- Exponential backward-time localization of the background-shifted Akhmediev breather to
$e^{-2 i \theta}$ for $t \le T$ and $0 < \theta < \pi / 2$. -/
theorem norm_akhmedievShiftedBreather_sub_neg_le {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (X : ℝ) {T t : ℝ} (ht : t ≤ T) (x : ℝ) :
    ‖akhmedievShiftedBreather θ X T t x - Complex.exp (-2 * Complex.I * θ)‖ ≤
      4 / (1 - Real.sin θ) * Real.exp (akhmedievGrowth θ * (t - T)) := by
  have hconj : akhmedievShiftedBreather θ X T t x - Complex.exp (-2 * Complex.I * θ) =
      starRingEnd ℂ (akhmedievShiftedBreather θ X T (2 * T - t) x -
        Complex.exp (2 * Complex.I * θ)) := by
    rw [map_sub, akhmedievShiftedBreather_time_reflect, RingHomCompTriple.comp_apply,
      RingHom.id_apply, ← Complex.exp_conj]
    congr 1; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
  rw [hconj, RCLike.norm_conj]
  simpa [show -akhmedievGrowth θ * (2 * T - t - T) = akhmedievGrowth θ * (t - T) by ring] using
    norm_akhmedievShiftedBreather_sub_pos_le hθ₀ hθ₁ X (by linarith : T ≤ 2 * T - t) x

/-- Exponential forward-time homoclinic localization of the Akhmediev breather to the
phase-shifted Stokes wave $e^{2 i t + 2 i \theta}$ for $t \ge T$ and $0 < \theta < \pi / 2$. -/
theorem norm_akhmedievBreather_sub_pos_asymptote_le {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (X : ℝ) {T t : ℝ} (ht : T ≤ t) (x : ℝ) :
    ‖akhmedievBreather θ X T t x - Complex.exp (2 * Complex.I * t + 2 * Complex.I * θ)‖ ≤
      4 / (1 - Real.sin θ) * Real.exp (-akhmedievGrowth θ * (t - T)) := by
  rw [akhmedievBreather_def, Complex.exp_add, ← mul_sub, norm_mul,
    show (2 * Complex.I * (t : ℂ)) = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_akhmedievShiftedBreather_sub_pos_le hθ₀ hθ₁ X ht x

/-- Exponential backward-time homoclinic localization of the Akhmediev breather to the
phase-shifted Stokes wave $e^{2 i t - 2 i \theta}$ for $t \le T$ and $0 < \theta < \pi / 2$. -/
theorem norm_akhmedievBreather_sub_neg_asymptote_le {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (X : ℝ) {T t : ℝ} (ht : t ≤ T) (x : ℝ) :
    ‖akhmedievBreather θ X T t x - Complex.exp (2 * Complex.I * t - 2 * Complex.I * θ)‖ ≤
      4 / (1 - Real.sin θ) * Real.exp (akhmedievGrowth θ * (t - T)) := by
  rw [akhmedievBreather_def, show (2 * Complex.I * (t : ℂ) - 2 * Complex.I * θ) =
    2 * Complex.I * t + (-2 * Complex.I * θ) by ring, Complex.exp_add, ← mul_sub, norm_mul,
    show (2 * Complex.I * (t : ℂ)) = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_akhmedievShiftedBreather_sub_neg_le hθ₀ hθ₁ X ht x

end PDE
