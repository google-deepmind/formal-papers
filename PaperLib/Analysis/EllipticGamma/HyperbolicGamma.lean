module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta

/-!
# Ruijsenaars Hyperbolic Gamma Function

This module defines the Ruijsenaars quadratic Bernoulli polynomial
$B_{2,2}(z \mid \omega_1, \omega_2)$, the modular upper-half-plane hyperbolic gamma function
`PaperLib.EllipticGamma.hyperbolicGamma` ($G(z \mid \omega_1, \omega_2)$) and its symmetric pair
product `PaperLib.EllipticGamma.hyperbolicGammaPM`, together with the removable-singularity-free
upper branch `PaperLib.EllipticGamma.hyperbolicGammaUpper` and the symmetric two-half-plane
Barnes--Ruijsenaars hyperbolic gamma function `PaperLib.EllipticGamma.hyperbolicGammaSymm`
($\gamma^{(2)}(z; \omega_1, \omega_2)$) valid for all non-collinear periods
$\mathrm{Im}(\omega_1 / \omega_2) \neq 0$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.EllipticGamma.bernoulliTwoTwo`: quadratic Bernoulli factor
  $B_{2,2}(z \mid \omega_1, \omega_2)$ with `bernoulliTwoTwo_def`, `bernoulliTwoTwo_eq_div_add`,
  `bernoulliTwoTwo_symm`, `bernoulliTwoTwo_sub_sum`, `bernoulliTwoTwo_add_omega₁`,
  `bernoulliTwoTwo_add_omega₂`, `bernoulliTwoTwo_scale`, and conjugation `bernoulliTwoTwo_star`.
* `PaperLib.EllipticGamma.ne_zero_of_div_im_pos`,
  `PaperLib.EllipticGamma.ne_zero_of_div_im_ne_zero`,
  `PaperLib.EllipticGamma.norm_exp_two_pi_I_div_lt_one`,
  `PaperLib.EllipticGamma.norm_exp_neg_two_pi_I_div_lt_one`: period nonvanishing and modular base
  bounds inside the open unit disk when $\mathrm{Im}(\omega_1 / \omega_2) > 0$.
* `PaperLib.EllipticGamma.hyperbolicGamma`, `PaperLib.EllipticGamma.hyperbolicGammaPM`: modular
  upper-half-plane formulation $G(z \mid \omega_1, \omega_2)$ and even product $G_\pm$ with scale
  invariance, reflection law, midpoint square normalization, sine shift equations, and nonvanishing
  criteria.
* `PaperLib.EllipticGamma.hyperbolicGammaUpper`, `PaperLib.EllipticGamma.hyperbolicGammaSymm`:
  removable-singularity upper branch (extended across $0 / 0$ points
  $-b \omega_1 + (a + 1)\omega_2$ by reflection) and symmetric two-half-plane extension
  $\gamma^{(2)}(z; \omega_1, \omega_2)$, with period swap, scale invariance, nonvanishing,
  reflection law, exact midpoint value $1$, complex conjugation, first-order analytic difference
  equations in both periods, dual-sector asymptotics, and direct comparison bridges to
  `PaperLib.EllipticGamma.hyperbolicGamma`.

## References

* S. N. M. Ruijsenaars, *First order analytic difference equations and integrable quantum systems*,
  J. Math. Phys. 38 (1997), 1069–1146.
* S. N. M. Ruijsenaars, *On Barnes' multiple zeta and gamma functions*, Adv. Math. 156 (2000),
  107–132.
* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Topology
open scoped Real

namespace PaperLib.EllipticGamma

/-! ### Quadratic Bernoulli factor $B_{2,2}$ -/

section BernoulliTwoTwo

/-- The Ruijsenaars quadratic Bernoulli polynomial
$B_{2,2}(z \mid \omega_1, \omega_2) = \frac{z^2 - z(\omega_1 + \omega_2)}{\omega_1 \omega_2} +
\frac{(\omega_1 + \omega_2)^2 + \omega_1 \omega_2}{6 \omega_1 \omega_2}$. -/
noncomputable def bernoulliTwoTwo (z ω₁ ω₂ : ℂ) : ℂ :=
  (z ^ 2 - z * (ω₁ + ω₂)) / (ω₁ * ω₂) + ((ω₁ + ω₂) ^ 2 + ω₁ * ω₂) / (6 * (ω₁ * ω₂))

/-- Explicit defining formula for `bernoulliTwoTwo`. -/
theorem bernoulliTwoTwo_def (z ω₁ ω₂ : ℂ) :
    bernoulliTwoTwo z ω₁ ω₂ =
      (z ^ 2 - z * (ω₁ + ω₂)) / (ω₁ * ω₂) + ((ω₁ + ω₂) ^ 2 + ω₁ * ω₂) / (6 * (ω₁ * ω₂)) := by
  rfl

/-- Expanded rational form of `bernoulliTwoTwo` when `ω₁ ≠ 0` and `ω₂ ≠ 0`:
$z^2/(\omega_1\omega_2) - z/\omega_1 - z/\omega_2 + \omega_1/(6\omega_2) + \omega_2/(6\omega_1)
+ 1/2$. -/
theorem bernoulliTwoTwo_eq_div_add (z : ℂ) {ω₁ ω₂ : ℂ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) :
    bernoulliTwoTwo z ω₁ ω₂ =
      z ^ 2 / (ω₁ * ω₂) - z / ω₁ - z / ω₂ + ω₁ / (6 * ω₂) + ω₂ / (6 * ω₁) + 1 / 2 := by
  rw [bernoulliTwoTwo_def]
  field_simp [hω₁, hω₂]
  ring

/-- Symmetry of `bernoulliTwoTwo` under exchanging the two periods `ω₁` and `ω₂`. -/
theorem bernoulliTwoTwo_symm (z ω₁ ω₂ : ℂ) :
    bernoulliTwoTwo z ω₁ ω₂ = bernoulliTwoTwo z ω₂ ω₁ := by
  rw [bernoulliTwoTwo_def, bernoulliTwoTwo_def]
  ring

/-- Reflection invariance `bernoulliTwoTwo (ω₁ + ω₂ - z) ω₁ ω₂ = bernoulliTwoTwo z ω₁ ω₂`. -/
theorem bernoulliTwoTwo_sub_sum (z ω₁ ω₂ : ℂ) :
    bernoulliTwoTwo (ω₁ + ω₂ - z) ω₁ ω₂ = bernoulliTwoTwo z ω₁ ω₂ := by
  rw [bernoulliTwoTwo_def, bernoulliTwoTwo_def]
  ring

/-- Shift identity in the first period `ω₁` for `bernoulliTwoTwo`. -/
theorem bernoulliTwoTwo_add_omega₁ (z : ℂ) {ω₁ ω₂ : ℂ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) :
    bernoulliTwoTwo (z + ω₁) ω₁ ω₂ = bernoulliTwoTwo z ω₁ ω₂ + 2 * z / ω₂ - 1 := by
  rw [bernoulliTwoTwo_def, bernoulliTwoTwo_def]
  field_simp [hω₁, hω₂]
  ring

/-- Shift identity in the second period `ω₂` for `bernoulliTwoTwo`. -/
theorem bernoulliTwoTwo_add_omega₂ (z : ℂ) {ω₁ ω₂ : ℂ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) :
    bernoulliTwoTwo (z + ω₂) ω₁ ω₂ = bernoulliTwoTwo z ω₁ ω₂ + 2 * z / ω₁ - 1 := by
  rw [bernoulliTwoTwo_symm (z + ω₂) ω₁ ω₂, bernoulliTwoTwo_add_omega₁ z hω₂ hω₁,
    bernoulliTwoTwo_symm z ω₂ ω₁]

/-- Scale invariance of `bernoulliTwoTwo` under nonzero simultaneous rescaling `(z, ω₁, ω₂)`. -/
theorem bernoulliTwoTwo_scale {c : ℂ} (hc : c ≠ 0) (z ω₁ ω₂ : ℂ) :
    bernoulliTwoTwo (c * z) (c * ω₁) (c * ω₂) = bernoulliTwoTwo z ω₁ ω₂ := by
  rw [bernoulliTwoTwo_def, bernoulliTwoTwo_def]
  by_cases hω : ω₁ * ω₂ = 0
  · have hcω : (c * ω₁) * (c * ω₂) = 0 := by linear_combination c ^ 2 * hω
    simp [hω, hcω]
  · field_simp [hc, hω]

/-- Complex conjugation identity
`star (bernoulliTwoTwo z ω₁ ω₂) = bernoulliTwoTwo (star z) (star ω₂) (star ω₁)`. -/
theorem bernoulliTwoTwo_star (z ω₁ ω₂ : ℂ) :
    star (bernoulliTwoTwo z ω₁ ω₂) = bernoulliTwoTwo (star z) (star ω₂) (star ω₁) := by
  simp only [bernoulliTwoTwo_def, star_add, star_sub, star_div₀, star_mul', star_pow,
    star_ofNat]
  ring

end BernoulliTwoTwo

/-! ### Period helpers and modular base bounds -/

section PeriodHelpers

/-- If `(ω₁ / ω₂).im ≠ 0`, then both periods `ω₁` and `ω₂` are nonzero. -/
theorem ne_zero_of_div_im_ne_zero {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0) : ω₁ ≠ 0 ∧ ω₂ ≠ 0 :=
  ⟨fun h₁ ↦ hω (by simp [h₁]), fun h₂ ↦ hω (by simp [h₂])⟩

/-- If `0 < (ω₁ / ω₂).im`, then both periods `ω₁` and `ω₂` are nonzero. -/
theorem ne_zero_of_div_im_pos {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) : ω₁ ≠ 0 ∧ ω₂ ≠ 0 :=
  ne_zero_of_div_im_ne_zero hω.ne'

private theorem div_swap_im_lt_zero {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) : (ω₂ / ω₁).im < 0 := by
  rw [← inv_div, inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (normSq_pos.mpr fun h0 ↦ by simp [h0] at h)

private theorem div_swap_im_pos {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im < 0) : 0 < (ω₂ / ω₁).im := by
  rw [← inv_div, inv_im]
  exact div_pos (neg_pos.mpr h) (normSq_pos.mpr fun h0 ↦ by simp [h0] at h)

private theorem div_swap_im_ne_zero {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) : (ω₂ / ω₁).im ≠ 0 :=
  (lt_or_gt_of_ne h).elim (fun hlt ↦ (div_swap_im_pos hlt).ne')
    (fun hgt ↦ (div_swap_im_lt_zero hgt).ne)

private theorem im_neg_div_pos {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) : 0 < (-ω₂ / ω₁).im := by
  rw [neg_div, neg_im]
  exact neg_pos.mpr (div_swap_im_lt_zero hω)

/-- When `0 < (ω₁ / ω₂).im`, the dual modular base `exp(2π i ω₁ / ω₂)` has norm `< 1`. -/
theorem norm_exp_two_pi_I_div_lt_one {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)‖ < 1 := by
  have h := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨ω₁ / ω₂, hω⟩
  simpa [mul_div_assoc] using h

/-- When `0 < (ω₁ / ω₂).im`, the modular base `exp(-2π i ω₂ / ω₁)` has norm `< 1`. -/
theorem norm_exp_neg_two_pi_I_div_lt_one {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)‖ < 1 := by
  have h := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨-ω₂ / ω₁, im_neg_div_pos hω⟩
  simpa [show (2 : ℂ) * π * I * (-ω₂ / ω₁) = -2 * π * I * ω₂ / ω₁ by ring] using h

private theorem exp_neg_pi_mul_I_div_two :
    Complex.exp (-Real.pi * Complex.I / 2) = -Complex.I := by
  rw [show -(π : ℂ) * I / 2 = -(π / 2 * I) by ring, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private theorem exp_mul_neg_I_mul_one_sub (w : ℂ) :
    Complex.exp (w * Complex.I) * -Complex.I * (1 - Complex.exp (-2 * w * Complex.I)) =
      2 * Complex.sin w := by
  calc Complex.exp (w * Complex.I) * -Complex.I * (1 - Complex.exp (-2 * w * Complex.I))
      = -Complex.I * (Complex.exp (w * Complex.I) -
          Complex.exp (w * Complex.I) * Complex.exp (-2 * w * Complex.I)) := by ring
    _ = -Complex.I * (Complex.exp (w * Complex.I) - Complex.exp (-w * Complex.I)) := by
        rw [← Complex.exp_add, show w * Complex.I + -2 * w * Complex.I = -w * Complex.I by ring]
    _ = 2 * Complex.sin w := by
        rw [Complex.two_sin]
        ring

private theorem qTheta_inv (q : ℂ) {w : ℂ} (hw : w ≠ 0) :
    TauCeti.qTheta q w⁻¹ = -w⁻¹ * TauCeti.qTheta q w := by
  rw [TauCeti.qTheta_def, TauCeti.qTheta_def]
  have hprod : (∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) * (1 - q ^ (n + 1) * w⁻¹⁻¹)) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹) :=
    tprod_congr fun n ↦ by rw [inv_inv, mul_comm]
  rw [hprod, show 1 - w⁻¹ = -w⁻¹ * (1 - w) by field_simp [hw]; ring, mul_assoc]

private theorem qPochhammerInf_eq_zero_iff {z q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf z q = 0 ↔ ∃ k : ℕ, z * q ^ k = 1 := by
  refine ⟨fun h0 ↦ by by_contra! hall; exact TauCeti.qPochhammerInf_ne_zero hq hall h0,
    fun ⟨k, hk⟩ ↦ ?_⟩
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq z k, hk, TauCeti.qPochhammerInf_one_left,
    mul_zero]

private theorem exp_div_mul_pow_eq_one_iff {z u v : ℂ} (hu : u ≠ 0) (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * z / u) *
        Complex.exp (2 * Real.pi * Complex.I * v / u) ^ k = 1 ↔
      ∃ m : ℤ, z + (k : ℂ) * v = (m : ℂ) * u := by
  rw [← exp_natCast_mul, ← Complex.exp_add,
    show 2 * Real.pi * Complex.I * z / u + (k : ℂ) * (2 * Real.pi * Complex.I * v / u) =
      2 * Real.pi * Complex.I * (z + (k : ℂ) * v) / u by field_simp [hu],
    Complex.exp_eq_one_iff]
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine exists_congr fun m ↦ ⟨fun hm ↦ mul_left_cancel₀ hpi ?_, fun hm ↦ by rw [hm]; field_simp⟩
  calc (2 : ℂ) * Real.pi * Complex.I * (z + (k : ℂ) * v)
      = (2 * Real.pi * Complex.I * (z + (k : ℂ) * v) / u) * u := by field_simp [hu]
    _ = (m * (2 * Real.pi * Complex.I)) * u := by rw [hm]
    _ = (2 : ℂ) * Real.pi * Complex.I * ((m : ℂ) * u) := by ring

private theorem int_mul_add_int_mul_eq_zero {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) {m n : ℤ}
    (heq : (m : ℂ) * ω₁ + (n : ℂ) * ω₂ = 0) : m = 0 ∧ n = 0 := by
  obtain ⟨_, h₂⟩ := ne_zero_of_div_im_ne_zero h
  have hdiv : (m : ℂ) * (ω₁ / ω₂) = ((-n : ℤ) : ℂ) := mul_right_cancel₀ h₂
    (by rw [mul_assoc, div_mul_cancel₀ _ h₂]; push_cast; linear_combination heq)
  have him := congr_arg Complex.im hdiv
  rw [intCast_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, mul_eq_zero] at him
  obtain rfl : m = 0 := Int.cast_eq_zero.mp (him.resolve_right h)
  simp only [Int.cast_zero, zero_mul] at hdiv
  exact ⟨rfl, neg_eq_zero.mp (Int.cast_eq_zero.mp hdiv.symm)⟩

end PeriodHelpers

/-! ### Modular upper-half-plane hyperbolic gamma function $G(z \mid \omega_1, \omega_2)$ -/

section HyperbolicGammaDef

/-- The Ruijsenaars hyperbolic gamma function $G(z \mid \omega_1, \omega_2)$, valid for
$\mathrm{Im}(\omega_1 / \omega_2) > 0$. -/
noncomputable def hyperbolicGamma (z ω₁ ω₂ : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / 2 * bernoulliTwoTwo z ω₁ ω₂) *
    TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
      (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) /
    TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁))

/-- Explicit defining formula for `hyperbolicGamma`. -/
theorem hyperbolicGamma_def (z ω₁ ω₂ : ℂ) :
    hyperbolicGamma z ω₁ ω₂ =
      Complex.exp (Real.pi * Complex.I / 2 * bernoulliTwoTwo z ω₁ ω₂) *
        TauCeti.qPochhammerInf
          (Complex.exp (-2 * Real.pi * Complex.I * z / ω₂) *
            Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
          (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) /
        TauCeti.qPochhammerInf
          (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
          (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) := by
  rfl

/-- Scale invariance of `hyperbolicGamma` under nonzero simultaneous rescaling `(z, ω₁, ω₂)`. -/
theorem hyperbolicGamma_scale {c : ℂ} (hc : c ≠ 0) (z ω₁ ω₂ : ℂ) :
    hyperbolicGamma (c * z) (c * ω₁) (c * ω₂) = hyperbolicGamma z ω₁ ω₂ := by
  rw [hyperbolicGamma_def, hyperbolicGamma_def, bernoulliTwoTwo_scale hc]
  have hz₂ : -2 * π * I * (c * z) / (c * ω₂) = -2 * π * I * z / ω₂ := by
    rw [show -2 * π * I * (c * z) = c * (-2 * π * I * z) by ring, mul_div_mul_left _ _ hc]
  have h₁₂ : 2 * π * I * (c * ω₁) / (c * ω₂) = 2 * π * I * ω₁ / ω₂ := by
    rw [show 2 * π * I * (c * ω₁) = c * (2 * π * I * ω₁) by ring, mul_div_mul_left _ _ hc]
  have hz₁ : -2 * π * I * (c * z) / (c * ω₁) = -2 * π * I * z / ω₁ := by
    rw [show -2 * π * I * (c * z) = c * (-2 * π * I * z) by ring, mul_div_mul_left _ _ hc]
  have h₂₁ : -2 * π * I * (c * ω₂) / (c * ω₁) = -2 * π * I * ω₂ / ω₁ := by
    rw [show -2 * π * I * (c * ω₂) = c * (-2 * π * I * ω₂) by ring, mul_div_mul_left _ _ hc]
  rw [hz₂, h₁₂, hz₁, h₂₁]

/-- Vanishing of `hyperbolicGamma` at the sum of periods `ω₁ + ω₂` whenever `ω₂ ≠ 0`. -/
theorem hyperbolicGamma_add_eq_zero (ω₁ : ℂ) {ω₂ : ℂ} (hω₂ : ω₂ ≠ 0) :
    hyperbolicGamma (ω₁ + ω₂) ω₁ ω₂ = 0 := by
  rw [hyperbolicGamma_def]
  have harg : cexp (-2 * π * I * (ω₁ + ω₂) / ω₂) * cexp (2 * π * I * ω₁ / ω₂) = 1 := by
    rw [← Complex.exp_add, show -2 * π * I * (ω₁ + ω₂) / ω₂ + 2 * π * I * ω₁ / ω₂ =
      -(2 * π * I) by field_simp [hω₂]; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [harg, TauCeti.qPochhammerInf_one_left, mul_zero, zero_div]

/-- Symmetric product $G_\pm(z \mid \omega_1, \omega_2) =
G(z \mid \omega_1, \omega_2) G(-z \mid \omega_1, \omega_2)$. -/
noncomputable def hyperbolicGammaPM (z ω₁ ω₂ : ℂ) : ℂ :=
  hyperbolicGamma z ω₁ ω₂ * hyperbolicGamma (-z) ω₁ ω₂

/-- Explicit defining formula for `hyperbolicGammaPM`. -/
theorem hyperbolicGammaPM_def (z ω₁ ω₂ : ℂ) :
    hyperbolicGammaPM z ω₁ ω₂ = hyperbolicGamma z ω₁ ω₂ * hyperbolicGamma (-z) ω₁ ω₂ := by
  rfl

/-- Evenness of `hyperbolicGammaPM` in the argument `z`. -/
@[simp, grind =]
theorem hyperbolicGammaPM_neg (z ω₁ ω₂ : ℂ) :
    hyperbolicGammaPM (-z) ω₁ ω₂ = hyperbolicGammaPM z ω₁ ω₂ := by
  rw [hyperbolicGammaPM_def, hyperbolicGammaPM_def, neg_neg, mul_comm]

/-- Scale invariance of `hyperbolicGammaPM` under nonzero simultaneous rescaling. -/
theorem hyperbolicGammaPM_scale {c : ℂ} (hc : c ≠ 0) (z ω₁ ω₂ : ℂ) :
    hyperbolicGammaPM (c * z) (c * ω₁) (c * ω₂) = hyperbolicGammaPM z ω₁ ω₂ := by
  rw [hyperbolicGammaPM_def, hyperbolicGammaPM_def, show -(c * z) = c * -z by ring,
    hyperbolicGamma_scale hc, hyperbolicGamma_scale hc]

end HyperbolicGammaDef

/-! ### Reflection law, difference equations, and nonvanishing for `hyperbolicGamma` -/

section FunctionalEquations

/-- **Reflection identity** for the hyperbolic gamma function: for `0 < (ω₁ / ω₂).im` and away
from zeros of the denominator `qPochhammerInf` factors,
`hyperbolicGamma (ω₁ + ω₂ - z) ω₁ ω₂ * hyperbolicGamma z ω₁ ω₂ = 1`. -/
theorem hyperbolicGamma_reflection {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hden₁ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0)
    (hden₂ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0) :
    hyperbolicGamma (ω₁ + ω₂ - z) ω₁ ω₂ * hyperbolicGamma z ω₁ ω₂ = 1 := by
  have hne := ne_zero_of_div_im_pos hω
  have hω₁ : ω₁ ≠ 0 := hne.1
  have hω₂ : ω₂ ≠ 0 := hne.2
  set τ : ℂ := ω₁ / ω₂
  set u : ℂ := -z / ω₂
  set q : ℂ := cexp (2 * π * I * τ)
  set qt : ℂ := cexp (2 * π * I * (-1 / τ))
  set w : ℂ := cexp (2 * π * I * u)
  set wt : ℂ := cexp (2 * π * I * (u / τ))
  have hq : ‖q‖ < 1 := by simpa [q, τ, mul_div_assoc] using norm_exp_two_pi_I_div_lt_one hω
  have hqt : ‖qt‖ < 1 := by
    simpa [qt, τ, show (2 : ℂ) * π * I * (-1 / (ω₁ / ω₂)) = -2 * π * I * ω₂ / ω₁ by
      field_simp [hω₁, hω₂]] using norm_exp_neg_two_pi_I_div_lt_one hω
  have hq_eq : cexp (2 * π * I * ω₁ / ω₂) = q := by simp [q, τ, mul_div_assoc]
  have hqt_eq : cexp (-2 * π * I * ω₂ / ω₁) = qt := by
    simp only [qt, τ]
    congr 1
    field_simp [hω₁, hω₂]
  have hw_eq : cexp (-2 * π * I * z / ω₂) = w := by
    simp only [w, u]
    congr 1
    ring
  have hwt_eq : cexp (-2 * π * I * z / ω₁) = wt := by
    simp only [wt, τ, u]
    congr 1
    field_simp [hω₁, hω₂]
  have hnum_refl : cexp (-2 * π * I * (ω₁ + ω₂ - z) / ω₂) * cexp (2 * π * I * ω₁ / ω₂) =
      w⁻¹ := by
    rw [← Complex.exp_add, show -2 * π * I * (ω₁ + ω₂ - z) / ω₂ + 2 * π * I * ω₁ / ω₂ =
        -(2 * π * I) + -(2 * π * I * u) by simp only [u]; field_simp [hω₂]; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul,
      Complex.exp_neg]
  have hden_refl : cexp (-2 * π * I * (ω₁ + ω₂ - z) / ω₁) = qt * wt⁻¹ := by
    rw [show -2 * π * I * (ω₁ + ω₂ - z) / ω₁ =
        -(2 * π * I) + (2 * π * I * (-1 / τ) + -(2 * π * I * (u / τ))) by
      simp only [τ, u]; field_simp [hω₁, hω₂]; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul,
      Complex.exp_add, Complex.exp_neg]
  have htheta_num : TauCeti.qPochhammerInf w⁻¹ q * TauCeti.qPochhammerInf (w * q) q =
      -w⁻¹ * TauCeti.qTheta q w := by
    have ht := TauCeti.qTheta_eq_qPochhammerInf_mul hq w⁻¹
    rw [inv_inv, mul_comm q w, qTheta_inv q (Complex.exp_ne_zero _)] at ht
    exact ht.symm
  have htheta_den : TauCeti.qPochhammerInf (qt * wt⁻¹) qt * TauCeti.qPochhammerInf wt qt =
      TauCeti.qTheta qt wt := by
    rw [mul_comm, ← TauCeti.qTheta_eq_qPochhammerInf_mul hqt wt]
  have hexp_pref : cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) *
      cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) * -w⁻¹ =
      -I * cexp (π * I * ((u ^ 2 + u + 1 / 6) / τ + τ / 6 - u)) := by
    have hB : π * I / 2 * bernoulliTwoTwo z ω₁ ω₂ + π * I / 2 * bernoulliTwoTwo z ω₁ ω₂ +
        -(2 * π * I * u) =
        π / 2 * I + π * I * ((u ^ 2 + u + 1 / 6) / τ + τ / 6 - u) := by
      rw [bernoulliTwoTwo_def]
      simp only [τ, u]
      field_simp [hω₁, hω₂]
      ring
    calc cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) *
          cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) * -(cexp (2 * π * I * u))⁻¹
        = -(cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂ +
            π * I / 2 * bernoulliTwoTwo z ω₁ ω₂ + -(2 * π * I * u))) := by
          rw [← Complex.exp_neg, mul_neg, ← Complex.exp_add, ← Complex.exp_add]
      _ = -(cexp (π / 2 * I) * cexp (π * I * ((u ^ 2 + u + 1 / 6) / τ + τ / 6 - u))) := by
          rw [hB, Complex.exp_add]
      _ = -I * cexp (π * I * ((u ^ 2 + u + 1 / 6) / τ + τ / 6 - u)) := by
          rw [Complex.exp_pi_div_two_mul_I]
          ring
  have hmod : -I * cexp (π * I * ((u ^ 2 + u + 1 / 6) / τ + τ / 6 - u)) *
      TauCeti.qTheta q w = TauCeti.qTheta qt wt :=
    (TauCeti.qTheta_exp_neg_one_div hω u).symm
  rw [hyperbolicGamma_def, hyperbolicGamma_def, bernoulliTwoTwo_sub_sum, hnum_refl, hden_refl,
    hq_eq, hqt_eq, hw_eq, hwt_eq]
  rw [hqt_eq] at hden₂
  rw [hwt_eq, hqt_eq] at hden₁
  rw [hden_refl] at hden₂
  have hnum_eq_den :
      (cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) * TauCeti.qPochhammerInf w⁻¹ q) *
        (cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) * TauCeti.qPochhammerInf (w * q) q) =
      TauCeti.qPochhammerInf (qt * wt⁻¹) qt * TauCeti.qPochhammerInf wt qt := by
    calc (cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) * TauCeti.qPochhammerInf w⁻¹ q) *
          (cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) * TauCeti.qPochhammerInf (w * q) q)
        = (cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) *
            cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂)) *
            (TauCeti.qPochhammerInf w⁻¹ q * TauCeti.qPochhammerInf (w * q) q) := by ring
      _ = (cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) *
            cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) * -w⁻¹) *
            TauCeti.qTheta q w := by rw [htheta_num]; ring
      _ = -I * cexp (π * I * ((u ^ 2 + u + 1 / 6) / τ + τ / 6 - u)) *
            TauCeti.qTheta q w := by rw [hexp_pref]
      _ = TauCeti.qTheta qt wt := hmod
      _ = TauCeti.qPochhammerInf (qt * wt⁻¹) qt * TauCeti.qPochhammerInf wt qt := htheta_den.symm
  rw [div_mul_div_comm, hnum_eq_den, div_self (mul_ne_zero hden₂ hden₁)]

/-- Midpoint square identity: at $z = (\omega_1 + \omega_2) / 2$, the reflection law yields
$G((\omega_1 + \omega_2) / 2 \mid \omega_1, \omega_2)^2 = 1$ whenever
$\mathrm{Im}(\omega_1 / \omega_2) > 0$. -/
theorem hyperbolicGamma_half_sum_sq {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) :
    hyperbolicGamma ((ω₁ + ω₂) / 2) ω₁ ω₂ ^ 2 = 1 := by
  have hne := ne_zero_of_div_im_pos hω
  have hω₁ : ω₁ ≠ 0 := hne.1
  have ha_norm : ‖Complex.exp (-2 * Real.pi * Complex.I * ((ω₁ + ω₂) / 2) / ω₁)‖ < 1 := by
    have him : 0 < (-ω₂ / ω₁).im := im_neg_div_pos hω
    have harg : -2 * π * I * ((ω₁ + ω₂) / 2) / ω₁ = -(π * I) + π * I * (-ω₂ / ω₁) := by
      field_simp [hω₁]
      ring
    rw [harg, Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : (-(π * I) + π * I * (-ω₂ / ω₁)).re = -(π * (-ω₂ / ω₁).im) := by
      simp [Complex.add_re, Complex.mul_re]
    rw [hre]
    exact neg_neg_of_pos (mul_pos Real.pi_pos him)
  have hden : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * ((ω₁ + ω₂) / 2) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_exp_neg_two_pi_I_div_lt_one hω) ha_norm
  have hrefl : ω₁ + ω₂ - (ω₁ + ω₂) / 2 = (ω₁ + ω₂) / 2 := by ring
  have hden' : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (ω₁ + ω₂ - (ω₁ + ω₂) / 2) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 := by
    simpa [hrefl] using hden
  have hmul := hyperbolicGamma_reflection hω hden hden'
  rw [hrefl, ← sq] at hmul
  exact hmul

/-- **First-period shift equation**: for `0 < (ω₁ / ω₂).im`,
`hyperbolicGamma (z + ω₁) ω₁ ω₂ = 2 * Complex.sin (Real.pi * z / ω₂) * hyperbolicGamma z ω₁ ω₂`.
-/
theorem hyperbolicGamma_add_omega₁ (z : ℂ) {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) :
    hyperbolicGamma (z + ω₁) ω₁ ω₂ =
      2 * Complex.sin (Real.pi * z / ω₂) * hyperbolicGamma z ω₁ ω₂ := by
  have hne := ne_zero_of_div_im_pos hω
  have hω₁ : ω₁ ≠ 0 := hne.1
  have hω₂ : ω₂ ≠ 0 := hne.2
  have hq := norm_exp_two_pi_I_div_lt_one hω
  have hnum_arg : cexp (-2 * π * I * (z + ω₁) / ω₂) * cexp (2 * π * I * ω₁ / ω₂) =
      cexp (-2 * π * I * z / ω₂) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp [hω₂]
    ring
  have hden_arg : cexp (-2 * π * I * (z + ω₁) / ω₁) = cexp (-2 * π * I * z / ω₁) := by
    rw [show -2 * π * I * (z + ω₁) / ω₁ = -2 * π * I * z / ω₁ + -(2 * π * I) by
      field_simp [hω₁]; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I,
      inv_one, mul_one]
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (cexp (-2 * π * I * z / ω₂))
  have hpref : cexp (π * I / 2 * bernoulliTwoTwo (z + ω₁) ω₁ ω₂) =
      cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) * (cexp (π * I * z / ω₂) * -I) := by
    rw [bernoulliTwoTwo_add_omega₁ z hω₁ hω₂,
      show π * I / 2 * (bernoulliTwoTwo z ω₁ ω₂ + 2 * z / ω₂ - 1) =
        π * I / 2 * bernoulliTwoTwo z ω₁ ω₂ + (π * I * z / ω₂ + (-π * I / 2)) by ring,
      Complex.exp_add, Complex.exp_add, exp_neg_pi_mul_I_div_two]
  have hsin : cexp (π * I * z / ω₂) * -I * (1 - cexp (-2 * π * I * z / ω₂)) =
      2 * Complex.sin (π * z / ω₂) := by
    rw [show π * I * z / ω₂ = (π * z / ω₂) * I by ring,
      show -2 * π * I * z / ω₂ = -2 * (π * z / ω₂) * I by ring]
    exact exp_mul_neg_I_mul_one_sub (π * z / ω₂)
  rw [hyperbolicGamma_def, hyperbolicGamma_def, hnum_arg, hden_arg, hshift, hpref]
  calc cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) * (cexp (π * I * z / ω₂) * -I) *
        ((1 - cexp (-2 * π * I * z / ω₂)) *
          TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₂) * cexp (2 * π * I * ω₁ / ω₂))
            (cexp (2 * π * I * ω₁ / ω₂))) /
        TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁))
      = (cexp (π * I * z / ω₂) * -I * (1 - cexp (-2 * π * I * z / ω₂))) *
          (cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) *
            TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₂) * cexp (2 * π * I * ω₁ / ω₂))
              (cexp (2 * π * I * ω₁ / ω₂)) /
            TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₁))
              (cexp (-2 * π * I * ω₂ / ω₁))) := by
          ring
    _ = 2 * Complex.sin (π * z / ω₂) * hyperbolicGamma z ω₁ ω₂ := by
          rw [hsin, ← hyperbolicGamma_def]

/-- **Second-period shift equation**: for `0 < (ω₁ / ω₂).im` and
`Complex.exp (-2 * Real.pi * Complex.I * z / ω₁) ≠ 1`,
`hyperbolicGamma (z + ω₂) ω₁ ω₂ = 2 * Complex.sin (Real.pi * z / ω₁) * hyperbolicGamma z ω₁ ω₂`.
-/
theorem hyperbolicGamma_add_omega₂ {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hz : Complex.exp (-2 * Real.pi * Complex.I * z / ω₁) ≠ 1) :
    hyperbolicGamma (z + ω₂) ω₁ ω₂ =
      2 * Complex.sin (Real.pi * z / ω₁) * hyperbolicGamma z ω₁ ω₂ := by
  have hne := ne_zero_of_div_im_pos hω
  have hω₁ : ω₁ ≠ 0 := hne.1
  have hω₂ : ω₂ ≠ 0 := hne.2
  have hqt := norm_exp_neg_two_pi_I_div_lt_one hω
  have hnum_arg : cexp (-2 * π * I * (z + ω₂) / ω₂) * cexp (2 * π * I * ω₁ / ω₂) =
      cexp (-2 * π * I * z / ω₂) * cexp (2 * π * I * ω₁ / ω₂) := by
    congr 1
    rw [show -2 * π * I * (z + ω₂) / ω₂ = -2 * π * I * z / ω₂ + -(2 * π * I) by
      field_simp [hω₂]; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I,
      inv_one, mul_one]
  have hden_arg : cexp (-2 * π * I * (z + ω₂) / ω₁) =
      cexp (-2 * π * I * z / ω₁) * cexp (-2 * π * I * ω₂ / ω₁) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hqt (cexp (-2 * π * I * z / ω₁))
  have hpref : cexp (π * I / 2 * bernoulliTwoTwo (z + ω₂) ω₁ ω₂) =
      cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) * (cexp (π * I * z / ω₁) * -I) := by
    rw [bernoulliTwoTwo_add_omega₂ z hω₁ hω₂,
      show π * I / 2 * (bernoulliTwoTwo z ω₁ ω₂ + 2 * z / ω₁ - 1) =
        π * I / 2 * bernoulliTwoTwo z ω₁ ω₂ + (π * I * z / ω₁ + (-π * I / 2)) by ring,
      Complex.exp_add, Complex.exp_add, exp_neg_pi_mul_I_div_two]
  have hsin : cexp (π * I * z / ω₁) * -I * (1 - cexp (-2 * π * I * z / ω₁)) =
      2 * Complex.sin (π * z / ω₁) := by
    rw [show π * I * z / ω₁ = (π * z / ω₁) * I by ring,
      show -2 * π * I * z / ω₁ = -2 * (π * z / ω₁) * I by ring]
    exact exp_mul_neg_I_mul_one_sub (π * z / ω₁)
  rw [hyperbolicGamma_def, hyperbolicGamma_def, hnum_arg, hden_arg, hshift, hpref]
  set D := TauCeti.qPochhammerInf
    (cexp (-2 * π * I * z / ω₁) * cexp (-2 * π * I * ω₂ / ω₁))
    (cexp (-2 * π * I * ω₂ / ω₁))
  by_cases hD : D = 0
  · simp [hD]
  · have h1 : 1 - cexp (-2 * π * I * z / ω₁) ≠ 0 := sub_ne_zero.mpr hz.symm
    calc cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) * (cexp (π * I * z / ω₁) * -I) *
          TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₂) * cexp (2 * π * I * ω₁ / ω₂))
            (cexp (2 * π * I * ω₁ / ω₂)) / D
        = (cexp (π * I * z / ω₁) * -I * (1 - cexp (-2 * π * I * z / ω₁))) *
            (cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) *
              TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₂) * cexp (2 * π * I * ω₁ / ω₂))
                (cexp (2 * π * I * ω₁ / ω₂)) /
              ((1 - cexp (-2 * π * I * z / ω₁)) * D)) := by
          rw [mul_div_assoc', div_eq_div_iff hD (mul_ne_zero h1 hD)]
          ring
      _ = 2 * Complex.sin (π * z / ω₁) * _ := by rw [hsin]

/-- Nonvanishing of `hyperbolicGamma` when both infinite `qPochhammerInf` factors are nonzero. -/
theorem hyperbolicGamma_ne_zero {z ω₁ ω₂ : ℂ}
    (hnum : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
      (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0)
    (hden : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0) :
    hyperbolicGamma z ω₁ ω₂ ≠ 0 := by
  rw [hyperbolicGamma_def]
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hnum) hden

/-- Nonvanishing of `hyperbolicGamma` for `0 < (ω₁ / ω₂).im` when `z` avoids all zero and pole
lattice rays of the two `qPochhammerInf` products. -/
theorem hyperbolicGamma_ne_zero_of_forall {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hnum : ∀ k : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * z / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂) ^ k ≠ 1)
    (hden : ∀ k : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * z / ω₁) *
        Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁) ^ k ≠ 1) :
    hyperbolicGamma z ω₁ ω₂ ≠ 0 :=
  hyperbolicGamma_ne_zero
    (TauCeti.qPochhammerInf_ne_zero (norm_exp_two_pi_I_div_lt_one hω) hnum)
    (TauCeti.qPochhammerInf_ne_zero (norm_exp_neg_two_pi_I_div_lt_one hω) hden)

-- Concrete non-vacuity check at $(\omega_1, \omega_2) = (1 + i, 1 - i)$ verifying
-- $\mathrm{Im}(\omega_1 / \omega_2) > 0$, nonvanishing at $z = 1$, and vanishing at $z = 2$.
example :
    0 < ((1 + Complex.I) / (1 - Complex.I)).im ∧
      hyperbolicGamma 1 (1 + Complex.I) (1 - Complex.I) ≠ 0 ∧
      hyperbolicGamma 2 (1 + Complex.I) (1 - Complex.I) = 0 := by
  have h1mI : (1 - Complex.I) ≠ 0 := by norm_num [Complex.ext_iff]
  have hdiv : (1 + Complex.I) / (1 - Complex.I) = Complex.I := by
    rw [div_eq_iff h1mI, mul_sub, mul_one, Complex.I_mul_I]
    ring
  have hω : 0 < ((1 + Complex.I) / (1 - Complex.I)).im := by
    rw [hdiv, Complex.I_im]
    exact zero_lt_one
  have hsq : hyperbolicGamma 1 (1 + Complex.I) (1 - Complex.I) ^ 2 = 1 := by
    simpa [show ((1 + Complex.I) + (1 - Complex.I)) / 2 = (1 : ℂ) by ring] using
      hyperbolicGamma_half_sum_sq hω
  have hne : hyperbolicGamma 1 (1 + Complex.I) (1 - Complex.I) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    norm_num at hsq
  have heq : hyperbolicGamma 2 (1 + Complex.I) (1 - Complex.I) = 0 := by
    simpa [show (1 + Complex.I) + (1 - Complex.I) = (2 : ℂ) by ring] using
      hyperbolicGamma_add_eq_zero (1 + Complex.I) h1mI
  exact ⟨hω, hne, heq⟩

end FunctionalEquations

/-! ### Removable-singularity-free symmetric two-half-plane formulation $\gamma^{(2)}$ -/

section SymmetricExtension

private noncomputable abbrev numFactorSymm (z ω₁ ω₂ : ℂ) : ℂ :=
  TauCeti.qPochhammerInf
    (Complex.exp (2 * Real.pi * Complex.I * z / ω₁) *
      Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁))
    (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁))

private noncomputable abbrev denFactorSymm (z ω₁ ω₂ : ℂ) : ℂ :=
  TauCeti.qPochhammerInf
    (Complex.exp (2 * Real.pi * Complex.I * z / ω₂))
    (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))

private noncomputable def hgProdSymm (z ω₁ ω₂ : ℂ) : ℂ :=
  Complex.exp (-(Real.pi * Complex.I / 2) * bernoulliTwoTwo z ω₁ ω₂) *
    (numFactorSymm z ω₁ ω₂ / denFactorSymm z ω₁ ω₂)

/-- Upper-half-plane branch of $\gamma^{(2)}(z; \omega_1, \omega_2)$ (`0 < (ω₁ / ω₂).im`),
given by the infinite $q$-Pochhammer quotient and extended across its removable $0 / 0$ points
$-b \omega_1 + (a + 1) \omega_2$ ($a, b \in \mathbb{N}$) by reflection. -/
noncomputable def hyperbolicGammaUpper (z ω₁ ω₂ : ℂ) : ℂ :=
  if numFactorSymm z ω₁ ω₂ = 0 ∧ denFactorSymm z ω₁ ω₂ = 0 then
    (hgProdSymm (ω₁ + ω₂ - z) ω₁ ω₂)⁻¹
  else hgProdSymm z ω₁ ω₂

/-- Explicit defining formula for `hyperbolicGammaUpper`. -/
theorem hyperbolicGammaUpper_def (z ω₁ ω₂ : ℂ) :
    hyperbolicGammaUpper z ω₁ ω₂ =
      if TauCeti.qPochhammerInf
            (Complex.exp (2 * Real.pi * Complex.I * z / ω₁) *
              Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁))
            (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) = 0 ∧
          TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * z / ω₂))
            (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) = 0 then
        (Complex.exp (-(Real.pi * Complex.I / 2) * bernoulliTwoTwo (ω₁ + ω₂ - z) ω₁ ω₂) *
          (TauCeti.qPochhammerInf
              (Complex.exp (2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₁) *
                Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁))
              (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) /
            TauCeti.qPochhammerInf
              (Complex.exp (2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₂))
              (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))))⁻¹
      else
        Complex.exp (-(Real.pi * Complex.I / 2) * bernoulliTwoTwo z ω₁ ω₂) *
          (TauCeti.qPochhammerInf
              (Complex.exp (2 * Real.pi * Complex.I * z / ω₁) *
                Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁))
              (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) /
            TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * z / ω₂))
              (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))) := by
  unfold hyperbolicGammaUpper hgProdSymm
  rfl

/-- Whenever at least one $q$-Pochhammer factor is nonzero, `hyperbolicGammaUpper` equals the
direct $q$-Pochhammer quotient. -/
theorem hyperbolicGammaUpper_eq_of_ne_zero {z ω₁ ω₂ : ℂ}
    (h : TauCeti.qPochhammerInf
          (Complex.exp (2 * Real.pi * Complex.I * z / ω₁) *
            Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁))
          (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 ∨
        TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * z / ω₂))
          (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0) :
    hyperbolicGammaUpper z ω₁ ω₂ =
      Complex.exp (-(Real.pi * Complex.I / 2) * bernoulliTwoTwo z ω₁ ω₂) *
        (TauCeti.qPochhammerInf
            (Complex.exp (2 * Real.pi * Complex.I * z / ω₁) *
              Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁))
            (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) /
          TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * z / ω₂))
            (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))) :=
  ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ h.elim (absurd h1) (absurd h2)

/-- The Barnes--Ruijsenaars hyperbolic gamma function $\gamma^{(2)}(z; \omega_1, \omega_2)$, defined
symmetrically across both half-planes $\mathrm{Im}(\omega_1 / \omega_2) > 0$ and
$\mathrm{Im}(\omega_1 / \omega_2) < 0$ and free of removable $0 / 0$ singularities. -/
noncomputable def hyperbolicGammaSymm (z ω₁ ω₂ : ℂ) : ℂ :=
  if (ω₁ / ω₂).im < 0 then hyperbolicGammaUpper z ω₂ ω₁ else hyperbolicGammaUpper z ω₁ ω₂

/-- Explicit defining formula for `hyperbolicGammaSymm`. -/
theorem hyperbolicGammaSymm_def (z ω₁ ω₂ : ℂ) :
    hyperbolicGammaSymm z ω₁ ω₂ =
      if (ω₁ / ω₂).im < 0 then hyperbolicGammaUpper z ω₂ ω₁ else hyperbolicGammaUpper z ω₁ ω₂ := by
  rfl

/-- On `0 ≤ (ω₁ / ω₂).im`, `hyperbolicGammaSymm` agrees with `hyperbolicGammaUpper z ω₁ ω₂`. -/
theorem hyperbolicGammaSymm_eq_of_im_nonneg {ω₁ ω₂ : ℂ} (h : 0 ≤ (ω₁ / ω₂).im) (z : ℂ) :
    hyperbolicGammaSymm z ω₁ ω₂ = hyperbolicGammaUpper z ω₁ ω₂ :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

/-- On `(ω₁ / ω₂).im < 0`, `hyperbolicGammaSymm` agrees with `hyperbolicGammaUpper z ω₂ ω₁`. -/
theorem hyperbolicGammaSymm_eq_of_im_neg {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im < 0) (z : ℂ) :
    hyperbolicGammaSymm z ω₁ ω₂ = hyperbolicGammaUpper z ω₂ ω₁ :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Symmetry `hyperbolicGammaSymm z ω₁ ω₂ = hyperbolicGammaSymm z ω₂ ω₁` for
`(ω₁ / ω₂).im ≠ 0`. -/
theorem hyperbolicGammaSymm_swap (z : ℂ) {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) :
    hyperbolicGammaSymm z ω₁ ω₂ = hyperbolicGammaSymm z ω₂ ω₁ := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [hyperbolicGammaSymm_eq_of_im_neg hlt,
      hyperbolicGammaSymm_eq_of_im_nonneg (div_swap_im_pos hlt).le]
  · rw [hyperbolicGammaSymm_eq_of_im_nonneg hgt.le,
      hyperbolicGammaSymm_eq_of_im_neg (div_swap_im_lt_zero hgt)]

private theorem factorsSymm_scale {u : ℂ} (hu : u ≠ 0) (z : ℂ) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) :
    numFactorSymm (u * z) (u * ω₁) (u * ω₂) = numFactorSymm z ω₁ ω₂ ∧
      denFactorSymm (u * z) (u * ω₁) (u * ω₂) = denFactorSymm z ω₁ ω₂ :=
  ⟨by dsimp only [numFactorSymm]
      simp only [show 2 * Real.pi * Complex.I * (u * z) / (u * ω₁) =
        2 * Real.pi * Complex.I * z / ω₁ by field_simp [hu, h₁],
        show -2 * Real.pi * Complex.I * (u * ω₂) / (u * ω₁) =
          -2 * Real.pi * Complex.I * ω₂ / ω₁ by field_simp [hu, h₁]],
   by dsimp only [denFactorSymm]
      simp only [show 2 * Real.pi * Complex.I * (u * z) / (u * ω₂) =
        2 * Real.pi * Complex.I * z / ω₂ by field_simp [hu, h₂],
        show 2 * Real.pi * Complex.I * (u * ω₁) / (u * ω₂) =
          2 * Real.pi * Complex.I * ω₁ / ω₂ by field_simp [hu, h₂]]⟩

private theorem hgProdSymm_scale {u : ℂ} (hu : u ≠ 0) (z : ℂ) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) :
    hgProdSymm (u * z) (u * ω₁) (u * ω₂) = hgProdSymm z ω₁ ω₂ := by
  simp only [hgProdSymm, bernoulliTwoTwo_scale hu, (factorsSymm_scale hu z h₁ h₂).1,
    (factorsSymm_scale hu z h₁ h₂).2]

private theorem hyperbolicGammaUpper_scale {u : ℂ} (hu : u ≠ 0) (z : ℂ) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) :
    hyperbolicGammaUpper (u * z) (u * ω₁) (u * ω₂) = hyperbolicGammaUpper z ω₁ ω₂ := by
  simp only [hyperbolicGammaUpper, (factorsSymm_scale hu z h₁ h₂).1,
    (factorsSymm_scale hu z h₁ h₂).2, show u * ω₁ + u * ω₂ - u * z = u * (ω₁ + ω₂ - z) by ring,
    hgProdSymm_scale hu _ h₁ h₂]

/-- Scale invariance
`hyperbolicGammaSymm (u * z) (u * ω₁) (u * ω₂) = hyperbolicGammaSymm z ω₁ ω₂`
for `u, ω₁, ω₂ ≠ 0`. -/
theorem hyperbolicGammaSymm_scale {u : ℂ} (hu : u ≠ 0) (z : ℂ) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) :
    hyperbolicGammaSymm (u * z) (u * ω₁) (u * ω₂) = hyperbolicGammaSymm z ω₁ ω₂ := by
  simp only [hyperbolicGammaSymm_def, mul_div_mul_left ω₁ ω₂ hu,
    hyperbolicGammaUpper_scale hu z h₁ h₂, hyperbolicGammaUpper_scale hu z h₂ h₁]

private theorem numFactorSymm_eq_zero_iff {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    numFactorSymm z ω₁ ω₂ = 0 ↔
      ∃ (m : ℤ) (a : ℕ), z = (m : ℂ) * ω₁ + ((a + 1 : ℕ) : ℂ) * ω₂ := by
  obtain ⟨h₁, _⟩ := ne_zero_of_div_im_pos h
  rw [numFactorSymm, qPochhammerInf_eq_zero_iff (norm_exp_neg_two_pi_I_div_lt_one h)]
  have hiff : ∀ a : ℕ,
      (Complex.exp (2 * Real.pi * Complex.I * z / ω₁) *
          Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) *
        Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁) ^ a = 1 ↔
      ∃ m : ℤ, z + ((a + 1 : ℕ) : ℂ) * (-ω₂) = (m : ℂ) * ω₁ := fun a ↦ by
    rw [mul_assoc, ← pow_succ',
      show -2 * (Real.pi : ℂ) * Complex.I * ω₂ / ω₁ =
        2 * Real.pi * Complex.I * (-ω₂) / ω₁ by ring]
    exact exp_div_mul_pow_eq_one_iff h₁ (a + 1)
  simp only [hiff]
  exact ⟨fun ⟨a, m, hm⟩ ↦ ⟨m, a, by linear_combination hm⟩,
    fun ⟨m, a, hm⟩ ↦ ⟨a, m, by linear_combination hm⟩⟩

private theorem denFactorSymm_eq_zero_iff {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    denFactorSymm z ω₁ ω₂ = 0 ↔ ∃ (b : ℕ) (n : ℤ), z = -(b : ℂ) * ω₁ + (n : ℂ) * ω₂ := by
  obtain ⟨_, h₂⟩ := ne_zero_of_div_im_pos h
  rw [denFactorSymm, qPochhammerInf_eq_zero_iff (norm_exp_two_pi_I_div_lt_one h)]
  simp only [exp_div_mul_pow_eq_one_iff h₂]
  exact ⟨fun ⟨b, n, hn⟩ ↦ ⟨b, n, by linear_combination hn⟩,
    fun ⟨b, n, hn⟩ ↦ ⟨b, n, by linear_combination hn⟩⟩

private theorem bothFactorsSymm_eq_zero_iff {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    (numFactorSymm z ω₁ ω₂ = 0 ∧ denFactorSymm z ω₁ ω₂ = 0) ↔
      ∃ a b : ℕ, z = -(b : ℂ) * ω₁ + ((a + 1 : ℕ) : ℂ) * ω₂ := by
  rw [numFactorSymm_eq_zero_iff h, denFactorSymm_eq_zero_iff h]
  refine ⟨fun ⟨⟨m, a, hm⟩, ⟨b, n, hb⟩⟩ ↦ ⟨a, b, ?_⟩, fun ⟨a, b, hz⟩ ↦
    ⟨⟨-(b : ℤ), a, by simpa using hz⟩, ⟨b, (a + 1 : ℕ), by simpa using hz⟩⟩⟩
  have h0 := int_mul_add_int_mul_eq_zero h.ne' (m := m + b) (n := a + 1 - n)
    (by push_cast at hm hb ⊢; linear_combination -hm + hb)
  obtain rfl : m = -(b : ℤ) := by omega
  simpa using hm

private theorem reflectFactorsSymm_ne_zero_of_both_zero {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im)
    (hboth : numFactorSymm z ω₁ ω₂ = 0 ∧ denFactorSymm z ω₁ ω₂ = 0) :
    numFactorSymm (ω₁ + ω₂ - z) ω₁ ω₂ ≠ 0 ∧ denFactorSymm (ω₁ + ω₂ - z) ω₁ ω₂ ≠ 0 := by
  obtain ⟨a, b, hz⟩ := (bothFactorsSymm_eq_zero_iff h).mp hboth
  rw [ne_eq, numFactorSymm_eq_zero_iff h, ne_eq, denFactorSymm_eq_zero_iff h]
  refine ⟨fun ⟨m', a', hm'⟩ ↦ ?_, fun ⟨b', n', hb'⟩ ↦ ?_⟩
  · have := (int_mul_add_int_mul_eq_zero h.ne' (m := m' - b - 1) (n := a' + 1 + a)
      (by push_cast at hz hm' ⊢; linear_combination -hz - hm')).2; omega
  · have := (int_mul_add_int_mul_eq_zero h.ne' (m := b' + b + 1) (n := -n' - a)
      (by push_cast at hz hb' ⊢; linear_combination hz + hb')).1; omega

private theorem hyperbolicGammaUpper_ne_zero {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im)
    (hpole : ∀ m n : ℕ, z ≠ -(m : ℂ) * ω₁ - (n : ℂ) * ω₂)
    (hzero : ∀ m n : ℕ, z ≠ ((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂) :
    hyperbolicGammaUpper z ω₁ ω₂ ≠ 0 := by
  dsimp only [hyperbolicGammaUpper, hgProdSymm]; split_ifs with hboth
  · obtain ⟨hn', hd'⟩ := reflectFactorsSymm_ne_zero_of_both_zero h hboth
    exact inv_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero hn' hd'))
  · refine mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (fun hn0 ↦ ?_) (fun hd0 ↦ ?_))
    · obtain ⟨m, a, hm⟩ := (numFactorSymm_eq_zero_iff h).mp hn0
      rcases le_or_gt m 0 with hm_le | hm_pos
      · obtain ⟨b, rfl⟩ : ∃ b : ℕ, m = -(b : ℤ) := ⟨(-m).toNat, by omega⟩
        exact hboth
          ⟨hn0, (denFactorSymm_eq_zero_iff h).mpr ⟨b, (a + 1 : ℕ), by simpa using hm⟩⟩
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
        exact hzero k a (by simpa using hm)
    · obtain ⟨b, n, hb⟩ := (denFactorSymm_eq_zero_iff h).mp hd0
      rcases le_or_gt n 0 with hn_le | hn_pos
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
        exact hpole b k (by push_cast at hb; linear_combination hb)
      · obtain ⟨a, rfl⟩ : ∃ a : ℕ, n = (a + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
        exact hboth ⟨(numFactorSymm_eq_zero_iff h).mpr ⟨-(b : ℤ), a, by simpa using hb⟩, hd0⟩

/-- Nonvanishing of `hyperbolicGammaSymm` for `(ω₁ / ω₂).im ≠ 0` whenever `z` avoids the pole
cone `-m ω₁ - n ω₂` and zero cone `(m + 1) ω₁ + (n + 1) ω₂` (`m, n : ℕ`). -/
theorem hyperbolicGammaSymm_ne_zero {z ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0)
    (hpole : ∀ m n : ℕ, z ≠ -(m : ℂ) * ω₁ - (n : ℂ) * ω₂)
    (hzero : ∀ m n : ℕ, z ≠ ((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂) :
    hyperbolicGammaSymm z ω₁ ω₂ ≠ 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [hyperbolicGammaSymm_eq_of_im_neg hlt]
    exact hyperbolicGammaUpper_ne_zero (div_swap_im_pos hlt)
      (fun m n h0 ↦ hpole n m (by linear_combination h0))
      (fun m n h0 ↦ hzero n m (by linear_combination h0))
  · rw [hyperbolicGammaSymm_eq_of_im_nonneg hgt.le]
    exact hyperbolicGammaUpper_ne_zero hgt hpole hzero

private theorem numFactorSymm_eq_den {z ω₁ ω₂ : ℂ} (h₁ : ω₁ ≠ 0) :
    numFactorSymm z ω₁ ω₂ =
      TauCeti.qPochhammerInf (Complex.exp (-2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) := by
  dsimp only [numFactorSymm]; congr 1
  rw [← Complex.exp_add, show 2 * π * I * z / ω₁ + -2 * π * I * ω₂ / ω₁ =
    -2 * π * I * (ω₁ + ω₂ - z) / ω₁ + 2 * π * I by field_simp [h₁]; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem denFactorSymm_eq_num {z ω₁ ω₂ : ℂ} (h₂ : ω₂ ≠ 0) :
    denFactorSymm z ω₁ ω₂ =
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₂) *
          Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
        (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) := by
  dsimp only [denFactorSymm]; congr 1
  rw [← Complex.exp_add, show -2 * π * I * (ω₁ + ω₂ - z) / ω₂ + 2 * π * I * ω₁ / ω₂ =
    2 * π * I * z / ω₂ + -(2 * π * I) by field_simp [h₂]; ring, Complex.exp_add,
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

private theorem hgProdSymm_eq_inv_hyperbolicGamma_of_pos {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    hgProdSymm z ω₁ ω₂ = (hyperbolicGamma (ω₁ + ω₂ - z) ω₁ ω₂)⁻¹ := by
  obtain ⟨h₁, h₂⟩ := ne_zero_of_div_im_pos h
  rw [hgProdSymm, hyperbolicGamma_def, numFactorSymm_eq_den h₁, denFactorSymm_eq_num h₂,
    bernoulliTwoTwo_sub_sum, inv_div,
    show -(π * I / 2) * bernoulliTwoTwo z ω₁ ω₂ =
      -(π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) by ring,
    Complex.exp_neg]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem hgProdSymm_reflect_of_notMem_lattice {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im)
    (hz : ∀ m n : ℤ, z ≠ (m : ℂ) * ω₁ + (n : ℂ) * ω₂) :
    hgProdSymm z ω₁ ω₂ * hgProdSymm (ω₁ + ω₂ - z) ω₁ ω₂ = 1 := by
  obtain ⟨h₁, _⟩ := ne_zero_of_div_im_pos h
  have hden1 : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 := by
    rw [ne_eq, qPochhammerInf_eq_zero_iff (norm_exp_neg_two_pi_I_div_lt_one h)]
    rintro ⟨k, hk⟩
    have hk' : Complex.exp (2 * Real.pi * Complex.I * (-(ω₁ + ω₂ - z)) / ω₁) *
        Complex.exp (2 * Real.pi * Complex.I * (-ω₂) / ω₁) ^ k = 1 := by
      simpa only [mul_neg, neg_mul, neg_div] using hk
    obtain ⟨m, hm⟩ := (exp_div_mul_pow_eq_one_iff h₁ k).mp hk'
    exact hz (m + 1) (k + 1) (by push_cast; linear_combination hm)
  have hden2 : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 := by
    rw [ne_eq, qPochhammerInf_eq_zero_iff (norm_exp_neg_two_pi_I_div_lt_one h)]
    rintro ⟨k, hk⟩
    have hk' : Complex.exp (2 * Real.pi * Complex.I * (-z) / ω₁) *
        Complex.exp (2 * Real.pi * Complex.I * (-ω₂) / ω₁) ^ k = 1 := by
      simpa only [mul_neg, neg_mul, neg_div] using hk
    obtain ⟨m, hm⟩ := (exp_div_mul_pow_eq_one_iff h₁ k).mp hk'
    exact hz (-m) (-k) (by push_cast; linear_combination -hm)
  rw [hgProdSymm_eq_inv_hyperbolicGamma_of_pos h, hgProdSymm_eq_inv_hyperbolicGamma_of_pos h,
    show ω₁ + ω₂ - (ω₁ + ω₂ - z) = z by ring, ← mul_inv,
    hyperbolicGamma_reflection h hden2 hden1, inv_one]

/-- Comparison bridge on `0 < (ω₁ / ω₂).im`: whenever the `hyperbolicGamma` denominator at
`ω₁ + ω₂ - z` is nonzero (and in particular on the nonvanishing domain of `hyperbolicGamma`),
`hyperbolicGammaUpper z ω₁ ω₂ = (hyperbolicGamma (ω₁ + ω₂ - z) ω₁ ω₂)⁻¹`. -/
theorem hyperbolicGammaUpper_eq_inv_hyperbolicGamma_reflection {z ω₁ ω₂ : ℂ}
    (h : 0 < (ω₁ / ω₂).im)
    (hden : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0) :
    hyperbolicGammaUpper z ω₁ ω₂ = (hyperbolicGamma (ω₁ + ω₂ - z) ω₁ ω₂)⁻¹ := by
  obtain ⟨h₁, _⟩ := ne_zero_of_div_im_pos h
  have hnum_ne : numFactorSymm z ω₁ ω₂ ≠ 0 := (numFactorSymm_eq_den h₁).symm ▸ hden
  rw [hyperbolicGammaUpper_eq_of_ne_zero (Or.inl hnum_ne)]
  exact hgProdSymm_eq_inv_hyperbolicGamma_of_pos h

/-- Direct equality bridge between `hyperbolicGamma` and `hyperbolicGammaUpper` on
`0 < (ω₁ / ω₂).im` whenever both denominator factors are nonzero. -/
theorem hyperbolicGammaUpper_eq_hyperbolicGamma_of_ne_zero {z ω₁ ω₂ : ℂ}
    (h : 0 < (ω₁ / ω₂).im)
    (hden₁ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0)
    (hden₂ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0) :
    hyperbolicGammaUpper z ω₁ ω₂ = hyperbolicGamma z ω₁ ω₂ := by
  rw [hyperbolicGammaUpper_eq_inv_hyperbolicGamma_reflection h hden₂]
  exact (eq_inv_of_mul_eq_one_right (hyperbolicGamma_reflection h hden₁ hden₂)).symm

private theorem hyperbolicGammaUpper_reflect {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im)
    (hpole : ∀ m n : ℕ, z ≠ -(m : ℂ) * ω₁ - (n : ℂ) * ω₂)
    (hzero : ∀ m n : ℕ, z ≠ ((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂) :
    hyperbolicGammaUpper z ω₁ ω₂ * hyperbolicGammaUpper (ω₁ + ω₂ - z) ω₁ ω₂ = 1 := by
  set w := ω₁ + ω₂ - z
  have hw_back : ω₁ + ω₂ - w = z := by dsimp [w]; ring
  dsimp only [hyperbolicGammaUpper, hgProdSymm]
  split_ifs with hz_both hw_both hw_both
  · exact absurd hw_both.1 (reflectFactorsSymm_ne_zero_of_both_zero h hz_both).1
  · obtain ⟨hn', hd'⟩ := reflectFactorsSymm_ne_zero_of_both_zero h hz_both
    exact inv_mul_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero hn' hd'))
  · obtain ⟨hn', hd'⟩ := reflectFactorsSymm_ne_zero_of_both_zero h hw_both
    rw [hw_back] at hn' hd' ⊢
    exact mul_inv_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero hn' hd'))
  · refine hgProdSymm_reflect_of_notMem_lattice h fun m n hmn ↦ ?_
    rcases le_or_gt m 0 with hm_le | hm_pos <;> rcases le_or_gt n 0 with hn_le | hn_pos
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = -(a : ℤ) := ⟨(-m).toNat, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = -(b : ℤ) := ⟨(-n).toNat, by omega⟩
      exact hpole a b (by push_cast at hmn; linear_combination hmn)
    · obtain ⟨b, rfl⟩ : ∃ b : ℕ, m = -(b : ℤ) := ⟨(-m).toNat, by omega⟩
      obtain ⟨a, rfl⟩ : ∃ a : ℕ, n = (a + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
      exact hz_both ((bothFactorsSymm_eq_zero_iff h).mpr ⟨a, b, by simpa using hmn⟩)
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = (a + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = -(b : ℤ) := ⟨(-n).toNat, by omega⟩
      exact hw_both ((bothFactorsSymm_eq_zero_iff h).mpr ⟨b, a, by
        dsimp [w]; push_cast at hmn ⊢; linear_combination -hmn⟩)
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = (a + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = (b + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
      exact hzero a b (by simpa using hmn)

/-- Reflection identity
`hyperbolicGammaSymm z ω₁ ω₂ * hyperbolicGammaSymm (ω₁ + ω₂ - z) ω₁ ω₂ = 1`
for `(ω₁ / ω₂).im ≠ 0` away from the pole and zero cones. -/
theorem hyperbolicGammaSymm_reflect {z ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0)
    (hpole : ∀ m n : ℕ, z ≠ -(m : ℂ) * ω₁ - (n : ℂ) * ω₂)
    (hzero : ∀ m n : ℕ, z ≠ ((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂) :
    hyperbolicGammaSymm z ω₁ ω₂ * hyperbolicGammaSymm (ω₁ + ω₂ - z) ω₁ ω₂ = 1 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [hyperbolicGammaSymm_eq_of_im_neg hlt, hyperbolicGammaSymm_eq_of_im_neg hlt,
      show ω₁ + ω₂ - z = ω₂ + ω₁ - z by ring]
    exact hyperbolicGammaUpper_reflect (div_swap_im_pos hlt)
      (fun m n h0 ↦ hpole n m (by linear_combination h0))
      (fun m n h0 ↦ hzero n m (by linear_combination h0))
  · rw [hyperbolicGammaSymm_eq_of_im_nonneg hgt.le, hyperbolicGammaSymm_eq_of_im_nonneg hgt.le]
    exact hyperbolicGammaUpper_reflect hgt hpole hzero

private theorem midpoint_notMem_lattice {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) (m n : ℤ) :
    (ω₁ + ω₂) / 2 ≠ (m : ℂ) * ω₁ + (n : ℂ) * ω₂ := fun heq ↦ by
  have := (int_mul_add_int_mul_eq_zero h (m := 2 * m - 1) (n := 2 * n - 1)
    (by push_cast; linear_combination -2 * heq)).1; omega

/-- Midpoint evaluation `hyperbolicGammaSymm ((ω₁ + ω₂) / 2) ω₁ ω₂ = 1` for
`(ω₁ / ω₂).im ≠ 0`. -/
@[simp]
theorem hyperbolicGammaSymm_half {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) :
    hyperbolicGammaSymm ((ω₁ + ω₂) / 2) ω₁ ω₂ = 1 := by
  suffices hU : ∀ τ : ℂ, 0 < τ.im → hyperbolicGammaUpper ((τ + 1) / 2) τ 1 = 1 by
    wlog hpos : 0 < (ω₁ / ω₂).im generalizing ω₁ ω₂
    · rw [hyperbolicGammaSymm_swap _ h, show (ω₁ + ω₂) / 2 = (ω₂ + ω₁) / 2 by ring]
      exact this (div_swap_im_ne_zero h) (div_swap_im_pos (lt_of_le_of_ne (not_lt.mp hpos) h))
    obtain ⟨h₁, h₂⟩ := ne_zero_of_div_im_ne_zero h
    rw [hyperbolicGammaSymm_eq_of_im_nonneg hpos.le]
    have hsc := hyperbolicGammaUpper_scale h₂ ((ω₁ / ω₂ + 1) / 2) (div_ne_zero h₁ h₂) one_ne_zero
    rw [show ω₂ * ((ω₁ / ω₂ + 1) / 2) = (ω₁ + ω₂) / 2 by field_simp [h₂],
      mul_div_cancel₀ _ h₂, mul_one] at hsc
    exact hsc.trans (hU (ω₁ / ω₂) hpos)
  let S : Set ℂ := {τ : ℂ | 0 < τ.im}
  have hS_open : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  let g : ℂ → ℂ := fun τ ↦ hgProdSymm ((τ + 1) / 2) τ 1
  have hden_ne : ∀ τ ∈ S, denFactorSymm ((τ + 1) / 2) τ 1 ≠ 0 := fun τ hτ hd0 ↦ by
    have hτ_im : 0 < (τ / 1).im := by simpa using (show 0 < τ.im from hτ)
    obtain ⟨b, n, hb⟩ := (denFactorSymm_eq_zero_iff hτ_im).mp hd0
    exact midpoint_notMem_lattice hτ_im.ne' (-(b : ℤ)) n (by push_cast; linear_combination hb)
  have hg_eq : ∀ τ ∈ S, hyperbolicGammaUpper ((τ + 1) / 2) τ 1 = g τ := fun τ hτ ↦
    hyperbolicGammaUpper_eq_of_ne_zero (Or.inr (hden_ne τ hτ))
  have hg_sq : ∀ τ ∈ S, g τ ^ 2 = 1 := fun τ hτ ↦ by
    have hτ_im : 0 < (τ / 1).im := by simpa using (show 0 < τ.im from hτ)
    have hrefl := hyperbolicGammaUpper_reflect (z := (τ + 1) / 2) hτ_im
      (fun m n h0 ↦ midpoint_notMem_lattice hτ_im.ne' (-(m : ℤ)) (-(n : ℤ))
        (by push_cast at h0 ⊢; linear_combination h0))
      (fun m n h0 ↦ midpoint_notMem_lattice hτ_im.ne' (m + 1) (n + 1)
        (by push_cast at h0 ⊢; linear_combination h0))
    rwa [show τ + 1 - (τ + 1) / 2 = (τ + 1) / 2 by ring, hg_eq τ hτ, ← sq] at hrefl
  have hg_cont : ContinuousOn g S := by
    have hτ_ne : ∀ τ ∈ S, τ ≠ 0 := fun τ hτ h0 ↦ by simp [S, h0] at hτ
    have hq_lt : ∀ τ ∈ S, ‖Complex.exp (-2 * Real.pi * Complex.I * 1 / τ)‖ < 1 := fun τ hτ ↦
      norm_exp_neg_two_pi_I_div_lt_one (by simpa using (show 0 < τ.im from hτ))
    have hqT_lt : ∀ τ ∈ S, ‖Complex.exp (2 * Real.pi * Complex.I * τ / 1)‖ < 1 := fun τ hτ ↦
      norm_exp_two_pi_I_div_lt_one (by simpa using (show 0 < τ.im from hτ))
    have hnum_cont : ContinuousOn (fun τ ↦ numFactorSymm ((τ + 1) / 2) τ 1) S := by
      simp only [numFactorSymm, TauCeti.qPochhammerInf_def]
      refine (continuousOn_const.sub (by fun_prop (disch := assumption))).mul
        (TauCeti.differentiableOn_tprod_one_sub_pow_mul hS_open
          (by fun_prop (disch := assumption)) hq_lt
          (by fun_prop (disch := assumption))).continuousOn
    have hden_cont : ContinuousOn (fun τ ↦ denFactorSymm ((τ + 1) / 2) τ 1) S := by
      simp only [denFactorSymm, TauCeti.qPochhammerInf_def]
      refine (continuousOn_const.sub (by fun_prop)).mul
        (TauCeti.differentiableOn_tprod_one_sub_pow_mul hS_open
          (by fun_prop) hqT_lt (by fun_prop)).continuousOn
    have hpre_cont : ContinuousOn
        (fun τ ↦ Complex.exp (-(Real.pi * Complex.I / 2) * bernoulliTwoTwo ((τ + 1) / 2) τ 1)) S :=
      by simp only [bernoulliTwoTwo_def]; fun_prop (disch := simp_all)
    exact hpre_cont.mul (hnum_cont.div hden_cont hden_ne)
  have hIS : Complex.I ∈ S := by change (0 : ℝ) < Complex.I.im; simp
  have hgI : g Complex.I = 1 := by
    dsimp only [g, hgProdSymm, numFactorSymm, denFactorSymm]
    have hbI : bernoulliTwoTwo ((Complex.I + 1) / 2) Complex.I 1 = 0 := by
      simp only [bernoulliTwoTwo_def, div_eq_mul_inv, mul_inv, inv_I, inv_one]; ring_nf; simp
    have hqI : Complex.exp (-2 * Real.pi * Complex.I * 1 / Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * Complex.I / 1) := by
      congr 1; simp only [div_eq_mul_inv, inv_I, inv_one]; ring_nf
    have hwI : Complex.exp (2 * Real.pi * Complex.I * ((Complex.I + 1) / 2) / Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * Complex.I / 1) =
        Complex.exp (2 * Real.pi * Complex.I * ((Complex.I + 1) / 2) / 1) := by
      rw [← Complex.exp_add]; congr 1
      simp only [div_eq_mul_inv, inv_I, inv_one]; ring_nf; simp [I_sq]; ring
    rw [hbI, mul_zero, Complex.exp_zero, one_mul, hqI, hwI, div_self (hden_ne Complex.I hIS)]
  intro τ hτ; rw [hg_eq τ hτ]
  let u := S ∩ g ⁻¹' {w : ℂ | 0 < w.re}; let v := S ∩ g ⁻¹' {w : ℂ | w.re < 0}
  have hu : IsOpen u :=
    hg_cont.isOpen_inter_preimage hS_open (isOpen_lt continuous_const continuous_re)
  have hv : IsOpen v :=
    hg_cont.isOpen_inter_preimage hS_open (isOpen_lt continuous_re continuous_const)
  have hsub : S ⊆ u ∪ v := fun x hx ↦ (sq_eq_one_iff.mp (hg_sq x hx)).imp
    (fun hx1 ↦ ⟨hx, by simp [hx1]⟩) (fun hx1 ↦ ⟨hx, by simp [hx1]⟩)
  by_contra hne1
  have hτ_neg1 : g τ = -1 := (sq_eq_one_iff.mp (hg_sq τ hτ)).resolve_left hne1
  obtain ⟨x, _, hxu, hxv⟩ := (convex_halfSpace_im_gt 0).isPreconnected u v hu hv hsub
    ⟨Complex.I, hIS, hIS, by simp [hgI]⟩ ⟨τ, hτ, hτ, by simp [hτ_neg1]⟩
  linarith [show 0 < (g x).re from hxu.2, show (g x).re < 0 from hxv.2]

private theorem star_I_eq : star (Complex.I : ℂ) = -Complex.I := by simp

private theorem star_ofReal_eq (r : ℝ) : star (r : ℂ) = r := by simp

private theorem star_exp_eq (w : ℂ) : star (Complex.exp w) = Complex.exp (star w) :=
  (Complex.exp_conj w).symm

private theorem star_sin_eq (w : ℂ) : star (Complex.sin w) = Complex.sin (star w) :=
  (Complex.sin_conj w).symm

private theorem star_factorsSymm {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    star (numFactorSymm z ω₁ ω₂) =
        denFactorSymm (star ω₂ + star ω₁ - star z) (star ω₂) (star ω₁) ∧
      star (denFactorSymm z ω₁ ω₂) =
        numFactorSymm (star ω₂ + star ω₁ - star z) (star ω₂) (star ω₁) := by
  obtain ⟨h₁, h₂⟩ := ne_zero_of_div_im_pos h
  have hs₁ : star ω₁ ≠ 0 := star_ne_zero.mpr h₁
  have hs₂ : star ω₂ ≠ 0 := star_ne_zero.mpr h₂
  have hq_star : star (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) =
      Complex.exp (2 * Real.pi * Complex.I * star ω₂ / star ω₁) := by
    rw [star_exp_eq]; congr 1
    simp only [star_div₀, star_mul', star_neg, star_ofNat, star_I_eq, star_ofReal_eq]; ring
  have hqT_star : star (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) =
      Complex.exp (-2 * Real.pi * Complex.I * star ω₁ / star ω₂) := by
    rw [star_exp_eq]; congr 1
    simp only [star_div₀, star_mul', star_ofNat, star_I_eq, star_ofReal_eq]; ring
  dsimp only [numFactorSymm, denFactorSymm]; refine ⟨?_, ?_⟩
  · rw [TauCeti.star_qPochhammerInf (norm_exp_neg_two_pi_I_div_lt_one h), star_mul', star_exp_eq,
      hq_star]
    congr 1; rw [← Complex.exp_add, show star (2 * Real.pi * Complex.I * z / ω₁) +
        2 * Real.pi * Complex.I * star ω₂ / star ω₁ =
        2 * Real.pi * Complex.I * (star ω₂ + star ω₁ - star z) / star ω₁ + -(2 * Real.pi * I) by
      simp only [star_div₀, star_mul', star_ofNat, star_I_eq, star_ofReal_eq]
      field_simp [hs₁]; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one,
      mul_one]
  · rw [TauCeti.star_qPochhammerInf (norm_exp_two_pi_I_div_lt_one h), star_exp_eq, hqT_star]
    congr 1; rw [← Complex.exp_add, show 2 * Real.pi * Complex.I *
          (star ω₂ + star ω₁ - star z) / star ω₂ +
        (-2 * Real.pi * Complex.I * star ω₁ / star ω₂) =
        star (2 * Real.pi * Complex.I * z / ω₂) + 2 * Real.pi * Complex.I by
      simp only [star_div₀, star_mul', star_ofNat, star_I_eq, star_ofReal_eq]
      field_simp [hs₂]; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem star_hgProdSymm {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    star (hgProdSymm z ω₁ ω₂) =
      (hgProdSymm (star ω₂ + star ω₁ - star z) (star ω₂) (star ω₁))⁻¹ := by
  obtain ⟨hs_num, hs_den⟩ := star_factorsSymm h; dsimp only [hgProdSymm]
  rw [star_mul', star_div₀, hs_num, hs_den, mul_inv, inv_div, ← Complex.exp_neg, star_exp_eq]
  congr 2
  rw [star_mul', bernoulliTwoTwo_star, ← bernoulliTwoTwo_sub_sum (star z) (star ω₂) (star ω₁)]
  simp only [star_neg, star_div₀, star_mul', star_ofNat, star_I_eq, star_ofReal_eq]; ring

private theorem star_div_im_pos {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    0 < (star ω₂ / star ω₁).im := by
  rw [← star_div₀, Complex.star_def, conj_im]; exact neg_pos.mpr (div_swap_im_lt_zero h)

private theorem hyperbolicGammaUpper_star (z : ℂ) {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    star (hyperbolicGammaUpper z ω₁ ω₂) =
      hyperbolicGammaUpper (star z) (star ω₂) (star ω₁) := by
  have hs_pos := star_div_im_pos h
  by_cases hpole_ex : ∃ m n : ℕ, z = -(m : ℂ) * ω₁ - (n : ℂ) * ω₂
  · obtain ⟨m, n, rfl⟩ := hpole_ex
    have hd1 : denFactorSymm (-(m : ℂ) * ω₁ - (n : ℂ) * ω₂) ω₁ ω₂ = 0 :=
      (denFactorSymm_eq_zero_iff h).mpr ⟨m, -(n : ℤ), by push_cast; ring⟩
    have hn1 : numFactorSymm (-(m : ℂ) * ω₁ - (n : ℂ) * ω₂) ω₁ ω₂ ≠ 0 := fun hn0 ↦ by
      obtain ⟨a, b, hab⟩ := (bothFactorsSymm_eq_zero_iff h).mp ⟨hn0, hd1⟩
      have := (int_mul_add_int_mul_eq_zero h.ne' (m := m - b) (n := n + a + 1)
        (by push_cast at hab ⊢; linear_combination -hab)).2; omega
    have hd2 : denFactorSymm (star (-(m : ℂ) * ω₁ - (n : ℂ) * ω₂)) (star ω₂) (star ω₁) = 0 :=
      (denFactorSymm_eq_zero_iff hs_pos).mpr ⟨n, -(m : ℤ), by
        simp only [star_sub, star_neg, star_mul', star_natCast]; push_cast; ring⟩
    have hn2 : numFactorSymm (star (-(m : ℂ) * ω₁ - (n : ℂ) * ω₂)) (star ω₂) (star ω₁) ≠ 0 :=
      fun hn0 ↦ by
        obtain ⟨a, b, hab⟩ := (bothFactorsSymm_eq_zero_iff hs_pos).mp ⟨hn0, hd2⟩
        have := (int_mul_add_int_mul_eq_zero hs_pos.ne' (m := n - b) (n := m + a + 1) (by
          simp only [star_sub, star_neg, star_mul', star_natCast] at hab
          push_cast at hab ⊢; linear_combination -hab)).2; omega
    rw [hyperbolicGammaUpper_eq_of_ne_zero (Or.inl hn1),
      hyperbolicGammaUpper_eq_of_ne_zero (Or.inl hn2)]
    dsimp only [denFactorSymm] at hd1 hd2
    rw [hd1, hd2, div_zero, div_zero, mul_zero, mul_zero, star_zero]
  by_cases hzero_ex : ∃ m n : ℕ, z = ((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂
  · obtain ⟨m, n, rfl⟩ := hzero_ex
    have hn1 : numFactorSymm (((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂) ω₁ ω₂ = 0 :=
      (numFactorSymm_eq_zero_iff h).mpr ⟨(m + 1 : ℕ), n, by push_cast; ring⟩
    have hd1 : denFactorSymm (((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂) ω₁ ω₂ ≠ 0 :=
      fun hd0 ↦ by
        obtain ⟨a, b, hab⟩ := (bothFactorsSymm_eq_zero_iff h).mp ⟨hn1, hd0⟩
        have := (int_mul_add_int_mul_eq_zero h.ne' (m := m + 1 + b) (n := n - a)
          (by push_cast at hab ⊢; linear_combination hab)).1; omega
    have hn2 : numFactorSymm (star (((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂))
        (star ω₂) (star ω₁) = 0 :=
      (numFactorSymm_eq_zero_iff hs_pos).mpr ⟨(n + 1 : ℕ), m, by
        simp only [star_add, star_mul', star_natCast]; push_cast; ring⟩
    have hd2 : denFactorSymm (star (((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂))
        (star ω₂) (star ω₁) ≠ 0 := fun hd0 ↦ by
      obtain ⟨a, b, hab⟩ := (bothFactorsSymm_eq_zero_iff hs_pos).mp ⟨hn2, hd0⟩
      have := (int_mul_add_int_mul_eq_zero hs_pos.ne' (m := n + 1 + b) (n := m - a) (by
        simp only [star_add, star_mul', star_natCast] at hab
        push_cast at hab ⊢; linear_combination hab)).1; omega
    rw [hyperbolicGammaUpper_eq_of_ne_zero (Or.inr hd1),
      hyperbolicGammaUpper_eq_of_ne_zero (Or.inr hd2)]
    dsimp only [numFactorSymm] at hn1 hn2
    rw [hn1, hn2, zero_div, zero_div, mul_zero, mul_zero, star_zero]
  push Not at hpole_ex hzero_ex
  obtain ⟨hs_num, hs_den⟩ := star_factorsSymm (z := z) h
  rw [hyperbolicGammaUpper]; split_ifs with hboth
  · have hback : star ω₂ + star ω₁ - star (ω₁ + ω₂ - z) = star z := by
      simp only [star_sub, star_add]; ring
    obtain ⟨hn', _⟩ := reflectFactorsSymm_ne_zero_of_both_zero h hboth
    obtain ⟨hs_num', _⟩ := star_factorsSymm (z := ω₁ + ω₂ - z) h; rw [hback] at hs_num'
    have hd_ne : denFactorSymm (star z) (star ω₂) (star ω₁) ≠ 0 :=
      hs_num' ▸ star_ne_zero.mpr hn'
    rw [star_inv₀, star_hgProdSymm h, hback, inv_inv,
      hyperbolicGammaUpper_eq_of_ne_zero (Or.inr hd_ne)]; rfl
  · rw [star_hgProdSymm h]
    have hnot_refl :
        ¬ (numFactorSymm (star ω₂ + star ω₁ - star z) (star ω₂) (star ω₁) = 0 ∧
          denFactorSymm (star ω₂ + star ω₁ - star z) (star ω₂) (star ω₁) = 0) := by
      rw [← hs_den, ← hs_num, star_eq_zero, star_eq_zero]
      exact fun ⟨hd0, hn0⟩ ↦ hboth ⟨hn0, hd0⟩
    have hrefl := hyperbolicGammaUpper_reflect hs_pos (z := star z)
      (fun m n h0 ↦ hpole_ex n m (star_injective (by
        simp only [star_sub, star_neg, star_mul', star_natCast]; linear_combination h0)))
      (fun m n h0 ↦ hzero_ex n m (star_injective (by
        simp only [star_add, star_mul', star_natCast]; linear_combination h0)))
    dsimp only [hyperbolicGammaUpper] at hrefl
    rw [ite_eq_right_iff.mpr fun hb ↦ absurd hb hnot_refl] at hrefl
    exact inv_eq_of_mul_eq_one_left hrefl

/-- Complex conjugation identity
`star (hyperbolicGammaSymm z ω₁ ω₂) = hyperbolicGammaSymm (star z) (star ω₂) (star ω₁)` for
`(ω₁ / ω₂).im ≠ 0`. -/
theorem hyperbolicGammaSymm_star (z : ℂ) {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) :
    star (hyperbolicGammaSymm z ω₁ ω₂) = hyperbolicGammaSymm (star z) (star ω₂) (star ω₁) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hgt' := div_swap_im_pos hlt; have hs_pos := star_div_im_pos hgt'
    rw [hyperbolicGammaSymm_eq_of_im_neg hlt,
      hyperbolicGammaSymm_swap (star z) (div_swap_im_lt_zero hs_pos).ne,
      hyperbolicGammaSymm_eq_of_im_nonneg hs_pos.le, hyperbolicGammaUpper_star z hgt']
  · rw [hyperbolicGammaSymm_eq_of_im_nonneg hgt.le,
      hyperbolicGammaSymm_eq_of_im_nonneg (star_div_im_pos hgt).le,
      hyperbolicGammaUpper_star z hgt]

private theorem two_mul_sin_eq_I_mul_exp (w : ℂ) :
    (Complex.I * Complex.exp (-Complex.I * w)) * (1 - Complex.exp (2 * Complex.I * w)) =
      2 * Complex.sin w := by
  calc (Complex.I * cexp (-I * w)) * (1 - cexp (2 * I * w))
      = I * (cexp (-I * w) - cexp (-I * w) * cexp (2 * I * w)) := by ring
    _ = I * (cexp (-(w * I)) - cexp (w * I)) := by
        rw [← Complex.exp_add, show -I * w + 2 * I * w = w * I by ring,
          show -I * w = -(w * I) by ring]
    _ = 2 * Complex.sin w := by rw [Complex.two_sin]; ring_nf

private theorem sin_ne_zero_of_exp_two_I_ne_one {w : ℂ} (hw : Complex.exp (2 * Complex.I * w) ≠ 1) :
    Complex.sin w ≠ 0 := fun hsin ↦ by
  have h := two_mul_sin_eq_I_mul_exp w; rw [hsin, mul_zero] at h
  exact (mul_eq_zero.mp h).elim (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _))
    (fun h2 ↦ hw (sub_eq_zero.mp h2).symm)

private theorem hgProdSymm_add_left (z : ℂ) {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im)
    (hw : Complex.exp (2 * Real.pi * Complex.I * z / ω₂) ≠ 1) :
    hgProdSymm (z + ω₁) ω₁ ω₂ = 2 * Complex.sin (Real.pi * z / ω₂) * hgProdSymm z ω₁ ω₂ := by
  obtain ⟨h₁, h₂⟩ := ne_zero_of_div_im_pos h
  have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (z + ω₁) / ω₁) =
      Complex.exp (2 * Real.pi * Complex.I * z / ω₁) := by
    rw [show 2 * Real.pi * Complex.I * (z + ω₁) / ω₁ =
      2 * Real.pi * Complex.I * z / ω₁ + 2 * Real.pi * Complex.I by field_simp [h₁],
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp2 : Complex.exp (2 * Real.pi * Complex.I * (z + ω₁) / ω₂) =
      Complex.exp (2 * Real.pi * Complex.I * z / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂) := by
    rw [show 2 * Real.pi * Complex.I * (z + ω₁) / ω₂ =
      2 * Real.pi * Complex.I * z / ω₂ + 2 * Real.pi * Complex.I * ω₁ / ω₂ by field_simp [h₂],
      Complex.exp_add]
  have hexpb : Complex.exp (-(Real.pi * Complex.I / 2) * bernoulliTwoTwo (z + ω₁) ω₁ ω₂) =
      Complex.exp (-(Real.pi * Complex.I / 2) * bernoulliTwoTwo z ω₁ ω₂) *
        (Complex.I * Complex.exp (-Complex.I * (Real.pi * z / ω₂))) := by
    rw [bernoulliTwoTwo_add_omega₁ z h₁ h₂,
      show -(Real.pi * Complex.I / 2) * (bernoulliTwoTwo z ω₁ ω₂ + 2 * z / ω₂ - 1) =
        -(Real.pi * Complex.I / 2) * bernoulliTwoTwo z ω₁ ω₂ +
          (Real.pi / 2 * Complex.I + -Complex.I * (Real.pi * z / ω₂)) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have hpoch := TauCeti.qPochhammerInf_eq_mul_shift (norm_exp_two_pi_I_div_lt_one h)
    (Complex.exp (2 * Real.pi * Complex.I * z / ω₂))
  have hsin := two_mul_sin_eq_I_mul_exp (Real.pi * z / ω₂)
  rw [show 2 * Complex.I * (Real.pi * z / ω₂) = 2 * Real.pi * Complex.I * z / ω₂ by ring] at hsin
  have h1w : 1 - Complex.exp (2 * Real.pi * Complex.I * z / ω₂) ≠ 0 := sub_ne_zero.mpr hw.symm
  dsimp only [hgProdSymm, numFactorSymm, denFactorSymm]
  rw [hexp1, hexp2, hexpb, hpoch, ← hsin, div_mul_eq_div_div_swap, div_eq_mul_inv (a := _ / _)]
  calc _ = (Complex.exp (-(Real.pi * Complex.I / 2) * bernoulliTwoTwo z ω₁ ω₂) *
          (Complex.I * Complex.exp (-Complex.I * (Real.pi * z / ω₂))) *
          (numFactorSymm z ω₁ ω₂ / denFactorSymm (z + ω₁) ω₁ ω₂)) *
          ((1 - Complex.exp (2 * Real.pi * Complex.I * z / ω₂)) *
            (1 - Complex.exp (2 * Real.pi * Complex.I * z / ω₂))⁻¹) := by
        dsimp only [numFactorSymm, denFactorSymm]; rw [hexp2, mul_inv_cancel₀ h1w, mul_one]
    _ = _ := by dsimp only [numFactorSymm, denFactorSymm]; rw [hexp2]; ring

private theorem hyperbolicGammaUpper_add_left (z : ℂ) {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im)
    (hw : Complex.exp (2 * Real.pi * Complex.I * z / ω₂) ≠ 1) :
    hyperbolicGammaUpper (z + ω₁) ω₁ ω₂ =
      2 * Complex.sin (Real.pi * z / ω₂) * hyperbolicGammaUpper z ω₁ ω₂ := by
  obtain ⟨h₁, h₂⟩ := ne_zero_of_div_im_pos h
  have hnum_eq : numFactorSymm (z + ω₁) ω₁ ω₂ = numFactorSymm z ω₁ ω₂ := by
    dsimp only [numFactorSymm]
    rw [show 2 * Real.pi * Complex.I * (z + ω₁) / ω₁ =
      2 * Real.pi * Complex.I * z / ω₁ + 2 * Real.pi * Complex.I by field_simp [h₁],
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hden_iff : denFactorSymm (z + ω₁) ω₁ ω₂ = 0 ↔ denFactorSymm z ω₁ ω₂ = 0 := by
    dsimp only [denFactorSymm]
    rw [show 2 * Real.pi * Complex.I * (z + ω₁) / ω₂ =
      2 * Real.pi * Complex.I * z / ω₂ + 2 * Real.pi * Complex.I * ω₁ / ω₂ by field_simp [h₂],
      Complex.exp_add, TauCeti.qPochhammerInf_eq_mul_shift (norm_exp_two_pi_I_div_lt_one h)
        (Complex.exp (2 * Real.pi * Complex.I * z / ω₂)),
      mul_eq_zero, or_iff_right (sub_ne_zero.mpr hw.symm)]
  have hcond : (numFactorSymm (z + ω₁) ω₁ ω₂ = 0 ∧ denFactorSymm (z + ω₁) ω₁ ω₂ = 0) ↔
      (numFactorSymm z ω₁ ω₂ = 0 ∧ denFactorSymm z ω₁ ω₂ = 0) := by rw [hnum_eq, hden_iff]
  dsimp only [hyperbolicGammaUpper]; split_ifs with hL hR hR
  · have hw' : Complex.exp (2 * Real.pi * Complex.I * (ω₁ + ω₂ - (z + ω₁)) / ω₂) ≠ 1 := by
      rw [show 2 * Real.pi * Complex.I * (ω₁ + ω₂ - (z + ω₁)) / ω₂ =
        2 * Real.pi * Complex.I + -(2 * Real.pi * Complex.I * z / ω₂) by field_simp [h₂]; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_neg]
      exact inv_ne_one.mpr hw
    have hprod := hgProdSymm_add_left (ω₁ + ω₂ - (z + ω₁)) h hw'
    rw [show ω₁ + ω₂ - (z + ω₁) + ω₁ = ω₁ + ω₂ - z by ring,
      show Real.pi * (ω₁ + ω₂ - (z + ω₁)) / ω₂ = Real.pi - Real.pi * z / ω₂ by
        field_simp [h₂]; ring, Complex.sin_pi_sub] at hprod
    have h2sin : 2 * Complex.sin (Real.pi * z / ω₂) ≠ 0 := mul_ne_zero two_ne_zero
      (sin_ne_zero_of_exp_two_I_ne_one
        (by simpa [show 2 * I * (Real.pi * z / ω₂) = 2 * Real.pi * I * z / ω₂ by ring] using hw))
    rw [hprod, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2sin, one_mul]
  · exact absurd (hcond.mp hL) hR
  · exact absurd (hcond.mpr hR) hL
  · exact hgProdSymm_add_left z h hw

private theorem hyperbolicGammaUpper_add_right (z : ℂ) {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im)
    (hw : Complex.exp (2 * Real.pi * Complex.I * z / ω₁) ≠ 1) :
    hyperbolicGammaUpper (z + ω₂) ω₁ ω₂ =
      2 * Complex.sin (Real.pi * z / ω₁) * hyperbolicGammaUpper z ω₁ ω₂ := by
  apply star_injective
  have hw_star : Complex.exp (2 * Real.pi * Complex.I * star z / star ω₁) ≠ 1 := by
    have heq : Complex.exp (2 * Real.pi * Complex.I * star z / star ω₁) =
        (star (Complex.exp (2 * Real.pi * Complex.I * z / ω₁)))⁻¹ := by
      rw [star_exp_eq, ← Complex.exp_neg]; congr 1
      simp only [star_div₀, star_mul', star_ofNat, star_I_eq, star_ofReal_eq]; ring
    intro h1; apply hw
    exact star_injective (by simpa [star_one] using inv_eq_one.mp (heq ▸ h1))
  rw [hyperbolicGammaUpper_star _ h, star_add,
    hyperbolicGammaUpper_add_left (star z) (star_div_im_pos h) hw_star,
    star_mul', star_mul', star_ofNat, star_sin_eq, star_div₀, star_mul', star_ofReal_eq,
    hyperbolicGammaUpper_star z h]

/-- Difference equation in `ω₁`:
`hyperbolicGammaSymm (z + ω₁) ω₁ ω₂ = 2 * sin(π z / ω₂) * hyperbolicGammaSymm z ω₁ ω₂` for
`(ω₁ / ω₂).im ≠ 0` and `exp(2π i z / ω₂) ≠ 1`. -/
theorem hyperbolicGammaSymm_add_left (z : ℂ) {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0)
    (hw : Complex.exp (2 * Real.pi * Complex.I * z / ω₂) ≠ 1) :
    hyperbolicGammaSymm (z + ω₁) ω₁ ω₂ =
      2 * Complex.sin (Real.pi * z / ω₂) * hyperbolicGammaSymm z ω₁ ω₂ := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [hyperbolicGammaSymm_eq_of_im_neg hlt, hyperbolicGammaSymm_eq_of_im_neg hlt]
    exact hyperbolicGammaUpper_add_right z (div_swap_im_pos hlt) hw
  · rw [hyperbolicGammaSymm_eq_of_im_nonneg hgt.le, hyperbolicGammaSymm_eq_of_im_nonneg hgt.le]
    exact hyperbolicGammaUpper_add_left z hgt hw

/-- Difference equation in `ω₂`:
`hyperbolicGammaSymm (z + ω₂) ω₁ ω₂ = 2 * sin(π z / ω₁) * hyperbolicGammaSymm z ω₁ ω₂` for
`(ω₁ / ω₂).im ≠ 0` and `exp(2π i z / ω₁) ≠ 1`. -/
theorem hyperbolicGammaSymm_add_right (z : ℂ) {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0)
    (hw : Complex.exp (2 * Real.pi * Complex.I * z / ω₁) ≠ 1) :
    hyperbolicGammaSymm (z + ω₂) ω₁ ω₂ =
      2 * Complex.sin (Real.pi * z / ω₁) * hyperbolicGammaSymm z ω₁ ω₂ := by
  rw [hyperbolicGammaSymm_swap (z + ω₂) h, hyperbolicGammaSymm_swap z h]
  exact hyperbolicGammaSymm_add_left z (div_swap_im_ne_zero h) hw

private theorem tendsto_exp_bernoulliTwoTwo_mul_hyperbolicGammaUpper {α : Type*} {l : Filter α}
    {z : α → ℂ} {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im)
    (hz1 : Tendsto (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * z x / ω₁)) l (𝓝 0))
    (hz2 : Tendsto (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * z x / ω₂)) l (𝓝 0)) :
    Tendsto
      (fun x ↦ Complex.exp (Real.pi * Complex.I / 2 * bernoulliTwoTwo (z x) ω₁ ω₂) *
        hyperbolicGammaUpper (z x) ω₁ ω₂) l (𝓝 1) := by
  have hnum : Tendsto (fun x ↦ numFactorSymm (z x) ω₁ ω₂) l (𝓝 1) :=
    TauCeti.tendsto_qPochhammerInf_of_tendsto_zero (norm_exp_neg_two_pi_I_div_lt_one h)
      (by simpa using hz1.mul tendsto_const_nhds)
  have hden : Tendsto (fun x ↦ denFactorSymm (z x) ω₁ ω₂) l (𝓝 1) :=
    TauCeti.tendsto_qPochhammerInf_of_tendsto_zero (norm_exp_two_pi_I_div_lt_one h) hz2
  have hdiv : Tendsto (fun x ↦ numFactorSymm (z x) ω₁ ω₂ / denFactorSymm (z x) ω₁ ω₂) l (𝓝 1) := by
    simpa [Pi.div_def] using hnum.div hden one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [hden.eventually_ne one_ne_zero] with x hx_den
  rw [hyperbolicGammaUpper_eq_of_ne_zero (Or.inr hx_den), ← mul_assoc, ← Complex.exp_add,
    show Real.pi * Complex.I / 2 * bernoulliTwoTwo (z x) ω₁ ω₂ +
      -(Real.pi * Complex.I / 2) * bernoulliTwoTwo (z x) ω₁ ω₂ = 0 by ring,
    Complex.exp_zero, one_mul]

/-- Primary sector asymptotic limit of `hyperbolicGammaSymm`: whenever `(ω₁ / ω₂).im ≠ 0` and
`exp(2π i z(x) / ω₁) → 0`, `exp(2π i z(x) / ω₂) → 0` along a filter `l`,
`exp(π i B_{2,2}(z(x) ∣ ω₁, ω₂) / 2) * hyperbolicGammaSymm (z(x)) ω₁ ω₂ → 1`. -/
theorem tendsto_exp_bernoulliTwoTwo_mul_hyperbolicGammaSymm {α : Type*} {l : Filter α}
    {z : α → ℂ} {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0)
    (hz1 : Tendsto (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * z x / ω₁)) l (𝓝 0))
    (hz2 : Tendsto (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * z x / ω₂)) l (𝓝 0)) :
    Tendsto
      (fun x ↦ Complex.exp (Real.pi * Complex.I / 2 * bernoulliTwoTwo (z x) ω₁ ω₂) *
        hyperbolicGammaSymm (z x) ω₁ ω₂) l (𝓝 1) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp only [hyperbolicGammaSymm_eq_of_im_neg hlt, bernoulliTwoTwo_symm _ ω₁ ω₂]
    exact tendsto_exp_bernoulliTwoTwo_mul_hyperbolicGammaUpper (div_swap_im_pos hlt) hz2 hz1
  · simp only [hyperbolicGammaSymm_eq_of_im_nonneg hgt.le]
    exact tendsto_exp_bernoulliTwoTwo_mul_hyperbolicGammaUpper hgt hz1 hz2

/-- Dual sector asymptotic limit of `hyperbolicGammaSymm`: whenever `(ω₁ / ω₂).im ≠ 0` and
`exp(-2π i z(x) / ω₁) → 0`, `exp(-2π i z(x) / ω₂) → 0` along a filter `l`,
`exp(-π i B_{2,2}(z(x) ∣ ω₁, ω₂) / 2) * hyperbolicGammaSymm (z(x)) ω₁ ω₂ → 1`. -/
theorem tendsto_exp_neg_bernoulliTwoTwo_mul_hyperbolicGammaSymm {α : Type*} {l : Filter α}
    {z : α → ℂ} {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0)
    (hz1 : Tendsto (fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * z x / ω₁)) l (𝓝 0))
    (hz2 : Tendsto (fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * z x / ω₂)) l (𝓝 0)) :
    Tendsto
      (fun x ↦ Complex.exp (-(Real.pi * Complex.I / 2) * bernoulliTwoTwo (z x) ω₁ ω₂) *
        hyperbolicGammaSymm (z x) ω₁ ω₂) l (𝓝 1) := by
  wlog hpos : 0 < (ω₁ / ω₂).im generalizing ω₁ ω₂
  · simp only [hyperbolicGammaSymm_swap _ h, bernoulliTwoTwo_symm _ ω₁ ω₂]
    exact this (div_swap_im_ne_zero h) hz2 hz1
      (div_swap_im_pos (lt_of_le_of_ne (not_lt.mp hpos) h))
  obtain ⟨h₁, h₂⟩ := ne_zero_of_div_im_pos hpos
  let w : α → ℂ := fun x ↦ ω₁ + ω₂ - z x
  have hshift : ∀ {u v : ℂ}, u ≠ 0 →
      Tendsto (fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * z x / u)) l (𝓝 0) →
      Tendsto (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (u + v - z x) / u)) l (𝓝 0) :=
    fun {u v} hu hzu ↦ by
      have heq : (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (u + v - z x) / u)) =
          fun x ↦ Complex.exp (2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I * v / u) *
            Complex.exp (-2 * Real.pi * Complex.I * z x / u) := by
        ext x; rw [← Complex.exp_add]; congr 1; field_simp [hu]; ring
      rw [heq]; simpa using tendsto_const_nhds.mul hzu
  have hw1 : Tendsto (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * w x / ω₁)) l (𝓝 0) :=
    hshift h₁ hz1
  have hw2 : Tendsto (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * w x / ω₂)) l (𝓝 0) := by
    simpa [w, add_comm ω₁ ω₂] using hshift h₂ hz2
  have htend := (tendsto_exp_bernoulliTwoTwo_mul_hyperbolicGammaSymm h hw1 hw2).inv₀ one_ne_zero
  rw [inv_one] at htend; refine htend.congr' ?_
  have hw1_q : Tendsto
      (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * w x / ω₁) *
        Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) l (𝓝 0) := by
    simpa using hw1.mul tendsto_const_nhds
  filter_upwards [hw1_q.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1)),
    hw2.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))] with x hx1 hx2
  have hn_ne : numFactorSymm (w x) ω₁ ω₂ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_exp_neg_two_pi_I_div_lt_one hpos) hx1
  have hd_ne : denFactorSymm (w x) ω₁ ω₂ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_exp_two_pi_I_div_lt_one hpos) hx2
  have hpole : ∀ m n : ℕ, z x ≠ -(m : ℂ) * ω₁ - (n : ℂ) * ω₂ := fun m n hzx ↦
    hn_ne ((numFactorSymm_eq_zero_iff hpos).mpr ⟨(m + 1 : ℕ), n, by
      dsimp [w]; rw [hzx]; push_cast; ring⟩)
  have hzero : ∀ m n : ℕ, z x ≠ ((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂ := fun m n hzx ↦
    hd_ne ((denFactorSymm_eq_zero_iff hpos).mpr ⟨m, -(n : ℤ), by
      dsimp [w]; rw [hzx]; push_cast; ring⟩)
  rw [mul_inv, bernoulliTwoTwo_sub_sum, ← Complex.exp_neg, neg_mul,
    inv_eq_of_mul_eq_one_left (hyperbolicGammaSymm_reflect h hpole hzero)]

end SymmetricExtension

end PaperLib.EllipticGamma
