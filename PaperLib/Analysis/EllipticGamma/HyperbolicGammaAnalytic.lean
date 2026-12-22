module

public import PaperLib.Analysis.EllipticGamma.HyperbolicGamma
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation

/-!
# Analytic Continuation, Asymptotics, and Residue of the Hyperbolic Gamma Function

This module develops the meromorphic continuation `EllipticGamma.hyperbolicGammaMer` of
Ruijsenaars' hyperbolic gamma function `EllipticGamma.hyperbolicGamma` for
$\mathrm{Im}(\omega_1 / \omega_2) > 0$. It proves holomorphicity outside the pole lattice,
nonvanishing away from the pole and zero lattices, reflection and period-shift functional
equations, almost-everywhere agreement with `hyperbolicGamma` along complex lines, uniform
vertical-strip asymptotics as $\mathrm{Im}(z) \to \pm\infty$ when
$\mathrm{Re}(\omega_1), \mathrm{Re}(\omega_2) > 0$, and the exact simple-pole residue at $z = 0$
via Dedekind's eta modular transformation. All proofs use standard Lean axioms only.

## Main declarations

* `EllipticGamma.hyperbolicGammaPoles`, `EllipticGamma.hyperbolicGammaZeros`: pole and zero
  lattices with defining, membership, and half-plane avoidance lemmas.
* `EllipticGamma.hyperbolicGammaMer`: analytic continuation removing removable denominator zeros.
* `EllipticGamma.differentiableAt_hyperbolicGammaMer`,
  `EllipticGamma.differentiableOn_hyperbolicGammaMer`, `EllipticGamma.hyperbolicGammaMer_ne_zero`,
  `EllipticGamma.hyperbolicGammaMer_reflection`, `EllipticGamma.hyperbolicGammaMer_add_omega₁`,
  `EllipticGamma.hyperbolicGammaMer_add_omega₂`: holomorphicity, nonvanishing, reflection, and
  period-shift equations.
* `EllipticGamma.hyperbolicGammaMer_eq_hyperbolicGamma_ae_line`,
  `EllipticGamma.hyperbolicGammaMer_eq_hyperbolicGamma_ae_vertical`: almost-everywhere coincidence.
* `EllipticGamma.hyperbolicGammaMer_asymptotic_neg`,
  `EllipticGamma.hyperbolicGammaMer_asymptotic_pos`: uniform vertical-strip asymptotics.
* `EllipticGamma.tendsto_mul_hyperbolicGammaMer_zero`,
  `EllipticGamma.tendsto_hyperbolicGammaMer_reflection_div_zero`: residue at $0$ and slope at
  $\omega_1 + \omega_2$.
-/

public section

open Complex Filter MeasureTheory
open scoped Real Topology

namespace EllipticGamma

open PaperLib.EllipticGamma

/-! ### Pole and zero lattices -/

section Lattices

private theorem re_neg_nat_lin (m n : ℕ) (ω₁ ω₂ : ℂ) :
    (-((m : ℂ) * ω₁ + (n : ℂ) * ω₂)).re = -(m * ω₁.re + n * ω₂.re) := by
  simp [Complex.mul_re]

/-- Pole lattice $\{-(m\omega_1 + n\omega_2) : m, n \in \mathbb{N}\}$ of the hyperbolic gamma
function. -/
def hyperbolicGammaPoles (ω₁ ω₂ : ℂ) : Set ℂ :=
  { z | ∃ m n : ℕ, z = -((m : ℂ) * ω₁ + (n : ℂ) * ω₂) }

/-- Explicit defining formula for `hyperbolicGammaPoles`. -/
theorem hyperbolicGammaPoles_def (ω₁ ω₂ : ℂ) :
    hyperbolicGammaPoles ω₁ ω₂ = { z | ∃ m n : ℕ, z = -((m : ℂ) * ω₁ + (n : ℂ) * ω₂) } := by
  rfl

/-- Membership criterion for `hyperbolicGammaPoles`. -/
@[simp, grind =]
theorem mem_hyperbolicGammaPoles_iff {z ω₁ ω₂ : ℂ} :
    z ∈ hyperbolicGammaPoles ω₁ ω₂ ↔ ∃ m n : ℕ, z = -((m : ℂ) * ω₁ + (n : ℂ) * ω₂) := by
  exact Iff.rfl

/-- Zero lattice $\{(m + 1)\omega_1 + (n + 1)\omega_2 : m, n \in \mathbb{N}\}$ of the hyperbolic
gamma function. -/
def hyperbolicGammaZeros (ω₁ ω₂ : ℂ) : Set ℂ :=
  { z | ∃ m n : ℕ, z = ((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂ }

/-- Explicit defining formula for `hyperbolicGammaZeros`. -/
theorem hyperbolicGammaZeros_def (ω₁ ω₂ : ℂ) :
    hyperbolicGammaZeros ω₁ ω₂ =
      { z | ∃ m n : ℕ, z = ((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂ } := by
  rfl

/-- Membership criterion for `hyperbolicGammaZeros`. -/
@[simp, grind =]
theorem mem_hyperbolicGammaZeros_iff {z ω₁ ω₂ : ℂ} :
    z ∈ hyperbolicGammaZeros ω₁ ω₂ ↔
      ∃ m n : ℕ, z = ((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂ := by
  exact Iff.rfl

/-- If both periods lie in the open right half-plane, then `0 < z.re` avoids
`hyperbolicGammaPoles`. -/
theorem not_mem_hyperbolicGammaPoles_of_re_pos {z ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) (hz : 0 < z.re) : z ∉ hyperbolicGammaPoles ω₁ ω₂ := by
  rintro ⟨m, n, rfl⟩
  rw [re_neg_nat_lin] at hz
  nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]

/-- If both periods lie in the open right half-plane and `z.re < ω₁.re + ω₂.re`, then `z` avoids
`hyperbolicGammaZeros`. -/
theorem not_mem_hyperbolicGammaZeros_of_re_lt {z ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) (hz : z.re < ω₁.re + ω₂.re) :
    z ∉ hyperbolicGammaZeros ω₁ ω₂ := by
  rintro ⟨m, n, rfl⟩
  simp [Complex.mul_re] at hz
  nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]

private theorem inv_re_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < w⁻¹.re := by
  rw [Complex.inv_re]
  exact div_pos hw (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hw)

/-- If both periods lie in the open right half-plane and `0 < (z / (ω₁ * ω₂)).re`, then `z` avoids
`hyperbolicGammaPoles`. -/
theorem not_mem_hyperbolicGammaPoles_of_re_div_mul_pos {z ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) (hz : 0 < (z / (ω₁ * ω₂)).re) :
    z ∉ hyperbolicGammaPoles ω₁ ω₂ := by
  have hω₁0 : ω₁ ≠ 0 := fun h ↦ by simp [h] at hω₁
  have hω₂0 : ω₂ ≠ 0 := fun h ↦ by simp [h] at hω₂
  rintro ⟨m, n, rfl⟩
  have hdiv : -((m : ℂ) * ω₁ + (n : ℂ) * ω₂) / (ω₁ * ω₂) =
      -((m : ℂ) * ω₂⁻¹ + (n : ℂ) * ω₁⁻¹) := by field_simp [hω₁0, hω₂0]
  rw [hdiv, re_neg_nat_lin] at hz
  nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n,
    inv_re_pos_of_re_pos hω₁, inv_re_pos_of_re_pos hω₂]

/-- If both periods lie in the open right half-plane, then any nonzero point with `0 ≤ z.re` avoids
`hyperbolicGammaPoles`. -/
theorem not_mem_hyperbolicGammaPoles_of_re_nonneg_of_ne_zero {z ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    z ∉ hyperbolicGammaPoles ω₁ ω₂ := by
  rintro ⟨m, n, rfl⟩
  rw [re_neg_nat_lin] at hz
  have hm0 : m = 0 := by
    by_contra hm
    have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hn0 : n = 0 := by
    by_contra hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  simp [hm0, hn0] at hz0

/-- Reflection `z ↦ ω₁ + ω₂ - z` exchanges avoidance of poles and zeros. -/
theorem sub_not_mem_hyperbolicGammaPoles_iff {z ω₁ ω₂ : ℂ} :
    ω₁ + ω₂ - z ∉ hyperbolicGammaPoles ω₁ ω₂ ↔ z ∉ hyperbolicGammaZeros ω₁ ω₂ := by
  simp only [mem_hyperbolicGammaPoles_iff, mem_hyperbolicGammaZeros_iff, not_iff_not]
  constructor <;> rintro ⟨m, n, h⟩ <;> refine ⟨m, n, ?_⟩ <;>
    (push_cast at h ⊢; linear_combination -h)

private theorem add_omega₁_not_mem_poles {z ω₁ ω₂ : ℂ} (hz : z ∉ hyperbolicGammaPoles ω₁ ω₂) :
    z + ω₁ ∉ hyperbolicGammaPoles ω₁ ω₂ := by
  rintro ⟨m, n, h⟩; exact hz ⟨m + 1, n, by push_cast; linear_combination h⟩

private theorem add_omega₂_not_mem_poles {z ω₁ ω₂ : ℂ} (hz : z ∉ hyperbolicGammaPoles ω₁ ω₂) :
    z + ω₂ ∉ hyperbolicGammaPoles ω₁ ω₂ := by
  rintro ⟨m, n, h⟩; exact hz ⟨m, n + 1, by push_cast; linear_combination h⟩

end Lattices

/-! ### Meromorphic continuation `hyperbolicGammaMer` -/

section Continuation

/-- Analytic continuation of Ruijsenaars' hyperbolic gamma function to the complement of
`hyperbolicGammaPoles ω₁ ω₂`. -/
noncomputable def hyperbolicGammaMer (z ω₁ ω₂ : ℂ) : ℂ :=
  if TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0
  then hyperbolicGamma z ω₁ ω₂
  else (hyperbolicGamma (ω₁ + ω₂ - z) ω₁ ω₂)⁻¹

/-- Explicit defining formula for `hyperbolicGammaMer`. -/
theorem hyperbolicGammaMer_def (z ω₁ ω₂ : ℂ) :
    hyperbolicGammaMer z ω₁ ω₂ =
      if TauCeti.qPochhammerInf
          (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
          (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0
      then hyperbolicGamma z ω₁ ω₂
      else (hyperbolicGamma (ω₁ + ω₂ - z) ω₁ ω₂)⁻¹ := by
  rfl

/-- Wherever the denominator `qPochhammerInf` factor is nonzero, `hyperbolicGammaMer` agrees
with `hyperbolicGamma`. -/
theorem hyperbolicGammaMer_eq_hyperbolicGamma {z ω₁ ω₂ : ℂ}
    (hden : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0) :
    hyperbolicGammaMer z ω₁ ω₂ = hyperbolicGamma z ω₁ ω₂ := by
  rw [hyperbolicGammaMer_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hden).elim

/-- Wherever the reflected denominator `qPochhammerInf` factor is nonzero (and
`0 < (ω₁ / ω₂).im`), `hyperbolicGammaMer z` equals `(hyperbolicGamma (ω₁ + ω₂ - z) ω₁ ω₂)⁻¹`. -/
theorem hyperbolicGammaMer_eq_inv_reflection {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hden₂ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0) :
    hyperbolicGammaMer z ω₁ ω₂ = (hyperbolicGamma (ω₁ + ω₂ - z) ω₁ ω₂)⁻¹ := by
  rw [hyperbolicGammaMer_def]
  split_ifs with hden₁
  · exact eq_inv_of_mul_eq_one_right (hyperbolicGamma_reflection hω hden₁ hden₂)
  · rfl

end Continuation

/-! ### Private modular and lattice helpers -/

section Helpers

private theorem two_pi_I_ne_zero : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem norm_q_lt_one {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)‖ < 1 := by
  simpa [mul_div_assoc] using UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨ω₁ / ω₂, hω⟩

private theorem norm_qt_lt_one {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)‖ < 1 := by
  have hne := ne_zero_of_div_im_pos hω
  have him : 0 < (-ω₂ / ω₁).im := by
    have heq : -ω₂ / ω₁ = (-(⟨ω₁ / ω₂, hω⟩ : UpperHalfPlane) : ℂ)⁻¹ := by
      change -ω₂ / ω₁ = (-(ω₁ / ω₂))⁻¹; field_simp [hne.1, hne.2]
    rw [heq]; exact UpperHalfPlane.im_inv_neg_coe_pos ⟨ω₁ / ω₂, hω⟩
  simpa [show (2 : ℂ) * π * I * (-ω₂ / ω₁) = -2 * π * I * ω₂ / ω₁ by ring] using
    UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨-ω₂ / ω₁, him⟩

private theorem int_linear_indep {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : ℂ) * ω₁ + (b₁ : ℂ) * ω₂ = (a₂ : ℂ) * ω₁ + (b₂ : ℂ) * ω₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hne := ne_zero_of_div_im_pos hω
  have hdiv : ((a₁ - a₂ : ℤ) : ℂ) * (ω₁ / ω₂) + ((b₁ - b₂ : ℤ) : ℂ) = 0 := by
    push_cast; field_simp [hne.2]; linear_combination h
  have him := congr_arg Complex.im hdiv
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, Complex.zero_im] at him
  have ha : a₁ = a₂ := by
    have : ((a₁ - a₂ : ℤ) : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hω.ne'
    have hsub : a₁ - a₂ = 0 := by exact_mod_cast this
    omega
  subst ha
  have h2 : ((b₁ - b₂ : ℤ) : ℂ) * ω₂ = 0 := by push_cast; linear_combination h
  have hsub : b₁ - b₂ = 0 := by exact_mod_cast (mul_eq_zero.mp h2).resolve_right hne.2
  exact ⟨rfl, by omega⟩

private theorem den_eq_zero_imp {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (h0 : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) = 0) :
    ∃ (m : ℤ) (k : ℕ), z = -((m : ℂ) * ω₁ + (k : ℂ) * ω₂) := by
  have hne := ne_zero_of_div_im_pos hω
  have hex : ∃ k : ℕ, cexp (-2 * π * I * z / ω₁) * cexp (-2 * π * I * ω₂ / ω₁) ^ k = 1 := by
    by_contra hall; push Not at hall
    exact TauCeti.qPochhammerInf_ne_zero (norm_qt_lt_one hω) hall h0
  rcases hex with ⟨k, hk⟩
  rw [← exp_natCast_mul, ← Complex.exp_add, Complex.exp_eq_one_iff] at hk
  rcases hk with ⟨m, hm⟩
  have hm' := congr_arg (· * ω₁) hm; field_simp [hne.1] at hm'
  exact ⟨m, k, by linear_combination -hm'⟩

private theorem num_eq_zero_imp {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (h0 : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
      (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) = 0) :
    ∃ (j : ℕ) (n : ℤ), z = ((j + 1 : ℕ) : ℂ) * ω₁ + (-(n : ℤ) : ℂ) * ω₂ := by
  have hne := ne_zero_of_div_im_pos hω
  have hex : ∃ j : ℕ, cexp (-2 * π * I * z / ω₂) * cexp (2 * π * I * ω₁ / ω₂) *
      cexp (2 * π * I * ω₁ / ω₂) ^ j = 1 := by
    by_contra hall; push Not at hall
    exact TauCeti.qPochhammerInf_ne_zero (norm_q_lt_one hω) hall h0
  rcases hex with ⟨j, hj⟩
  rw [← exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_one_iff] at hj
  rcases hj with ⟨n, hn⟩
  have hn' := congr_arg (· * ω₂) hn; field_simp [hne.2] at hn'
  exact ⟨j, n, by push_cast; linear_combination -hn'⟩

private theorem reflection_factors_ne_zero_of_den_eq_zero {z ω₁ ω₂ : ℂ}
    (hω : 0 < (ω₁ / ω₂).im) (hp : z ∉ hyperbolicGammaPoles ω₁ ω₂)
    (h0 : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) = 0) :
    TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 ∧
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₂) *
          Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
        (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0 := by
  rcases den_eq_zero_imp hω h0 with ⟨m, k, hz⟩
  have hm_neg : m < 0 := by
    by_contra hm_nonneg; push Not at hm_nonneg
    have hcast : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hm_nonneg
    exact hp ⟨m.toNat, k, by rw [hz, hcast]⟩
  have hw : ω₁ + ω₂ - z = ((1 + m : ℤ) : ℂ) * ω₁ + ((1 + (k : ℤ) : ℤ) : ℂ) * ω₂ := by
    rw [hz]; push_cast; ring
  refine ⟨fun hden2 ↦ ?_, fun hnum2 ↦ ?_⟩
  · rcases den_eq_zero_imp hω hden2 with ⟨m', k', hw'⟩
    have ⟨_, hb⟩ := int_linear_indep hω
      (show ((1 + m : ℤ) : ℂ) * ω₁ + ((1 + (k : ℤ) : ℤ) : ℂ) * ω₂ =
        ((-m' : ℤ) : ℂ) * ω₁ + ((-(k' : ℤ) : ℤ) : ℂ) * ω₂ by rw [← hw, hw']; push_cast; ring)
    omega
  · rcases num_eq_zero_imp hω hnum2 with ⟨j, n, hw'⟩
    have ⟨ha, _⟩ := int_linear_indep hω
      (show ((1 + m : ℤ) : ℂ) * ω₁ + ((1 + (k : ℤ) : ℤ) : ℂ) * ω₂ =
        (((j + 1 : ℕ) : ℤ) : ℂ) * ω₁ + ((-n : ℤ) : ℂ) * ω₂ by rw [← hw, hw']; push_cast; ring)
    omega

private theorem differentiableAt_bernoulliTwoTwo (z ω₁ ω₂ : ℂ) :
    DifferentiableAt ℂ (fun w ↦ bernoulliTwoTwo w ω₁ ω₂) z := by
  have hfun : (fun w ↦ bernoulliTwoTwo w ω₁ ω₂) =
      fun w ↦ (w ^ 2 - w * (ω₁ + ω₂)) / (ω₁ * ω₂) +
        ((ω₁ + ω₂) ^ 2 + ω₁ * ω₂) / (6 * (ω₁ * ω₂)) := by
    ext w; exact bernoulliTwoTwo_def w ω₁ ω₂
  rw [hfun]; fun_prop

private theorem differentiableAt_hyperbolicGamma {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hden : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0) :
    DifferentiableAt ℂ (fun w ↦ hyperbolicGamma w ω₁ ω₂) z := by
  have hexp := ((differentiableAt_bernoulliTwoTwo z ω₁ ω₂).const_mul (π * I / 2)).cexp
  have hnum : DifferentiableAt ℂ (fun w ↦ TauCeti.qPochhammerInf
      (cexp (-2 * π * I * w / ω₂) * cexp (2 * π * I * ω₁ / ω₂))
      (cexp (2 * π * I * ω₁ / ω₂))) z :=
    (TauCeti.differentiable_qPochhammerInf_left (norm_q_lt_one hω) _).comp z (by fun_prop)
  have hden_d : DifferentiableAt ℂ (fun w ↦ TauCeti.qPochhammerInf
      (cexp (-2 * π * I * w / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁))) z :=
    (TauCeti.differentiable_qPochhammerInf_left (norm_qt_lt_one hω) _).comp z (by fun_prop)
  have hfun : (fun w ↦ hyperbolicGamma w ω₁ ω₂) =
      fun w ↦ cexp (π * I / 2 * bernoulliTwoTwo w ω₁ ω₂) *
        TauCeti.qPochhammerInf (cexp (-2 * π * I * w / ω₂) * cexp (2 * π * I * ω₁ / ω₂))
          (cexp (2 * π * I * ω₁ / ω₂)) /
        TauCeti.qPochhammerInf (cexp (-2 * π * I * w / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁)) := by
    ext w; exact hyperbolicGamma_def w ω₁ ω₂
  rw [hfun]; exact (hexp.mul hnum).div hden_d hden

private theorem ae_den_ne_zero_line {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (a : ℂ) {b : ℂ} (hb : b ≠ 0) :
    ∀ᵐ t : ℝ, TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (a + b * (t : ℂ)) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 := by
  let S : Set ℝ := { t : ℝ | TauCeti.qPochhammerInf
    (cexp (-2 * π * I * (a + b * (t : ℂ)) / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁)) = 0 }
  have hsub : S ⊆
      Set.range (fun p : ℤ × ℕ ↦ ((-((p.1 : ℂ) * ω₁ + (p.2 : ℂ) * ω₂) - a) / b).re) := by
    intro t ht; rcases den_eq_zero_imp hω ht with ⟨m, k, hmk⟩
    have ht_eq : (t : ℂ) = (-((m : ℂ) * ω₁ + (k : ℂ) * ω₂) - a) / b := by
      rw [eq_div_iff hb]; linear_combination hmk
    exact ⟨(m, k), by simpa [Complex.ofReal_re] using (congr_arg Complex.re ht_eq).symm⟩
  rw [ae_iff]; simpa [S] using ((Set.countable_range _).mono hsub).measure_zero volume

end Helpers

/-! ### Holomorphicity, nonvanishing, reflection, and shift equations -/

section AnalyticProperties

/-- `hyperbolicGammaMer` is complex differentiable at every point outside
`hyperbolicGammaPoles ω₁ ω₂`. -/
theorem differentiableAt_hyperbolicGammaMer {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hz : z ∉ hyperbolicGammaPoles ω₁ ω₂) :
    DifferentiableAt ℂ (fun w ↦ hyperbolicGammaMer w ω₁ ω₂) z := by
  have hqt := norm_qt_lt_one hω
  by_cases hden : TauCeti.qPochhammerInf
      (cexp (-2 * π * I * z / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁)) ≠ 0
  · have hcont : ContinuousAt (fun w ↦ TauCeti.qPochhammerInf
        (cexp (-2 * π * I * w / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁))) z :=
      (TauCeti.continuous_qPochhammerInf_left hqt).continuousAt.comp (by fun_prop)
    have hev : (fun w ↦ hyperbolicGammaMer w ω₁ ω₂) =ᶠ[𝓝 z] (fun w ↦ hyperbolicGamma w ω₁ ω₂) := by
      filter_upwards [hcont.eventually_ne hden] with w hw
      exact hyperbolicGammaMer_eq_hyperbolicGamma hw
    exact (differentiableAt_hyperbolicGamma hω hden).congr_of_eventuallyEq hev
  · push Not at hden
    have ⟨hden2, hnum2⟩ := reflection_factors_ne_zero_of_den_eq_zero hω hz hden
    have hcont2 : ContinuousAt (fun w ↦ TauCeti.qPochhammerInf
        (cexp (-2 * π * I * (ω₁ + ω₂ - w) / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁))) z :=
      (TauCeti.continuous_qPochhammerInf_left hqt).continuousAt.comp (by fun_prop)
    have hev : (fun w ↦ hyperbolicGammaMer w ω₁ ω₂) =ᶠ[𝓝 z]
        (fun w ↦ (hyperbolicGamma (ω₁ + ω₂ - w) ω₁ ω₂)⁻¹) := by
      filter_upwards [hcont2.eventually_ne hden2] with w hw
      exact hyperbolicGammaMer_eq_inv_reflection hω hw
    have hdiff_r := (differentiableAt_hyperbolicGamma hω hden2).comp z
      (by fun_prop : DifferentiableAt ℂ (fun w ↦ ω₁ + ω₂ - w) z)
    exact (hdiff_r.inv (hyperbolicGamma_ne_zero hnum2 hden2)).congr_of_eventuallyEq hev

/-- `hyperbolicGammaMer` is holomorphic on the complement of `hyperbolicGammaPoles ω₁ ω₂`. -/
theorem differentiableOn_hyperbolicGammaMer {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) :
    DifferentiableOn ℂ (fun w ↦ hyperbolicGammaMer w ω₁ ω₂) (hyperbolicGammaPoles ω₁ ω₂)ᶜ :=
  fun _ hz ↦ (differentiableAt_hyperbolicGammaMer hω hz).differentiableWithinAt

/-- `hyperbolicGammaMer` is nonzero away from `hyperbolicGammaPoles` and `hyperbolicGammaZeros`. -/
theorem hyperbolicGammaMer_ne_zero {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hp : z ∉ hyperbolicGammaPoles ω₁ ω₂) (hz : z ∉ hyperbolicGammaZeros ω₁ ω₂) :
    hyperbolicGammaMer z ω₁ ω₂ ≠ 0 := by
  have hne := ne_zero_of_div_im_pos hω
  by_cases hden : TauCeti.qPochhammerInf
      (cexp (-2 * π * I * z / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁)) ≠ 0
  · rw [hyperbolicGammaMer_eq_hyperbolicGamma hden]
    refine hyperbolicGamma_ne_zero (fun hnum0 ↦ ?_) hden
    rcases num_eq_zero_imp hω hnum0 with ⟨j, n, hz_eq⟩
    by_cases hn : 0 ≤ n
    · apply hden
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul (norm_qt_lt_one hω) _ (n.toNat + 1),
        TauCeti.qPochhammer_eq_zero_iff.mpr ⟨n.toNat, Nat.lt_succ_self _, ?_⟩, zero_mul]
      rw [← exp_natCast_mul, ← Complex.exp_add, hz_eq]
      have htoNat : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg hn
      let k : ℤ := -((j + 1 : ℕ) : ℤ)
      have hexp : -2 * π * I * (((j + 1 : ℕ) : ℂ) * ω₁ + (-(n : ℤ) : ℂ) * ω₂) / ω₁ +
          (n.toNat : ℂ) * (-2 * π * I * ω₂ / ω₁) = (k : ℂ) * (2 * π * I) := by
        rw [htoNat]; dsimp only [k]; field_simp [hne.1]; push_cast; ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    · push Not at hn
      have hcast : ((((-n - 1).toNat + 1 : ℕ) : ℂ)) = (-(n : ℤ) : ℂ) := by
        have h1 : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
        have h2 : (((-n - 1).toNat + 1 : ℕ) : ℤ) = -n := by omega
        exact_mod_cast h2
      exact hz ⟨j, (-n - 1).toNat, by rw [hz_eq, hcast]⟩
  · push Not at hden
    have ⟨hden2, hnum2⟩ := reflection_factors_ne_zero_of_den_eq_zero hω hp hden
    rw [hyperbolicGammaMer_eq_inv_reflection hω hden2]
    exact inv_ne_zero (hyperbolicGamma_ne_zero hnum2 hden2)

/-- **Reflection law** for `hyperbolicGammaMer` across the pole- and zero-free domain. -/
theorem hyperbolicGammaMer_reflection {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hp : z ∉ hyperbolicGammaPoles ω₁ ω₂) (hz : z ∉ hyperbolicGammaZeros ω₁ ω₂) :
    hyperbolicGammaMer (ω₁ + ω₂ - z) ω₁ ω₂ * hyperbolicGammaMer z ω₁ ω₂ = 1 := by
  have hp_refl := sub_not_mem_hyperbolicGammaPoles_iff.mpr hz
  by_cases hden1 : TauCeti.qPochhammerInf
      (cexp (-2 * π * I * z / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁)) ≠ 0
  · by_cases hden2 : TauCeti.qPochhammerInf
        (cexp (-2 * π * I * (ω₁ + ω₂ - z) / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁)) ≠ 0
    · rw [hyperbolicGammaMer_eq_hyperbolicGamma hden1, hyperbolicGammaMer_eq_hyperbolicGamma hden2]
      exact hyperbolicGamma_reflection hω hden1 hden2
    · push Not at hden2
      have ⟨hden1', hnum1'⟩ := reflection_factors_ne_zero_of_den_eq_zero hω hp_refl hden2
      have hinv : ω₁ + ω₂ - (ω₁ + ω₂ - z) = z := by ring
      rw [hinv] at hden1' hnum1'
      rw [hyperbolicGammaMer_eq_hyperbolicGamma hden1,
        hyperbolicGammaMer_eq_inv_reflection hω (by simpa [hinv] using hden1'), hinv]
      exact inv_mul_cancel₀ (hyperbolicGamma_ne_zero hnum1' hden1')
  · push Not at hden1
    have ⟨hden2, hnum2⟩ := reflection_factors_ne_zero_of_den_eq_zero hω hp hden1
    rw [hyperbolicGammaMer_eq_hyperbolicGamma hden2, hyperbolicGammaMer_eq_inv_reflection hω hden2]
    exact mul_inv_cancel₀ (hyperbolicGamma_ne_zero hnum2 hden2)

/-- Almost-everywhere coincidence of `hyperbolicGammaMer` and `hyperbolicGamma` along any
nonconstant complex line $t \mapsto a + b t$ ($b \neq 0$). -/
theorem hyperbolicGammaMer_eq_hyperbolicGamma_ae_line {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (a : ℂ) {b : ℂ} (hb : b ≠ 0) :
    ∀ᵐ t : ℝ, hyperbolicGammaMer (a + b * (t : ℂ)) ω₁ ω₂ =
      hyperbolicGamma (a + b * (t : ℂ)) ω₁ ω₂ := by
  filter_upwards [ae_den_ne_zero_line hω a hb] with t ht
  exact hyperbolicGammaMer_eq_hyperbolicGamma ht

/-- Almost-everywhere coincidence of `hyperbolicGammaMer` and `hyperbolicGamma` along any
vertical line $t \mapsto a + i t$. -/
theorem hyperbolicGammaMer_eq_hyperbolicGamma_ae_vertical {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (a : ℂ) :
    ∀ᵐ t : ℝ, hyperbolicGammaMer (a + Complex.I * (t : ℂ)) ω₁ ω₂ =
      hyperbolicGamma (a + Complex.I * (t : ℂ)) ω₁ ω₂ :=
  hyperbolicGammaMer_eq_hyperbolicGamma_ae_line hω a Complex.I_ne_zero

private theorem eq_of_tendsto_of_den_ne_zero {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    {f g : ℂ → ℂ} (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (hfg : ∀ w : ℂ, TauCeti.qPochhammerInf
      (cexp (-2 * π * I * w / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁)) ≠ 0 → f w = g w) :
    f z = g z := by
  have hzero : volume { r : ℝ | ¬ TauCeti.qPochhammerInf
      (cexp (-2 * π * I * (z + (r : ℂ)) / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁)) ≠ 0 } = 0 := by
    simpa [one_mul, ae_iff] using ae_den_ne_zero_line hω z one_ne_zero
  have hex : ∀ n : ℕ, ∃ r ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
      TauCeti.qPochhammerInf (cexp (-2 * π * I * (z + (r : ℂ)) / ω₁))
        (cexp (-2 * π * I * ω₂ / ω₁)) ≠ 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hvol : volume (Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) ≠ 0 := by
      rw [Real.volume_Ioo, sub_zero, ne_eq, ENNReal.ofReal_eq_zero]; linarith
    by_contra hall; push Not at hall
    have hsub : Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆
        { r : ℝ | ¬ TauCeti.qPochhammerInf
          (cexp (-2 * π * I * (z + (r : ℂ)) / ω₁)) (cexp (-2 * π * I * ω₂ / ω₁)) ≠ 0 } :=
      fun r hr hne ↦ hne (hall r hr)
    exact hvol (measure_mono_null hsub hzero)
  choose t ht_mem ht_ne using hex
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ (ht_mem n).1.le) (fun n ↦ (ht_mem n).2.le)
  have hseq : Tendsto (fun n : ℕ ↦ z + (t n : ℂ)) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_lim)
  exact tendsto_nhds_unique (hf.tendsto.comp hseq)
    ((hg.tendsto.comp hseq).congr fun n ↦ (hfg _ (ht_ne n)).symm)

/-- **First-period shift equation** for `hyperbolicGammaMer` on the pole-free domain. -/
theorem hyperbolicGammaMer_add_omega₁ {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hp : z ∉ hyperbolicGammaPoles ω₁ ω₂) :
    hyperbolicGammaMer (z + ω₁) ω₁ ω₂ =
      2 * Complex.sin (Real.pi * z / ω₂) * hyperbolicGammaMer z ω₁ ω₂ := by
  have hne := ne_zero_of_div_im_pos hω
  have hf : ContinuousAt (fun w ↦ hyperbolicGammaMer (w + ω₁) ω₁ ω₂) z :=
    ContinuousAt.comp (g := fun w ↦ hyperbolicGammaMer w ω₁ ω₂) (f := fun w ↦ w + ω₁)
      (differentiableAt_hyperbolicGammaMer hω (add_omega₁_not_mem_poles hp)).continuousAt
      (by fun_prop)
  have hg : ContinuousAt (fun w ↦ 2 * Complex.sin (π * w / ω₂) * hyperbolicGammaMer w ω₁ ω₂) z :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ 2 * Complex.sin (π * w / ω₂)) z).mul
      (differentiableAt_hyperbolicGammaMer hω hp).continuousAt
  refine eq_of_tendsto_of_den_ne_zero hω hf hg fun w hw ↦ ?_
  have harg : cexp (-2 * π * I * (w + ω₁) / ω₁) = cexp (-2 * π * I * w / ω₁) := by
    rw [show -2 * π * I * (w + ω₁) / ω₁ = -2 * π * I * w / ω₁ + -(2 * π * I) by
      field_simp [hne.1]; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I,
      inv_one, mul_one]
  rw [hyperbolicGammaMer_eq_hyperbolicGamma (by rw [harg]; exact hw),
    hyperbolicGammaMer_eq_hyperbolicGamma hw]
  exact hyperbolicGamma_add_omega₁ w hω

/-- **Second-period shift equation** for `hyperbolicGammaMer` on the pole-free domain. -/
theorem hyperbolicGammaMer_add_omega₂ {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hp : z ∉ hyperbolicGammaPoles ω₁ ω₂) :
    hyperbolicGammaMer (z + ω₂) ω₁ ω₂ =
      2 * Complex.sin (Real.pi * z / ω₁) * hyperbolicGammaMer z ω₁ ω₂ := by
  have hqt := norm_qt_lt_one hω
  have hf : ContinuousAt (fun w ↦ hyperbolicGammaMer (w + ω₂) ω₁ ω₂) z :=
    ContinuousAt.comp (g := fun w ↦ hyperbolicGammaMer w ω₁ ω₂) (f := fun w ↦ w + ω₂)
      (differentiableAt_hyperbolicGammaMer hω (add_omega₂_not_mem_poles hp)).continuousAt
      (by fun_prop)
  have hg : ContinuousAt (fun w ↦ 2 * Complex.sin (π * w / ω₁) * hyperbolicGammaMer w ω₁ ω₂) z :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ 2 * Complex.sin (π * w / ω₁)) z).mul
      (differentiableAt_hyperbolicGammaMer hω hp).continuousAt
  refine eq_of_tendsto_of_den_ne_zero hω hf hg fun w hw ↦ ?_
  have hprod := hw
  rw [TauCeti.qPochhammerInf_eq_mul_shift hqt] at hprod
  have hexp_ne : cexp (-2 * π * I * w / ω₁) ≠ 1 := fun h1 ↦
    (mul_ne_zero_iff.mp hprod).1 (by rw [h1, sub_self])
  have harg : cexp (-2 * π * I * (w + ω₂) / ω₁) =
      cexp (-2 * π * I * w / ω₁) * cexp (-2 * π * I * ω₂ / ω₁) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hyperbolicGammaMer_eq_hyperbolicGamma (by rw [harg]; exact (mul_ne_zero_iff.mp hprod).2),
    hyperbolicGammaMer_eq_hyperbolicGamma hw]
  exact hyperbolicGamma_add_omega₂ hω hexp_ne

end AnalyticProperties

/-! ### Uniform vertical-strip asymptotic bounds -/

section Asymptotics

private theorem exists_norm_qPochhammerInf_bounds {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, ‖a‖ < δ →
      (1 / 2 : ℝ) ≤ ‖TauCeti.qPochhammerInf a q‖ ∧ ‖TauCeti.qPochhammerInf a q‖ ≤ 2 := by
  rcases Metric.tendsto_nhds_nhds.mp
    (TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq tendsto_id) (1 / 2) (by norm_num) with
    ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun a ha ↦ ?_⟩
  have hdist : ‖TauCeti.qPochhammerInf a q - 1‖ < 1 / 2 := by
    simpa [dist_eq_norm] using hball (by simpa [dist_eq_norm] using ha)
  have h1 := norm_sub_norm_le 1 (TauCeti.qPochhammerInf a q)
  have h2 := norm_sub_norm_le (TauCeti.qPochhammerInf a q) 1
  rw [norm_sub_rev] at h1; simp only [norm_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

private theorem not_mem_poles_of_norm_exp_lt_one {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hlt : ‖Complex.exp (-2 * Real.pi * Complex.I * z / ω₁)‖ < 1) :
    z ∉ hyperbolicGammaPoles ω₁ ω₂ := by
  have hne := ne_zero_of_div_im_pos hω
  rintro ⟨m, n, rfl⟩
  have harg : cexp (-2 * π * I * -((m : ℂ) * ω₁ + (n : ℂ) * ω₂) / ω₁) =
      (cexp (-2 * π * I * ω₂ / ω₁) ^ n)⁻¹ := by
    rw [← exp_natCast_mul, ← Complex.exp_neg,
      show -2 * π * I * -((m : ℂ) * ω₁ + (n : ℂ) * ω₂) / ω₁ =
        ((m : ℤ) : ℂ) * (2 * π * I) + -((n : ℂ) * (-2 * π * I * ω₂ / ω₁)) by
          field_simp [hne.1]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [harg, norm_inv, norm_pow] at hlt
  have hge : 1 ≤ (‖cexp (-2 * π * I * ω₂ / ω₁)‖ ^ n)⁻¹ :=
    (one_le_inv₀ (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) n)).mpr
      (pow_le_one₀ (norm_nonneg _) (norm_qt_lt_one hω).le)
  linarith

private theorem exists_re_neg_two_pi_I_div_lt {ω : ℂ} (hω : 0 < ω.re) (R L : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ u : ℂ, ‖u‖ ≤ R → ∀ t : ℝ, t ≤ -T →
      (-2 * π * I * (u + I * (t : ℂ)) / ω).re < L := by
  have hinv : 0 < ω⁻¹.re := inv_re_pos_of_re_pos hω
  set R' : ℝ := max R 0
  set C : ℝ := 2 * π * R' / ‖ω‖
  refine ⟨max ((C - L + 1) / (2 * π * ω⁻¹.re)) 0, le_max_right _ _, fun u hu t ht ↦ ?_⟩
  have hu' : ‖u‖ ≤ R' := hu.trans (le_max_left R 0)
  have hsplit : -2 * π * I * (u + I * (t : ℂ)) / ω =
      -2 * π * I * u / ω + ((2 * π * t : ℝ) : ℂ) * ω⁻¹ := by
    push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]
    calc -2 * π * I * (u + I * t) * ω⁻¹
        = -2 * π * I * u * ω⁻¹ - 2 * π * (I * I) * t * ω⁻¹ := by ring
      _ = -2 * π * I * u * ω⁻¹ + 2 * π * t * ω⁻¹ := by rw [Complex.I_mul_I]; ring
  rw [hsplit, Complex.add_re, Complex.re_ofReal_mul]
  have hre : (-2 * π * I * u / ω).re ≤ C :=
    (Complex.re_le_norm _).trans (by
      rw [show ‖-2 * π * I * u / ω‖ = 2 * π * ‖u‖ / ‖ω‖ by simp [abs_of_pos Real.pi_pos]]
      dsimp only [C]; gcongr)
  have hmul : C - L + 1 ≤ (-t) * (2 * π * ω⁻¹.re) :=
    (div_le_iff₀ (by positivity)).mp (by linarith [le_max_left ((C - L + 1) / (2 * π * ω⁻¹.re)) 0])
  nlinarith

/-- **Uniform vertical-strip asymptotics as $t \to -\infty$**: on any strip `‖u‖ ≤ R` and
sufficiently negative `t ≤ -T₀`, `u + I * t` avoids `hyperbolicGammaPoles ω₁ ω₂` and
`‖hyperbolicGammaMer (u + I * t) ω₁ ω₂‖` lies within a factor of `4` of the exponential Bernoulli
prefactor. -/
theorem hyperbolicGammaMer_asymptotic_neg {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) (R : ℝ) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ u : ℂ, ‖u‖ ≤ R → ∀ t : ℝ, t ≤ -T₀ →
      u + Complex.I * (t : ℂ) ∉ hyperbolicGammaPoles ω₁ ω₂ ∧
        (1 / 4 : ℝ) * ‖Complex.exp (Real.pi * Complex.I / 2 *
            bernoulliTwoTwo (u + Complex.I * (t : ℂ)) ω₁ ω₂)‖ ≤
          ‖hyperbolicGammaMer (u + Complex.I * (t : ℂ)) ω₁ ω₂‖ ∧
        ‖hyperbolicGammaMer (u + Complex.I * (t : ℂ)) ω₁ ω₂‖ ≤
          4 * ‖Complex.exp (Real.pi * Complex.I / 2 *
            bernoulliTwoTwo (u + Complex.I * (t : ℂ)) ω₁ ω₂)‖ := by
  have hq := norm_q_lt_one hω; have hqt := norm_qt_lt_one hω
  rcases exists_norm_qPochhammerInf_bounds hq with ⟨δ₁, hδ₁, hbd₁⟩
  rcases exists_norm_qPochhammerInf_bounds hqt with ⟨δ₂, hδ₂, hbd₂⟩
  set δ : ℝ := min (min δ₁ δ₂) 1
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) one_pos
  rcases exists_re_neg_two_pi_I_div_lt hω₁ R (Real.log δ) with ⟨T₁, hT₁, harg₁⟩
  rcases exists_re_neg_two_pi_I_div_lt hω₂ R (Real.log δ) with ⟨T₂, _, harg₂⟩
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), fun u hu t ht ↦ ?_⟩
  have ha₂ : ‖cexp (-2 * π * I * (u + I * (t : ℂ)) / ω₁)‖ < δ := by
    rw [Complex.norm_exp, ← Real.exp_log hδ]
    exact Real.exp_lt_exp.mpr (harg₁ u hu t (by linarith [le_max_left T₁ T₂]))
  have ha₁ : ‖cexp (-2 * π * I * (u + I * (t : ℂ)) / ω₂) * cexp (2 * π * I * ω₁ / ω₂)‖ < δ := by
    rw [norm_mul, Complex.norm_exp]
    calc Real.exp (-2 * π * I * (u + I * (t : ℂ)) / ω₂).re * ‖cexp (2 * π * I * ω₁ / ω₂)‖
        ≤ Real.exp (-2 * π * I * (u + I * (t : ℂ)) / ω₂).re * 1 := by gcongr
      _ < Real.exp (Real.log δ) := by
          rw [mul_one]; exact Real.exp_lt_exp.mpr (harg₂ u hu t (by linarith [le_max_right T₁ T₂]))
      _ = δ := Real.exp_log hδ
  have hnotpole := not_mem_poles_of_norm_exp_lt_one hω (ha₂.trans_le (min_le_right _ _))
  have hden_ne :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqt (ha₂.trans_le (min_le_right _ _))
  have ⟨hn_lo, hn_hi⟩ := hbd₁ _ (ha₁.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have ⟨hd_lo, hd_hi⟩ := hbd₂ _ (ha₂.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rw [hyperbolicGammaMer_eq_hyperbolicGamma hden_ne, hyperbolicGamma_def, norm_div, norm_mul]
  have hE : 0 ≤ ‖cexp (π * I / 2 * bernoulliTwoTwo (u + I * (t : ℂ)) ω₁ ω₂)‖ := norm_nonneg _
  refine ⟨hnotpole, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- **Uniform vertical-strip asymptotics as $t \to +\infty$**: deduced from
`hyperbolicGammaMer_asymptotic_neg` via the reflection law. -/
theorem hyperbolicGammaMer_asymptotic_pos {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) (R : ℝ) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ u : ℂ, ‖u‖ ≤ R → ∀ t : ℝ, T₀ ≤ t →
      u + Complex.I * (t : ℂ) ∉ hyperbolicGammaPoles ω₁ ω₂ ∧
        (1 / 4 : ℝ) * ‖Complex.exp (-(Real.pi * Complex.I / 2 *
            bernoulliTwoTwo (u + Complex.I * (t : ℂ)) ω₁ ω₂))‖ ≤
          ‖hyperbolicGammaMer (u + Complex.I * (t : ℂ)) ω₁ ω₂‖ ∧
        ‖hyperbolicGammaMer (u + Complex.I * (t : ℂ)) ω₁ ω₂‖ ≤
          4 * ‖Complex.exp (-(Real.pi * Complex.I / 2 *
            bernoulliTwoTwo (u + Complex.I * (t : ℂ)) ω₁ ω₂))‖ := by
  set R' : ℝ := max R 0
  rcases hyperbolicGammaMer_asymptotic_neg hω hω₁ hω₂ (‖ω₁ + ω₂‖ + R') with ⟨T₁, hT₁, hneg⟩
  set T₂ : ℝ := R' + R' / ω₁.re * |ω₁.im| + R' / ω₂.re * |ω₂.im| + 1
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), fun u hu t ht ↦ ?_⟩
  have hu' : ‖u‖ ≤ R' := hu.trans (le_max_left R 0)
  have hnotpole : u + I * (t : ℂ) ∉ hyperbolicGammaPoles ω₁ ω₂ := by
    rintro ⟨m, n, hmn⟩
    have hre : u.re = -(m * ω₁.re + n * ω₂.re) := by
      simpa [Complex.mul_re] using congr_arg Complex.re hmn
    have him : u.im + t = -(m * ω₁.im + n * ω₂.im) := by
      simpa [Complex.mul_im] using congr_arg Complex.im hmn
    have hure : -u.re ≤ R' := (neg_le_abs u.re).trans ((Complex.abs_re_le_norm u).trans hu')
    have huim : -u.im ≤ R' := (neg_le_abs u.im).trans ((Complex.abs_im_le_norm u).trans hu')
    have hm_le : (m : ℝ) ≤ R' / ω₁.re :=
      (le_div_iff₀ hω₁).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hn_le : (n : ℝ) ≤ R' / ω₂.re :=
      (le_div_iff₀ hω₂).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    have hm_im : -(m : ℝ) * ω₁.im ≤ R' / ω₁.re * |ω₁.im| :=
      (by nlinarith [neg_le_abs ω₁.im, Nat.cast_nonneg (α := ℝ) m] :
        -(m : ℝ) * ω₁.im ≤ m * |ω₁.im|).trans (mul_le_mul_of_nonneg_right hm_le (abs_nonneg _))
    have hn_im : -(n : ℝ) * ω₂.im ≤ R' / ω₂.re * |ω₂.im| :=
      (by nlinarith [neg_le_abs ω₂.im, Nat.cast_nonneg (α := ℝ) n] :
        -(n : ℝ) * ω₂.im ≤ n * |ω₂.im|).trans (mul_le_mul_of_nonneg_right hn_le (abs_nonneg _))
    linarith [le_max_right T₁ T₂]
  have ⟨hw_notpole, hw_lo, hw_hi⟩ := hneg (ω₁ + ω₂ - u)
    (by linarith [norm_sub_le (ω₁ + ω₂) u]) (-t) (neg_le_neg ((le_max_left T₁ T₂).trans ht))
  have hsub_eq : ω₁ + ω₂ - u + I * ((-t : ℝ) : ℂ) = ω₁ + ω₂ - (u + I * (t : ℂ)) := by
    push_cast; ring
  rw [hsub_eq] at hw_notpole hw_lo hw_hi; rw [bernoulliTwoTwo_sub_sum] at hw_lo hw_hi
  have hrefl : hyperbolicGammaMer (u + I * (t : ℂ)) ω₁ ω₂ =
      (hyperbolicGammaMer (ω₁ + ω₂ - (u + I * (t : ℂ))) ω₁ ω₂)⁻¹ :=
    eq_inv_of_mul_eq_one_right (hyperbolicGammaMer_reflection hω hnotpole
      (sub_not_mem_hyperbolicGammaPoles_iff.mp hw_notpole))
  set E : ℝ := ‖cexp (π * I / 2 * bernoulliTwoTwo (u + I * (t : ℂ)) ω₁ ω₂)‖
  have hE_pos : 0 < E := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hGw_pos : 0 < ‖hyperbolicGammaMer (ω₁ + ω₂ - (u + I * (t : ℂ))) ω₁ ω₂‖ := by linarith
  rw [hrefl, norm_inv, Complex.exp_neg, norm_inv]
  refine ⟨hnotpole, ?_, ?_⟩
  · calc (1 / 4 : ℝ) * E⁻¹ = (4 * E)⁻¹ := by ring
      _ ≤ _ := (inv_le_inv₀ (by positivity) hGw_pos).mpr hw_hi
  · calc _ ≤ (1 / 4 * E)⁻¹ := (inv_le_inv₀ hGw_pos (by positivity)).mpr hw_lo
      _ = 4 * E⁻¹ := by ring

end Asymptotics

/-! ### Exact simple-pole residue at $z = 0$ -/

section Residue

private theorem qPochhammerInf_self_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [TauCeti.qPochhammerInf_def]; simpa using (TauCeti.tprod_one_sub_pow_mul_eq hq 1).symm

private theorem mul_mem_slitPlane_of_re_pos {ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) : ω₁ * ω₂ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (ω₁ * ω₂).im = 0
  · left
    have him' : ω₁.re * ω₂.im + ω₁.im * ω₂.re = 0 := by simpa [Complex.mul_im] using him
    have h1 : ω₁.re * (ω₁.im * ω₂.im) = -(ω₁.im ^ 2 * ω₂.re) := by linear_combination ω₁.im * him'
    have hprod_le : ω₁.im * ω₂.im ≤ 0 := by nlinarith [sq_nonneg ω₁.im]
    simp only [Complex.mul_re]; nlinarith
  · exact Or.inr him

private theorem cpow_half_re_pos_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (z ^ (1 / 2 : ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz), Complex.exp_re]
  rw [show (Complex.log z * (1 / 2 : ℂ)).im = Complex.arg z / 2 by
    simp [Complex.log_im, div_eq_mul_inv]]
  have hneg := Complex.neg_pi_lt_arg z
  have hpos := Complex.arg_lt_pi_iff.mpr (hz.imp le_of_lt id)
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private theorem residue_prefactor_eq {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) :
    ω₁ / (2 * Real.pi * Complex.I) * Complex.exp (Real.pi * Complex.I / 4) /
        Complex.sqrt (-Complex.I * (ω₁ / ω₂)) =
      (ω₁ * ω₂) ^ (1 / 2 : ℂ) / (2 * Real.pi) := by
  have hne := ne_zero_of_div_im_pos hω
  set s : ℂ := Complex.sqrt (ω₁ / ω₂)
  have hs_sq : s ^ 2 = ω₁ / ω₂ := Complex.sq_sqrt (ω₁ / ω₂)
  have hs_ne : s ≠ 0 := Complex.sqrt_eq_zero_iff.not.mpr (div_ne_zero hne.1 hne.2)
  have hs_re : 0 < s.re := (Complex.sqrt_re_pos_iff (ω₁ / ω₂)).mpr (Or.inr hω.ne')
  have hsqrtI_ne : Complex.sqrt Complex.I ≠ 0 :=
    Complex.sqrt_eq_zero_iff.not.mpr Complex.I_ne_zero
  have h2pi : (2 : ℂ) * π ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hlhs_simp : ω₁ / (2 * π * I) * cexp (π * I / 4) / Complex.sqrt (-I * (ω₁ / ω₂)) =
      (s * ω₂) / (2 * π) := by
    rw [Complex.sqrt_I_eq_exp.symm, Complex.sqrt_neg_I_mul hω]
    have hI := Complex.sq_sqrt Complex.I
    have hω₁s : ω₁ = s ^ 2 * ω₂ := by rw [hs_sq, div_mul_cancel₀ _ hne.2]
    change ω₁ / (2 * π * I) * Complex.sqrt I / ((Complex.sqrt I)⁻¹ * s) = (s * ω₂) / (2 * π)
    rw [hω₁s]; field_simp [h2pi, Complex.I_ne_zero, hsqrtI_ne, hs_ne]; rw [hI]
  rw [hlhs_simp]; congr 1
  set u' : ℂ := s * ω₂
  set v' : ℂ := (ω₁ * ω₂) ^ (1 / 2 : ℂ)
  have hu'_sq : u' ^ 2 = ω₁ * ω₂ := by
    calc (s * ω₂) ^ 2 = s ^ 2 * ω₂ ^ 2 := by ring
      _ = (ω₁ / ω₂) * ω₂ ^ 2 := by rw [hs_sq]
      _ = ω₁ * ω₂ := by field_simp [hne.2]
  have hv'_sq : v' ^ 2 = ω₁ * ω₂ := by
    dsimp only [v']; rw [sq, ← Complex.cpow_add _ _ (mul_ne_zero hne.1 hne.2)]; norm_num
  have hu'_re : 0 < u'.re := by
    have h1 : s * u' = ω₁ := by
      calc s * (s * ω₂) = s ^ 2 * ω₂ := by ring
        _ = (ω₁ / ω₂) * ω₂ := by rw [hs_sq]
        _ = ω₁ := div_mul_cancel₀ _ hne.2
    have h2 : star s * u' = ((Complex.normSq s : ℝ) : ℂ) * ω₂ := by
      calc star s * (s * ω₂) = (s * starRingEnd ℂ s) * ω₂ := by rw [Complex.star_def]; ring
        _ = ((Complex.normSq s : ℝ) : ℂ) * ω₂ := by rw [Complex.mul_conj]
    have hre1 : 0 < s.re * u'.re - s.im * u'.im := by
      have := congr_arg Complex.re h1; rw [Complex.mul_re] at this; linarith
    have hre2 : 0 < s.re * u'.re + s.im * u'.im := by
      have hpos : 0 < Complex.normSq s * ω₂.re := mul_pos (Complex.normSq_pos.mpr hs_ne) hω₂
      have := congr_arg Complex.re h2; simp [Complex.mul_re] at this; linarith
    nlinarith
  have hv'_re := cpow_half_re_pos_of_mem_slitPlane (mul_mem_slitPlane_of_re_pos hω₁ hω₂)
  rcases mul_eq_zero.mp (show (u' - v') * (u' + v') = 0 by linear_combination hu'_sq - hv'_sq) with
    hsub | hadd
  · exact sub_eq_zero.mp hsub
  · have := congr_arg Complex.re hadd; simp only [Complex.add_re, Complex.zero_re] at this; linarith

private theorem eventually_den_ne_zero_nhdsWithin_zero {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 := by
  have hne := ne_zero_of_div_im_pos hω; have hqt := norm_qt_lt_one hω
  have hshift_ne : TauCeti.qPochhammerInf
      (cexp (-2 * π * I * (0 : ℂ) / ω₁) * cexp (-2 * π * I * ω₂ / ω₁))
      (cexp (-2 * π * I * ω₂ / ω₁)) ≠ 0 := by
    simpa using TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqt hqt
  have hcont : ContinuousAt (fun z ↦ TauCeti.qPochhammerInf
      (cexp (-2 * π * I * z / ω₁) * cexp (-2 * π * I * ω₂ / ω₁))
      (cexp (-2 * π * I * ω₂ / ω₁))) 0 :=
    (TauCeti.continuous_qPochhammerInf_left hqt).continuousAt.comp (by fun_prop)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (norm_pos_iff.mpr hne.1)),
    nhdsWithin_le_nhds (hcont.eventually_ne hshift_ne)] with z hz0 hzb hsh
  rw [TauCeti.qPochhammerInf_eq_mul_shift hqt]
  refine mul_ne_zero (sub_ne_zero.mpr fun h1 ↦ ?_) hsh
  rcases Complex.exp_eq_one_iff.mp h1.symm with ⟨n, hn⟩
  have hn' := congr_arg (· * ω₁) hn; field_simp [hne.1] at hn'
  have hz_eq : z = -(n : ℂ) * ω₁ := by linear_combination -hn'
  have hn_ne : n ≠ 0 := fun h0 ↦ hz0 (by simp [hz_eq, h0])
  have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn_ne
  have hnorm_z : ‖ω₁‖ ≤ ‖z‖ := by
    rw [hz_eq, norm_mul, norm_neg, Complex.norm_intCast]; nlinarith [norm_nonneg ω₁]
  have hlt : ‖z‖ < ‖ω₁‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hzb
  linarith

/-- **Exact simple-pole residue at $z = 0$**: for `0 < (ω₁ / ω₂).im`, `0 < ω₁.re`, and
`0 < ω₂.re`,
$$\lim_{z \to 0} z \, G(z \mid \omega_1, \omega_2) = \frac{(\omega_1 \omega_2)^{1/2}}{2\pi}.$$ -/
theorem tendsto_mul_hyperbolicGammaMer_zero {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) :
    Filter.Tendsto (fun z : ℂ ↦ z * hyperbolicGammaMer z ω₁ ω₂)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ)
      (nhds ((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (2 * Real.pi))) := by
  have hne := ne_zero_of_div_im_pos hω
  have hq := norm_q_lt_one hω; have hqt := norm_qt_lt_one hω
  set τ : ℂ := ω₁ / ω₂
  set q : ℂ := cexp (2 * π * I * ω₁ / ω₂)
  set qt : ℂ := cexp (-2 * π * I * ω₂ / ω₁)
  have hderiv : HasDerivAt (fun z : ℂ ↦ 1 - cexp (-2 * π * I * z / ω₁)) (2 * π * I / ω₁) 0 := by
    have hsub := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
      (by simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-2 * π * I / ω₁)).cexp)
    convert hsub using 1
    · ext z; congr 2; ring
    · ring
  have hfac1 : Tendsto (fun z : ℂ ↦ z / (1 - cexp (-2 * π * I * z / ω₁)))
      (𝓝[≠] 0) (𝓝 (ω₁ / (2 * π * I))) := by
    have hslope : Tendsto (fun z : ℂ ↦ (1 - cexp (-2 * π * I * z / ω₁)) / z)
        (𝓝[≠] 0) (𝓝 (2 * π * I / ω₁)) :=
      hderiv.tendsto_slope_zero.congr fun z ↦ by simp [div_eq_inv_mul]
    simpa [inv_div] using hslope.inv₀ (div_ne_zero two_pi_I_ne_zero hne.1)
  have hqt_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqt hqt
  have hcont_rem : ContinuousAt (fun z : ℂ ↦ cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) *
      TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₂) * q) q /
      TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₁) * qt) qt) 0 := by
    have h1 := ((differentiableAt_bernoulliTwoTwo 0 ω₁ ω₂).const_mul (π * I / 2)).cexp.continuousAt
    have h2 : ContinuousAt
        (fun z ↦ TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₂) * q) q) 0 :=
      (TauCeti.continuous_qPochhammerInf_left hq).continuousAt.comp (by fun_prop)
    have h3 : ContinuousAt
        (fun z ↦ TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₁) * qt) qt) 0 :=
      (TauCeti.continuous_qPochhammerInf_left hqt).continuousAt.comp (by fun_prop)
    exact (h1.mul h2).div h3 (by simpa using hqt_ne)
  have hfac2 : Tendsto (fun z : ℂ ↦ cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) *
      TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₂) * q) q /
      TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₁) * qt) qt)
      (𝓝[≠] 0) (𝓝 (cexp (π * I / 2 * bernoulliTwoTwo 0 ω₁ ω₂) *
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf qt qt)) := by
    simpa using hcont_rem.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun z : ℂ ↦ (z / (1 - cexp (-2 * π * I * z / ω₁))) *
      (cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂) *
        TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₂) * q) q /
        TauCeti.qPochhammerInf (cexp (-2 * π * I * z / ω₁) * qt) qt)) =ᶠ[𝓝[≠] 0]
      (fun z : ℂ ↦ z * hyperbolicGammaMer z ω₁ ω₂) := by
    filter_upwards [eventually_den_ne_zero_nhdsWithin_zero hω] with z hden
    rw [hyperbolicGammaMer_eq_hyperbolicGamma hden, hyperbolicGamma_def]
    have hsh := TauCeti.qPochhammerInf_eq_mul_shift hqt (cexp (-2 * π * I * z / ω₁))
    change _ = z * (cexp _ * TauCeti.qPochhammerInf (_ * q) q / TauCeti.qPochhammerInf _ qt)
    rw [hsh, div_mul_eq_div_div]; ring
  have hlim := (hfac1.mul hfac2).congr' hev
  have heta_tau : ModularForm.eta τ = cexp (2 * π * I * τ / 24) * TauCeti.qPochhammerInf q q := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod,
      show cexp (2 * π * I * τ) = q by simp only [q, τ]; congr 1; ring,
      qPochhammerInf_self_eq_tprod hq]
  have heta_inv : ModularForm.eta (-1 / τ) =
      cexp (2 * π * I * (-1 / τ) / 24) * TauCeti.qPochhammerInf qt qt := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod,
      show cexp (2 * π * I * (-1 / τ)) = qt by
        simp only [qt, τ]; congr 1; field_simp [hne.1, hne.2],
      qPochhammerInf_self_eq_tprod hqt]
  have hsqrt_ne : Complex.sqrt (-I * τ) ≠ 0 := Complex.sqrt_eq_zero_iff.not.mpr
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (div_ne_zero hne.1 hne.2))
  have hratio : TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf qt qt =
      cexp (2 * π * I * (-1 / τ) / 24 - 2 * π * I * τ / 24) / Complex.sqrt (-I * τ) := by
    have hrel : cexp (2 * π * I * (-1 / τ) / 24) * TauCeti.qPochhammerInf qt qt =
        Complex.sqrt (-I * τ) * (cexp (2 * π * I * τ / 24) * TauCeti.qPochhammerInf q q) := by
      rw [← heta_inv, ← heta_tau, TauCeti.ModularForm.eta_neg_one_div hω]
    rw [Complex.exp_sub, div_div,
      div_eq_div_iff hqt_ne (mul_ne_zero (Complex.exp_ne_zero _) hsqrt_ne)]
    linear_combination hrel.symm
  have hB0 : π * I / 2 * bernoulliTwoTwo 0 ω₁ ω₂ +
      (2 * π * I * (-1 / τ) / 24 - 2 * π * I * τ / 24) = π * I / 4 := by
    rw [bernoulliTwoTwo_def]; simp only [τ]; field_simp [hne.1, hne.2]; ring
  have hval : ω₁ / (2 * π * I) * (cexp (π * I / 2 * bernoulliTwoTwo 0 ω₁ ω₂) *
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf qt qt) =
      (ω₁ * ω₂) ^ (1 / 2 : ℂ) / (2 * π) := by
    rw [mul_div_assoc, hratio, mul_div_assoc', ← Complex.exp_add, hB0, ← mul_div_assoc]
    exact residue_prefactor_eq hω hω₁ hω₂
  rwa [hval] at hlim

/-- **Reflected zero slope at $z = \omega_1 + \omega_2$**: for `0 < (ω₁ / ω₂).im`, `0 < ω₁.re`,
and `0 < ω₂.re`,
$$\lim_{z \to 0} \frac{G(\omega_1 + \omega_2 - z \mid \omega_1, \omega_2)}{z}
  = \frac{2\pi}{(\omega_1 \omega_2)^{1/2}}.$$ -/
theorem tendsto_hyperbolicGammaMer_reflection_div_zero {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) :
    Filter.Tendsto (fun z : ℂ ↦ hyperbolicGammaMer (ω₁ + ω₂ - z) ω₁ ω₂ / z)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ)
      (nhds (2 * Real.pi / (ω₁ * ω₂) ^ (1 / 2 : ℂ))) := by
  have hne := ne_zero_of_div_im_pos hω
  have hcpow_ne : (ω₁ * ω₂) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hne.1 hne.2)]; exact Complex.exp_ne_zero _
  have hlim_ne : (ω₁ * ω₂) ^ (1 / 2 : ℂ) / (2 * π) ≠ 0 :=
    div_ne_zero hcpow_ne (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hinv : Tendsto (fun z : ℂ ↦ (z * hyperbolicGammaMer z ω₁ ω₂)⁻¹)
      (𝓝[≠] 0) (𝓝 (2 * π / (ω₁ * ω₂) ^ (1 / 2 : ℂ))) := by
    simpa [inv_div] using (tendsto_mul_hyperbolicGammaMer_zero hω hω₁ hω₂).inv₀ hlim_ne
  set r : ℝ := min ω₁.re ω₂.re
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (lt_min hω₁ hω₂))] with z hz0 hzb
  have hz_norm : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hzb
  have hz_notpole : z ∉ hyperbolicGammaPoles ω₁ ω₂ := by
    rintro ⟨m, n, rfl⟩
    have hmn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra hboth; push Not at hboth; exact hz0 (by simp [hboth.1, hboth.2])
    have hre_le : r ≤ m * ω₁.re + n * ω₂.re := by
      rcases hmn with hm | hn
      · have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
        nlinarith [min_le_left ω₁.re ω₂.re, Nat.cast_nonneg (α := ℝ) n]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        nlinarith [min_le_right ω₁.re ω₂.re, Nat.cast_nonneg (α := ℝ) m]
    have habs : m * ω₁.re + n * ω₂.re ≤ ‖-((m : ℂ) * ω₁ + (n : ℂ) * ω₂)‖ := by
      have h := Complex.abs_re_le_norm (-((m : ℂ) * ω₁ + (n : ℂ) * ω₂))
      rw [re_neg_nat_lin, abs_neg] at h; exact (le_abs_self _).trans h
    linarith
  have hz_notzero : z ∉ hyperbolicGammaZeros ω₁ ω₂ :=
    not_mem_hyperbolicGammaZeros_of_re_lt hω₁ hω₂
      (by linarith [Complex.re_le_norm z, min_le_left ω₁.re ω₂.re])
  have hG_eq := eq_inv_of_mul_eq_one_left (hyperbolicGammaMer_reflection hω hz_notpole hz_notzero)
  rw [hG_eq, mul_inv, mul_comm, div_eq_mul_inv]

end Residue

end EllipticGamma
