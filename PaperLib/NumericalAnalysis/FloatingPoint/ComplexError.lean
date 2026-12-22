module

public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Multiplication Error Analysis, Division, and Product Enclosures

This module extends `PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant` (`gammaConst`,
signed product perturbation bounds) with negative-power $\gamma_k(u)$ bounds, floating-point
scalar division, interval quotient enclosures, and forward error analysis for complex scalar
multiplication (following Higham, *Accuracy and Stability of Numerical Algorithms*, §§3.1 and 3.6):

1. **Negative-power and compounding bounds on `gammaConst`, plus floating-point division**:
   `(1 - u)^(-k) - 1 ≤ gammaConst k u`, `1 - (1 - u)^k ≤ gammaConst k u`,
   `gammaConst_mul_add_one_le`, `gammaConst_mul_add_two_le`, and `flRealDiv` with its
   `IsFloatRound` bridge.
2. **Quotient enclosures and convex combinations**: `abs_div_prod_bounds_sub_one_le_gammaConst`
   for ratios of product-enclosed intervals and `convex_comb_mem_Icc_pow`.
3. **Complex scalar floating-point multiplication**: `flComplexMul`, `flRealComplexMul`, and
   `flImagComplexMul` with real/imaginary projection APIs, exact zero-perturbation identities,
   `gammaConst (k + 1) u` componentwise and normwise bounds for real and purely imaginary scaling,
   the `√2 * gammaConst (k + 2) u` norm bound for perturbed and exact complex multiplication, and
   non-vacuity and `√2`-sharpness witnesses.

## Main declarations

- `FloatingPoint.inv_one_sub_pow_sub_one_le_gammaConst`,
  `FloatingPoint.one_sub_one_sub_pow_le_gammaConst`, `FloatingPoint.gammaConst_mul_add_one_le`,
  `FloatingPoint.gammaConst_mul_add_two_le`.
- `FloatingPoint.flRealDiv`, `FloatingPoint.flRealDiv_def`, `FloatingPoint.flRealDiv_zero_pert`,
  `FloatingPoint.isFloatRound_flRealDiv`.
- `FloatingPoint.abs_div_prod_bounds_sub_one_le_gammaConst`,
  `FloatingPoint.convex_comb_mem_Icc_pow`.
- `FloatingPoint.flComplexMul`, `FloatingPoint.flComplexMul_def`, `FloatingPoint.flComplexMul_re`,
  `FloatingPoint.flComplexMul_im`, `FloatingPoint.flComplexMul_zero_pert`.
- `FloatingPoint.flRealComplexMul`, `FloatingPoint.flRealComplexMul_def`,
  `FloatingPoint.flRealComplexMul_re`, `FloatingPoint.flRealComplexMul_im`,
  `FloatingPoint.flRealComplexMul_zero_pert`, `FloatingPoint.flImagComplexMul`,
  `FloatingPoint.flImagComplexMul_def`, `FloatingPoint.flImagComplexMul_re`,
  `FloatingPoint.flImagComplexMul_im`, `FloatingPoint.flImagComplexMul_zero_pert`.
- `FloatingPoint.abs_re_sub_flRealComplexMul_le`,
  `FloatingPoint.abs_im_sub_flRealComplexMul_le`,
  `FloatingPoint.norm_realComplexMul_sub_flRealComplexMul_le`,
  `FloatingPoint.abs_re_sub_flImagComplexMul_le`,
  `FloatingPoint.abs_im_sub_flImagComplexMul_le`,
  `FloatingPoint.norm_imagComplexMul_sub_flImagComplexMul_le`.
- `FloatingPoint.norm_complexMul_sub_flComplexMul_perturbed_le`,
  `FloatingPoint.norm_complexMul_sub_flComplexMul_le`,
  `FloatingPoint.exists_flComplexMul_error_witness`,
  `FloatingPoint.exists_not_norm_complexMul_bound`.

## References

* Weslley da Silva Pereira, *An algorithm for scaling vectors by the reciprocal of a complex
  number*, arXiv:2311.05736 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Higham gammaConst bounds and floating-point division -/

section GammaAndDiv

private lemma one_sub_mul_le_pow (k : ℕ) {u : ℝ} (hu1 : u ≤ 1) :
    1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1u : 0 ≤ 1 - u := by linarith
    have hstep : 1 - ((m : ℝ) + 1) * u ≤ (1 - (m : ℝ) * u) * (1 - u) := by
      nlinarith [sq_nonneg u, Nat.cast_nonneg (α := ℝ) m]
    exact le_trans hstep (mul_le_mul_of_nonneg_right ih h1u)

/-- Upper bound `((1 - u)^k)⁻¹ - 1 ≤ gammaConst k u` for `0 ≤ u` and `(k : ℝ) * u < 1`. -/
theorem inv_one_sub_pow_sub_one_le_gammaConst {k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hku : (k : ℝ) * u < 1) : ((1 - u) ^ k)⁻¹ - 1 ≤ gammaConst k u := by
  cases k with
  | zero => simp
  | succ m =>
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hle_ku : u ≤ ((m + 1 : ℕ) : ℝ) * u := le_mul_of_one_le_left hu hm1
    have hu1 : u ≤ 1 := by linarith
    have hden : 0 < 1 - ((m + 1 : ℕ) : ℝ) * u := by linarith
    have hbern := one_sub_mul_le_pow (m + 1) hu1
    have hinv : ((1 - u) ^ (m + 1))⁻¹ ≤ (1 - ((m + 1 : ℕ) : ℝ) * u)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le hden hbern
    have hone := one_add_gammaConst (ne_of_lt hku)
    rw [one_div] at hone
    linarith

/-- Upper bound `1 - (1 - u)^k ≤ gammaConst k u` for `0 ≤ u` and `(k : ℝ) * u < 1`. -/
theorem one_sub_one_sub_pow_le_gammaConst {k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hku : (k : ℝ) * u < 1) :
    1 - (1 - u) ^ k ≤ gammaConst k u := by
  cases k with
  | zero => simp
  | succ m =>
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hu1 : u ≤ 1 := by nlinarith
    have hlin : 1 - (1 - u) ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * u := by
      linarith [one_sub_mul_le_pow (m + 1) hu1]
    exact le_trans hlin (mul_le_gammaConst (m + 1) hu hku)

/-- Single-factor compounding bound:
`(1 + gammaConst k u) * (1 + u) - 1 ≤ gammaConst (k + 1) u`. -/
theorem gammaConst_mul_add_one_le {k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hku : ((k + 1 : ℕ) : ℝ) * u < 1) :
    (1 + gammaConst k u) * (1 + u) - 1 ≤ gammaConst (k + 1) u := by
  have hstep := gammaConst_add_u_le_succ (n := k) hu hku
  linarith

/-- Two-factor compounding bound:
`(1 + gammaConst k u) * (1 + u)^2 - 1 ≤ gammaConst (k + 2) u`. -/
theorem gammaConst_mul_add_two_le {k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hku : ((k + 2 : ℕ) : ℝ) * u < 1) :
    (1 + gammaConst k u) * (1 + u) ^ 2 - 1 ≤ gammaConst (k + 2) u := by
  have hk : (k : ℝ) * u < 1 := by push_cast at hku; linarith
  have h2u : (2 : ℝ) * u < 1 := by
    have h2le : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    nlinarith
  have hgk_nn : 0 ≤ gammaConst k u := gammaConst_nonneg k hu hk
  have hpow2 : (1 + u) ^ 2 - 1 ≤ gammaConst 2 u := one_add_pow_sub_one_le_gammaConst 2 hu h2u
  have hcomb := gammaConst_add_mul_le (j := k) (k := 2) hu hku
  have hid : (1 + gammaConst k u) * (1 + u) ^ 2 - 1 =
      gammaConst k u + ((1 + u) ^ 2 - 1) + gammaConst k u * ((1 + u) ^ 2 - 1) := by ring
  rw [hid]
  have hmul : gammaConst k u * ((1 + u) ^ 2 - 1) ≤ gammaConst k u * gammaConst 2 u :=
    mul_le_mul_of_nonneg_left hpow2 hgk_nn
  linarith

/-- Floating-point division `fl(x / y) = (x / y) * (1 + δ)`. -/
noncomputable def flRealDiv (x y δ : ℝ) : ℝ := (x / y) * (1 + δ)

/-- Definitional expansion of `FloatingPoint.flRealDiv`. -/
@[simp, grind =] theorem flRealDiv_def (x y δ : ℝ) :
    flRealDiv x y δ = (x / y) * (1 + δ) := by rfl

/-- Exact division when the rounding perturbation vanishes: `flRealDiv x y 0 = x / y`. -/
theorem flRealDiv_zero_pert (x y : ℝ) : flRealDiv x y 0 = x / y := by simp

/-- `flRealDiv x y δ` satisfies `IsFloatRound u (x / y)` whenever `|δ| ≤ u`. -/
theorem isFloatRound_flRealDiv {u x y δ : ℝ} (hδ : |δ| ≤ u) :
    IsFloatRound u (x / y) (flRealDiv x y δ) :=
  (isFloatRound_iff _ _ _).mpr ⟨δ, hδ, rfl⟩

end GammaAndDiv

/-! ### Quotient enclosures and interval convexity -/

section ProductQuotients

/-- Quotient of enclosed products: if `(1 - u)^a ≤ P ≤ (1 + u)^a` and `(1 - u)^b ≤ Q ≤ (1 + u)^b`
with `0 ≤ u` and `(a + b) * u < 1`, then `0 < Q` and `|P / Q - 1| ≤ gammaConst (a + b) u`. -/
theorem abs_div_prod_bounds_sub_one_le_gammaConst {a b : ℕ} {P Q u : ℝ} (hu : 0 ≤ u)
    (hab : ((a + b : ℕ) : ℝ) * u < 1)
    (hPa_lo : (1 - u) ^ a ≤ P) (hPa_hi : P ≤ (1 + u) ^ a)
    (hQb_lo : (1 - u) ^ b ≤ Q) (hQb_hi : Q ≤ (1 + u) ^ b) :
    0 < Q ∧ |P / Q - 1| ≤ gammaConst (a + b) u := by
  by_cases hab0 : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp only [pow_zero] at hPa_lo hPa_hi hQb_lo hQb_hi
    have hP1 : P = 1 := le_antisymm hPa_hi hPa_lo
    have hQ1 : Q = 1 := le_antisymm hQb_hi hQb_lo
    subst hP1; subst hQ1
    norm_num
  · have hab_pos : 0 < a + b := Nat.pos_of_ne_zero hab0
    have hab_ge1 : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hab_pos
    have hu1 : u < 1 := by nlinarith
    have h1mu_pos : 0 < 1 - u := by linarith
    have h1pu_pos : 0 < 1 + u := by linarith
    have hQb_pos : 0 < (1 - u) ^ b := pow_pos h1mu_pos b
    have hQ_pos : 0 < Q := lt_of_lt_of_le hQb_pos hQb_lo
    have hPa_nn : 0 ≤ (1 - u) ^ a := pow_nonneg h1mu_pos.le a
    have hP_hi_nn : 0 ≤ (1 + u) ^ a := pow_nonneg h1pu_pos.le a
    have h1pu_le : 1 + u ≤ (1 - u)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1mu_pos]
      nlinarith [sq_nonneg u]
    have h1mu_le : 1 - u ≤ (1 + u)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1pu_pos]
      nlinarith [sq_nonneg u]
    have hupper_div : P / Q ≤ (1 + u) ^ a / (1 - u) ^ b :=
      div_le_div₀ hP_hi_nn hPa_hi hQb_pos hQb_lo
    have hupper_pow : (1 + u) ^ a / (1 - u) ^ b ≤ ((1 - u) ^ (a + b))⁻¹ := by
      have ha_pow : (1 + u) ^ a ≤ ((1 - u) ^ a)⁻¹ := by
        simpa [inv_pow] using pow_le_pow_left₀ h1pu_pos.le h1pu_le a
      rw [div_eq_mul_inv, pow_add, mul_inv]
      exact mul_le_mul_of_nonneg_right ha_pow (inv_nonneg.mpr hQb_pos.le)
    have hupper : P / Q - 1 ≤ gammaConst (a + b) u := by
      have h1 := le_trans hupper_div hupper_pow
      have h2 := inv_one_sub_pow_sub_one_le_gammaConst hu hab
      linarith
    have hlower_div : (1 - u) ^ a / (1 + u) ^ b ≤ P / Q :=
      div_le_div₀ (le_trans hPa_nn hPa_lo) hPa_lo hQ_pos hQb_hi
    have hlower_pow : (1 - u) ^ (a + b) ≤ (1 - u) ^ a / (1 + u) ^ b := by
      have hb_pow : (1 - u) ^ b ≤ ((1 + u) ^ b)⁻¹ := by
        simpa [inv_pow] using pow_le_pow_left₀ h1mu_pos.le h1mu_le b
      rw [pow_add, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hb_pow hPa_nn
    have hlower : -(gammaConst (a + b) u) ≤ P / Q - 1 := by
      have h1 := le_trans hlower_pow hlower_div
      have h2 := one_sub_one_sub_pow_le_gammaConst hu hab
      linarith
    exact ⟨hQ_pos, abs_le.mpr ⟨hlower, hupper⟩⟩

/-- Convex combinations preserve membership in `Set.Icc ((1 - u)^k) ((1 + u)^k)`. -/
theorem convex_comb_mem_Icc_pow {k : ℕ} {u w x₁ x₂ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hx₁ : x₁ ∈ Set.Icc ((1 - u) ^ k) ((1 + u) ^ k))
    (hx₂ : x₂ ∈ Set.Icc ((1 - u) ^ k) ((1 + u) ^ k)) :
    w * x₁ + (1 - w) * x₂ ∈ Set.Icc ((1 - u) ^ k) ((1 + u) ^ k) := by
  have hw' : 0 ≤ 1 - w := by linarith
  refine ⟨?_, ?_⟩
  · calc (1 - u) ^ k = w * (1 - u) ^ k + (1 - w) * (1 - u) ^ k := by ring
      _ ≤ w * x₁ + (1 - w) * x₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁.1 hw0) (mul_le_mul_of_nonneg_left hx₂.1 hw')
  · calc w * x₁ + (1 - w) * x₂
        ≤ w * (1 + u) ^ k + (1 - w) * (1 + u) ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁.2 hw0) (mul_le_mul_of_nonneg_left hx₂.2 hw')
      _ = (1 + u) ^ k := by ring

end ProductQuotients

/-! ### Complex scalar floating-point multiplication -/

section ComplexScalarMul

/-- Complex scalar floating-point multiplication using six real rounding perturbations
`δ₁, δ₂, δ₃, δ₄` (for the four real products) and `δ₅, δ₆` (for the subtraction and addition). -/
def flComplexMul (w z : ℂ) (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ) : ℂ :=
  ⟨flSub (flMul w.re z.re δ₁) (flMul w.im z.im δ₂) δ₅,
    flAdd (flMul w.re z.im δ₃) (flMul w.im z.re δ₄) δ₆⟩

/-- Definitional expansion of `FloatingPoint.flComplexMul`. -/
theorem flComplexMul_def (w z : ℂ) (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ) :
    flComplexMul w z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ =
      ⟨flSub (flMul w.re z.re δ₁) (flMul w.im z.im δ₂) δ₅,
        flAdd (flMul w.re z.im δ₃) (flMul w.im z.re δ₄) δ₆⟩ := by rfl

/-- Real part of `FloatingPoint.flComplexMul`. -/
@[simp, grind =] theorem flComplexMul_re (w z : ℂ) (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ) :
    (flComplexMul w z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).re =
      flSub (flMul w.re z.re δ₁) (flMul w.im z.im δ₂) δ₅ := by rfl

/-- Imaginary part of `FloatingPoint.flComplexMul`. -/
@[simp, grind =] theorem flComplexMul_im (w z : ℂ) (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ) :
    (flComplexMul w z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).im =
      flAdd (flMul w.re z.im δ₃) (flMul w.im z.re δ₄) δ₆ := by rfl

/-- With zero rounding errors, `flComplexMul` equals the exact complex product `w * z`. -/
@[simp, grind =] theorem flComplexMul_zero_pert (w z : ℂ) :
    flComplexMul w z 0 0 0 0 0 0 = w * z := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- Floating-point multiplication of a real scalar `c` by a complex scalar `z`. -/
def flRealComplexMul (c : ℝ) (z : ℂ) (δ₁ δ₂ : ℝ) : ℂ :=
  ⟨flMul c z.re δ₁, flMul c z.im δ₂⟩

/-- Definitional expansion of `FloatingPoint.flRealComplexMul`. -/
theorem flRealComplexMul_def (c : ℝ) (z : ℂ) (δ₁ δ₂ : ℝ) :
    flRealComplexMul c z δ₁ δ₂ = ⟨flMul c z.re δ₁, flMul c z.im δ₂⟩ := by rfl

/-- Real part of `FloatingPoint.flRealComplexMul`. -/
@[simp, grind =] theorem flRealComplexMul_re (c : ℝ) (z : ℂ) (δ₁ δ₂ : ℝ) :
    (flRealComplexMul c z δ₁ δ₂).re = flMul c z.re δ₁ := by rfl

/-- Imaginary part of `FloatingPoint.flRealComplexMul`. -/
@[simp, grind =] theorem flRealComplexMul_im (c : ℝ) (z : ℂ) (δ₁ δ₂ : ℝ) :
    (flRealComplexMul c z δ₁ δ₂).im = flMul c z.im δ₂ := by rfl

/-- With zero rounding errors, `flRealComplexMul c z 0 0 = (c : ℂ) * z`. -/
@[simp, grind =] theorem flRealComplexMul_zero_pert (c : ℝ) (z : ℂ) :
    flRealComplexMul c z 0 0 = (c : ℂ) * z := by
  apply Complex.ext <;> simp

/-- Floating-point multiplication of a purely imaginary scalar `c * I` by a complex scalar `z`. -/
def flImagComplexMul (c : ℝ) (z : ℂ) (δ₁ δ₂ : ℝ) : ℂ :=
  ⟨flMul (-c) z.im δ₁, flMul c z.re δ₂⟩

/-- Definitional expansion of `FloatingPoint.flImagComplexMul`. -/
theorem flImagComplexMul_def (c : ℝ) (z : ℂ) (δ₁ δ₂ : ℝ) :
    flImagComplexMul c z δ₁ δ₂ = ⟨flMul (-c) z.im δ₁, flMul c z.re δ₂⟩ := by rfl

/-- Real part of `FloatingPoint.flImagComplexMul`. -/
@[simp, grind =] theorem flImagComplexMul_re (c : ℝ) (z : ℂ) (δ₁ δ₂ : ℝ) :
    (flImagComplexMul c z δ₁ δ₂).re = flMul (-c) z.im δ₁ := by rfl

/-- Imaginary part of `FloatingPoint.flImagComplexMul`. -/
@[simp, grind =] theorem flImagComplexMul_im (c : ℝ) (z : ℂ) (δ₁ δ₂ : ℝ) :
    (flImagComplexMul c z δ₁ δ₂).im = flMul c z.re δ₂ := by rfl

/-- With zero rounding errors, `flImagComplexMul c z 0 0 = ((c : ℂ) * Complex.I) * z`. -/
@[simp, grind =] theorem flImagComplexMul_zero_pert (c : ℝ) (z : ℂ) :
    flImagComplexMul c z 0 0 = (c : ℂ) * Complex.I * z := by
  apply Complex.ext <;> simp

private lemma abs_one_add_mul_one_add_sub_one_le_gammaConst {k : ℕ} {u θ δ : ℝ} (hu : 0 ≤ u)
    (hku : ((k + 1 : ℕ) : ℝ) * u < 1) (hθ : |θ| ≤ gammaConst k u) (hδ : |δ| ≤ u) :
    |(1 + θ) * (1 + δ) - 1| ≤ gammaConst (k + 1) u := by
  have h1δ : |1 + δ| ≤ 1 + u := by
    calc |1 + δ| ≤ |1| + |δ| := abs_add_le 1 δ
      _ = 1 + |δ| := by simp
      _ ≤ 1 + u := by linarith
  have hk : (k : ℝ) * u < 1 := by push_cast at hku; linarith
  have hgk_nn : 0 ≤ gammaConst k u := gammaConst_nonneg k hu hk
  have hid : (1 + θ) * (1 + δ) - 1 = θ * (1 + δ) + δ := by ring
  calc |(1 + θ) * (1 + δ) - 1|
      = |θ * (1 + δ) + δ| := by rw [hid]
    _ ≤ |θ * (1 + δ)| + |δ| := abs_add_le _ _
    _ = |θ| * |1 + δ| + |δ| := by rw [abs_mul]
    _ ≤ gammaConst k u * (1 + u) + u := by gcongr
    _ = (1 + gammaConst k u) * (1 + u) - 1 := by ring
    _ ≤ gammaConst (k + 1) u := gammaConst_mul_add_one_le hu hku

private lemma abs_one_add_mul_two_sub_one_le_gammaConst {k : ℕ} {u θ δ₁ δ₂ : ℝ} (hu : 0 ≤ u)
    (hku : ((k + 2 : ℕ) : ℝ) * u < 1) (hθ : |θ| ≤ gammaConst k u)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) :
    |(1 + θ) * (1 + δ₁) * (1 + δ₂) - 1| ≤ gammaConst (k + 2) u := by
  have hk : (k : ℝ) * u < 1 := by push_cast at hku; linarith
  have hgk_nn : 0 ≤ gammaConst k u := gammaConst_nonneg k hu hk
  have h1δ₁ : |1 + δ₁| ≤ 1 + u := by
    calc |1 + δ₁| ≤ |1| + |δ₁| := abs_add_le 1 δ₁
      _ = 1 + |δ₁| := by simp
      _ ≤ 1 + u := by linarith
  have h1δ₂ : |1 + δ₂| ≤ 1 + u := by
    calc |1 + δ₂| ≤ |1| + |δ₂| := abs_add_le 1 δ₂
      _ = 1 + |δ₂| := by simp
      _ ≤ 1 + u := by linarith
  have hprod_mag : |(1 + δ₁) * (1 + δ₂)| ≤ (1 + u) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul h1δ₁ h1δ₂ (abs_nonneg _) (by linarith)
  have hprod_sub : |(1 + δ₁) * (1 + δ₂) - 1| ≤ (1 + u) ^ 2 - 1 := by
    have hid : (1 + δ₁) * (1 + δ₂) - 1 = δ₁ * (1 + δ₂) + δ₂ := by ring
    calc |(1 + δ₁) * (1 + δ₂) - 1|
        = |δ₁ * (1 + δ₂) + δ₂| := by rw [hid]
      _ ≤ |δ₁ * (1 + δ₂)| + |δ₂| := abs_add_le _ _
      _ = |δ₁| * |1 + δ₂| + |δ₂| := by rw [abs_mul]
      _ ≤ u * (1 + u) + u := by gcongr
      _ = (1 + u) ^ 2 - 1 := by ring
  have hid : (1 + θ) * (1 + δ₁) * (1 + δ₂) - 1 =
      θ * ((1 + δ₁) * (1 + δ₂)) + ((1 + δ₁) * (1 + δ₂) - 1) := by ring
  calc |(1 + θ) * (1 + δ₁) * (1 + δ₂) - 1|
      = |θ * ((1 + δ₁) * (1 + δ₂)) + ((1 + δ₁) * (1 + δ₂) - 1)| := by rw [hid]
    _ ≤ |θ * ((1 + δ₁) * (1 + δ₂))| + |(1 + δ₁) * (1 + δ₂) - 1| := abs_add_le _ _
    _ = |θ| * |(1 + δ₁) * (1 + δ₂)| + |(1 + δ₁) * (1 + δ₂) - 1| := by rw [abs_mul]
    _ ≤ gammaConst k u * (1 + u) ^ 2 + ((1 + u) ^ 2 - 1) := by gcongr
    _ = (1 + gammaConst k u) * (1 + u) ^ 2 - 1 := by ring
    _ ≤ gammaConst (k + 2) u := gammaConst_mul_add_two_le hu hku

/-- Componentwise real-part forward error bound for `flRealComplexMul` with a perturbed scalar. -/
theorem abs_re_sub_flRealComplexMul_le {k : ℕ} {u c c_hat θ δ₁ δ₂ : ℝ} (z : ℂ)
    (hu : 0 ≤ u) (hku : ((k + 1 : ℕ) : ℝ) * u < 1)
    (hc : c_hat = c * (1 + θ)) (hθ : |θ| ≤ gammaConst k u) (hδ₁ : |δ₁| ≤ u) :
    |((c : ℂ) * z - flRealComplexMul c_hat z δ₁ δ₂).re| ≤
      gammaConst (k + 1) u * |c * z.re| := by
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, flRealComplexMul_re, flMul_def, hc]
  have hid : c * z.re - c * (1 + θ) * z.re * (1 + δ₁) =
      -((1 + θ) * (1 + δ₁) - 1) * (c * z.re) := by ring
  rw [hid, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right
    (abs_one_add_mul_one_add_sub_one_le_gammaConst hu hku hθ hδ₁) (abs_nonneg _)

/-- Componentwise imaginary-part forward error bound for `flRealComplexMul` with a perturbed
scalar. -/
theorem abs_im_sub_flRealComplexMul_le {k : ℕ} {u c c_hat θ δ₁ δ₂ : ℝ} (z : ℂ)
    (hu : 0 ≤ u) (hku : ((k + 1 : ℕ) : ℝ) * u < 1)
    (hc : c_hat = c * (1 + θ)) (hθ : |θ| ≤ gammaConst k u) (hδ₂ : |δ₂| ≤ u) :
    |((c : ℂ) * z - flRealComplexMul c_hat z δ₁ δ₂).im| ≤
      gammaConst (k + 1) u * |c * z.im| := by
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, flRealComplexMul_im, flMul_def, hc]
  have hid : c * z.im - c * (1 + θ) * z.im * (1 + δ₂) =
      -((1 + θ) * (1 + δ₂) - 1) * (c * z.im) := by ring
  rw [hid, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right
    (abs_one_add_mul_one_add_sub_one_le_gammaConst hu hku hθ hδ₂) (abs_nonneg _)

/-- Normwise forward error bound for `flRealComplexMul` with a perturbed scalar. -/
theorem norm_realComplexMul_sub_flRealComplexMul_le {k : ℕ} {u c c_hat θ δ₁ δ₂ : ℝ} (z : ℂ)
    (hu : 0 ≤ u) (hku : ((k + 1 : ℕ) : ℝ) * u < 1)
    (hc : c_hat = c * (1 + θ)) (hθ : |θ| ≤ gammaConst k u)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) :
    ‖(c : ℂ) * z - flRealComplexMul c_hat z δ₁ δ₂‖ ≤
      gammaConst (k + 1) u * ‖(c : ℂ) * z‖ := by
  have hg_nn : 0 ≤ gammaConst (k + 1) u := gammaConst_nonneg (k + 1) hu hku
  have hre := abs_re_sub_flRealComplexMul_le (δ₂ := δ₂) z hu hku hc hθ hδ₁
  have him := abs_im_sub_flRealComplexMul_le (δ₁ := δ₁) z hu hku hc hθ hδ₂
  have hsq : ‖(c : ℂ) * z - flRealComplexMul c_hat z δ₁ δ₂‖ ^ 2 ≤
      (gammaConst (k + 1) u * ‖(c : ℂ) * z‖) ^ 2 := by
    have hre_sq : ((c : ℂ) * z - flRealComplexMul c_hat z δ₁ δ₂).re ^ 2 ≤
        (gammaConst (k + 1) u) ^ 2 * (c * z.re) ^ 2 := by
      rw [← sq_abs ((c : ℂ) * z - flRealComplexMul c_hat z δ₁ δ₂).re,
        ← sq_abs (c * z.re), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    have him_sq : ((c : ℂ) * z - flRealComplexMul c_hat z δ₁ δ₂).im ^ 2 ≤
        (gammaConst (k + 1) u) ^ 2 * (c * z.im) ^ 2 := by
      rw [← sq_abs ((c : ℂ) * z - flRealComplexMul c_hat z δ₁ δ₂).im,
        ← sq_abs (c * z.im), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, mul_pow, Complex.sq_norm,
      Complex.normSq_apply, ← sq, ← sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    have hsum := add_le_add hre_sq him_sq
    linarith only [hsum]
  exact le_of_sq_le_sq hsq (mul_nonneg hg_nn (norm_nonneg _))

/-- Componentwise real-part forward error bound for `flImagComplexMul` with a perturbed
imaginary scalar. -/
theorem abs_re_sub_flImagComplexMul_le {k : ℕ} {u c c_hat θ δ₁ δ₂ : ℝ} (z : ℂ)
    (hu : 0 ≤ u) (hku : ((k + 1 : ℕ) : ℝ) * u < 1)
    (hc : c_hat = c * (1 + θ)) (hθ : |θ| ≤ gammaConst k u) (hδ₁ : |δ₁| ≤ u) :
    |((c : ℂ) * Complex.I * z - flImagComplexMul c_hat z δ₁ δ₂).re| ≤
      gammaConst (k + 1) u * |c * z.im| := by
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_sub,
    flImagComplexMul_re, flMul_def, hc]
  have hid : -(c * z.im) - -(c * (1 + θ)) * z.im * (1 + δ₁) =
      ((1 + θ) * (1 + δ₁) - 1) * (c * z.im) := by ring
  rw [hid, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_one_add_mul_one_add_sub_one_le_gammaConst hu hku hθ hδ₁) (abs_nonneg _)

/-- Componentwise imaginary-part forward error bound for `flImagComplexMul` with a perturbed
imaginary scalar. -/
theorem abs_im_sub_flImagComplexMul_le {k : ℕ} {u c c_hat θ δ₁ δ₂ : ℝ} (z : ℂ)
    (hu : 0 ≤ u) (hku : ((k + 1 : ℕ) : ℝ) * u < 1)
    (hc : c_hat = c * (1 + θ)) (hθ : |θ| ≤ gammaConst k u) (hδ₂ : |δ₂| ≤ u) :
    |((c : ℂ) * Complex.I * z - flImagComplexMul c_hat z δ₁ δ₂).im| ≤
      gammaConst (k + 1) u * |c * z.re| := by
  simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add,
    flImagComplexMul_im, flMul_def, hc]
  have hid : c * z.re - c * (1 + θ) * z.re * (1 + δ₂) =
      -((1 + θ) * (1 + δ₂) - 1) * (c * z.re) := by ring
  rw [hid, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right
    (abs_one_add_mul_one_add_sub_one_le_gammaConst hu hku hθ hδ₂) (abs_nonneg _)

/-- Normwise forward error bound for `flImagComplexMul` with a perturbed imaginary scalar. -/
theorem norm_imagComplexMul_sub_flImagComplexMul_le {k : ℕ} {u c c_hat θ δ₁ δ₂ : ℝ} (z : ℂ)
    (hu : 0 ≤ u) (hku : ((k + 1 : ℕ) : ℝ) * u < 1)
    (hc : c_hat = c * (1 + θ)) (hθ : |θ| ≤ gammaConst k u)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) :
    ‖(c : ℂ) * Complex.I * z - flImagComplexMul c_hat z δ₁ δ₂‖ ≤
      gammaConst (k + 1) u * ‖(c : ℂ) * Complex.I * z‖ := by
  have hg_nn : 0 ≤ gammaConst (k + 1) u := gammaConst_nonneg (k + 1) hu hku
  have hre := abs_re_sub_flImagComplexMul_le (δ₂ := δ₂) z hu hku hc hθ hδ₁
  have him := abs_im_sub_flImagComplexMul_le (δ₁ := δ₁) z hu hku hc hθ hδ₂
  have hsq : ‖(c : ℂ) * Complex.I * z - flImagComplexMul c_hat z δ₁ δ₂‖ ^ 2 ≤
      (gammaConst (k + 1) u * ‖(c : ℂ) * Complex.I * z‖) ^ 2 := by
    have hre_sq : ((c : ℂ) * Complex.I * z - flImagComplexMul c_hat z δ₁ δ₂).re ^ 2 ≤
        (gammaConst (k + 1) u) ^ 2 * (c * z.im) ^ 2 := by
      rw [← sq_abs ((c : ℂ) * Complex.I * z - flImagComplexMul c_hat z δ₁ δ₂).re,
        ← sq_abs (c * z.im), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    have him_sq : ((c : ℂ) * Complex.I * z - flImagComplexMul c_hat z δ₁ δ₂).im ^ 2 ≤
        (gammaConst (k + 1) u) ^ 2 * (c * z.re) ^ 2 := by
      rw [← sq_abs ((c : ℂ) * Complex.I * z - flImagComplexMul c_hat z δ₁ δ₂).im,
        ← sq_abs (c * z.re), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, mul_pow, Complex.sq_norm,
      Complex.normSq_apply, ← sq, ← sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_sub,
      zero_add]
    have hsum := add_le_add hre_sq him_sq
    linarith only [hsum]
  exact le_of_sq_le_sq hsq (mul_nonneg hg_nn (norm_nonneg _))

/-- Normwise forward error bound for complex multiplication with pre-perturbed first operand
`w_hat.re = w.re * (1 + θ_r)` and `w_hat.im = w.im * (1 + θ_i)` bounded by `gammaConst k u`. -/
theorem norm_complexMul_sub_flComplexMul_perturbed_le
    (w w_hat z : ℂ) (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ) {k : ℕ} {u θ_r θ_i : ℝ}
    (hu : 0 ≤ u) (hku : ((k + 2 : ℕ) : ℝ) * u < 1)
    (hre : w_hat.re = w.re * (1 + θ_r)) (him : w_hat.im = w.im * (1 + θ_i))
    (hθr : |θ_r| ≤ gammaConst k u) (hθi : |θ_i| ≤ gammaConst k u)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) (hδ₃ : |δ₃| ≤ u)
    (hδ₄ : |δ₄| ≤ u) (hδ₅ : |δ₅| ≤ u) (hδ₆ : |δ₆| ≤ u) :
    ‖w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆‖ ≤
      Real.sqrt 2 * gammaConst (k + 2) u * ‖w * z‖ := by
  have hg_nn : 0 ≤ gammaConst (k + 2) u := gammaConst_nonneg (k + 2) hu hku
  have h1 : |(1 + θ_r) * (1 + δ₁) * (1 + δ₅) - 1| ≤ gammaConst (k + 2) u :=
    abs_one_add_mul_two_sub_one_le_gammaConst hu hku hθr hδ₁ hδ₅
  have h2 : |(1 + θ_i) * (1 + δ₂) * (1 + δ₅) - 1| ≤ gammaConst (k + 2) u :=
    abs_one_add_mul_two_sub_one_le_gammaConst hu hku hθi hδ₂ hδ₅
  have h3 : |(1 + θ_r) * (1 + δ₃) * (1 + δ₆) - 1| ≤ gammaConst (k + 2) u :=
    abs_one_add_mul_two_sub_one_le_gammaConst hu hku hθr hδ₃ hδ₆
  have h4 : |(1 + θ_i) * (1 + δ₄) * (1 + δ₆) - 1| ≤ gammaConst (k + 2) u :=
    abs_one_add_mul_two_sub_one_le_gammaConst hu hku hθi hδ₄ hδ₆
  have here : |(w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).re| ≤
      gammaConst (k + 2) u * (|w.re| * |z.re| + |w.im| * |z.im|) := by
    simp only [Complex.sub_re, Complex.mul_re, flComplexMul_re, flSub_def, flMul_def, hre, him]
    have hid : w.re * z.re - w.im * z.im -
          (w.re * (1 + θ_r) * z.re * (1 + δ₁) - w.im * (1 + θ_i) * z.im * (1 + δ₂)) *
            (1 + δ₅) =
        -((1 + θ_r) * (1 + δ₁) * (1 + δ₅) - 1) * (w.re * z.re) +
          ((1 + θ_i) * (1 + δ₂) * (1 + δ₅) - 1) * (w.im * z.im) := by ring
    rw [hid]
    calc |(-((1 + θ_r) * (1 + δ₁) * (1 + δ₅) - 1) * (w.re * z.re)) +
          ((1 + θ_i) * (1 + δ₂) * (1 + δ₅) - 1) * (w.im * z.im)|
        ≤ |(-((1 + θ_r) * (1 + δ₁) * (1 + δ₅) - 1) * (w.re * z.re))| +
            |((1 + θ_i) * (1 + δ₂) * (1 + δ₅) - 1) * (w.im * z.im)| := abs_add_le _ _
      _ = |(1 + θ_r) * (1 + δ₁) * (1 + δ₅) - 1| * (|w.re| * |z.re|) +
            |(1 + θ_i) * (1 + δ₂) * (1 + δ₅) - 1| * (|w.im| * |z.im|) := by
          simp only [abs_mul, abs_neg]
      _ ≤ gammaConst (k + 2) u * (|w.re| * |z.re|) +
            gammaConst (k + 2) u * (|w.im| * |z.im|) := by gcongr
      _ = gammaConst (k + 2) u * (|w.re| * |z.re| + |w.im| * |z.im|) := by ring
  have heim : |(w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).im| ≤
      gammaConst (k + 2) u * (|w.re| * |z.im| + |w.im| * |z.re|) := by
    simp only [Complex.sub_im, Complex.mul_im, flComplexMul_im, flAdd_def, flMul_def, hre, him]
    have hid : w.re * z.im + w.im * z.re -
          (w.re * (1 + θ_r) * z.im * (1 + δ₃) + w.im * (1 + θ_i) * z.re * (1 + δ₄)) *
            (1 + δ₆) =
        -((1 + θ_r) * (1 + δ₃) * (1 + δ₆) - 1) * (w.re * z.im) -
          ((1 + θ_i) * (1 + δ₄) * (1 + δ₆) - 1) * (w.im * z.re) := by ring
    rw [hid]
    calc |(-((1 + θ_r) * (1 + δ₃) * (1 + δ₆) - 1) * (w.re * z.im)) -
          ((1 + θ_i) * (1 + δ₄) * (1 + δ₆) - 1) * (w.im * z.re)|
        ≤ |(-((1 + θ_r) * (1 + δ₃) * (1 + δ₆) - 1) * (w.re * z.im))| +
            |((1 + θ_i) * (1 + δ₄) * (1 + δ₆) - 1) * (w.im * z.re)| := abs_sub _ _
      _ = |(1 + θ_r) * (1 + δ₃) * (1 + δ₆) - 1| * (|w.re| * |z.im|) +
            |(1 + θ_i) * (1 + δ₄) * (1 + δ₆) - 1| * (|w.im| * |z.re|) := by
          simp only [abs_mul, abs_neg]
      _ ≤ gammaConst (k + 2) u * (|w.re| * |z.im|) +
            gammaConst (k + 2) u * (|w.im| * |z.re|) := by gcongr
      _ = gammaConst (k + 2) u * (|w.re| * |z.im| + |w.im| * |z.re|) := by ring
  have hre_sq : (w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).re ^ 2 ≤
      gammaConst (k + 2) u ^ 2 * (|w.re| * |z.re| + |w.im| * |z.im|) ^ 2 := by
    rw [← sq_abs (w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).re, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) here 2
  have him_sq : (w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).im ^ 2 ≤
      gammaConst (k + 2) u ^ 2 * (|w.re| * |z.im| + |w.im| * |z.re|) ^ 2 := by
    rw [← sq_abs (w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).im, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) heim 2
  have hsum_sq : (|w.re| * |z.re| + |w.im| * |z.im|) ^ 2 +
      (|w.re| * |z.im| + |w.im| * |z.re|) ^ 2 ≤
      2 * (w.re ^ 2 + w.im ^ 2) * (z.re ^ 2 + z.im ^ 2) := by
    have hs1 : 0 ≤ (|w.re| * |z.re| - |w.im| * |z.im|) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (|w.re| * |z.im| - |w.im| * |z.re|) ^ 2 := sq_nonneg _
    have hid : 2 * (|w.re| ^ 2 + |w.im| ^ 2) * (|z.re| ^ 2 + |z.im| ^ 2) -
        ((|w.re| * |z.re| + |w.im| * |z.im|) ^ 2 +
          (|w.re| * |z.im| + |w.im| * |z.re|) ^ 2) =
        (|w.re| * |z.re| - |w.im| * |z.im|) ^ 2 +
          (|w.re| * |z.im| - |w.im| * |z.re|) ^ 2 := by ring
    rw [← sq_abs w.re, ← sq_abs w.im, ← sq_abs z.re, ← sq_abs z.im]
    linarith only [hs1, hs2, hid]
  have hsq : ‖w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆‖ ^ 2 ≤
      (Real.sqrt 2 * gammaConst (k + 2) u * ‖w * z‖) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num), norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply,
      Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, ← sq, ← sq]
    have h12 : (w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).re ^ 2 +
        (w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).im ^ 2 ≤
        gammaConst (k + 2) u ^ 2 * ((|w.re| * |z.re| + |w.im| * |z.im|) ^ 2 +
          (|w.re| * |z.im| + |w.im| * |z.re|) ^ 2) := by
      have hsum := add_le_add hre_sq him_sq
      linarith only [hsum]
    have hmul : gammaConst (k + 2) u ^ 2 * ((|w.re| * |z.re| + |w.im| * |z.im|) ^ 2 +
          (|w.re| * |z.im| + |w.im| * |z.re|) ^ 2) ≤
        gammaConst (k + 2) u ^ 2 * (2 * (w.re ^ 2 + w.im ^ 2) * (z.re ^ 2 + z.im ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
    calc (w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).re ^ 2 +
          (w * z - flComplexMul w_hat z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆).im ^ 2
        ≤ gammaConst (k + 2) u ^ 2 * (2 * (w.re ^ 2 + w.im ^ 2) * (z.re ^ 2 + z.im ^ 2)) :=
          le_trans h12 hmul
      _ = 2 * gammaConst (k + 2) u ^ 2 * ((w.re ^ 2 + w.im ^ 2) * (z.re ^ 2 + z.im ^ 2)) := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hg_nn) (norm_nonneg _))

/-- Normwise forward error bound for unperturbed complex scalar floating-point multiplication:
`‖w * z - flComplexMul w z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆‖ ≤ Real.sqrt 2 * gammaConst 2 u * ‖w * z‖`. -/
theorem norm_complexMul_sub_flComplexMul_le
    (w z : ℂ) (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ) {u : ℝ} (hu : 0 ≤ u) (h2u : 2 * u < 1)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) (hδ₃ : |δ₃| ≤ u)
    (hδ₄ : |δ₄| ≤ u) (hδ₅ : |δ₅| ≤ u) (hδ₆ : |δ₆| ≤ u) :
    ‖w * z - flComplexMul w z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆‖ ≤
      Real.sqrt 2 * gammaConst 2 u * ‖w * z‖ := by
  have hku : ((0 + 2 : ℕ) : ℝ) * u < 1 := by norm_num; exact h2u
  exact norm_complexMul_sub_flComplexMul_perturbed_le (k := 0) (θ_r := 0) (θ_i := 0)
    w w z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ hu hku (by ring) (by ring) (by simp) (by simp)
    hδ₁ hδ₂ hδ₃ hδ₄ hδ₅ hδ₆

/-- Non-vacuity witness for complex floating-point multiplication: there exist `u > 0` with
`2 * u < 1`, nonzero complex operands, and `u`-bounded perturbations attaining a nonzero error
satisfying the `Real.sqrt 2 * gammaConst 2 u * ‖w * z‖` bound. -/
theorem exists_flComplexMul_error_witness :
    ∃ (u : ℝ) (w z : ℂ) (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ),
      0 < u ∧ 2 * u < 1 ∧
      |δ₁| ≤ u ∧ |δ₂| ≤ u ∧ |δ₃| ≤ u ∧ |δ₄| ≤ u ∧ |δ₅| ≤ u ∧ |δ₆| ≤ u ∧
      w * z ≠ 0 ∧ flComplexMul w z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ ≠ w * z ∧
      ‖w * z - flComplexMul w z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆‖ ≤
        Real.sqrt 2 * gammaConst 2 u * ‖w * z‖ := by
  let u : ℝ := 1 / 32
  let w : ℂ := ⟨1, 1⟩
  let z : ℂ := ⟨1, 1⟩
  refine ⟨u, w, z, u, -u, u, u, u, u, by norm_num [u], by norm_num [u],
    by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u],
    by norm_num [u], by norm_num [u], ?_, ?_, ?_⟩
  · intro hwz
    have him := congrArg Complex.im hwz
    simp [w, z] at him
  · intro heq
    have hre := congrArg Complex.re heq
    simp [flComplexMul_re, w, z, u] at hre
    norm_num at hre
  · exact norm_complexMul_sub_flComplexMul_le w z u (-u) u u u u
      (by norm_num [u]) (by norm_num [u]) (by norm_num [u]) (by norm_num [u])
      (by norm_num [u]) (by norm_num [u]) (by norm_num [u]) (by norm_num [u])

/-- Sharpness witness for the `Real.sqrt 2` factor in complex multiplication: omitting
`Real.sqrt 2` fails even for valid `u`-bounded perturbations with `0 < u` and `2 * u < 1`. -/
theorem exists_not_norm_complexMul_bound :
    ∃ (u : ℝ) (w z : ℂ) (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ),
      0 < u ∧ 2 * u < 1 ∧
      |δ₁| ≤ u ∧ |δ₂| ≤ u ∧ |δ₃| ≤ u ∧ |δ₄| ≤ u ∧ |δ₅| ≤ u ∧ |δ₆| ≤ u ∧
      ¬ (‖w * z - flComplexMul w z δ₁ δ₂ δ₃ δ₄ δ₅ δ₆‖ ≤
          gammaConst 2 u * ‖w * z‖) := by
  let u : ℝ := 1 / 32
  let w : ℂ := ⟨1, 1⟩
  let z : ℂ := ⟨1, 1⟩
  refine ⟨u, w, z, u, -u, u, u, u, u, by norm_num [u], by norm_num [u],
    by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u],
    by norm_num [u], by norm_num [u], fun hle ↦ ?_⟩
  have hwz : w * z = ⟨0, 2⟩ := by
    apply Complex.ext <;> simp [w, z]
    norm_num
  have hsq : ‖w * z - flComplexMul w z u (-u) u u u u‖ ^ 2 ≤
      (gammaConst 2 u * ‖w * z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [hwz, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, mul_pow,
    Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
  simp only [Complex.sub_re, Complex.sub_im, flComplexMul_re, flComplexMul_im,
    flSub_def, flAdd_def, flMul_def, gammaConst_def, w, z, u] at hsq
  norm_num at hsq

end ComplexScalarMul

end FloatingPoint
