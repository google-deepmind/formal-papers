module

public import PaperLib.Analysis.Real.IntervalComponents
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional $C^2$ Whitney Extension and Disjoint-Interval Series Gluing

This module develops one-dimensional $C^2$ quintic Hermite interpolation, $C^2$ interval and
disjoint-series gluing, and the one-dimensional $C^2$ Whitney extension theorem on nonempty compact
subsets of `ℝ`:

1. **Quintic Hermite interpolation (`Real.hermiteQuintic`)**: Taylor-remainder quintic matching
   `(y₀, d₀, s₀)` at `p` and `(y₁, d₁, s₁)` at `q`, with $C^2$ regularity and Taylor-remainder
   bounds on `[p, q]`.
2. **$C^2$ gluing (`Real.patchIcc`, `Real.contDiff_two_tsum_disjoint_Icc`)**: global and relative
   $C^2$ patching on compact intervals and countable disjoint-interval $C^2$ series gluing.
3. **One-dimensional $C^2$ Whitney extension (`Real.exists_contDiff_two_eqOn_compact`)**: global
   $C^2$ extension of $1$-dimensional $C^2$ Whitney jets on nonempty compact sets `E ⊆ ℝ`.

## Main declarations

* `Real.hermiteQuintic`, `Real.contDiff_hermiteQuintic`, `Real.deriv_hermiteQuintic`,
  `Real.deriv2_hermiteQuintic`, `Real.abs_deriv2_hermiteQuintic_sub_left_le`,
  `Real.abs_deriv2_hermiteQuintic_sub_right_le`, `Real.abs_hermiteQuintic_sub_left_le`,
  `Real.abs_hermiteQuintic_sub_right_le`, `Real.abs_deriv_hermiteQuintic_sub_left_le`,
  `Real.abs_deriv_hermiteQuintic_sub_right_le`.
* `Real.patchIcc`, `Real.contDiff_two_patchIcc`, `Real.contDiff_two_patchIcc_of_contDiff`,
  `Real.contDiffOn_Icc_patchIcc`, `Real.contDiff_two_tsum_disjoint_Icc`,
  `Real.deriv_tsum_disjoint_Icc`, `Real.deriv2_tsum_disjoint_Icc`.
* `Real.exists_contDiff_two_eqOn_compact`.

## References

* Paweł Goldstein, Piotr Hajłasz, *$\mathbf{C^2}$-Lusin approximation of convex functions: one
  variable case*, arXiv:2505.22975 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped ContDiff Interval Topology

namespace Real

/-! ### 1. Quintic Hermite Interpolation -/

section HermiteQuintic

/-- Quintic Hermite interpolant on `[p, q]` matching `(y₀, d₀, s₀)` at `p` and `(y₁, d₁, s₁)` at
`q`, written in Taylor remainder form around `p`. -/
noncomputable def hermiteQuintic (p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ) : ℝ :=
  let t := (x - p) / (q - p)
  let Δ₀ := y₁ - y₀ - d₀ * (q - p) - (1 / 2) * s₀ * (q - p) ^ 2
  let Δ₁ := d₁ - d₀ - s₀ * (q - p)
  let Δ₂ := s₁ - s₀
  y₀ + d₀ * (x - p) + (1 / 2) * s₀ * (x - p) ^ 2 +
    Δ₀ * (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) +
    (q - p) * Δ₁ * (-4 * t ^ 3 + 7 * t ^ 4 - 3 * t ^ 5) +
    (q - p) ^ 2 * Δ₂ * ((1 / 2) * t ^ 3 - t ^ 4 + (1 / 2) * t ^ 5)

/-- Definitional unfolding of `Real.hermiteQuintic`. -/
theorem hermiteQuintic_def (p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ) :
    hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁ x =
      let t := (x - p) / (q - p)
      let Δ₀ := y₁ - y₀ - d₀ * (q - p) - (1 / 2) * s₀ * (q - p) ^ 2
      let Δ₁ := d₁ - d₀ - s₀ * (q - p)
      let Δ₂ := s₁ - s₀
      y₀ + d₀ * (x - p) + (1 / 2) * s₀ * (x - p) ^ 2 +
        Δ₀ * (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) +
        (q - p) * Δ₁ * (-4 * t ^ 3 + 7 * t ^ 4 - 3 * t ^ 5) +
        (q - p) ^ 2 * Δ₂ * ((1 / 2) * t ^ 3 - t ^ 4 + (1 / 2) * t ^ 5) :=
  rfl

/-- Endpoint-swap symmetry of `Real.hermiteQuintic` when `p ≠ q`. -/
theorem hermiteQuintic_symm {p q : ℝ} (hpq : p ≠ q) (y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ) :
    hermiteQuintic q p y₁ d₁ s₁ y₀ d₀ s₀ x = hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁ x := by
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  simp only [hermiteQuintic_def]; field_simp; ring

/-- `Real.hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁` is `C^2` on `ℝ`. -/
theorem contDiff_hermiteQuintic (p q y₀ d₀ s₀ y₁ d₁ s₁ : ℝ) :
    ContDiff ℝ 2 (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) := by
  unfold hermiteQuintic; fun_prop

private lemma hasDerivAt_poly3 {f : ℝ → ℝ} {f' c a₀ a₁ a₂ : ℝ} {n₀ n₁ n₂ : ℕ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z ↦ c * (a₀ * f z ^ n₀ + a₁ * f z ^ n₁ + a₂ * f z ^ n₂))
      (c * (a₀ * (n₀ * f x ^ (n₀ - 1) * f') + a₁ * (n₁ * f x ^ (n₁ - 1) * f') +
        a₂ * (n₂ * f x ^ (n₂ - 1) * f'))) x :=
  (((hf.pow n₀).const_mul a₀).add ((hf.pow n₁).const_mul a₁)).add
    ((hf.pow n₂).const_mul a₂) |>.const_mul c

/-- Strict derivative relation for `Real.hermiteQuintic` at every point `x : ℝ`. -/
theorem hasDerivAt_hermiteQuintic (p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ) :
    HasDerivAt (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁)
      (let t := (x - p) / (q - p)
      let Δ₀ := y₁ - y₀ - d₀ * (q - p) - (1 / 2) * s₀ * (q - p) ^ 2
      let Δ₁ := d₁ - d₀ - s₀ * (q - p)
      let Δ₂ := s₁ - s₀
      d₀ + s₀ * (x - p) +
        (Δ₀ / (q - p)) * (30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4) +
        Δ₁ * (-12 * t ^ 2 + 28 * t ^ 3 - 15 * t ^ 4) +
        (q - p) * Δ₂ * ((3 / 2) * t ^ 2 - 4 * t ^ 3 + (5 / 2) * t ^ 4)) x := by
  unfold hermiteQuintic
  set L := q - p; set Δ₀ := y₁ - y₀ - d₀ * L - (1 / 2) * s₀ * L ^ 2
  set Δ₁ := d₁ - d₀ - s₀ * L; set Δ₂ := s₁ - s₀
  have hx : HasDerivAt (fun z : ℝ ↦ z - p) 1 x := (hasDerivAt_id x).sub_const p
  have ht : HasDerivAt (fun z : ℝ ↦ (z - p) / L) (1 / L) x := hx.div_const L
  have h0 := ((hasDerivAt_const x y₀).add (hx.const_mul d₀)).add
    ((hx.pow 2).const_mul ((1 / 2) * s₀))
  have h1 := hasDerivAt_poly3 (c := Δ₀) (a₀ := 10) (a₁ := -15) (a₂ := 6)
    (n₀ := 3) (n₁ := 4) (n₂ := 5) ht
  have h2 := hasDerivAt_poly3 (c := L * Δ₁) (a₀ := -4) (a₁ := 7) (a₂ := -3)
    (n₀ := 3) (n₁ := 4) (n₂ := 5) ht
  have h3 := hasDerivAt_poly3 (c := L ^ 2 * Δ₂) (a₀ := 1 / 2) (a₁ := -1) (a₂ := 1 / 2)
    (n₀ := 3) (n₁ := 4) (n₂ := 5) ht
  simp only [sub_eq_add_neg, neg_mul, one_mul] at h1 h2 h3 ⊢
  convert ((h0.add h1).add h2).add h3 using 1
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  clear_value L Δ₀ Δ₁ Δ₂
  by_cases hL : L = 0
  · rw [hL]; norm_num; ring
  · field_simp; ring

/-- Explicit first derivative formula for `Real.hermiteQuintic`. -/
theorem deriv_hermiteQuintic (p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ) :
    deriv (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) x =
      let t := (x - p) / (q - p)
      let Δ₀ := y₁ - y₀ - d₀ * (q - p) - (1 / 2) * s₀ * (q - p) ^ 2
      let Δ₁ := d₁ - d₀ - s₀ * (q - p)
      let Δ₂ := s₁ - s₀
      d₀ + s₀ * (x - p) +
        (Δ₀ / (q - p)) * (30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4) +
        Δ₁ * (-12 * t ^ 2 + 28 * t ^ 3 - 15 * t ^ 4) +
        (q - p) * Δ₂ * ((3 / 2) * t ^ 2 - 4 * t ^ 3 + (5 / 2) * t ^ 4) :=
  (hasDerivAt_hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁ x).deriv

/-- Strict second derivative relation for `Real.hermiteQuintic` at every point `x : ℝ`. -/
theorem hasDerivAt_deriv_hermiteQuintic (p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ) :
    HasDerivAt (deriv (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁))
      (let t := (x - p) / (q - p)
      let Δ₀ := y₁ - y₀ - d₀ * (q - p) - (1 / 2) * s₀ * (q - p) ^ 2
      let Δ₁ := d₁ - d₀ - s₀ * (q - p)
      let Δ₂ := s₁ - s₀
      s₀ +
        (Δ₀ / (q - p) ^ 2) * (60 * t - 180 * t ^ 2 + 120 * t ^ 3) +
        (Δ₁ / (q - p)) * (-24 * t + 84 * t ^ 2 - 60 * t ^ 3) +
        Δ₂ * (3 * t - 12 * t ^ 2 + 10 * t ^ 3)) x := by
  rw [funext (deriv_hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁)]
  set L := q - p
  set Δ₀ := y₁ - y₀ - d₀ * L - (1 / 2) * s₀ * L ^ 2
  set Δ₁ := d₁ - d₀ - s₀ * L
  set Δ₂ := s₁ - s₀
  have hx : HasDerivAt (fun z : ℝ ↦ z - p) 1 x := (hasDerivAt_id x).sub_const p
  have ht : HasDerivAt (fun z : ℝ ↦ (z - p) / L) (1 / L) x := hx.div_const L
  have h0 : HasDerivAt (fun z : ℝ ↦ d₀ + s₀ * (z - p)) (0 + s₀ * 1) x :=
    (hasDerivAt_const x d₀).add (hx.const_mul s₀)
  have h1 := hasDerivAt_poly3 (c := Δ₀ / L) (a₀ := 30) (a₁ := -60) (a₂ := 30)
    (n₀ := 2) (n₁ := 3) (n₂ := 4) ht
  have h2 := hasDerivAt_poly3 (c := Δ₁) (a₀ := -12) (a₁ := 28) (a₂ := -15)
    (n₀ := 2) (n₁ := 3) (n₂ := 4) ht
  have h3 := hasDerivAt_poly3 (c := L * Δ₂) (a₀ := 3 / 2) (a₁ := -4) (a₂ := 5 / 2)
    (n₀ := 2) (n₁ := 3) (n₂ := 4) ht
  simp only [sub_eq_add_neg, neg_mul] at h1 h2 h3 ⊢
  convert ((h0.add h1).add h2).add h3 using 1
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  clear_value L Δ₀ Δ₁ Δ₂
  by_cases hL : L = 0
  · rw [hL]; norm_num
  · field_simp; ring

/-- Explicit second derivative formula for `Real.hermiteQuintic`. -/
theorem deriv2_hermiteQuintic (p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ) :
    deriv^[2] (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) x =
      let t := (x - p) / (q - p)
      let Δ₀ := y₁ - y₀ - d₀ * (q - p) - (1 / 2) * s₀ * (q - p) ^ 2
      let Δ₁ := d₁ - d₀ - s₀ * (q - p)
      let Δ₂ := s₁ - s₀
      s₀ +
        (Δ₀ / (q - p) ^ 2) * (60 * t - 180 * t ^ 2 + 120 * t ^ 3) +
        (Δ₁ / (q - p)) * (-24 * t + 84 * t ^ 2 - 60 * t ^ 3) +
        Δ₂ * (3 * t - 12 * t ^ 2 + 10 * t ^ 3) :=
  (hasDerivAt_deriv_hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁ x).deriv

private lemma continuous_deriv2_hermiteQuintic (p q y₀ d₀ s₀ y₁ d₁ s₁ : ℝ) :
    Continuous (deriv^[2] (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁)) := by
  rw [show deriv^[2] (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) = fun x : ℝ ↦
      let t := (x - p) / (q - p)
      let Δ₀ := y₁ - y₀ - d₀ * (q - p) - (1 / 2) * s₀ * (q - p) ^ 2
      let Δ₁ := d₁ - d₀ - s₀ * (q - p)
      let Δ₂ := s₁ - s₀
      s₀ + (Δ₀ / (q - p) ^ 2) * (60 * t - 180 * t ^ 2 + 120 * t ^ 3) +
        (Δ₁ / (q - p)) * (-24 * t + 84 * t ^ 2 - 60 * t ^ 3) +
        Δ₂ * (3 * t - 12 * t ^ 2 + 10 * t ^ 3) from
    funext (deriv2_hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁)]
  fun_prop

/-- Value of `Real.hermiteQuintic` at the left endpoint `p`. -/
@[simp, grind =]
theorem hermiteQuintic_left (p q y₀ d₀ s₀ y₁ d₁ s₁ : ℝ) :
    hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁ p = y₀ := by
  simp [hermiteQuintic_def]

/-- First derivative of `Real.hermiteQuintic` at the left endpoint `p`. -/
@[simp, grind =]
theorem deriv_hermiteQuintic_left (p q y₀ d₀ s₀ y₁ d₁ s₁ : ℝ) :
    deriv (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) p = d₀ := by
  simp [deriv_hermiteQuintic]

/-- Second derivative of `Real.hermiteQuintic` at the left endpoint `p`. -/
@[simp, grind =]
theorem deriv2_hermiteQuintic_left (p q y₀ d₀ s₀ y₁ d₁ s₁ : ℝ) :
    deriv^[2] (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) p = s₀ := by
  simp [deriv2_hermiteQuintic]

/-- Value of `Real.hermiteQuintic` at the right endpoint `q` when `p < q`. -/
@[simp, grind =]
theorem hermiteQuintic_right {p q : ℝ} (hpq : p < q) (y₀ d₀ s₀ y₁ d₁ s₁ : ℝ) :
    hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁ q = y₁ := by
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  simp only [hermiteQuintic_def]; field_simp; ring

/-- First derivative of `Real.hermiteQuintic` at the right endpoint `q` when `p < q`. -/
@[simp, grind =]
theorem deriv_hermiteQuintic_right {p q : ℝ} (hpq : p < q) (y₀ d₀ s₀ y₁ d₁ s₁ : ℝ) :
    deriv (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) q = d₁ := by
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  simp only [deriv_hermiteQuintic]; field_simp; ring

/-- Second derivative of `Real.hermiteQuintic` at the right endpoint `q` when `p < q`. -/
@[simp, grind =]
theorem deriv2_hermiteQuintic_right {p q : ℝ} (hpq : p < q) (y₀ d₀ s₀ y₁ d₁ s₁ : ℝ) :
    deriv^[2] (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) q = s₁ := by
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  simp only [deriv2_hermiteQuintic]; field_simp; ring

private lemma abs_add3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_pow_quad_le (k : ℕ) {a b c M t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hbd : |a| + |b| + |c| ≤ M) : |t ^ k * (a + b * t + c * t ^ 2)| ≤ M * t ^ k := by
  have h1 : |b * t| ≤ |b| := by
    rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_of_le_one_right (abs_nonneg b) ht1
  have h2 : |c * t ^ 2| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_of_le_one_right (abs_nonneg c) (by nlinarith)
  have hq : |a + b * t + c * t ^ 2| ≤ M := by linarith [abs_add3 a (b * t) (c * t ^ 2)]
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 k)]
  exact (mul_le_mul_of_nonneg_left hq (pow_nonneg ht0 k)).trans_eq (mul_comm _ _)

private lemma abs_poly_d2_0 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |60 * t - 180 * t ^ 2 + 120 * t ^ 3| ≤ 120 * t := by
  rw [show 60 * t - 180 * t ^ 2 + 120 * t ^ 3 = t * (60 * (1 - t) * (1 - 2 * t)) by ring,
    abs_mul, abs_of_nonneg ht0, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60)]
  have h1 : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 : 60 * |1 - t| * |1 - 2 * t| ≤ 120 := by
    nlinarith [abs_nonneg (1 - t), abs_nonneg (1 - 2 * t)]
  exact (mul_le_mul_of_nonneg_left h3 ht0).trans_eq (mul_comm _ _)

private lemma abs_poly_d2_1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |-24 * t + 84 * t ^ 2 - 60 * t ^ 3| ≤ 120 * t := by
  rw [show -24 * t + 84 * t ^ 2 - 60 * t ^ 3 = t * (-12 * (1 - t) * (2 - 5 * t)) by ring,
    abs_mul, abs_of_nonneg ht0, abs_mul, abs_mul, show |(-12 : ℝ)| = 12 by norm_num]
  have h1 : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |2 - 5 * t| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 : 12 * |1 - t| * |2 - 5 * t| ≤ 120 := by
    nlinarith [abs_nonneg (1 - t), abs_nonneg (2 - 5 * t)]
  exact (mul_le_mul_of_nonneg_left h3 ht0).trans_eq (mul_comm _ _)

private lemma abs_poly_d2_2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |3 * t - 12 * t ^ 2 + 10 * t ^ 3| ≤ 120 * t := by
  convert abs_pow_quad_le 1 ht0 ht1 (by norm_num : |(3 : ℝ)| + |-12| + |10| ≤ 120) using 2
  · ring
  · rw [pow_one]

private lemma abs_poly_d0_0 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5| ≤ 31 * t ^ 3 := by
  convert abs_pow_quad_le 3 ht0 ht1 (by norm_num : |(10 : ℝ)| + |-15| + |6| ≤ 31) using 2; ring

private lemma abs_poly_d0_1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |-4 * t ^ 3 + 7 * t ^ 4 - 3 * t ^ 5| ≤ 31 * t ^ 3 := by
  convert abs_pow_quad_le 3 ht0 ht1 (by norm_num : |(-4 : ℝ)| + |7| + |-3| ≤ 31) using 2; ring

private lemma abs_poly_d0_2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(1 / 2) * t ^ 3 - t ^ 4 + (1 / 2) * t ^ 5| ≤ 31 * t ^ 3 := by
  convert abs_pow_quad_le 3 ht0 ht1
    (by norm_num : |(1 / 2 : ℝ)| + |-1| + |1 / 2| ≤ 31) using 2; ring

private lemma abs_poly_d1_0 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4| ≤ 55 * t ^ 2 := by
  rw [show 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 = t ^ 2 * (30 * (1 - t) ^ 2) by ring,
    abs_mul, abs_of_nonneg (sq_nonneg t), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 30),
    abs_pow]
  have h1 : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpoly : 30 * |1 - t| ^ 2 ≤ 55 := by nlinarith [abs_nonneg (1 - t)]
  exact (mul_le_mul_of_nonneg_left hpoly (sq_nonneg t)).trans_eq (mul_comm _ _)

private lemma abs_poly_d1_1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |-12 * t ^ 2 + 28 * t ^ 3 - 15 * t ^ 4| ≤ 55 * t ^ 2 := by
  convert abs_pow_quad_le 2 ht0 ht1
    (by norm_num : |(-12 : ℝ)| + |28| + |-15| ≤ 55) using 2; ring

private lemma abs_poly_d1_2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(3 / 2) * t ^ 2 - 4 * t ^ 3 + (5 / 2) * t ^ 4| ≤ 55 * t ^ 2 := by
  convert abs_pow_quad_le 2 ht0 ht1
    (by norm_num : |(3 / 2 : ℝ)| + |-4| + |5 / 2| ≤ 55) using 2; ring

private lemma abs_linear3_le {a₀ a₁ a₂ p₀ p₁ p₂ M : ℝ}
    (hp₀ : |p₀| ≤ M) (hp₁ : |p₁| ≤ M) (hp₂ : |p₂| ≤ M) :
    |a₀ * p₀ + a₁ * p₁ + a₂ * p₂| ≤ M * (|a₀| + |a₁| + |a₂|) := by
  have h0 : |a₀ * p₀| ≤ |a₀| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp₀ (abs_nonneg _)
  have h1 : |a₁ * p₁| ≤ |a₁| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp₁ (abs_nonneg _)
  have h2 : |a₂ * p₂| ≤ |a₂| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp₂ (abs_nonneg _)
  exact (abs_add3 _ _ _).trans (by linarith)

/-- Second-derivative Taylor remainder bound for `Real.hermiteQuintic` near the left endpoint `p`
on `Set.Icc p q` when `p < q`. -/
theorem abs_deriv2_hermiteQuintic_sub_left_le {p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ}
    (hpq : p < q) (hx : x ∈ Set.Icc p q) :
    |deriv^[2] (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) x - s₀| ≤
      120 * ((x - p) / (q - p)) *
        (|y₁ - y₀ - d₀ * (q - p) - (1 / 2) * s₀ * (q - p) ^ 2| / (q - p) ^ 2 +
          |d₁ - d₀ - s₀ * (q - p)| / (q - p) + |s₁ - s₀|) := by
  set L := q - p; have hL : 0 < L := sub_pos.mpr hpq; set t := (x - p) / L
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hL.le
  have ht1 : t ≤ 1 := (div_le_one hL).mpr (sub_le_sub_right hx.2 p)
  rw [show deriv^[2] (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) x - s₀ =
      ((y₁ - y₀ - d₀ * L - (1 / 2) * s₀ * L ^ 2) / L ^ 2) * (60 * t - 180 * t ^ 2 + 120 * t ^ 3) +
      ((d₁ - d₀ - s₀ * L) / L) * (-24 * t + 84 * t ^ 2 - 60 * t ^ 3) +
      (s₁ - s₀) * (3 * t - 12 * t ^ 2 + 10 * t ^ 3) by rw [deriv2_hermiteQuintic]; ring]
  have h := abs_linear3_le (abs_poly_d2_0 ht0 ht1) (abs_poly_d2_1 ht0 ht1) (abs_poly_d2_2 ht0 ht1)
    (a₀ := (y₁ - y₀ - d₀ * L - (1 / 2) * s₀ * L ^ 2) / L ^ 2)
    (a₁ := (d₁ - d₀ - s₀ * L) / L) (a₂ := s₁ - s₀)
  rwa [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hL), abs_of_pos hL] at h

/-- Value Taylor remainder bound for `Real.hermiteQuintic` near the left endpoint `p` on
`Set.Icc p q` when `p < q`. -/
theorem abs_hermiteQuintic_sub_left_le {p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ}
    (hpq : p < q) (hx : x ∈ Set.Icc p q) :
    |hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁ x -
        (y₀ + d₀ * (x - p) + (1 / 2) * s₀ * (x - p) ^ 2)| ≤
      31 * ((x - p) / (q - p)) ^ 3 *
        (|y₁ - y₀ - d₀ * (q - p) - (1 / 2) * s₀ * (q - p) ^ 2| +
          (q - p) * |d₁ - d₀ - s₀ * (q - p)| + (q - p) ^ 2 * |s₁ - s₀|) := by
  set L := q - p; have hL : 0 < L := sub_pos.mpr hpq; set t := (x - p) / L
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hL.le
  have ht1 : t ≤ 1 := (div_le_one hL).mpr (sub_le_sub_right hx.2 p)
  rw [show hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁ x -
        (y₀ + d₀ * (x - p) + (1 / 2) * s₀ * (x - p) ^ 2) =
      (y₁ - y₀ - d₀ * L - (1 / 2) * s₀ * L ^ 2) * (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) +
      (L * (d₁ - d₀ - s₀ * L)) * (-4 * t ^ 3 + 7 * t ^ 4 - 3 * t ^ 5) +
      (L ^ 2 * (s₁ - s₀)) * ((1 / 2) * t ^ 3 - t ^ 4 + (1 / 2) * t ^ 5) by
    rw [hermiteQuintic_def]; ring]
  have h := abs_linear3_le (abs_poly_d0_0 ht0 ht1) (abs_poly_d0_1 ht0 ht1) (abs_poly_d0_2 ht0 ht1)
    (a₀ := y₁ - y₀ - d₀ * L - (1 / 2) * s₀ * L ^ 2)
    (a₁ := L * (d₁ - d₀ - s₀ * L)) (a₂ := L ^ 2 * (s₁ - s₀))
  rwa [abs_mul, abs_mul, abs_of_pos hL, abs_of_pos (sq_pos_of_pos hL)] at h

/-- First-derivative Taylor remainder bound for `Real.hermiteQuintic` near the left endpoint `p` on
`Set.Icc p q` when `p < q`. -/
theorem abs_deriv_hermiteQuintic_sub_left_le {p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ}
    (hpq : p < q) (hx : x ∈ Set.Icc p q) :
    |deriv (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) x - (d₀ + s₀ * (x - p))| ≤
      55 * (((x - p) / (q - p)) ^ 2 / (q - p)) *
        (|y₁ - y₀ - d₀ * (q - p) - (1 / 2) * s₀ * (q - p) ^ 2| +
          (q - p) * |d₁ - d₀ - s₀ * (q - p)| + (q - p) ^ 2 * |s₁ - s₀|) := by
  set L := q - p; have hL : 0 < L := sub_pos.mpr hpq; have hL_ne : L ≠ 0 := hL.ne'
  set t := (x - p) / L; have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hL.le
  have ht1 : t ≤ 1 := (div_le_one hL).mpr (sub_le_sub_right hx.2 p)
  set Δ₀ := y₁ - y₀ - d₀ * L - (1 / 2) * s₀ * L ^ 2; set Δ₁ := d₁ - d₀ - s₀ * L; set Δ₂ := s₁ - s₀
  rw [show deriv (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) x - (d₀ + s₀ * (x - p)) =
      (Δ₀ / L) * (30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4) +
      Δ₁ * (-12 * t ^ 2 + 28 * t ^ 3 - 15 * t ^ 4) +
      (L * Δ₂) * ((3 / 2) * t ^ 2 - 4 * t ^ 3 + (5 / 2) * t ^ 4) by
    rw [deriv_hermiteQuintic]; ring]
  have h := abs_linear3_le (a₀ := Δ₀ / L) (a₁ := Δ₁) (a₂ := L * Δ₂)
    (abs_poly_d1_0 ht0 ht1) (abs_poly_d1_1 ht0 ht1) (abs_poly_d1_2 ht0 ht1)
  rw [abs_div, abs_mul, abs_of_pos hL] at h
  exact h.trans_eq (by field_simp)

private lemma hermiteQuintic_reflect {p q : ℝ} (hpq : p ≠ q) (y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ) :
    hermiteQuintic (-q) (-p) y₁ (-d₁) s₁ y₀ (-d₀) s₀ (-x) =
      hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁ x := by
  have h1 : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have h2 : -p - -q ≠ 0 := (show -p - -q = q - p by ring) ▸ h1
  simp only [hermiteQuintic_def]; field_simp; ring

private lemma deriv_hermiteQuintic_reflect {p q : ℝ} (hpq : p ≠ q) (y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ) :
    deriv (hermiteQuintic (-q) (-p) y₁ (-d₁) s₁ y₀ (-d₀) s₀) (-x) =
      -deriv (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) x := by
  have h1 : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have h2 : -p - -q ≠ 0 := (show -p - -q = q - p by ring) ▸ h1
  simp only [deriv_hermiteQuintic]; field_simp; ring

private lemma deriv2_hermiteQuintic_reflect {p q : ℝ} (hpq : p ≠ q) (y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ) :
    deriv^[2] (hermiteQuintic (-q) (-p) y₁ (-d₁) s₁ y₀ (-d₀) s₀) (-x) =
      deriv^[2] (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) x := by
  have h1 : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have h2 : -p - -q ≠ 0 := (show -p - -q = q - p by ring) ▸ h1
  simp only [deriv2_hermiteQuintic]; field_simp; ring

private lemma hermite_right_arg_eqs (p q x y₀ y₁ d₀ d₁ s₁ : ℝ) :
    (-p - -q = q - p) ∧
    ((-x - -q) / (-p - -q) = (q - x) / (q - p)) ∧
    (-d₀ - -d₁ - s₁ * (q - p) = -(d₀ - d₁ + s₁ * (q - p))) ∧
    (y₀ - y₁ - -d₁ * (q - p) - (1 / 2) * s₁ * (q - p) ^ 2 =
      y₀ - y₁ + d₁ * (q - p) - (1 / 2) * s₁ * (q - p) ^ 2) ∧
    (-d₁ + s₁ * (-x - -q) = -(d₁ + s₁ * (x - q))) := by
  refine ⟨by ring, ?_, by ring, by ring, by ring⟩
  rw [show -x - -q = q - x by ring, show -p - -q = q - p by ring]

/-- Second-derivative Taylor remainder bound for `Real.hermiteQuintic` near the right endpoint `q`
on `Set.Icc p q` when `p < q`. -/
theorem abs_deriv2_hermiteQuintic_sub_right_le {p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ}
    (hpq : p < q) (hx : x ∈ Set.Icc p q) :
    |deriv^[2] (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) x - s₁| ≤
      120 * ((q - x) / (q - p)) *
        (|y₀ - y₁ + d₁ * (q - p) - (1 / 2) * s₁ * (q - p) ^ 2| / (q - p) ^ 2 +
          |d₀ - d₁ + s₁ * (q - p)| / (q - p) + |s₀ - s₁|) := by
  have h := abs_deriv2_hermiteQuintic_sub_left_le (neg_lt_neg hpq)
    ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ (y₀ := y₁) (d₀ := -d₁) (s₀ := s₁)
    (y₁ := y₀) (d₁ := -d₀) (s₁ := s₀) (x := -x)
  obtain ⟨e1, e2, e3, e4, _⟩ := hermite_right_arg_eqs p q x y₀ y₁ d₀ d₁ s₁
  rwa [deriv2_hermiteQuintic_reflect hpq.ne, e2, e1, e3, e4, abs_neg] at h

/-- Value Taylor remainder bound for `Real.hermiteQuintic` near the right endpoint `q` on
`Set.Icc p q` when `p < q`. -/
theorem abs_hermiteQuintic_sub_right_le {p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ}
    (hpq : p < q) (hx : x ∈ Set.Icc p q) :
    |hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁ x -
        (y₁ + d₁ * (x - q) + (1 / 2) * s₁ * (x - q) ^ 2)| ≤
      31 * ((q - x) / (q - p)) ^ 3 *
        (|y₀ - y₁ + d₁ * (q - p) - (1 / 2) * s₁ * (q - p) ^ 2| +
          (q - p) * |d₀ - d₁ + s₁ * (q - p)| + (q - p) ^ 2 * |s₀ - s₁|) := by
  have h := abs_hermiteQuintic_sub_left_le (neg_lt_neg hpq)
    ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ (y₀ := y₁) (d₀ := -d₁) (s₀ := s₁)
    (y₁ := y₀) (d₁ := -d₀) (s₁ := s₀) (x := -x)
  obtain ⟨e1, e2, e3, e4, _⟩ := hermite_right_arg_eqs p q x y₀ y₁ d₀ d₁ s₁
  have h0_lhs : y₁ + -d₁ * (-x - -q) + (1 / 2) * s₁ * (-x - -q) ^ 2 =
      y₁ + d₁ * (x - q) + (1 / 2) * s₁ * (x - q) ^ 2 := by ring
  rwa [hermiteQuintic_reflect hpq.ne, h0_lhs, e2, e1, e3, e4, abs_neg] at h

/-- First-derivative Taylor remainder bound for `Real.hermiteQuintic` near the right endpoint `q` on
`Set.Icc p q` when `p < q`. -/
theorem abs_deriv_hermiteQuintic_sub_right_le {p q y₀ d₀ s₀ y₁ d₁ s₁ x : ℝ}
    (hpq : p < q) (hx : x ∈ Set.Icc p q) :
    |deriv (hermiteQuintic p q y₀ d₀ s₀ y₁ d₁ s₁) x - (d₁ + s₁ * (x - q))| ≤
      55 * (((q - x) / (q - p)) ^ 2 / (q - p)) *
        (|y₀ - y₁ + d₁ * (q - p) - (1 / 2) * s₁ * (q - p) ^ 2| +
          (q - p) * |d₀ - d₁ + s₁ * (q - p)| + (q - p) ^ 2 * |s₀ - s₁|) := by
  have h := abs_deriv_hermiteQuintic_sub_left_le (neg_lt_neg hpq)
    ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ (y₀ := y₁) (d₀ := -d₁) (s₀ := s₁)
    (y₁ := y₀) (d₁ := -d₀) (s₁ := s₀) (x := -x)
  obtain ⟨e1, e2, e3, e4, e5⟩ := hermite_right_arg_eqs p q x y₀ y₁ d₀ d₁ s₁
  have hsub_neg : ∀ a b : ℝ, |-a - -b| = |a - b| := fun a b ↦ by
    rw [show -a - -b = -(a - b) by ring, abs_neg]
  rwa [deriv_hermiteQuintic_reflect hpq.ne, e5, hsub_neg, e2, e1, e3, e4, abs_neg] at h

end HermiteQuintic

/-! ### 2. $C^2$ Interval Gluing and Disjoint Series Gluing -/

section Gluing

/-- Patch `f : ℝ → ℝ` on `Set.Icc p q` with `g : ℝ → ℝ`. -/
noncomputable def patchIcc (p q : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc p q then g x else f x

/-- Definitional unfolding of `Real.patchIcc`. -/
theorem patchIcc_def (p q : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    patchIcc p q f g x = if x ∈ Set.Icc p q then g x else f x :=
  rfl

/-- Evaluation of `Real.patchIcc` on `Set.Icc p q`. -/
@[simp, grind =]
theorem patchIcc_of_mem {p q : ℝ} {f g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc p q) :
    patchIcc p q f g x = g x := by
  rw [patchIcc_def]
  split_ifs
  rfl

/-- Evaluation of `Real.patchIcc` outside `Set.Icc p q`. -/
@[simp, grind =]
theorem patchIcc_of_notMem {p q : ℝ} {f g : ℝ → ℝ} {x : ℝ} (hx : x ∉ Set.Icc p q) :
    patchIcc p q f g x = f x := by
  rw [patchIcc_def]
  split_ifs
  rfl

/-- Evaluation of `Real.patchIcc` at the left endpoint `p` when `p ≤ q`. -/
theorem patchIcc_left {p q : ℝ} (hpq : p ≤ q) (f g : ℝ → ℝ) :
    patchIcc p q f g p = g p :=
  patchIcc_of_mem ⟨le_rfl, hpq⟩

/-- Evaluation of `Real.patchIcc` at the right endpoint `q` when `p ≤ q`. -/
theorem patchIcc_right {p q : ℝ} (hpq : p ≤ q) (f g : ℝ → ℝ) :
    patchIcc p q f g q = g q :=
  patchIcc_of_mem ⟨hpq, le_rfl⟩

private lemma hasDerivWithinAt_patchIcc {p q : ℝ} {U : Set ℝ} {φ₀ φ₁ ψ₀ ψ₁ : ℝ → ℝ}
    (hφ : ∀ x ∈ U, HasDerivWithinAt φ₀ (φ₁ x) U x)
    (hψ : ∀ x ∈ Set.Icc p q, HasDerivWithinAt ψ₀ (ψ₁ x) (Set.Icc p q) x)
    (h0p : ψ₀ p = φ₀ p) (h1p : ψ₁ p = φ₁ p) (h0q : ψ₀ q = φ₀ q) (h1q : ψ₁ q = φ₁ q) :
    ∀ x ∈ U, HasDerivWithinAt (patchIcc p q φ₀ ψ₀) (patchIcc p q φ₁ ψ₁ x) U x := by
  have hend : ∀ z ∈ Set.Icc p q, z ∈ U → ψ₀ z = φ₀ z → ψ₁ z = φ₁ z →
      HasDerivWithinAt (patchIcc p q φ₀ ψ₀) (ψ₁ z) U z := by
    intro z hz hzU h0z h1z
    rw [← Set.inter_union_sdiff U (Set.Icc p q)]
    refine HasDerivWithinAt.union (((hψ z hz).mono Set.inter_subset_right).congr
      (fun y hy ↦ patchIcc_of_mem hy.2) (patchIcc_of_mem hz)) ?_
    rw [h1z]
    exact ((hφ z hzU).mono Set.sdiff_subset).congr (fun y hy ↦ patchIcc_of_notMem hy.2)
      (by rw [patchIcc_of_mem hz, h0z])
  intro x hxU
  by_cases hxIcc : x ∈ Set.Icc p q
  · rw [patchIcc_of_mem hxIcc]
    rcases hxIcc.1.eq_or_lt with rfl | hpx
    · exact hend p hxIcc hxU h0p h1p
    · rcases hxIcc.2.eq_or_lt with hxq_eq | hxq
      · subst hxq_eq
        exact hend x hxIcc hxU h0q h1q
      · exact (((((hψ x hxIcc).mono Set.Ioo_subset_Icc_self).congr
          (fun y hy ↦ patchIcc_of_mem ⟨hy.1.le, hy.2.le⟩) (patchIcc_of_mem hxIcc)).hasDerivAt
          (isOpen_Ioo.mem_nhds ⟨hpx, hxq⟩))).hasDerivWithinAt
  · rw [patchIcc_of_notMem hxIcc]
    exact (((hφ x hxU).mono Set.inter_subset_left).congr
      (fun y hy ↦ patchIcc_of_notMem hy.2) (patchIcc_of_notMem hxIcc)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin U (isClosed_Icc.isOpen_compl.mem_nhds hxIcc))

private lemma continuousOn_patchIcc {p q : ℝ} {U : Set ℝ} {φ₂ ψ₂ : ℝ → ℝ}
    (hφ : ContinuousOn φ₂ U) (hψ : ContinuousOn ψ₂ (Set.Icc p q))
    (h0p : ψ₂ p = φ₂ p) (h0q : ψ₂ q = φ₂ q) :
    ContinuousOn (patchIcc p q φ₂ ψ₂) U := by
  have hend : ∀ z ∈ Set.Icc p q, z ∈ U → ψ₂ z = φ₂ z →
      ContinuousWithinAt (patchIcc p q φ₂ ψ₂) U z := by
    intro z hz hzU h0z
    rw [← Set.inter_union_sdiff U (Set.Icc p q)]
    exact ContinuousWithinAt.union
      ((hψ z hz).mono Set.inter_subset_right |>.congr
        (fun y hy ↦ patchIcc_of_mem hy.2) (patchIcc_of_mem hz))
      ((hφ z hzU).mono Set.sdiff_subset |>.congr
        (fun y hy ↦ patchIcc_of_notMem hy.2) (by rw [patchIcc_of_mem hz, h0z]))
  intro x hxU
  by_cases hxIcc : x ∈ Set.Icc p q
  · rcases hxIcc.1.eq_or_lt with rfl | hpx
    · exact hend p hxIcc hxU h0p
    · rcases hxIcc.2.eq_or_lt with hxq_eq | hxq
      · subst hxq_eq
        exact hend x hxIcc hxU h0q
      · exact (((hψ x hxIcc).mono Set.Ioo_subset_Icc_self |>.congr
          (fun y hy ↦ patchIcc_of_mem ⟨hy.1.le, hy.2.le⟩) (patchIcc_of_mem hxIcc)).continuousAt
          (isOpen_Ioo.mem_nhds ⟨hpx, hxq⟩)).continuousWithinAt
  · exact ((hφ x hxU).mono Set.inter_subset_left |>.congr
      (fun y hy ↦ patchIcc_of_notMem hy.2) (patchIcc_of_notMem hxIcc)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin U (isClosed_Icc.isOpen_compl.mem_nhds hxIcc))

private lemma contDiffOn_patchIcc_of_uniqueDiffOn {p q : ℝ} (hpq : p < q) {U : Set ℝ}
    (hU : UniqueDiffOn ℝ U) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g (Set.Icc p q))
    (h0p : g p = f p)
    (h1p : derivWithin g (Set.Icc p q) p = derivWithin f U p)
    (h2p : derivWithin (derivWithin g (Set.Icc p q)) (Set.Icc p q) p =
      derivWithin (derivWithin f U) U p)
    (h0q : g q = f q)
    (h1q : derivWithin g (Set.Icc p q) q = derivWithin f U q)
    (h2q : derivWithin (derivWithin g (Set.Icc p q)) (Set.Icc p q) q =
      derivWithin (derivWithin f U) U q) :
    ContDiffOn ℝ 2 (patchIcc p q f g) U := by
  have hIcc : UniqueDiffOn ℝ (Set.Icc p q) := uniqueDiffOn_Icc hpq
  set f₁ := derivWithin f U
  set f₂ := derivWithin f₁ U
  set g₁ := derivWithin g (Set.Icc p q)
  set g₂ := derivWithin g₁ (Set.Icc p q)
  have hf_diff : DifferentiableOn ℝ f U := hf.differentiableOn (by norm_num)
  have hf₁_cd : ContDiffOn ℝ 1 f₁ U := hf.derivWithin hU (by norm_num)
  have hf₁_diff : DifferentiableOn ℝ f₁ U := hf₁_cd.differentiableOn (by norm_num)
  have hf₂_cont : ContinuousOn f₂ U := hf₁_cd.continuousOn_derivWithin hU (by norm_num)
  have hg_diff : DifferentiableOn ℝ g (Set.Icc p q) := hg.differentiableOn (by norm_num)
  have hg₁_cd : ContDiffOn ℝ 1 g₁ (Set.Icc p q) := hg.derivWithin hIcc (by norm_num)
  have hg₁_diff : DifferentiableOn ℝ g₁ (Set.Icc p q) := hg₁_cd.differentiableOn (by norm_num)
  have hg₂_cont : ContinuousOn g₂ (Set.Icc p q) :=
    hg₁_cd.continuousOn_derivWithin hIcc (by norm_num)
  have hd1 : ∀ x ∈ U, HasDerivWithinAt (patchIcc p q f g) (patchIcc p q f₁ g₁ x) U x :=
    hasDerivWithinAt_patchIcc
      (fun x hx ↦ (hf_diff x hx).hasDerivWithinAt)
      (fun x hx ↦ (hg_diff x hx).hasDerivWithinAt)
      h0p h1p h0q h1q
  have hdiff1 : DifferentiableOn ℝ (patchIcc p q f g) U :=
    fun x hx ↦ (hd1 x hx).differentiableWithinAt
  have heq1 : Set.EqOn (derivWithin (patchIcc p q f g) U) (patchIcc p q f₁ g₁) U :=
    fun x hx ↦ (hd1 x hx).derivWithin (hU x hx)
  have hd2_aux : ∀ x ∈ U, HasDerivWithinAt (patchIcc p q f₁ g₁) (patchIcc p q f₂ g₂ x) U x :=
    hasDerivWithinAt_patchIcc
      (fun x hx ↦ (hf₁_diff x hx).hasDerivWithinAt)
      (fun x hx ↦ (hg₁_diff x hx).hasDerivWithinAt)
      h1p h2p h1q h2q
  have hd2 : ∀ x ∈ U,
      HasDerivWithinAt (derivWithin (patchIcc p q f g) U) (patchIcc p q f₂ g₂ x) U x :=
    fun x hx ↦ (hd2_aux x hx).congr (fun y hy ↦ heq1 hy) (heq1 hx)
  have hdiff2 : DifferentiableOn ℝ (derivWithin (patchIcc p q f g) U) U :=
    fun x hx ↦ (hd2 x hx).differentiableWithinAt
  have heq2 :
      Set.EqOn (derivWithin (derivWithin (patchIcc p q f g) U) U) (patchIcc p q f₂ g₂) U :=
    fun x hx ↦ (hd2 x hx).derivWithin (hU x hx)
  have hcont2 : ContinuousOn (derivWithin (derivWithin (patchIcc p q f g) U) U) U :=
    (continuousOn_patchIcc hf₂_cont hg₂_cont h2p h2q).congr heq2
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hU]
  refine ⟨hdiff1, by simp, ?_⟩
  rw [contDiffOn_one_iff_derivWithin hU]
  exact ⟨hdiff2, hcont2⟩

/-- Global $C^2$ gluing of `f` with `g` on `Set.Icc p q` (`p < q`) when `0`th, `1`st, and `2`nd
derivatives match at `p` and `q`. -/
theorem contDiff_two_patchIcc {p q : ℝ} (hpq : p < q) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiffOn ℝ 2 g (Set.Icc p q))
    (h0p : g p = f p)
    (h1p : derivWithin g (Set.Icc p q) p = deriv f p)
    (h2p : derivWithin (derivWithin g (Set.Icc p q)) (Set.Icc p q) p = deriv^[2] f p)
    (h0q : g q = f q)
    (h1q : derivWithin g (Set.Icc p q) q = deriv f q)
    (h2q : derivWithin (derivWithin g (Set.Icc p q)) (Set.Icc p q) q = deriv^[2] f q) :
    ContDiff ℝ 2 (patchIcc p q f g) := by
  rw [← contDiffOn_univ]
  refine contDiffOn_patchIcc_of_uniqueDiffOn hpq uniqueDiffOn_univ
    hf.contDiffOn hg h0p ?_ ?_ h0q ?_ ?_
  · simpa [derivWithin_univ] using h1p
  · simpa [derivWithin_univ] using h2p
  · simpa [derivWithin_univ] using h1q
  · simpa [derivWithin_univ] using h2q

/-- Global $C^2$ gluing of two globally $C^2$ functions `f` and `g` across `Set.Icc p q` (`p < q`)
when `0`th, `1`st, and `2`nd derivatives match at `p` and `q`. -/
theorem contDiff_two_patchIcc_of_contDiff {p q : ℝ} (hpq : p < q) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (h0p : g p = f p) (h1p : deriv g p = deriv f p) (h2p : deriv^[2] g p = deriv^[2] f p)
    (h0q : g q = f q) (h1q : deriv g q = deriv f q) (h2q : deriv^[2] g q = deriv^[2] f q) :
    ContDiff ℝ 2 (patchIcc p q f g) := by
  have hIcc : UniqueDiffOn ℝ (Set.Icc p q) := uniqueDiffOn_Icc hpq
  have hg1_eq : ∀ x ∈ Set.Icc p q, derivWithin g (Set.Icc p q) x = deriv g x := fun x hx ↦
    ((hg.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt).derivWithin (hIcc x hx)
  have hg2_eq : ∀ x ∈ Set.Icc p q,
      derivWithin (derivWithin g (Set.Icc p q)) (Set.Icc p q) x = deriv^[2] g x := fun x hx ↦
    (((hg.differentiable_deriv_two x).hasDerivAt.hasDerivWithinAt.congr hg1_eq
      (hg1_eq x hx))).derivWithin (hIcc x hx)
  refine contDiff_two_patchIcc hpq hf hg.contDiffOn h0p ?_ ?_ h0q ?_ ?_
  · rw [hg1_eq p ⟨le_rfl, hpq.le⟩, h1p]
  · rw [hg2_eq p ⟨le_rfl, hpq.le⟩, h2p]
  · rw [hg1_eq q ⟨hpq.le, le_rfl⟩, h1q]
  · rw [hg2_eq q ⟨hpq.le, le_rfl⟩, h2q]

/-- Relative $C^2$ gluing of `f` on `Set.Icc α δ` with `g` on `Set.Icc p q` (`α ≤ p < q ≤ δ`)
when `0`th, `1`st, and `2`nd derivatives match within their domains at `p` and `q`. -/
theorem contDiffOn_Icc_patchIcc {α p q δ : ℝ} (hap : α ≤ p) (hpq : p < q) (hqd : q ≤ δ)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc α δ))
    (hg : ContDiffOn ℝ 2 g (Set.Icc p q))
    (h0p : g p = f p)
    (h1p : derivWithin g (Set.Icc p q) p = derivWithin f (Set.Icc α δ) p)
    (h2p : derivWithin (derivWithin g (Set.Icc p q)) (Set.Icc p q) p =
      derivWithin (derivWithin f (Set.Icc α δ)) (Set.Icc α δ) p)
    (h0q : g q = f q)
    (h1q : derivWithin g (Set.Icc p q) q = derivWithin f (Set.Icc α δ) q)
    (h2q : derivWithin (derivWithin g (Set.Icc p q)) (Set.Icc p q) q =
      derivWithin (derivWithin f (Set.Icc α δ)) (Set.Icc α δ) q) :
    ContDiffOn ℝ 2 (patchIcc p q f g) (Set.Icc α δ) :=
  contDiffOn_patchIcc_of_uniqueDiffOn hpq
    (uniqueDiffOn_Icc ((hap.trans_lt hpq).trans_le hqd))
    hf hg h0p h1p h2p h0q h1q h2q

private lemma deriv_eq_zero_of_eq_zero_outside_Icc {a b : ℝ} {w : ℝ → ℝ}
    (hw : ∀ x ∉ Set.Icc a b, w x = 0) {x : ℝ} (hx : x ∉ Set.Icc a b) :
    deriv w x = 0 ∧ deriv^[2] w x = 0 := by
  have hev1 : deriv w =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(Filter.eventuallyEq_of_mem
      (isClosed_Icc.isOpen_compl.mem_nhds hx) hw).deriv] with y hy
    simpa using hy
  have hev2 : deriv^[2] w =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hev1.deriv] with y hy
    simpa using hy
  exact ⟨hev1.eq_of_nhds, hev2.eq_of_nhds⟩

private lemma norm_le_sSup_Icc {a b : ℝ} (_hab : a < b) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hsupp : ∀ x ∉ Set.Icc a b, w x = 0) (x : ℝ) :
    let M := sSup ((fun z ↦ |w z| + |deriv w z| + |deriv^[2] w z|) '' Set.Icc a b)
    |w x| ≤ M ∧ |deriv w x| ≤ M ∧ |deriv^[2] w x| ≤ M := by
  intro M
  have hc0 := hw.continuous
  have hc1 := hw.continuous_deriv (by norm_num)
  have hc2 :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) w from hw)).2.2).continuous_deriv
      (by simp)
  have hbdd : BddAbove ((fun z ↦ |w z| + |deriv w z| + |deriv^[2] w z|) '' Set.Icc a b) :=
    (isCompact_Icc.image (by fun_prop)).bddAbove
  have hM0 : 0 ≤ M := Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; positivity)
  by_cases hx : x ∈ Set.Icc a b
  · have hle : |w x| + |deriv w x| + |deriv^[2] w x| ≤ M := le_csSup hbdd ⟨x, hx, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_nonneg (w x), abs_nonneg (deriv w x),
      abs_nonneg (deriv^[2] w x)]
  · obtain ⟨h1, h2⟩ := deriv_eq_zero_of_eq_zero_outside_Icc hsupp hx
    rw [hsupp x hx, h1, h2, abs_zero]
    exact ⟨hM0, hM0, hM0⟩

private lemma tendstoUniformly_finset_sum_disjoint_Icc {ι : Type*} {a b : ι → ℝ}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))))
    {w : ι → ℝ → ℝ} {M : ι → ℝ}
    (hM_bound : ∀ i x, |w i x| ≤ M i)
    (hsupp : ∀ i, ∀ x ∉ Set.Icc (a i) (b i), w i x = 0)
    (hlim : Filter.Tendsto M Filter.cofinite (nhds 0)) :
    TendstoUniformly (fun (s : Finset ι) (x : ℝ) ↦ ∑ i ∈ s, w i x)
      (fun x ↦ ∑' i, w i x) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hfin : ({i : ι | ¬ M i < ε}).Finite := hlim (Iio_mem_nhds hε)
  rw [eventually_atTop]
  refine ⟨hfin.toFinset, fun s hs x ↦ ?_⟩
  by_cases hex : ∃ i₀ : ι, x ∈ Set.Icc (a i₀) (b i₀)
  · obtain ⟨i₀, hi₀⟩ := hex
    have huniq : ∀ j ≠ i₀, w j x = 0 := fun j hj ↦
      hsupp j x (Set.disjoint_right.mp (hdisj hj) hi₀)
    have htsum : ∑' i, w i x = w i₀ x := tsum_eq_single i₀ huniq
    rw [htsum, Real.dist_eq]
    by_cases hi₀s : i₀ ∈ s
    · rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ huniq j hj) (fun h ↦ False.elim (h hi₀s)),
        sub_self, abs_zero]
      exact hε
    · have hsum0 : ∑ i ∈ s, w i x = 0 :=
        Finset.sum_eq_zero fun j hj ↦ huniq j (fun h ↦ hi₀s (h ▸ hj))
      rw [hsum0, sub_zero]
      have hi₀_not_fin : i₀ ∉ hfin.toFinset := fun h ↦ hi₀s (hs h)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hi₀_not_fin
      exact (hM_bound i₀ x).trans_lt hi₀_not_fin
  · push Not at hex
    have hall0 : ∀ i, w i x = 0 := fun i ↦ hsupp i x (hex i)
    simp [hall0, hε]

private lemma tsum_disjoint_Icc_hasDerivAt {ι : Type*}
    {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))))
    {v : ι → ℝ → ℝ} (hv : ∀ i, ContDiff ℝ 2 (v i))
    (hsupp : ∀ i, ∀ x ∉ Set.Icc (a i) (b i), v i x = 0)
    (hlim : Filter.Tendsto (fun i ↦ sSup ((fun x ↦
      |v i x| + |deriv (v i) x| + |deriv^[2] (v i) x|) '' Set.Icc (a i) (b i)))
      Filter.cofinite (nhds 0)) :
    (∀ x, HasDerivAt (fun z ↦ ∑' i, v i z) (∑' i, deriv (v i) x) x) ∧
    (∀ x, HasDerivAt (fun z ↦ ∑' i, deriv (v i) z) (∑' i, deriv^[2] (v i) x) x) ∧
    Continuous (fun z ↦ ∑' i, deriv^[2] (v i) z) := by
  classical
  let M : ι → ℝ := fun i ↦
    sSup ((fun x ↦ |v i x| + |deriv (v i) x| + |deriv^[2] (v i) x|) '' Set.Icc (a i) (b i))
  have hM0 : ∀ i x, |v i x| ≤ M i := fun i x ↦ (norm_le_sSup_Icc (hab i) (hv i) (hsupp i) x).1
  have hM1 : ∀ i x, |deriv (v i) x| ≤ M i :=
    fun i x ↦ (norm_le_sSup_Icc (hab i) (hv i) (hsupp i) x).2.1
  have hM2 : ∀ i x, |deriv^[2] (v i) x| ≤ M i :=
    fun i x ↦ (norm_le_sSup_Icc (hab i) (hv i) (hsupp i) x).2.2
  have hsupp1 : ∀ i, ∀ x ∉ Set.Icc (a i) (b i), deriv (v i) x = 0 :=
    fun i x hx ↦ (deriv_eq_zero_of_eq_zero_outside_Icc (hsupp i) hx).1
  have hsupp2 : ∀ i, ∀ x ∉ Set.Icc (a i) (b i), deriv^[2] (v i) x = 0 :=
    fun i x hx ↦ (deriv_eq_zero_of_eq_zero_outside_Icc (hsupp i) hx).2
  have hU0 := tendstoUniformly_finset_sum_disjoint_Icc hdisj hM0 hsupp hlim
  have hU1 := tendstoUniformly_finset_sum_disjoint_Icc hdisj hM1 hsupp1 hlim
  have hU2 := tendstoUniformly_finset_sum_disjoint_Icc hdisj hM2 hsupp2 hlim
  have hv_diff : ∀ i, Differentiable ℝ (v i) := fun i ↦ (hv i).differentiable (by norm_num)
  have hv1_diff : ∀ i, Differentiable ℝ (deriv (v i)) :=
    fun i ↦ (hv i).differentiable_deriv_two
  have hv2_cont : ∀ i, Continuous (deriv^[2] (v i)) := fun i ↦
    ((contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((1 : ℕ∞ω) + 1) (v i) from hv i)).2.2).continuous_deriv (by simp)
  have hsum_cont : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, deriv^[2] (v i) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hv2_cont i).add ih
  refine ⟨fun x ↦ hasDerivAt_of_tendstoUniformly hU1
      (Eventually.of_forall fun s y ↦ HasDerivAt.fun_sum fun i _ ↦ (hv_diff i y).hasDerivAt)
      (fun y ↦ hU0.tendsto_at y) x,
    fun x ↦ hasDerivAt_of_tendstoUniformly hU2
      (Eventually.of_forall fun s y ↦ HasDerivAt.fun_sum fun i _ ↦ (hv1_diff i y).hasDerivAt)
      (fun y ↦ hU1.tendsto_at y) x,
    hU2.continuous (Filter.Eventually.of_forall hsum_cont).frequently⟩

/-- Disjoint-interval $C^2$ series gluing: if `v i` are $C^2$ functions supported on pairwise
disjoint compact intervals `Set.Icc (a i) (b i)` whose $C^2$ sup-norms tend to `0` along
`Filter.cofinite`, then `x ↦ ∑' i, v i x` is `ContDiff ℝ 2`. -/
theorem contDiff_two_tsum_disjoint_Icc {ι : Type*}
    {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))))
    {v : ι → ℝ → ℝ} (hv : ∀ i, ContDiff ℝ 2 (v i))
    (hsupp : ∀ i, ∀ x ∉ Set.Icc (a i) (b i), v i x = 0)
    (hlim : Filter.Tendsto (fun i ↦ sSup ((fun x ↦
      |v i x| + |deriv (v i) x| + |deriv^[2] (v i) x|) '' Set.Icc (a i) (b i)))
      Filter.cofinite (nhds 0)) :
    ContDiff ℝ 2 (fun x ↦ ∑' i, v i x) := by
  obtain ⟨hd1, hd2, hc2⟩ := tsum_disjoint_Icc_hasDerivAt hab hdisj hv hsupp hlim
  have h1 : deriv (fun x ↦ ∑' i, v i x) = fun x ↦ ∑' i, deriv (v i) x :=
    funext fun x ↦ (hd1 x).deriv
  have h2 : deriv (deriv (fun x ↦ ∑' i, v i x)) = fun x ↦ ∑' i, deriv^[2] (v i) x := by
    rw [h1]
    exact funext fun x ↦ (hd2 x).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd1 x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  exact ⟨by rw [h1]; exact fun x ↦ (hd2 x).differentiableAt, h2 ▸ hc2⟩

/-- Termwise first derivative for `Real.contDiff_two_tsum_disjoint_Icc`. -/
theorem deriv_tsum_disjoint_Icc {ι : Type*}
    {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))))
    {v : ι → ℝ → ℝ} (hv : ∀ i, ContDiff ℝ 2 (v i))
    (hsupp : ∀ i, ∀ x ∉ Set.Icc (a i) (b i), v i x = 0)
    (hlim : Filter.Tendsto (fun i ↦ sSup ((fun x ↦
      |v i x| + |deriv (v i) x| + |deriv^[2] (v i) x|) '' Set.Icc (a i) (b i)))
      Filter.cofinite (nhds 0)) (x : ℝ) :
    deriv (fun z ↦ ∑' i, v i z) x = ∑' i, deriv (v i) x :=
  ((tsum_disjoint_Icc_hasDerivAt hab hdisj hv hsupp hlim).1 x).deriv

/-- Termwise second derivative for `Real.contDiff_two_tsum_disjoint_Icc`. -/
theorem deriv2_tsum_disjoint_Icc {ι : Type*}
    {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))))
    {v : ι → ℝ → ℝ} (hv : ∀ i, ContDiff ℝ 2 (v i))
    (hsupp : ∀ i, ∀ x ∉ Set.Icc (a i) (b i), v i x = 0)
    (hlim : Filter.Tendsto (fun i ↦ sSup ((fun x ↦
      |v i x| + |deriv (v i) x| + |deriv^[2] (v i) x|) '' Set.Icc (a i) (b i)))
      Filter.cofinite (nhds 0)) (x : ℝ) :
    deriv^[2] (fun z ↦ ∑' i, v i z) x = ∑' i, deriv^[2] (v i) x := by
  obtain ⟨hd1, hd2, _⟩ := tsum_disjoint_Icc_hasDerivAt hab hdisj hv hsupp hlim
  have h1 : deriv (fun z ↦ ∑' i, v i z) = fun z ↦ ∑' i, deriv (v i) z :=
    funext fun z ↦ (hd1 z).deriv
  change deriv (deriv (fun z ↦ ∑' i, v i z)) x = ∑' i, deriv^[2] (v i) x
  rw [h1]
  exact (hd2 x).deriv

end Gluing

/-! ### 3. One-Dimensional $C^2$ Whitney Extension Theorem -/

section WhitneyExtension

private lemma taylor_shift_bounds {F₀ F₁ F₂ : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {x₀ z x : ℝ} (hxz : |z - x₀| ≤ |x - x₀|)
    (h2 : |F₂ z - F₂ x₀| ≤ ε)
    (h1 : |F₁ z - F₁ x₀ - F₂ x₀ * (z - x₀)| ≤ ε * |z - x₀|)
    (h0 : |F₀ z - F₀ x₀ - F₁ x₀ * (z - x₀) - (1 / 2) * F₂ x₀ * (z - x₀) ^ 2| ≤
      ε * |z - x₀| ^ 2) :
    |(F₀ z + F₁ z * (x - z) + (1 / 2) * F₂ z * (x - z) ^ 2) -
        (F₀ x₀ + F₁ x₀ * (x - x₀) + (1 / 2) * F₂ x₀ * (x - x₀) ^ 2)| ≤ 5 * ε * |x - x₀| ^ 2 ∧
    |(F₁ z + F₂ z * (x - z)) - (F₁ x₀ + F₂ x₀ * (x - x₀))| ≤ 3 * ε * |x - x₀| ∧
    |F₂ z - F₂ x₀| ≤ ε := by
  have hzx : |x - z| ≤ 2 * |x - x₀| := by
    calc |x - z| = |(x - x₀) - (z - x₀)| := by ring_nf
      _ ≤ |x - x₀| + |z - x₀| := abs_sub _ _
      _ ≤ 2 * |x - x₀| := by linarith
  have hzx2 : |x - z| ^ 2 ≤ 4 * |x - x₀| ^ 2 := by
    have hpow : |x - z| ^ 2 ≤ (2 * |x - x₀|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hzx 2
    linarith
  have hzx0 : |z - x₀| ^ 2 ≤ |x - x₀| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxz 2
  have hid0 : (F₀ z + F₁ z * (x - z) + (1 / 2) * F₂ z * (x - z) ^ 2) -
      (F₀ x₀ + F₁ x₀ * (x - x₀) + (1 / 2) * F₂ x₀ * (x - x₀) ^ 2) =
      (F₀ z - F₀ x₀ - F₁ x₀ * (z - x₀) - (1 / 2) * F₂ x₀ * (z - x₀) ^ 2) +
        (F₁ z - F₁ x₀ - F₂ x₀ * (z - x₀)) * (x - z) +
        (1 / 2) * (F₂ z - F₂ x₀) * (x - z) ^ 2 := by ring
  have hid1 : (F₁ z + F₂ z * (x - z)) - (F₁ x₀ + F₂ x₀ * (x - x₀)) =
      (F₁ z - F₁ x₀ - F₂ x₀ * (z - x₀)) + (F₂ z - F₂ x₀) * (x - z) := by ring
  refine ⟨?_, ?_, h2⟩
  · rw [hid0]
    have ha : |F₀ z - F₀ x₀ - F₁ x₀ * (z - x₀) - (1 / 2) * F₂ x₀ * (z - x₀) ^ 2| ≤
        ε * |x - x₀| ^ 2 := h0.trans (mul_le_mul_of_nonneg_left hzx0 hε)
    have hb : |(F₁ z - F₁ x₀ - F₂ x₀ * (z - x₀)) * (x - z)| ≤ 2 * ε * |x - x₀| ^ 2 := by
      rw [abs_mul]
      calc |F₁ z - F₁ x₀ - F₂ x₀ * (z - x₀)| * |x - z|
          ≤ (ε * |z - x₀|) * (2 * |x - x₀|) :=
            mul_le_mul h1 hzx (abs_nonneg _) (mul_nonneg hε (abs_nonneg _))
        _ ≤ (ε * |x - x₀|) * (2 * |x - x₀|) := by gcongr
        _ = 2 * ε * |x - x₀| ^ 2 := by ring
    have hc : |(1 / 2) * (F₂ z - F₂ x₀) * (x - z) ^ 2| ≤ 2 * ε * |x - x₀| ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
      calc (1 / 2) * |F₂ z - F₂ x₀| * |x - z| ^ 2
          ≤ (1 / 2) * ε * (4 * |x - x₀| ^ 2) := by gcongr
        _ = 2 * ε * |x - x₀| ^ 2 := by ring
    exact (abs_add3 _ _ _).trans (by linarith)
  · rw [hid1]
    have ha : |F₁ z - F₁ x₀ - F₂ x₀ * (z - x₀)| ≤ ε * |x - x₀| :=
      h1.trans (mul_le_mul_of_nonneg_left hxz hε)
    have hb : |(F₂ z - F₂ x₀) * (x - z)| ≤ 2 * ε * |x - x₀| := by
      rw [abs_mul]
      calc |F₂ z - F₂ x₀| * |x - z| ≤ ε * (2 * |x - x₀|) :=
            mul_le_mul h2 hzx (abs_nonneg _) hε
        _ = 2 * ε * |x - x₀| := by ring
    exact (abs_add_le _ _).trans (by linarith)

private lemma continuousOn_whitney_jet {E : Set ℝ} (F₀ F₁ F₂ : ℝ → ℝ)
    (hW : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, ∀ y ∈ E, |y - x| < δ →
      |F₂ y - F₂ x| ≤ ε ∧
      |F₁ y - F₁ x - F₂ x * (y - x)| ≤ ε * |y - x| ∧
      |F₀ y - F₀ x - F₁ x * (y - x) - (1 / 2) * F₂ x * (y - x) ^ 2| ≤ ε * |y - x| ^ 2) :
    ContinuousOn F₀ E ∧ ContinuousOn F₁ E ∧ ContinuousOn F₂ E := by
  obtain ⟨δ₁, hδ₁, hW₁⟩ := hW 1 zero_lt_one
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.continuousOn_iff]
    intro x hx ε hε
    let D₀ := |F₁ x| + (1 / 2) * |F₂ x| + 2
    refine ⟨min δ₁ (min 1 (ε / D₀)), lt_min hδ₁ (lt_min zero_lt_one (div_pos hε (by positivity))),
      fun y hy hyx ↦ ?_⟩
    rw [Real.dist_eq] at hyx ⊢
    have h1 := (hW₁ x hx y hy (lt_of_lt_of_le hyx (min_le_left _ _))).2.2
    have hyx1 : |y - x| ≤ 1 := (lt_of_lt_of_le hyx ((min_le_right _ _).trans (min_le_left _ _))).le
    have hyx2 : |y - x| ^ 2 ≤ |y - x| := by
      rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) hyx1
    rw [show F₀ y - F₀ x = (F₀ y - F₀ x - F₁ x * (y - x) - (1 / 2) * F₂ x * (y - x) ^ 2) +
        F₁ x * (y - x) + (1 / 2) * F₂ x * |y - x| ^ 2 by rw [sq_abs]; ring]
    have hm1 : |F₁ x * (y - x)| = |F₁ x| * |y - x| := abs_mul _ _
    have hm2 : |(1 / 2) * F₂ x * |y - x| ^ 2| = (1 / 2) * |F₂ x| * |y - x| ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg |y - x|)]
    have hm3 := mul_le_mul_of_nonneg_left hyx2 (by positivity : 0 ≤ (1 / 2) * |F₂ x|)
    have htri : |(F₀ y - F₀ x - F₁ x * (y - x) - (1 / 2) * F₂ x * (y - x) ^ 2) +
        F₁ x * (y - x) + (1 / 2) * F₂ x * |y - x| ^ 2| ≤
        (|F₁ x| + (1 / 2) * |F₂ x| + 1) * |y - x| :=
      (abs_add3 _ _ _).trans (by linarith)
    have hlt := (lt_div_iff₀' (by positivity : 0 < D₀)).mp
      (lt_of_lt_of_le hyx ((min_le_right _ _).trans (min_le_right _ _)))
    dsimp only [D₀] at hlt
    have hle := mul_le_mul_of_nonneg_right
      (by linarith : |F₁ x| + (1 / 2) * |F₂ x| + 1 ≤ |F₁ x| + (1 / 2) * |F₂ x| + 2)
      (abs_nonneg (y - x))
    linarith
  · rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨min δ₁ (ε / (|F₂ x| + 2)), lt_min hδ₁ (div_pos hε (by positivity)), fun y hy hyx ↦ ?_⟩
    rw [Real.dist_eq] at hyx ⊢
    have h1 := (hW₁ x hx y hy (lt_of_lt_of_le hyx (min_le_left _ _))).2.1
    rw [show F₁ y - F₁ x = (F₁ y - F₁ x - F₂ x * (y - x)) + F₂ x * (y - x) by ring]
    have h2 : |F₂ x * (y - x)| = |F₂ x| * |y - x| := abs_mul _ _
    have htri : |(F₁ y - F₁ x - F₂ x * (y - x)) + F₂ x * (y - x)| ≤ (|F₂ x| + 1) * |y - x| :=
      (abs_add_le _ _).trans (by linarith)
    have hlt := (lt_div_iff₀' (by positivity : 0 < |F₂ x| + 2)).mp
      (lt_of_lt_of_le hyx (min_le_right _ _))
    have hle := mul_le_mul_of_nonneg_right (by linarith : |F₂ x| + 1 ≤ |F₂ x| + 2)
      (abs_nonneg (y - x))
    linarith
  · rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, hWε⟩ := hW (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun y hy hyx ↦ by
      rw [Real.dist_eq] at hyx ⊢; exact (hWε x hx y hy hyx).1.trans_lt (half_lt_self hε)⟩

private lemma whitney_large_frac {c K M_K u L ε : ℝ} (hL : 0 < L) (hu0 : 0 ≤ u)
    (hε : 0 < ε) (hM_K : 0 < M_K) (hc : c ≤ 168) (hK : 1 ≤ K)
    (hratio : 168 * M_K * u < ε * L ^ 3) : (c * M_K * u) / L ^ 3 ≤ K * ε := by
  rw [div_le_iff₀ (pow_pos hL 3)]
  have ha : c * M_K * u ≤ 168 * M_K * u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hM_K.le) hu0
  have hb : ε * L ^ 3 ≤ K * ε * L ^ 3 :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hε.le hK) (pow_nonneg hL.le 3)
  linarith

private lemma whitney_gap_bounds {u L d ε δ M_K S D : ℝ}
    (hL : 0 < L) (hu0 : 0 ≤ u) (huL : u ≤ L) (hud : u ≤ d)
    (hδ : 0 < δ) (hε : 0 < ε) (hM_K : 0 < M_K) (_hS0 : 0 ≤ S) (_hD0 : 0 ≤ D)
    (hd_bd : d < ε * δ ^ 3 / (168 * M_K))
    (hsmall : L ≤ δ → S ≤ 3 * ε * L ^ 2 ∧ D ≤ 3 * ε)
    (hlarge : δ < L → S ≤ M_K ∧ D ≤ M_K / L ^ 2) :
    31 * (u / L) ^ 3 * S ≤ 93 * ε * d ^ 2 ∧
    55 * ((u / L) ^ 2 / L) * S ≤ 165 * ε * d ∧
    120 * (u / L) * D ≤ 504 * ε := by
  have hL_ne : L ≠ 0 := hL.ne'
  have hd0 : 0 ≤ d := hu0.trans hud
  rcases le_or_gt L δ with hLδ | hδL
  · obtain ⟨hS, hD⟩ := hsmall hLδ
    have ht0 : 0 ≤ u / L := div_nonneg hu0 hL.le
    have ht1 : u / L ≤ 1 := (div_le_one hL).mpr huL
    refine ⟨?_, ?_, ?_⟩
    · have h1 : 31 * (u / L) ^ 3 * S ≤ 31 * (u / L) ^ 2 * (3 * ε * L ^ 2) := by
        have hcube : (u / L) ^ 3 ≤ (u / L) ^ 2 := by nlinarith [sq_nonneg (u / L)]
        gcongr
      have heq : 31 * (u / L) ^ 2 * (3 * ε * L ^ 2) = 93 * ε * u ^ 2 := by field_simp; ring
      have hsq : u ^ 2 ≤ d ^ 2 := by nlinarith
      exact h1.trans (heq ▸ by gcongr)
    · have h1 : 55 * ((u / L) ^ 2 / L) * S ≤ 55 * ((u / L) / L) * (3 * ε * L ^ 2) := by
        have hsq : (u / L) ^ 2 ≤ u / L := by nlinarith
        gcongr
      have heq : 55 * ((u / L) / L) * (3 * ε * L ^ 2) = 165 * ε * u := by field_simp; ring
      exact h1.trans (heq ▸ by gcongr)
    · have h1 : 120 * (u / L) * D ≤ 120 * 1 * (3 * ε) := by gcongr
      linarith
  · obtain ⟨hS, hD⟩ := hlarge hδL
    have hratio : 168 * M_K * u < ε * δ ^ 3 :=
      (lt_div_iff₀' (by positivity)).mp (hud.trans_lt hd_bd)
    have hratio2 : 168 * M_K * u < ε * L ^ 3 :=
      hratio.trans (mul_lt_mul_of_pos_left (by gcongr) hε)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 31 * (u / L) ^ 3)).trans_eq
        (by field_simp : 31 * (u / L) ^ 3 * M_K = u ^ 2 * ((31 * M_K * u) / L ^ 3))
      have hfrac := whitney_large_frac (c := 31) (K := 93) hL hu0 hε hM_K (by norm_num)
        (by norm_num) hratio2
      exact (h1.trans (mul_le_mul (by nlinarith : u ^ 2 ≤ d ^ 2) hfrac
        (by positivity) (by positivity))).trans_eq (by ring)
    · have h1 := (mul_le_mul_of_nonneg_left hS
        (by positivity : 0 ≤ 55 * ((u / L) ^ 2 / L))).trans_eq
        (by field_simp : 55 * ((u / L) ^ 2 / L) * M_K = u * ((55 * M_K * u) / L ^ 3))
      have hfrac := whitney_large_frac (c := 55) (K := 165) hL hu0 hε hM_K (by norm_num)
        (by norm_num) hratio2
      exact (h1.trans (mul_le_mul hud hfrac (by positivity) hd0)).trans_eq (by ring)
    · have h1 := (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 120 * (u / L))).trans_eq
        (by field_simp : 120 * (u / L) * (M_K / L ^ 2) = (120 * M_K * u) / L ^ 3)
      exact h1.trans (whitney_large_frac (c := 120) (K := 504) hL hu0 hε hM_K
        (by norm_num) (by norm_num) hratio2)

private lemma whitney_hermite_left_bound {F₀ F₁ F₂ : ℝ → ℝ} {p q x ε δ M_K : ℝ}
    (hpq : p < q) (hpx : p ≤ x) (hxq : x ≤ q) (hδ : 0 < δ) (hM_K : 0 < M_K)
    (hsmall : |q - p| ≤ δ → |F₂ q - F₂ p| ≤ ε ∧
      |F₁ q - F₁ p - F₂ p * (q - p)| ≤ ε * |q - p| ∧
      |F₀ q - F₀ p - F₁ p * (q - p) - (1 / 2) * F₂ p * (q - p) ^ 2| ≤ ε * |q - p| ^ 2)
    (hlarge : |F₀ q - F₀ p - F₁ p * (q - p) - (1 / 2) * F₂ p * (q - p) ^ 2| +
      |q - p| * |F₁ q - F₁ p - F₂ p * (q - p)| + (q - p) ^ 2 * |F₂ q - F₂ p| ≤ M_K)
    {d : ℝ} (hxd : x - p ≤ d) (hd_bd : d < ε * δ ^ 3 / (168 * M_K)) (hε : 0 < ε) :
    let H := hermiteQuintic p q (F₀ p) (F₁ p) (F₂ p) (F₀ q) (F₁ q) (F₂ q)
    |H x - (F₀ p + F₁ p * (x - p) + (1 / 2) * F₂ p * (x - p) ^ 2)| ≤ 93 * ε * d ^ 2 ∧
    |deriv H x - (F₁ p + F₂ p * (x - p))| ≤ 165 * ε * d ∧
    |deriv^[2] H x - F₂ p| ≤ 504 * ε := by
  intro H
  let L := q - p
  have hL : 0 < L := sub_pos.mpr hpq
  have hL_ne : L ≠ 0 := hL.ne'
  let Δ₀ := F₀ q - F₀ p - F₁ p * L - (1 / 2) * F₂ p * L ^ 2
  let Δ₁ := F₁ q - F₁ p - F₂ p * L
  let Δ₂ := F₂ q - F₂ p
  have hS0 : 0 ≤ |Δ₀| + L * |Δ₁| + L ^ 2 * |Δ₂| := by positivity
  have hD0 : 0 ≤ |Δ₀| / L ^ 2 + |Δ₁| / L + |Δ₂| := by positivity
  obtain ⟨g0, g1, g2⟩ := whitney_gap_bounds hL (sub_nonneg.mpr hpx) (sub_le_sub_right hxq p) hxd
    hδ hε hM_K hS0 hD0 hd_bd
    (fun hLδ ↦ by
      obtain ⟨h2, h1, h0⟩ := hsmall (by rw [abs_of_pos hL]; exact hLδ)
      rw [abs_of_pos hL] at h1 h0
      have h1' : L * |Δ₁| ≤ ε * L ^ 2 := by nlinarith
      have h2' : L ^ 2 * |Δ₂| ≤ ε * L ^ 2 := by nlinarith [sq_nonneg L]
      have ha : |Δ₀| / L ^ 2 ≤ ε := (div_le_iff₀ (sq_pos_of_pos hL)).mpr h0
      have hb : |Δ₁| / L ≤ ε := (div_le_iff₀ hL).mpr h1
      exact ⟨by linarith, by linarith⟩)
    (fun _ ↦ by
      have hS : |Δ₀| + L * |Δ₁| + L ^ 2 * |Δ₂| ≤ M_K := by
        simpa only [Δ₀, Δ₁, Δ₂, L, abs_of_pos hL] using hlarge
      have heq : |Δ₀| / L ^ 2 + |Δ₁| / L + |Δ₂| = (|Δ₀| + L * |Δ₁| + L ^ 2 * |Δ₂|) / L ^ 2 := by
        field_simp
      exact ⟨hS, heq ▸ div_le_div_of_nonneg_right hS (sq_nonneg L)⟩)
  exact ⟨(abs_hermiteQuintic_sub_left_le hpq ⟨hpx, hxq⟩).trans g0,
    (abs_deriv_hermiteQuintic_sub_left_le hpq ⟨hpx, hxq⟩).trans g1,
    (abs_deriv2_hermiteQuintic_sub_left_le hpq ⟨hpx, hxq⟩).trans g2⟩

private lemma whitney_hermite_right_bound {F₀ F₁ F₂ : ℝ → ℝ} {p q x ε δ M_K : ℝ}
    (hpq : p < q) (hpx : p ≤ x) (hxq : x ≤ q) (hδ : 0 < δ) (hM_K : 0 < M_K)
    (hsmall : |p - q| ≤ δ → |F₂ p - F₂ q| ≤ ε ∧
      |F₁ p - F₁ q - F₂ q * (p - q)| ≤ ε * |p - q| ∧
      |F₀ p - F₀ q - F₁ q * (p - q) - (1 / 2) * F₂ q * (p - q) ^ 2| ≤ ε * |p - q| ^ 2)
    (hlarge : |F₀ p - F₀ q - F₁ q * (p - q) - (1 / 2) * F₂ q * (p - q) ^ 2| +
      |p - q| * |F₁ p - F₁ q - F₂ q * (p - q)| + (p - q) ^ 2 * |F₂ p - F₂ q| ≤ M_K)
    {d : ℝ} (hxd : q - x ≤ d) (hd_bd : d < ε * δ ^ 3 / (168 * M_K)) (hε : 0 < ε) :
    let H := hermiteQuintic p q (F₀ p) (F₁ p) (F₂ p) (F₀ q) (F₁ q) (F₂ q)
    |H x - (F₀ q + F₁ q * (x - q) + (1 / 2) * F₂ q * (x - q) ^ 2)| ≤ 93 * ε * d ^ 2 ∧
    |deriv H x - (F₁ q + F₂ q * (x - q))| ≤ 165 * ε * d ∧
    |deriv^[2] H x - F₂ q| ≤ 504 * ε := by
  have hpq_abs : |-p - -q| = |p - q| := by rw [show -p - -q = -(p - q) by ring, abs_neg]
  have h1_eq : -F₁ p - -F₁ q - F₂ q * (-p - -q) = -(F₁ p - F₁ q - F₂ q * (p - q)) := by ring
  have h0_eq : F₀ p - F₀ q - -F₁ q * (-p - -q) - 1 / 2 * F₂ q * (-p - -q) ^ 2 =
      F₀ p - F₀ q - F₁ q * (p - q) - 1 / 2 * F₂ q * (p - q) ^ 2 := by ring
  have hsq_eq : (-p - -q) ^ 2 = (p - q) ^ 2 := by ring
  have h := whitney_hermite_left_bound (F₀ := fun y ↦ F₀ (-y)) (F₁ := fun y ↦ -F₁ (-y))
    (F₂ := fun y ↦ F₂ (-y)) (neg_lt_neg hpq) (neg_le_neg hxq) (neg_le_neg hpx) hδ hM_K
    (fun hle ↦ by
      rw [hpq_abs] at hle
      obtain ⟨h2, h1, h0⟩ := hsmall hle
      simp only [neg_neg]
      refine ⟨h2, ?_, ?_⟩
      · rw [hpq_abs, h1_eq, abs_neg]; exact h1
      · rw [hpq_abs, h0_eq]; exact h0)
    (by simp only [neg_neg]; rw [hpq_abs, h1_eq, h0_eq, hsq_eq, abs_neg]; exact hlarge)
    (d := d) (by linarith) hd_bd hε
  rcases h with ⟨b0, b1, b2⟩
  refine ⟨?_, ?_, ?_⟩
  · have e0 : (-q).hermiteQuintic (-p) (F₀ (- -q)) (-F₁ (- -q)) (F₂ (- -q))
        (F₀ (- -p)) (-F₁ (- -p)) (F₂ (- -p)) (-x) -
        (F₀ (- -q) + -F₁ (- -q) * (-x - -q) + 1 / 2 * F₂ (- -q) * (-x - -q) ^ 2) =
        hermiteQuintic p q (F₀ p) (F₁ p) (F₂ p) (F₀ q) (F₁ q) (F₂ q) x -
          (F₀ q + F₁ q * (x - q) + 1 / 2 * F₂ q * (x - q) ^ 2) := by
      simp only [neg_neg]; rw [hermiteQuintic_reflect hpq.ne]; ring
    exact e0 ▸ b0
  · have e1 : deriv ((-q).hermiteQuintic (-p) (F₀ (- -q)) (-F₁ (- -q)) (F₂ (- -q))
        (F₀ (- -p)) (-F₁ (- -p)) (F₂ (- -p))) (-x) -
        (-F₁ (- -q) + F₂ (- -q) * (-x - -q)) =
        -(deriv (hermiteQuintic p q (F₀ p) (F₁ p) (F₂ p) (F₀ q) (F₁ q) (F₂ q)) x -
          (F₁ q + F₂ q * (x - q))) := by
      simp only [neg_neg]; rw [deriv_hermiteQuintic_reflect hpq.ne]; ring
    rw [e1, abs_neg] at b1
    exact b1
  · simpa only [neg_neg, deriv2_hermiteQuintic_reflect hpq.ne] using b2

private lemma whitney_jet_global_bound {E : Set ℝ} {F₀ F₁ F₂ : ℝ → ℝ}
    {α β B₀ B₁ B₂ : ℝ} (hα_le : ∀ x ∈ E, α ≤ x) (hle_β : ∀ x ∈ E, x ≤ β) (hαβ : α ≤ β)
    (hB₀ : ∀ x ∈ E, |F₀ x| ≤ B₀) (hB₁ : ∀ x ∈ E, |F₁ x| ≤ B₁) (hB₂ : ∀ x ∈ E, |F₂ x| ≤ B₂)
    (hB₁0 : 0 ≤ B₁) (hB₂0 : 0 ≤ B₂) {p q : ℝ} (hp : p ∈ E) (hq : q ∈ E) :
    |F₀ q - F₀ p - F₁ p * (q - p) - (1 / 2) * F₂ p * (q - p) ^ 2| +
      |q - p| * |F₁ q - F₁ p - F₂ p * (q - p)| + (q - p) ^ 2 * |F₂ q - F₂ p| ≤
      max 1 (2 * B₀ + 4 * B₁ * (β - α) + 4 * B₂ * (β - α) ^ 2) := by
  have hp0 := hB₀ p hp; have hq0 := hB₀ q hq
  have hp1 := hB₁ p hp; have hq1 := hB₁ q hq
  have hp2 := hB₂ p hp; have hq2 := hB₂ q hq
  have hqp : |q - p| ≤ β - α :=
    abs_sub_le_iff.mpr ⟨by linarith [hα_le p hp, hle_β q hq],
      by linarith [hα_le q hq, hle_β p hp]⟩
  have hqp2 : (q - p) ^ 2 ≤ (β - α) ^ 2 := sq_le_sq.mpr (hqp.trans (le_abs_self (β - α)))
  have hm1 : |F₁ p * (q - p)| = |F₁ p| * |q - p| := abs_mul _ _
  have hm2 : |(1 / 2) * F₂ p * (q - p) ^ 2| = (1 / 2) * |F₂ p| * (q - p) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
  have hm3 : |F₂ p * (q - p)| = |F₂ p| * |q - p| := abs_mul _ _
  have ht0 : |F₀ q - F₀ p - F₁ p * (q - p) - (1 / 2) * F₂ p * (q - p) ^ 2| ≤
      2 * B₀ + B₁ * (β - α) + (1 / 2) * B₂ * (β - α) ^ 2 := by
    have htri : |F₀ q - F₀ p - F₁ p * (q - p) - (1 / 2) * F₂ p * (q - p) ^ 2| ≤
        |F₀ q| + |F₀ p| + |F₁ p| * |q - p| + (1 / 2) * |F₂ p| * (q - p) ^ 2 := by
      linarith [abs_sub (F₀ q - F₀ p - F₁ p * (q - p)) ((1 / 2) * F₂ p * (q - p) ^ 2),
        abs_sub (F₀ q - F₀ p) (F₁ p * (q - p)), abs_sub (F₀ q) (F₀ p)]
    have hbnd : |F₀ q| + |F₀ p| + |F₁ p| * |q - p| + (1 / 2) * |F₂ p| * (q - p) ^ 2 ≤
        B₀ + B₀ + B₁ * (β - α) + (1 / 2) * B₂ * (β - α) ^ 2 := by gcongr
    linarith
  have ht1 : |q - p| * |F₁ q - F₁ p - F₂ p * (q - p)| ≤ 2 * B₁ * (β - α) + B₂ * (β - α) ^ 2 := by
    have hsub : |F₁ q - F₁ p - F₂ p * (q - p)| ≤ 2 * B₁ + B₂ * (β - α) := by
      have hbnd : |F₁ q| + |F₁ p| + |F₂ p| * |q - p| ≤ B₁ + B₁ + B₂ * (β - α) := by gcongr
      linarith [abs_sub (F₁ q - F₁ p) (F₂ p * (q - p)), abs_sub (F₁ q) (F₁ p)]
    exact (mul_le_mul hqp hsub (abs_nonneg _) (sub_nonneg.mpr hαβ)).trans_eq (by ring)
  have ht2 : (q - p) ^ 2 * |F₂ q - F₂ p| ≤ 2 * B₂ * (β - α) ^ 2 := by
    have hsub : |F₂ q - F₂ p| ≤ 2 * B₂ := (abs_sub (F₂ q) (F₂ p)).trans (by linarith)
    calc (q - p) ^ 2 * |F₂ q - F₂ p| ≤ (β - α) ^ 2 * (2 * B₂) :=
          mul_le_mul hqp2 hsub (abs_nonneg _) (sq_nonneg _)
      _ = 2 * B₂ * (β - α) ^ 2 := by ring
  have hnonneg : 0 ≤ B₁ * (β - α) := mul_nonneg hB₁0 (sub_nonneg.mpr hαβ)
  have hnonneg2 : 0 ≤ B₂ * (β - α) ^ 2 := mul_nonneg hB₂0 (sq_nonneg _)
  have hsum : |F₀ q - F₀ p - F₁ p * (q - p) - (1 / 2) * F₂ p * (q - p) ^ 2| +
      |q - p| * |F₁ q - F₁ p - F₂ p * (q - p)| + (q - p) ^ 2 * |F₂ q - F₂ p| ≤
      2 * B₀ + 4 * B₁ * (β - α) + 4 * B₂ * (β - α) ^ 2 := by linarith
  exact hsum.trans (le_max_right _ _)

private lemma hasDerivAt_taylor2 (y₀ d₀ s₀ z x : ℝ) :
    HasDerivAt (fun y ↦ y₀ + d₀ * (y - z) + (1 / 2) * s₀ * (y - z) ^ 2)
      (d₀ + s₀ * (x - z)) x := by
  have hx := (hasDerivAt_id' x).sub_const z
  convert ((hasDerivAt_const x y₀).add (hx.const_mul d₀)).add
    ((hx.pow 2).const_mul ((1 / 2) * s₀)) using 1
  ring

private lemma hasDerivAt_taylor1 (d₀ s₀ z x : ℝ) :
    HasDerivAt (fun y ↦ d₀ + s₀ * (y - z)) s₀ x := by
  convert (hasDerivAt_const x d₀).add (((hasDerivAt_id' x).sub_const z).const_mul s₀) using 1
  ring

/-- **One-dimensional $C^2$ Whitney extension theorem**: if `E : Set ℝ` is nonempty and compact
and `(F₀, F₁, F₂)` satisfies the $1$-dimensional $C^2$ Whitney jet condition on `E`, then there
exists `u : ℝ → ℝ` with `ContDiff ℝ 2 u` agreeing with `(F₀, F₁, F₂)` up to second order on `E`.
-/
theorem exists_contDiff_two_eqOn_compact {E : Set ℝ} (hE : IsCompact E) (hEne : E.Nonempty)
    (F₀ F₁ F₂ : ℝ → ℝ)
    (hW : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, ∀ y ∈ E, |y - x| < δ →
      |F₂ y - F₂ x| ≤ ε ∧
      |F₁ y - F₁ x - F₂ x * (y - x)| ≤ ε * |y - x| ∧
      |F₀ y - F₀ x - F₁ x * (y - x) - (1 / 2) * F₂ x * (y - x) ^ 2| ≤ ε * |y - x| ^ 2) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      ∀ x ∈ E, u x = F₀ x ∧ deriv u x = F₁ x ∧ deriv^[2] u x = F₂ x := by
  classical
  let α : ℝ := sInf E
  let β : ℝ := sSup E
  have hαE : α ∈ E := hE.isClosed.csInf_mem hEne hE.bddBelow
  have hβE : β ∈ E := hE.isClosed.csSup_mem hEne hE.bddAbove
  have hα_le : ∀ x ∈ E, α ≤ x := fun _ hx ↦ csInf_le hE.bddBelow hx
  have hle_β : ∀ x ∈ E, x ≤ β := fun _ hx ↦ le_csSup hE.bddAbove hx
  have hαβ : α ≤ β := hα_le β hβE
  let A : Set ℝ := Set.Ioo α β \ E
  have hA_open : IsOpen A := isOpen_Ioo.sdiff hE.isClosed
  have hA_union : (⋃ c : OpenIntervalComponent A, Set.Ioo c.fst c.snd) = A :=
    OpenIntervalComponent.iUnion_eq hA_open Set.sdiff_subset
  let T : ℝ → ℝ → ℝ := fun z x ↦ F₀ z + F₁ z * (x - z) + (1 / 2) * F₂ z * (x - z) ^ 2
  let T' : ℝ → ℝ → ℝ := fun z x ↦ F₁ z + F₂ z * (x - z)
  let H : OpenIntervalComponent A → ℝ → ℝ := fun c ↦
    hermiteQuintic c.fst c.snd (F₀ c.fst) (F₁ c.fst) (F₂ c.fst)
      (F₀ c.snd) (F₁ c.snd) (F₂ c.snd)
  let u : ℝ → ℝ := fun x ↦
    if x < α then T α x
    else if β < x then T β x
    else if h : ∃ c : OpenIntervalComponent A, x ∈ Set.Ioo c.fst c.snd then
      H (Classical.choose h) x
    else F₀ x
  let u₁ : ℝ → ℝ := fun x ↦
    if x < α then T' α x
    else if β < x then T' β x
    else if h : ∃ c : OpenIntervalComponent A, x ∈ Set.Ioo c.fst c.snd then
      deriv (H (Classical.choose h)) x
    else F₁ x
  let u₂ : ℝ → ℝ := fun x ↦
    if x < α then F₂ α
    else if β < x then F₂ β
    else if h : ∃ c : OpenIntervalComponent A, x ∈ Set.Ioo c.fst c.snd then
      deriv^[2] (H (Classical.choose h)) x
    else F₂ x
  have hc_mem_Icc : ∀ c : OpenIntervalComponent A, α ≤ c.fst ∧ c.snd ≤ β :=
    fun c ↦ c.mem_Icc_of_subset Set.sdiff_subset
  have hc_endpoints : ∀ c : OpenIntervalComponent A, c.fst ∈ E ∧ c.snd ∈ E := by
    intro c
    have hmem := hc_mem_Icc c
    refine ⟨?_, ?_⟩
    · rcases hmem.1.eq_or_lt with h | h
      · exact h ▸ hαE
      · by_contra hnot
        exact c.fst_notMem ⟨⟨h, c.lt.trans_le hmem.2⟩, hnot⟩
    · rcases hmem.2.eq_or_lt with h | h
      · exact h.symm ▸ hβE
      · by_contra hnot
        exact c.snd_notMem ⟨⟨hmem.1.trans_lt c.lt, h⟩, hnot⟩
  have hu_lt : ∀ x < α, u x = T α x ∧ u₁ x = T' α x ∧ u₂ x = F₂ α := fun x hx ↦ by
    simp only [u, u₁, u₂, hx, ↓reduceIte, and_self]
  have hu_gt : ∀ x, β < x → u x = T β x ∧ u₁ x = T' β x ∧ u₂ x = F₂ β := fun x hx ↦ by
    simp only [u, u₁, u₂, not_lt.mpr (hαβ.trans hx.le), ↓reduceIte, hx, and_self]
  have hu_comp : ∀ (c : OpenIntervalComponent A) (x : ℝ), x ∈ Set.Ioo c.fst c.snd →
      u x = H c x ∧ u₁ x = deriv (H c) x ∧ u₂ x = deriv^[2] (H c) x := by
    intro c x hx
    have hmem := hc_mem_Icc c
    have hex : ∃ c' : OpenIntervalComponent A, x ∈ Set.Ioo c'.fst c'.snd := ⟨c, hx⟩
    have hchoose : Classical.choose hex = c := OpenIntervalComponent.eq_of_not_disjoint
      (Set.not_disjoint_iff.mpr ⟨x, Classical.choose_spec hex, hx⟩)
    simp only [u, u₁, u₂, not_lt.mpr (hmem.1.trans hx.1.le), ↓reduceIte,
      not_lt.mpr (hx.2.le.trans hmem.2), hex, dite_true, hchoose, and_self]
  have hu_E : ∀ x ∈ E, u x = F₀ x ∧ u₁ x = F₁ x ∧ u₂ x = F₂ x := by
    intro x hx
    have hnot3 : ¬ ∃ c : OpenIntervalComponent A, x ∈ Set.Ioo c.fst c.snd :=
      fun ⟨c, hxc⟩ ↦ (c.subset hxc).2 hx
    simp only [u, u₁, u₂, not_lt.mpr (hα_le x hx), ↓reduceIte, not_lt.mpr (hle_β x hx),
      hnot3, dite_false, and_self]
  have hu_Icc : ∀ (c : OpenIntervalComponent A) (x : ℝ), x ∈ Set.Icc c.fst c.snd →
      u x = H c x ∧ u₁ x = deriv (H c) x ∧ u₂ x = deriv^[2] (H c) x := by
    intro c x hx
    rcases hx.1.eq_or_lt with rfl | h1
    · simpa [H] using hu_E c.fst (hc_endpoints c).1
    · rcases hx.2.eq_or_lt with rfl | h2
      · simpa [H, c.lt] using hu_E c.snd (hc_endpoints c).2
      · exact hu_comp c x ⟨h1, h2⟩
  obtain ⟨hc0, hc1, hc2⟩ := continuousOn_whitney_jet F₀ F₁ F₂ hW
  obtain ⟨B₀, hB₀⟩ := hE.exists_bound_of_continuousOn hc0
  obtain ⟨B₁, hB₁⟩ := hE.exists_bound_of_continuousOn hc1
  obtain ⟨B₂, hB₂⟩ := hE.exists_bound_of_continuousOn hc2
  obtain ⟨x_wit, hx_wit⟩ := hEne
  have hB₀_nonneg : 0 ≤ B₀ := (norm_nonneg (F₀ x_wit)).trans (hB₀ x_wit hx_wit)
  have hB₁_nonneg : 0 ≤ B₁ := (norm_nonneg (F₁ x_wit)).trans (hB₁ x_wit hx_wit)
  have hB₂_nonneg : 0 ≤ B₂ := (norm_nonneg (F₂ x_wit)).trans (hB₂ x_wit hx_wit)
  let M_K : ℝ := max 1 (2 * B₀ + 4 * B₁ * (β - α) + 4 * B₂ * (β - α) ^ 2)
  have hM_K_pos : 0 < M_K := zero_lt_one.trans_le (le_max_left _ _)
  have hM_K_bound : ∀ p ∈ E, ∀ q ∈ E,
      |F₀ q - F₀ p - F₁ p * (q - p) - (1 / 2) * F₂ p * (q - p) ^ 2| +
        |q - p| * |F₁ q - F₁ p - F₂ p * (q - p)| +
        (q - p) ^ 2 * |F₂ q - F₂ p| ≤ M_K := fun p hp q hq ↦
    whitney_jet_global_bound hα_le hle_β hαβ hB₀ hB₁ hB₂ hB₁_nonneg hB₂_nonneg hp hq
  have hE_approx : ∀ x₀ ∈ E, ∀ ε > 0, ∃ η > 0, ∀ x : ℝ, |x - x₀| < η →
      |u x - T x₀ x| ≤ 98 * ε * |x - x₀| ^ 2 ∧
      |u₁ x - T' x₀ x| ≤ 168 * ε * |x - x₀| ∧
      |u₂ x - F₂ x₀| ≤ 505 * ε := by
    intro x₀ hx₀ ε hε
    obtain ⟨δ₀, hδ₀, hWδ⟩ := hW ε hε
    let δ : ℝ := min (δ₀ / 3) 1
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    have hW_le : ∀ p ∈ E, ∀ q ∈ E, |q - p| ≤ δ →
        |F₂ q - F₂ p| ≤ ε ∧
        |F₁ q - F₁ p - F₂ p * (q - p)| ≤ ε * |q - p| ∧
        |F₀ q - F₀ p - F₁ p * (q - p) - (1 / 2) * F₂ p * (q - p) ^ 2| ≤ ε * |q - p| ^ 2 :=
      fun p hp q hq hqp ↦
        hWδ p hp q hq (hqp.trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    let η : ℝ := min δ (ε * δ ^ 3 / (168 * M_K))
    have hη : 0 < η := lt_min hδ (by positivity)
    have hη_le_δ : η ≤ δ := min_le_left _ _
    have hη_le_bd : η ≤ ε * δ ^ 3 / (168 * M_K) := min_le_right _ _
    refine ⟨η, hη, fun x hxx₀ ↦ ?_⟩
    have hcomb : ∀ z y₀ y₁ y₂,
        |y₀ - T z x| ≤ 93 * ε * |x - x₀| ^ 2 →
        |y₁ - T' z x| ≤ 165 * ε * |x - x₀| →
        |y₂ - F₂ z| ≤ 504 * ε →
        z ∈ E → |z - x₀| ≤ |x - x₀| →
        |y₀ - T x₀ x| ≤ 98 * ε * |x - x₀| ^ 2 ∧
        |y₁ - T' x₀ x| ≤ 168 * ε * |x - x₀| ∧
        |y₂ - F₂ x₀| ≤ 505 * ε := by
      intro z y₀ y₁ y₂ b0 b1 b2 hz hzx
      obtain ⟨w2, w1, w0⟩ := hW_le x₀ hx₀ z hz (hzx.trans (hxx₀.le.trans hη_le_δ))
      obtain ⟨s0, s1, s2⟩ := taylor_shift_bounds hε.le hzx w2 w1 w0
      exact ⟨(abs_sub_le y₀ (T z x) (T x₀ x)).trans (by linarith),
        (abs_sub_le y₁ (T' z x) (T' x₀ x)).trans (by linarith),
        (abs_sub_le y₂ (F₂ z) (F₂ x₀)).trans (by linarith)⟩
    have hshift : ∀ z ∈ E, |z - x₀| ≤ |x - x₀| →
        |T z x - T x₀ x| ≤ 98 * ε * |x - x₀| ^ 2 ∧
        |T' z x - T' x₀ x| ≤ 168 * ε * |x - x₀| ∧
        |F₂ z - F₂ x₀| ≤ 505 * ε := fun z hz hzx ↦
      hcomb z (T z x) (T' z x) (F₂ z)
        (by rw [sub_self, abs_zero]; positivity)
        (by rw [sub_self, abs_zero]; positivity)
        (by rw [sub_self, abs_zero]; positivity) hz hzx
    by_cases hxE : x ∈ E
    · obtain ⟨h0, h1, h2⟩ := hu_E x hxE
      rw [h0, h1, h2]
      have hs := hshift x hxE le_rfl
      have hTx : T x x = F₀ x := by simp [T]
      have hT'x : T' x x = F₁ x := by simp [T']
      rwa [hTx, hT'x] at hs
    · by_cases hxα : x < α
      · obtain ⟨h0, h1, h2⟩ := hu_lt x hxα
        rw [h0, h1, h2]
        refine hshift α hαE ?_
        have h1' := hα_le x₀ hx₀
        rw [abs_sub_comm α x₀, abs_of_nonneg (sub_nonneg.mpr h1'),
          abs_sub_comm x x₀, abs_of_nonneg (by linarith)]
        linarith
      · by_cases hxβ : β < x
        · obtain ⟨h0, h1, h2⟩ := hu_gt x hxβ
          rw [h0, h1, h2]
          refine hshift β hβE ?_
          have h1' := hle_β x₀ hx₀
          rw [abs_of_nonneg (sub_nonneg.mpr h1'), abs_of_nonneg (by linarith)]
          linarith
        · have hxA : x ∈ A := ⟨⟨lt_of_le_of_ne (not_lt.mp hxα) fun h ↦ hxE (h ▸ hαE),
            lt_of_le_of_ne (not_lt.mp hxβ) fun h ↦ hxE (h ▸ hβE)⟩, hxE⟩
          rw [← hA_union, Set.mem_iUnion] at hxA
          obtain ⟨c, hxc⟩ := hxA
          obtain ⟨h0, h1, h2⟩ := hu_Icc c x (Set.Ioo_subset_Icc_self hxc)
          obtain ⟨hc_fst, hc_snd⟩ := hc_endpoints c
          have hx₀_not : x₀ ∉ Set.Ioo c.fst c.snd := fun h ↦ (c.subset h).2 hx₀
          rcases le_or_gt x₀ c.fst with hx₀p | hpx₀
          · have hzx : |c.fst - x₀| ≤ |x - x₀| := by
              rw [abs_of_nonneg (sub_nonneg.mpr hx₀p), abs_of_nonneg (by linarith [hxc.1])]
              linarith [hxc.1]
            have hxd : x - c.fst ≤ |x - x₀| := by
              rw [abs_of_nonneg (by linarith [hxc.1])]; linarith
            obtain ⟨b0, b1, b2⟩ := whitney_hermite_left_bound c.lt hxc.1.le hxc.2.le hδ
              hM_K_pos (hW_le c.fst hc_fst c.snd hc_snd)
              (hM_K_bound c.fst hc_fst c.snd hc_snd) hxd (hxx₀.trans_le hη_le_bd) hε
            rw [h0, h1, h2]
            exact hcomb c.fst _ _ _ b0 b1 b2 hc_fst hzx
          · have hqx₀ : c.snd ≤ x₀ := by by_contra! h; exact hx₀_not ⟨hpx₀, h⟩
            have hzx : |c.snd - x₀| ≤ |x - x₀| := by
              rw [abs_sub_comm c.snd x₀, abs_of_nonneg (sub_nonneg.mpr hqx₀),
                abs_sub_comm x x₀, abs_of_nonneg (by linarith [hxc.2])]
              linarith [hxc.2]
            have hxd : c.snd - x ≤ |x - x₀| := by
              rw [abs_sub_comm x x₀, abs_of_nonneg (by linarith [hxc.2])]; linarith
            obtain ⟨b0, b1, b2⟩ := whitney_hermite_right_bound c.lt hxc.1.le hxc.2.le hδ
              hM_K_pos (hW_le c.snd hc_snd c.fst hc_fst)
              (hM_K_bound c.snd hc_snd c.fst hc_fst) hxd (hxx₀.trans_le hη_le_bd) hε
            rw [h0, h1, h2]
            exact hcomb c.snd _ _ _ b0 b1 b2 hc_snd hzx
  have hcomp_at : ∀ x₀, x₀ ∉ E → ¬ x₀ < α → ¬ β < x₀ →
      ∃ c : OpenIntervalComponent A, x₀ ∈ Set.Ioo c.fst c.snd := by
    intro x₀ hx₀ hxα hxβ
    have hxA : x₀ ∈ A := ⟨⟨lt_of_le_of_ne (not_lt.mp hxα) fun h ↦ hx₀ (h ▸ hαE),
      lt_of_le_of_ne (not_lt.mp hxβ) fun h ↦ hx₀ (h ▸ hβE)⟩, hx₀⟩
    rwa [← hA_union, Set.mem_iUnion] at hxA
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u₁ x) x := by
    intro x₀
    by_cases hx₀ : x₀ ∈ E
    · obtain ⟨h0, h1, _⟩ := hu_E x₀ hx₀
      rw [h1, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨η, hη, happrox⟩ := hE_approx x₀ hx₀ 1 zero_lt_one
      let K := 98 + (1 / 2) * |F₂ x₀| + 1
      refine Metric.eventually_nhds_iff.mpr ⟨min η (c / K), lt_min hη (div_pos hc (by positivity)),
        fun x hx ↦ ?_⟩
      rw [Real.dist_eq] at hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hap := (happrox x (lt_of_lt_of_le hx (min_le_left _ _))).1
      rw [mul_one] at hap
      rw [show u x - u x₀ - (x - x₀) • F₁ x₀ = (u x - T x₀ x) + (1 / 2) * F₂ x₀ * |x - x₀| ^ 2 by
        simp only [T, smul_eq_mul, h0]; rw [sq_abs]; ring]
      have hm : |(1 / 2) * F₂ x₀ * |x - x₀| ^ 2| = (1 / 2) * |F₂ x₀| * |x - x₀| ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (sq_nonneg |x - x₀|)]
      have htri : |(u x - T x₀ x) + (1 / 2) * F₂ x₀ * |x - x₀| ^ 2| ≤
          (98 + (1 / 2) * |F₂ x₀|) * |x - x₀| ^ 2 := (abs_add_le _ _).trans (by linarith)
      have hmul : (98 + (1 / 2) * |F₂ x₀|) * |x - x₀| ≤ c :=
        (mul_le_mul_of_nonneg_right
          (by linarith : 98 + (1 / 2) * |F₂ x₀| ≤ 98 + (1 / 2) * |F₂ x₀| + 1)
          (abs_nonneg _)).trans ((le_div_iff₀' (by positivity : 0 < K)).mp
          (lt_of_lt_of_le hx (min_le_right _ _)).le)
      exact htri.trans ((show (98 + (1 / 2) * |F₂ x₀|) * |x - x₀| ^ 2 =
        ((98 + (1 / 2) * |F₂ x₀|) * |x - x₀|) * |x - x₀| by ring) ▸
        mul_le_mul_of_nonneg_right hmul (abs_nonneg _))
    · by_cases hxα : x₀ < α
      · rw [(hu_lt x₀ hxα).2.1]
        exact (hasDerivAt_taylor2 (F₀ α) (F₁ α) (F₂ α) α x₀).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hxα) fun y hy ↦ (hu_lt y hy).1)
      · by_cases hxβ : β < x₀
        · rw [(hu_gt x₀ hxβ).2.1]
          exact (hasDerivAt_taylor2 (F₀ β) (F₁ β) (F₂ β) β x₀).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hxβ) fun y hy ↦ (hu_gt y hy).1)
        · obtain ⟨c, hxc⟩ := hcomp_at x₀ hx₀ hxα hxβ
          have hH : HasDerivAt (H c) (deriv (H c) x₀) x₀ := by
            rw [deriv_hermiteQuintic]; exact hasDerivAt_hermiteQuintic _ _ _ _ _ _ _ _ x₀
          rw [(hu_comp c x₀ hxc).2.1]
          exact hH.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxc) fun y hy ↦ (hu_comp c y hy).1)
  have hu₁_deriv : ∀ x : ℝ, HasDerivAt u₁ (u₂ x) x := by
    intro x₀
    by_cases hx₀ : x₀ ∈ E
    · obtain ⟨_, h1, h2⟩ := hu_E x₀ hx₀
      rw [h2, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨η, hη, happrox⟩ := hE_approx x₀ hx₀ (c / 168) (by positivity)
      refine Metric.eventually_nhds_iff.mpr ⟨η, hη, fun x hx ↦ ?_⟩
      rw [Real.dist_eq] at hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rw [show u₁ x - u₁ x₀ - (x - x₀) • F₂ x₀ = u₁ x - T' x₀ x by
        simp only [T', smul_eq_mul, h1]; ring]
      exact (happrox x hx).2.1.trans_eq (by ring)
    · by_cases hxα : x₀ < α
      · rw [(hu_lt x₀ hxα).2.2]
        exact (hasDerivAt_taylor1 (F₁ α) (F₂ α) α x₀).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hxα) fun y hy ↦ (hu_lt y hy).2.1)
      · by_cases hxβ : β < x₀
        · rw [(hu_gt x₀ hxβ).2.2]
          exact (hasDerivAt_taylor1 (F₁ β) (F₂ β) β x₀).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hxβ) fun y hy ↦ (hu_gt y hy).2.1)
        · obtain ⟨c, hxc⟩ := hcomp_at x₀ hx₀ hxα hxβ
          have hH' : HasDerivAt (deriv (H c)) (deriv^[2] (H c) x₀) x₀ := by
            rw [deriv2_hermiteQuintic]; exact hasDerivAt_deriv_hermiteQuintic _ _ _ _ _ _ _ _ x₀
          rw [(hu_comp c x₀ hxc).2.2]
          exact hH'.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxc) fun y hy ↦ (hu_comp c y hy).2.1)
  have hu₂_cont : Continuous u₂ := by
    rw [Metric.continuous_iff]
    intro x₀ ε hε
    by_cases hx₀ : x₀ ∈ E
    · obtain ⟨η, hη, happrox⟩ := hE_approx x₀ hx₀ (ε / 506) (by positivity)
      exact ⟨η, hη, fun x hx ↦ by
        rw [Real.dist_eq] at hx ⊢; rw [(hu_E x₀ hx₀).2.2]
        exact ((happrox x hx).2.2).trans_lt (by linarith)⟩
    · by_cases hxα : x₀ < α
      · exact Metric.continuousAt_iff.mp ((continuousAt_const (y := F₂ α)).congr
          (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hxα) fun y hy ↦ (hu_lt y hy).2.2.symm))
          ε hε
      · by_cases hxβ : β < x₀
        · exact Metric.continuousAt_iff.mp ((continuousAt_const (y := F₂ β)).congr
            (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hxβ) fun y hy ↦
              (hu_gt y hy).2.2.symm)) ε hε
        · obtain ⟨c, hxc⟩ := hcomp_at x₀ hx₀ hxα hxβ
          exact Metric.continuousAt_iff.mp
            ((continuous_deriv2_hermiteQuintic _ _ _ _ _ _ _ _).continuousAt.congr
              (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxc) fun y hy ↦
                (hu_comp c y hy).2.2.symm)) ε hε
  have hderiv_eq : deriv u = u₁ := funext fun x ↦ (hu_deriv x).deriv
  have hderiv2_eq : deriv (deriv u) = u₂ := by
    rw [hderiv_eq]; exact funext fun x ↦ (hu₁_deriv x).deriv
  refine ⟨u, ?_, fun x hx ↦ ?_⟩
  · rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hu_deriv x).differentiableAt, by simp, ?_⟩
    rw [contDiff_one_iff_deriv]
    exact ⟨by rw [hderiv_eq]; exact fun x ↦ (hu₁_deriv x).differentiableAt, hderiv2_eq ▸ hu₂_cont⟩
  · obtain ⟨h0, h1, h2⟩ := hu_E x hx
    exact ⟨h0, by rw [hderiv_eq, h1], by change deriv (deriv u) x = F₂ x; rw [hderiv2_eq, h2]⟩

end WhitneyExtension

end Real
