module

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higham's Rounding-Error Constant and Signed Product Perturbations

This module develops Higham's rational rounding-error constant $\gamma_n(u) = n u / (1 - n u)$ and
its real-parameter extension $\gamma(t, u) = t u / (1 - t u)$ for forward and backward
rounding-error analysis in the standard floating-point model (Higham, *Accuracy and Stability of
Numerical Algorithms*, 2nd ed., SIAM, 2002, Sections 3.1 and 4.1):

1. **Rational error constants & monotonicity** (`gammaReal`, `gammaConst`, `gammaReal_mono_left`,
   `gammaConst_le_two_mul`, `isBigO_gammaConst_sub_mul_sq`).
2. **Combination calculus** (`gammaReal_add_mul_le`, `gammaConst_add_mul_le`,
   `gammaConst_add_u_le_succ`, `mul_gammaConst_le`, `abs_mul_one_add_sub_one_le_gammaConst`).
3. **Power, product, reciprocal & signed-product bounds** (`one_add_pow_sub_one_le_gammaConst`,
   `abs_prod_one_add_sub_one_le_gammaConst`, `abs_inv_one_add_sub_one_le_gammaConst_one`,
   `abs_prod_one_add_signed_sub_one_le_gammaConst`).
4. **Summation & inner-product bridges** (`abs_sum_sub_flSum_le_gammaConst_pred`,
   `abs_sum_sub_flSum_le_gammaConst`, `abs_dot_sub_flDot_le_gammaConst`,
   `abs_dot_sub_flDot_le_gammaConst_norm`).
5. **Sharpness & non-vacuity** (`inv_one_sub_sub_one_eq_gammaConst_one`, `gammaReal_neg_of_gt_one`,
   `exists_not_one_add_pow_sub_one_le_gammaConst_of_gt_one`, `exists_strict_lt_gammaConst`).

## Main declarations

- `FloatingPoint.gammaReal`, `FloatingPoint.gammaConst`, `FloatingPoint.gammaConst_sub_mul`,
  `FloatingPoint.gammaReal_mono_left`, `FloatingPoint.gammaConst_mono_left`,
  `FloatingPoint.gammaConst_mono_right`, `FloatingPoint.le_gammaConst_one`,
  `FloatingPoint.gammaConst_le_two_mul`, `FloatingPoint.isBigO_gammaConst_sub_mul_sq`.
- `FloatingPoint.gammaConst_add_mul_le`, `FloatingPoint.gammaConst_add_u_le_succ`,
  `FloatingPoint.mul_gammaConst_le`, `FloatingPoint.one_add_pow_sub_one_le_gammaConst`,
  `FloatingPoint.abs_prod_one_add_sub_one_le_gammaConst`,
  `FloatingPoint.abs_inv_one_add_sub_one_le_gammaConst_one`,
  `FloatingPoint.abs_prod_one_add_signed_sub_one_le_gammaConst`.
- `FloatingPoint.abs_sum_sub_flSum_le_gammaConst_pred`,
  `FloatingPoint.abs_sum_sub_flSum_le_gammaConst`, `FloatingPoint.abs_dot_sub_flDot_le_gammaConst`,
  `FloatingPoint.abs_dot_sub_flDot_le_gammaConst_norm`,
  `FloatingPoint.exists_not_one_add_pow_sub_one_le_gammaConst_of_gt_one`,
  `FloatingPoint.exists_strict_lt_gammaConst`.

## References

* Longfei Gao, Frimpong Baidoo, *Dekker's floating point number system and compensated summation
  algorithms*, arXiv:2602.19452 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace FloatingPoint

/-! ### Higham's rational error constant and monotonicity -/

section GammaDefinition

/-- Real-parameter rounding-error function $\gamma(t, u) = (t u) / (1 - t u)$. -/
@[expose] noncomputable def gammaReal (t u : ℝ) : ℝ := (t * u) / (1 - t * u)

/-- Definitional expansion of `FloatingPoint.gammaReal`. -/
theorem gammaReal_def (t u : ℝ) : gammaReal t u = (t * u) / (1 - t * u) := by rfl

/-- `gammaReal 0 u = 0` for every `u`. -/
@[simp, grind =] theorem gammaReal_zero_left (u : ℝ) : gammaReal 0 u = 0 := by simp [gammaReal_def]

/-- `gammaReal t 0 = 0` for every `t`. -/
@[simp, grind =] theorem gammaReal_zero_right (t : ℝ) : gammaReal t 0 = 0 := by simp [gammaReal_def]

/-- Higham's integer-indexed rounding-error constant $\gamma_n(u) = (n u) / (1 - n u)$. -/
@[expose] noncomputable def gammaConst (n : ℕ) (u : ℝ) : ℝ := gammaReal (n : ℝ) u

/-- Definitional expansion of `FloatingPoint.gammaConst`. -/
theorem gammaConst_def (n : ℕ) (u : ℝ) :
    gammaConst n u = ((n : ℝ) * u) / (1 - (n : ℝ) * u) := by rfl

/-- `gammaConst n u` agrees with `gammaReal (n : ℝ) u`. -/
theorem gammaConst_eq_gammaReal (n : ℕ) (u : ℝ) : gammaConst n u = gammaReal (n : ℝ) u := by rfl

/-- `gammaConst 0 u = 0` for every `u`. -/
@[simp, grind =] theorem gammaConst_zero (u : ℝ) : gammaConst 0 u = 0 := by simp [gammaConst_def]

/-- `gammaConst n 0 = 0` for every `n`. -/
@[simp, grind =] theorem gammaConst_zero_right (n : ℕ) : gammaConst n 0 = 0 := by
  simp [gammaConst_def]

/-- Reciprocal identity `1 + gammaReal t u = 1 / (1 - t * u)` whenever `t * u ≠ 1`. -/
theorem one_add_gammaReal {t u : ℝ} (htu : t * u ≠ 1) : 1 + gammaReal t u = 1 / (1 - t * u) := by
  rw [gammaReal_def, one_add_div (sub_ne_zero.mpr htu.symm)]; ring

/-- Reciprocal identity `1 + gammaConst n u = 1 / (1 - n * u)` whenever `(n : ℝ) * u ≠ 1`. -/
theorem one_add_gammaConst {n : ℕ} {u : ℝ} (hnu : (n : ℝ) * u ≠ 1) :
    1 + gammaConst n u = 1 / (1 - (n : ℝ) * u) := one_add_gammaReal hnu

/-- Exact quadratic excess `gammaReal t u - t * u = (t * u)^2 / (1 - t * u)` for `t * u ≠ 1`. -/
theorem gammaReal_sub_mul {t u : ℝ} (htu : t * u ≠ 1) :
    gammaReal t u - t * u = (t * u) ^ 2 / (1 - t * u) := by
  rw [gammaReal_def, div_sub' (sub_ne_zero.mpr htu.symm)]; ring

/-- Exact quadratic excess `gammaConst n u - n * u = (n * u)^2 / (1 - n * u)` for
`(n : ℝ) * u ≠ 1`. -/
theorem gammaConst_sub_mul (n : ℕ) {u : ℝ} (hnu : (n : ℝ) * u ≠ 1) :
    gammaConst n u - (n : ℝ) * u = ((n : ℝ) * u) ^ 2 / (1 - (n : ℝ) * u) := gammaReal_sub_mul hnu

/-- `gammaReal t u` is nonnegative when `0 ≤ t`, `0 ≤ u`, and `t * u < 1`. -/
theorem gammaReal_nonneg {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t * u < 1) :
    0 ≤ gammaReal t u := div_nonneg (mul_nonneg ht hu) (sub_nonneg.mpr htu.le)

/-- `gammaReal t u` is strictly positive when `0 < t`, `0 < u`, and `t * u < 1`. -/
theorem gammaReal_pos {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (htu : t * u < 1) : 0 < gammaReal t u :=
  div_pos (mul_pos ht hu) (sub_pos.mpr htu)

/-- `gammaConst n u` is nonnegative when `0 ≤ u` and `(n : ℝ) * u < 1`. -/
theorem gammaConst_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    0 ≤ gammaConst n u := gammaReal_nonneg (Nat.cast_nonneg n) hu hnu

/-- `gammaConst n u` is strictly positive when `1 ≤ n`, `0 < u`, and `(n : ℝ) * u < 1`. -/
theorem gammaConst_pos {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) (hnu : (n : ℝ) * u < 1) :
    0 < gammaConst n u :=
  gammaReal_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn) hu hnu

/-- `gammaReal` is monotone in its first argument on `0 ≤ s ≤ t` when `0 ≤ u` and `t * u < 1`. -/
theorem gammaReal_mono_left {s t u : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hu : 0 ≤ u) (htu : t * u < 1) :
    gammaReal s u ≤ gammaReal t u :=
  div_le_div₀ (mul_nonneg (le_trans hs hst) hu) (mul_le_mul_of_nonneg_right hst hu)
    (sub_pos.mpr htu) (by linarith [mul_le_mul_of_nonneg_right hst hu])

/-- `gammaReal` is monotone in its second argument on `0 ≤ u ≤ v` when `0 ≤ t` and `t * v < 1`. -/
theorem gammaReal_mono_right {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (huv : u ≤ v) (htv : t * v < 1) :
    gammaReal t u ≤ gammaReal t v :=
  div_le_div₀ (mul_nonneg ht (le_trans hu huv)) (mul_le_mul_of_nonneg_left huv ht)
    (sub_pos.mpr htv) (by linarith [mul_le_mul_of_nonneg_left huv ht])

/-- `gammaConst` is monotone in the index `m ≤ n` when `0 ≤ u` and `(n : ℝ) * u < 1`. -/
theorem gammaConst_mono_left {m n : ℕ} (hmn : m ≤ n) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    gammaConst m u ≤ gammaConst n u :=
  gammaReal_mono_left (Nat.cast_nonneg m) (by exact_mod_cast hmn) hu hnu

/-- `gammaConst` is monotone in the unit roundoff `0 ≤ u ≤ v` when `(n : ℝ) * v < 1`. -/
theorem gammaConst_mono_right (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hnv : (n : ℝ) * v < 1) :
    gammaConst n u ≤ gammaConst n v := gammaReal_mono_right (Nat.cast_nonneg n) hu huv hnv

/-- Linear lower bound `t * u ≤ gammaReal t u` when `0 ≤ t`, `0 ≤ u`, and `t * u < 1`. -/
theorem mul_le_gammaReal {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t * u < 1) :
    t * u ≤ gammaReal t u := by
  have hsq := div_nonneg (pow_nonneg (mul_nonneg ht hu) 2) (sub_nonneg.mpr htu.le)
  linarith [gammaReal_sub_mul (ne_of_lt htu)]

/-- Linear lower bound `(n : ℝ) * u ≤ gammaConst n u` when `0 ≤ u` and `(n : ℝ) * u < 1`. -/
theorem mul_le_gammaConst (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    (n : ℝ) * u ≤ gammaConst n u := mul_le_gammaReal (Nat.cast_nonneg n) hu hnu

/-- Single-step lower bound `u ≤ gammaConst 1 u` when `0 ≤ u < 1`. -/
theorem le_gammaConst_one {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) : u ≤ gammaConst 1 u := by
  simpa using mul_le_gammaConst 1 hu (by simpa using hu1)

/-- Explicit linear upper bound `gammaReal t u ≤ 2 * (t * u)` in the half-range `t * u ≤ 1 / 2`. -/
theorem gammaReal_le_two_mul {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t * u ≤ 1 / 2) :
    gammaReal t u ≤ 2 * (t * u) := by
  rw [gammaReal_def, div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg ht hu]

/-- Linear upper bound `gammaConst n u ≤ 2 * (n * u)` when `0 ≤ u` and `(n : ℝ) * u ≤ 1 / 2`. -/
theorem gammaConst_le_two_mul (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u ≤ 1 / 2) :
    gammaConst n u ≤ 2 * ((n : ℝ) * u) := gammaReal_le_two_mul (Nat.cast_nonneg n) hu hnu

/-- The excess `gammaConst n u - n * u` is $O(u^2)$ as $u \to 0^+$. -/
theorem isBigO_gammaConst_sub_mul_sq (n : ℕ) :
    (fun u : ℝ ↦ gammaConst n u - (n : ℝ) * u) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (n : ℝ) ^ 2, ?_⟩
  have hopen : IsOpen {u : ℝ | (n : ℝ) * u < 1 / 2} :=
    isOpen_lt (continuous_const.mul continuous_id) continuous_const
  have hmem : {u : ℝ | 0 ≤ u ∧ (n : ℝ) * u < 1 / 2} ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨{u : ℝ | (n : ℝ) * u < 1 / 2}, hopen, by simp, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
  filter_upwards [hmem] with u ⟨hu0, hnu⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u),
    gammaConst_sub_mul n (by linarith), abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith)),
    div_le_iff₀ (by linarith)]
  have hsq : 0 ≤ (n : ℝ) ^ 2 * u ^ 2 := by positivity
  nlinarith

end GammaDefinition

/-! ### Algebraic combination inequalities for $\gamma_n$ -/

section GammaCombination

/-- Real-parameter combination inequality
`gammaReal s u + gammaReal t u + gammaReal s u * gammaReal t u ≤ gammaReal (s + t) u`
for `0 ≤ s`, `0 ≤ t`, `0 ≤ u`, and `(s + t) * u < 1`. -/
theorem gammaReal_add_mul_le {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hstu : (s + t) * u < 1) :
    gammaReal s u + gammaReal t u + gammaReal s u * gammaReal t u ≤ gammaReal (s + t) u := by
  have hsu : s * u < 1 := by nlinarith
  have htu : t * u < 1 := by nlinarith
  have hprod : (1 + gammaReal s u) * (1 + gammaReal t u) =
      1 + (gammaReal s u + gammaReal t u + gammaReal s u * gammaReal t u) := by ring
  have hden_le : 1 - (s + t) * u ≤ (1 - s * u) * (1 - t * u) := by
    have : 0 ≤ s * t * u ^ 2 := by positivity
    nlinarith
  have hinv_le := one_div_le_one_div_of_le (sub_pos.mpr hstu) hden_le
  have hlhs : 1 + (gammaReal s u + gammaReal t u + gammaReal s u * gammaReal t u) =
      1 / ((1 - s * u) * (1 - t * u)) := by
    rw [← hprod, one_add_gammaReal (ne_of_lt hsu), one_add_gammaReal (ne_of_lt htu),
      one_div_mul_one_div]
  linarith [one_add_gammaReal (ne_of_lt hstu)]

/-- Combination inequality `γ_j + γ_k + γ_j * γ_k ≤ γ_{j + k}` when `0 ≤ u` and
`((j + k : ℕ) : ℝ) * u < 1`. -/
theorem gammaConst_add_mul_le {j k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hjk : (((j + k : ℕ) : ℝ)) * u < 1) :
    gammaConst j u + gammaConst k u + gammaConst j u * gammaConst k u ≤
      gammaConst (j + k) u := by
  rw [gammaConst_eq_gammaReal, gammaConst_eq_gammaReal, gammaConst_eq_gammaReal, Nat.cast_add]
  exact gammaReal_add_mul_le (Nat.cast_nonneg j) (Nat.cast_nonneg k) hu
    (by simpa [Nat.cast_add] using hjk)

/-- Single-step combination inequality `γ_n + u + γ_n * u ≤ γ_{n + 1}` when `0 ≤ u` and
`((n + 1 : ℕ) : ℝ) * u < 1`. -/
theorem gammaConst_add_u_le_succ {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hn1 : (((n + 1 : ℕ) : ℝ)) * u < 1) :
    gammaConst n u + u + gammaConst n u * u ≤ gammaConst (n + 1) u := by
  have hnu : (n : ℝ) * u < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hu) hn1
  have hu1 : u < 1 := by
    have h1le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  nlinarith [gammaConst_nonneg n hu hnu, le_gammaConst_one hu hu1,
    gammaConst_add_mul_le (j := n) (k := 1) hu hn1]

/-- Additive step inequality `γ_n + u ≤ γ_{n + 1}` when `0 ≤ u` and
`((n + 1 : ℕ) : ℝ) * u < 1`. -/
theorem gammaConst_add_u_le {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (hn1 : (((n + 1 : ℕ) : ℝ)) * u < 1) :
    gammaConst n u + u ≤ gammaConst (n + 1) u := by
  have hnu : (n : ℝ) * u < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hu) hn1
  linarith [mul_nonneg (gammaConst_nonneg n hu hnu) hu, gammaConst_add_u_le_succ hu hn1]

/-- Integer scaling inequality `i * γ_k ≤ γ_{i * k}` when `0 ≤ u` and
`((i * k : ℕ) : ℝ) * u < 1`. -/
theorem mul_gammaConst_le {i k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hik : (((i * k : ℕ) : ℝ)) * u < 1) :
    (i : ℝ) * gammaConst k u ≤ gammaConst (i * k) u := by
  cases i with
  | zero => simp
  | succ m =>
    rw [gammaConst_def, gammaConst_def, Nat.cast_mul, ← mul_div_assoc]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hku_nonneg : 0 ≤ (k : ℝ) * u := mul_nonneg (Nat.cast_nonneg k) hu
    have hku_le : (k : ℝ) * u ≤ ((m + 1 : ℕ) : ℝ) * (k : ℝ) * u := by nlinarith
    have hik' : ((m + 1 : ℕ) : ℝ) * (k : ℝ) * u < 1 := by simpa [Nat.cast_mul] using hik
    rw [mul_assoc ((m + 1 : ℕ) : ℝ) (k : ℝ) u]
    exact div_le_div₀ (by positivity) le_rfl (by linarith) (by linarith)

/-- Product of two relative perturbations bounded by `γ_j` and `γ_k` is bounded by `γ_{j + k}`:
if `|θ₁| ≤ gammaConst j u` and `|θ₂| ≤ gammaConst k u`, then
`|(1 + θ₁) * (1 + θ₂) - 1| ≤ gammaConst (j + k) u`. -/
theorem abs_mul_one_add_sub_one_le_gammaConst {j k : ℕ} {θ₁ θ₂ u : ℝ} (hu : 0 ≤ u)
    (hjk : (((j + k : ℕ) : ℝ)) * u < 1)
    (hθ₁ : |θ₁| ≤ gammaConst j u) (hθ₂ : |θ₂| ≤ gammaConst k u) :
    |(1 + θ₁) * (1 + θ₂) - 1| ≤ gammaConst (j + k) u := by
  have hid : (1 + θ₁) * (1 + θ₂) - 1 = θ₁ + θ₂ + θ₁ * θ₂ := by ring
  have htri : |(1 + θ₁) * (1 + θ₂) - 1| ≤ |θ₁| + |θ₂| + |θ₁| * |θ₂| := by
    rw [hid]
    calc |θ₁ + θ₂ + θ₁ * θ₂|
        ≤ |θ₁ + θ₂| + |θ₁ * θ₂| := abs_add_le _ _
      _ ≤ |θ₁| + |θ₂| + |θ₁| * |θ₂| := by rw [abs_mul]; linarith [abs_add_le θ₁ θ₂]
  have hmul := mul_le_mul hθ₁ hθ₂ (abs_nonneg θ₂) (le_trans (abs_nonneg θ₁) hθ₁)
  linarith [gammaConst_add_mul_le hu hjk]

end GammaCombination

/-! ### Power, product, reciprocal, and signed-product perturbations -/

section ProductPerturbations

/-- Power perturbation bound `(1 + u)^n - 1 ≤ gammaConst n u` when `0 ≤ u` and `(n : ℝ) * u < 1`. -/
theorem one_add_pow_sub_one_le_gammaConst (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    (1 + u) ^ n - 1 ≤ gammaConst n u := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hku : (k : ℝ) * u < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hu) hnu
    have hid : (1 + u) ^ (k + 1) - 1 = ((1 + u) ^ k - 1) + u + ((1 + u) ^ k - 1) * u := by
      rw [pow_succ]; ring
    linarith [ih hku, mul_le_mul_of_nonneg_right (ih hku) hu, gammaConst_add_u_le_succ hu hnu]

/-- Upper bound `binomQuadRem n u ≤ gammaConst n u - n * u` when `0 ≤ u` and `(n : ℝ) * u < 1`. -/
theorem binomQuadRem_le_gammaConst_sub_mul (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    binomQuadRem n u ≤ gammaConst n u - (n : ℝ) * u := by
  have hpow := one_add_pow_sub_one_le_gammaConst n hu hnu
  rw [one_add_pow_sub_one_eq_add_binomQuadRem] at hpow
  linarith

/-- Product perturbation bound in terms of `gammaConst`: if `|δ i| ≤ u` for all `i ∈ s`,
`0 ≤ u`, and `(#s : ℝ) * u < 1`, then `|∏ i ∈ s, (1 + δ i) - 1| ≤ gammaConst s.card u`. -/
theorem abs_prod_one_add_sub_one_le_gammaConst {ι : Type*} (s : Finset ι) (δ : ι → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hsu : (s.card : ℝ) * u < 1) (hδ : ∀ i ∈ s, |δ i| ≤ u) :
    |∏ i ∈ s, (1 + δ i) - 1| ≤ gammaConst s.card u :=
  le_trans (abs_prod_one_add_sub_one_le s δ hu hδ)
    (one_add_pow_sub_one_le_gammaConst s.card hu hsu)

/-- Existential product perturbation bound: `∏ i ∈ s, (1 + δ i) = 1 + θ` for some `θ` with
`|θ| ≤ gammaConst s.card u` whenever `0 ≤ u`, `(#s : ℝ) * u < 1`, and `|δ i| ≤ u` on `s`. -/
theorem exists_theta_prod_one_add_le_gammaConst {ι : Type*} (s : Finset ι) (δ : ι → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hsu : (s.card : ℝ) * u < 1) (hδ : ∀ i ∈ s, |δ i| ≤ u) :
    ∃ θ : ℝ, |θ| ≤ gammaConst s.card u ∧ ∏ i ∈ s, (1 + δ i) = 1 + θ :=
  ⟨∏ i ∈ s, (1 + δ i) - 1, abs_prod_one_add_sub_one_le_gammaConst s δ hu hsu hδ, by ring⟩

/-- Reciprocal perturbation bound: if `0 ≤ u < 1` and `|δ| ≤ u`, then
`|(1 + δ)⁻¹ - 1| ≤ gammaConst 1 u`. -/
theorem abs_inv_one_add_sub_one_le_gammaConst_one {δ u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1)
    (hδ : |δ| ≤ u) : |(1 + δ)⁻¹ - 1| ≤ gammaConst 1 u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hden_le : 1 - u ≤ 1 + δ := by linarith [neg_le_of_abs_le hδ]
  have h1δ_pos : 0 < 1 + δ := lt_of_lt_of_le h1u hden_le
  have hsub : (1 + δ)⁻¹ - 1 = -δ / (1 + δ) := by
    rw [inv_eq_one_div, div_sub_one (ne_of_gt h1δ_pos)]; ring
  rw [hsub, abs_div, abs_neg, abs_of_pos h1δ_pos, gammaConst_def]
  simp only [Nat.cast_one, one_mul]
  exact div_le_div₀ hu hδ h1u hden_le

/-- Exact attainment `(1 - u)⁻¹ - 1 = gammaConst 1 u` whenever `u ≠ 1`. -/
theorem inv_one_sub_sub_one_eq_gammaConst_one {u : ℝ} (hu1 : u ≠ 1) :
    (1 - u)⁻¹ - 1 = gammaConst 1 u := by
  rw [inv_eq_one_div, div_sub_one (sub_ne_zero.mpr hu1.symm), gammaConst_def]
  simp only [Nat.cast_one, one_mul]; ring

/-- Signed product perturbation bound for mixed products and quotients
`∏ i ∈ s, (1 + δ i)^{±1}`: if `0 ≤ u`, `(#s : ℝ) * u < 1`, and `|δ i| ≤ u` on `s`, then
`|∏ i ∈ s, (if sgn i then 1 + δ i else (1 + δ i)⁻¹) - 1| ≤ gammaConst s.card u`. -/
theorem abs_prod_one_add_signed_sub_one_le_gammaConst {ι : Type*} (s : Finset ι) (δ : ι → ℝ)
    (sgn : ι → Bool) {u : ℝ} (hu : 0 ≤ u) (hsu : (s.card : ℝ) * u < 1)
    (hδ : ∀ i ∈ s, |δ i| ≤ u) :
    |∏ i ∈ s, (if sgn i then 1 + δ i else (1 + δ i)⁻¹) - 1| ≤ gammaConst s.card u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    rw [Finset.card_insert_of_notMem ha] at hsu
    have htu : (t.card : ℝ) * u < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ t.card) hu) hsu
    have hu1 : u < 1 := by
      have h1le : (1 : ℝ) ≤ ((t.card + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t.card
      nlinarith
    have hδa : |δ a| ≤ u := hδ a (Finset.mem_insert_self a t)
    have hδt : ∀ i ∈ t, |δ i| ≤ u := fun i hi ↦ hδ i (Finset.mem_insert_of_mem hi)
    set f : ι → ℝ := fun i ↦ if sgn i then 1 + δ i else (1 + δ i)⁻¹
    have hfa : |f a - 1| ≤ gammaConst 1 u := by
      simp only [f]
      split_ifs
      · simpa using le_trans hδa (le_gammaConst_one hu hu1)
      · exact abs_inv_one_add_sub_one_le_gammaConst_one hu hu1 hδa
    have hstep := abs_mul_one_add_sub_one_le_gammaConst (j := 1) (k := t.card)
      (θ₁ := f a - 1) (θ₂ := (∏ i ∈ t, f i) - 1) hu (by simpa [add_comm] using hsu) hfa
      (ih htu hδt)
    have hmul_eq : (1 + (f a - 1)) * (1 + ((∏ i ∈ t, f i) - 1)) = f a * ∏ i ∈ t, f i := by ring
    rwa [hmul_eq, add_comm 1 t.card] at hstep

/-- Existential signed product perturbation bound:
`∏ i ∈ s, (if sgn i then 1 + δ i else (1 + δ i)⁻¹) = 1 + θ` for some `θ` with
`|θ| ≤ gammaConst s.card u` whenever `0 ≤ u`, `(#s : ℝ) * u < 1`, and `|δ i| ≤ u` on `s`. -/
theorem exists_theta_prod_one_add_signed_le_gammaConst {ι : Type*} (s : Finset ι) (δ : ι → ℝ)
    (sgn : ι → Bool) {u : ℝ} (hu : 0 ≤ u) (hsu : (s.card : ℝ) * u < 1)
    (hδ : ∀ i ∈ s, |δ i| ≤ u) :
    ∃ θ : ℝ, |θ| ≤ gammaConst s.card u ∧
      ∏ i ∈ s, (if sgn i then 1 + δ i else (1 + δ i)⁻¹) = 1 + θ :=
  ⟨∏ i ∈ s, (if sgn i then 1 + δ i else (1 + δ i)⁻¹) - 1,
    abs_prod_one_add_signed_sub_one_le_gammaConst s δ sgn hu hsu hδ, by ring⟩

end ProductPerturbations

/-! ### Summation and inner-product error bounds via $\gamma_n$ -/

section SummationInnerProduct

/-- Forward error bound for left-to-right summation in terms of `γ_{n - 1}`:
if `0 ≤ u`, `((n - 1 : ℕ) : ℝ) * u < 1`, and `|η i| ≤ u`, then
`|∑ i, x i - flSum x η| ≤ gammaConst (n - 1) u * ∑ i, |x i|`. -/
theorem abs_sum_sub_flSum_le_gammaConst_pred {n : ℕ} (x η : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hnu : (((n - 1 : ℕ) : ℝ)) * u < 1) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i - flSum x η| ≤ gammaConst (n - 1) u * ∑ i : Fin n, |x i| :=
  le_trans (abs_sum_sub_flSum_le_mul x η hu hη)
    (mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_gammaConst (n - 1) hu hnu)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Forward error bound for left-to-right summation in terms of `γ_n`:
if `0 ≤ u`, `(n : ℝ) * u < 1`, and `|η i| ≤ u`, then
`|∑ i, x i - flSum x η| ≤ gammaConst n u * ∑ i, |x i|`. -/
theorem abs_sum_sub_flSum_le_gammaConst {n : ℕ} (x η : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hnu : (n : ℝ) * u < 1) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i - flSum x η| ≤ gammaConst n u * ∑ i : Fin n, |x i| := by
  have hpred : (((n - 1 : ℕ) : ℝ)) * u < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hu) hnu
  exact le_trans (abs_sum_sub_flSum_le_gammaConst_pred x η hu hpred hη)
    (mul_le_mul_of_nonneg_right (gammaConst_mono_left (Nat.sub_le n 1) hu hnu)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Componentwise forward error bound for floating-point inner products in terms of `γ_n`:
if `0 ≤ u`, `(n : ℝ) * u < 1`, `|δ i| ≤ u`, and `|η i| ≤ u`, then
`|∑ i, x i * y i - flDot x y δ η| ≤ gammaConst n u * ∑ i, |x i| * |y i|`. -/
theorem abs_dot_sub_flDot_le_gammaConst {n : ℕ} (x y δ η : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hnu : (n : ℝ) * u < 1) (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i * y i - flDot x y δ η| ≤ gammaConst n u * ∑ i : Fin n, |x i| * |y i| :=
  le_trans (abs_dot_sub_flDot_le_mul x y δ η hu hδ hη)
    (mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_gammaConst n hu hnu)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- Euclidean-norm forward error bound for floating-point inner products in terms of `γ_n`:
if `0 ≤ u`, `(n : ℝ) * u < 1`, `|δ i| ≤ u`, and `|η i| ≤ u`, then
`|∑ i, x i * y i - flDot x y δ η| ≤ gammaConst n u * ‖x‖ * ‖y‖`. -/
theorem abs_dot_sub_flDot_le_gammaConst_norm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (δ η : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x.ofLp i * y.ofLp i - flDot x.ofLp y.ofLp δ η| ≤
      gammaConst n u * ‖x‖ * ‖y‖ := by
  refine le_trans (abs_dot_sub_flDot_le_norm x y δ η hu hδ hη) ?_
  have hnorm : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  linarith [mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_gammaConst n hu hnu) hnorm]

end SummationInnerProduct

/-! ### Domain-guard sharpness and non-vacuity witnesses -/

section Sharpness

/-- Beyond the pole `t * u = 1`, `gammaReal t u` is strictly negative: `1 < t * u → γ(t, u) < 0`. -/
theorem gammaReal_neg_of_gt_one {t u : ℝ} (htu : 1 < t * u) : gammaReal t u < 0 := by
  rw [gammaReal_def]; exact div_neg_of_pos_of_neg (lt_trans zero_lt_one htu) (sub_neg.mpr htu)

/-- Beyond the pole `(n : ℝ) * u = 1`, `gammaConst n u` becomes strictly negative. -/
theorem gammaConst_neg_of_gt_one {n : ℕ} {u : ℝ} (hnu : 1 < (n : ℝ) * u) :
    gammaConst n u < 0 := gammaReal_neg_of_gt_one hnu

/-- Sharpness of the domain guard `(n : ℝ) * u < 1`: there exist `n` and `u > 0` with
`1 < (n : ℝ) * u` for which `(1 + u)^n - 1 ≤ gammaConst n u` fails. -/
theorem exists_not_one_add_pow_sub_one_le_gammaConst_of_gt_one :
    ∃ (n : ℕ) (u : ℝ), 0 < u ∧ 1 < (n : ℝ) * u ∧ ¬ ((1 + u) ^ n - 1 ≤ gammaConst n u) := by
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  rw [gammaConst_def]; norm_num

/-- Non-vacuity and strict slackness for positive powers: there exist `n ≥ 1` and `u > 0`
satisfying `(n : ℝ) * u < 1` and the strict inequality `(1 + u)^n - 1 < gammaConst n u`. -/
theorem exists_strict_lt_gammaConst :
    ∃ (n : ℕ) (u : ℝ), 1 ≤ n ∧ 0 < u ∧ (n : ℝ) * u < 1 ∧
      (1 + u) ^ n - 1 < gammaConst n u := by
  refine ⟨2, 1 / 4, by decide, by norm_num, by norm_num, ?_⟩
  rw [gammaConst_def]; norm_num

end Sharpness

end FloatingPoint
