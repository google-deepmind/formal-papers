module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Core for Tsintsifas's Sector Ratio Inequality

This module isolates the six-parameter rational inequality underlying Tsintsifas's theorem (1985)
for planar convex bodies partitioned into six alternating sectors by three concurrent lines. Given
positive reciprocal radii `s : Fin 6 → ℝ` satisfying the cyclic discrete convexity condition
`s k ≤ s (k - 1) + s (k + 1)` and setting `a k := s (k - 1) + s (k + 1) - s k ≥ 0`, each
sector-pair denominator `D j = s (2j) * a (2j) + s (2j + 1) * a (2j + 1)` is strictly positive and
the truncated ratio bounds `max 0 (T j)` sum to at least `3 / 2`.

## Main declarations

- `Convex.tsintsifas_algebra_denom_pos`: positivity `0 < D j` for every `j : Fin 3`.
- `Convex.tsintsifas_algebra_ineq`: `3 / 2 ≤ ∑ j : Fin 3, max 0 (T j)`.
- `Convex.tsintsifas_algebra_eq_witness`: concrete equality witness `s k = 1` attaining `3 / 2`.

## References

* Hongyu Cheng, Amitabh Basu, *A centerpoint theorem for three planar convex bodies*,
  arXiv:2609.32953 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Convex

section Algebra

private lemma alg_denom_pos_raw {s_prev s₀ s₁ s_next : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hsum : 0 < s_prev + s_next)
    (ha₀ : 0 ≤ s_prev + s₁ - s₀) (ha₁ : 0 ≤ s₀ + s_next - s₁) :
    0 < s₀ * (s_prev + s₁ - s₀) + s₁ * (s₀ + s_next - s₁) := by
  have hpos_sum : 0 < (s_prev + s₁ - s₀) + (s₀ + s_next - s₁) := by linarith
  rcases lt_or_eq_of_le ha₀ with h | h <;> nlinarith

private lemma alg_case_nonpos {s₀ s₁ s₂ s₃ s₄ s₅ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : 0 < s₃) (hs₄ : 0 < s₄) (hs₅ : 0 < s₅)
    (ha₀ : 0 ≤ s₅ + s₁ - s₀) (ha₁ : 0 ≤ s₀ + s₂ - s₁) (ha₂ : 0 ≤ s₁ + s₃ - s₂)
    (ha₃ : 0 ≤ s₂ + s₄ - s₃) (ha₄ : 0 ≤ s₃ + s₅ - s₄) (ha₅ : 0 ≤ s₄ + s₀ - s₅)
    (hN₀ : s₀ * (s₅ + s₁ - s₀) + s₁ * (s₀ + s₂ - s₁) - (s₅ + s₁ - s₀) * (s₀ + s₂ - s₁) ≤ 0) :
    let a₂ := s₁ + s₃ - s₂
    let a₃ := s₂ + s₄ - s₃
    let a₄ := s₃ + s₅ - s₄
    let a₅ := s₄ + s₀ - s₅
    let D₁ := s₂ * a₂ + s₃ * a₃
    let D₂ := s₄ * a₄ + s₅ * a₅
    let N₁ := D₁ - a₂ * a₃
    let N₂ := D₂ - a₄ * a₅
    let T₁ := s₂ * s₃ * N₁ / (s₅ * s₀ * D₁)
    let T₂ := s₄ * s₅ * N₂ / (s₁ * s₂ * D₂)
    3 / 2 ≤ max 0 T₁ + max 0 T₂ := by
  intro a₂ a₃ a₄ a₅ D₁ D₂ N₁ N₂ T₁ T₂
  have hN₀_eq : s₀ * (s₅ + s₁ - s₀) + s₁ * (s₀ + s₂ - s₁) -
      (s₅ + s₁ - s₀) * (s₀ + s₂ - s₁) = s₀ * s₁ - (s₂ - s₁) * (s₅ - s₀) := by ring
  rw [hN₀_eq] at hN₀
  have hprod_ge : s₀ * s₁ ≤ (s₂ - s₁) * (s₅ - s₀) := by linarith
  have h21 : 0 < s₂ - s₁ := by
    by_contra hle; push Not at hle
    have h12 : 0 ≤ s₁ - s₂ := by linarith
    have h05 : 0 ≤ s₀ - s₅ := by nlinarith [mul_pos hs₀ hs₁]
    have hdiff : s₀ * s₁ - (s₁ - s₂) * (s₀ - s₅) =
        (s₀ - (s₁ - s₂)) * s₁ + (s₁ - s₂) * (s₁ - (s₀ - s₅)) := by ring
    have hpos_rhs : 0 < (s₀ - (s₁ - s₂)) * s₁ + (s₁ - s₂) * (s₁ - (s₀ - s₅)) := by
      rcases eq_or_lt_of_le ha₁ with ha1z | ha1p
      · have hs12_eq : s₁ - s₂ = s₀ := by linarith
        have ha0p : 0 < s₅ + s₁ - s₀ := by linarith
        rw [hs12_eq]
        nlinarith [mul_pos hs₀ ha0p]
      · have hterm1 : 0 < (s₀ - (s₁ - s₂)) * s₁ := mul_pos (by linarith) hs₁
        have hterm2 : 0 ≤ (s₁ - s₂) * (s₁ - (s₀ - s₅)) := mul_nonneg h12 (by linarith)
        linarith
    linarith
  have h50 : 0 < s₅ - s₀ := by nlinarith [mul_pos hs₀ hs₁]
  have hD₁ : 0 < D₁ := alg_denom_pos_raw hs₂ hs₃ (add_pos hs₁ hs₄) ha₂ ha₃
  have hD₂ : 0 < D₂ := alg_denom_pos_raw hs₄ hs₅ (add_pos hs₃ hs₀) ha₄ ha₅
  have hs3N₁ : s₃ * N₁ = (s₂ - s₁) * D₁ + s₂ * a₂ ^ 2 := by dsimp [N₁, D₁, a₂, a₃]; ring
  have hs4N₂ : s₄ * N₂ = (s₅ - s₀) * D₂ + s₅ * a₅ ^ 2 := by dsimp [N₂, D₂, a₄, a₅]; ring
  have hN₁ : 0 < N₁ := by
    have : 0 < s₃ * N₁ := by rw [hs3N₁]; positivity
    exact pos_of_mul_pos_right this hs₃.le
  have hN₂ : 0 < N₂ := by
    have : 0 < s₄ * N₂ := by rw [hs4N₂]; positivity
    exact pos_of_mul_pos_right this hs₄.le
  have hT₁_pos : 0 < T₁ := by dsimp [T₁]; positivity
  have hT₂_pos : 0 < T₂ := by dsimp [T₂]; positivity
  have hT₁_ge : s₂ * (s₂ - s₁) / (s₅ * s₀) ≤ T₁ := by
    dsimp [T₁]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : (s₂ - s₁) * D₁ ≤ s₃ * N₁ := by
      rw [hs3N₁]; linarith [mul_nonneg hs₂.le (sq_nonneg a₂)]
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ s₂ * (s₅ * s₀))
    linarith
  have hT₂_ge : s₅ * (s₅ - s₀) / (s₁ * s₂) ≤ T₂ := by
    dsimp [T₂]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : (s₅ - s₀) * D₂ ≤ s₄ * N₂ := by
      rw [hs4N₂]; linarith [mul_nonneg hs₅.le (sq_nonneg a₅)]
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ s₅ * (s₁ * s₂))
    linarith
  have hprod : 1 ≤ T₁ * T₂ := by
    have h1 : (s₂ * (s₂ - s₁) / (s₅ * s₀)) * (s₅ * (s₅ - s₀) / (s₁ * s₂)) ≤ T₁ * T₂ :=
      mul_le_mul hT₁_ge hT₂_ge (by positivity) hT₁_pos.le
    have h2 : (s₂ * (s₂ - s₁) / (s₅ * s₀)) * (s₅ * (s₅ - s₀) / (s₁ * s₂)) =
        (s₂ - s₁) * (s₅ - s₀) / (s₀ * s₁) := by
      field_simp [hs₀.ne', hs₁.ne', hs₂.ne', hs₅.ne']
    have h3 : 1 ≤ (s₂ - s₁) * (s₅ - s₀) / (s₀ * s₁) :=
      (one_le_div (mul_pos hs₀ hs₁)).mpr hprod_ge
    linarith
  have hsum2 : 2 ≤ T₁ + T₂ := by
    have hfac : 0 ≤ T₁ * (T₁ + T₂ - 2) := by
      have : T₁ * (T₁ + T₂ - 2) = (T₁ - 1) ^ 2 + (T₁ * T₂ - 1) := by ring
      linarith [sq_nonneg (T₁ - 1)]
    linarith [nonneg_of_mul_nonneg_right hfac hT₁_pos]
  rw [max_eq_right hT₁_pos.le, max_eq_right hT₂_pos.le]
  linarith

private lemma am_gm_reciprocal_pair {lA lB t p q : ℝ}
    (hlA : 0 < lA) (hlB : 0 < lB) (ht : 0 < t) (hp : 0 < p) (hq : 0 < q) :
    2 * (lA * lB) / (p * q) ≤ lA * lB * t / p ^ 2 + lA * lB * t⁻¹ / q ^ 2 := by
  have hdiff : lA * lB * t / p ^ 2 + lA * lB * t⁻¹ / q ^ 2 - 2 * (lA * lB) / (p * q) =
      lA * lB * (t * q - p) ^ 2 / (t * p ^ 2 * q ^ 2) := by
    field_simp [ht.ne', hp.ne', hq.ne']; ring
  linarith [show 0 ≤ lA * lB * (t * q - p) ^ 2 / (t * p ^ 2 * q ^ 2) by positivity]

private lemma three_frac_ge_three_halves {l₁ l₂ l₃ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) :
    3 / 2 ≤ 2 * l₂ * l₃ / ((l₁ + l₂) * (l₃ + l₁)) +
      2 * l₃ * l₁ / ((l₂ + l₃) * (l₁ + l₂)) +
      2 * l₁ * l₂ / ((l₃ + l₁) * (l₂ + l₃)) := by
  have h12 : 0 < l₁ + l₂ := by linarith
  have h23 : 0 < l₂ + l₃ := by linarith
  have h31 : 0 < l₃ + l₁ := by linarith
  have hdiff : 2 * l₂ * l₃ / ((l₁ + l₂) * (l₃ + l₁)) +
      2 * l₃ * l₁ / ((l₂ + l₃) * (l₁ + l₂)) +
      2 * l₁ * l₂ / ((l₃ + l₁) * (l₂ + l₃)) - 3 / 2 =
      (l₁ * (l₂ - l₃) ^ 2 + l₂ * (l₃ - l₁) ^ 2 + l₃ * (l₁ - l₂) ^ 2) /
        (2 * (l₁ + l₂) * (l₂ + l₃) * (l₃ + l₁)) := by
    field_simp [h12.ne', h23.ne', h31.ne']; ring
  linarith [show 0 ≤ (l₁ * (l₂ - l₃) ^ 2 + l₂ * (l₃ - l₁) ^ 2 + l₃ * (l₁ - l₂) ^ 2) /
      (2 * (l₁ + l₂) * (l₂ + l₃) * (l₃ + l₁)) by positivity]

private lemma alg_frac_compare {l₁ l₂ l₃ A B : ℝ}
    (h12 : 0 < l₁ + l₂) (hden : 0 < (l₁ + l₂) ^ 2 - l₃ * B) (hAB : (l₁ + l₂) ^ 2 ≤ A * B) :
    l₃ * A / (l₁ + l₂) ^ 2 ≤ l₃ * (A - l₃) / ((l₁ + l₂) ^ 2 - l₃ * B) := by
  have hdiff : l₃ * (A - l₃) / ((l₁ + l₂) ^ 2 - l₃ * B) - l₃ * A / (l₁ + l₂) ^ 2 =
      l₃ ^ 2 * (A * B - (l₁ + l₂) ^ 2) / ((l₁ + l₂) ^ 2 * ((l₁ + l₂) ^ 2 - l₃ * B)) := by
    field_simp [h12.ne', hden.ne']; ring
  have hnn : 0 ≤ l₃ ^ 2 * (A * B - (l₁ + l₂) ^ 2) /
      ((l₁ + l₂) ^ 2 * ((l₁ + l₂) ^ 2 - l₃ * B)) :=
    div_nonneg (mul_nonneg (sq_nonneg l₃) (sub_nonneg.mpr hAB))
      (mul_nonneg (sq_nonneg _) hden.le)
  linarith

private lemma alg_poly_id_num (s₀ s₁ s₂ s₃ s₄ s₅ : ℝ) (hs₀ : s₀ ≠ 0) (hs₅ : s₅ ≠ 0) :
    let N₀ := s₀ * (s₅ + s₁ - s₀) + s₁ * (s₀ + s₂ - s₁) - (s₅ + s₁ - s₀) * (s₀ + s₂ - s₁)
    let N₁ := s₂ * (s₁ + s₃ - s₂) + s₃ * (s₂ + s₄ - s₃) - (s₁ + s₃ - s₂) * (s₂ + s₄ - s₃)
    let N₂ := s₄ * (s₃ + s₅ - s₄) + s₅ * (s₄ + s₀ - s₅) - (s₃ + s₅ - s₄) * (s₄ + s₀ - s₅)
    N₀ * (s₃ / s₀) + N₂ * (s₂ / s₅) - N₁ = N₀ * N₂ / (s₀ * s₅) := by
  intro N₀ N₁ N₂
  have hN₀ : N₀ = s₀ * s₁ - (s₂ - s₁) * (s₅ - s₀) := by dsimp [N₀]; ring
  have hN₁ : N₁ = s₂ * s₃ - (s₄ - s₃) * (s₁ - s₂) := by dsimp [N₁]; ring
  have hN₂ : N₂ = s₄ * s₅ - (s₀ - s₅) * (s₃ - s₄) := by dsimp [N₂]; ring
  rw [hN₀, hN₁, hN₂]
  field_simp [hs₀, hs₅]
  ring

private lemma alg_poly_id_den (s₀ s₁ s₂ s₃ s₄ s₅ : ℝ) (hs₂ : s₂ ≠ 0) (hs₃ : s₃ ≠ 0) :
    let D₁ := s₂ * (s₁ + s₃ - s₂) + s₃ * (s₂ + s₄ - s₃)
    let N₀ := s₀ * (s₅ + s₁ - s₀) + s₁ * (s₀ + s₂ - s₁) - (s₅ + s₁ - s₀) * (s₀ + s₂ - s₁)
    let N₁ := D₁ - (s₁ + s₃ - s₂) * (s₂ + s₄ - s₃)
    let N₂ := s₄ * (s₃ + s₅ - s₄) + s₅ * (s₄ + s₀ - s₅) - (s₃ + s₅ - s₄) * (s₄ + s₀ - s₅)
    (N₂ + N₀) ^ 2 - N₁ * (N₂ * (s₅ / s₂) + N₀ * (s₀ / s₃)) = N₀ * N₂ * D₁ / (s₂ * s₃) := by
  intro D₁ N₀ N₁ N₂
  have hD₁ : D₁ = s₂ * (s₁ + s₃ - s₂) + s₃ * (s₂ + s₄ - s₃) := rfl
  have hN₀ : N₀ = s₀ * s₁ - (s₂ - s₁) * (s₅ - s₀) := by dsimp [N₀]; ring
  have hN₁ : N₁ = s₂ * s₃ - (s₄ - s₃) * (s₁ - s₂) := by dsimp [N₁, D₁]; ring
  have hN₂ : N₂ = s₄ * s₅ - (s₀ - s₅) * (s₃ - s₄) := by dsimp [N₂]; ring
  rw [hD₁, hN₀, hN₁, hN₂]
  field_simp [hs₂, hs₃]
  ring

private lemma alg_cyclic_step_bound {s₀ s₁ s₂ s₃ s₄ s₅ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : 0 < s₃) (hs₄ : 0 < s₄) (hs₅ : 0 < s₅)
    (ha₂ : 0 ≤ s₁ + s₃ - s₂) (ha₃ : 0 ≤ s₂ + s₄ - s₃) :
    let D₀ := s₀ * (s₅ + s₁ - s₀) + s₁ * (s₀ + s₂ - s₁)
    let D₁ := s₂ * (s₁ + s₃ - s₂) + s₃ * (s₂ + s₄ - s₃)
    let D₂ := s₄ * (s₃ + s₅ - s₄) + s₅ * (s₄ + s₀ - s₅)
    let N₀ := D₀ - (s₅ + s₁ - s₀) * (s₀ + s₂ - s₁)
    let N₁ := D₁ - (s₁ + s₃ - s₂) * (s₂ + s₄ - s₃)
    let N₂ := D₂ - (s₃ + s₅ - s₄) * (s₄ + s₀ - s₅)
    0 < N₀ → 0 < N₁ → 0 < N₂ →
    N₁ * (N₀ * (s₃ / s₀) + N₂ * (s₂ / s₅)) / (N₂ + N₀) ^ 2 ≤
      s₂ * s₃ * N₁ / (s₅ * s₀ * D₁) := by
  intro D₀ D₁ D₂ N₀ N₁ N₂ hN₀ hN₁ hN₂
  have hD₁ : 0 < D₁ := alg_denom_pos_raw hs₂ hs₃ (add_pos hs₁ hs₄) ha₂ ha₃
  set A := N₀ * (s₃ / s₀) + N₂ * (s₂ / s₅)
  set B := N₂ * (s₅ / s₂) + N₀ * (s₀ / s₃)
  have hnum : A - N₁ = N₀ * N₂ / (s₀ * s₅) := alg_poly_id_num s₀ s₁ s₂ s₃ s₄ s₅ hs₀.ne' hs₅.ne'
  have hden : (N₂ + N₀) ^ 2 - N₁ * B = N₀ * N₂ * D₁ / (s₂ * s₃) :=
    alg_poly_id_den s₀ s₁ s₂ s₃ s₄ s₅ hs₂.ne' hs₃.ne'
  have hden_pos : 0 < (N₂ + N₀) ^ 2 - N₁ * B := by
    rw [hden]; exact div_pos (mul_pos (mul_pos hN₀ hN₂) hD₁) (mul_pos hs₂ hs₃)
  have hT_eq : s₂ * s₃ * N₁ / (s₅ * s₀ * D₁) =
      N₁ * (A - N₁) / ((N₂ + N₀) ^ 2 - N₁ * B) := by
    rw [hnum, hden]
    field_simp [hs₀.ne', hs₂.ne', hs₃.ne', hs₅.ne', hD₁.ne', hN₀.ne', hN₂.ne']
  have hAB : (N₂ + N₀) ^ 2 ≤ A * B := by
    have hdiff : A * B - (N₂ + N₀) ^ 2 =
        N₀ * N₂ * (s₃ * s₅ - s₀ * s₂) ^ 2 / (s₀ * s₂ * s₃ * s₅) := by
      dsimp [A, B]
      field_simp [hs₀.ne', hs₂.ne', hs₃.ne', hs₅.ne']
      ring
    linarith [div_nonneg (mul_nonneg (mul_pos hN₀ hN₂).le (sq_nonneg (s₃ * s₅ - s₀ * s₂)))
      (by positivity : 0 ≤ s₀ * s₂ * s₃ * s₅)]
  rw [hT_eq]
  exact alg_frac_compare (add_pos hN₂ hN₀) hden_pos hAB

private lemma alg_case_all_pos {s₀ s₁ s₂ s₃ s₄ s₅ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : 0 < s₃) (hs₄ : 0 < s₄) (hs₅ : 0 < s₅)
    (ha₀ : 0 ≤ s₅ + s₁ - s₀) (ha₁ : 0 ≤ s₀ + s₂ - s₁) (ha₂ : 0 ≤ s₁ + s₃ - s₂)
    (ha₃ : 0 ≤ s₂ + s₄ - s₃) (ha₄ : 0 ≤ s₃ + s₅ - s₄) (ha₅ : 0 ≤ s₄ + s₀ - s₅)
    (hN₀ : 0 < s₀ * (s₅ + s₁ - s₀) + s₁ * (s₀ + s₂ - s₁) - (s₅ + s₁ - s₀) * (s₀ + s₂ - s₁))
    (hN₁ : 0 < s₂ * (s₁ + s₃ - s₂) + s₃ * (s₂ + s₄ - s₃) - (s₁ + s₃ - s₂) * (s₂ + s₄ - s₃))
    (hN₂ : 0 < s₄ * (s₃ + s₅ - s₄) + s₅ * (s₄ + s₀ - s₅) - (s₃ + s₅ - s₄) * (s₄ + s₀ - s₅)) :
    let D₀ := s₀ * (s₅ + s₁ - s₀) + s₁ * (s₀ + s₂ - s₁)
    let D₁ := s₂ * (s₁ + s₃ - s₂) + s₃ * (s₂ + s₄ - s₃)
    let D₂ := s₄ * (s₃ + s₅ - s₄) + s₅ * (s₄ + s₀ - s₅)
    let N₀ := D₀ - (s₅ + s₁ - s₀) * (s₀ + s₂ - s₁)
    let N₁ := D₁ - (s₁ + s₃ - s₂) * (s₂ + s₄ - s₃)
    let N₂ := D₂ - (s₃ + s₅ - s₄) * (s₄ + s₀ - s₅)
    3 / 2 ≤ s₀ * s₁ * N₀ / (s₃ * s₄ * D₀) +
      s₂ * s₃ * N₁ / (s₅ * s₀ * D₁) + s₄ * s₅ * N₂ / (s₁ * s₂ * D₂) := by
  intro D₀ D₁ D₂ N₀ N₁ N₂
  have hb₁ := alg_cyclic_step_bound hs₀ hs₁ hs₂ hs₃ hs₄ hs₅ ha₂ ha₃ hN₀ hN₁ hN₂
  have hb₂ := alg_cyclic_step_bound hs₂ hs₃ hs₄ hs₅ hs₀ hs₁ ha₄ ha₅ hN₁ hN₂ hN₀
  have hb₀ := alg_cyclic_step_bound hs₄ hs₅ hs₀ hs₁ hs₂ hs₃ ha₀ ha₁ hN₂ hN₀ hN₁
  set l₁ := N₂; set l₂ := N₀; set l₃ := N₁
  set t₁ := s₃ / s₀; set t₂ := s₄ / s₁; set t₃ := s₅ / s₂
  have ht₁ : 0 < t₁ := div_pos hs₃ hs₀
  have ht₂ : 0 < t₂ := div_pos hs₄ hs₁
  have ht₃ : 0 < t₃ := div_pos hs₅ hs₂
  have hp1 := am_gm_reciprocal_pair hN₀ hN₁ ht₁ (add_pos hN₂ hN₀) (add_pos hN₁ hN₂)
  have hp2 := am_gm_reciprocal_pair hN₂ hN₀ ht₂ (add_pos hN₀ hN₁) (add_pos hN₁ hN₂)
  have hp3 := am_gm_reciprocal_pair hN₁ hN₂ ht₃ (add_pos hN₀ hN₁) (add_pos hN₂ hN₀)
  have hsum_split :
      N₁ * (N₀ * (s₃ / s₀) + N₂ * (s₂ / s₅)) / (N₂ + N₀) ^ 2 +
      N₂ * (N₁ * (s₅ / s₂) + N₀ * (s₄ / s₁)) / (N₀ + N₁) ^ 2 +
      N₀ * (N₂ * (s₁ / s₄) + N₁ * (s₀ / s₃)) / (N₁ + N₂) ^ 2 =
      (l₂ * l₃ * t₁ / (l₁ + l₂) ^ 2 + l₂ * l₃ * t₁⁻¹ / (l₃ + l₁) ^ 2) +
      (l₁ * l₂ * t₂ / (l₂ + l₃) ^ 2 + l₁ * l₂ * t₂⁻¹ / (l₃ + l₁) ^ 2) +
      (l₃ * l₁ * t₃ / (l₂ + l₃) ^ 2 + l₃ * l₁ * t₃⁻¹ / (l₁ + l₂) ^ 2) := by
    have ht1' : s₀ / s₃ = t₁⁻¹ := by dsimp [t₁]; rw [inv_div]
    have ht2' : s₁ / s₄ = t₂⁻¹ := by dsimp [t₂]; rw [inv_div]
    have ht3' : s₂ / s₅ = t₃⁻¹ := by dsimp [t₃]; rw [inv_div]
    rw [show s₃ / s₀ = t₁ from rfl, show s₄ / s₁ = t₂ from rfl, show s₅ / s₂ = t₃ from rfl,
      ht1', ht2', ht3']
    change l₃ * (l₂ * t₁ + l₁ * t₃⁻¹) / (l₁ + l₂) ^ 2 +
        l₁ * (l₃ * t₃ + l₂ * t₂) / (l₂ + l₃) ^ 2 +
        l₂ * (l₁ * t₂⁻¹ + l₃ * t₁⁻¹) / (l₃ + l₁) ^ 2 = _
    ring
  have h3 := three_frac_ge_three_halves hN₂ hN₀ hN₁
  have h2_rw : 2 * l₂ * l₃ / ((l₁ + l₂) * (l₃ + l₁)) +
      2 * l₃ * l₁ / ((l₂ + l₃) * (l₁ + l₂)) +
      2 * l₁ * l₂ / ((l₃ + l₁) * (l₂ + l₃)) =
      2 * (l₂ * l₃) / ((l₁ + l₂) * (l₃ + l₁)) +
      2 * (l₁ * l₂) / ((l₂ + l₃) * (l₃ + l₁)) +
      2 * (l₃ * l₁) / ((l₂ + l₃) * (l₁ + l₂)) := by ring
  linarith

/-- Positivity of the three Tsintsifas sector denominators `D j` under positive reciprocal radii
`s : Fin 6 → ℝ` satisfying the cyclic discrete convexity condition. -/
theorem tsintsifas_algebra_denom_pos (s : Fin 6 → ℝ) (hs : ∀ k, 0 < s k)
    (hconv : ∀ k : Fin 6, s k ≤ s (k - 1) + s (k + 1)) (j : Fin 3) :
    let a : Fin 6 → ℝ := fun k ↦ s (k - 1) + s (k + 1) - s k
    0 < s (Fin.castAdd 3 j * 2) * a (Fin.castAdd 3 j * 2) +
      s (Fin.castAdd 3 j * 2 + 1) * a (Fin.castAdd 3 j * 2 + 1) := by
  intro a
  set k : Fin 6 := Fin.castAdd 3 j * 2
  have ha0 : 0 ≤ a k := sub_nonneg.mpr (hconv k)
  have ha1 : 0 ≤ a (k + 1) := sub_nonneg.mpr (hconv (k + 1))
  have hk_add : (k + 1) - 1 = k := (by decide : ∀ m : Fin 6, (m + 1) - 1 = m) k
  have hsum : 0 < a k + a (k + 1) := by
    have : a k + a (k + 1) = s (k - 1) + s (k + 1 + 1) := by
      dsimp [a]; rw [hk_add]; ring
    rw [this]
    exact add_pos (hs _) (hs _)
  rcases lt_or_eq_of_le ha0 with h | h <;> nlinarith [hs k, hs (k + 1), ha1]

/-- Core six-parameter algebraic inequality for Tsintsifas's theorem.
For positive reciprocal radii `s : Fin 6 → ℝ` satisfying the cyclic convexity condition
`s k ≤ s (k - 1) + s (k + 1)`, the sum of the truncated sector ratio bounds is at least `3 / 2`. -/
theorem tsintsifas_algebra_ineq (s : Fin 6 → ℝ) (hs : ∀ k, 0 < s k)
    (hconv : ∀ k : Fin 6, s k ≤ s (k - 1) + s (k + 1)) :
    let a : Fin 6 → ℝ := fun k ↦ s (k - 1) + s (k + 1) - s k
    let D : Fin 3 → ℝ := fun j ↦
      s (Fin.castAdd 3 j * 2) * a (Fin.castAdd 3 j * 2) +
        s (Fin.castAdd 3 j * 2 + 1) * a (Fin.castAdd 3 j * 2 + 1)
    let N : Fin 3 → ℝ := fun j ↦ D j - a (Fin.castAdd 3 j * 2) * a (Fin.castAdd 3 j * 2 + 1)
    let T : Fin 3 → ℝ := fun j ↦
      s (Fin.castAdd 3 j * 2) * s (Fin.castAdd 3 j * 2 + 1) * N j /
        (s (Fin.castAdd 3 j * 2 + 3) * s (Fin.castAdd 3 j * 2 + 4) * D j)
    3 / 2 ≤ ∑ j : Fin 3, max 0 (T j) := by
  intro a D N T
  have ha : ∀ k : Fin 6, 0 ≤ a k := fun k ↦ sub_nonneg.mpr (hconv k)
  rw [Fin.sum_univ_three]
  have hT0 : T 0 = s 0 * s 1 * (s 0 * a 0 + s 1 * a 1 - a 0 * a 1) /
      (s 3 * s 4 * (s 0 * a 0 + s 1 * a 1)) := rfl
  have hT1 : T 1 = s 2 * s 3 * (s 2 * a 2 + s 3 * a 3 - a 2 * a 3) /
      (s 5 * s 0 * (s 2 * a 2 + s 3 * a 3)) := rfl
  have hT2 : T 2 = s 4 * s 5 * (s 4 * a 4 + s 5 * a 5 - a 4 * a 5) /
      (s 1 * s 2 * (s 4 * a 4 + s 5 * a 5)) := rfl
  have ha0 : a 0 = s 5 + s 1 - s 0 := rfl
  have ha1 : a 1 = s 0 + s 2 - s 1 := rfl
  have ha2 : a 2 = s 1 + s 3 - s 2 := rfl
  have ha3 : a 3 = s 2 + s 4 - s 3 := rfl
  have ha4 : a 4 = s 3 + s 5 - s 4 := rfl
  have ha5 : a 5 = s 4 + s 0 - s 5 := rfl
  by_cases hN₀ : 0 < s 0 * a 0 + s 1 * a 1 - a 0 * a 1
  · by_cases hN₁ : 0 < s 2 * a 2 + s 3 * a 3 - a 2 * a 3
    · by_cases hN₂ : 0 < s 4 * a 4 + s 5 * a 5 - a 4 * a 5
      · have hcall := alg_case_all_pos (hs 0) (hs 1) (hs 2) (hs 3) (hs 4) (hs 5)
          (ha0 ▸ ha 0) (ha1 ▸ ha 1) (ha2 ▸ ha 2) (ha3 ▸ ha 3) (ha4 ▸ ha 4) (ha5 ▸ ha 5)
          (by simpa [ha0, ha1] using hN₀) (by simpa [ha2, ha3] using hN₁)
          (by simpa [ha4, ha5] using hN₂)
        have hsum_T : 3 / 2 ≤ T 0 + T 1 + T 2 := by
          rw [hT0, hT1, hT2]
          simp only [ha0, ha1, ha2, ha3, ha4, ha5]
          dsimp only at hcall
          exact hcall
        linarith [le_max_right (0 : ℝ) (T 0), le_max_right (0 : ℝ) (T 1),
          le_max_right (0 : ℝ) (T 2)]
      · push Not at hN₂
        have hcall := alg_case_nonpos (hs 4) (hs 5) (hs 0) (hs 1) (hs 2) (hs 3)
          (ha4 ▸ ha 4) (ha5 ▸ ha 5) (ha0 ▸ ha 0) (ha1 ▸ ha 1) (ha2 ▸ ha 2) (ha3 ▸ ha 3)
          (by simpa [ha4, ha5] using hN₂)
        rw [hT0, hT1]
        have hnn : 0 ≤ max 0 (T 2) := le_max_left _ _
        simp only [ha0, ha1, ha2, ha3] at hcall ⊢
        linarith
    · push Not at hN₁
      have hcall := alg_case_nonpos (hs 2) (hs 3) (hs 4) (hs 5) (hs 0) (hs 1)
        (ha2 ▸ ha 2) (ha3 ▸ ha 3) (ha4 ▸ ha 4) (ha5 ▸ ha 5) (ha0 ▸ ha 0) (ha1 ▸ ha 1)
        (by simpa [ha2, ha3] using hN₁)
      rw [hT2, hT0]
      have hnn : 0 ≤ max 0 (T 1) := le_max_left _ _
      simp only [ha0, ha1, ha4, ha5] at hcall ⊢
      linarith
  · push Not at hN₀
    have hcall := alg_case_nonpos (hs 0) (hs 1) (hs 2) (hs 3) (hs 4) (hs 5)
      (ha0 ▸ ha 0) (ha1 ▸ ha 1) (ha2 ▸ ha 2) (ha3 ▸ ha 3) (ha4 ▸ ha 4) (ha5 ▸ ha 5)
      (by simpa [ha0, ha1] using hN₀)
    rw [hT1, hT2]
    have hnn : 0 ≤ max 0 (T 0) := le_max_left _ _
    simp only [ha2, ha3, ha4, ha5] at hcall ⊢
    linarith

/-- Concrete equality witness for `Convex.tsintsifas_algebra_ineq`: taking `s k = 1` for every
`k : Fin 6` yields `T j = 1 / 2` and exact equality `∑ j : Fin 3, max 0 (T j) = 3 / 2`. -/
theorem tsintsifas_algebra_eq_witness :
    let s : Fin 6 → ℝ := fun _ ↦ 1
    let a : Fin 6 → ℝ := fun k ↦ s (k - 1) + s (k + 1) - s k
    let D : Fin 3 → ℝ := fun j ↦
      s (Fin.castAdd 3 j * 2) * a (Fin.castAdd 3 j * 2) +
        s (Fin.castAdd 3 j * 2 + 1) * a (Fin.castAdd 3 j * 2 + 1)
    let N : Fin 3 → ℝ := fun j ↦ D j - a (Fin.castAdd 3 j * 2) * a (Fin.castAdd 3 j * 2 + 1)
    let T : Fin 3 → ℝ := fun j ↦
      s (Fin.castAdd 3 j * 2) * s (Fin.castAdd 3 j * 2 + 1) * N j /
        (s (Fin.castAdd 3 j * 2 + 3) * s (Fin.castAdd 3 j * 2 + 4) * D j)
    ∑ j : Fin 3, max 0 (T j) = 3 / 2 := by
  intro s a D N T
  have hT : ∀ j : Fin 3, T j = 1 / 2 := fun j ↦ by
    dsimp [T, N, D, a, s]
    norm_num
  simp only [Fin.sum_univ_three, hT]
  norm_num

end Algebra

end Convex
