/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.HuberPerspective

/-!
# Extra-Progress Huber Perspective Scalar Recurrences

Scalar descent recurrences of the form `huberPerspective (h t + a t) b ≤ h t - h (t + 1)` arise
whenever a first-order method with unit step-size clipping (such as short-step or line-search
conditional gradient) achieves single-step progress governed by `Optimization.huberPerspective`
augmented by nonnegative extra-progress increments `a t ≥ 0` (e.g. away-step, pairwise,
multi-block, or localized curvature surpluses).

Under standard Lean axioms, this module establishes monotone iterate descent, the step-`0`
half-scale bound `h 1 ≤ b / 2 - a 0`, automatic trapping `h k + a k ≤ b` inside the quadratic
core for every `k ≥ 1`, sharpened `O(1 / t)` upper bounds accumulating linear and quadratic gains
in `a k / h 1`, monotone initial-value relaxations replacing `h 1` by `H ≥ h 1` on
`Finset.Icc 1 (t - 1)` or absorbing the `2 * b / h 1` term into full-horizon extra-progress sums
over `Finset.Icc 1 t` (under `h 1 ≤ H`) and `Finset.Icc 0 t` (under `h 0 ≤ H`), and strict
improvement witnesses.

## Main declarations

* `Optimization.antitone_of_huberPerspective_le_sub`,
  `Optimization.apply_one_le_of_huberPerspective_le_sub`,
  `Optimization.extra_le_half_of_huberPerspective_le_sub`,
  `Optimization.add_le_of_huberPerspective_le_sub`, and
  `Optimization.add_sq_le_mul_sub_of_huberPerspective_le_sub`: monotone descent, initial
  half-scale bound `h 1 ≤ b / 2 - a 0`, extra-progress half-scale bound `a t ≤ b / 2`, automatic
  quadratic-regime trapping `h k + a k ≤ b` (`1 ≤ k`), and quadratic step inequality.
* `Optimization.apply_le_of_huberPerspective_le_sub` and
  `Optimization.apply_le_of_huberPerspective_le_sub_of_le`: `O(1 / t)` inverse-iterate telescoping
  bounds on `Finset.Icc 1 (t - 1)` in terms of `h 1` and any upper bound `H ≥ h 1`.
* `Optimization.apply_le_of_huberPerspective_le_sub_Icc_one` and
  `Optimization.apply_le_of_huberPerspective_le_sub_Icc_zero`: full-horizon `O(1 / t)` relaxations
  summing over `Finset.Icc 1 t` (for `h 1 ≤ H`) and `Finset.Icc 0 t` (for `h 0 ≤ H`) without an
  explicit `2 * b / H` denominator term.
* `Optimization.extraProgress_bound_lt_of_pos` and
  `Optimization.exists_strict_extraProgress_recurrence`: strict rate improvement whenever at least
  one extra-progress increment is positive, together with a concrete strictly positive trajectory.

## References

* Gábor Braun, Jannis Halbey, Sebastian Pokutta, Zev Woodstock, *Flexible block-iterative
  analysis for the Frank-Wolfe algorithm*, arXiv:2409.06931 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace Optimization

/-! ### Monotone descent and automatic quadratic-regime trapping -/

section Trapping

/-- Any sequence `h : ℕ → ℝ` satisfying `huberPerspective (h t + a t) b ≤ h t - h (t + 1)` for all
`t : ℕ` is antitone. -/
theorem antitone_of_huberPerspective_le_sub {h a : ℕ → ℝ} {b : ℝ}
    (hrec : ∀ t, huberPerspective (h t + a t) b ≤ h t - h (t + 1)) : Antitone h :=
  antitone_nat_of_succ_le fun t ↦ by linarith [hrec t, huberPerspective_nonneg (h t + a t) b]

/-- Initial half-scale bound `h 1 ≤ b / 2 - a 0` from the step-`0` recurrence
`huberPerspective (h 0 + a 0) b ≤ h 0 - h 1` when `0 < b`. -/
theorem apply_one_le_of_huberPerspective_le_sub {h a : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hrec : ∀ t, huberPerspective (h t + a t) b ≤ h t - h (t + 1)) : h 1 ≤ b / 2 - a 0 := by
  linarith [hrec 0, sub_div_two_le_huberPerspective hb (h 0 + a 0)]

/-- Per-step extra-progress half-scale bound: if `0 ≤ h (t + 1)` and `0 < b`, then
`huberPerspective (h t + a t) b ≤ h t - h (t + 1)` implies `a t ≤ b / 2`. -/
theorem extra_le_half_of_huberPerspective_le_sub {h a : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hrec : ∀ t, huberPerspective (h t + a t) b ≤ h t - h (t + 1)) {t : ℕ}
    (hht1 : 0 ≤ h (t + 1)) : a t ≤ b / 2 := by
  linarith [hrec t, sub_div_two_le_huberPerspective hb (h t + a t), hht1]

/-- Automatic quadratic-regime trapping: if `0 ≤ h t`, `0 ≤ a t`, `0 < b`, and
`huberPerspective (h t + a t) b ≤ h t - h (t + 1)` for all `t`, then `h k + a k ≤ b` for every
`k ≥ 1`. -/
theorem add_le_of_huberPerspective_le_sub {h a : ℕ → ℝ} {b : ℝ} (hh : ∀ t, 0 ≤ h t)
    (ha : ∀ t, 0 ≤ a t) (hb : 0 < b)
    (hrec : ∀ t, huberPerspective (h t + a t) b ≤ h t - h (t + 1)) {k : ℕ} (hk : 1 ≤ k) :
    h k + a k ≤ b := by
  have hant := antitone_of_huberPerspective_le_sub hrec
  have hh1 : h 1 ≤ b / 2 - a 0 := apply_one_le_of_huberPerspective_le_sub hb hrec
  have hhk : h k ≤ b / 2 := (hant hk).trans (by linarith [ha 0])
  have hak : a k ≤ b / 2 := extra_le_half_of_huberPerspective_le_sub hb hrec (hh (k + 1))
  linarith

/-- Quadratic progress inequality for `k ≥ 1`: under `0 ≤ h t`, `0 ≤ a t`, `0 < b`, and
`huberPerspective (h t + a t) b ≤ h t - h (t + 1)`, one has
`(h k + a k) ^ 2 ≤ 2 * b * (h k - h (k + 1))`. -/
theorem add_sq_le_mul_sub_of_huberPerspective_le_sub {h a : ℕ → ℝ} {b : ℝ} (hh : ∀ t, 0 ≤ h t)
    (ha : ∀ t, 0 ≤ a t) (hb : 0 < b)
    (hrec : ∀ t, huberPerspective (h t + a t) b ≤ h t - h (t + 1)) {k : ℕ} (hk : 1 ≤ k) :
    (h k + a k) ^ 2 ≤ 2 * b * (h k - h (k + 1)) := by
  have htrap : h k + a k ≤ b := add_le_of_huberPerspective_le_sub hh ha hb hrec hk
  have hquad : (h k + a k) ^ 2 / (2 * b) ≤ h k - h (k + 1) := by
    have hpersp := hrec k
    rwa [huberPerspective_of_abs_le hb
      (by rw [abs_of_nonneg (add_nonneg (hh k) (ha k))]; exact htrap)] at hpersp
  have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * b)).1 hquad
  linarith

end Trapping

/-! ### Inverse-iterate telescoping and full-horizon relaxations -/

section RecurrenceRates

private lemma extraProgressTerm_nonneg {x H : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) :
    0 ≤ 2 * x / H + (x / H) ^ 2 :=
  add_nonneg (div_nonneg (mul_nonneg zero_le_two hx) hH) (sq_nonneg _)

private lemma extraProgressTerm_anti {x H₁ H₂ : ℝ} (hx : 0 ≤ x) (hH₁ : 0 < H₁) (hle : H₁ ≤ H₂) :
    2 * x / H₂ + (x / H₂) ^ 2 ≤ 2 * x / H₁ + (x / H₁) ^ 2 := by
  have hH₂_nn : 0 ≤ H₂ := hH₁.le.trans hle
  exact add_le_add
    (div_le_div_of_nonneg_left (mul_nonneg zero_le_two hx) hH₁ hle)
    (pow_le_pow_left₀ (div_nonneg hx hH₂_nn) (div_le_div_of_nonneg_left hx hH₁ hle) 2)

private lemma extraProgressDenom_pos {a : ℕ → ℝ} {b H : ℝ} {t : ℕ} (hb : 0 < b) (hH : 0 ≤ H)
    (ht : 2 ≤ t) (ha : ∀ k ∈ Finset.Icc 1 (t - 1), 0 ≤ a k) :
    0 < (t - 1 : ℝ) + 2 * b / H + ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / H + (a k / H) ^ 2) := by
  have ht1_pos : (0 : ℝ) < (t - 1 : ℝ) := by
    have ht_cast : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.2 ht
    linarith
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / H + (a k / H) ^ 2) :=
    Finset.sum_nonneg fun k hk ↦ extraProgressTerm_nonneg (ha k hk) hH
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg ht1_pos (div_nonneg (by positivity) hH)) hsum_nn

private lemma add_le_sqrt_mul_of_sq_le {b u v a : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ b / 2) (hsq : (u + a) ^ 2 ≤ 2 * b * u) :
    v + a ≤ Real.sqrt (2 * b * v) := by
  set x : ℝ := Real.sqrt u
  set y : ℝ := Real.sqrt v
  set r : ℝ := Real.sqrt (2 * b)
  have hx_sq : x ^ 2 = u := Real.sq_sqrt hu
  have hy_sq : y ^ 2 = v := Real.sq_sqrt (hu.trans huv)
  have hxy : x ≤ y := Real.sqrt_le_sqrt huv
  have h2y_le_r : 2 * y ≤ r :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow, hy_sq]; linarith)
  have hua_le_rx : u + a ≤ r * x := by
    rw [show r * x = Real.sqrt (2 * b * u) from (Real.sqrt_mul (by positivity) u).symm]
    exact Real.le_sqrt_of_sq_le hsq
  have hmono : r * x - x ^ 2 ≤ r * y - y ^ 2 := by
    have hprod : 0 ≤ (y - x) * (r - (x + y)) :=
      mul_nonneg (sub_nonneg.2 hxy) (by linarith)
    linarith [show (r * y - y ^ 2) - (r * x - x ^ 2) = (y - x) * (r - (x + y)) by ring]
  rw [Real.sqrt_mul (by positivity) v]
  linarith

/-- Extra-progress scalar recurrence bound: if `h a : ℕ → ℝ` satisfy `0 ≤ h t`, `0 ≤ a t`,
`0 < b`, and `huberPerspective (h t + a t) b ≤ h t - h (t + 1)` for all `t`, then for every
`t ≥ 2` the iterate `h t` satisfies an inverse-linear bound in `t - 1`, `2 * b / h 1`, and
`∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / h 1 + (a k / h 1) ^ 2)`. -/
theorem apply_le_of_huberPerspective_le_sub {h a : ℕ → ℝ} {b : ℝ} (hh : ∀ t, 0 ≤ h t)
    (ha : ∀ t, 0 ≤ a t) (hb : 0 < b)
    (hrec : ∀ t, huberPerspective (h t + a t) b ≤ h t - h (t + 1)) {t : ℕ} (ht : 2 ≤ t) :
    h t ≤ 2 * b / ((t - 1 : ℝ) + 2 * b / h 1 +
      ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / h 1 + (a k / h 1) ^ 2)) := by
  have hant := antitone_of_huberPerspective_le_sub hrec
  have hden_pos := extraProgressDenom_pos hb (hh 1) ht fun k _ ↦ ha k
  rcases eq_or_lt_of_le (hh t) with hht0 | hht_pos
  · rw [← hht0]; exact div_nonneg (by positivity) hden_pos.le
  · have hh1_pos : 0 < h 1 := hht_pos.trans_le (hant (by omega))
    have hstep : ∀ k ∈ Finset.Icc 1 (t - 1),
        1 + (2 * a k / h 1 + (a k / h 1) ^ 2) ≤ 2 * b / h (k + 1) - 2 * b / h k := by
      intro k hk; rw [Finset.mem_Icc] at hk
      have hhk1_pos : 0 < h (k + 1) := hht_pos.trans_le (hant (by omega))
      have hhk_pos : 0 < h k := hhk1_pos.trans_le (hant (Nat.le_succ k))
      have hhk_le_h1 : h k ≤ h 1 := hant hk.1
      have hhk_succ : h (k + 1) ≤ h k := hant (Nat.le_succ k)
      have hsq_step : (h k + a k) ^ 2 ≤ 2 * b * (h k - h (k + 1)) :=
        add_sq_le_mul_sub_of_huberPerspective_le_sub hh ha hb hrec hk.1
      have hprod_pos : 0 < h k * h (k + 1) := mul_pos hhk_pos hhk1_pos
      have hdiv1 : (h k + a k) ^ 2 / (h k * h (k + 1)) ≤ 2 * b / h (k + 1) - 2 * b / h k := by
        have h1 := div_le_div_of_nonneg_right hsq_step hprod_pos.le
        refine h1.trans_eq ?_
        field_simp [hhk_pos.ne', hhk1_pos.ne']
      have hdiv2 : (h k + a k) ^ 2 / h k ^ 2 ≤ (h k + a k) ^ 2 / (h k * h (k + 1)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hprod_pos (by nlinarith)
      have hexpand : (h k + a k) ^ 2 / h k ^ 2 = 1 + (2 * a k / h k + (a k / h k) ^ 2) := by
        field_simp [hhk_pos.ne']; ring
      have hmono := extraProgressTerm_anti (ha k) hhk_pos hhk_le_h1
      have hlower : 1 + (2 * a k / h 1 + (a k / h 1) ^ 2) ≤ (h k + a k) ^ 2 / h k ^ 2 := by
        rw [hexpand]; linarith
      exact hlower.trans (hdiv2.trans hdiv1)
    have hsum_le := Finset.sum_le_sum hstep
    have htel_aux : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1), (2 * b / h (k + 1) - 2 * b / h k) =
        2 * b / h (m + 2) - 2 * b / h 1 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hins : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), ih]; ring
    have htel : ∑ k ∈ Finset.Icc 1 (t - 1), (2 * b / h (k + 1) - 2 * b / h k) =
        2 * b / h t - 2 * b / h 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩; exact htel_aux m
    have hones : ∑ _k ∈ Finset.Icc 1 (t - 1), (1 : ℝ) = (t - 1 : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
        show t - 1 + 1 - 1 = t - 1 by omega, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    rw [Finset.sum_add_distrib, hones, htel] at hsum_le
    have hbound : (t - 1 : ℝ) + 2 * b / h 1 +
        ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / h 1 + (a k / h 1) ^ 2) ≤ 2 * b / h t := by
      linarith
    exact (le_div_iff₀' hden_pos).2 <| by
      have hmul := mul_le_mul_of_nonneg_right hbound hht_pos.le
      rwa [div_mul_cancel₀ _ hht_pos.ne'] at hmul

/-- Monotone upper-bound relaxation on `Finset.Icc 1 (t - 1)`: under the hypotheses of
`apply_le_of_huberPerspective_le_sub`, if `h 1 ≤ H`, then for every `t ≥ 2` the iterate `h t`
is bounded above with `h 1` replaced by `H`. -/
theorem apply_le_of_huberPerspective_le_sub_of_le {h a : ℕ → ℝ} {b H : ℝ}
    (hh : ∀ t, 0 ≤ h t) (ha : ∀ t, 0 ≤ a t) (hb : 0 < b)
    (hrec : ∀ t, huberPerspective (h t + a t) b ≤ h t - h (t + 1)) (hH : h 1 ≤ H)
    {t : ℕ} (ht : 2 ≤ t) :
    h t ≤ 2 * b / ((t - 1 : ℝ) + 2 * b / H +
      ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / H + (a k / H) ^ 2)) := by
  have hH_nn : 0 ≤ H := (hh 1).trans hH
  have hdenH_pos := extraProgressDenom_pos hb hH_nn ht fun k _ ↦ ha k
  rcases eq_or_lt_of_le (hh 1) with hh1_zero | hh1_pos
  · have hant := antitone_of_huberPerspective_le_sub hrec
    have hht_zero : h t = 0 :=
      le_antisymm ((hant (by omega : 1 ≤ t)).trans hh1_zero.symm.le) (hh t)
    rw [hht_zero]; exact div_nonneg (by positivity) hdenH_pos.le
  · refine (apply_le_of_huberPerspective_le_sub hh ha hb hrec ht).trans
      (div_le_div_of_nonneg_left (by positivity) hdenH_pos ?_)
    have h2b : 2 * b / H ≤ 2 * b / h 1 := div_le_div_of_nonneg_left (by positivity) hh1_pos hH
    have hsum_le : ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / H + (a k / H) ^ 2) ≤
        ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / h 1 + (a k / h 1) ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ extraProgressTerm_anti (ha k) hh1_pos hH
    linarith

/-- Full-horizon `Finset.Icc 1 t` relaxation under `h 1 ≤ H`: if `0 ≤ h t`, `0 ≤ a t`, `0 < b`,
`huberPerspective (h t + a t) b ≤ h t - h (t + 1)` for all `t`, and `h 1 ≤ H`, then for every
`t ≥ 2`,
`h t ≤ 2 * b / ((t - 1) + ∑ k ∈ Finset.Icc 1 t, (2 * a k / H + (a k / H) ^ 2))`. -/
theorem apply_le_of_huberPerspective_le_sub_Icc_one {h a : ℕ → ℝ} {b H : ℝ}
    (hh : ∀ t, 0 ≤ h t) (ha : ∀ t, 0 ≤ a t) (hb : 0 < b)
    (hrec : ∀ t, huberPerspective (h t + a t) b ≤ h t - h (t + 1)) (hH : h 1 ≤ H)
    {t : ℕ} (ht : 2 ≤ t) :
    h t ≤ 2 * b / ((t - 1 : ℝ) + ∑ k ∈ Finset.Icc 1 t, (2 * a k / H + (a k / H) ^ 2)) := by
  have hH_nn : 0 ≤ H := (hh 1).trans hH
  have ht1_pos : (0 : ℝ) < (t - 1 : ℝ) := by
    have ht_cast : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.2 ht
    linarith
  have hden_pos : 0 < (t - 1 : ℝ) + ∑ k ∈ Finset.Icc 1 t, (2 * a k / H + (a k / H) ^ 2) :=
    add_pos_of_pos_of_nonneg ht1_pos
      (Finset.sum_nonneg fun k _ ↦ extraProgressTerm_nonneg (ha k) hH_nn)
  rcases eq_or_lt_of_le (hh t) with hht0 | hht_pos
  · rw [← hht0]; exact div_nonneg (by positivity) hden_pos.le
  · have hant := antitone_of_huberPerspective_le_sub hrec
    have hht_le_h1 : h t ≤ h 1 := hant (by omega : 1 ≤ t)
    have hh1_pos : 0 < h 1 := hht_pos.trans_le hht_le_h1
    have hH_pos : 0 < H := hh1_pos.trans_le hH
    have hh1_half : h 1 ≤ b / 2 :=
      (apply_one_le_of_huberPerspective_le_sub hb hrec).trans (by linarith [ha 0])
    have hsq_t : (h t + a t) ^ 2 ≤ 2 * b * h t :=
      (add_sq_le_mul_sub_of_huberPerspective_le_sub hh ha hb hrec (by omega : 1 ≤ t)).trans
        (by nlinarith [hh (t + 1)])
    have hterm_t : 2 * a t / H + (a t / H) ^ 2 ≤ 2 * b / h 1 := by
      rcases le_or_gt H (b / 2) with hH_half | hH_gt
      · have hHa : H + a t ≤ Real.sqrt (2 * b * H) :=
          add_le_sqrt_mul_of_sq_le hb hht_pos.le (hht_le_h1.trans hH) hH_half hsq_t
        have hHa_sq : (H + a t) ^ 2 ≤ 2 * b * H := by
          calc
            (H + a t) ^ 2 ≤ (Real.sqrt (2 * b * H)) ^ 2 :=
              pow_le_pow_left₀ (add_nonneg hH_pos.le (ha t)) hHa 2
            _ = 2 * b * H := Real.sq_sqrt (by positivity)
        have hdivH : 1 + (2 * a t / H + (a t / H) ^ 2) ≤ 2 * b / H := by
          have h1 := div_le_div_of_nonneg_right hHa_sq (sq_pos_of_pos hH_pos).le
          have h2 : (H + a t) ^ 2 / H ^ 2 = 1 + (2 * a t / H + (a t / H) ^ 2) := by
            field_simp [hH_pos.ne']; ring
          have h3 : 2 * b * H / H ^ 2 = 2 * b / H := by field_simp [hH_pos.ne']
          rwa [h2, h3] at h1
        have h2b : 2 * b / H ≤ 2 * b / h 1 :=
          div_le_div_of_nonneg_left (by positivity) hh1_pos hH
        linarith
      · have hat_half : a t ≤ b / 2 :=
          extra_le_half_of_huberPerspective_le_sub hb hrec (hh (t + 1))
        have hat_div : a t / H ≤ 1 := (div_le_one hH_pos).2 (hat_half.trans hH_gt.le)
        have hat_sq : (a t / H) ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (div_nonneg (ha t) hH_pos.le) hat_div 2
        have h4_le : 4 ≤ 2 * b / h 1 := (le_div_iff₀ hh1_pos).2 (by linarith)
        linarith [show 2 * a t / H = 2 * (a t / H) by ring]
    have hIcc_split : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have ht_notMem : t ∉ Finset.Icc 1 (t - 1) := by simp only [Finset.mem_Icc]; omega
    have hsum_le : ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / H + (a k / H) ^ 2) ≤
        ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / h 1 + (a k / h 1) ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ extraProgressTerm_anti (ha k) hh1_pos hH
    refine (apply_le_of_huberPerspective_le_sub hh ha hb hrec ht).trans
      (div_le_div_of_nonneg_left (by positivity) hden_pos ?_)
    rw [hIcc_split, Finset.sum_insert ht_notMem]
    linarith

/-- Full-horizon `Finset.Icc 0 t` relaxation under `h 0 ≤ H`: if `0 ≤ h t`, `0 ≤ a t`, `0 < b`,
`huberPerspective (h t + a t) b ≤ h t - h (t + 1)` for all `t`, and `h 0 ≤ H`, then for every
`t ≥ 2`,
`h t ≤ 2 * b / (t + ∑ k ∈ Finset.Icc 0 t, (2 * a k / H + (a k / H) ^ 2))`. -/
theorem apply_le_of_huberPerspective_le_sub_Icc_zero {h a : ℕ → ℝ} {b H : ℝ}
    (hh : ∀ t, 0 ≤ h t) (ha : ∀ t, 0 ≤ a t) (hb : 0 < b)
    (hrec : ∀ t, huberPerspective (h t + a t) b ≤ h t - h (t + 1)) (hH : h 0 ≤ H)
    {t : ℕ} (ht : 2 ≤ t) :
    h t ≤ 2 * b / ((t : ℝ) + ∑ k ∈ Finset.Icc 0 t, (2 * a k / H + (a k / H) ^ 2)) := by
  have hH_nn : 0 ≤ H := (hh 0).trans hH
  have ht_cast : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.2 ht
  have hden_pos : 0 < (t : ℝ) + ∑ k ∈ Finset.Icc 0 t, (2 * a k / H + (a k / H) ^ 2) :=
    add_pos_of_pos_of_nonneg (by linarith)
      (Finset.sum_nonneg fun k _ ↦ extraProgressTerm_nonneg (ha k) hH_nn)
  rcases eq_or_lt_of_le (hh t) with hht0 | hht_pos
  · rw [← hht0]; exact div_nonneg (by positivity) hden_pos.le
  · have hant := antitone_of_huberPerspective_le_sub hrec
    have hht_le_h1 : h t ≤ h 1 := hant (by omega : 1 ≤ t)
    have hh1_le_h0 : h 1 ≤ h 0 := hant (Nat.zero_le 1)
    have hh1_pos : 0 < h 1 := hht_pos.trans_le hht_le_h1
    have hh0_pos : 0 < h 0 := hh1_pos.trans_le hh1_le_h0
    have hh1_half : h 1 ≤ b / 2 :=
      (apply_one_le_of_huberPerspective_le_sub hb hrec).trans (by linarith [ha 0])
    have h0t_sq : (h 0 + a 0) ^ 2 + (h 0 + a t) ^ 2 ≤ (1 + 2 * b / h 1) * h 0 ^ 2 := by
      by_cases h0_le : h 0 + a 0 ≤ b
      · have h0_quad : (h 0 + a 0) ^ 2 ≤ 2 * b * (h 0 - h 1) := by
          have hpersp := hrec 0
          rw [huberPerspective_of_abs_le hb
            (by rw [abs_of_nonneg (add_nonneg (hh 0) (ha 0))]; exact h0_le)] at hpersp
          have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * b)).1 hpersp
          linarith
        have hsq_t : (h t + a t) ^ 2 ≤ 2 * b * h t :=
          (add_sq_le_mul_sub_of_huberPerspective_le_sub hh ha hb hrec (by omega : 1 ≤ t)).trans
            (by nlinarith [hh (t + 1)])
        have hh1_at : h 1 + a t ≤ Real.sqrt (2 * b * h 1) :=
          add_le_sqrt_mul_of_sq_le hb hht_pos.le hht_le_h1 hh1_half hsq_t
        set d : ℝ := h 0 - h 1
        set s : ℝ := Real.sqrt (2 * b * h 1)
        have hd_nn : 0 ≤ d := sub_nonneg.2 hh1_le_h0
        have hs_sq : s ^ 2 = 2 * b * h 1 := Real.sq_sqrt (by positivity)
        have hs_le_b : s ≤ b := by
          rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_le_sqrt (by nlinarith)
        have hh0_at_sq : (h 0 + a t) ^ 2 ≤ (d + s) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg hh0_pos.le (ha t)) (by linarith) 2
        have hds_le : (d + s) ^ 2 ≤ d ^ 2 + 2 * b * d + 2 * b * h 1 := by
          have h2ds : 2 * d * s ≤ 2 * b * d := by
            have h1 := mul_le_mul_of_nonneg_left hs_le_b (mul_nonneg zero_le_two hd_nn)
            linarith
          calc
            (d + s) ^ 2 = d ^ 2 + 2 * d * s + s ^ 2 := by ring
            _ = d ^ 2 + 2 * d * s + 2 * b * h 1 := by rw [hs_sq]
            _ ≤ d ^ 2 + 2 * b * d + 2 * b * h 1 := by linarith
        have hsum_num : (h 0 + a 0) ^ 2 + (h 0 + a t) ^ 2 ≤ 4 * b * d + 2 * b * h 1 + d ^ 2 := by
          linarith
        have hpoly : h 1 * (4 * b * d + 2 * b * h 1 + d ^ 2) ≤
            (h 1 + 2 * b) * (h 1 + d) ^ 2 := by
          have hid : (h 1 + 2 * b) * (h 1 + d) ^ 2 -
              h 1 * (4 * b * d + 2 * b * h 1 + d ^ 2) =
              h 1 * (h 1 + d) ^ 2 + (2 * b - h 1) * d ^ 2 := by ring
          have hnn : 0 ≤ h 1 * (h 1 + d) ^ 2 + (2 * b - h 1) * d ^ 2 :=
            add_nonneg (mul_nonneg hh1_pos.le (sq_nonneg _))
              (mul_nonneg (by linarith) (sq_nonneg _))
          linarith
        have hmul_le : h 1 * ((h 0 + a 0) ^ 2 + (h 0 + a t) ^ 2) ≤
            h 1 * ((1 + 2 * b / h 1) * h 0 ^ 2) := by
          refine (mul_le_mul_of_nonneg_left hsum_num hh1_pos.le).trans (hpoly.trans_eq ?_)
          have hh0_eq : h 1 + d = h 0 := by ring
          rw [hh0_eq]; field_simp [hh1_pos.ne']
        exact le_of_mul_le_mul_left hmul_le hh1_pos
      · push Not at h0_le
        have ha0_le : a 0 ≤ b / 2 - h 1 := by
          linarith [apply_one_le_of_huberPerspective_le_sub hb hrec]
        have hh0_gt : b / 2 + h 1 < h 0 := by linarith
        have hat_le : a t ≤ b / 2 :=
          extra_le_half_of_huberPerspective_le_sub hb hrec (hh (t + 1))
        set u : ℝ := b / 2 - h 1 with hu_def
        set e : ℝ := h 0 - (b / 2 + h 1) with he_def
        have hu_nn : 0 ≤ u := sub_nonneg.2 hh1_half
        have he_nn : 0 ≤ e := sub_nonneg.2 hh0_gt.le
        have h0a0_sq : (h 0 + a 0) ^ 2 ≤ (2 * h 1 + 2 * u + e) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg hh0_pos.le (ha 0)) (by linarith [hu_def, he_def]) 2
        have h0at_sq : (h 0 + a t) ^ 2 ≤ (3 * h 1 + 2 * u + e) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg hh0_pos.le (ha t)) (by linarith [hu_def, he_def]) 2
        have hpoly : h 1 * ((2 * h 1 + 2 * u + e) ^ 2 + (3 * h 1 + 2 * u + e) ^ 2) ≤
            (5 * h 1 + 4 * u) * (2 * h 1 + u + e) ^ 2 := by
          have hid : (5 * h 1 + 4 * u) * (2 * h 1 + u + e) ^ 2 -
              h 1 * ((2 * h 1 + 2 * u + e) ^ 2 + (3 * h 1 + 2 * u + e) ^ 2) =
              7 * h 1 ^ 3 + 16 * h 1 ^ 2 * u + 13 * h 1 * u ^ 2 + 4 * u ^ 3 +
                10 * h 1 ^ 2 * e + 18 * h 1 * u * e + 8 * u ^ 2 * e +
                3 * h 1 * e ^ 2 + 4 * u * e ^ 2 := by ring
          have hnn : 0 ≤ 7 * h 1 ^ 3 + 16 * h 1 ^ 2 * u + 13 * h 1 * u ^ 2 + 4 * u ^ 3 +
              10 * h 1 ^ 2 * e + 18 * h 1 * u * e + 8 * u ^ 2 * e +
              3 * h 1 * e ^ 2 + 4 * u * e ^ 2 := by positivity
          linarith
        have hmul_le : h 1 * ((h 0 + a 0) ^ 2 + (h 0 + a t) ^ 2) ≤
            h 1 * ((1 + 2 * b / h 1) * h 0 ^ 2) := by
          refine (mul_le_mul_of_nonneg_left (add_le_add h0a0_sq h0at_sq) hh1_pos.le).trans
            (hpoly.trans_eq ?_)
          have hb_eq : 2 * b = 4 * h 1 + 4 * u := by linarith [hu_def]
          have hh0_eq : h 0 = 2 * h 1 + u + e := by linarith [hu_def, he_def]
          rw [hb_eq, hh0_eq]; field_simp [hh1_pos.ne']; ring
        exact le_of_mul_le_mul_left hmul_le hh1_pos
    have h0t_div :
        1 + (2 * a 0 / h 0 + (a 0 / h 0) ^ 2) + (2 * a t / h 0 + (a t / h 0) ^ 2) ≤
          2 * b / h 1 := by
      have h1 := div_le_div_of_nonneg_right h0t_sq (sq_pos_of_pos hh0_pos).le
      have hlhs :
          ((h 0 + a 0) ^ 2 + (h 0 + a t) ^ 2) / h 0 ^ 2 =
            2 + (2 * a 0 / h 0 + (a 0 / h 0) ^ 2) + (2 * a t / h 0 + (a t / h 0) ^ 2) := by
        field_simp [hh0_pos.ne']; ring
      have hrhs : (1 + 2 * b / h 1) * h 0 ^ 2 / h 0 ^ 2 = 1 + 2 * b / h 1 :=
        mul_div_cancel_right₀ _ (sq_pos_of_pos hh0_pos).ne'
      rw [hlhs, hrhs] at h1
      linarith
    have h0_anti := extraProgressTerm_anti (ha 0) hh0_pos hH
    have ht_anti := extraProgressTerm_anti (ha t) hh0_pos hH
    have hsum_le : ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / H + (a k / H) ^ 2) ≤
        ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / h 1 + (a k / h 1) ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ extraProgressTerm_anti (ha k) hh1_pos (hh1_le_h0.trans hH)
    have hIcc_split : Finset.Icc 0 t = insert 0 (insert t (Finset.Icc 1 (t - 1))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0_notMem : (0 : ℕ) ∉ insert t (Finset.Icc 1 (t - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have ht_notMem : t ∉ Finset.Icc 1 (t - 1) := by simp only [Finset.mem_Icc]; omega
    refine (apply_le_of_huberPerspective_le_sub hh ha hb hrec ht).trans
      (div_le_div_of_nonneg_left (by positivity) hden_pos ?_)
    rw [hIcc_split, Finset.sum_insert h0_notMem, Finset.sum_insert ht_notMem]
    linarith

end RecurrenceRates

/-! ### Strict improvement and concrete trajectory witnesses -/

section Witnesses

/-- Strict improvement of the extra-progress upper bound over the baseline `O(1 / t)` bound
whenever at least one extra-progress increment `a k` (`1 ≤ k ≤ t - 1`) is strictly positive. -/
theorem extraProgress_bound_lt_of_pos {a : ℕ → ℝ} {b H : ℝ} {t : ℕ} (hb : 0 < b) (hH : 0 < H)
    (ht : 2 ≤ t) (ha : ∀ k ∈ Finset.Icc 1 (t - 1), 0 ≤ a k)
    (hpos : ∃ k ∈ Finset.Icc 1 (t - 1), 0 < a k) :
    2 * b /
        ((t - 1 : ℝ) + 2 * b / H +
          ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / H + (a k / H) ^ 2)) <
      2 * b / ((t - 1 : ℝ) + 2 * b / H) := by
  obtain ⟨k₀, hk₀, hak₀⟩ := hpos
  have ht1_pos : (0 : ℝ) < (t - 1 : ℝ) := by
    have ht_cast : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.2 ht
    linarith
  have hbase_pos : 0 < (t - 1 : ℝ) + 2 * b / H := by positivity
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 (t - 1), (2 * a k / H + (a k / H) ^ 2) :=
    Finset.sum_pos'
      (fun k hk ↦ extraProgressTerm_nonneg (ha k hk) hH.le)
      ⟨k₀, hk₀, by positivity⟩
  exact div_lt_div_of_pos_left (by positivity) hbase_pos (by linarith)

/-- Concrete strictly positive trajectory `(h, a)` satisfying the Huber perspective recurrence at
`b = 2` with `0 < a 1 = 1 / 2`, where the step-`2` extra-progress upper bound `16 / 25` is
strictly smaller than both the exact zero-extra-progress iterate `3 / 4` and the baseline upper
bound `4 / 5`. -/
theorem exists_strict_extraProgress_recurrence :
    ∃ h a : ℕ → ℝ, (∀ t, 0 < h t) ∧ (∀ t, 0 ≤ a t) ∧ 0 < a 1 ∧
      (∀ t, huberPerspective (h t + a t) 2 = h t - h (t + 1)) ∧ h 1 = 1 ∧ h 2 = 7 / 16 ∧
      2 * (2 : ℝ) / ((2 - 1 : ℝ) + 2 * 2 / h 1 +
        ∑ k ∈ Finset.Icc 1 (2 - 1), (2 * a k / h 1 + (a k / h 1) ^ 2)) = 16 / 25 ∧
      16 / 25 < 1 - huberPerspective 1 2 ∧
      1 - huberPerspective 1 2 < 2 * (2 : ℝ) / ((2 - 1 : ℝ) + 2 * 2 / h 1) := by
  let a : ℕ → ℝ := fun t ↦ if t = 1 then 1 / 2 else 0
  let h : ℕ → ℝ := fun t ↦ Nat.rec 2 (fun k hk ↦ hk - huberPerspective (hk + a k) 2) t
  have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ by dsimp [a]; split_ifs <;> norm_num
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = 1 / 2 := by simp [a]
  have hh0 : h 0 = 2 := rfl
  have hh1 : h 1 = 1 := by
    change 2 - huberPerspective (2 + a 0) 2 = 1
    rw [ha0, add_zero, huberPerspective_self_pos (by norm_num)]; norm_num
  have hh2 : h 2 = 7 / 16 := by
    change h 1 - huberPerspective (h 1 + a 1) 2 = 7 / 16
    rw [hh1, ha1, huberPerspective_of_abs_le (by norm_num) (by norm_num)]; norm_num
  have hh_bounds : ∀ t, 0 < h t ∧ h t ≤ 2 := by
    intro t; induction t with
    | zero => exact ⟨by rw [hh0]; norm_num, by rw [hh0]⟩
    | succ k ih =>
      rcases k with _ | _ | m
      · change 0 < h 1 ∧ h 1 ≤ 2; rw [hh1]; norm_num
      · change 0 < h 2 ∧ h 2 ≤ 2; rw [hh2]; norm_num
      · have ham : a (m + 2) = 0 := by simp [a]
        change 0 < h (m + 2) - huberPerspective (h (m + 2) + a (m + 2)) 2 ∧
          h (m + 2) - huberPerspective (h (m + 2) + a (m + 2)) 2 ≤ 2
        rw [ham, add_zero, huberPerspective_of_abs_le (by norm_num)
          (by rw [abs_of_pos ih.1]; exact ih.2)]
        rcases ih with ⟨hm_pos, hm_le⟩
        have hstep_eq :
            h (m + 2) - h (m + 2) ^ 2 / (2 * 2) = h (m + 2) * (4 - h (m + 2)) / 4 := by ring
        rw [hstep_eq]
        exact ⟨div_pos (mul_pos hm_pos (by linarith)) (by norm_num), by nlinarith⟩
  have hrec : ∀ t, huberPerspective (h t + a t) 2 = h t - h (t + 1) := fun t ↦ by
    change huberPerspective (h t + a t) 2 = h t - (h t - huberPerspective (h t + a t) 2); ring
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := rfl
  have hbase : huberPerspective 1 2 = 1 / 4 := by
    rw [huberPerspective_of_abs_le (by norm_num) (by norm_num)]; norm_num
  refine ⟨h, a, fun t ↦ (hh_bounds t).1, ha_nn, by rw [ha1]; norm_num, hrec, hh1, hh2, ?_, ?_, ?_⟩
  · rw [hIcc, Finset.sum_singleton, hh1, ha1]; norm_num
  · rw [hbase]; norm_num
  · rw [hbase, hh1]; norm_num

end Witnesses

end Optimization
