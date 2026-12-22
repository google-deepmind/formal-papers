module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Cubic Jury / Schur–Cohn Criterion and Real-Root Escape

This module establishes the exact algebraic Jury (Schur–Cohn) stability criterion for monic real
cubic polynomials $p(z) = z^3 + a_2 z^2 + a_1 z + a_0$ together with intermediate-value real-root
escape outside $[-1, 1]$:

1. **Exact real cubic Jury criterion** (`Dynamics.cubic_roots_norm_lt_one_iff_jury`,
   `Dynamics.cubic_roots_norm_lt_one_of_jury`, `Dynamics.cubic_roots_norm_lt_one_iff_jury_abs`): all
   complex roots of $z^3 + a_2 z^2 + a_1 z + a_0$ lie strictly inside the open unit disk if and
   only if $1 + a_2 + a_1 + a_0 > 0$, $-1 + a_2 - a_1 + a_0 < 0$, $|a_0| < 1$, and
   $1 - a_0^2 + a_0 a_2 - a_1 > 0$ (equivalently $|a_0 a_2 - a_1| < 1 - a_0^2$).
2. **Real-root escape outside $[-1, 1]$**
   (`Dynamics.exists_real_root_lt_neg_one_of_cubic_eval_neg_one_pos`,
   `Dynamics.exists_real_root_gt_one_of_cubic_eval_one_neg`): if $p(-1) > 0$, then $p$ admits a
   real root $r < -1$; if $p(1) < 0$, then $p$ admits a real root $r > 1$.
3. **Domain-authentic witnesses**: `Dynamics.cubic_roots_norm_lt_one_halfX` and
   `Dynamics.exists_real_root_lt_neg_one_twoX`.

## Main declarations

- `Dynamics.cubic_roots_norm_lt_one_iff_jury`
- `Dynamics.cubic_roots_norm_lt_one_of_jury`
- `Dynamics.cubic_roots_norm_lt_one_iff_jury_abs`
- `Dynamics.exists_real_root_lt_neg_one_of_cubic_eval_neg_one_pos`
- `Dynamics.exists_real_root_gt_one_of_cubic_eval_one_neg`
- `Dynamics.cubic_roots_norm_lt_one_halfX`
- `Dynamics.exists_real_root_lt_neg_one_twoX`

## References

* Luis Sanz, Rafael Bravo de la Parra, Marcos Marvá, Eva Sánchez, *Non-linear population
  discrete models with two time scales: re-scaling of part of the slow process*,
  arXiv:2402.04803 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

section RealCubicJury

private lemma exists_real_root_cubic (a₂ a₁ a₀ : ℝ) :
    ∃ r : ℝ, r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ = 0 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  let M : ℝ := max 1 (|a₂| + |a₁| + |a₀| + 1)
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_gt : |a₂| + |a₁| + |a₀| < M := by
    have : |a₂| + |a₁| + |a₀| + 1 ≤ M := le_max_right _ _
    linarith
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  have hneg : f (-M) ≤ 0 := by
    have h1 : a₂ * (-M) ^ 2 ≤ |a₂| * M ^ 2 := by
      rw [neg_sq]
      exact mul_le_mul_of_nonneg_right (le_abs_self a₂) (sq_nonneg M)
    have h2 : a₁ * (-M) ≤ |a₁| * M ^ 2 := by
      calc a₁ * (-M) ≤ |a₁ * (-M)| := le_abs_self _
        _ = |a₁| * M := by rw [abs_mul, abs_neg, abs_of_pos hM_pos]
        _ ≤ |a₁| * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg a₁)
    have h3 : a₀ ≤ |a₀| * M ^ 2 :=
      (le_abs_self a₀).trans (le_mul_of_one_le_right (abs_nonneg a₀) (one_le_pow₀ hM_ge_one))
    dsimp only [f]
    have hcube : (-M) ^ 3 = -(M * M ^ 2) := by ring
    rw [hcube]
    nlinarith [sq_nonneg M]
  have hpos : 0 ≤ f M := by
    have h1 : -(|a₂| * M ^ 2) ≤ a₂ * M ^ 2 :=
      (neg_mul |a₂| (M ^ 2)).symm.trans_le
        (mul_le_mul_of_nonneg_right (neg_abs_le a₂) (sq_nonneg M))
    have h2 : -(|a₁| * M ^ 2) ≤ a₁ * M := by
      have hab : -(a₁ * M) ≤ |a₁| * M ^ 2 := by
        calc -(a₁ * M) ≤ |a₁ * M| := neg_le_abs _
          _ = |a₁| * M := by rw [abs_mul, abs_of_pos hM_pos]
          _ ≤ |a₁| * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg a₁)
      linarith
    have h3 : -(|a₀| * M ^ 2) ≤ a₀ := by
      have : -a₀ ≤ |a₀| * M ^ 2 :=
        (neg_le_abs a₀).trans (le_mul_of_one_le_right (abs_nonneg a₀) (one_le_pow₀ hM_ge_one))
      linarith
    dsimp only [f]
    have hcube : M ^ 3 = M * M ^ 2 := by ring
    rw [hcube]
    nlinarith [sq_nonneg M]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f (-M)) (f M) := ⟨hneg, hpos⟩
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hf_cont.continuousOn h0_mem
  exact ⟨r, hr⟩

private lemma cubic_real_factor_three_real_case {r w₁ w₂ : ℝ}
    (hp1 : 0 < (1 - r) * (1 - w₁) * (1 - w₂))
    (hpm1 : 0 < (1 + r) * (1 + w₁) * (1 + w₂))
    (hprod : |r * w₁ * w₂| < 1)
    (hjury : 0 < (1 - w₁ * w₂) * (1 - r * w₁) * (1 - r * w₂)) :
    |r| < 1 ∧ |w₁| < 1 ∧ |w₂| < 1 := by
  have hne1 : ∀ x ∈ ({r, w₁, w₂} : Set ℝ), |x| ≠ 1 := by
    rintro x (rfl | rfl | rfl) hx
    · rcases abs_eq (zero_le_one' ℝ) |>.mp hx with rfl | rfl
      · norm_num at hp1
      · norm_num at hpm1
    · rcases abs_eq (zero_le_one' ℝ) |>.mp hx with rfl | rfl
      · norm_num at hp1
      · norm_num at hpm1
    · rcases abs_eq (zero_le_one' ℝ) |>.mp hx with rfl | rfl
      · norm_num at hp1
      · norm_num at hpm1
  have hr_ne : |r| ≠ 1 := hne1 r (by simp)
  have hw1_ne : |w₁| ≠ 1 := hne1 w₁ (by simp)
  have hw2_ne : |w₂| ≠ 1 := hne1 w₂ (by simp)
  have hprod' : |r| * |w₁| * |w₂| < 1 := by rwa [abs_mul, abs_mul] at hprod
  have htwo_contradict : ∀ a b c : ℝ,
      0 < (1 - a) * (1 - b) * (1 - c) →
      0 < (1 + a) * (1 + b) * (1 + c) →
      |a| * |b| * |c| < 1 →
      0 < (1 - b * c) * (1 - a * b) * (1 - a * c) →
      |a| < 1 → 1 < |b| → 1 < |c| → False := by
    intro a b c h1 h2 h3 h4 ha hb hc
    have ha1 : 0 < 1 - a := by linarith [(abs_lt.mp ha).2]
    have ha2 : 0 < 1 + a := by linarith [(abs_lt.mp ha).1]
    have hbc1 : 0 < (1 - b) * (1 - c) := by nlinarith
    have hbc2 : 0 < (1 + b) * (1 + c) := by nlinarith
    have hbc_gt : 1 < b * c := by
      rcases lt_abs.mp hb with hb_gt | hb_lt <;> rcases lt_abs.mp hc with hc_gt | hc_lt
      · nlinarith
      · exfalso; nlinarith
      · exfalso; nlinarith
      · nlinarith
    have hab_lt : |a * b| < 1 := by
      rw [abs_mul]
      have : |a| * |b| * |c| < 1 * |c| := h3.trans (by linarith)
      exact lt_of_mul_lt_mul_right this (by linarith)
    have hac_lt : |a * c| < 1 := by
      rw [abs_mul]
      have : |a| * |c| * |b| < 1 * |b| := by linarith
      exact lt_of_mul_lt_mul_right this (by linarith)
    have h1ab : 0 < 1 - a * b := by linarith [(abs_lt.mp hab_lt).2]
    have h1ac : 0 < 1 - a * c := by linarith [(abs_lt.mp hac_lt).2]
    have hneg : (1 - b * c) * (1 - a * b) * (1 - a * c) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) h1ab) h1ac
    linarith
  have hone_contradict : ∀ a b c : ℝ,
      0 < (1 - a) * (1 - b) * (1 - c) →
      0 < (1 + a) * (1 + b) * (1 + c) →
      1 < |a| → |b| < 1 → |c| < 1 → False := by
    intro a b c h1 h2 ha hb hc
    have hb1 : 0 < 1 - b := by linarith [(abs_lt.mp hb).2]
    have hc1 : 0 < 1 - c := by linarith [(abs_lt.mp hc).2]
    have hb2 : 0 < 1 + b := by linarith [(abs_lt.mp hb).1]
    have hc2 : 0 < 1 + c := by linarith [(abs_lt.mp hc).1]
    rcases lt_abs.mp ha with ha_gt | ha_lt
    · exact absurd h1
        (not_lt_of_gt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hb1) hc1))
    · exact absurd h2
        (not_lt_of_gt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hb2) hc2))
  rcases lt_or_gt_of_ne hr_ne with hr | hr <;>
    rcases lt_or_gt_of_ne hw1_ne with hw1 | hw1 <;>
    rcases lt_or_gt_of_ne hw2_ne with hw2 | hw2
  · exact ⟨hr, hw1, hw2⟩
  · exact False.elim (hone_contradict w₂ r w₁ (by linarith) (by linarith) hw2 hr hw1)
  · exact False.elim (hone_contradict w₁ r w₂ (by linarith) (by linarith) hw1 hr hw2)
  · exact False.elim (htwo_contradict r w₁ w₂ hp1 hpm1 hprod' hjury hr hw1 hw2)
  · exact False.elim (hone_contradict r w₁ w₂ hp1 hpm1 hr hw1 hw2)
  · exact False.elim (htwo_contradict w₁ r w₂ (by linarith) (by linarith)
      (by linarith) (by linarith) hw1 hr hw2)
  · exact False.elim (htwo_contradict w₂ r w₁ (by linarith) (by linarith)
      (by linarith) (by linarith) hw2 hr hw1)
  · exfalso
    have h1 : 1 < |r| * |w₁| := by nlinarith
    have h2 : 1 < |r| * |w₁| * |w₂| := by nlinarith
    linarith

private lemma cubic_roots_norm_lt_one_iff_jury_complex_branch {a₂ a₁ a₀ r B C : ℝ}
    (ha0 : a₀ = -(r * C))
    (hfactor : ∀ z : ℂ,
      z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = (z - (r : ℂ)) * (z ^ 2 + (B : ℂ) * z + (C : ℂ)))
    (hp1_eq : 1 + a₂ + a₁ + a₀ = (1 - r) * (1 + B + C))
    (hpm1_eq : -(-1 + a₂ - a₁ + a₀) = (1 + r) * (1 - B + C))
    (hjury_eq : 1 - a₀ ^ 2 + a₀ * a₂ - a₁ = (1 - C) * (1 + r * B + r ^ 2 * C))
    (hdisc : B ^ 2 < 4 * C) :
    (∀ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 → ‖z‖ < 1) ↔
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧ |a₀| < 1 ∧
        0 < 1 - a₀ ^ 2 + a₀ * a₂ - a₁ := by
  let y : ℝ := Real.sqrt (4 * C - B ^ 2) / 2
  have hy_sq : y ^ 2 = C - B ^ 2 / 4 := by
    dsimp only [y]
    rw [div_pow, Real.sq_sqrt (by linarith)]
    ring
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr (by linarith)) zero_lt_two
  let w : ℂ := ⟨-B / 2, y⟩
  have hw_norm_sq : ‖w‖ ^ 2 = C := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [w]
    nlinarith [hy_sq]
  have hq_factor : ∀ z : ℂ, z ^ 2 + (B : ℂ) * z + (C : ℂ) = (z - w) * (z - star w) := by
    intro z
    have hsum : w + star w = (-B : ℂ) := by apply Complex.ext <;> simp [w]
    have hmul : w * star w = (C : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, w]
        nlinarith [hy_sq]
      · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_im, w]
        ring
    calc z ^ 2 + (B : ℂ) * z + (C : ℂ)
        = z ^ 2 - (w + star w) * z + w * star w := by rw [hsum, hmul]; ring
      _ = (z - w) * (z - star w) := by ring
  clear_value y w
  have h1BC_pos : 0 < 1 + B + C := by nlinarith [sq_nonneg (1 + B / 2)]
  have h1mBC_pos : 0 < 1 - B + C := by nlinarith [sq_nonneg (1 - B / 2)]
  have hmid_pos : 0 < 1 + r * B + r ^ 2 * C := by
    rcases eq_or_ne r 0 with rfl | hr0
    · norm_num
    · nlinarith [sq_nonneg (1 + r * B / 2),
        mul_pos (sq_pos_of_ne_zero hr0) (by linarith : 0 < C - B ^ 2 / 4)]
  constructor
  · intro hall
    have hr_lt : |r| < 1 := by
      have h1 := hall (r : ℂ) (by rw [hfactor]; simp)
      simpa [Complex.norm_real, Real.norm_eq_abs] using h1
    have hw_lt : ‖w‖ < 1 := hall w (by rw [hfactor, hq_factor]; simp)
    have hC_lt : C < 1 := by
      rw [← hw_norm_sq]
      nlinarith [norm_nonneg w]
    have hC_pos : 0 < C := by nlinarith [sq_nonneg B]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp1_eq]; exact mul_pos (by linarith [(abs_lt.mp hr_lt).2]) h1BC_pos
    · have : 0 < (1 + r) * (1 - B + C) :=
        mul_pos (by linarith [(abs_lt.mp hr_lt).1]) h1mBC_pos
      linarith [hpm1_eq]
    · rw [ha0, abs_neg, abs_mul, abs_of_pos hC_pos]
      nlinarith [abs_nonneg r]
    · rw [hjury_eq]; exact mul_pos (by linarith) hmid_pos
  · rintro ⟨hp1, hpm1, _, hjury⟩ z hz
    have hr_lt1 : r < 1 := by
      rw [hp1_eq] at hp1
      have : 0 < 1 - r := by nlinarith
      linarith
    have hr_gt_m1 : -1 < r := by
      have : 0 < (1 + r) * (1 - B + C) := by linarith [hpm1_eq]
      have : 0 < 1 + r := by nlinarith
      linarith
    have hC_lt : C < 1 := by
      rw [hjury_eq] at hjury
      have : 0 < 1 - C := by nlinarith
      linarith
    have hsq : ‖w‖ ^ 2 < 1 ^ 2 := by rw [hw_norm_sq]; linarith only [hC_lt]
    have hw_lt : ‖w‖ < 1 := (abs_lt_of_sq_lt_sq' hsq (by norm_num)).2
    rw [hfactor, hq_factor, mul_eq_zero, mul_eq_zero] at hz
    rcases hz with hzr | hzw | hzsw
    · rw [sub_eq_zero.mp hzr, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr ⟨hr_gt_m1, hr_lt1⟩
    · rw [sub_eq_zero.mp hzw]; exact hw_lt
    · rw [sub_eq_zero.mp hzsw, norm_star]; exact hw_lt

private lemma cubic_roots_norm_lt_one_iff_jury_real_branch {a₂ a₁ a₀ r B C : ℝ}
    (ha0 : a₀ = -(r * C))
    (hfactor : ∀ z : ℂ,
      z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = (z - (r : ℂ)) * (z ^ 2 + (B : ℂ) * z + (C : ℂ)))
    (hp1_eq : 1 + a₂ + a₁ + a₀ = (1 - r) * (1 + B + C))
    (hpm1_eq : -(-1 + a₂ - a₁ + a₀) = (1 + r) * (1 - B + C))
    (hjury_eq : 1 - a₀ ^ 2 + a₀ * a₂ - a₁ = (1 - C) * (1 + r * B + r ^ 2 * C))
    (hdisc : 4 * C ≤ B ^ 2) :
    (∀ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 → ‖z‖ < 1) ↔
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧ |a₀| < 1 ∧
        0 < 1 - a₀ ^ 2 + a₀ * a₂ - a₁ := by
  let s : ℝ := Real.sqrt (B ^ 2 - 4 * C)
  have hs_sq : s ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt (by linarith)
  let w₁ : ℝ := (-B + s) / 2
  let w₂ : ℝ := (-B - s) / 2
  have hw_sum : w₁ + w₂ = -B := by dsimp only [w₁, w₂]; ring
  have hw_mul : w₁ * w₂ = C := by dsimp only [w₁, w₂]; nlinarith [hs_sq]
  have hB_eq : B = -(w₁ + w₂) := by linear_combination -hw_sum
  have hq_factor : ∀ z : ℂ,
      z ^ 2 + (B : ℂ) * z + (C : ℂ) = (z - (w₁ : ℂ)) * (z - (w₂ : ℂ)) := by
    intro z
    have hB : (B : ℂ) = -((w₁ : ℂ) + (w₂ : ℂ)) := by exact_mod_cast hB_eq
    have hC : (C : ℂ) = (w₁ : ℂ) * (w₂ : ℂ) := by exact_mod_cast hw_mul.symm
    rw [hB, hC]; ring
  clear_value s w₁ w₂
  have hp1_w : 1 + a₂ + a₁ + a₀ = (1 - r) * (1 - w₁) * (1 - w₂) := by
    rw [hp1_eq, hB_eq, ← hw_mul]; ring
  have hpm1_w : -(-1 + a₂ - a₁ + a₀) = (1 + r) * (1 + w₁) * (1 + w₂) := by
    rw [hpm1_eq, hB_eq, ← hw_mul]; ring
  have ha0_w : a₀ = -(r * w₁ * w₂) := by rw [ha0, ← hw_mul]; ring
  have hjury_w :
      1 - a₀ ^ 2 + a₀ * a₂ - a₁ = (1 - w₁ * w₂) * (1 - r * w₁) * (1 - r * w₂) := by
    rw [hjury_eq, hB_eq, ← hw_mul]; ring
  constructor
  · intro hall
    have hr_lt : |r| < 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hall (r : ℂ) (by rw [hfactor]; simp)
    have hw1_lt : |w₁| < 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        hall (w₁ : ℂ) (by rw [hfactor, hq_factor]; simp)
    have hw2_lt : |w₂| < 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        hall (w₂ : ℂ) (by rw [hfactor, hq_factor]; simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp1_w]
      have h1 : 0 < 1 - r := by linarith [(abs_lt.mp hr_lt).2]
      have h2 : 0 < 1 - w₁ := by linarith [(abs_lt.mp hw1_lt).2]
      have h3 : 0 < 1 - w₂ := by linarith [(abs_lt.mp hw2_lt).2]
      positivity
    · have h1 : 0 < 1 + r := by linarith [(abs_lt.mp hr_lt).1]
      have h2 : 0 < 1 + w₁ := by linarith [(abs_lt.mp hw1_lt).1]
      have h3 : 0 < 1 + w₂ := by linarith [(abs_lt.mp hw2_lt).1]
      have hpos : 0 < (1 + r) * (1 + w₁) * (1 + w₂) := by positivity
      linarith [hpm1_w]
    · rw [ha0_w, abs_neg, abs_mul, abs_mul]
      have h12 : |r| * |w₁| < 1 := by nlinarith [abs_nonneg r, abs_nonneg w₁]
      nlinarith [abs_nonneg w₂, mul_nonneg (abs_nonneg r) (abs_nonneg w₁)]
    · rw [hjury_w]
      have h1 : |w₁ * w₂| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg w₁, abs_nonneg w₂]
      have h2 : |r * w₁| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg w₁]
      have h3 : |r * w₂| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg w₂]
      have ha : 0 < 1 - w₁ * w₂ := by linarith [(abs_lt.mp h1).2]
      have hb : 0 < 1 - r * w₁ := by linarith [(abs_lt.mp h2).2]
      have hc : 0 < 1 - r * w₂ := by linarith [(abs_lt.mp h3).2]
      positivity
  · rintro ⟨hp1, hpm1, ha0_lt, hjury⟩ z hz
    rw [hp1_w] at hp1
    have hpm1' : 0 < (1 + r) * (1 + w₁) * (1 + w₂) := by linarith [hpm1_w]
    have hprod' : |r * w₁ * w₂| < 1 := by rwa [ha0_w, abs_neg] at ha0_lt
    rw [hjury_w] at hjury
    obtain ⟨hr_lt, hw1_lt, hw2_lt⟩ := cubic_real_factor_three_real_case hp1 hpm1' hprod' hjury
    rw [hfactor, hq_factor, mul_eq_zero, mul_eq_zero] at hz
    rcases hz with hzr | hzw1 | hzw2
    · rw [sub_eq_zero.mp hzr, Complex.norm_real, Real.norm_eq_abs]; exact hr_lt
    · rw [sub_eq_zero.mp hzw1, Complex.norm_real, Real.norm_eq_abs]; exact hw1_lt
    · rw [sub_eq_zero.mp hzw2, Complex.norm_real, Real.norm_eq_abs]; exact hw2_lt

/-- **Real cubic Jury / Schur–Cohn criterion (iff form)**: all complex roots of the monic real
cubic $z^3 + a_2 z^2 + a_1 z + a_0$ lie strictly inside the open unit disk if and only if
$1 + a_2 + a_1 + a_0 > 0$, $-1 + a_2 - a_1 + a_0 < 0$, $|a_0| < 1$, and
$1 - a_0^2 + a_0 a_2 - a_1 > 0$. -/
theorem cubic_roots_norm_lt_one_iff_jury (a₂ a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 → ‖z‖ < 1) ↔
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧ |a₀| < 1 ∧
        0 < 1 - a₀ ^ 2 + a₀ * a₂ - a₁ := by
  obtain ⟨r, hr⟩ := exists_real_root_cubic a₂ a₁ a₀
  let B : ℝ := a₂ + r
  let C : ℝ := a₁ + r * B
  have ha2 : a₂ = B - r := by dsimp only [B]; ring
  have ha1 : a₁ = C - r * B := by dsimp only [C]; ring
  have ha0 : a₀ = -(r * C) := by dsimp only [C, B]; linarith
  clear_value B C
  have hfactor : ∀ z : ℂ,
      z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = (z - (r : ℂ)) * (z ^ 2 + (B : ℂ) * z + (C : ℂ)) := by
    intro z; rw [ha2, ha1, ha0]; push_cast; ring
  have hp1_eq : 1 + a₂ + a₁ + a₀ = (1 - r) * (1 + B + C) := by rw [ha2, ha1, ha0]; ring
  have hpm1_eq : -(-1 + a₂ - a₁ + a₀) = (1 + r) * (1 - B + C) := by rw [ha2, ha1, ha0]; ring
  have hjury_eq : 1 - a₀ ^ 2 + a₀ * a₂ - a₁ = (1 - C) * (1 + r * B + r ^ 2 * C) := by
    rw [ha2, ha1, ha0]; ring
  by_cases hdisc : B ^ 2 < 4 * C
  · exact cubic_roots_norm_lt_one_iff_jury_complex_branch ha0 hfactor hp1_eq hpm1_eq hjury_eq hdisc
  · exact cubic_roots_norm_lt_one_iff_jury_real_branch ha0 hfactor hp1_eq hpm1_eq hjury_eq
      (not_lt.mp hdisc)

/-- **Real cubic Jury / Schur–Cohn sufficient condition**: if `a₂, a₁, a₀ : ℝ` satisfy
`0 < 1 + a₂ + a₁ + a₀`, `-1 + a₂ - a₁ + a₀ < 0`, `|a₀| < 1`, and
`0 < 1 - a₀ ^ 2 + a₀ * a₂ - a₁`, then every complex root of $z^3 + a_2 z^2 + a_1 z + a_0 = 0$
satisfies `‖z‖ < 1`. -/
theorem cubic_roots_norm_lt_one_of_jury {a₂ a₁ a₀ : ℝ}
    (hp1 : 0 < 1 + a₂ + a₁ + a₀) (hpm1 : -1 + a₂ - a₁ + a₀ < 0)
    (ha0 : |a₀| < 1) (hjury : 0 < 1 - a₀ ^ 2 + a₀ * a₂ - a₁) :
    ∀ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 → ‖z‖ < 1 :=
  (cubic_roots_norm_lt_one_iff_jury a₂ a₁ a₀).mpr ⟨hp1, hpm1, ha0, hjury⟩

/-- **Real cubic Jury / Schur–Cohn criterion (absolute-value form)**: equivalent to
`cubic_roots_norm_lt_one_iff_jury` with the symmetric second-row condition
`|a₀ * a₂ - a₁| < 1 - a₀ ^ 2`. -/
theorem cubic_roots_norm_lt_one_iff_jury_abs (a₂ a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 → ‖z‖ < 1) ↔
      0 < 1 + a₂ + a₁ + a₀ ∧ -1 + a₂ - a₁ + a₀ < 0 ∧ |a₀| < 1 ∧
        |a₀ * a₂ - a₁| < 1 - a₀ ^ 2 := by
  rw [cubic_roots_norm_lt_one_iff_jury]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, ?_⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, ?_⟩⟩
  · have hcomb : 0 < (1 - a₀) * (1 + a₂ + a₁ + a₀) + (1 + a₀) * (1 - a₂ + a₁ - a₀) := by
      have hm : 0 < 1 - a₀ := by linarith [(abs_lt.mp h3).2]
      have hp : 0 < 1 + a₀ := by linarith [(abs_lt.mp h3).1]
      have h2' : 0 < 1 - a₂ + a₁ - a₀ := by linarith
      positivity
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · linarith [(abs_lt.mp h4).1]

/-- If the monic real cubic $p(t) = t^3 + a_2 t^2 + a_1 t + a_0$ satisfies $p(-1) > 0$, then $p$
admits a real root $r < -1$. -/
theorem exists_real_root_lt_neg_one_of_cubic_eval_neg_one_pos {a₂ a₁ a₀ : ℝ}
    (h : 0 < -1 + a₂ - a₁ + a₀) :
    ∃ r : ℝ, r < -1 ∧ r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ = 0 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  let M : ℝ := max 2 (|a₂| + |a₁| + |a₀| + 1)
  have hM_ge_two : 2 ≤ M := le_max_left _ _
  have hM_ge_one : 1 ≤ M := by linarith
  have hM_gt : |a₂| + |a₁| + |a₀| < M := by
    have : |a₂| + |a₁| + |a₀| + 1 ≤ M := le_max_right _ _
    linarith
  have hM_pos : 0 < M := by linarith
  have hneg : f (-M) ≤ 0 := by
    have h1 : a₂ * (-M) ^ 2 ≤ |a₂| * M ^ 2 := by
      rw [neg_sq]
      exact mul_le_mul_of_nonneg_right (le_abs_self a₂) (sq_nonneg M)
    have h2 : a₁ * (-M) ≤ |a₁| * M ^ 2 := by
      calc a₁ * (-M) ≤ |a₁ * (-M)| := le_abs_self _
        _ = |a₁| * M := by rw [abs_mul, abs_neg, abs_of_pos hM_pos]
        _ ≤ |a₁| * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg a₁)
    have h3 : a₀ ≤ |a₀| * M ^ 2 :=
      (le_abs_self a₀).trans (le_mul_of_one_le_right (abs_nonneg a₀) (one_le_pow₀ hM_ge_one))
    dsimp only [f]
    have hcube : (-M) ^ 3 = -(M * M ^ 2) := by ring
    rw [hcube]
    nlinarith [sq_nonneg M]
  have hfm1 : f (-1) = -1 + a₂ - a₁ + a₀ := by dsimp only [f]; ring
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f (-M)) (f (-1)) := ⟨hneg, by linarith⟩
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc (by linarith : -M ≤ -1) hf_cont.continuousOn h0_mem
  have hr_lt : r < -1 := lt_of_le_of_ne hr_mem.2 fun hEq ↦ by
    rw [hEq, hfm1] at hr_eq
    linarith
  exact ⟨r, hr_lt, hr_eq⟩

/-- If the monic real cubic $p(t) = t^3 + a_2 t^2 + a_1 t + a_0$ satisfies $p(1) < 0$, then $p$
admits a real root $r > 1$. -/
theorem exists_real_root_gt_one_of_cubic_eval_one_neg {a₂ a₁ a₀ : ℝ}
    (h : 1 + a₂ + a₁ + a₀ < 0) :
    ∃ r : ℝ, 1 < r ∧ r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ = 0 := by
  have h' : 0 < -1 + (-a₂) - a₁ + (-a₀) := by linarith
  obtain ⟨s, hs_lt, hs_eq⟩ := exists_real_root_lt_neg_one_of_cubic_eval_neg_one_pos h'
  refine ⟨-s, by linarith, ?_⟩
  linear_combination -hs_eq

end RealCubicJury

/-! ### Domain-authentic witnesses -/

section Witnesses

/-- Schur-stable real cubic witness: every complex root of $z^3 - \tfrac{1}{2} z = 0$ satisfies
`‖z‖ < 1`, certified by `cubic_roots_norm_lt_one_of_jury`. -/
theorem cubic_roots_norm_lt_one_halfX :
    ∀ z : ℂ, z ^ 3 + (0 : ℝ) * z ^ 2 + (-(1 / 2 : ℝ)) * z + (0 : ℝ) = 0 → ‖z‖ < 1 := by
  simpa using @cubic_roots_norm_lt_one_of_jury 0 (-(1 / 2)) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Unstable real cubic witness: $t^3 - 2 t = 0$ has a real root strictly less than `-1`,
certified by `exists_real_root_lt_neg_one_of_cubic_eval_neg_one_pos`. -/
theorem exists_real_root_lt_neg_one_twoX :
    ∃ r : ℝ, r < -1 ∧ r ^ 3 + (0 : ℝ) * r ^ 2 + (-2 : ℝ) * r + (0 : ℝ) = 0 :=
  @exists_real_root_lt_neg_one_of_cubic_eval_neg_one_pos 0 (-2) 0 (by norm_num)

end Witnesses

end Dynamics
