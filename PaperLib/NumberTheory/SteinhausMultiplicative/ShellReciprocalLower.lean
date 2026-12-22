module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import PaperLib.NumberTheory.SteinhausMultiplicative.UniformShellLower
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Abel-Summation Reciprocal Lower Bound on Homogeneous $\Omega$-Shells

This module establishes the uniform Abel-summation reciprocal lower bound
`SteinhausMultiplicative.sum_omegaShell_inv_ge` on `SteinhausMultiplicative.omegaShell j y` for all
sufficiently large `y ≥ X_low` and all `1 ≤ j ≤ log log y` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `SteinhausMultiplicative.sum_omegaShell_inv_ge`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Nat Real

namespace SteinhausMultiplicative

private lemma abel_summation_inv (a S : ℕ → ℝ) (hS0 : S 0 = 0) :
    ∀ N : ℕ, 1 ≤ N → (∀ t : ℕ, 1 ≤ t → t ≤ N → a t = S t - S (t - 1)) →
      ∑ t ∈ Finset.Icc 1 N, a t * (t : ℝ)⁻¹ =
        S N * (N : ℝ)⁻¹ +
          ∑ t ∈ Finset.Icc 1 (N - 1), S t * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹)
  | 0, h, _ => by omega
  | 1, _, ha => by simp [ha 1 le_rfl le_rfl, hS0]
  | n + 2, _, ha => by
    have ih := abel_summation_inv a S hS0 (n + 1) (by omega)
      fun t ht1 htn ↦ ha t ht1 (by omega)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), ih,
      show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1),
      ha (n + 2) (by omega) le_rfl, show n + 2 - 1 = n + 1 by omega]
    ring

private lemma telescoping_sub_Icc (f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ t ∈ Finset.Icc A B, (f (t + 1) - f t) = f (B + 1) - f A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : A ≤ k + 1), ih]
    ring

private lemma pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ j : ℕ, 1 ≤ j → b ^ j - a ^ j ≤ (j : ℝ) * b ^ (j - 1) * (b - a)
  | 0, hj => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_sub_pow_le ha hab (k + 1) (by omega)
    have hsplit : b ^ (k + 2) - a ^ (k + 2) =
        b * (b ^ (k + 1) - a ^ (k + 1)) + a ^ (k + 1) * (b - a) := by ring
    have hb_nn : 0 ≤ b := ha.trans hab
    have h1 : b * (b ^ (k + 1) - a ^ (k + 1)) ≤
        b * (((k + 1 : ℕ) : ℝ) * b ^ k * (b - a)) := by
      rw [show k + 1 - 1 = k by omega] at ih
      exact mul_le_mul_of_nonneg_left ih hb_nn
    have h2 : a ^ (k + 1) * (b - a) ≤ b ^ (k + 1) * (b - a) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab (k + 1)) (by linarith)
    have hrew1 : b * (((k + 1 : ℕ) : ℝ) * b ^ k * (b - a)) =
        ((k + 1 : ℕ) : ℝ) * b ^ (k + 1) * (b - a) := by rw [pow_succ']; ring
    have h3 : ((k : ℝ) + 1) * b ^ (k + 1) * (b - a) + b ^ (k + 1) * (b - a) =
        ((k : ℝ) + 2) * b ^ (k + 1) * (b - a) := by ring
    rw [hsplit, show k + 2 - 1 = k + 1 by omega]
    push_cast at h1 hrew1 ⊢
    linarith only [h1, h2, hrew1, h3]

private lemma one_sub_mul_le_one_sub_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ j : ℕ, 1 - (j : ℝ) * a ≤ (1 - a) ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := one_sub_mul_le_one_sub_pow ha0 ha1 j
    have h1ma_nn : 0 ≤ 1 - a := by linarith
    have h1 : (1 - (j : ℝ) * a) * (1 - a) ≤ (1 - a) ^ j * (1 - a) :=
      mul_le_mul_of_nonneg_right ih h1ma_nn
    have h2 : 1 - ((j + 1 : ℕ) : ℝ) * a ≤ (1 - (j : ℝ) * a) * (1 - a) := by
      push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg j) (sq_nonneg a)]
    exact h2.trans (h1.trans_eq (pow_succ _ _).symm)

private lemma card_omegaShell_succ_step (j : ℕ) {t : ℕ} (ht1 : 1 ≤ t) :
    (omegaShell j (t : ℝ)).card =
      (omegaShell j ((t - 1 : ℕ) : ℝ)).card +
        if t ∈ omegaShell j (t : ℝ) then 1 else 0 := by
  by_cases hmem : t ∈ omegaShell j (t : ℝ)
  · have hpart : omegaShell j (t : ℝ) = insert t (omegaShell j ((t - 1 : ℕ) : ℝ)) := by
      ext n
      simp only [Finset.mem_insert, mem_omegaShell]
      constructor
      · rintro ⟨hn1, hnt, hΩ⟩
        have hn_le : n ≤ t := by exact_mod_cast hnt
        rcases eq_or_lt_of_le hn_le with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hn1, by exact_mod_cast (by omega : n ≤ t - 1), hΩ⟩
      · rintro (rfl | ⟨hn1, hnt1, hΩ⟩)
        · exact mem_omegaShell.mp hmem
        · exact ⟨hn1, hnt1.trans (by exact_mod_cast Nat.sub_le t 1), hΩ⟩
    have hnot : t ∉ omegaShell j ((t - 1 : ℕ) : ℝ) := fun hc ↦ by
      have ht_le : t ≤ t - 1 := by exact_mod_cast (mem_omegaShell.mp hc).2.1
      omega
    nth_rw 1 [hpart]
    rw [Finset.card_insert_of_notMem hnot]
    split_ifs
    simp_all
  · have hpart : omegaShell j (t : ℝ) = omegaShell j ((t - 1 : ℕ) : ℝ) := by
      ext n
      simp only [mem_omegaShell]
      constructor
      · rintro ⟨hn1, hnt, hΩ⟩
        have hn_le : n ≤ t := by exact_mod_cast hnt
        have hne : n ≠ t := by rintro rfl; exact hmem (mem_omegaShell.mpr ⟨hn1, hnt, hΩ⟩)
        exact ⟨hn1, by exact_mod_cast (by omega : n ≤ t - 1), hΩ⟩
      · rintro ⟨hn1, hnt1, hΩ⟩
        exact ⟨hn1, hnt1.trans (by exact_mod_cast Nat.sub_le t 1), hΩ⟩
    nth_rw 1 [hpart]
    split_ifs
    simp_all

/-- Uniform Abel-summation reciprocal lower bound on `omegaShell j y`: for all sufficiently large
`y ≥ X_low` and all `1 ≤ j ≤ log log y`,
`c_low * (log log y)^j / j! ≤ ∑_{b ∈ N_Ω(j, y)} 1 / b`. -/
theorem sum_omegaShell_inv_ge :
    ∃ X_low c_low : ℝ, 16 ≤ X_low ∧ 0 < c_low ∧
      ∀ (y : ℝ) (j : ℕ), X_low ≤ y → 1 ≤ j → (j : ℝ) ≤ Real.log (Real.log y) →
        c_low * ((Real.log (Real.log y)) ^ j / (j.factorial : ℝ)) ≤
          ∑ b ∈ omegaShell j y, (b : ℝ)⁻¹ := by
  obtain ⟨x₁, c₁, hx₁16, hc₁_pos, hlo⟩ := exists_uniform_omegaShell_lower_bound
  obtain ⟨B, hB0, hB⟩ := ArithmeticFunction.exists_abs_sum_primesLE_inv_sub_log_log_le
  have hx₁_pos : 0 < x₁ := by linarith only [hx₁16]
  set u₀ := max 4 (Real.log x₁ + 1)
  set L₀ := max 4 (2 * B)
  set X_low := max 16 (max (Real.exp (u₀ ^ 2)) (Real.exp (Real.exp L₀)))
  set c_low := min (1 / 2 : ℝ) (c₁ / (2 * Real.exp 1) * (3 / 16))
  refine ⟨X_low, c_low, le_max_left _ _, lt_min (by norm_num) (by positivity), ?_⟩
  intro y j hy hj1 hjL
  have hy16 : 16 ≤ y := (le_max_left 16 _).trans hy
  have hy_pos : 0 < y := by linarith only [hy16]
  have hlog_y_u0 : u₀ ^ 2 ≤ Real.log y := by
    rw [← Real.log_exp (u₀ ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans ((le_max_right 16 _).trans hy))
  have hLy_ge : L₀ ≤ Real.log (Real.log y) := by
    have h1 : Real.exp L₀ ≤ Real.log y := by
      rw [← Real.log_exp (Real.exp L₀)]
      exact Real.log_le_log (Real.exp_pos _)
        ((le_max_right _ _).trans ((le_max_right 16 _).trans hy))
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos _) h1
  set L_y := Real.log (Real.log y)
  have hLy4 : 4 ≤ L_y := (le_max_left _ _).trans hLy_ge
  have hLy2B : 2 * B ≤ L_y := (le_max_right _ _).trans hLy_ge
  have hLy_pos : 0 < L_y := by linarith only [hLy4]
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [omegaShell_one_eq_primesLE]
    have hP_lo : -B ≤ (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) - L_y :=
      (abs_le.mp (hB y (by linarith only [hy16]))).1
    have hcL : c_low * L_y ≤ (1 / 2 : ℝ) * L_y :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hLy_pos.le
    linarith only [hP_lo, hLy2B, hcL, hB0]
  · set N := ⌊y⌋₊
    have hN_ge16 : 16 ≤ N := Nat.le_floor hy16
    have homega_eq : omegaShell j y = omegaShell j (N : ℝ) := by
      ext n
      simp only [mem_omegaShell]
      constructor <;> rintro ⟨hn1, hny, hΩ⟩
      · exact ⟨hn1, by exact_mod_cast Nat.le_floor hny, hΩ⟩
      · exact ⟨hn1, (by exact_mod_cast hny : (n : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hy_pos.le), hΩ⟩
    rw [homega_eq]
    let a : ℕ → ℝ := fun t ↦ if t ∈ omegaShell j (N : ℝ) then 1 else 0
    let S : ℕ → ℝ := fun t ↦ ((omegaShell j (t : ℝ)).card : ℝ)
    have hS0 : S 0 = 0 := by
      simp [S, omegaShell_of_lt_one (by norm_num : (0 : ℝ) < 1)]
    have ha_diff : ∀ t : ℕ, 1 ≤ t → t ≤ N → a t = S t - S (t - 1) := fun t ht1 htN ↦ by
      have hcard_diff := card_omegaShell_succ_step j ht1
      have hiff : t ∈ omegaShell j (N : ℝ) ↔ t ∈ omegaShell j (t : ℝ) := by
        simp only [mem_omegaShell]
        exact ⟨fun ⟨ht1', _, hΩ⟩ ↦ ⟨ht1', le_rfl, hΩ⟩,
          fun ⟨ht1', _, hΩ⟩ ↦ ⟨ht1', by exact_mod_cast htN, hΩ⟩⟩
      dsimp only [a, S]
      rw [hcard_diff, Nat.cast_add]
      split_ifs
      · ring
      · simp_all
      · simp_all
      · ring
    have hsum_a : ∑ b ∈ omegaShell j (N : ℝ), (b : ℝ)⁻¹ =
        ∑ t ∈ Finset.Icc 1 N, a t * (t : ℝ)⁻¹ := by
      have hsub : omegaShell j (N : ℝ) ⊆ Finset.Icc 1 N := fun b hb ↦ by
        obtain ⟨hb1, hbN, _⟩ := mem_omegaShell.mp hb
        exact Finset.mem_Icc.mpr ⟨hb1, by exact_mod_cast hbN⟩
      rw [← Finset.sum_subset hsub
        (fun b _ hnot ↦ by dsimp [a]; simp only [hnot, ↓reduceIte, zero_mul])]
      refine Finset.sum_congr rfl fun b hb ↦ by dsimp [a]; simp only [hb, ↓reduceIte, one_mul]
    have habel := abel_summation_inv a S hS0 N (by omega) ha_diff
    set u := √(Real.log y)
    have hu_ge_u0 : u₀ ≤ u := by
      have hu_eq : u₀ = √(u₀ ^ 2) :=
        (Real.sqrt_sq (by dsimp [u₀]; linarith only [le_max_left 4 (Real.log x₁ + 1)])).symm
      rw [hu_eq]; exact Real.sqrt_le_sqrt hlog_y_u0
    have hu4 : 4 ≤ u := (le_max_left _ _).trans hu_ge_u0
    have hu_x1 : Real.log x₁ + 1 ≤ u := (le_max_right _ _).trans hu_ge_u0
    have hu_sq : u ^ 2 = Real.log y := Real.sq_sqrt (Real.log_nonneg (by linarith only [hy16]))
    set T₀ := ⌊Real.exp u⌋₊ + 1
    have hT₀_gt : Real.exp u < (T₀ : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (Real.exp u)
    have hT₀_ge_x1 : x₁ ≤ (T₀ : ℝ) := by
      have h1 : x₁ ≤ Real.exp u := by
        rw [← Real.exp_log hx₁_pos]
        exact Real.exp_le_exp.mpr (by linarith only [hu_x1])
      exact h1.trans hT₀_gt.le
    have hT₀_le_2exp : (T₀ : ℝ) ≤ Real.exp (2 * u) := by
      have h1 : (T₀ : ℝ) ≤ Real.exp u + 1 := by
        have hfl := Nat.floor_le (Real.exp_pos u).le
        exact_mod_cast (by linarith only [hfl] : (⌊Real.exp u⌋₊ : ℝ) + 1 ≤ Real.exp u + 1)
      have h2 : Real.exp u + 1 ≤ 2 * Real.exp u := by
        linarith only [Real.one_le_exp (by linarith only [hu4] : 0 ≤ u)]
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      calc (T₀ : ℝ) ≤ 2 * Real.exp u := h1.trans h2
        _ ≤ Real.exp 1 * Real.exp u := mul_le_mul_of_nonneg_right h3 (Real.exp_pos u).le
        _ = Real.exp (u + 1) := by rw [← Real.exp_add, add_comm]
        _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith only [hu4])
    have hT₀_le_sqrt : (T₀ : ℝ) ≤ √y := by
      have h2u_le : 2 * u ≤ Real.log y / 2 := by nlinarith only [hu_sq, hu4]
      calc (T₀ : ℝ) ≤ Real.exp (2 * u) := hT₀_le_2exp
        _ ≤ Real.exp (Real.log y / 2) := Real.exp_le_exp.mpr h2u_le
        _ = √y := by rw [← Real.log_sqrt hy_pos.le, Real.exp_log (Real.sqrt_pos.mpr hy_pos)]
    have hT₀_le_N : T₀ ≤ N - 1 := by
      have hsqrt_le : √y ≤ y / 4 := by
        have h4 : 4 ≤ √y := by
          have : (4 : ℝ) = √16 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
          rw [this]; exact Real.sqrt_le_sqrt hy16
        nlinarith only [Real.mul_self_sqrt hy_pos.le, h4]
      have hN_gt : y - 1 < (N : ℝ) := by linarith only [Nat.lt_floor_add_one y]
      have hT₀_lt_N : (T₀ : ℝ) + 1 < (N : ℝ) := by
        linarith only [hT₀_le_sqrt, hsqrt_le, hN_gt, hy16]
      have : T₀ + 1 ≤ N := by exact_mod_cast hT₀_lt_N.le
      omega
    have hIcc_sub : Finset.Icc T₀ (N - 1) ⊆ Finset.Icc 1 (N - 1) :=
      Finset.Icc_subset_Icc_left (Nat.succ_le_succ (Nat.zero_le _))
    let Lt : ℕ → ℝ := fun t ↦ Real.log (Real.log (t : ℝ))
    have ht_step : ∀ t ∈ Finset.Icc T₀ (N - 1),
        c₁ / (2 * Real.exp 1) * ((Lt (t + 1) ^ j - Lt t ^ j) / (j.factorial : ℝ)) ≤
          S t * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) := by
      intro t ht
      have ht_T₀ : T₀ ≤ t := (Finset.mem_Icc.mp ht).1
      have htx1 : x₁ ≤ (t : ℝ) := hT₀_ge_x1.trans (Nat.cast_le.mpr ht_T₀)
      have ht16 : 16 ≤ (t : ℝ) := hx₁16.trans htx1
      have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith only [ht16]
      have hlog_t_ge_u : u ≤ Real.log (t : ℝ) := by
        have h1 : Real.exp u ≤ (t : ℝ) := hT₀_gt.le.trans (Nat.cast_le.mpr ht_T₀)
        rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos u) h1
      have hlog_t_pos : 0 < Real.log (t : ℝ) := by linarith only [hu4, hlog_t_ge_u]
      have hLt_ge_half : (1 / 2 : ℝ) * L_y ≤ Lt t := by
        have h1 : Real.log u = (1 / 2 : ℝ) * L_y := by
          dsimp [L_y]; rw [← hu_sq, Real.log_pow, Nat.cast_ofNat]; ring
        rw [← h1]; exact Real.log_le_log (by linarith only [hu4]) hlog_t_ge_u
      have hLt_ge1 : 1 ≤ Lt t := by linarith only [hLy4, hLt_ge_half]
      have hLt_pos : 0 < Lt t := by linarith only [hLt_ge1]
      have hj_le_2Lt : (j : ℝ) ≤ 2 * Lt t := by linarith only [hjL, hLt_ge_half]
      have hS_ge := hlo (t : ℝ) j htx1 hj2 hj_le_2Lt
      have hinv_diff : 1 / (2 * (t : ℝ) ^ 2) ≤ (t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹ := by
        have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith only [ht_pos]
        push_cast
        rw [inv_sub_inv ht_pos.ne' ht1_pos.ne', add_sub_cancel_left, one_div, one_div]
        exact inv_anti₀ (mul_pos ht_pos ht1_pos) (by nlinarith only [ht16])
      have hLt_step_diff : Lt (t + 1) - Lt t ≤ 1 / ((t : ℝ) * Real.log (t : ℝ)) := by
        have hlog1 : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) ≤ 1 / (t : ℝ) := by
          have hdiv : ((t + 1 : ℕ) : ℝ) / (t : ℝ) = 1 + 1 / (t : ℝ) := by
            push_cast; field_simp [ht_pos.ne']
          rw [← Real.log_div (by positivity) ht_pos.ne', hdiv]
          linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (t : ℝ))]
        have hlog_t1_pos : 0 < Real.log ((t + 1 : ℕ) : ℝ) := by
          have : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by push_cast; linarith only
          exact hlog_t_pos.trans_le (Real.log_le_log ht_pos this)
        have hdiff_nn : 0 ≤ Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log ht_pos (by push_cast; linarith only))
        have hdiv2 : Real.log ((t + 1 : ℕ) : ℝ) / Real.log (t : ℝ) =
            1 + (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) / Real.log (t : ℝ) := by
          field_simp [hlog_t_pos.ne']; ring
        dsimp [Lt]
        rw [← Real.log_div hlog_t1_pos.ne' hlog_t_pos.ne', hdiv2]
        have h3 := Real.log_le_sub_one_of_pos
          (by positivity :
            0 < 1 + (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) / Real.log (t : ℝ))
        have h4 : (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) / Real.log (t : ℝ) ≤
            (1 / (t : ℝ)) / Real.log (t : ℝ) :=
          div_le_div_of_nonneg_right hlog1 hlog_t_pos.le
        have hrew : (1 / (t : ℝ)) / Real.log (t : ℝ) = 1 / ((t : ℝ) * Real.log (t : ℝ)) := by ring
        linarith only [h3, h4, hrew]
      have hLt_mono : Lt t ≤ Lt (t + 1) := by
        dsimp [Lt]
        refine Real.log_le_log hlog_t_pos (Real.log_le_log ht_pos ?_)
        push_cast; linarith only
      have hj_le_t : (j : ℝ) ≤ (t : ℝ) := by
        have h2u_exp : 2 * u ≤ Real.exp u := by
          have hq := Real.quadratic_le_exp_of_nonneg (by linarith only [hu4] : 0 ≤ u)
          nlinarith only [hq, hu4]
        have hLy_2u : L_y ≤ 2 * u := by
          have h1 : L_y = 2 * Real.log u := by
            dsimp [L_y]; rw [← hu_sq, Real.log_pow, Nat.cast_ofNat]
          linarith only [Real.log_le_sub_one_of_pos (by linarith only [hu4] : 0 < u), h1]
        linarith only [hT₀_gt, (Nat.cast_le (α := ℝ)).mpr ht_T₀, h2u_exp, hLy_2u, hjL]
      have hLt_pow_ratio : Lt (t + 1) ^ (j - 1) ≤ Real.exp 1 * Lt t ^ (j - 1) := by
        have h1 : Lt (t + 1) / Lt t ≤ 1 + 1 / (t : ℝ) := by
          have hlog_t1 : 1 ≤ Real.log (t : ℝ) := by linarith only [hu4, hlog_t_ge_u]
          have ht_le_tlog : (t : ℝ) ≤ (t : ℝ) * Real.log (t : ℝ) :=
            le_mul_of_one_le_right ht_pos.le hlog_t1
          have h2 : Lt (t + 1) - Lt t ≤ 1 / (t : ℝ) :=
            hLt_step_diff.trans (div_le_div_of_nonneg_left zero_le_one ht_pos ht_le_tlog)
          have h3 : Lt (t + 1) ≤ Lt t * (1 + 1 / (t : ℝ)) := by
            have h4 : (1 / (t : ℝ)) ≤ Lt t / (t : ℝ) :=
              div_le_div_of_nonneg_right hLt_ge1 ht_pos.le
            have hrew : Lt t * (1 + 1 / (t : ℝ)) = Lt t + Lt t / (t : ℝ) := by ring
            linarith only [h2, h4, hrew]
          exact (div_le_iff₀ hLt_pos).mpr (by linarith only [h3, mul_comm (1 + 1 / (t : ℝ)) (Lt t)])
        have hpow_rat : (Lt (t + 1) / Lt t) ^ (j - 1) ≤ Real.exp 1 := by
          have h1e : 1 + 1 / (t : ℝ) ≤ Real.exp (1 / (t : ℝ)) := by
            linarith only [Real.add_one_le_exp (1 / (t : ℝ))]
          calc (Lt (t + 1) / Lt t) ^ (j - 1)
              ≤ (1 + 1 / (t : ℝ)) ^ (j - 1) :=
                pow_le_pow_left₀ (div_nonneg (hLt_pos.trans_le hLt_mono).le hLt_pos.le) h1 (j - 1)
            _ ≤ (Real.exp (1 / (t : ℝ))) ^ (j - 1) :=
                pow_le_pow_left₀ (by positivity) h1e (j - 1)
            _ = Real.exp (((j - 1 : ℕ) : ℝ) * (1 / (t : ℝ))) := by
                rw [← Real.exp_natCast_mul, mul_comm]
            _ ≤ Real.exp 1 := by
                refine Real.exp_le_exp.mpr ?_
                have hjm1 : ((j - 1 : ℕ) : ℝ) ≤ (t : ℝ) :=
                  (by exact_mod_cast Nat.sub_le j 1 : ((j - 1 : ℕ) : ℝ) ≤ j).trans hj_le_t
                exact (mul_le_mul_of_nonneg_right hjm1 (by positivity)).trans_eq
                  (mul_one_div_cancel ht_pos.ne')
        calc Lt (t + 1) ^ (j - 1)
            = (Lt (t + 1) / Lt t) ^ (j - 1) * Lt t ^ (j - 1) := by
              rw [div_pow, div_mul_cancel₀ _ (pow_pos hLt_pos _).ne']
          _ ≤ Real.exp 1 * Lt t ^ (j - 1) :=
              mul_le_mul_of_nonneg_right hpow_rat (pow_nonneg hLt_pos.le _)
      have hpow_diff : Lt (t + 1) ^ j - Lt t ^ j ≤
          (j : ℝ) * (Real.exp 1 * Lt t ^ (j - 1)) * (1 / ((t : ℝ) * Real.log (t : ℝ))) := by
        have h1 := pow_sub_pow_le hLt_pos.le hLt_mono j hj1
        have h2 : (j : ℝ) * Lt (t + 1) ^ (j - 1) * (Lt (t + 1) - Lt t) ≤
            (j : ℝ) * (Real.exp 1 * Lt t ^ (j - 1)) * (1 / ((t : ℝ) * Real.log (t : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLt_pow_ratio (Nat.cast_nonneg j)) hLt_step_diff
            (by linarith only [hLt_mono]) (by positivity)
        exact h1.trans h2
      have hfac_j : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
        simp [Nat.factorial_succ, mul_comm]
      have hnum_rel : (Lt (t + 1) ^ j - Lt t ^ j) / (j.factorial : ℝ) ≤
          Real.exp 1 * (1 / ((t : ℝ) * Real.log (t : ℝ))) *
            (Lt t ^ (j - 1) / ((j - 1).factorial : ℝ)) := by
        have hj1_fac_pos : (0 : ℝ) < ((j - 1).factorial : ℝ) :=
          Nat.cast_pos.mpr (j - 1).factorial_pos
        rw [div_le_iff₀ (Nat.cast_pos.mpr j.factorial_pos), hfac_j]
        refine hpow_diff.trans_eq ?_
        set X := Lt t ^ (j - 1)
        have h_canc : (X / ((j - 1).factorial : ℝ)) * ((j - 1).factorial : ℝ) = X :=
          div_mul_cancel₀ X hj1_fac_pos.ne'
        calc (j : ℝ) * (Real.exp 1 * X) * (1 / ((t : ℝ) * Real.log (t : ℝ)))
            = Real.exp 1 * (1 / ((t : ℝ) * Real.log (t : ℝ))) *
                ((X / ((j - 1).factorial : ℝ)) * ((j - 1).factorial : ℝ)) * (j : ℝ) := by
              rw [h_canc]; ring
          _ = Real.exp 1 * (1 / ((t : ℝ) * Real.log (t : ℝ))) *
                (X / ((j - 1).factorial : ℝ)) * ((j : ℝ) * ((j - 1).factorial : ℝ)) := by ring
      have hS_prod : c₁ / 2 * (1 / ((t : ℝ) * Real.log (t : ℝ)) *
            (Lt t ^ (j - 1) / ((j - 1).factorial : ℝ))) ≤
          S t * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) := by
        have hS_nn : 0 ≤ S t := Nat.cast_nonneg _
        have hterm_nn : 0 ≤ 1 / (2 * (t : ℝ) ^ 2) := by positivity
        have ht_canc : 1 / ((t : ℝ) * Real.log (t : ℝ)) =
            ((t : ℝ) / Real.log (t : ℝ)) * (1 / (t : ℝ) ^ 2) := by
          field_simp [ht_pos.ne', hlog_t_pos.ne']
        calc c₁ / 2 * (1 / ((t : ℝ) * Real.log (t : ℝ)) *
                (Lt t ^ (j - 1) / ((j - 1).factorial : ℝ)))
            = (c₁ * ((t : ℝ) / Real.log (t : ℝ) * Lt t ^ (j - 1) /
                ((j - 1).factorial : ℝ))) * (1 / (2 * (t : ℝ) ^ 2)) := by
              rw [ht_canc]; ring
          _ ≤ S t * (1 / (2 * (t : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hS_ge hterm_nn
          _ ≤ S t * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_diff hS_nn
      calc c₁ / (2 * Real.exp 1) * ((Lt (t + 1) ^ j - Lt t ^ j) / (j.factorial : ℝ))
          ≤ c₁ / (2 * Real.exp 1) * (Real.exp 1 * (1 / ((t : ℝ) * Real.log (t : ℝ)) *
              (Lt t ^ (j - 1) / ((j - 1).factorial : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hnum_rel.trans_eq (by ring)) (by positivity)
        _ = c₁ / 2 * (1 / ((t : ℝ) * Real.log (t : ℝ)) *
              (Lt t ^ (j - 1) / ((j - 1).factorial : ℝ))) := by
            rw [← mul_assoc]
            congr 1
            field_simp [(Real.exp_pos 1).ne']
        _ ≤ S t * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) := hS_prod
    have htel_pow : (3 / 16 : ℝ) * L_y ^ j ≤ Lt N ^ j - Lt T₀ ^ j := by
      have hLt_T₀ : Lt T₀ ≤ (3 / 4 : ℝ) * L_y := by
        have hlog_T₀ : Real.log (T₀ : ℝ) ≤ 2 * u := by
          rw [← Real.log_exp (2 * u)]
          exact Real.log_le_log ((Real.exp_pos u).trans hT₀_gt) hT₀_le_2exp
        have hLt_le : Lt T₀ ≤ Real.log 2 + (1 / 2 : ℝ) * L_y := by
          have hlog_2u : Real.log (2 * u) = Real.log 2 + (1 / 2 : ℝ) * L_y := by
            rw [Real.log_mul two_ne_zero (zero_lt_four.trans_le hu4).ne']
            dsimp [L_y]; rw [← hu_sq, Real.log_pow, Nat.cast_ofNat]; ring
          have hlog_T₀_pos : 0 < Real.log (T₀ : ℝ) := by
            have h4lt : (4 : ℝ) < (T₀ : ℝ) := by
              have h4e : (4 : ℝ) ≤ Real.exp 4 := by
                have hexp := Real.add_one_le_exp (4 : ℝ)
                linarith only [hexp]
              exact h4e.trans_lt (lt_of_le_of_lt (Real.exp_le_exp.mpr hu4) hT₀_gt)
            exact Real.log_pos (by linarith only [h4lt])
          exact (Real.log_le_log hlog_T₀_pos hlog_T₀).trans_eq hlog_2u
        linarith only [Real.log_two_lt_d9, hLt_le, hLy4]
      have hLt_T₀_nn : 0 ≤ Lt T₀ := by
        have h1 : (16 : ℝ) ≤ (T₀ : ℝ) := hx₁16.trans hT₀_ge_x1
        have h2 : Real.exp 1 < Real.log (T₀ : ℝ) := by
          have hl16 : Real.log 16 = 4 * Real.log 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
          have h16 : Real.exp 1 < Real.log 16 := by
            rw [hl16]; linarith only [Real.exp_one_lt_d9, Real.log_two_gt_d9]
          exact h16.trans_le (Real.log_le_log (by norm_num) h1)
        exact (Real.log_pos (by linarith only [Real.exp_one_gt_d9, h2])).le
      have hT₀_pow : Lt T₀ ^ j ≤ (9 / 16 : ℝ) * L_y ^ j := by
        calc Lt T₀ ^ j
            ≤ ((3 / 4 : ℝ) * L_y) ^ j := pow_le_pow_left₀ hLt_T₀_nn hLt_T₀ j
          _ = (3 / 4 : ℝ) ^ j * L_y ^ j := mul_pow _ _ _
          _ ≤ (3 / 4 : ℝ) ^ 2 * L_y ^ j :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj2) (by positivity)
          _ = (9 / 16 : ℝ) * L_y ^ j := by norm_num
      have hyN_gt : y - 1 < (N : ℝ) := by linarith only [Nat.lt_floor_add_one y]
      have hN_pos : 0 < (N : ℝ) := by linarith only [hy16, hyN_gt]
      have hN_log_diff : Real.log y - Real.log (N : ℝ) ≤ 2 / y := by
        have hdiv : y / (N : ℝ) ≤ 1 + 2 / y := by
          rw [div_le_iff₀ hN_pos]
          have hN_half : y / 2 ≤ (N : ℝ) := by linarith only [hyN_gt, hy16]
          have h1_le : 1 ≤ 2 * (N : ℝ) / y := (one_le_div hy_pos).mpr (by linarith only [hN_half])
          calc y ≤ (N : ℝ) + 1 := by linarith only [hyN_gt]
            _ ≤ (N : ℝ) + 2 * (N : ℝ) / y := by linarith only [h1_le]
            _ = (1 + 2 / y) * (N : ℝ) := by field_simp [hy_pos.ne']
        rw [← Real.log_div hy_pos.ne' hN_pos.ne']
        have hdiff_pos : 0 < 1 + 2 / y := by positivity
        exact (Real.log_le_log (div_pos hy_pos hN_pos) hdiv).trans
          (by linarith only [Real.log_le_sub_one_of_pos hdiff_pos])
      have hLy_N_diff : L_y - Lt N ≤ 2 / y := by
        have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge16
        have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
          have hl16 : Real.log 16 = 4 * Real.log 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
          have h16 : 1 ≤ Real.log 16 := by rw [hl16]; linarith only [Real.log_two_gt_d9]
          exact h16.trans (Real.log_le_log (by norm_num) hN16)
        have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge1]
        have hlog16_pos : 0 < Real.log 16 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
          linarith only [Real.log_two_gt_d9]
        have hlogy_pos : 0 < Real.log y :=
          hlog16_pos.trans_le (Real.log_le_log (by norm_num) hy16)
        have hdiff_log_nn : 0 ≤ Real.log y - Real.log (N : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log hN_pos (Nat.floor_le hy_pos.le))
        have hdiv : Real.log y / Real.log (N : ℝ) =
            1 + (Real.log y - Real.log (N : ℝ)) / Real.log (N : ℝ) := by
          field_simp [hlogN_pos.ne']; ring
        dsimp [L_y, Lt]
        rw [← Real.log_div hlogy_pos.ne' hlogN_pos.ne', hdiv]
        have hpos1 : 0 < 1 + (Real.log y - Real.log (N : ℝ)) / Real.log (N : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos hpos1
        have h2 : (Real.log y - Real.log (N : ℝ)) / Real.log (N : ℝ) ≤
            Real.log y - Real.log (N : ℝ) :=
          div_le_self hdiff_log_nn hlogN_ge1
        linarith only [h1, h2, hN_log_diff]
      have hLN_ge : L_y * (1 - 2 / (y * L_y)) ≤ Lt N := by
        have hrew : L_y * (1 - 2 / (y * L_y)) = L_y - 2 / y := by
          field_simp [hy_pos.ne', hLy_pos.ne']
        linarith only [hrew, hLy_N_diff]
      have ha0 : 0 ≤ 2 / (y * L_y) := by positivity
      have ha1 : 2 / (y * L_y) ≤ 1 := by
        have hyL4 : 4 ≤ y * L_y := by nlinarith only [hy16, hLy4]
        rw [div_le_one (mul_pos hy_pos hLy_pos)]
        linarith only [hyL4]
      have hbern := one_sub_mul_le_one_sub_pow ha0 ha1 j
      have hj_mul : (j : ℝ) * (2 / (y * L_y)) ≤ 1 / 4 := by
        calc (j : ℝ) * (2 / (y * L_y))
            ≤ L_y * (2 / (y * L_y)) := mul_le_mul_of_nonneg_right hjL ha0
          _ = 2 / y := by field_simp [hLy_pos.ne']
          _ ≤ 2 / 16 := div_le_div_of_nonneg_left zero_le_two (by norm_num) hy16
          _ ≤ 1 / 4 := by norm_num
      have h1m : (3 / 4 : ℝ) ≤ (1 - 2 / (y * L_y)) ^ j := by linarith only [hbern, hj_mul]
      have hNN : 0 ≤ L_y * (1 - 2 / (y * L_y)) :=
        mul_nonneg hLy_pos.le (by linarith only [ha1])
      have hLN_pow : (3 / 4 : ℝ) * L_y ^ j ≤ Lt N ^ j := by
        calc (3 / 4 : ℝ) * L_y ^ j
            ≤ (1 - 2 / (y * L_y)) ^ j * L_y ^ j :=
              mul_le_mul_of_nonneg_right h1m (by positivity)
          _ = (L_y * (1 - 2 / (y * L_y))) ^ j := by rw [mul_comm, mul_pow]
          _ ≤ Lt N ^ j := pow_le_pow_left₀ hNN hLN_ge j
      linarith only [hT₀_pow, hLN_pow]
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr j.factorial_pos
    have hsum_drop :
        ∑ t ∈ Finset.Icc T₀ (N - 1), S t * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) ≤
          ∑ b ∈ omegaShell j (N : ℝ), (b : ℝ)⁻¹ := by
      have hterm_nn : ∀ t ∈ Finset.Icc 1 (N - 1),
          0 ≤ S t * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) := fun t ht ↦ by
        have ht1 : (0 : ℝ) < (t : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp ht).1
        have hdiff_nn : 0 ≤ (t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹ := by
          refine sub_nonneg.mpr (inv_anti₀ ht1 ?_); push_cast; linarith only
        exact mul_nonneg (Nat.cast_nonneg _) hdiff_nn
      have hSN_nn : 0 ≤ S N * (N : ℝ)⁻¹ := mul_nonneg (Nat.cast_nonneg _) (by positivity)
      calc ∑ t ∈ Finset.Icc T₀ (N - 1), S t * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹)
          ≤ ∑ t ∈ Finset.Icc 1 (N - 1), S t * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) :=
            Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun t ht _ ↦ hterm_nn t ht
        _ ≤ S N * (N : ℝ)⁻¹ +
              ∑ t ∈ Finset.Icc 1 (N - 1), S t * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) := by
            linarith only [hSN_nn]
        _ = ∑ b ∈ omegaShell j (N : ℝ), (b : ℝ)⁻¹ := (hsum_a.trans habel).symm
    have htel_eq : ∑ t ∈ Finset.Icc T₀ (N - 1), (Lt (t + 1) ^ j - Lt t ^ j) =
        Lt N ^ j - Lt T₀ ^ j := by
      have h1 := telescoping_sub_Icc (fun t ↦ Lt t ^ j) hT₀_le_N
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h1
    calc c_low * (L_y ^ j / (j.factorial : ℝ))
        ≤ (c₁ / (2 * Real.exp 1) * (3 / 16)) * (L_y ^ j / (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ c₁ / (2 * Real.exp 1) * ((Lt N ^ j - Lt T₀ ^ j) / (j.factorial : ℝ)) := by
          rw [mul_assoc, ← mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right htel_pow hfac_pos.le) (by positivity)
      _ = ∑ t ∈ Finset.Icc T₀ (N - 1),
            c₁ / (2 * Real.exp 1) * ((Lt (t + 1) ^ j - Lt t ^ j) / (j.factorial : ℝ)) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, htel_eq]
      _ ≤ ∑ t ∈ Finset.Icc T₀ (N - 1), S t * ((t : ℝ)⁻¹ - ((t + 1 : ℕ) : ℝ)⁻¹) :=
          Finset.sum_le_sum ht_step
      _ ≤ ∑ b ∈ omegaShell j (N : ℝ), (b : ℝ)⁻¹ := hsum_drop

end SteinhausMultiplicative

end

end
