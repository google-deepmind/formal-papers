module

public import PaperLib.Combinatorics.SetFamily.PoissonChernoff
public import PaperLib.Combinatorics.SetFamily.RationalExpBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Double-Sampling Tail Bounds for Haussler–Welzl

This module proves the five quantitative combinatorial/Poisson–Chernoff strict `< 1` inequalities
needed in the Haussler–Welzl $\varepsilon$-net proof across all regimes of `d ≥ 1` and `T > 1`:

1. **`d = 1`, `4 ≤ m ≤ 50`** (`SetFamily.d1_small_m_bound`): exact natural-number verification over
   the 47 small values `m = 4, …, 50` using explicit 6-step/7-step Taylor rational bounds and
   `decide`.
2. **General split-product bound** (`split_poly4_bound`, `interval_tm_lo`): combines
   `SetFamily.choose_sub_div_choose_eq_prod` and `SetFamily.prod_ratio_le_exp_split` at `m / 2` to
   separate linear-in-`d` exponents from `O(1)` floor rounding terms.
3. **`d = 1`, `6 ≤ T ≤ 27` and `27 ≤ T`** (`SetFamily.d1_mid_T_bound`,
   `SetFamily.d1_large_T_bound`): 6-interval `{2, 3, 5}`-smooth `Qp` cover on `[6, 27]` and single
   tangent-line analytic bound on `[27, ∞)` (`c = 16`, `θ = 7 / 8`).
4. **`d ≥ 2`, `1 < T ≤ 27` and `27 ≤ T`** (`SetFamily.d2_mid_T_bound`,
   `SetFamily.d2_large_T_bound`): 11-interval `{2, 3, 5}`-smooth `Qp` cover on `[1, 27]` and
   tangent-line analytic bound on `[27, ∞)` (`c = 8`, `θ = 9 / 10`).

## Main declarations

- `SetFamily.DoubleSamplingTarget`
- `SetFamily.T_mul_log_strictMonoOn`
- `SetFamily.m_lower_bound`
- `SetFamily.d1_small_m_bound`, `SetFamily.d1_mid_T_bound`, `SetFamily.d1_large_T_bound`
- `SetFamily.d2_mid_T_bound`, `SetFamily.d2_large_T_bound`

## References

* Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang Zhou, *Piercing Independent Sets in Graphs without
  Large Induced Matching*, arXiv:2403.19737 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace SetFamily

open Finset

/-! ### 1. Shared Floor, Monotonicity, and Split-Product Lemmas -/

section SharedBounds

/-- Target combinatorial/Poisson–Chernoff strict `< 1` inequality at VC-dimension bound `d`,
oversampling factor `c`, cutoff `θ`, inverse threshold `T`, and sample size `m`. -/
abbrev DoubleSamplingTarget (d c : ℕ) (θ T : ℝ) (m : ℕ) : Prop :=
  let k := c * m
  let t := Nat.floor (θ * (k : ℝ) / T)
  1 ≤ t ∧ t ≤ k ∧
    (∑ i ∈ Iic d, (m + k).choose i : ℝ) *
        (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) +
      Real.exp (-(k : ℝ) * (1 / T) * (θ * Real.log θ + 1 - θ)) < 1

/-- `T ↦ 2 * T * Real.log (11 * T)` is strictly monotone on `[1, ∞)`. -/
theorem T_mul_log_strictMonoOn :
    StrictMonoOn (fun T : ℝ ↦ 2 * T * Real.log (11 * T)) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : (1 : ℝ) ≤ a := ha
  have hlog_pos : 0 < Real.log (11 * a) := Real.log_pos (by linarith)
  have hlog_lt : Real.log (11 * a) < Real.log (11 * b) :=
    Real.log_lt_log (by linarith) (by linarith)
  calc 2 * a * Real.log (11 * a) < 2 * b * Real.log (11 * a) :=
        mul_lt_mul_of_pos_right (by linarith) hlog_pos
    _ < 2 * b * Real.log (11 * b) :=
        mul_lt_mul_of_pos_left hlog_lt (by linarith)

/-- For `1 ≤ d` and `1 < T`, `m = ⌊2 * d * T * Real.log (11 * T)⌋₊` satisfies `4 ≤ m` and
`2 * d * T * Real.log (11 * T) - 1 < m`. -/
theorem m_lower_bound {d : ℕ} {T : ℝ} (hd : 1 ≤ d) (hT : 1 < T) :
    let m := Nat.floor (2 * (d : ℝ) * T * Real.log (11 * T))
    4 ≤ m ∧ 2 * (d : ℝ) * T * Real.log (11 * T) - 1 < (m : ℝ) := by
  have h11 : (2 : ℝ) < Real.log (11 * T) :=
    lt_trans (by norm_num)
      (log_eleven_bounds.1.trans_lt (Real.log_lt_log (by norm_num) (by linarith)))
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h4 : (4 : ℝ) ≤ 2 * (d : ℝ) * T * Real.log (11 * T) := by
    calc (4 : ℝ) = 2 * 1 * 1 * 2 := by ring
      _ ≤ 2 * (d : ℝ) * T * Real.log (11 * T) := by gcongr
  exact ⟨Nat.le_floor h4, Nat.sub_one_lt_floor _⟩

private lemma div_sub_div_m_le {d m : ℕ} {T : ℝ} (hT : 0 < T)
    (hm_lo : 2 * (d : ℝ) * T * Real.log (11 * T) - 1 < (m : ℝ)) :
    2 * (d : ℝ) * Real.log (11 * T) - 1 / T ≤ (m : ℝ) / T := by
  rw [le_div_iff₀ hT]
  calc (2 * (d : ℝ) * Real.log (11 * T) - 1 / T) * T
      = 2 * (d : ℝ) * T * Real.log (11 * T) - 1 := by field_simp
    _ ≤ (m : ℝ) := hm_lo.le

private lemma log_eleven_mul_27_le {T : ℝ} (hT27 : 27 ≤ T) :
    (5693730 / 10 ^ 6 : ℝ) ≤ Real.log (11 * T) := by
  have hlog27 : Real.log (11 * 27) = Real.log 11 + 3 * Real.log 3 := by
    rw [Real.log_mul (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]
    ring
  have hle : Real.log (11 * 27) ≤ Real.log (11 * T) := Real.log_le_log (by norm_num) (by linarith)
  linarith [log_eleven_bounds.1, Real.log_three_gt_d9, hlog27, hle]

private lemma t_bounds_of_floor {c m k t : ℕ} {T θ : ℝ} (hc : 0 < c) (hm : 0 < m) (hT : 1 < T)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hk : k = c * m) (ht : t = Nat.floor (θ * (k : ℝ) / T))
    (h2 : (2 : ℝ) ≤ θ * (k : ℝ) / T) : 1 ≤ t ∧ t ≤ k := by
  have h1t : 1 ≤ t := by rw [ht]; exact Nat.le_floor (by linarith)
  have htk : (t : ℝ) < (k : ℝ) := by
    have hle : (t : ℝ) ≤ θ * (k : ℝ) / T := by rw [ht]; exact Nat.floor_le (by positivity)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by rw [hk]; positivity
    have hlt : θ * (k : ℝ) / T < (k : ℝ) := by
      calc θ * (k : ℝ) / T < 1 * (k : ℝ) / T := div_lt_div_of_pos_right (by nlinarith) (by linarith)
        _ < 1 * (k : ℝ) / 1 := div_lt_div_of_pos_left (by positivity) zero_lt_one hT
        _ = (k : ℝ) := by ring
    exact hle.trans_lt hlt
  exact ⟨h1t, (Nat.cast_lt.mp htk).le⟩

private lemma d1_t_ge_one {m k t : ℕ} {T : ℝ} (hm : 0 < m) (hT1 : 1 < T)
    (hm_lo : 2 * T * Real.log (11 * T) - 1 < (m : ℝ)) (hk : k = 16 * m)
    (ht : t = Nat.floor ((7 / 8 : ℝ) * (k : ℝ) / T)) : 1 ≤ t ∧ t ≤ k := by
  refine t_bounds_of_floor (c := 16) (m := m) (k := k) (t := t) (by decide) hm hT1 (by norm_num)
    (by norm_num) hk ht ?_
  have hL2 : (2 : ℝ) < Real.log (11 * T) :=
    lt_trans (by norm_num)
      (log_eleven_bounds.1.trans_lt (Real.log_lt_log (by norm_num) (by linarith)))
  have h14 : (7 / 8 : ℝ) * (k : ℝ) / T = 14 * ((m : ℝ) / T) := by rw [hk]; push_cast; ring
  have hm_div := div_sub_div_m_le (d := 1) (T := T) (by linarith) (by simpa using hm_lo)
  have h1T : 1 / T < 1 := (div_lt_one (by linarith)).mpr hT1
  rw [h14]; rw [Nat.cast_one, mul_one] at hm_div; nlinarith

private lemma d2_t_ge_one {d m k t : ℕ} {T : ℝ} (hd : 2 ≤ d) (hm : 0 < m) (hT1 : 1 < T)
    (hm_lo : 2 * (d : ℝ) * T * Real.log (11 * T) - 1 < (m : ℝ)) (hk : k = 8 * m)
    (ht : t = Nat.floor ((9 / 10 : ℝ) * (k : ℝ) / T)) : 1 ≤ t ∧ t ≤ k := by
  refine t_bounds_of_floor (c := 8) (m := m) (k := k) (t := t) (by decide) hm hT1 (by norm_num)
    (by norm_num) hk ht ?_
  have hL2 : (2 : ℝ) < Real.log (11 * T) :=
    lt_trans (by norm_num)
      (log_eleven_bounds.1.trans_lt (Real.log_lt_log (by norm_num) (by linarith)))
  have h9 : (9 / 10 : ℝ) * (k : ℝ) / T = (36 / 5 : ℝ) * ((m : ℝ) / T) := by
    rw [hk]; push_cast; ring
  have hm_div := div_sub_div_m_le (d := d) (T := T) (by linarith) hm_lo
  have h1T : 1 / T < 1 := (div_lt_one (by linarith)).mpr hT1
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [h9]; nlinarith

private lemma split_poly4_bound {d c m k t : ℕ} (hc : 0 < c) (hm : 0 < m)
    {T θ Tlo x1Lo x2Lo : ℝ} (hT : 1 < T) (hTlo : 0 < Tlo) (hTloT : Tlo ≤ T)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hk : k = c * m)
    (hm_lo : 2 * (d : ℝ) * T * Real.log (11 * T) - 1 < (m : ℝ))
    (ht_def : t = Nat.floor (θ * (k : ℝ) / T))
    (hx1_nn : 0 ≤ x1Lo) (hx2_nn : 0 ≤ x2Lo)
    (hx1_le : x1Lo ≤ (t : ℝ) / ((k : ℝ) + (m : ℝ) / 2))
    (hx2_le : x2Lo ≤ (t : ℝ) / ((k : ℝ) + (m : ℝ))) :
    let p3g := fun x : ℝ ↦ 1 + x / 2 + x ^ 2 / 3 + x ^ 3 / 4
    let rate := p3g x1Lo / (2 * (c : ℝ) + 1) + p3g x2Lo / (2 * (c : ℝ) + 2)
    t ≤ k ∧ ((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ) ≤
      Real.exp (-(2 * θ * (c : ℝ) * (d : ℝ) * Real.log (11 * T) * rate -
        ((θ * (c : ℝ) / Tlo + 1) * rate +
          (θ * (c : ℝ) / Tlo) / (2 * (c : ℝ) + 1) * p3g x1Lo))) := by
  intro p3g rate
  have hk_pos : (0 : ℝ) < (k : ℝ) := by rw [hk]; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht_le_real : (t : ℝ) ≤ θ * (k : ℝ) / T := by rw [ht_def]; exact Nat.floor_le (by positivity)
  have ht_lt_k : (t : ℝ) < (k : ℝ) := by
    calc (t : ℝ) ≤ θ * (k : ℝ) / T := ht_le_real
      _ < 1 * (k : ℝ) / T := div_lt_div_of_pos_right (by nlinarith) (by linarith)
      _ < 1 * (k : ℝ) / 1 := div_lt_div_of_pos_left (by positivity) zero_lt_one hT
      _ = (k : ℝ) := by ring
  have htk : t ≤ k := (Nat.cast_lt.mp ht_lt_k).le
  have hx1_lt : (t : ℝ) < (k : ℝ) + (m : ℝ) / 2 := by linarith
  refine ⟨htk, ?_⟩
  rw [choose_sub_div_choose_eq_prod m k t htk]
  refine (prod_ratio_le_exp_split htk hx1_lt).trans (Real.exp_le_exp.mpr ?_)
  set m₁ : ℕ := m / 2
  set x₁ : ℝ := (t : ℝ) / ((k : ℝ) + (m : ℝ) / 2)
  set x₂ : ℝ := (t : ℝ) / ((k : ℝ) + (m : ℝ))
  have hp3g_nn1 : 0 ≤ p3g x1Lo := by dsimp [p3g]; positivity
  have hp3g_nn2 : 0 ≤ p3g x2Lo := by dsimp [p3g]; positivity
  have hrate_nn : 0 ≤ rate := by dsimp [rate]; positivity
  have hm1_ge : ((m : ℝ) - 1) / 2 ≤ (m₁ : ℝ) := by
    have : m ≤ 2 * m₁ + 1 := by omega
    have : (m : ℝ) ≤ 2 * (m₁ : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hm2_ge : (m : ℝ) / 2 ≤ ((m - m₁ : ℕ) : ℝ) := by
    have hm1_le : m₁ ≤ m := Nat.div_le_self m 2
    have h2 : m ≤ 2 * (m - m₁) := by omega
    have : (m : ℝ) ≤ 2 * ((m - m₁ : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hm1_x1 : (t : ℝ) / (2 * (c : ℝ) + 1) - (θ * (c : ℝ) / Tlo) / (2 * (c : ℝ) + 1) ≤
      (m₁ : ℝ) * x₁ := by
    have htm_le : (t : ℝ) / (m : ℝ) ≤ θ * (c : ℝ) / Tlo := by
      calc (t : ℝ) / (m : ℝ) ≤ (θ * (k : ℝ) / T) / (m : ℝ) :=
            div_le_div_of_nonneg_right ht_le_real hm_pos.le
        _ = θ * (c : ℝ) / T := by rw [hk, Nat.cast_mul]; field_simp
        _ ≤ θ * (c : ℝ) / Tlo := div_le_div_of_nonneg_left (by positivity) hTlo hTloT
    have h1 : (((m : ℝ) - 1) / 2) * x₁ ≤ (m₁ : ℝ) * x₁ :=
      mul_le_mul_of_nonneg_right hm1_ge (by dsimp [x₁]; positivity)
    have heq : (((m : ℝ) - 1) / 2) * x₁ =
        (t : ℝ) / (2 * (c : ℝ) + 1) - ((t : ℝ) / (m : ℝ)) / (2 * (c : ℝ) + 1) := by
      dsimp [x₁]; rw [hk, Nat.cast_mul]; field_simp
    have h2 : ((t : ℝ) / (m : ℝ)) / (2 * (c : ℝ) + 1) ≤ (θ * (c : ℝ) / Tlo) / (2 * (c : ℝ) + 1) :=
      div_le_div_of_nonneg_right htm_le (by positivity)
    linarith
  have hm2_x2 : (t : ℝ) / (2 * (c : ℝ) + 2) ≤ ((m - m₁ : ℕ) : ℝ) * x₂ := by
    have h1 : ((m : ℝ) / 2) * x₂ ≤ ((m - m₁ : ℕ) : ℝ) * x₂ :=
      mul_le_mul_of_nonneg_right hm2_ge (by dsimp [x₂]; positivity)
    have heq : ((m : ℝ) / 2) * x₂ = (t : ℝ) / (2 * (c : ℝ) + 2) := by
      dsimp [x₂]; rw [hk, Nat.cast_mul]; field_simp
    linarith
  have hpoly1 :
      (m₁ : ℝ) * x₁ * p3g x1Lo ≤ (m₁ : ℝ) * (x₁ + x₁ ^ 2 / 2 + x₁ ^ 3 / 3 + x₁ ^ 4 / 4) := by
    have hle : p3g x1Lo ≤ p3g x₁ := by dsimp [p3g]; gcongr
    have heq : (m₁ : ℝ) * (x₁ + x₁ ^ 2 / 2 + x₁ ^ 3 / 3 + x₁ ^ 4 / 4) = (m₁ : ℝ) * x₁ * p3g x₁ := by
      dsimp [p3g]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg (Nat.cast_nonneg _) (by dsimp [x₁]; positivity))
  have hpoly2 : ((m - m₁ : ℕ) : ℝ) * x₂ * p3g x2Lo ≤
      ((m - m₁ : ℕ) : ℝ) * (x₂ + x₂ ^ 2 / 2 + x₂ ^ 3 / 3 + x₂ ^ 4 / 4) := by
    have hle : p3g x2Lo ≤ p3g x₂ := by dsimp [p3g]; gcongr
    have heq : ((m - m₁ : ℕ) : ℝ) * (x₂ + x₂ ^ 2 / 2 + x₂ ^ 3 / 3 + x₂ ^ 4 / 4) =
        ((m - m₁ : ℕ) : ℝ) * x₂ * p3g x₂ := by dsimp [p3g]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg (Nat.cast_nonneg _) (by dsimp [x₂]; positivity))
  have ht_lower : 2 * θ * (c : ℝ) * (d : ℝ) * Real.log (11 * T) - (θ * (c : ℝ) / Tlo + 1) ≤
      (t : ℝ) := by
    have htf : θ * (k : ℝ) / T - 1 < (t : ℝ) := by rw [ht_def]; exact Nat.sub_one_lt_floor _
    have hk_eq : θ * (k : ℝ) / T = (θ * (c : ℝ) / T) * (m : ℝ) := by rw [hk, Nat.cast_mul]; ring
    have hm_mul := mul_le_mul_of_nonneg_left hm_lo.le (by positivity : 0 ≤ θ * (c : ℝ) / T)
    have hfrac : θ * (c : ℝ) / T ≤ θ * (c : ℝ) / Tlo :=
      div_le_div_of_nonneg_left (by positivity) hTlo hTloT
    have heq : (θ * (c : ℝ) / T) * (2 * (d : ℝ) * T * Real.log (11 * T) - 1) =
        2 * θ * (c : ℝ) * (d : ℝ) * Real.log (11 * T) - θ * (c : ℝ) / T := by
      have hT0 : T ≠ 0 := by linarith
      field_simp
    linarith
  have h1mul := mul_le_mul_of_nonneg_right hm1_x1 hp3g_nn1
  have h2mul := mul_le_mul_of_nonneg_right hm2_x2 hp3g_nn2
  have hcomb : (t : ℝ) * rate - (θ * (c : ℝ) / Tlo) / (2 * (c : ℝ) + 1) * p3g x1Lo ≤
      (m₁ : ℝ) * (x₁ + x₁ ^ 2 / 2 + x₁ ^ 3 / 3 + x₁ ^ 4 / 4) +
        ((m - m₁ : ℕ) : ℝ) * (x₂ + x₂ ^ 2 / 2 + x₂ ^ 3 / 3 + x₂ ^ 4 / 4) := by
    have hsplit : (t : ℝ) * rate - (θ * (c : ℝ) / Tlo) / (2 * (c : ℝ) + 1) * p3g x1Lo =
        ((t : ℝ) / (2 * (c : ℝ) + 1) - (θ * (c : ℝ) / Tlo) / (2 * (c : ℝ) + 1)) * p3g x1Lo +
          ((t : ℝ) / (2 * (c : ℝ) + 2)) * p3g x2Lo := by dsimp [rate]; ring
    linarith [h1mul.trans hpoly1, h2mul.trans hpoly2]
  have hrate_mul := mul_le_mul_of_nonneg_right ht_lower hrate_nn
  linarith

private lemma interval_tm_lo {c m k t : ℕ} (hc : 0 < c) (hm : 0 < m)
    {T θ Thi mlo tmLo : ℝ} (hT : 0 < T) (hThi : T ≤ Thi) (hmlo_pos : 0 < mlo)
    (hmlo : mlo ≤ (m : ℝ)) (hk : k = c * m) (ht_def : t = Nat.floor (θ * (k : ℝ) / T))
    (hθ : 0 < θ) (htm : tmLo ≤ θ * (c : ℝ) / Thi - 1 / mlo) :
    tmLo / ((c : ℝ) + 1 / 2) ≤ (t : ℝ) / ((k : ℝ) + (m : ℝ) / 2) ∧
      tmLo / ((c : ℝ) + 1) ≤ (t : ℝ) / ((k : ℝ) + (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have htf : θ * (k : ℝ) / T - 1 < (t : ℝ) := by rw [ht_def]; exact Nat.sub_one_lt_floor _
  have htm_le : tmLo ≤ (t : ℝ) / (m : ℝ) := by
    have h1 : θ * (c : ℝ) / T - 1 / (m : ℝ) ≤ (t : ℝ) / (m : ℝ) := by
      rw [← sub_nonneg, show (t : ℝ) / (m : ℝ) - (θ * (c : ℝ) / T - 1 / (m : ℝ)) =
        ((t : ℝ) - (θ * (k : ℝ) / T - 1)) / (m : ℝ) by rw [hk, Nat.cast_mul]; field_simp]
      exact div_nonneg (by linarith [htf]) hm_pos.le
    have h2 : θ * (c : ℝ) / Thi ≤ θ * (c : ℝ) / T :=
      div_le_div_of_nonneg_left (by positivity) hT hThi
    have h3 : 1 / (m : ℝ) ≤ 1 / mlo := one_div_le_one_div_of_le hmlo_pos hmlo
    linarith
  have heq1 : (t : ℝ) / ((k : ℝ) + (m : ℝ) / 2) = ((t : ℝ) / (m : ℝ)) / ((c : ℝ) + 1 / 2) := by
    rw [hk, Nat.cast_mul]; field_simp
  have heq2 : (t : ℝ) / ((k : ℝ) + (m : ℝ)) = ((t : ℝ) / (m : ℝ)) / ((c : ℝ) + 1) := by
    rw [hk, Nat.cast_mul]; field_simp
  rw [heq1, heq2]
  exact ⟨div_le_div_of_nonneg_right htm_le (by positivity),
    div_le_div_of_nonneg_right htm_le (by positivity)⟩

end SharedBounds

/-! ### 2. Small-`m` Verification (`d = 1`, `4 ≤ m ≤ 50`) -/

section SmallM

private def expUb86Check (a b p q : ℕ) : Bool :=
  let D := 8 * b
  let num := 4320 * D ^ 6 + 4320 * a * D ^ 5 + 2160 * a ^ 2 * D ^ 4 +
    720 * a ^ 3 * D ^ 3 + 180 * a ^ 4 * D ^ 2 + 36 * a ^ 5 * D + 7 * a ^ 6
  let den := 4320 * D ^ 6
  a ≤ D ∧ num ^ 8 * q ≤ p * den ^ 8

private def expLb8Val (A B : ℕ) : ℕ × ℕ :=
  (5040 * B ^ 7 + 5040 * A * B ^ 6 + 2520 * A ^ 2 * B ^ 5 + 840 * A ^ 3 * B ^ 4 +
    210 * A ^ 4 * B ^ 3 + 42 * A ^ 5 * B ^ 2 + 7 * A ^ 6 * B + A ^ 7, 5040 * B ^ 7)

private def prodRatio (m k t0 : ℕ) : ℕ × ℕ :=
  (List.range m).foldl (fun (acc : ℕ × ℕ) i ↦
    (acc.1 * (k - t0 + (i + 1)), acc.2 * (k + (i + 1)))) (1, 1)

private def checkRowNat (m tHi : ℕ) : Bool :=
  let S := 100
  let okExp := expUb86Check ((m + 1) * S) (2 * tHi) (11 * tHi) S
  let t0 := (14 * m * S) / tHi
  let pr := prodRatio m (16 * m) t0
  let pNum := (17 * m + 1) * pr.1
  let pDen := pr.2
  let ev := expLb8Val (16 * m * S * 163) (tHi * 20000)
  1 ≤ t0 ∧ t0 ≤ 16 * m ∧ okExp ∧ pNum * ev.1 + ev.2 * pDen < pDen * ev.1

private def tHiList : List ℕ :=
  [103, 118, 132, 145, 158, 171, 184, 196, 208, 220, 232, 244, 255, 267, 278,
   290, 301, 312, 323, 334, 345, 355, 366, 377, 387, 398, 408, 418, 429, 439,
   449, 459, 470, 480, 490, 500, 510, 520, 530, 539, 549, 559, 569, 578, 588,
   598, 607]

private lemma check_all_47 :
    ((List.range 47).zip tHiList).all (fun p ↦ checkRowNat (p.1 + 4) p.2) = true := by
  decide

private lemma tHiList_gt_100 : tHiList.all (fun x ↦ 100 < x) = true := by decide

private lemma expUb86Check_sound {a b p q : ℕ} (hb : 0 < b) (hq : 0 < q)
    (hok : expUb86Check a b p q = true) :
    Real.exp ((a : ℝ) / (b : ℝ)) ≤ (p : ℝ) / (q : ℝ) := by
  dsimp [expUb86Check] at hok; simp only [decide_eq_true_eq] at hok
  obtain ⟨haD, hpow⟩ := hok
  let y : ℝ := (a : ℝ) / (8 * (b : ℝ))
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by dsimp [y]; rw [div_le_one (by positivity)]; exact_mod_cast haD
  have hbd := Real.exp_bound' hy0 hy1 (n := 6) (by decide)
  let D : ℕ := 8 * b
  let num : ℕ := 4320 * D ^ 6 + 4320 * a * D ^ 5 + 2160 * a ^ 2 * D ^ 4 +
    720 * a ^ 3 * D ^ 3 + 180 * a ^ 4 * D ^ 2 + 36 * a ^ 5 * D + 7 * a ^ 6
  let den : ℕ := 4320 * D ^ 6
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hden_pos : (0 : ℝ) < (den : ℝ) := by positivity
  have hbd_eq : Real.exp y ≤ (num : ℝ) / (den : ℝ) := by
    refine hbd.trans_eq ?_
    dsimp [y, num, den, D]; simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    push_cast; norm_num [Nat.factorial]; field_simp; ring
  have h8 := pow_le_pow_left₀ (Real.exp_pos y).le hbd_eq 8
  rw [← Real.exp_natCast_mul] at h8
  have h8y : (8 : ℕ) * y = (a : ℝ) / (b : ℝ) := by dsimp [y]; field_simp
  rw [h8y, div_pow] at h8
  have hpow_r : (num : ℝ) ^ 8 / (den : ℝ) ^ 8 ≤ (p : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hden_pos 8) (by exact_mod_cast hq)]
    exact_mod_cast hpow
  exact h8.trans hpow_r

private lemma expLb8Val_sound {A B : ℕ} (hB : 0 < B) :
    0 < (expLb8Val A B).1 ∧ 0 < (expLb8Val A B).2 ∧
      Real.exp (-(A : ℝ) / (B : ℝ)) ≤ ((expLb8Val A B).2 : ℝ) / ((expLb8Val A B).1 : ℝ) := by
  have h1 : 0 < (expLb8Val A B).1 := by dsimp [expLb8Val]; positivity
  have h2 : 0 < (expLb8Val A B).2 := by dsimp [expLb8Val]; positivity
  refine ⟨h1, h2, ?_⟩
  have hu := Real.sum_le_exp_of_nonneg (x := (A : ℝ) / (B : ℝ)) (by positivity) 8
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have heq : ∑ i ∈ range 8, ((A : ℝ) / (B : ℝ)) ^ i / (i ! : ℝ) =
      ((expLb8Val A B).1 : ℝ) / ((expLb8Val A B).2 : ℝ) := by
    dsimp [expLb8Val]; simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    push_cast; norm_num [Nat.factorial]; field_simp; ring
  rw [heq] at hu
  have hneg : -(A : ℝ) / (B : ℝ) = -((A : ℝ) / (B : ℝ)) := by ring
  rw [hneg, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _)
    (by exact_mod_cast h1), one_mul]
  calc ((expLb8Val A B).1 : ℝ)
      = ((expLb8Val A B).1 : ℝ) / ((expLb8Val A B).2 : ℝ) * ((expLb8Val A B).2 : ℝ) := by
        field_simp
    _ ≤ Real.exp ((A : ℝ) / (B : ℝ)) * ((expLb8Val A B).2 : ℝ) :=
        mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
    _ = ((expLb8Val A B).2 : ℝ) * Real.exp ((A : ℝ) / (B : ℝ)) := mul_comm _ _

private lemma prodRatio_sound (m k t0 : ℕ) (ht0 : t0 ≤ k) :
    ((prodRatio m k t0).1 : ℝ) / ((prodRatio m k t0).2 : ℝ) =
      ∏ i ∈ Icc 1 m, ((k - t0 + i : ℕ) : ℝ) / ((k + i : ℕ) : ℝ) ∧
    0 < (prodRatio m k t0).2 := by
  have hfold : ∀ (n : ℕ) (acc : ℕ × ℕ), 0 < acc.2 →
      ((List.range n).foldl (fun (a : ℕ × ℕ) i ↦
        (a.1 * (k - t0 + (i + 1)), a.2 * (k + (i + 1)))) acc).1 =
        acc.1 * ∏ i ∈ Icc 1 n, (k - t0 + i) ∧
      ((List.range n).foldl (fun (a : ℕ × ℕ) i ↦
        (a.1 * (k - t0 + (i + 1)), a.2 * (k + (i + 1)))) acc).2 =
        acc.2 * ∏ i ∈ Icc 1 n, (k + i) ∧
      0 < ((List.range n).foldl (fun (a : ℕ × ℕ) i ↦
        (a.1 * (k - t0 + (i + 1)), a.2 * (k + (i + 1)))) acc).2 := by
    intro n; induction n with
    | zero => intro acc hacc; simp [hacc]
    | succ n ih =>
      intro acc hacc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2, hpos⟩ := ih acc hacc
      have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      exact ⟨by rw [h1, hIcc, prod_insert (by simp)]; ring,
        by rw [h2, hIcc, prod_insert (by simp)]; ring, Nat.mul_pos hpos (by omega)⟩
  obtain ⟨h1, h2, hpos⟩ := hfold m (1, 1) Nat.one_pos
  dsimp [prodRatio]; refine ⟨?_, hpos⟩
  rw [h1, h2, one_mul, one_mul, prod_div_distrib]; push_cast; rfl

/-- Verified double-sampling bound for `d = 1` when `4 ≤ m ≤ 50` and `1 < T`. -/
theorem d1_small_m_bound {T : ℝ} {m : ℕ} (hT1 : 1 < T)
    (hm_def : m = Nat.floor (2 * T * Real.log (11 * T))) (hm4 : 4 ≤ m) (hm50 : m ≤ 50) :
    DoubleSamplingTarget 1 16 (7 / 8) T m := by
  delta DoubleSamplingTarget
  intro k t
  let tHi : ℕ := tHiList[m - 4]'(by simp [tHiList]; omega)
  have hmem : (m - 4, tHi) ∈ (List.range 47).zip tHiList := by
    have hzip := List.getElem_mem (l := (List.range 47).zip tHiList) (n := m - 4)
      (by simp [tHiList]; omega)
    simpa [List.getElem_zip, List.getElem_range, tHi] using hzip
  have hrow : checkRowNat m tHi = true := by
    have hall := List.all_eq_true.mp check_all_47 (m - 4, tHi) hmem
    simpa [show m - 4 + 4 = m by omega] using hall
  have htHi_gt : 100 < tHi := by
    simpa using List.all_eq_true.mp tHiList_gt_100 tHi (List.getElem_mem _)
  dsimp [checkRowNat] at hrow; simp only [decide_eq_true_eq] at hrow
  obtain ⟨ht0_ge1, ht0_le, hokExp, hnat_lt⟩ := hrow
  let t0 : ℕ := (14 * m * 100) / tHi
  have hexp_ub := expUb86Check_sound (hb := by omega) (hq := by norm_num) hokExp
  have htHi_pos : (0 : ℝ) < (tHi : ℝ) := by exact_mod_cast (by omega : 0 < tHi)
  have hT_lt : T < (tHi : ℝ) / 100 := by
    have h11_pos : (0 : ℝ) < 11 * ((tHi : ℝ) / 100) := by
      have : (100 : ℝ) < (tHi : ℝ) := by exact_mod_cast htHi_gt
      linarith
    have hlog_ge : ((m + 1 : ℕ) : ℝ) * 100 / (2 * (tHi : ℝ)) ≤
        Real.log (11 * ((tHi : ℝ) / 100)) := by
      rw [Real.le_log_iff_exp_le h11_pos]
      simpa [Nat.cast_add, Nat.cast_one, mul_div_assoc] using hexp_ub
    have hm_lt : 2 * T * Real.log (11 * T) < ((m + 1 : ℕ) : ℝ) := by
      rw [hm_def]; simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one _
    have hm_le_rhs : ((m + 1 : ℕ) : ℝ) ≤
        2 * ((tHi : ℝ) / 100) * Real.log (11 * ((tHi : ℝ) / 100)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ge
        (show (0 : ℝ) ≤ 2 * ((tHi : ℝ) / 100) by positivity)
      calc ((m + 1 : ℕ) : ℝ)
          = 2 * ((tHi : ℝ) / 100) * (((m + 1 : ℕ) : ℝ) * 100 / (2 * (tHi : ℝ))) := by field_simp
        _ ≤ 2 * ((tHi : ℝ) / 100) * Real.log (11 * ((tHi : ℝ) / 100)) := hmul
    by_contra hge; push Not at hge
    have h1tHi : (1 : ℝ) ≤ (tHi : ℝ) / 100 := by
      have : (100 : ℝ) < (tHi : ℝ) := by exact_mod_cast htHi_gt
      linarith
    have hmono := T_mul_log_strictMonoOn.monotoneOn h1tHi hT1.le hge
    linarith
  have ht0_le_t : t0 ≤ t := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    have hdiv : (t0 : ℝ) ≤ (14 * (m : ℝ) * 100) / (tHi : ℝ) := by
      rw [le_div_iff₀ htHi_pos]; exact_mod_cast Nat.div_mul_le_self _ _
    have hlt_t : (14 * (m : ℝ) * 100) / (tHi : ℝ) < (7 / 8 : ℝ) * (k : ℝ) / T := by
      have heq : (7 / 8 : ℝ) * (k : ℝ) = 14 * (m : ℝ) := by dsimp [k]; push_cast; ring
      rw [heq]
      have hinv : 100 / (tHi : ℝ) < 1 / T := by
        rw [div_lt_div_iff₀ htHi_pos (by linarith)]; linarith [hT_lt]
      calc (14 * (m : ℝ) * 100) / (tHi : ℝ) = 14 * (m : ℝ) * (100 / (tHi : ℝ)) := by ring
        _ < 14 * (m : ℝ) * (1 / T) := mul_lt_mul_of_pos_left hinv (by positivity)
        _ = 14 * (m : ℝ) / T := by ring
    exact hdiv.trans hlt_t.le
  have ht1 : 1 ≤ t := ht0_ge1.trans ht0_le_t
  have ht_k : t ≤ k := by
    have hle : (t : ℝ) ≤ (7 / 8 : ℝ) * (k : ℝ) / T := Nat.floor_le (by positivity)
    have hlt : (7 / 8 : ℝ) * (k : ℝ) / T < (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; exact_mod_cast (by omega : 0 < k)
      calc (7 / 8 : ℝ) * (k : ℝ) / T < (7 / 8 : ℝ) * (k : ℝ) / 1 :=
            div_lt_div_of_pos_left (by positivity) zero_lt_one hT1
        _ < (k : ℝ) := by linarith
    exact (Nat.cast_lt.mp (hle.trans_lt hlt)).le
  have hsum_eq : (∑ i ∈ Iic 1, (m + k).choose i : ℝ) = ((17 * m + 1 : ℕ) : ℝ) := by
    rw [show Iic 1 = {0, 1} by decide, sum_pair (by decide)]
    simp only [Nat.choose_zero_right, Nat.choose_one_right]; dsimp [k]; push_cast; ring
  obtain ⟨hpr_eq, hpr_pos⟩ := prodRatio_sound m k t0 ht0_le
  have hchoose_le : ((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ) ≤
      ((prodRatio m k t0).1 : ℝ) / ((prodRatio m k t0).2 : ℝ) := by
    rw [hpr_eq, ← choose_sub_div_choose_eq_prod m k t0 ht0_le]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose m (by omega)))
      (Nat.cast_nonneg _)
  obtain ⟨he1_pos, _, hexp_le⟩ := expLb8Val_sound (A := 16 * m * 100 * 163)
    (B := tHi * 20000) (by positivity)
  have hexp_tail :
      Real.exp (-(k : ℝ) * (1 / T) * ((7 / 8 : ℝ) * Real.log (7 / 8) + 1 - 7 / 8)) ≤
        ((expLb8Val (16 * m * 100 * 163) (tHi * 20000)).2 : ℝ) /
          ((expLb8Val (16 * m * 100 * 163) (tHi * 20000)).1 : ℝ) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hexp_le
    have hinv : 100 / (tHi : ℝ) ≤ 1 / T := by
      rw [div_le_div_iff₀ htHi_pos (by linarith)]; linarith [hT_lt]
    have h1 : (16 * (m : ℝ)) * (100 / (tHi : ℝ)) ≤ (16 * (m : ℝ)) * (1 / T) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : (16 * (m : ℝ)) * (100 / (tHi : ℝ)) * (163 / 20000 : ℝ) ≤
        (k : ℝ) * (1 / T) * ((7 / 8 : ℝ) * Real.log (7 / 8) + 1 - 7 / 8) := by
      dsimp [k]; simpa [Nat.cast_mul, Nat.cast_ofNat] using
        mul_le_mul h1 c1_kl_lower' (by positivity) (by positivity)
    have hneg : -((16 * m * 100 * 163 : ℕ) : ℝ) / ((tHi * 20000 : ℕ) : ℝ) =
        -(16 * (m : ℝ) * (100 / (tHi : ℝ)) * (163 / 20000 : ℝ)) := by push_cast; ring
    rw [hneg]; linarith
  refine ⟨ht1, ht_k, ?_⟩
  have hp_pos : (0 : ℝ) < ((prodRatio m (16 * m) t0).2 : ℝ) := by exact_mod_cast hpr_pos
  have he_pos : (0 : ℝ) < ((expLb8Val (16 * m * 100 * 163) (tHi * 20000)).1 : ℝ) := by
    exact_mod_cast he1_pos
  have hlt_real :
      ((17 * m + 1 : ℕ) : ℝ) * ((prodRatio m (16 * m) t0).1 : ℝ) /
          ((prodRatio m (16 * m) t0).2 : ℝ) +
        ((expLb8Val (16 * m * 100 * 163) (tHi * 20000)).2 : ℝ) /
          ((expLb8Val (16 * m * 100 * 163) (tHi * 20000)).1 : ℝ) < 1 := by
    rw [div_add_div _ _ hp_pos.ne' he_pos.ne', div_lt_one (mul_pos hp_pos he_pos)]
    dsimp only [t0]
    have hnat' :
        (17 * m + 1) * (prodRatio m (16 * m) t0).1 *
            (expLb8Val (16 * m * 100 * 163) (tHi * 20000)).1 +
          (prodRatio m (16 * m) t0).2 *
            (expLb8Val (16 * m * 100 * 163) (tHi * 20000)).2 <
        (prodRatio m (16 * m) t0).2 *
          (expLb8Val (16 * m * 100 * 163) (tHi * 20000)).1 := by
      simpa [t0, Nat.mul_comm (expLb8Val _ _).2] using hnat_lt
    exact_mod_cast hnat'
  calc (∑ i ∈ Iic 1, (m + k).choose i : ℝ) *
        (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) +
        Real.exp (-(k : ℝ) * (1 / T) * ((7 / 8 : ℝ) * Real.log (7 / 8) + 1 - 7 / 8))
      ≤ ((17 * m + 1 : ℕ) : ℝ) *
          (((prodRatio m (16 * m) t0).1 : ℝ) / ((prodRatio m (16 * m) t0).2 : ℝ)) +
          ((expLb8Val (16 * m * 100 * 163) (tHi * 20000)).2 : ℝ) /
            ((expLb8Val (16 * m * 100 * 163) (tHi * 20000)).1 : ℝ) := by
        rw [hsum_eq]
        exact add_le_add (mul_le_mul_of_nonneg_left hchoose_le (by positivity)) hexp_tail
    _ < 1 := by simpa [mul_div_assoc] using hlt_real

end SmallM

/-! ### 3. Intermediate-`T` (`[6, 27]`, `[1, 27]`) and Large-`T` (`27 ≤ T`) Bounds -/

section MidAndLargeT

private def checkD1IntervalQ (t : SmoothInterval) : Bool :=
  let (a1, b1, c1, a2, b2, c2, a3, b3, c3) := t
  let Tlo := qSmooth a1 b1 c1
  let Thi := qSmooth a2 b2 c2
  let u := qSmooth a3 b3 c3
  let Llo := qAdd (2397894, 1000000) (qSmoothLogLo a1 b1 c1)
  let mlo := qSub (qMul (2, 1) (qMul Tlo Llo)) (1, 1)
  let tmLo := qSub (qDiv (14, 1) Thi) (qDiv (1, 1) mlo)
  let p1 := qPoly3g (qDiv tmLo (33, 2))
  let p2 := qPoly3g (qDiv tmLo (17, 1))
  let rate := qAdd (qDiv p1 (33, 1)) (qDiv p2 (34, 1))
  let linL := qSub (qAdd (1, 1) (qDiv (34, 1) u)) (qMul (28, 1) rate)
  let pArg := qAdd (qSub (qAdd (qMul linL Llo) (qSmoothLogHi a3 b3 c3)) (2397894, 1000000))
    (qSub (qAdd (qDiv (1, 1) (qMul Tlo u))
      (qAdd (qMul (qAdd (qDiv (14, 1) Tlo) (1, 1)) rate)
        (qMul (qDiv (14, 1) (qMul Tlo (33, 1))) p1))) (1, 1))
  let eArg := qMul (qNeg (qSub (qMul (32, 1) Llo) (qDiv (16, 1) Tlo))) (8159, 1000000)
  qLe (6, 1) Tlo && qLe (0, 1) (qSmoothLogLo a1 b1 c1) && qLt (0, 1) mlo &&
    qLe (0, 1) tmLo && qLe linL (0, 1) && qLe pArg (1, 1) && qLe eArg (1, 1) &&
    qLt (qAdd (qExpRatUb pArg) (qExpRatUb eArg)) (1, 1)

private def d1Intervals : List SmoothInterval :=
  [(1, 1, 0, -2, 3, 0, 4, 2, 0), (-2, 3, 0, 3, 0, 0, 8, 1, -1), (3, 0, 0, 1, 0, 1, 5, 0, 1),
   (1, 0, 1, -1, 3, 0, 9, -1, 0), (-1, 3, 0, 1, 2, 0, 2, 2, 1), (1, 2, 0, 0, 3, 0, 2, 5, -1)]

private lemma check_d1_intervals : d1Intervals.all checkD1IntervalQ = true := by decide

private lemma d1_intervals_cover : coversInterval (6, 1) d1Intervals (27, 1) = true := by decide

private lemma d1_interval_sound {iv : SmoothInterval} (hiv : iv ∈ d1Intervals) {T : ℝ} {m : ℕ}
    (hTlo : qToReal (qSmooth iv.1 iv.2.1 iv.2.2.1) ≤ T)
    (hThi : T ≤ qToReal (qSmooth iv.2.2.2.1 iv.2.2.2.2.1 iv.2.2.2.2.2.1))
    (hm_def : m = Nat.floor (2 * T * Real.log (11 * T))) :
    DoubleSamplingTarget 1 16 (7 / 8) T m := by
  delta DoubleSamplingTarget
  intro k t
  rcases iv with ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩
  have hok := List.all_eq_true.mp check_d1_intervals _ hiv
  dsimp [checkD1IntervalQ] at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h6_ok, hlog0_ok⟩, hmlo_ok⟩, htm_ok⟩, hlin_ok⟩, hp_ok⟩, he_ok⟩, htot_ok⟩ := hok
  set Tlo := qSmooth a1 b1 c1
  set Thi := qSmooth a2 b2 c2
  set u := qSmooth a3 b3 c3
  obtain ⟨_, hTlo_d, hTlo_n⟩ := qSmooth_pos a1 b1 c1
  obtain ⟨_, hThi_d, hThi_n⟩ := qSmooth_pos a2 b2 c2
  obtain ⟨_, hu_d, hu_n⟩ := qSmooth_pos a3 b3 c3
  have hTlo_r : 0 < qToReal Tlo := qSmooth_real_pos a1 b1 c1
  have hu_r : 0 < qToReal u := qSmooth_real_pos a3 b3 c3
  have h6_Tlo : (6 : ℝ) ≤ qToReal Tlo := by
    simpa [qToReal_mk] using qLe_sound Nat.one_pos hTlo_d h6_ok
  have hT1 : 1 < T := by linarith only [h6_Tlo, hTlo]
  have hLlo_le := qSmoothLogLo_le a1 b1 c1
  have hlogU_le := le_qSmoothLogHi a3 b3 c3
  set Llo := qAdd (2397894, 1000000) (qSmoothLogLo a1 b1 c1)
  obtain ⟨hLlo_eq, hLlo_d⟩ := qAdd_toReal (2397894, 1000000) _ (by decide) hLlo_le.1
  have hL_le : qToReal Llo ≤ Real.log (11 * T) := by
    rw [hLlo_eq, show qToReal (2397894, 1000000) = 2397894 / 10 ^ 6 by norm_num]
    have h11 : Real.log (11 * qToReal Tlo) ≤ Real.log (11 * T) :=
      Real.log_le_log (by positivity) (by linarith only [hTlo])
    rw [Real.log_mul (by norm_num) hTlo_r.ne'] at h11
    linarith only [h11, log_eleven_bounds.1, hLlo_le.2]
  have hLlo_ge2 : (2397894 / 10 ^ 6 : ℝ) ≤ qToReal Llo := by
    have h0 : 0 ≤ qToReal (qSmoothLogLo a1 b1 c1) := by
      simpa using qLe_sound Nat.one_pos hLlo_le.1 hlog0_ok
    rw [hLlo_eq, show qToReal (2397894, 1000000) = 2397894 / 10 ^ 6 by norm_num]
    linarith only [h0]
  set mlo := qSub (qMul (2, 1) (qMul Tlo Llo)) (1, 1)
  obtain ⟨hmul1_eq, hmul1_d⟩ := qMul_toReal Tlo Llo hTlo_d hLlo_d
  obtain ⟨hmul2_eq, hmul2_d⟩ := qMul_toReal (2, 1) _ Nat.one_pos hmul1_d
  obtain ⟨hmlo_eq, hmlo_d⟩ := qSub_toReal _ (1, 1) hmul2_d Nat.one_pos
  have hmlo_pos : 0 < qToReal mlo := by simpa using qLt_sound Nat.one_pos hmlo_d hmlo_ok
  have hmlo_n : 0 < mlo.1 := qInt_pos hmlo_d hmlo_pos
  have hm_bds := m_lower_bound (d := 1) (by omega) hT1
  have hm4 : 4 ≤ m := by simpa [Nat.cast_one, mul_one, ← hm_def] using hm_bds.1
  have hm_lo : 2 * T * Real.log (11 * T) - 1 < (m : ℝ) := by
    simpa [Nat.cast_one, mul_one, ← hm_def] using hm_bds.2
  have hmlo_le_m : qToReal mlo ≤ (m : ℝ) := by
    have hmlo_val : qToReal mlo = 2 * qToReal Tlo * qToReal Llo - 1 := by
      rw [hmlo_eq, hmul2_eq, hmul1_eq, show qToReal (2, 1) = 2 by norm_num,
        show qToReal (1, 1) = 1 by norm_num]
      ring
    have hLnn : 0 ≤ qToReal Llo := by linarith only [hLlo_ge2]
    have h2 : 2 * qToReal Tlo * qToReal Llo ≤ 2 * T * Real.log (11 * T) := by gcongr
    linarith only [hm_lo, h2, hmlo_val]
  set tmLo := qSub (qDiv (14, 1) Thi) (qDiv (1, 1) mlo)
  obtain ⟨hdA_eq, hdA_d⟩ := qDiv_toReal (14, 1) Thi Nat.one_pos hThi_d hThi_n.ne'
  obtain ⟨hdB_eq, hdB_d⟩ := qDiv_toReal (1, 1) mlo Nat.one_pos hmlo_d hmlo_n.ne'
  obtain ⟨htm_eq, htm_d⟩ := qSub_toReal _ _ hdA_d hdB_d
  have htm_nn : 0 ≤ qToReal tmLo := by simpa using qLe_sound Nat.one_pos htm_d htm_ok
  set x1Lo := qDiv tmLo (33, 2)
  set x2Lo := qDiv tmLo (17, 1)
  obtain ⟨hx1_eq, hx1_d⟩ := qDiv_toReal tmLo (33, 2) htm_d (by decide) (by decide)
  obtain ⟨hx2_eq, hx2_d⟩ := qDiv_toReal tmLo (17, 1) htm_d Nat.one_pos (by decide)
  have hx1_nn : 0 ≤ qToReal x1Lo := by rw [hx1_eq]; exact div_nonneg htm_nn (by norm_num)
  have hx2_nn : 0 ≤ qToReal x2Lo := by rw [hx2_eq]; exact div_nonneg htm_nn (by norm_num)
  have htm_bounds := interval_tm_lo (c := 16) (m := m) (k := k) (t := t) (tmLo := qToReal tmLo)
    (by decide) (by omega) (by linarith only [hT1]) hThi hmlo_pos hmlo_le_m rfl rfl (by norm_num)
    (by
      rw [htm_eq, hdA_eq, hdB_eq, show qToReal (14, 1) = 14 by norm_num,
        show qToReal (1, 1) = 1 by norm_num]
      norm_num)
  have hx1_le : qToReal x1Lo ≤ (t : ℝ) / ((k : ℝ) + (m : ℝ) / 2) := by
    rw [hx1_eq, show qToReal (33, 2) = (16 : ℕ) + 1 / 2 by norm_num]
    exact htm_bounds.1
  have hx2_le : qToReal x2Lo ≤ (t : ℝ) / ((k : ℝ) + (m : ℝ)) := by
    rw [hx2_eq, show qToReal (17, 1) = (16 : ℕ) + 1 by norm_num]
    exact htm_bounds.2
  set p1 := qPoly3g x1Lo
  set p2 := qPoly3g x2Lo
  obtain ⟨hp1_d, hp1_eq⟩ := qPoly3g_toReal x1Lo hx1_d
  obtain ⟨hp2_d, hp2_eq⟩ := qPoly3g_toReal x2Lo hx2_d
  set rate := qAdd (qDiv p1 (33, 1)) (qDiv p2 (34, 1))
  obtain ⟨hr1_eq, hr1_d⟩ := qDiv_toReal p1 (33, 1) hp1_d Nat.one_pos (by decide)
  obtain ⟨hr2_eq, hr2_d⟩ := qDiv_toReal p2 (34, 1) hp2_d Nat.one_pos (by decide)
  obtain ⟨hrate_eq, hrate_d⟩ := qAdd_toReal _ _ hr1_d hr2_d
  set linL := qSub (qAdd (1, 1) (qDiv (34, 1) u)) (qMul (28, 1) rate)
  obtain ⟨hdu_eq, hdu_d⟩ := qDiv_toReal (34, 1) u Nat.one_pos hu_d hu_n.ne'
  obtain ⟨h1u_eq, h1u_d⟩ := qAdd_toReal (1, 1) _ Nat.one_pos hdu_d
  obtain ⟨h28_eq, h28_d⟩ := qMul_toReal (28, 1) rate Nat.one_pos hrate_d
  obtain ⟨hlin_eq, hlin_d⟩ := qSub_toReal _ _ h1u_d h28_d
  have hlin_le0 : qToReal linL ≤ 0 := by simpa using qLe_sound hlin_d Nat.one_pos hlin_ok
  set logU := qSmoothLogHi a3 b3 c3
  have hlogU_d := hlogU_le.1
  obtain ⟨hTu_eq, hTu_d⟩ := qMul_toReal Tlo u hTlo_d hu_d
  obtain ⟨hT33_eq, hT33_d⟩ := qMul_toReal Tlo (33, 1) hTlo_d Nat.one_pos
  obtain ⟨hinvTu_eq, hinvTu_d⟩ := qDiv_toReal (1, 1) (qMul Tlo u) Nat.one_pos hTu_d
    (qMul_fst_pos hTlo_n hu_n).ne'
  obtain ⟨hd14T_eq, hd14T_d⟩ := qDiv_toReal (14, 1) Tlo Nat.one_pos hTlo_d hTlo_n.ne'
  obtain ⟨ha14T_eq, ha14T_d⟩ := qAdd_toReal _ (1, 1) hd14T_d Nat.one_pos
  obtain ⟨hmC1_eq, hmC1_d⟩ := qMul_toReal _ rate ha14T_d hrate_d
  obtain ⟨hd14T33_eq, hd14T33_d⟩ := qDiv_toReal (14, 1) (qMul Tlo (33, 1)) Nat.one_pos hT33_d
    (qMul_fst_pos hTlo_n (by decide)).ne'
  obtain ⟨hmC2_eq, hmC2_d⟩ := qMul_toReal _ p1 hd14T33_d hp1_d
  obtain ⟨hC0a_eq, hC0a_d⟩ := qAdd_toReal _ _ hmC1_d hmC2_d
  obtain ⟨hC0b_eq, hC0b_d⟩ := qAdd_toReal _ _ hinvTu_d hC0a_d
  obtain ⟨hC0c_eq, hC0c_d⟩ := qSub_toReal _ (1, 1) hC0b_d Nat.one_pos
  obtain ⟨hlL_eq, hlL_d⟩ := qMul_toReal linL Llo hlin_d hLlo_d
  obtain ⟨hlU_eq, hlU_d⟩ := qAdd_toReal _ logU hlL_d hlogU_d
  obtain ⟨hl11_eq, hl11_d⟩ := qSub_toReal _ (2397894, 1000000) hlU_d (by decide)
  set pArg := qAdd (qSub (qAdd (qMul linL Llo) logU) (2397894, 1000000))
    (qSub (qAdd (qDiv (1, 1) (qMul Tlo u))
      (qAdd (qMul (qAdd (qDiv (14, 1) Tlo) (1, 1)) rate)
        (qMul (qDiv (14, 1) (qMul Tlo (33, 1))) p1))) (1, 1))
  obtain ⟨hpArg_eq, hpArg_d⟩ := qAdd_toReal _ _ hl11_d hC0c_d
  have hpArg_le1 : qToReal pArg ≤ 1 := by simpa using qLe_sound hpArg_d Nat.one_pos hp_ok
  set eSub := qSub (qMul (32, 1) Llo) (qDiv (16, 1) Tlo)
  obtain ⟨h32L_eq, h32L_d⟩ := qMul_toReal (32, 1) Llo Nat.one_pos hLlo_d
  obtain ⟨hd16T_eq, hd16T_d⟩ := qDiv_toReal (16, 1) Tlo Nat.one_pos hTlo_d hTlo_n.ne'
  obtain ⟨heSub_eq, heSub_d⟩ := qSub_toReal _ _ h32L_d hd16T_d
  obtain ⟨hneSub_eq, hneSub_d⟩ := qNeg_toReal eSub
  set eArg := qMul (qNeg eSub) (8159, 1000000)
  obtain ⟨heArg_eq, heArg_d⟩ := qMul_toReal (qNeg eSub) (8159, 1000000) (hneSub_d ▸ heSub_d)
    (by decide)
  have heArg_le1 : qToReal eArg ≤ 1 := by simpa using qLe_sound heArg_d Nat.one_pos he_ok
  have hsp := split_poly4_bound (d := 1) (c := 16) (m := m) (k := k) (t := t) (by decide)
    (by omega) hT1 hTlo_r hTlo (by norm_num) (by norm_num) rfl (by simpa using hm_lo) rfl
    hx1_nn hx2_nn hx1_le hx2_le
  have ht_bds := d1_t_ge_one (by omega) hT1 hm_lo rfl rfl
  refine ⟨ht_bds.1, hsp.1, ?_⟩
  have hp_ub := qExpRatUb_sound hpArg_d le_rfl hpArg_le1
  have hp_real : (∑ i ∈ Iic 1, (m + k).choose i : ℝ) *
      (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) ≤ qToReal (qExpRatUb pArg) := by
    have h17m : (∑ i ∈ Iic 1, (m + k).choose i : ℝ) = 17 * (m : ℝ) + 1 := by
      rw [show Iic 1 = {0, 1} by decide, sum_pair (by decide)]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, k]; push_cast; ring
    have hL_pos : 0 < Real.log (11 * T) := Real.log_pos (by linarith only [hT1])
    have hm_le : (m : ℝ) ≤ 2 * T * Real.log (11 * T) := by
      rw [hm_def]; exact Nat.floor_le (by positivity)
    have h17_ub : 17 * (m : ℝ) + 1 ≤ T * (34 * Real.log (11 * T) + 1 / qToReal Tlo) := by
      have h1T : 1 / T ≤ 1 / qToReal Tlo := one_div_le_one_div_of_le hTlo_r hTlo
      calc 17 * (m : ℝ) + 1 ≤ 34 * T * Real.log (11 * T) + 1 := by linarith only [hm_le]
        _ = T * (34 * Real.log (11 * T) + 1 / T) := by field_simp
        _ ≤ T * (34 * Real.log (11 * T) + 1 / qToReal Tlo) := by gcongr
    have hlog17 : Real.log (17 * (m : ℝ) + 1) ≤ Real.log (11 * T) - 2397894 / 1000000 +
        qToReal logU + (34 * Real.log (11 * T) + 1 / qToReal Tlo) / qToReal u - 1 := by
      have hposA : 0 < 17 * (m : ℝ) + 1 := by positivity
      have hposB : 0 < 34 * Real.log (11 * T) + 1 / qToReal Tlo := by positivity
      have hl1 := (Real.log_le_log hposA h17_ub).trans_eq
        (Real.log_mul (by linarith only [hT1]) hposB.ne')
      have hlT : Real.log T = Real.log (11 * T) - Real.log 11 := by
        rw [Real.log_mul (by norm_num) (by linarith only [hT1])]; ring
      have hl11 : (2397894 / 1000000 : ℝ) ≤ Real.log 11 := by linarith only [log_eleven_bounds.1]
      have htan := log_le_log_add_div_sub_one hposB hu_r
      linarith only [hl1, hlT, hl11, htan, hlogU_le.2]
    have hpArg_val : qToReal pArg =
        (qToReal linL * qToReal Llo + qToReal logU - 2397894 / 1000000) +
        (1 / (qToReal Tlo * qToReal u) + ((14 / qToReal Tlo + 1) * qToReal rate +
          (14 / qToReal Tlo) / (33 : ℝ) * qToReal p1) - 1) := by
      rw [hpArg_eq, hl11_eq, hlU_eq, hlL_eq, hC0c_eq, hC0b_eq, hinvTu_eq, hTu_eq, hC0a_eq,
        hmC1_eq, ha14T_eq, hd14T_eq, hmC2_eq, hd14T33_eq, hT33_eq,
        show qToReal (1, 1) = 1 by norm_num, show qToReal (14, 1) = 14 by norm_num,
        show qToReal (33, 1) = 33 by norm_num,
        show qToReal (2397894, 1000000) = 2397894 / 1000000 by norm_num]
      ring
    have hlin_val : qToReal linL = 1 + 34 / qToReal u - 28 * qToReal rate := by
      rw [hlin_eq, h1u_eq, hdu_eq, h28_eq, show qToReal (1, 1) = 1 by norm_num,
        show qToReal (34, 1) = 34 by norm_num, show qToReal (28, 1) = 28 by norm_num]
    have hrate_val : qToReal rate =
        (1 + qToReal x1Lo / 2 + qToReal x1Lo ^ 2 / 3 + qToReal x1Lo ^ 3 / 4) / 33 +
        (1 + qToReal x2Lo / 2 + qToReal x2Lo ^ 2 / 3 + qToReal x2Lo ^ 3 / 4) / 34 := by
      rw [hrate_eq, hr1_eq, hr2_eq, hp1_eq, hp2_eq, show qToReal (33, 1) = 33 by norm_num,
        show qToReal (34, 1) = 34 by norm_num]
    have hsp_eq : (2 : ℝ) * (7 / 8) * ((16 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) = 28 := by norm_num
    have hsp2 : (7 / 8 : ℝ) * ((16 : ℕ) : ℝ) / qToReal Tlo + 1 = 14 / qToReal Tlo + 1 := by
      norm_num
    have hsp3 : (7 / 8 : ℝ) * ((16 : ℕ) : ℝ) / qToReal Tlo / (2 * ((16 : ℕ) : ℝ) + 1) =
        14 / qToReal Tlo / 33 := by norm_num
    have h16a : 2 * ((16 : ℕ) : ℝ) + 1 = 33 := by norm_num
    have h16b : 2 * ((16 : ℕ) : ℝ) + 2 = 34 := by norm_num
    have hsp' := hsp.2
    dsimp only at hsp'
    rw [hsp_eq, hsp2, hsp3, h16a, h16b, ← hrate_val, ← hp1_eq] at hsp'
    have hprod_le : (17 * (m : ℝ) + 1) * (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) ≤
        Real.exp (qToReal pArg) := by
      have h17p : 0 < 17 * (m : ℝ) + 1 := by positivity
      rw [← Real.exp_log h17p]
      refine (mul_le_mul_of_nonneg_left hsp' (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have hlin_L : qToReal linL * Real.log (11 * T) ≤ qToReal linL * qToReal Llo :=
        mul_le_mul_of_nonpos_left hL_le hlin_le0
      have hlin_exp : qToReal linL * Real.log (11 * T) =
          Real.log (11 * T) + 34 / qToReal u * Real.log (11 * T) -
            28 * Real.log (11 * T) * qToReal rate := by
        rw [hlin_val]; ring
      have hdiv_eq : (34 * Real.log (11 * T) + 1 / qToReal Tlo) / qToReal u =
          34 / qToReal u * Real.log (11 * T) + 1 / (qToReal Tlo * qToReal u) := by field_simp
      linarith only [hlog17, hlin_L, hlin_exp, hpArg_val, hdiv_eq]
    rw [h17m]
    exact hprod_le.trans hp_ub.2
  have heSub_val : qToReal eSub = 32 * qToReal Llo - 16 / qToReal Tlo := by
    rw [heSub_eq, h32L_eq, hd16T_eq, show qToReal (32, 1) = 32 by norm_num,
      show qToReal (16, 1) = 16 by norm_num]
  have hk_lower : qToReal eSub ≤ (k : ℝ) * (1 / T) := by
    have hk_eq : (k : ℝ) * (1 / T) = 16 * ((m : ℝ) / T) := by dsimp [k]; push_cast; ring
    have hm_div := div_sub_div_m_le (d := 1) (T := T) (by linarith only [hT1])
      (by simpa using hm_lo)
    rw [Nat.cast_one, mul_one] at hm_div
    have h16T_le : 16 * (1 / T) ≤ 16 / qToReal Tlo := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) hTlo_r hTlo
    have hm_mul := mul_le_mul_of_nonneg_left hm_div (by norm_num : (0 : ℝ) ≤ 16)
    linarith only [hk_eq, hm_mul, h16T_le, hL_le, heSub_val]
  have h0eSub : 0 ≤ qToReal eSub := by
    have h16T : 16 / qToReal Tlo ≤ 16 / 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h6_Tlo
    linarith only [hLlo_ge2, h16T, heSub_val]
  have hmul := mul_le_mul hk_lower c1_kl_lower (by norm_num) (h0eSub.trans hk_lower)
  have hexp_le : -(k : ℝ) * (1 / T) * ((7 / 8 : ℝ) * Real.log (7 / 8) + 1 - 7 / 8) ≤
      qToReal eArg := by
    rw [heArg_eq, hneSub_eq, show qToReal (8159, 1000000) = 8159 / 10 ^ 6 by norm_num]
    linarith only [hmul]
  have he_ub := qExpRatUb_sound heArg_d hexp_le heArg_le1
  have hlt := qLt_sound (Nat.mul_pos hp_ub.1 he_ub.1) Nat.one_pos htot_ok
  have hadd := qAdd_toReal (qExpRatUb pArg) (qExpRatUb eArg) hp_ub.1 he_ub.1
  rw [hadd.1, show qToReal (1, 1) = 1 by norm_num] at hlt
  linarith only [hp_real, he_ub.2, hlt]

/-- Verified double-sampling bound for `d = 1` on `6 ≤ T ≤ 27`. -/
theorem d1_mid_T_bound {T : ℝ} {m : ℕ} (hT6 : 6 ≤ T) (hT27 : T ≤ 27)
    (hm_def : m = Nat.floor (2 * T * Real.log (11 * T))) :
    DoubleSamplingTarget 1 16 (7 / 8) T m := by
  obtain ⟨iv, hiv, hlo, hhi⟩ := coversInterval_sound Nat.one_pos Nat.one_pos d1_intervals_cover
    (by simpa using hT6) (by simpa using hT27)
  exact d1_interval_sound hiv hlo hhi hm_def

/-- Verified double-sampling bound for `d = 1` on `27 ≤ T`. -/
theorem d1_large_T_bound {T : ℝ} {m : ℕ} (hT27 : 27 ≤ T)
    (hm_def : m = Nat.floor (2 * T * Real.log (11 * T))) :
    DoubleSamplingTarget 1 16 (7 / 8) T m := by
  delta DoubleSamplingTarget
  intro k t
  have hT1 : 1 < T := by linarith
  have hL27 := log_eleven_mul_27_le hT27
  have hL_pos : 0 < Real.log (11 * T) := by linarith
  have hm_bds := m_lower_bound (d := 1) (by omega) hT1
  have hm4 : 4 ≤ m := by simpa [Nat.cast_one, mul_one, ← hm_def] using hm_bds.1
  have hm_lo : 2 * T * Real.log (11 * T) - 1 < (m : ℝ) := by
    simpa [Nat.cast_one, mul_one, ← hm_def] using hm_bds.2
  have hsp := split_poly4_bound (d := 1) (c := 16) (m := m) (k := k) (t := t) (by decide)
    (by omega) hT1 (by norm_num : (0 : ℝ) < 27) hT27 (by norm_num) (by norm_num) rfl
    (by simpa using hm_lo) rfl le_rfl le_rfl (by positivity) (by positivity)
  refine ⟨(d1_t_ge_one (by omega) hT1 hm_lo rfl rfl).1, hsp.1, ?_⟩
  have hm_le : (m : ℝ) ≤ 2 * T * Real.log (11 * T) := by
    rw [hm_def]; exact Nat.floor_le (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h17m : (∑ i ∈ Iic 1, (m + k).choose i : ℝ) ≤ 18 * (m : ℝ) := by
    rw [show Iic 1 = {0, 1} by decide, sum_pair (by decide)]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, k]; push_cast
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have hlog36 : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; norm_num
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog18m : Real.log (18 * (m : ℝ)) ≤
      (7 / 6 : ℝ) * Real.log (11 * T) - Real.log 11 + 3 * (Real.log 2 + Real.log 3) - 1 := by
    have hm18 : 18 * (m : ℝ) ≤ (36 * T) * Real.log (11 * T) := by linarith
    have hl := Real.log_le_log (by positivity : 0 < 18 * (m : ℝ)) hm18
    have hrhs : Real.log ((36 * T) * Real.log (11 * T)) =
        Real.log 36 + Real.log T + Real.log (Real.log (11 * T)) := by
      rw [Real.log_mul (by positivity) hL_pos.ne', Real.log_mul (by norm_num) (by linarith)]
    have hT_eq : Real.log T = Real.log (11 * T) - Real.log 11 := by
      rw [Real.log_mul (by norm_num) (by linarith)]; ring
    have htan := log_le_log_add_div_sub_one hL_pos (by norm_num : (0 : ℝ) < 6)
    linarith [hl, hrhs, hT_eq, hlog36, hlog6, htan]
  have hp_exp : (18 * (m : ℝ)) * (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) ≤
      Real.exp (-(7 / 10 : ℝ)) := by
    rw [← Real.exp_log (by positivity : 0 < 18 * (m : ℝ))]
    refine (mul_le_mul_of_nonneg_left hsp.2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hlin_neg : (7 / 6 : ℝ) -
        28 * ((1 + (0 : ℝ) / 2 + 0 ^ 2 / 3 + 0 ^ 3 / 4) / (2 * (16 : ℕ) + 1) +
          (1 + (0 : ℝ) / 2 + 0 ^ 2 / 3 + 0 ^ 3 / 4) / (2 * (16 : ℕ) + 2)) ≤ 0 := by norm_num
    have hLmul := mul_le_mul_of_nonpos_left hL27 hlin_neg
    have hsp_eq : (2 : ℝ) * (7 / 8) * (16 : ℕ) * (1 : ℕ) = 28 := by norm_num
    rw [hsp_eq] at hsp
    linarith [hlog18m, hLmul, log_eleven_bounds.1, Real.log_two_lt_d9, Real.log_three_lt_d9]
  have he_exp : Real.exp (-(k : ℝ) * (1 / T) * ((7 / 8 : ℝ) * Real.log (7 / 8) + 1 - 7 / 8)) ≤
      Real.exp (-(7 / 5 : ℝ)) := by
    rw [Real.exp_le_exp]
    have hk_eq : (k : ℝ) * (1 / T) = 16 * ((m : ℝ) / T) := by dsimp [k]; push_cast; ring
    have hm_div := div_sub_div_m_le (d := 1) (T := T) (by linarith) (by simpa using hm_lo)
    rw [Nat.cast_one, mul_one] at hm_div
    have h1T : 1 / T ≤ 1 / 27 := one_div_le_one_div_of_le (by norm_num) hT27
    have hk_div : 32 * (5693730 / 10 ^ 6 : ℝ) - 16 / 27 ≤ (k : ℝ) * (1 / T) := by linarith
    have hmul := mul_le_mul hk_div c1_kl_lower (by norm_num) (by linarith)
    linarith
  have hp_rat : Real.exp (-(7 / 10 : ℝ)) ≤ 2000 / 3890 := by
    refine (exp_neg_le_inv_sum (by norm_num) 2).trans ?_; norm_num [sum_range_succ, Nat.factorial]
  have he_rat : Real.exp (-(7 / 5 : ℝ)) ≤ 50 / 169 := by
    refine (exp_neg_le_inv_sum (by norm_num) 2).trans ?_; norm_num [sum_range_succ, Nat.factorial]
  have h1_lt : (2000 / 3890 : ℝ) + 50 / 169 < 1 := by norm_num
  have hcomb1 : (∑ i ∈ Iic 1, (m + k).choose i : ℝ) *
      (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) ≤
      (18 * (m : ℝ)) * (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) :=
    mul_le_mul_of_nonneg_right h17m (by positivity)
  linarith

private def checkD2IntervalQ (t : SmoothInterval) : Bool :=
  let (a1, b1, c1, a2, b2, c2, a3, b3, c3) := t
  let Tlo := qSmooth a1 b1 c1
  let Thi := qSmooth a2 b2 c2
  let u := qSmooth a3 b3 c3
  let logTlo := qSmoothLogLo a1 b1 c1
  let Llo := qAdd (2397894, 1000000) logTlo
  let mlo := qSub (qMul (4, 1) (qMul Tlo Llo)) (1, 1)
  let tmLo := qSub (qDiv (36, 5) Thi) (qDiv (1, 1) mlo)
  let p1 := qPoly3g (qDiv tmLo (17, 2))
  let p2 := qPoly3g (qDiv tmLo (9, 1))
  let rate := qAdd (qDiv p1 (17, 1)) (qDiv p2 (18, 1))
  let linL := qSub (qAdd (1, 1) (qDiv (18, 1) u)) (qMul (72, 5) rate)
  let cd := qSub (qAdd (qMul linL Llo) (qSmoothLogHi a3 b3 c3)) (2397894, 1000000)
  let c0 := qAdd (qMul (qAdd (qDiv (36, 5) Tlo) (1, 1)) rate)
    (qMul (qDiv (36, 5) (qMul Tlo (17, 1))) p1)
  let pArg := qAdd (qMul (2, 1) cd) c0
  let eArg := qMul (qNeg (qSub (qMul (32, 1) Llo) (qDiv (8, 1) Tlo))) (5175, 1000000)
  let pref := qMul (32, 15) (qExpRatUb (-2, 1))
  qLe (1, 1) Tlo && qLe (0, 1) logTlo && qLt (0, 1) mlo && qLe (0, 1) tmLo &&
    qLe linL (0, 1) && qLe cd (0, 1) && qLe pArg (1, 1) && qLe eArg (1, 1) &&
    qLt (qAdd (qMul pref (qExpRatUb pArg)) (qExpRatUb eArg)) (1, 1)

private def d2Intervals : List SmoothInterval :=
  [(0, 0, 0, -2, 0, 1, 4, 1, 0), (-2, 0, 1, 3, 0, -1, 8, 0, -1), (3, 0, -1, 1, 0, 0, 2, -2, 3),
   (1, 0, 0, -1, 0, 1, 2, 1, 1), (-1, 0, 1, 1, -1, 1, 2, 4, -1), (1, -1, 1, -1, 2, 0, 7, -2, 1),
   (-1, 2, 0, 1, 1, 0, 0, 1, 2), (1, 1, 0, 3, 0, 0, 0, 4, 0), (3, 0, 0, 2, 1, 0, 5, -2, 2),
   (2, 1, 0, 1, 2, 0, 5, 1, 0), (1, 2, 0, 0, 3, 0, 9, 0, -1)]

private lemma check_d2_intervals : d2Intervals.all checkD2IntervalQ = true := by decide

private lemma d2_intervals_cover : coversInterval (1, 1) d2Intervals (27, 1) = true := by decide

private lemma d2_interval_sound {iv : SmoothInterval} (hiv : iv ∈ d2Intervals)
    {d m : ℕ} {T : ℝ} (hd : 2 ≤ d) (hT1 : 1 < T)
    (hTlo : qToReal (qSmooth iv.1 iv.2.1 iv.2.2.1) ≤ T)
    (hThi : T ≤ qToReal (qSmooth iv.2.2.2.1 iv.2.2.2.2.1 iv.2.2.2.2.2.1))
    (hm_def : m = Nat.floor (2 * (d : ℝ) * T * Real.log (11 * T))) :
    DoubleSamplingTarget d 8 (9 / 10) T m := by
  delta DoubleSamplingTarget
  intro k t
  rcases iv with ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩
  have hok := List.all_eq_true.mp check_d2_intervals _ hiv
  dsimp [checkD2IntervalQ] at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1_ok, hlog0_ok⟩, hmlo_ok⟩, htm_ok⟩, hlin_ok⟩, hcd_ok⟩, hp_ok⟩, he_ok⟩,
    htot_ok⟩ := hok
  set Tlo := qSmooth a1 b1 c1
  set Thi := qSmooth a2 b2 c2
  set u := qSmooth a3 b3 c3
  obtain ⟨_, hTlo_d, hTlo_n⟩ := qSmooth_pos a1 b1 c1
  obtain ⟨_, hThi_d, hThi_n⟩ := qSmooth_pos a2 b2 c2
  obtain ⟨_, hu_d, hu_n⟩ := qSmooth_pos a3 b3 c3
  have hTlo_r : 0 < qToReal Tlo := qSmooth_real_pos a1 b1 c1
  have hu_r : 0 < qToReal u := qSmooth_real_pos a3 b3 c3
  have h1Tlo : (1 : ℝ) ≤ qToReal Tlo := by simpa using qLe_sound Nat.one_pos hTlo_d h1_ok
  have hLlo_le := qSmoothLogLo_le a1 b1 c1
  have hlogU_le := le_qSmoothLogHi a3 b3 c3
  set Llo := qAdd (2397894, 1000000) (qSmoothLogLo a1 b1 c1)
  obtain ⟨hLlo_eq, hLlo_d⟩ := qAdd_toReal (2397894, 1000000) _ (by decide) hLlo_le.1
  have hL_le : qToReal Llo ≤ Real.log (11 * T) := by
    rw [hLlo_eq, show qToReal (2397894, 1000000) = 2397894 / 10 ^ 6 by norm_num]
    have h11 : Real.log (11 * qToReal Tlo) ≤ Real.log (11 * T) :=
      Real.log_le_log (by positivity) (by linarith only [hTlo])
    rw [Real.log_mul (by norm_num) hTlo_r.ne'] at h11
    linarith only [h11, log_eleven_bounds.1, hLlo_le.2]
  have hLlo_ge2 : (2397894 / 10 ^ 6 : ℝ) ≤ qToReal Llo := by
    have h0 : 0 ≤ qToReal (qSmoothLogLo a1 b1 c1) := by
      simpa using qLe_sound Nat.one_pos hLlo_le.1 hlog0_ok
    rw [hLlo_eq, show qToReal (2397894, 1000000) = 2397894 / 10 ^ 6 by norm_num]
    linarith only [h0]
  set mlo := qSub (qMul (4, 1) (qMul Tlo Llo)) (1, 1)
  obtain ⟨hmul1_eq, hmul1_d⟩ := qMul_toReal Tlo Llo hTlo_d hLlo_d
  obtain ⟨hmul2_eq, hmul2_d⟩ := qMul_toReal (4, 1) _ Nat.one_pos hmul1_d
  obtain ⟨hmlo_eq, hmlo_d⟩ := qSub_toReal _ (1, 1) hmul2_d Nat.one_pos
  have hmlo_pos : 0 < qToReal mlo := by simpa using qLt_sound Nat.one_pos hmlo_d hmlo_ok
  have hmlo_n : 0 < mlo.1 := qInt_pos hmlo_d hmlo_pos
  have hm_bds := m_lower_bound (d := d) (by omega) hT1
  have hm4 : 4 ≤ m := hm_def ▸ hm_bds.1
  have hm_lo : 2 * (d : ℝ) * T * Real.log (11 * T) - 1 < (m : ℝ) := hm_def ▸ hm_bds.2
  have hmlo_le_m : qToReal mlo ≤ (m : ℝ) := by
    have hmlo_val : qToReal mlo = 4 * qToReal Tlo * qToReal Llo - 1 := by
      rw [hmlo_eq, hmul2_eq, hmul1_eq, show qToReal (4, 1) = 4 by norm_num,
        show qToReal (1, 1) = 1 by norm_num]
      ring
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hLnn : 0 ≤ qToReal Llo := by linarith only [hLlo_ge2]
    have h4 : 4 * qToReal Tlo * qToReal Llo ≤ 2 * (d : ℝ) * T * Real.log (11 * T) := by
      calc 4 * qToReal Tlo * qToReal Llo = 2 * 2 * qToReal Tlo * qToReal Llo := by ring
        _ ≤ 2 * (d : ℝ) * T * Real.log (11 * T) := by gcongr
    linarith only [hm_lo, h4, hmlo_val]
  set tmLo := qSub (qDiv (36, 5) Thi) (qDiv (1, 1) mlo)
  obtain ⟨hdA_eq, hdA_d⟩ := qDiv_toReal (36, 5) Thi (by decide) hThi_d hThi_n.ne'
  obtain ⟨hdB_eq, hdB_d⟩ := qDiv_toReal (1, 1) mlo Nat.one_pos hmlo_d hmlo_n.ne'
  obtain ⟨htm_eq, htm_d⟩ := qSub_toReal _ _ hdA_d hdB_d
  have htm_nn : 0 ≤ qToReal tmLo := by simpa using qLe_sound Nat.one_pos htm_d htm_ok
  set x1Lo := qDiv tmLo (17, 2)
  set x2Lo := qDiv tmLo (9, 1)
  obtain ⟨hx1_eq, hx1_d⟩ := qDiv_toReal tmLo (17, 2) htm_d (by decide) (by decide)
  obtain ⟨hx2_eq, hx2_d⟩ := qDiv_toReal tmLo (9, 1) htm_d Nat.one_pos (by decide)
  have hx1_nn : 0 ≤ qToReal x1Lo := by rw [hx1_eq]; exact div_nonneg htm_nn (by norm_num)
  have hx2_nn : 0 ≤ qToReal x2Lo := by rw [hx2_eq]; exact div_nonneg htm_nn (by norm_num)
  have htm_bounds := interval_tm_lo (c := 8) (m := m) (k := k) (t := t) (tmLo := qToReal tmLo)
    (by decide) (by omega) (by linarith only [hT1]) hThi hmlo_pos hmlo_le_m rfl rfl (by norm_num)
    (by
      rw [htm_eq, hdA_eq, hdB_eq, show qToReal (36, 5) = 36 / 5 by norm_num,
        show qToReal (1, 1) = 1 by norm_num]
      norm_num)
  have hx1_le : qToReal x1Lo ≤ (t : ℝ) / ((k : ℝ) + (m : ℝ) / 2) := by
    rw [hx1_eq, show qToReal (17, 2) = (8 : ℕ) + 1 / 2 by norm_num]
    exact htm_bounds.1
  have hx2_le : qToReal x2Lo ≤ (t : ℝ) / ((k : ℝ) + (m : ℝ)) := by
    rw [hx2_eq, show qToReal (9, 1) = (8 : ℕ) + 1 by norm_num]
    exact htm_bounds.2
  set p1 := qPoly3g x1Lo
  set p2 := qPoly3g x2Lo
  obtain ⟨hp1_d, hp1_eq⟩ := qPoly3g_toReal x1Lo hx1_d
  obtain ⟨hp2_d, hp2_eq⟩ := qPoly3g_toReal x2Lo hx2_d
  set rate := qAdd (qDiv p1 (17, 1)) (qDiv p2 (18, 1))
  obtain ⟨hr1_eq, hr1_d⟩ := qDiv_toReal p1 (17, 1) hp1_d Nat.one_pos (by decide)
  obtain ⟨hr2_eq, hr2_d⟩ := qDiv_toReal p2 (18, 1) hp2_d Nat.one_pos (by decide)
  obtain ⟨hrate_eq, hrate_d⟩ := qAdd_toReal _ _ hr1_d hr2_d
  set linL := qSub (qAdd (1, 1) (qDiv (18, 1) u)) (qMul (72, 5) rate)
  obtain ⟨hdu_eq, hdu_d⟩ := qDiv_toReal (18, 1) u Nat.one_pos hu_d hu_n.ne'
  obtain ⟨h1u_eq, h1u_d⟩ := qAdd_toReal (1, 1) _ Nat.one_pos hdu_d
  obtain ⟨h72_eq, h72_d⟩ := qMul_toReal (72, 5) rate (by decide) hrate_d
  obtain ⟨hlin_eq, hlin_d⟩ := qSub_toReal _ _ h1u_d h72_d
  have hlin_le0 : qToReal linL ≤ 0 := by simpa using qLe_sound hlin_d Nat.one_pos hlin_ok
  set logU := qSmoothLogHi a3 b3 c3
  have hlogU_d := hlogU_le.1
  obtain ⟨hlL_eq, hlL_d⟩ := qMul_toReal linL Llo hlin_d hLlo_d
  obtain ⟨hlU_eq, hlU_d⟩ := qAdd_toReal _ logU hlL_d hlogU_d
  set cd := qSub (qAdd (qMul linL Llo) logU) (2397894, 1000000)
  obtain ⟨hcd_eq, hcd_d⟩ := qSub_toReal _ (2397894, 1000000) hlU_d (by decide)
  have hcd_le0 : qToReal cd ≤ 0 := by simpa using qLe_sound hcd_d Nat.one_pos hcd_ok
  obtain ⟨hT17_eq, hT17_d⟩ := qMul_toReal Tlo (17, 1) hTlo_d Nat.one_pos
  obtain ⟨hdT_eq, hdT_d⟩ := qDiv_toReal (36, 5) Tlo (by decide) hTlo_d hTlo_n.ne'
  obtain ⟨haT_eq, haT_d⟩ := qAdd_toReal _ (1, 1) hdT_d Nat.one_pos
  obtain ⟨hmC1_eq, hmC1_d⟩ := qMul_toReal _ rate haT_d hrate_d
  obtain ⟨hdT17_eq, hdT17_d⟩ := qDiv_toReal (36, 5) (qMul Tlo (17, 1)) (by decide) hT17_d
    (qMul_fst_pos hTlo_n (by decide)).ne'
  obtain ⟨hmC2_eq, hmC2_d⟩ := qMul_toReal _ p1 hdT17_d hp1_d
  set c0 := qAdd (qMul (qAdd (qDiv (36, 5) Tlo) (1, 1)) rate)
    (qMul (qDiv (36, 5) (qMul Tlo (17, 1))) p1)
  obtain ⟨hc0_eq, hc0_d⟩ := qAdd_toReal _ _ hmC1_d hmC2_d
  obtain ⟨h2cd_eq, h2cd_d⟩ := qMul_toReal (2, 1) cd Nat.one_pos hcd_d
  set pArg := qAdd (qMul (2, 1) cd) c0
  obtain ⟨hpArg_eq, hpArg_d⟩ := qAdd_toReal _ _ h2cd_d hc0_d
  have hpArg_le1 : qToReal pArg ≤ 1 := by simpa using qLe_sound hpArg_d Nat.one_pos hp_ok
  set eSub := qSub (qMul (32, 1) Llo) (qDiv (8, 1) Tlo)
  obtain ⟨h32L_eq, h32L_d⟩ := qMul_toReal (32, 1) Llo Nat.one_pos hLlo_d
  obtain ⟨hd8T_eq, hd8T_d⟩ := qDiv_toReal (8, 1) Tlo Nat.one_pos hTlo_d hTlo_n.ne'
  obtain ⟨heSub_eq, heSub_d⟩ := qSub_toReal _ _ h32L_d hd8T_d
  obtain ⟨hneSub_eq, hneSub_d⟩ := qNeg_toReal eSub
  set eArg := qMul (qNeg eSub) (5175, 1000000)
  obtain ⟨heArg_eq, heArg_d⟩ := qMul_toReal (qNeg eSub) (5175, 1000000) (hneSub_d ▸ heSub_d)
    (by decide)
  have heArg_le1 : qToReal eArg ≤ 1 := by simpa using qLe_sound heArg_d Nat.one_pos he_ok
  have hsp := split_poly4_bound (d := d) (c := 8) (m := m) (k := k) (t := t) (by decide)
    (by omega) hT1 hTlo_r hTlo (by norm_num) (by norm_num) rfl hm_lo rfl hx1_nn hx2_nn hx1_le
    hx2_le
  have ht_bds := d2_t_ge_one hd (by omega) hT1 hm_lo rfl rfl
  refine ⟨ht_bds.1, hsp.1, ?_⟩
  have h17d : 17 * d ≤ m + k := by
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hL2 : (2 : ℝ) < Real.log (11 * T) :=
      lt_trans (by norm_num)
        (log_eleven_bounds.1.trans_lt (Real.log_lt_log (by norm_num) (by linarith only [hT1])))
    have hm_ge_2d : 2 * d ≤ m := by
      exact_mod_cast (show (2 * (d : ℝ) ≤ (m : ℝ)) by
        have hmul : 2 * (d : ℝ) * 1 * 2 ≤ 2 * (d : ℝ) * T * Real.log (11 * T) := by
          gcongr
        linarith only [hm_lo, hmul, hd_r])
    dsimp [k]; omega
  have hpref_sum := sum_choose_Iic_le hd h17d
  have he2_ub := qExpRatUb_sound (u := -2) (q := (-2, 1)) Nat.one_pos (by norm_num) (by norm_num)
  have hpref_mul := qMul_toReal (32, 15) (qExpRatUb (-2, 1)) (by decide) he2_ub.1
  have hpref_e2 : (16 / 15 : ℝ) * (2 / Real.exp 2) ≤
      qToReal (qMul (32, 15) (qExpRatUb (-2, 1))) := by
    rw [hpref_mul.1, show qToReal (32, 15) = 32 / 15 by norm_num]
    rw [show Real.exp 2 = (Real.exp (-2))⁻¹ by rw [Real.exp_neg, inv_inv], div_inv_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left he2_ub.2 (by norm_num : (0 : ℝ) ≤ 32 / 15)
    linarith only [hmul]
  have hp_ub := qExpRatUb_sound hpArg_d le_rfl hpArg_le1
  have hp_real : (∑ i ∈ Iic d, (m + k).choose i : ℝ) *
      (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) ≤
      qToReal (qMul (qMul (32, 15) (qExpRatUb (-2, 1))) (qExpRatUb pArg)) := by
    have hL_pos : 0 < Real.log (11 * T) := Real.log_pos (by linarith only [hT1])
    have hm_le : (m : ℝ) ≤ 2 * (d : ℝ) * T * Real.log (11 * T) := by
      rw [hm_def]; exact Nat.floor_le (by positivity)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by
      rw [show m + k = 9 * m by dsimp [k]; omega, Nat.cast_mul]; positivity
    have hlog_base : Real.log (Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) ≤
        Real.log (11 * T) - 2397894 / 1000000 + qToReal logU +
          18 / qToReal u * Real.log (11 * T) := by
      have hN_le : Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ) ≤
          Real.exp 1 * T * (18 * Real.log (11 * T)) := by
        have hmk : ((m + k : ℕ) : ℝ) = 9 * (m : ℝ) := by dsimp [k]; push_cast; ring
        rw [hmk]
        calc Real.exp 1 * (9 * (m : ℝ)) / (d : ℝ)
            ≤ Real.exp 1 * (9 * (2 * (d : ℝ) * T * Real.log (11 * T))) / (d : ℝ) := by gcongr
          _ = Real.exp 1 * T * (18 * Real.log (11 * T)) := by field_simp; ring
      have hposA : 0 < Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ) := by positivity
      have hl := Real.log_le_log hposA hN_le
      have hrhs : Real.log (Real.exp 1 * T * (18 * Real.log (11 * T))) =
          1 + Real.log T + Real.log (18 * Real.log (11 * T)) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (Real.exp_pos 1).ne' (by linarith only [hT1]), Real.log_exp]
      have hlT : Real.log T = Real.log (11 * T) - Real.log 11 := by
        rw [Real.log_mul (by norm_num) (by linarith only [hT1])]; ring
      have htan := log_le_log_add_div_sub_one (by positivity : 0 < 18 * Real.log (11 * T)) hu_r
      have hl11 : (2397894 / 1000000 : ℝ) ≤ Real.log 11 := by linarith only [log_eleven_bounds.1]
      have hdiv : (18 * Real.log (11 * T)) / qToReal u = 18 / qToReal u * Real.log (11 * T) := by
        ring
      linarith only [hl, hrhs, hlT, htan, hl11, hlogU_le.2, hdiv]
    have hlin_val : qToReal linL = 1 + 18 / qToReal u - (72 / 5 : ℝ) * qToReal rate := by
      rw [hlin_eq, h1u_eq, hdu_eq, h72_eq, show qToReal (1, 1) = 1 by norm_num,
        show qToReal (18, 1) = 18 by norm_num, show qToReal (72, 5) = 72 / 5 by norm_num]
    have hcd_val : qToReal cd = qToReal linL * qToReal Llo + qToReal logU - 2397894 / 1000000 := by
      rw [hcd_eq, hlU_eq, hlL_eq, show qToReal (2397894, 1000000) = 2397894 / 1000000 by norm_num]
    have hc0_val : qToReal c0 = ((36 / 5 : ℝ) / qToReal Tlo + 1) * qToReal rate +
        ((36 / 5 : ℝ) / qToReal Tlo) / 17 * qToReal p1 := by
      rw [hc0_eq, hmC1_eq, haT_eq, hdT_eq, hmC2_eq, hdT17_eq, hT17_eq,
        show qToReal (36, 5) = 36 / 5 by norm_num, show qToReal (1, 1) = 1 by norm_num,
        show qToReal (17, 1) = 17 by norm_num]
      ring
    have hrate_val : qToReal rate =
        (1 + qToReal x1Lo / 2 + qToReal x1Lo ^ 2 / 3 + qToReal x1Lo ^ 3 / 4) / 17 +
        (1 + qToReal x2Lo / 2 + qToReal x2Lo ^ 2 / 3 + qToReal x2Lo ^ 3 / 4) / 18 := by
      rw [hrate_eq, hr1_eq, hr2_eq, hp1_eq, hp2_eq, show qToReal (17, 1) = 17 by norm_num,
        show qToReal (18, 1) = 18 by norm_num]
    have hpArg_val : qToReal pArg = 2 * qToReal cd + qToReal c0 := by
      rw [hpArg_eq, h2cd_eq, show qToReal (2, 1) = 2 by norm_num]
    have hsp2 : (9 / 10 : ℝ) * ((8 : ℕ) : ℝ) / qToReal Tlo + 1 =
        (36 / 5 : ℝ) / qToReal Tlo + 1 := by norm_num
    have hsp3 : (9 / 10 : ℝ) * ((8 : ℕ) : ℝ) / qToReal Tlo / (2 * ((8 : ℕ) : ℝ) + 1) =
        (36 / 5 : ℝ) / qToReal Tlo / 17 := by norm_num
    have hsp_eq : (2 : ℝ) * (9 / 10) * ((8 : ℕ) : ℝ) * (d : ℝ) = (d : ℝ) * (72 / 5) := by ring
    have h8a : 2 * ((8 : ℕ) : ℝ) + 1 = 17 := by norm_num
    have h8b : 2 * ((8 : ℕ) : ℝ) + 2 = 18 := by norm_num
    have hsp' := hsp.2
    dsimp only at hsp'
    rw [hsp2, hsp3, hsp_eq, h8a, h8b, ← hrate_val, ← hp1_eq, ← hc0_val] at hsp'
    have hpow_le : (Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) ^ d *
        (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) ≤ Real.exp (qToReal pArg) := by
      have hbase_pos : 0 < Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ) := by positivity
      rw [← Real.exp_log hbase_pos, ← Real.exp_natCast_mul]
      refine (mul_le_mul_of_nonneg_left hsp' (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have hlin_L : qToReal linL * Real.log (11 * T) ≤ qToReal linL * qToReal Llo :=
        mul_le_mul_of_nonpos_left hL_le hlin_le0
      have hlin_exp : qToReal linL * Real.log (11 * T) =
          Real.log (11 * T) + 18 / qToReal u * Real.log (11 * T) -
            (72 / 5 : ℝ) * Real.log (11 * T) * qToReal rate := by
        rw [hlin_val]; ring
      have hcd_inst : (d : ℝ) * (Real.log (Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) -
          (72 / 5 : ℝ) * Real.log (11 * T) * qToReal rate) ≤ 2 * qToReal cd := by
        have hstep : Real.log (Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) -
            (72 / 5 : ℝ) * Real.log (11 * T) * qToReal rate ≤ qToReal cd := by
          linarith only [hlog_base, hcd_val, hlin_L, hlin_exp]
        calc (d : ℝ) * _ ≤ (d : ℝ) * qToReal cd := mul_le_mul_of_nonneg_left hstep hd_pos.le
          _ ≤ 2 * qToReal cd := mul_le_mul_of_nonpos_right (by exact_mod_cast hd) hcd_le0
      have hrew : (d : ℝ) * Real.log (Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) +
          -((d : ℝ) * (72 / 5) * Real.log (11 * T) * qToReal rate - qToReal c0) =
          (d : ℝ) * (Real.log (Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) -
            (72 / 5 : ℝ) * Real.log (11 * T) * qToReal rate) + qToReal c0 := by ring
      linarith only [hcd_inst, hpArg_val, hrew]
    have hmul_p := mul_le_mul hpref_sum
      (le_refl (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)))
      (by positivity) (by positivity)
    have hp_exp : ((16 / 15 : ℝ) * (2 / Real.exp 2)) *
        ((Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) ^ d *
          (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ))) ≤
        ((16 / 15 : ℝ) * (2 / Real.exp 2)) * Real.exp (qToReal pArg) :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hm_fin := qMul_toReal (qMul (32, 15) (qExpRatUb (-2, 1))) (qExpRatUb pArg)
      hpref_mul.2 hp_ub.1
    have hpref_nn : 0 ≤ qToReal (qMul (32, 15) (qExpRatUb (-2, 1))) := by
      have h0 : (0 : ℝ) ≤ (16 / 15 : ℝ) * (2 / Real.exp 2) := by positivity
      linarith only [hpref_e2, h0]
    calc (∑ i ∈ Iic d, (m + k).choose i : ℝ) *
          (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ))
        ≤ ((16 / 15 : ℝ) * (2 / Real.exp 2)) *
            ((Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) ^ d *
              (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ))) := by
          simpa [mul_assoc] using hmul_p
      _ ≤ ((16 / 15 : ℝ) * (2 / Real.exp 2)) * Real.exp (qToReal pArg) := hp_exp
      _ ≤ qToReal (qMul (32, 15) (qExpRatUb (-2, 1))) * qToReal (qExpRatUb pArg) :=
          mul_le_mul hpref_e2 hp_ub.2 (Real.exp_pos _).le hpref_nn
      _ = qToReal (qMul (qMul (32, 15) (qExpRatUb (-2, 1))) (qExpRatUb pArg)) := hm_fin.1.symm
  have heSub_val : qToReal eSub = 32 * qToReal Llo - 8 / qToReal Tlo := by
    rw [heSub_eq, h32L_eq, hd8T_eq, show qToReal (32, 1) = 32 by norm_num,
      show qToReal (8, 1) = 8 by norm_num]
  have hk_lower : qToReal eSub ≤ (k : ℝ) * (1 / T) := by
    have hk_eq : (k : ℝ) * (1 / T) = 8 * ((m : ℝ) / T) := by dsimp [k]; push_cast; ring
    have hm_div := div_sub_div_m_le (d := d) (T := T) (by linarith only [hT1]) hm_lo
    have h16d : 32 * qToReal Llo ≤ 16 * (d : ℝ) * Real.log (11 * T) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hLnn : 0 ≤ qToReal Llo := by linarith only [hLlo_ge2]
      calc 32 * qToReal Llo = 16 * 2 * qToReal Llo := by ring
        _ ≤ 16 * (d : ℝ) * Real.log (11 * T) := by gcongr
    have h8T_le : 8 * (1 / T) ≤ 8 / qToReal Tlo := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) hTlo_r hTlo
    have hm_mul : 16 * (d : ℝ) * Real.log (11 * T) - 8 * (1 / T) ≤ 8 * ((m : ℝ) / T) := by
      linarith only [mul_le_mul_of_nonneg_left hm_div (by norm_num : (0 : ℝ) ≤ 8)]
    linarith only [hk_eq, hm_mul, h16d, h8T_le, heSub_val]
  have h0eSub : 0 ≤ qToReal eSub := by
    have h8T : 8 / qToReal Tlo ≤ 8 := div_le_self (by norm_num) h1Tlo
    linarith only [hLlo_ge2, h8T, heSub_val]
  have hmul := mul_le_mul hk_lower c2_kl_lower (by norm_num) (h0eSub.trans hk_lower)
  have hexp_le : -(k : ℝ) * (1 / T) * ((9 / 10 : ℝ) * Real.log (9 / 10) + 1 - 9 / 10) ≤
      qToReal eArg := by
    rw [heArg_eq, hneSub_eq, show qToReal (5175, 1000000) = 5175 / 10 ^ 6 by norm_num]
    linarith only [hmul]
  have he_ub := qExpRatUb_sound heArg_d hexp_le heArg_le1
  have hp_d := (qMul_toReal _ (qExpRatUb pArg) hpref_mul.2 hp_ub.1).2
  have hlt := qLt_sound (Nat.mul_pos hp_d he_ub.1) Nat.one_pos htot_ok
  have hadd := qAdd_toReal _ _ hp_d he_ub.1
  rw [hadd.1, show qToReal (1, 1) = 1 by norm_num] at hlt
  linarith only [hp_real, he_ub.2, hlt]

/-- Verified double-sampling bound for `2 ≤ d` on `1 < T ≤ 27`. -/
theorem d2_mid_T_bound {d m : ℕ} {T : ℝ} (hd : 2 ≤ d) (hT1 : 1 < T) (hT27 : T ≤ 27)
    (hm_def : m = Nat.floor (2 * (d : ℝ) * T * Real.log (11 * T))) :
    DoubleSamplingTarget d 8 (9 / 10) T m := by
  obtain ⟨iv, hiv, hlo, hhi⟩ := coversInterval_sound Nat.one_pos Nat.one_pos d2_intervals_cover
    (by simpa using hT1.le) (by simpa using hT27)
  exact d2_interval_sound hiv hd hT1 hlo hhi hm_def

/-- Verified double-sampling bound for `2 ≤ d` on `27 ≤ T`. -/
theorem d2_large_T_bound {d m : ℕ} {T : ℝ} (hd : 2 ≤ d) (hT27 : 27 ≤ T)
    (hm_def : m = Nat.floor (2 * (d : ℝ) * T * Real.log (11 * T))) :
    DoubleSamplingTarget d 8 (9 / 10) T m := by
  delta DoubleSamplingTarget
  intro k t
  have hT1 : 1 < T := by linarith
  have hL27 := log_eleven_mul_27_le hT27
  have hL_pos : 0 < Real.log (11 * T) := by linarith
  have hm_bds := m_lower_bound (d := d) (by omega) hT1
  have hm4 : 4 ≤ m := hm_def ▸ hm_bds.1
  have hm_lo : 2 * (d : ℝ) * T * Real.log (11 * T) - 1 < (m : ℝ) := hm_def ▸ hm_bds.2
  have hsp := split_poly4_bound (d := d) (c := 8) (m := m) (k := k) (t := t) (by decide)
    (by omega) hT1 (by norm_num : (0 : ℝ) < 27) hT27 (by norm_num) (by norm_num) rfl hm_lo rfl
    le_rfl le_rfl (by positivity) (by positivity)
  refine ⟨(d2_t_ge_one hd (by omega) hT1 hm_lo rfl rfl).1, hsp.1, ?_⟩
  have h17d : 17 * d ≤ m + k := by
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hm_ge_2d : 2 * d ≤ m := by
      exact_mod_cast (show (2 * (d : ℝ) ≤ (m : ℝ)) by
        have hmul : 2 * (d : ℝ) + 1 ≤ 2 * (d : ℝ) * 27 * (5693730 / 10 ^ 6) := by linarith
        have hmul2 : 2 * (d : ℝ) * 27 * (5693730 / 10 ^ 6) ≤
            2 * (d : ℝ) * T * Real.log (11 * T) := by gcongr
        linarith [hm_lo])
    dsimp [k]; omega
  have hpref_sum := sum_choose_Iic_le hd h17d
  have hm_le : (m : ℝ) ≤ 2 * (d : ℝ) * T * Real.log (11 * T) := by
    rw [hm_def]; exact Nat.floor_le (by positivity)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog_base : Real.log (Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) ≤
      (7 / 6 : ℝ) * Real.log (11 * T) - Real.log 11 + 2 * Real.log 2 + 3 * Real.log 3 := by
    have hmk : ((m + k : ℕ) : ℝ) = 9 * (m : ℝ) := by dsimp [k]; push_cast; ring
    have hN_le : Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ) ≤
        Real.exp 1 * T * (18 * Real.log (11 * T)) := by
      rw [hmk]
      calc Real.exp 1 * (9 * (m : ℝ)) / (d : ℝ)
          ≤ Real.exp 1 * (9 * (2 * (d : ℝ) * T * Real.log (11 * T))) / (d : ℝ) := by gcongr
        _ = Real.exp 1 * T * (18 * Real.log (11 * T)) := by field_simp; ring
    have hbase_pos : 0 < Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ) := by dsimp [k]; positivity
    have hl := Real.log_le_log hbase_pos hN_le
    have hrhs : Real.log (Real.exp 1 * T * (18 * Real.log (11 * T))) =
        1 + Real.log T + Real.log 18 + Real.log (Real.log (11 * T)) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp,
        Real.log_mul (by norm_num) hL_pos.ne']
      ring
    have hlT : Real.log T = Real.log (11 * T) - Real.log 11 := by
      rw [Real.log_mul (by norm_num) (by linarith)]; ring
    have htan := log_le_log_add_div_sub_one hL_pos (by norm_num : (0 : ℝ) < 6)
    linarith [hl, hrhs, hlT, hlog18, hlog6, htan]
  have hpow_le : (Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) ^ d *
      (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)) ≤ Real.exp (-(7 / 10 : ℝ)) := by
    have hbase_pos : 0 < Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ) := by dsimp [k]; positivity
    rw [← Real.exp_log hbase_pos, ← Real.exp_natCast_mul]
    refine (mul_le_mul_of_nonneg_left hsp.2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hcd_le : Real.log (Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) -
        2 * (9 / 10 : ℝ) * (8 : ℕ) * Real.log (11 * T) *
          ((1 + (0 : ℝ) / 2 + 0 ^ 2 / 3 + 0 ^ 3 / 4) / (2 * (8 : ℕ) + 1) +
           (1 + (0 : ℝ) / 2 + 0 ^ 2 / 3 + 0 ^ 3 / 4) / (2 * (8 : ℕ) + 2)) ≤ -(9 / 20 : ℝ) := by
      have hlin_neg : (7 / 6 : ℝ) - 2 * (9 / 10) * (8 : ℕ) *
          ((1 + (0 : ℝ) / 2 + 0 ^ 2 / 3 + 0 ^ 3 / 4) / (2 * (8 : ℕ) + 1) +
           (1 + (0 : ℝ) / 2 + 0 ^ 2 / 3 + 0 ^ 3 / 4) / (2 * (8 : ℕ) + 2)) ≤ 0 := by norm_num
      have hLmul := mul_le_mul_of_nonpos_left hL27 hlin_neg
      linarith [hlog_base, hLmul, log_eleven_bounds.1, Real.log_two_lt_d9, Real.log_three_lt_d9]
    have hdmul : (d : ℝ) * (Real.log (Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) -
        2 * (9 / 10 : ℝ) * (8 : ℕ) * Real.log (11 * T) *
          ((1 + (0 : ℝ) / 2 + 0 ^ 2 / 3 + 0 ^ 3 / 4) / (2 * (8 : ℕ) + 1) +
           (1 + (0 : ℝ) / 2 + 0 ^ 2 / 3 + 0 ^ 3 / 4) / (2 * (8 : ℕ) + 2))) ≤ -(9 / 10 : ℝ) := by
      calc (d : ℝ) * _ ≤ (d : ℝ) * -(9 / 20 : ℝ) := mul_le_mul_of_nonneg_left hcd_le hd_pos.le
        _ ≤ 2 * -(9 / 20 : ℝ) := mul_le_mul_of_nonpos_right (by exact_mod_cast hd) (by norm_num)
        _ = -(9 / 10 : ℝ) := by ring
    linarith [hdmul]
  have hpref_le : (16 / 15 : ℝ) * (2 / Real.exp 2) ≤ 3 / 10 := by
    have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (729 / 100 : ℝ) ≤ Real.exp 2 := by
      rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_natCast_mul]; norm_num]; nlinarith
    have hinv : 2 / Real.exp 2 ≤ 200 / 729 := by
      rw [div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]; linarith
    linarith
  have he_exp : Real.exp (-(k : ℝ) * (1 / T) * ((9 / 10 : ℝ) * Real.log (9 / 10) + 1 - 9 / 10)) ≤
      Real.exp (-(9 / 10 : ℝ)) := by
    rw [Real.exp_le_exp]
    have hk_eq : (k : ℝ) * (1 / T) = 8 * ((m : ℝ) / T) := by dsimp [k]; push_cast; ring
    have hm_div := div_sub_div_m_le (d := d) (T := T) (by linarith only [hT1]) hm_lo
    have h1T : 1 / T ≤ 1 / 27 := one_div_le_one_div_of_le (by norm_num) hT27
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hmulL : 2 * (5693730 / 10 ^ 6 : ℝ) ≤ (d : ℝ) * Real.log (11 * T) := by
      have h0L : (0 : ℝ) ≤ 5693730 / 10 ^ 6 := by norm_num
      exact mul_le_mul hd2 hL27 h0L (by linarith only [hd2])
    have hk_div : 32 * (5693730 / 10 ^ 6 : ℝ) - 8 / 27 ≤ (k : ℝ) * (1 / T) := by
      linarith only [hmulL, hm_div, h1T, hk_eq]
    have h0k : (0 : ℝ) ≤ (k : ℝ) * (1 / T) := by positivity
    have hmul := mul_le_mul hk_div c2_kl_lower (by norm_num) h0k
    linarith only [hmul]
  have hp_rat : Real.exp (-(7 / 10 : ℝ)) ≤ 2000 / 3890 := by
    refine (exp_neg_le_inv_sum (by norm_num) 2).trans ?_; norm_num [sum_range_succ, Nat.factorial]
  have he_rat : Real.exp (-(9 / 10 : ℝ)) ≤ 6000 / 14559 := by
    refine (exp_neg_le_inv_sum (by norm_num) 3).trans ?_; norm_num [sum_range_succ, Nat.factorial]
  have hmul_p := mul_le_mul hpref_sum
    (le_refl (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ)))
    (by positivity) (by positivity)
  have hp1 : ((16 / 15 : ℝ) * (2 / Real.exp 2)) *
      ((Real.exp 1 * ((m + k : ℕ) : ℝ) / (d : ℝ)) ^ d *
        (((m + k - t).choose m : ℝ) / ((m + k).choose m : ℝ))) ≤ (3 / 10 : ℝ) * (2000 / 3890) :=
    mul_le_mul hpref_le (hpow_le.trans hp_rat) (by positivity) (by positivity)
  have h1_lt : (3 / 10 : ℝ) * (2000 / 3890) + 6000 / 14559 < 1 := by norm_num
  linarith [hmul_p, hp1, he_exp, he_rat, h1_lt]

end MidAndLargeT

end SetFamily
