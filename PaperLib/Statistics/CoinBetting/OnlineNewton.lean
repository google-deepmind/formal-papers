/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.CoinBetting.KrichevskyTrofimov
public import PaperLib.Statistics.Sequential.ConfidenceSequence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Newton Step Coin Betting and Quadratic Log-Wealth Bounds

Reusable coin-betting infrastructure for the Online Newton Step (ONS) sequential bettor
on bounded outcomes `v t ∈ [-1, 1]` over the symmetric betting interval `[-1 / 2, 1 / 2]`:

1. **ONS recursion and betting-game bridges** (`onsEta`, `onsClip`, `onsStep`, `onsState`,
   `onsBet`, `onsQuadSum`, `onsGrad`, `onsWealth`, `onsLogWealth`): explicit `0`-indexed state
   recursion starting from `(lam 0, a 0) = (0, 1)` with gradient ascent step
   `lam (t + 1) = clip_{[-1/2, 1/2]}(lam t + onsEta * z t / a (t + 1))` where
   `onsEta = 2 / (2 - log 3)` and `z t = v t / (1 + v t * lam t)`, together with `@[simp, grind =]`
   unfoldings, prefix congruence, `bettingWealthProcess` / `coinWealth` bridges, and measurability /
   filtration-adaptedness under observable outcome processes.
2. **Cutkosky–Orabona logarithmic regret bound** (`sub_log_one_add_le_expConcave`,
   `ons_sum_log_sub_onsLogWealth_le_quadSum`, `ons_sum_log_sub_onsLogWealth_le`,
   `ons_logWealth_ge_sub_twelve_log`, `ons_logWealth_ge_iSup_sub_twelve_log`): proving the
   `(2 - log 3) / 2`-exp-concavity inequality for `-log(1 + ·)` on `[-1 / 2, 1 / 2]`, the exact
   logarithmic regret bound `(2 - log 3) / 16 + (2 - log 3)⁻¹ * log (1 + 4 * T)`, and the
   `12 * log T` relaxation valid for all `T ≥ 2`.
3. **Quadratic hindsight log-wealth lower bounds** (`log_one_add_ge_sub_sq`,
   `hindsight_logWealth_quad_lower_bound`, `onsWealth_ge_exp_quad_sub_twelve_log`, and explicit
   self-normalized variance-split bounds): deriving the `(T / 4) * (v̄_T)^2` and
   `(T / 8) * (v̄_T)^2` quadratic log-wealth bounds for all `[-1, 1]`-valued outcome sequences.
4. **Sharpness and sign-error witnesses** (`exists_ons_sign_flip_decay_and_const_one_growth`,
   `exists_ons_unit_step_lt_uncorrected_bounds`): exhibiting exponential wealth growth under
   constant `v = 1` versus exponential decay `(1 / 2) ^ (T - 1)` when subtracting `z t` instead of
   adding, together with strict `T = 1` counterexamples to unshifted `- log T` and unguarded
   `(∑ v ^ 2)⁻¹ * exp(...)` lower bounds.

## Main declarations

- `ProbabilityTheory.onsEta`, `ProbabilityTheory.onsClip`, `ProbabilityTheory.onsStep`,
  `ProbabilityTheory.onsState`, `ProbabilityTheory.onsBet`, `ProbabilityTheory.onsQuadSum`,
  `ProbabilityTheory.onsGrad`, `ProbabilityTheory.onsWealth`, `ProbabilityTheory.onsLogWealth`.
- `ProbabilityTheory.onsWealth_eq_bettingWealthProcess`,
  `ProbabilityTheory.ofReal_onsWealth_eq_coinWealth`,
  `ProbabilityTheory.measurable_onsBet_comp`, `ProbabilityTheory.stronglyAdapted_onsBet`,
  `ProbabilityTheory.stronglyAdapted_onsWealth`.
- `ProbabilityTheory.sub_log_one_add_le_expConcave`,
  `ProbabilityTheory.ons_sum_log_sub_onsLogWealth_le_quadSum`,
  `ProbabilityTheory.ons_sum_log_sub_onsLogWealth_le`,
  `ProbabilityTheory.ons_logWealth_ge_sub_twelve_log`,
  `ProbabilityTheory.ons_logWealth_ge_iSup_sub_twelve_log`.
- `ProbabilityTheory.log_one_add_ge_sub_sq`,
  `ProbabilityTheory.hindsight_logWealth_quad_lower_bound`,
  `ProbabilityTheory.ons_logWealth_ge_div_sum_sq_sub_twelve_log`,
  `ProbabilityTheory.ons_logWealth_ge_quarter_sum_sub_twelve_log`,
  `ProbabilityTheory.onsWealth_ge_exp_quad_sub_twelve_log`.
- `ProbabilityTheory.exists_ons_sign_flip_decay_and_const_one_growth`,
  `ProbabilityTheory.exists_ons_unit_step_lt_uncorrected_bounds`.

## References

* Chia-Yu Hsu, Shubhanshu Shekhar, *Active Nonparametric Two-Sample Testing by Betting on
  Heterogeneous Data Sources*, arXiv:2512.22403 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### ONS Recursion, Bounds, and Betting-Game Bridges -/

section ONSDefinitions

/-- Learning-rate prefactor `2 / (2 - log 3)` for the Online Newton Step coin bettor. -/
noncomputable def onsEta : ℝ :=
  2 / (2 - Real.log 3)

/-- Definitional unfolding of `onsEta`. -/
lemma onsEta_def : onsEta = 2 / (2 - Real.log 3) := rfl

/-- `0 < 2 - Real.log 3`. -/
private lemma two_sub_log_three_pos : 0 < 2 - Real.log 3 := by
  linarith [Real.log_three_lt_d9]

/-- Strict lower bound `1 / 2 < 2 - Real.log 3`. -/
private lemma one_half_lt_two_sub_log_three : (1 / 2 : ℝ) < 2 - Real.log 3 := by
  linarith [Real.log_three_lt_d9]

/-- Strict upper bound `2 - Real.log 3 < 1`. -/
private lemma two_sub_log_three_lt_one : 2 - Real.log 3 < 1 := by
  linarith [Real.log_three_gt_d9]

/-- Positivity of `onsEta`. -/
lemma onsEta_pos : 0 < onsEta := by
  rw [onsEta_def]
  exact div_pos zero_lt_two two_sub_log_three_pos

/-- `2 < onsEta`. -/
lemma two_lt_onsEta : 2 < onsEta := by
  rw [onsEta_def, lt_div_iff₀ two_sub_log_three_pos]
  linarith [two_sub_log_three_lt_one]

/-- `onsEta < 4`. -/
lemma onsEta_lt_four : onsEta < 4 := by
  rw [onsEta_def, div_lt_iff₀ two_sub_log_three_pos]
  linarith [one_half_lt_two_sub_log_three]

/-- Euclidean projection (clipping) onto `[-1 / 2, 1 / 2]`. -/
noncomputable def onsClip (x : ℝ) : ℝ :=
  min (1 / 2) (max (-1 / 2) x)

/-- Definitional unfolding of `onsClip`. -/
lemma onsClip_def (x : ℝ) : onsClip x = min (1 / 2) (max (-1 / 2) x) := rfl

private lemma abs_le_half_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    |x| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

private lemma mul_abs_le_half {u v : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) : |u * v| ≤ 1 / 2 := by
  rw [abs_mul]
  calc |u| * |v| ≤ (1 / 2) * 1 :=
        mul_le_mul (abs_le_half_of_mem_Icc hu) (abs_le.mpr hv) (abs_nonneg _) (by norm_num)
    _ = 1 / 2 := mul_one _

/-- Every clipped value lies in `Set.Icc (-1 / 2) (1 / 2)`. -/
lemma onsClip_mem_Icc (x : ℝ) : onsClip x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  rw [onsClip_def]
  refine ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- `onsClip` fixes points already in `[-1 / 2, 1 / 2]`. -/
lemma onsClip_eq_self {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) : onsClip x = x := by
  rw [onsClip_def, max_eq_right hx.1, min_eq_right hx.2]

/-- `onsClip` is non-expansive toward any target `u ∈ [-1 / 2, 1 / 2]`. -/
lemma abs_sub_onsClip_le {u x : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    |u - onsClip x| ≤ |u - x| := by
  rw [onsClip_def]
  rcases le_total x (-1 / 2) with hlo | hlo
  · rw [max_eq_left hlo, min_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (by linarith [hu.1])]
    linarith
  · rw [max_eq_right hlo]
    rcases le_total x (1 / 2) with hhi | hhi
    · rw [min_eq_right hhi]
    · rw [min_eq_left hhi, abs_of_nonpos (sub_nonpos.mpr hu.2),
        abs_of_nonpos (by linarith [hu.2])]
      linarith

/-- Continuity of `onsClip`. -/
@[fun_prop]
lemma continuous_onsClip : Continuous onsClip :=
  continuous_const.min (continuous_const.max continuous_id)

/-- One-step state transition of the ONS bettor on `(lam, quadSum)` given outcome `v`. -/
noncomputable def onsStep (st : ℝ × ℝ) (v : ℝ) : ℝ × ℝ :=
  let z : ℝ := v / (1 + v * st.1)
  let a' : ℝ := st.2 + z ^ 2
  (onsClip (st.1 + onsEta * z / a'), a')

/-- Definitional unfolding of `onsStep`. -/
lemma onsStep_def (st : ℝ × ℝ) (v : ℝ) :
    onsStep st v =
      (onsClip (st.1 + onsEta * (v / (1 + v * st.1)) / (st.2 + (v / (1 + v * st.1)) ^ 2)),
        st.2 + (v / (1 + v * st.1)) ^ 2) :=
  rfl

/-- Measurability of `onsStep`. -/
@[fun_prop]
lemma measurable_onsStep : Measurable (Function.uncurry onsStep) := by
  have hfst : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      onsClip (p.1.1 + onsEta * (p.2 / (1 + p.2 * p.1.1)) /
        (p.1.2 + (p.2 / (1 + p.2 * p.1.1)) ^ 2))) := by
    refine continuous_onsClip.measurable.comp ?_
    fun_prop
  have hsnd : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      p.1.2 + (p.2 / (1 + p.2 * p.1.1)) ^ 2) := by
    fun_prop
  exact hfst.prodMk hsnd

/-- Joint state `(onsBet v t, onsQuadSum v t)` of the ONS bettor before round `t`. -/
noncomputable def onsState (v : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | t + 1 => onsStep (onsState v t) (v t)

/-- Definitional recursion for `onsState`. -/
lemma onsState_def (v : ℕ → ℝ) (t : ℕ) :
    onsState v t = match t with
      | 0 => (0, 1)
      | k + 1 => onsStep (onsState v k) (v k) := by
  cases t <;> rfl

/-- Initial state `onsState v 0 = (0, 1)`. -/
@[simp, grind =]
lemma onsState_zero (v : ℕ → ℝ) : onsState v 0 = (0, 1) := rfl

/-- One-step recurrence for `onsState`. -/
@[simp, grind =]
lemma onsState_succ (v : ℕ → ℝ) (t : ℕ) :
    onsState v (t + 1) = onsStep (onsState v t) (v t) :=
  rfl

/-- Prefix congruence for `onsState`. -/
lemma onsState_congr {v₁ v₂ : ℕ → ℝ} {t : ℕ} (h : ∀ k < t, v₁ k = v₂ k) :
    onsState v₁ t = onsState v₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [onsState_succ, onsState_succ, ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)),
      h t (Nat.lt_succ_self t)]

/-- Predictable ONS betting fraction `λ_t` before observing `v t`. -/
noncomputable def onsBet (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  (onsState v t).1

/-- Definitional unfolding of `onsBet`. -/
lemma onsBet_def (v : ℕ → ℝ) (t : ℕ) : onsBet v t = (onsState v t).1 := rfl

/-- Initial ONS betting fraction `onsBet v 0 = 0`. -/
@[simp, grind =]
lemma onsBet_zero (v : ℕ → ℝ) : onsBet v 0 = 0 := rfl

/-- Cumulative squared-gradient accumulator `a_t` before observing `v t` (`a_0 = 1`). -/
noncomputable def onsQuadSum (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  (onsState v t).2

/-- Definitional unfolding of `onsQuadSum`. -/
lemma onsQuadSum_def (v : ℕ → ℝ) (t : ℕ) : onsQuadSum v t = (onsState v t).2 := rfl

/-- Initial accumulator `onsQuadSum v 0 = 1`. -/
@[simp, grind =]
lemma onsQuadSum_zero (v : ℕ → ℝ) : onsQuadSum v 0 = 1 := rfl

/-- ONS surrogate gradient `z_t = v_t / (1 + v_t * λ_t)`. -/
noncomputable def onsGrad (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  v t / (1 + v t * onsBet v t)

/-- Definitional unfolding of `onsGrad`. -/
lemma onsGrad_def (v : ℕ → ℝ) (t : ℕ) : onsGrad v t = v t / (1 + v t * onsBet v t) := rfl

/-- One-step recurrence for `onsQuadSum`. -/
@[simp, grind =]
lemma onsQuadSum_succ (v : ℕ → ℝ) (t : ℕ) :
    onsQuadSum v (t + 1) = onsQuadSum v t + onsGrad v t ^ 2 :=
  rfl

/-- One-step recurrence for `onsBet`. -/
@[simp, grind =]
lemma onsBet_succ (v : ℕ → ℝ) (t : ℕ) :
    onsBet v (t + 1) = onsClip (onsBet v t + onsEta * onsGrad v t / onsQuadSum v (t + 1)) :=
  rfl

/-- Prefix congruence for `onsBet`. -/
lemma onsBet_congr {v₁ v₂ : ℕ → ℝ} {t : ℕ} (h : ∀ k < t, v₁ k = v₂ k) :
    onsBet v₁ t = onsBet v₂ t := by
  simp only [onsBet_def, onsState_congr h]

/-- Prefix congruence for `onsQuadSum`. -/
lemma onsQuadSum_congr {v₁ v₂ : ℕ → ℝ} {t : ℕ} (h : ∀ k < t, v₁ k = v₂ k) :
    onsQuadSum v₁ t = onsQuadSum v₂ t := by
  simp only [onsQuadSum_def, onsState_congr h]

/-- Every ONS betting fraction lies in `[-1 / 2, 1 / 2]`. -/
lemma onsBet_mem_Icc (v : ℕ → ℝ) (t : ℕ) : onsBet v t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  cases t with
  | zero => simp; norm_num
  | succ t => rw [onsBet_succ]; exact onsClip_mem_Icc _

/-- Absolute bound `|onsBet v t| ≤ 1 / 2`. -/
lemma abs_onsBet_le_half (v : ℕ → ℝ) (t : ℕ) : |onsBet v t| ≤ 1 / 2 :=
  abs_le_half_of_mem_Icc (onsBet_mem_Icc v t)

/-- `onsQuadSum v` is monotone in `t`. -/
lemma monotone_onsQuadSum (v : ℕ → ℝ) : Monotone (onsQuadSum v) :=
  monotone_nat_of_le_succ fun t ↦ by rw [onsQuadSum_succ]; linarith [sq_nonneg (onsGrad v t)]

/-- `1 ≤ onsQuadSum v t` for all `t`. -/
lemma one_le_onsQuadSum (v : ℕ → ℝ) (t : ℕ) : 1 ≤ onsQuadSum v t := by
  simpa only [onsQuadSum_zero] using monotone_onsQuadSum v (Nat.zero_le t)

/-- Strict positivity `0 < onsQuadSum v t` for all `t`. -/
lemma onsQuadSum_pos (v : ℕ → ℝ) (t : ℕ) : 0 < onsQuadSum v t :=
  lt_of_lt_of_le zero_lt_one (one_le_onsQuadSum v t)

/-- For `v t ∈ [-1, 1]`, the wealth factor `1 + onsBet v t * v t` lies in `[1 / 2, 3 / 2]`. -/
lemma one_add_onsBet_mul_mem_Icc {v : ℕ → ℝ} {t : ℕ} (hv : v t ∈ Set.Icc (-1 : ℝ) 1) :
    1 + onsBet v t * v t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  have hmul := mul_abs_le_half (onsBet_mem_Icc v t) hv
  rcases abs_le.mp hmul with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/-- For `v t ∈ [-1, 1]`, `1 / 2 ≤ 1 + v t * onsBet v t`. -/
lemma one_half_le_one_add_mul_onsBet {v : ℕ → ℝ} {t : ℕ} (hv : v t ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ 1 + v t * onsBet v t := by
  rw [mul_comm]; exact (one_add_onsBet_mul_mem_Icc hv).1

/-- For `v t ∈ [-1, 1]`, `0 < 1 + onsBet v t * v t`. -/
lemma one_add_onsBet_mul_pos {v : ℕ → ℝ} {t : ℕ} (hv : v t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 + onsBet v t * v t :=
  lt_of_lt_of_le (by norm_num) (one_add_onsBet_mul_mem_Icc hv).1

/-- For `v t ∈ [-1, 1]`, `|onsGrad v t| ≤ 2`. -/
lemma abs_onsGrad_le_two {v : ℕ → ℝ} {t : ℕ} (hv : v t ∈ Set.Icc (-1 : ℝ) 1) :
    |onsGrad v t| ≤ 2 := by
  rw [onsGrad_def, abs_div]
  have hden : (1 / 2 : ℝ) ≤ |1 + v t * onsBet v t| :=
    (one_half_le_one_add_mul_onsBet hv).trans (le_abs_self _)
  calc |v t| / |1 + v t * onsBet v t|
      ≤ 1 / |1 + v t * onsBet v t| := div_le_div_of_nonneg_right (abs_le.mpr hv) (abs_nonneg _)
    _ ≤ 1 / (1 / 2) := div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
    _ = 2 := by norm_num

/-- For `v t ∈ [-1, 1]`, `onsGrad v t ^ 2 ≤ 4`. -/
lemma onsGrad_sq_le_four {v : ℕ → ℝ} {t : ℕ} (hv : v t ∈ Set.Icc (-1 : ℝ) 1) :
    onsGrad v t ^ 2 ≤ 4 := by
  calc onsGrad v t ^ 2 = |onsGrad v t| ^ 2 := (sq_abs (onsGrad v t)).symm
    _ ≤ 2 ^ 2 := by gcongr; exact abs_onsGrad_le_two hv
    _ = 4 := by norm_num

/-- Upper bound `onsQuadSum v T ≤ 1 + 4 * T` when `∀ t < T, v t ∈ [-1, 1]`. -/
lemma onsQuadSum_le_of_mem_Icc {v : ℕ → ℝ} {T : ℕ} (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) :
    onsQuadSum v T ≤ 1 + 4 * (T : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [onsQuadSum_succ, Nat.cast_add, Nat.cast_one]
    have h1 := ih fun t ht ↦ hv t (Nat.lt_succ_of_lt ht)
    have h2 := onsGrad_sq_le_four (hv T (Nat.lt_succ_self T))
    linarith

/-- Cumulative ONS betting wealth `∏ t < T, (1 + onsBet v t * v t)`. -/
noncomputable def onsWealth (v : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∏ t ∈ Finset.range T, (1 + onsBet v t * v t)

/-- Definitional formula for `onsWealth`. -/
lemma onsWealth_def (v : ℕ → ℝ) (T : ℕ) :
    onsWealth v T = ∏ t ∈ Finset.range T, (1 + onsBet v t * v t) := rfl

/-- At `T = 0`, `onsWealth v 0 = 1`. -/
@[simp, grind =]
lemma onsWealth_zero (v : ℕ → ℝ) : onsWealth v 0 = 1 := by simp [onsWealth_def]

/-- One-step multiplicative update for `onsWealth`. -/
@[simp, grind =]
lemma onsWealth_succ (v : ℕ → ℝ) (T : ℕ) :
    onsWealth v (T + 1) = onsWealth v T * (1 + onsBet v T * v T) := by
  rw [onsWealth_def, Finset.prod_range_succ, ← onsWealth_def]

/-- Prefix congruence for `onsWealth`. -/
lemma onsWealth_congr {v₁ v₂ : ℕ → ℝ} {T : ℕ} (h : ∀ t < T, v₁ t = v₂ t) :
    onsWealth v₁ T = onsWealth v₂ T := by
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have htT := Finset.mem_range.mp ht
  rw [onsBet_congr fun k hk ↦ h k (hk.trans htT), h t htT]

/-- Positivity of `onsWealth v T` when `∀ t < T, v t ∈ [-1, 1]`. -/
lemma onsWealth_pos {v : ℕ → ℝ} {T : ℕ} (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < onsWealth v T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [onsWealth_succ]
    exact mul_pos (ih fun t ht ↦ hv t (Nat.lt_succ_of_lt ht))
      (one_add_onsBet_mul_pos (hv T (Nat.lt_succ_self T)))

/-- Bridge to `ProbabilityTheory.bettingWealthProcess`. -/
theorem onsWealth_eq_bettingWealthProcess {Ω : Type*} (V : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    onsWealth (fun t ↦ V t ω) T =
      bettingWealthProcess V (fun t ω' ↦ onsBet (fun k ↦ V k ω') t) 0 T ω := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [onsWealth_succ, bettingWealthProcess_succ, ih, sub_zero]

/-- Bridge to `ProbabilityTheory.coinWealth` in `ℝ≥0∞`. -/
theorem ofReal_onsWealth_eq_coinWealth {v : ℕ → ℝ} {T : ℕ}
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) :
    ENNReal.ofReal (onsWealth v T) =
      coinWealth (fun t ↦ (onsBet v t : EReal)) v T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hT := hv T (Nat.lt_succ_self T)
    have hnn_w : 0 ≤ onsWealth v T :=
      (onsWealth_pos fun t ht ↦ hv t (Nat.lt_succ_of_lt ht)).le
    have hnn_f : 0 ≤ 1 + onsBet v T * v T := (one_add_onsBet_mul_pos hT).le
    rw [onsWealth_succ, coinWealth_succ, coinFactor_coe, ENNReal.ofReal_mul hnn_w,
      ih fun t ht ↦ hv t (Nat.lt_succ_of_lt ht)]

/-- Cumulative ONS log-wealth `∑ t < T, log (1 + onsBet v t * v t)`. -/
noncomputable def onsLogWealth (v : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, Real.log (1 + onsBet v t * v t)

/-- Definitional formula for `onsLogWealth`. -/
lemma onsLogWealth_def (v : ℕ → ℝ) (T : ℕ) :
    onsLogWealth v T = ∑ t ∈ Finset.range T, Real.log (1 + onsBet v t * v t) := rfl

/-- At `T = 0`, `onsLogWealth v 0 = 0`. -/
@[simp, grind =]
lemma onsLogWealth_zero (v : ℕ → ℝ) : onsLogWealth v 0 = 0 := by simp [onsLogWealth_def]

/-- One-step additive update for `onsLogWealth`. -/
@[simp, grind =]
lemma onsLogWealth_succ (v : ℕ → ℝ) (T : ℕ) :
    onsLogWealth v (T + 1) = onsLogWealth v T + Real.log (1 + onsBet v T * v T) := by
  rw [onsLogWealth_def, Finset.sum_range_succ, ← onsLogWealth_def]

/-- Prefix congruence for `onsLogWealth`. -/
lemma onsLogWealth_congr {v₁ v₂ : ℕ → ℝ} {T : ℕ} (h : ∀ t < T, v₁ t = v₂ t) :
    onsLogWealth v₁ T = onsLogWealth v₂ T := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htT := Finset.mem_range.mp ht
  rw [onsBet_congr fun k hk ↦ h k (hk.trans htT), h t htT]

/-- Exponential of `onsLogWealth` equals `onsWealth` when `∀ t < T, v t ∈ [-1, 1]`. -/
lemma exp_onsLogWealth_eq_onsWealth {v : ℕ → ℝ} {T : ℕ}
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp (onsLogWealth v T) = onsWealth v T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [onsLogWealth_succ, Real.exp_add, ih fun t ht ↦ hv t (Nat.lt_succ_of_lt ht),
      Real.exp_log (one_add_onsBet_mul_pos (hv T (Nat.lt_succ_self T))), onsWealth_succ]

/-- `onsLogWealth v T = Real.log (onsWealth v T)` when `∀ t < T, v t ∈ [-1, 1]`. -/
lemma onsLogWealth_eq_log_onsWealth {v : ℕ → ℝ} {T : ℕ}
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) :
    onsLogWealth v T = Real.log (onsWealth v T) := by
  rw [← exp_onsLogWealth_eq_onsWealth hv, Real.log_exp]

end ONSDefinitions

/-! ### Measurability and Filtration Adaptedness -/

section ONSMeasurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Measurability of `ω ↦ onsState (fun k ↦ V k ω) t` when every `V k` (`k < t`) is
measurable. -/
lemma measurable_onsState_comp {m : MeasurableSpace Ω} {V : ℕ → Ω → ℝ} {t : ℕ}
    (hV : ∀ k < t, Measurable[m] (V k)) :
    Measurable[m] (fun ω ↦ onsState (fun k ↦ V k ω) t) := by
  induction t with
  | zero => simpa only [onsState_zero] using measurable_const
  | succ t ih =>
    have hprev := ih fun k hk ↦ hV k (Nat.lt_succ_of_lt hk)
    have hcurr := hV t (Nat.lt_succ_self t)
    rw [show (fun ω ↦ onsState (fun k ↦ V k ω) (t + 1)) =
        Function.uncurry onsStep ∘ fun ω ↦ (onsState (fun k ↦ V k ω) t, V t ω) from
      funext fun ω ↦ by rw [onsState_succ]; rfl]
    exact measurable_onsStep.comp (hprev.prodMk hcurr)

/-- Measurability of the ONS bet `ω ↦ onsBet (fun k ↦ V k ω) t`. -/
lemma measurable_onsBet_comp {m : MeasurableSpace Ω} {V : ℕ → Ω → ℝ} {t : ℕ}
    (hV : ∀ k < t, Measurable[m] (V k)) :
    Measurable[m] (fun ω ↦ onsBet (fun k ↦ V k ω) t) :=
  measurable_fst.comp (measurable_onsState_comp hV)

/-- Strong adaptedness of the predictable ONS bet sequence `t ↦ onsBet (V · ω) t` when `V k` is
`ℱ (k + 1)`-measurable. -/
theorem stronglyAdapted_onsBet {ℱ : Filtration ℕ mΩ} {V : ℕ → Ω → ℝ}
    (hV : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k)) :
    StronglyAdapted ℱ (fun t ω ↦ onsBet (fun k ↦ V k ω) t) := fun t ↦
  (measurable_onsBet_comp (t := t) fun k hk ↦
    ((hV k).mono (ℱ.mono hk)).measurable).stronglyMeasurable

/-- Strong adaptedness of `t ↦ onsWealth (V · ω) t` when `V k` is `ℱ (k + 1)`-measurable. -/
theorem stronglyAdapted_onsWealth {ℱ : Filtration ℕ mΩ} {V : ℕ → Ω → ℝ}
    (hV : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k)) :
    StronglyAdapted ℱ (fun t ω ↦ onsWealth (fun k ↦ V k ω) t) := fun t ↦ by
  simp_rw [onsWealth_eq_bettingWealthProcess]
  exact stronglyAdapted_bettingWealthProcess hV (stronglyAdapted_onsBet hV) t

/-- Measurability of `ω ↦ onsWealth (fun k ↦ V k ω) T` on `[mΩ]`. -/
lemma measurable_onsWealth_comp {m : MeasurableSpace Ω} {V : ℕ → Ω → ℝ} {T : ℕ}
    (hV : ∀ k < T, Measurable[m] (V k)) :
    Measurable[m] (fun ω ↦ onsWealth (fun k ↦ V k ω) T) := by
  simp only [onsWealth_def]
  exact Finset.measurable_prod _ fun k hk ↦ measurable_const.add
    ((measurable_onsBet_comp fun j hj ↦ hV j (hj.trans (Finset.mem_range.mp hk))).mul
      (hV k (Finset.mem_range.mp hk)))

/-- Measurability of `ω ↦ onsLogWealth (fun k ↦ V k ω) T` on `[mΩ]`. -/
lemma measurable_onsLogWealth_comp {m : MeasurableSpace Ω} {V : ℕ → Ω → ℝ} {T : ℕ}
    (hV : ∀ k < T, Measurable[m] (V k)) :
    Measurable[m] (fun ω ↦ onsLogWealth (fun k ↦ V k ω) T) := by
  simp only [onsLogWealth_def]
  exact Finset.measurable_sum _ fun k hk ↦ Real.measurable_log.comp (measurable_const.add
    ((measurable_onsBet_comp fun j hj ↦ hV j (hj.trans (Finset.mem_range.mp hk))).mul
      (hV k (Finset.mem_range.mp hk))))

end ONSMeasurability

/-! ### Exp-Concavity and Cutkosky–Orabona Logarithmic Regret Bound -/

section ONSRegret

/-- Fundamental scalar exp-concavity bound: for all `t ∈ [-2 / 3, 2]`,
`((2 - Real.log 3) / 4) * t ^ 2 ≤ t - Real.log (1 + t)`. -/
private lemma exp_concave_scalar_bound {t : ℝ} (ht_lo : -2 / 3 ≤ t) (ht_hi : t ≤ 2) :
    ((2 - Real.log 3) / 4) * t ^ 2 ≤ t - Real.log (1 + t) := by
  set c : ℝ := (2 - Real.log 3) / 4
  set φ : ℝ → ℝ := fun s ↦ s - Real.log (1 + s) - c * s ^ 2
  set φ' : ℝ → ℝ := fun s ↦ s * (1 / (1 + s) - 2 * c)
  have h1s (s : ℝ) (hs : -2 / 3 ≤ s) : 0 < 1 + s := by linarith
  have hderiv : ∀ s ∈ Set.Icc (-2 / 3 : ℝ) 2, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hs1 : 1 + s ≠ 0 := (h1s s hs.1).ne'
    have hlog := (Real.hasDerivAt_log hs1).comp s ((hasDerivAt_const s (1 : ℝ)).add
      (hasDerivAt_id s))
    have hd := ((hasDerivAt_id s).sub hlog).sub ((hasDerivAt_id s).pow 2 |>.const_mul c)
    refine hd.congr_deriv ?_
    dsimp only [φ']
    field_simp [hs1]
    simp only [id_eq]
    ring
  have hcont : ContinuousOn φ (Set.Icc (-2 / 3 : ℝ) 2) :=
    (continuousOn_id.sub (ContinuousOn.log (continuousOn_const.add continuousOn_id)
      fun s (hs : s ∈ Set.Icc (-2 / 3 : ℝ) 2) ↦ (h1s s hs.1).ne')).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have h2c_lt : 2 * c < 1 := by
    have : 2 * c = (2 - Real.log 3) / 2 := by ring
    linarith [two_sub_log_three_lt_one]
  have h2c_pos : 0 < 2 * c := by
    have : 2 * c = (2 - Real.log 3) / 2 := by ring
    linarith [two_sub_log_three_pos]
  -- Critical interior zero `t₀ = 1 / (2 * c) - 1 ∈ (0, 2)`
  set t₀ : ℝ := 1 / (2 * c) - 1
  have ht0_pos : 0 < t₀ := sub_pos.mpr (one_lt_one_div h2c_pos h2c_lt)
  have ht0_lt : t₀ < 2 := by
    have hlt3 : (1 / 3 : ℝ) < 2 * c := by
      rw [show (2 : ℝ) * c = (2 - Real.log 3) / 2 by ring]
      linarith [Real.log_three_lt_d9]
    have hdiv : 1 / (2 * c) < 3 := (div_lt_iff₀ h2c_pos).mpr (by linarith)
    linarith
  rcases le_total t 0 with ht_np | ht_nn
  · -- Decreasing on `[-2/3, 0]` (`φ' s ≤ 0`), so `φ t ≥ φ 0 = 0`
    have hanti : AntitoneOn φ (Set.Icc (-2 / 3 : ℝ) 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (hcont.mono fun s hs ↦ ⟨hs.1, hs.2.trans (by norm_num)⟩)
        (fun s hs ↦ (hderiv s ⟨(interior_subset hs).1,
          (interior_subset hs).2.trans (by norm_num)⟩).hasDerivWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hdiff : 0 < 1 / (1 + s) - 2 * c := by
        have hlt1 : 1 + s < 1 := by linarith [hs.2]
        have hgt1 : 1 < 1 / (1 + s) := one_lt_one_div (h1s s hs.1.le) hlt1
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hs.2.le hdiff.le
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hle := hanti ⟨ht_lo, ht_np⟩ ⟨by norm_num, le_rfl⟩ ht_np
    rw [hφ0] at hle
    dsimp only [φ] at hle
    linarith
  · rcases le_total t t₀ with htt0 | ht0t
    · -- Increasing on `[0, t₀]` (`φ' s ≥ 0`), so `φ t ≥ φ 0 = 0`
      have hmono : MonotoneOn φ (Set.Icc 0 t₀) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (hcont.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans ht0_lt.le⟩)
          (fun s hs ↦ (hderiv s ⟨by linarith [(interior_subset hs).1],
            (interior_subset hs).2.trans ht0_lt.le⟩).hasDerivWithinAt)
          fun s hs ↦ ?_
        rw [interior_Icc] at hs
        have h1s_pos := h1s s (by linarith [hs.1])
        have hlt_inv : 1 + s < 1 / (2 * c) := by linarith [hs.2]
        have hdiff : 0 ≤ 1 / (1 + s) - 2 * c := by
          rw [sub_nonneg, le_div_iff₀ h1s_pos]
          have := mul_lt_mul_of_pos_right hlt_inv h2c_pos
          rw [one_div_mul_cancel h2c_pos.ne'] at this
          linarith
        exact mul_nonneg hs.1.le hdiff
      have hφ0 : φ 0 = 0 := by simp [φ]
      have hle := hmono ⟨le_rfl, ht0_pos.le⟩ ⟨ht_nn, htt0⟩ ht_nn
      rw [hφ0] at hle
      dsimp only [φ] at hle
      linarith
    · -- Decreasing on `[t₀, 2]` (`φ' s ≤ 0`), so `φ t ≥ φ 2 = 0`
      have hanti : AntitoneOn φ (Set.Icc t₀ 2) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (hcont.mono fun s hs ↦ ⟨by linarith [hs.1, ht0_pos], hs.2⟩)
          (fun s hs ↦ (hderiv s ⟨by linarith [(interior_subset hs).1, ht0_pos],
            (interior_subset hs).2⟩).hasDerivWithinAt)
          fun s hs ↦ ?_
        rw [interior_Icc] at hs
        have h1s_pos := h1s s (by linarith [hs.1, ht0_pos])
        have hgt_inv : 1 / (2 * c) < 1 + s := by linarith [hs.1]
        have hdiff : 1 / (1 + s) - 2 * c ≤ 0 := by
          rw [sub_nonpos, div_le_iff₀ h1s_pos]
          have := mul_lt_mul_of_pos_right hgt_inv h2c_pos
          rw [one_div_mul_cancel h2c_pos.ne'] at this
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.1, ht0_pos]) hdiff
      have hφ2 : φ 2 = 0 := by
        dsimp only [φ, c]
        norm_num
      have hle := hanti ⟨ht0t, ht_hi⟩ ⟨ht0_lt.le, le_rfl⟩ ht_hi
      rw [hφ2] at hle
      dsimp only [φ] at hle
      linarith

/-- `(2 - Real.log 3) / 2`-exp-concavity of `-log (1 + v * ·)` on `[-1 / 2, 1 / 2]` for
`v ∈ [-1, 1]`. -/
theorem sub_log_one_add_le_expConcave {u lam v : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (hlam : lam ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    Real.log (1 + u * v) - Real.log (1 + lam * v) ≤
      (v / (1 + v * lam)) * (u - lam) -
        ((2 - Real.log 3) / 4) * (v / (1 + v * lam)) ^ 2 * (u - lam) ^ 2 := by
  have hu_abs := mul_abs_le_half hu hv
  have hlam_abs := mul_abs_le_half hlam hv
  have h1y_lo : (1 / 2 : ℝ) ≤ 1 + lam * v := by linarith [(abs_le.mp hlam_abs).1]
  have h1x_lo : (1 / 2 : ℝ) ≤ 1 + u * v := by linarith [(abs_le.mp hu_abs).1]
  have h1y_pos : 0 < 1 + lam * v := lt_of_lt_of_le (by norm_num) h1y_lo
  have h1x_pos : 0 < 1 + u * v := lt_of_lt_of_le (by norm_num) h1x_lo
  set t : ℝ := (v / (1 + v * lam)) * (u - lam)
  have ht_eq : 1 + t = (1 + u * v) / (1 + lam * v) := by
    have hden : 1 + v * lam ≠ 0 := by rw [mul_comm]; exact h1y_pos.ne'
    dsimp only [t]
    field_simp [hden]
    ring
  have ht_div : t = (u * v - lam * v) / (1 + lam * v) := by
    have hden : 1 + v * lam ≠ 0 := by rw [mul_comm]; exact h1y_pos.ne'
    dsimp only [t]
    field_simp [hden]
  have ht_lo : -2 / 3 ≤ t := by
    have huv_diff : -1 ≤ u * v - lam * v := by
      linarith [(abs_le.mp hu_abs).1, (abs_le.mp hlam_abs).2]
    rw [ht_div, le_div_iff₀ h1y_pos]
    have h1y_hi : 1 + lam * v ≤ 3 / 2 := by linarith [(abs_le.mp hlam_abs).2]
    linarith
  have ht_hi : t ≤ 2 := by
    rw [ht_div, div_le_iff₀ h1y_pos]
    have huv_diff : u * v - lam * v ≤ 1 := by
      linarith [(abs_le.mp hu_abs).2, (abs_le.mp hlam_abs).1]
    linarith
  have hlog_eq : Real.log (1 + u * v) - Real.log (1 + lam * v) = Real.log (1 + t) := by
    rw [ht_eq, Real.log_div h1x_pos.ne' h1y_pos.ne']
  have hb := exp_concave_scalar_bound ht_lo ht_hi
  rw [hlog_eq]
  have htsq : ((2 - Real.log 3) / 4) * (v / (1 + v * lam)) ^ 2 * (u - lam) ^ 2 =
      ((2 - Real.log 3) / 4) * t ^ 2 := by
    dsimp only [t]; ring
  linarith

private lemma one_sub_inv_le_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
  linarith

/-- Exact Cutkosky–Orabona logarithmic regret bound in terms of `onsQuadSum v T`:
for any `u ∈ [-1 / 2, 1 / 2]` and `∀ t < T, v t ∈ [-1, 1]`,
`∑ t < T, log (1 + u * v t) - onsLogWealth v T ≤
  (2 - log 3) / 16 + (2 - log 3)⁻¹ * log (onsQuadSum v T)`. -/
theorem ons_sum_log_sub_onsLogWealth_le_quadSum {v : ℕ → ℝ} {T : ℕ}
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) {u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (∑ t ∈ Finset.range T, Real.log (1 + u * v t)) - onsLogWealth v T ≤
      (2 - Real.log 3) / 16 + (1 / (2 - Real.log 3)) * Real.log (onsQuadSum v T) := by
  set c : ℝ := (2 - Real.log 3) / 4
  have h2_pos : 0 < 2 - Real.log 3 := two_sub_log_three_pos
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hstep (t : ℕ) (ht : t < T) :
      Real.log (1 + u * v t) - Real.log (1 + onsBet v t * v t) ≤
        (c * onsQuadSum v t * (u - onsBet v t) ^ 2 -
          c * onsQuadSum v (t + 1) * (u - onsBet v (t + 1)) ^ 2) +
          (1 / (2 - Real.log 3)) * (Real.log (onsQuadSum v (t + 1)) -
            Real.log (onsQuadSum v t)) := by
    have hlam := onsBet_mem_Icc v t
    have hconc := sub_log_one_add_le_expConcave hu hlam (hv t ht)
    rw [← onsGrad_def] at hconc
    set z : ℝ := onsGrad v t
    set a_prev : ℝ := onsQuadSum v t
    set a_curr : ℝ := onsQuadSum v (t + 1)
    have ha_curr_eq : a_curr = a_prev + z ^ 2 := onsQuadSum_succ v t
    have ha_prev_pos : 0 < a_prev := onsQuadSum_pos v t
    have ha_curr_pos : 0 < a_curr := onsQuadSum_pos v (t + 1)
    have hproj : (u - onsBet v (t + 1)) ^ 2 ≤
        (u - (onsBet v t + onsEta * z / a_curr)) ^ 2 := by
      rw [onsBet_succ]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_sub_onsClip_le hu) 2
    have hmul := mul_le_mul_of_nonneg_left hproj (mul_nonneg hc_pos.le ha_curr_pos.le)
    have hquad_exp : c * a_curr * (u - (onsBet v t + onsEta * z / a_curr)) ^ 2 =
        c * a_curr * (u - onsBet v t) ^ 2 - z * (u - onsBet v t) +
          (1 / (2 - Real.log 3)) * (z ^ 2 / a_curr) := by
      dsimp only [c]
      rw [onsEta_def]
      field_simp [h2_pos.ne', ha_curr_pos.ne']
      ring
    have hlin : z * (u - onsBet v t) - c * z ^ 2 * (u - onsBet v t) ^ 2 ≤
        c * a_prev * (u - onsBet v t) ^ 2 - c * a_curr * (u - onsBet v (t + 1)) ^ 2 +
          (1 / (2 - Real.log 3)) * (z ^ 2 / a_curr) := by
      have h1 : c * a_curr * (u - onsBet v (t + 1)) ^ 2 ≤
          c * a_curr * (u - onsBet v t) ^ 2 - z * (u - onsBet v t) +
            (1 / (2 - Real.log 3)) * (z ^ 2 / a_curr) := by
        linarith [hmul, hquad_exp]
      have h2 : c * a_prev * (u - onsBet v t) ^ 2 =
          c * a_curr * (u - onsBet v t) ^ 2 - c * z ^ 2 * (u - onsBet v t) ^ 2 := by
        rw [ha_curr_eq]; ring
      linarith
    have hlog_step : z ^ 2 / a_curr ≤
        Real.log (onsQuadSum v (t + 1)) - Real.log (onsQuadSum v t) := by
      have hle : a_prev ≤ a_curr := by rw [ha_curr_eq]; linarith [sq_nonneg z]
      have hsub : a_curr - a_prev = z ^ 2 := by rw [ha_curr_eq]; ring
      simpa only [hsub] using one_sub_inv_le_log ha_prev_pos hle
    have hlog_mul := mul_le_mul_of_nonneg_left hlog_step
      (div_nonneg zero_le_one h2_pos.le)
    exact hconc.trans (hlin.trans (by linarith))
  have hsum : (∑ t ∈ Finset.range T, Real.log (1 + u * v t)) - onsLogWealth v T ≤
      (∑ t ∈ Finset.range T,
        (c * onsQuadSum v t * (u - onsBet v t) ^ 2 -
          c * onsQuadSum v (t + 1) * (u - onsBet v (t + 1)) ^ 2)) +
        (1 / (2 - Real.log 3)) * (∑ t ∈ Finset.range T,
          (Real.log (onsQuadSum v (t + 1)) - Real.log (onsQuadSum v t))) := by
    rw [onsLogWealth_def, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
  have htel1 : ∑ t ∈ Finset.range T,
      (c * onsQuadSum v t * (u - onsBet v t) ^ 2 -
        c * onsQuadSum v (t + 1) * (u - onsBet v (t + 1)) ^ 2) =
      c * onsQuadSum v 0 * (u - onsBet v 0) ^ 2 -
        c * onsQuadSum v T * (u - onsBet v T) ^ 2 :=
    Finset.sum_range_sub' (fun t ↦ c * onsQuadSum v t * (u - onsBet v t) ^ 2) T
  have htel2 : ∑ t ∈ Finset.range T,
      (Real.log (onsQuadSum v (t + 1)) - Real.log (onsQuadSum v t)) =
      Real.log (onsQuadSum v T) - Real.log (onsQuadSum v 0) :=
    Finset.sum_range_sub (fun t ↦ Real.log (onsQuadSum v t)) T
  have hinit : c * onsQuadSum v 0 * (u - onsBet v 0) ^ 2 ≤ (2 - Real.log 3) / 16 := by
    rw [onsQuadSum_zero, onsBet_zero, sub_zero, mul_one]
    have hu_sq : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) (abs_le_half_of_mem_Icc hu) 2
    dsimp only [c]
    nlinarith [h2_pos]
  have hlast_nn : 0 ≤ c * onsQuadSum v T * (u - onsBet v T) ^ 2 :=
    mul_nonneg (mul_nonneg hc_pos.le (onsQuadSum_pos v T).le) (sq_nonneg _)
  rw [onsQuadSum_zero, onsBet_zero] at hinit
  rw [htel1, htel2, onsQuadSum_zero, Real.log_one, sub_zero, onsBet_zero] at hsum
  linarith

/-- Cutkosky–Orabona logarithmic regret bound: for any `u ∈ [-1 / 2, 1 / 2]` and
`∀ t < T, v t ∈ [-1, 1]`,
`∑ t < T, log (1 + u * v t) - onsLogWealth v T ≤
  (2 - log 3) / 16 + (2 - log 3)⁻¹ * log (1 + 4 * T)`. -/
theorem ons_sum_log_sub_onsLogWealth_le {v : ℕ → ℝ} {T : ℕ}
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) {u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (∑ t ∈ Finset.range T, Real.log (1 + u * v t)) - onsLogWealth v T ≤
      (2 - Real.log 3) / 16 + (1 / (2 - Real.log 3)) * Real.log (1 + 4 * (T : ℝ)) := by
  refine (ons_sum_log_sub_onsLogWealth_le_quadSum hv hu).trans ?_
  have hlog := Real.log_le_log (onsQuadSum_pos v T) (onsQuadSum_le_of_mem_Icc hv)
  gcongr
  exact div_nonneg zero_le_one two_sub_log_three_pos.le

/-- `12 * log T` logarithmic regret relaxation for `T ≥ 2`: for any `u ∈ [-1 / 2, 1 / 2]` and
`∀ t < T, v t ∈ [-1, 1]`,
`∑ t < T, log (1 + u * v t) - 12 * log T ≤ onsLogWealth v T`. -/
theorem ons_logWealth_ge_sub_twelve_log {v : ℕ → ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) {u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (∑ t ∈ Finset.range T, Real.log (1 + u * v t)) - 12 * Real.log T ≤ onsLogWealth v T := by
  have hreg := ons_sum_log_sub_onsLogWealth_le hv hu
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hc1 : (2 - Real.log 3) / 16 ≤ 1 := by linarith [two_sub_log_three_lt_one]
  have hc2 : 1 / (2 - Real.log 3) ≤ 2 := by
    rw [div_le_iff₀ two_sub_log_three_pos]
    linarith [one_half_lt_two_sub_log_three]
  have hlog4 : Real.log (1 + 4 * (T : ℝ)) ≤ 4 * Real.log T := by
    have hpoly : 1 + 4 * (T : ℝ) ≤ (T : ℝ) ^ 4 := by
      have : (0 : ℝ) ≤ (T - 2) * (T ^ 3 + 2 * T ^ 2 + 4 * T + 4) := by positivity
      nlinarith
    calc Real.log (1 + 4 * (T : ℝ)) ≤ Real.log ((T : ℝ) ^ 4) :=
          Real.log_le_log (by positivity) hpoly
      _ = 4 * Real.log T := by rw [Real.log_pow]; norm_num
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log T := by
    calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ ≤ Real.log T := Real.log_le_log zero_lt_two hT2
  have hbound : (2 - Real.log 3) / 16 + (1 / (2 - Real.log 3)) * Real.log (1 + 4 * (T : ℝ)) ≤
      12 * Real.log T := by
    have hlog_nn : 0 ≤ Real.log (1 + 4 * (T : ℝ)) :=
      Real.log_nonneg (by linarith)
    nlinarith
  linarith

/-- Supremum version of `ons_logWealth_ge_sub_twelve_log` for `T ≥ 2`. -/
theorem ons_logWealth_ge_iSup_sub_twelve_log {v : ℕ → ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) :
    (⨆ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∑ t ∈ Finset.range T, Real.log (1 + u * v t)) -
        12 * Real.log T ≤
      onsLogWealth v T := by
  have hi : ⨆ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ∑ t ∈ Finset.range T, Real.log (1 + u * v t) ≤ onsLogWealth v T + 12 * Real.log T := by
    refine ciSup_le fun u ↦ ?_
    by_cases hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [ciSup_pos hu]
      linarith [ons_logWealth_ge_sub_twelve_log hT hv hu]
    · rw [ciSup_neg hu, Real.sSup_empty]
      have h0 := ons_logWealth_ge_sub_twelve_log hT hv
        (u := 0) ⟨by norm_num, by norm_num⟩
      simp only [zero_mul, add_zero, Real.log_one, Finset.sum_const_zero] at h0
      linarith
  linarith

end ONSRegret

/-! ### Quadratic Hindsight Lower Bounds -/

section QuadraticBounds

/-- Exact quadratic lower bound `x - x ^ 2 ≤ Real.log (1 + x)` for all `x ≥ -1 / 2`. -/
theorem log_one_add_ge_sub_sq {x : ℝ} (hx : -1 / 2 ≤ x) : x - x ^ 2 ≤ Real.log (1 + x) := by
  set h : ℝ → ℝ := fun s ↦ Real.log (1 + s) - s + s ^ 2
  set h' : ℝ → ℝ := fun s ↦ s * (1 + 2 * s) / (1 + s)
  have h1s (s : ℝ) (hs : -1 / 2 ≤ s) : 0 < 1 + s := by linarith
  have hderiv (s : ℝ) (hs : -1 / 2 ≤ s) : HasDerivAt h (h' s) s := by
    have hs1 : 1 + s ≠ 0 := (h1s s hs).ne'
    have hlog := (Real.hasDerivAt_log hs1).comp s ((hasDerivAt_const s (1 : ℝ)).add
      (hasDerivAt_id s))
    have hd := (hlog.sub (hasDerivAt_id s)).add ((hasDerivAt_id s).pow 2)
    refine hd.congr_deriv ?_
    dsimp only [h']
    field_simp [hs1]
    simp only [id_eq]
    ring
  rcases le_total x 0 with hx0 | hx0
  · have hanti : AntitoneOn h (Set.Icc (-1 / 2 : ℝ) 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (((ContinuousOn.log (continuousOn_const.add continuousOn_id)
          fun s (hs : s ∈ Set.Icc (-1 / 2 : ℝ) 0) ↦ (h1s s hs.1).ne').sub
            continuousOn_id).add (continuousOn_id.pow 2))
        (fun s hs ↦ (hderiv s (interior_subset hs).1).hasDerivWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hpos1 : 0 < 1 + s := h1s s hs.1.le
      have hpos2 : 0 ≤ 1 + 2 * s := by linarith [hs.1]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs.2.le hpos2) hpos1.le
    have hle := hanti ⟨hx, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
    have h0 : h 0 = 0 := by simp [h]
    rw [h0] at hle
    dsimp only [h] at hle
    linarith
  · have hmono : MonotoneOn h (Set.Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (((ContinuousOn.log (continuousOn_const.add continuousOn_id)
          fun s (hs : s ∈ Set.Icc (0 : ℝ) x) ↦
            (h1s s (by linarith [hs.1])).ne').sub continuousOn_id).add
          (continuousOn_id.pow 2))
        (fun s hs ↦ (hderiv s (by linarith [(interior_subset hs).1])).hasDerivWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hpos1 : 0 < 1 + s := by linarith [hs.1]
      have hpos2 : 0 ≤ 1 + 2 * s := by linarith [hs.1]
      exact div_nonneg (mul_nonneg hs.1.le hpos2) hpos1.le
    have hle := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have h0 : h 0 = 0 := by simp [h]
    rw [h0] at hle
    dsimp only [h] at hle
    linarith

/-- Self-normalized quadratic lower bound for constant `λ ∈ [-1 / 2, 1 / 2]` when
`|∑ v| ≤ ∑ v ^ 2` and `0 < ∑ v ^ 2`. -/
lemma exists_bet_log_ge_div_sum_sq {v : ℕ → ℝ} {T : ℕ}
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1)
    (hB : |∑ t ∈ Finset.range T, v t| ≤ ∑ t ∈ Finset.range T, v t ^ 2)
    (hpos : 0 < ∑ t ∈ Finset.range T, v t ^ 2) :
    ∃ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      (∑ t ∈ Finset.range T, v t) ^ 2 / (4 * ∑ t ∈ Finset.range T, v t ^ 2) ≤
        ∑ t ∈ Finset.range T, Real.log (1 + u * v t) := by
  set S : ℝ := ∑ t ∈ Finset.range T, v t
  set Q : ℝ := ∑ t ∈ Finset.range T, v t ^ 2
  set u : ℝ := S / (2 * Q)
  have hu_mem : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    have h2Q : 0 < 2 * Q := mul_pos zero_lt_two hpos
    have hdiv : |u| ≤ 1 / 2 := by
      rw [show u = S / (2 * Q) from rfl, abs_div, abs_of_pos h2Q, div_le_iff₀ h2Q]
      linarith
    exact ⟨by linarith [(abs_le.mp hdiv).1], (abs_le.mp hdiv).2⟩
  refine ⟨u, hu_mem, ?_⟩
  have hsum : ∑ t ∈ Finset.range T, Real.log (1 + u * v t) ≥
      ∑ t ∈ Finset.range T, (u * v t - u ^ 2 * v t ^ 2) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hmul := mul_abs_le_half hu_mem (hv t (Finset.mem_range.mp ht))
    have huv : -1 / 2 ≤ u * v t := by linarith [(abs_le.mp hmul).1]
    have hlog := log_one_add_ge_sub_sq huv
    have hsq : (u * v t) ^ 2 = u ^ 2 * v t ^ 2 := by ring
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have halg : u * S - u ^ 2 * Q = S ^ 2 / (4 * Q) := by
    dsimp only [u]
    field_simp [hpos.ne']
    ring
  linarith

/-- Sharp `(T / 4) * ((∑ v) / T) ^ 2` hindsight quadratic lower bound on the supremum
log-wealth over `u ∈ [-1 / 2, 1 / 2]` for any `1 ≤ T` and `∀ t < T, v t ∈ [-1, 1]`. -/
theorem hindsight_logWealth_quarter_lower_bound {v : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      (T : ℝ) / 4 * ((∑ t ∈ Finset.range T, v t) / T) ^ 2 ≤
        ∑ t ∈ Finset.range T, Real.log (1 + u * v t) := by
  set S : ℝ := ∑ t ∈ Finset.range T, v t
  set Q : ℝ := ∑ t ∈ Finset.range T, v t ^ 2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hQ_le_T : Q ≤ T := by
    calc Q ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hvt : |v t| ≤ 1 := abs_le.mpr (hv t (Finset.mem_range.mp ht))
          calc v t ^ 2 = |v t| ^ 2 := (sq_abs (v t)).symm
            _ ≤ 1 ^ 2 := by gcongr
            _ = 1 := one_pow 2
      _ = T := by simp
  have hS_abs_le_T : |S| ≤ T := by
    calc |S| ≤ ∑ t ∈ Finset.range T, |v t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
          Finset.sum_le_sum fun t ht ↦ abs_le.mpr (hv t (Finset.mem_range.mp ht))
      _ = T := by simp
  have htarget_eq : (T : ℝ) / 4 * (S / T) ^ 2 = S ^ 2 / (4 * T) := by
    field_simp [hT_pos.ne']
  by_cases hB : |S| ≤ Q
  · rcases eq_or_lt_of_le (Finset.sum_nonneg fun t _ ↦ sq_nonneg (v t) : 0 ≤ Q) with
        hQ0 | hQpos
    · have hS0 : S = 0 := by
        have : |S| ≤ 0 := hQ0 ▸ hB
        exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      refine ⟨0, by norm_num, ?_⟩
      simp [S, hS0]
    · obtain ⟨u, hu_mem, hle⟩ := exists_bet_log_ge_div_sum_sq hv hB hQpos
      refine ⟨u, hu_mem, ?_⟩
      rw [htarget_eq]
      exact (div_le_div_of_nonneg_left (sq_nonneg S) (by positivity)
        (by linarith [hQ_le_T])).trans hle
  · push Not at hB
    by_cases hS_nonneg : 0 ≤ S
    · refine ⟨1 / 2, by norm_num, ?_⟩
      have hS_gt_Q : Q < S := by rwa [abs_of_nonneg hS_nonneg] at hB
      have hlog : ∑ t ∈ Finset.range T, Real.log (1 + (1 / 2 : ℝ) * v t) ≥
          (1 / 2 : ℝ) * S - (1 / 4 : ℝ) * Q := by
        calc ∑ t ∈ Finset.range T, Real.log (1 + (1 / 2 : ℝ) * v t)
            ≥ ∑ t ∈ Finset.range T, ((1 / 2 : ℝ) * v t - (1 / 4 : ℝ) * v t ^ 2) := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              have hvt := hv t (Finset.mem_range.mp ht)
              have h1 := log_one_add_ge_sub_sq (by linarith [hvt.1] : (-1 / 2 : ℝ) ≤ (1 / 2) * v t)
              have hsq : ((1 / 2 : ℝ) * v t) ^ 2 = (1 / 4 : ℝ) * v t ^ 2 := by ring
              linarith
          _ = (1 / 2 : ℝ) * S - (1 / 4 : ℝ) * Q := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hquad : S ^ 2 / (4 * T) ≤ (1 / 4 : ℝ) * S := by
        rw [div_le_iff₀ (by positivity)]
        have hST : S ≤ T := (le_abs_self S).trans hS_abs_le_T
        nlinarith
      rw [htarget_eq]
      linarith
    · refine ⟨-1 / 2, by norm_num, ?_⟩
      have hS_neg : S < 0 := not_le.mp hS_nonneg
      have hnegS_gt_Q : Q < -S := by rwa [abs_of_neg hS_neg] at hB
      have hlog : ∑ t ∈ Finset.range T, Real.log (1 + (-1 / 2 : ℝ) * v t) ≥
          (-1 / 2 : ℝ) * S - (1 / 4 : ℝ) * Q := by
        calc ∑ t ∈ Finset.range T, Real.log (1 + (-1 / 2 : ℝ) * v t)
            ≥ ∑ t ∈ Finset.range T, ((-1 / 2 : ℝ) * v t - (1 / 4 : ℝ) * v t ^ 2) := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              have hvt := hv t (Finset.mem_range.mp ht)
              have h1 := log_one_add_ge_sub_sq
                (by linarith [hvt.2] : (-1 / 2 : ℝ) ≤ (-1 / 2) * v t)
              have hsq : ((-1 / 2 : ℝ) * v t) ^ 2 = (1 / 4 : ℝ) * v t ^ 2 := by ring
              linarith
          _ = (-1 / 2 : ℝ) * S - (1 / 4 : ℝ) * Q := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hquad : S ^ 2 / (4 * T) ≤ (1 / 4 : ℝ) * (-S) := by
        rw [div_le_iff₀ (by positivity)]
        have hST : -S ≤ T := (neg_le_abs S).trans hS_abs_le_T
        nlinarith
      rw [htarget_eq]
      linarith

/-- `(T / 8) * ((∑ v) / T) ^ 2` quadratic lower bound on the supremum hindsight log-wealth
over `u ∈ [-1 / 2, 1 / 2]` for `1 ≤ T` and `∀ t < T, v t ∈ [-1, 1]`. -/
theorem hindsight_logWealth_quad_lower_bound {v : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) :
    (T : ℝ) / 8 * ((∑ t ∈ Finset.range T, v t) / T) ^ 2 ≤
      ⨆ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∑ t ∈ Finset.range T, Real.log (1 + u * v t) := by
  obtain ⟨u, hu_mem, hle⟩ := hindsight_logWealth_quarter_lower_bound hT hv
  have hhalf : (T : ℝ) / 8 * ((∑ t ∈ Finset.range T, v t) / T) ^ 2 ≤
      (T : ℝ) / 4 * ((∑ t ∈ Finset.range T, v t) / T) ^ 2 := by
    have hnn : 0 ≤ (T : ℝ) * ((∑ t ∈ Finset.range T, v t) / T) ^ 2 := by positivity
    linarith
  have hbdd_outer : BddAbove (Set.range fun w : ℝ ↦
      ⨆ (_ : w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)), ∑ t ∈ Finset.range T, Real.log (1 + w * v t)) := by
    refine ⟨max ((T : ℝ) * Real.log (3 / 2)) 0, ?_⟩
    rintro _ ⟨w, rfl⟩
    dsimp only
    by_cases hw : w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [ciSup_pos hw]
      refine le_trans ?_ (le_max_left _ 0)
      calc ∑ t ∈ Finset.range T, Real.log (1 + w * v t)
          ≤ ∑ _t ∈ Finset.range T, Real.log (3 / 2) := by
            refine Finset.sum_le_sum fun t ht ↦ Real.log_le_log ?_ ?_
            · have hmul := mul_abs_le_half hw (hv t (Finset.mem_range.mp ht))
              linarith [(abs_le.mp hmul).1]
            · have hmul := mul_abs_le_half hw (hv t (Finset.mem_range.mp ht))
              linarith [(abs_le.mp hmul).2]
        _ = (T : ℝ) * Real.log (3 / 2) := by simp
    · rw [ciSup_neg hw, Real.sSup_empty]
      exact le_max_right _ 0
  have hsu : ∑ t ∈ Finset.range T, Real.log (1 + u * v t) ≤
      ⨆ w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∑ t ∈ Finset.range T, Real.log (1 + w * v t) :=
    le_ciSup_of_le hbdd_outer u (le_ciSup_of_le ⟨∑ t ∈ Finset.range T, Real.log (1 + u * v t),
      by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ hu_mem le_rfl)
  exact hhalf.trans (hle.trans hsu)

/-- Exponential quadratic wealth lower bound for `T ≥ 2`:
`exp ((T / 8) * ((∑ t < T, v t) / T) ^ 2 - 12 * log T) ≤ onsWealth v T`. -/
theorem onsWealth_ge_exp_quad_sub_twelve_log {v : ℕ → ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp ((T : ℝ) / 8 * ((∑ t ∈ Finset.range T, v t) / T) ^ 2 - 12 * Real.log T) ≤
      onsWealth v T := by
  rw [← exp_onsLogWealth_eq_onsWealth hv, Real.exp_le_exp]
  obtain ⟨u, hu_mem, hle⟩ := hindsight_logWealth_quarter_lower_bound (by omega) hv
  have hhalf : (T : ℝ) / 8 * ((∑ t ∈ Finset.range T, v t) / T) ^ 2 ≤
      (T : ℝ) / 4 * ((∑ t ∈ Finset.range T, v t) / T) ^ 2 := by
    have hnn : 0 ≤ (T : ℝ) * ((∑ t ∈ Finset.range T, v t) / T) ^ 2 := by positivity
    linarith
  exact (sub_le_sub_right (hhalf.trans hle) (12 * Real.log T)).trans
    (ons_logWealth_ge_sub_twelve_log hT hv hu_mem)

/-- Self-normalized quadratic lower bound on `onsLogWealth v T` in the variance-dominated regime
`|∑ v| ≤ ∑ v ^ 2` with `0 < ∑ v ^ 2` for `T ≥ 2`. -/
theorem ons_logWealth_ge_div_sum_sq_sub_twelve_log {v : ℕ → ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1)
    (hB : |∑ t ∈ Finset.range T, v t| ≤ ∑ t ∈ Finset.range T, v t ^ 2)
    (hpos : 0 < ∑ t ∈ Finset.range T, v t ^ 2) :
    (∑ t ∈ Finset.range T, v t) ^ 2 / (4 * ∑ t ∈ Finset.range T, v t ^ 2) - 12 * Real.log T ≤
      onsLogWealth v T := by
  obtain ⟨u, hu_mem, hle⟩ := exists_bet_log_ge_div_sum_sq hv hB hpos
  exact (sub_le_sub_right hle _).trans (ons_logWealth_ge_sub_twelve_log hT hv hu_mem)

/-- Linear lower bound on `onsLogWealth v T` in the large-sum positive regime
`∑ v ^ 2 ≤ ∑ v` for `T ≥ 2`. -/
theorem ons_logWealth_ge_quarter_sum_sub_twelve_log {v : ℕ → ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hv : ∀ t < T, v t ∈ Set.Icc (-1 : ℝ) 1)
    (hC1 : ∑ t ∈ Finset.range T, v t ^ 2 ≤ ∑ t ∈ Finset.range T, v t) :
    (1 / 4 : ℝ) * (∑ t ∈ Finset.range T, v t) - 12 * Real.log T ≤ onsLogWealth v T := by
  have hlog : ∑ t ∈ Finset.range T, Real.log (1 + (1 / 2 : ℝ) * v t) ≥
      (1 / 2 : ℝ) * (∑ t ∈ Finset.range T, v t) -
        (1 / 4 : ℝ) * (∑ t ∈ Finset.range T, v t ^ 2) := by
    calc ∑ t ∈ Finset.range T, Real.log (1 + (1 / 2 : ℝ) * v t)
        ≥ ∑ t ∈ Finset.range T, ((1 / 2 : ℝ) * v t - (1 / 4 : ℝ) * v t ^ 2) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hvt := hv t (Finset.mem_range.mp ht)
          have h1 := log_one_add_ge_sub_sq (by linarith [hvt.1] : (-1 / 2 : ℝ) ≤ (1 / 2) * v t)
          have hsq : ((1 / 2 : ℝ) * v t) ^ 2 = (1 / 4 : ℝ) * v t ^ 2 := by ring
          linarith
      _ = (1 / 2 : ℝ) * (∑ t ∈ Finset.range T, v t) -
            (1 / 4 : ℝ) * (∑ t ∈ Finset.range T, v t ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hq : (1 / 4 : ℝ) * (∑ t ∈ Finset.range T, v t) ≤
      ∑ t ∈ Finset.range T, Real.log (1 + (1 / 2 : ℝ) * v t) := by linarith
  exact (sub_le_sub_right hq _).trans (ons_logWealth_ge_sub_twelve_log hT hv (by norm_num))

end QuadraticBounds

/-! ### Sharpness and Sign-Error Witnesses -/

section Witnesses

/-- Sign-flipped (erroneous gradient-descent) ONS update replacing `+ onsEta * z / a'` with `-`. -/
noncomputable def onsSignFlippedState (v : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | t + 1 =>
    let st := onsSignFlippedState v t
    let z := v t / (1 + v t * st.1)
    let a' := st.2 + z ^ 2
    (onsClip (st.1 - onsEta * z / a'), a')

/-- Definitional recursion for `onsSignFlippedState`. -/
lemma onsSignFlippedState_def (v : ℕ → ℝ) (t : ℕ) :
    onsSignFlippedState v t = match t with
      | 0 => (0, 1)
      | k + 1 =>
        let st := onsSignFlippedState v k
        let z := v k / (1 + v k * st.1)
        let a' := st.2 + z ^ 2
        (onsClip (st.1 - onsEta * z / a'), a') := by
  cases t <;> rfl

/-- Initial state `onsSignFlippedState v 0 = (0, 1)`. -/
@[simp, grind =]
lemma onsSignFlippedState_zero (v : ℕ → ℝ) : onsSignFlippedState v 0 = (0, 1) := rfl

/-- One-step recurrence for `onsSignFlippedState`. -/
@[simp, grind =]
lemma onsSignFlippedState_succ (v : ℕ → ℝ) (t : ℕ) :
    onsSignFlippedState v (t + 1) =
      (onsClip ((onsSignFlippedState v t).1 -
        onsEta * (v t / (1 + v t * (onsSignFlippedState v t).1)) /
          ((onsSignFlippedState v t).2 + (v t / (1 + v t * (onsSignFlippedState v t).1)) ^ 2)),
        (onsSignFlippedState v t).2 + (v t / (1 + v t * (onsSignFlippedState v t).1)) ^ 2) :=
  rfl

/-- On the constant positive sequence `v ≡ 1`:
1. The sign-flipped update fixes `lam t = -1 / 2` for all `t ≥ 1` and decays exponentially as
   `(1 / 2) ^ (T - 1)`.
2. The repaired ONS update sets `onsBet v t = 1 / 2` for all `t ≥ 1`, giving exponential wealth
   `(3 / 2) ^ (T - 1)`. -/
theorem exists_ons_sign_flip_decay_and_const_one_growth :
    let v : ℕ → ℝ := fun _ ↦ 1
    let badBet : ℕ → ℝ := fun t ↦ (onsSignFlippedState v t).1
    let badWealth : ℕ → ℝ := fun T ↦ ∏ t ∈ Finset.range T, (1 + badBet t * v t)
    (∀ t ≥ 1, badBet t = -1 / 2) ∧
    (∀ T ≥ 1, badWealth T = (1 / 2 : ℝ) ^ (T - 1)) ∧
    (∀ t ≥ 1, onsBet v t = 1 / 2) ∧
    (∀ T ≥ 1, onsWealth v T = (3 / 2 : ℝ) ^ (T - 1)) := by
  intro v badBet badWealth
  have h2_lt : 2 < onsEta := two_lt_onsEta
  have hbad_state : ∀ t ≥ 1, (onsSignFlippedState v t).1 = -1 / 2 ∧
      1 ≤ (onsSignFlippedState v t).2 := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le ht with h1 | hgt
      · have ht0 : t = 0 := by omega
        subst ht0
        rw [onsSignFlippedState_succ, onsSignFlippedState_zero]
        dsimp only [v]
        norm_num
        have hclip : onsClip (-(onsEta / 2)) = -1 / 2 := by
          rw [onsClip_def, max_eq_left (by linarith : -(onsEta / 2) ≤ -1 / 2), min_eq_right]
          norm_num
        rw [hclip]
        norm_num
      · obtain ⟨hlam, ha⟩ := ih (by omega)
        rw [onsSignFlippedState_succ, hlam]
        have hz : v t / (1 + v t * (-1 / 2 : ℝ)) = 2 := by dsimp only [v]; norm_num
        rw [hz]
        have hpos : 0 < onsEta * 2 / ((onsSignFlippedState v t).2 + 2 ^ 2) := by
          have := onsEta_pos; positivity
        have hclip : onsClip ((-1 / 2 : ℝ) -
            onsEta * 2 / ((onsSignFlippedState v t).2 + 2 ^ 2)) = -1 / 2 := by
          rw [onsClip_def, max_eq_left (by linarith), min_eq_right (by norm_num)]
        exact ⟨hclip, by linarith⟩
  have hgood_bet : ∀ t ≥ 1, onsBet v t = 1 / 2 := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le ht with h1 | hgt
      · have ht0 : t = 0 := by omega
        subst ht0
        rw [onsBet_succ, onsQuadSum_succ, onsQuadSum_zero, onsGrad_def, onsBet_zero]
        dsimp only [v]
        norm_num
        rw [onsClip_def, max_eq_right (by linarith : (-1 / 2 : ℝ) ≤ onsEta / 2),
          min_eq_left (by linarith : (1 / 2 : ℝ) ≤ onsEta / 2)]
      · have hprev := ih (by omega)
        rw [onsBet_succ, onsQuadSum_succ, onsGrad_def, hprev]
        have hz : v t / (1 + v t * (1 / 2)) = 2 / 3 := by dsimp only [v]; norm_num
        rw [hz]
        have hpos : 0 ≤ onsEta * (2 / 3) / (onsQuadSum v t + (2 / 3) ^ 2) := by
          have := onsEta_pos; have := onsQuadSum_pos v t; positivity
        rw [onsClip_def, max_eq_right (by linarith), min_eq_left (by linarith)]
  refine ⟨fun t ht ↦ (hbad_state t ht).1, fun T hT ↦ ?_, hgood_bet, fun T hT ↦ ?_⟩
  · induction T with
    | zero => omega
    | succ T ih =>
      rcases eq_or_lt_of_le hT with h1 | hgt
      · have hT0 : T = 0 := by omega
        subst hT0
        simp [badWealth, badBet, onsSignFlippedState_zero]
      · have hprev := ih (by omega)
        have hbT : badBet T = -1 / 2 := (hbad_state T (by omega)).1
        rw [show badWealth (T + 1) = badWealth T * (1 + badBet T * v T) by
          simp only [badWealth, Finset.prod_range_succ], hprev, hbT]
        simp only [v, mul_one, show T + 1 - 1 = (T - 1) + 1 by omega, pow_succ]
        ring
  · induction T with
    | zero => omega
    | succ T ih =>
      rcases eq_or_lt_of_le hT with h1 | hgt
      · have hT0 : T = 0 := by omega
        subst hT0
        simp [v]
      · have hprev := ih (by omega)
        rw [onsWealth_succ, hprev, hgood_bet T (by omega)]
        simp only [v, mul_one, show T + 1 - 1 = (T - 1) + 1 by omega, pow_succ]
        ring

/-- Strict `T = 1` counterexamples showing why `onsWealth` violates the unshifted `- log T` bound
at `T = 1, v 0 = 1` and the unguarded `(∑ v ^ 2)⁻¹ * exp(...)` bound at `T = 1, v 0 = -1 / 2`. -/
theorem exists_ons_unit_step_lt_uncorrected_bounds :
    (let v : ℕ → ℝ := fun _ ↦ 1
     onsWealth v 1 < Real.exp ((1 : ℝ) / 8 * ((∑ t ∈ Finset.range 1, v t) / 1) ^ 2 -
       Real.log 1)) ∧
    (let v : ℕ → ℝ := fun _ ↦ -1 / 2
     onsWealth v 1 < (∑ t ∈ Finset.range 1, v t ^ 2)⁻¹ *
       Real.exp ((∑ t ∈ Finset.range 1, v t) ^ 2 /
         (4 * (∑ t ∈ Finset.range 1, v t ^ 2 + ∑ t ∈ Finset.range 1, v t)))) := by
  constructor
  · simp only [onsWealth_succ, onsWealth_zero, onsBet_zero, add_zero, mul_one,
      Finset.sum_range_one, div_one, one_pow, Real.log_one, sub_zero]
    rw [Real.one_lt_exp_iff]
    norm_num
  · simp only [onsWealth_succ, onsWealth_zero, onsBet_zero, zero_mul, add_zero, mul_one,
      Finset.sum_range_one]
    have hnum : ((-1 / 2 : ℝ)) ^ 2 / (4 * ((-1 / 2 : ℝ) ^ 2 + (-1 / 2 : ℝ))) = -1 / 4 := by
      norm_num
    have hinv : ((-1 / 2 : ℝ) ^ 2)⁻¹ = 4 := by norm_num
    rw [hnum, hinv]
    have hexp : (1 / 2 : ℝ) < Real.exp (-1 / 4) := by
      have h1 : (1 - 1 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
        linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
      linarith
    linarith

end Witnesses

end ProbabilityTheory

end
