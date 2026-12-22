module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Extended-Order Generalized Power Means

This module defines the Hardy–Littlewood–Pólya generalized power mean
`PaperLib.Real.powerMean r hk a` of order `r : EReal` (`r ∈ [-∞, +∞]`) for finite real families
`a : Fin k → ℝ` (`0 < k`), and establishes its algebraic identities, singular limits
(`r → 0`, `r → +∞`, `r → -∞`), and full monotonicity and equality characterization across all
extended real orders `r < s`.

## Main declarations

- `PaperLib.Real.powerMean`, `PaperLib.Real.powerMean_def`, `PaperLib.Real.powerMean_bot`,
  `PaperLib.Real.powerMean_top`, `PaperLib.Real.powerMean_zero`,
  `PaperLib.Real.powerMean_coe_ne_zero`, `PaperLib.Real.powerMean_coe_of_pos`,
  `PaperLib.Real.powerMean_coe_of_pos_order`, `PaperLib.Real.powerMean_one`,
  `PaperLib.Real.powerMean_neg_one`, `PaperLib.Real.powerMean_const`,
  `PaperLib.Real.powerMean_pos`, `PaperLib.Real.powerMean_nonneg`,
  `PaperLib.Real.powerMean_le_top`, `PaperLib.Real.bot_le_powerMean`,
  `PaperLib.Real.powerMean_le_sum_of_nonneg`, `PaperLib.Real.powerMean_smul`,
  `PaperLib.Real.powerMean_inv`, `PaperLib.Real.log_powerMean_zero`,
  `PaperLib.Real.log_powerMean_coe`, `PaperLib.Real.log_powerMean_coe_eq_logsumexp`:
  extended-order power mean definition and algebraic API.
- `PaperLib.Real.tendsto_powerMean_zero`, `PaperLib.Real.tendsto_powerMean_top`,
  `PaperLib.Real.tendsto_powerMean_bot`: continuity at `0` and convergence to the maximum and
  minimum at `±∞`.
- `PaperLib.Real.powerMean_le_powerMean`, `PaperLib.Real.powerMean_le_powerMean_of_nonneg`,
  `PaperLib.Real.powerMean_eq_iff`, `PaperLib.Real.powerMean_lt_of_ne`:
  Hardy–Littlewood–Pólya extended power mean inequality and strict equality characterization for
  all `r < s` in `EReal`.

## References

* Raphaël Razafindralambo, Rémy Sun, Frédéric Precioso, Damien Garreau, Pierre-Alexandre Mattei,
  *Beyond Mixtures and Products for Ensemble Aggregation: A Likelihood Perspective on
  Generalized Means*, arXiv:2603.04204 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Real
open scoped Topology ENNReal

namespace PaperLib.Real

/-! ### 1. Definition and algebraic API -/

/-- Extended-order generalized (power) mean `M_r(a_1, ..., a_k)` of order `r : EReal` for a finite
family `a : Fin k → ℝ` (`0 < k`). At `r = ⊥` (`-∞`) it equals `min_i a_i`; at `r = ⊤` (`+∞`) it
equals `max_i a_i`; at `r = 0` it is the geometric mean `(∏ i, a i) ^ (1 / k)`; and at nonzero
finite `r = p` it is `((1 / k) * ∑ i, a i ^ p) ^ (1 / p)` (defaulting to `0` when `p < 0` and
some `a i ≤ 0`). -/
noncomputable def powerMean (r : EReal) {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) : ℝ :=
  EReal.rec
    (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a)
    (fun p : ℝ ↦
      if p = 0 then (∏ i : Fin k, a i) ^ (1 / (k : ℝ))
      else if p < 0 ∧ ∃ i, a i ≤ 0 then 0
      else ((1 / (k : ℝ)) * ∑ i : Fin k, (a i) ^ p) ^ (1 / p))
    (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a)
    r

/-- Unfolding equation for `PaperLib.Real.powerMean`. -/
theorem powerMean_def (r : EReal) {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    powerMean r hk a =
      EReal.rec
        (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a)
        (fun p : ℝ ↦
          if p = 0 then (∏ i : Fin k, a i) ^ (1 / (k : ℝ))
          else if p < 0 ∧ ∃ i, a i ≤ 0 then 0
          else ((1 / (k : ℝ)) * ∑ i : Fin k, (a i) ^ p) ^ (1 / p))
        (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a)
        r := by
  rfl

/-- At `r = ⊥` (`-∞`), `PaperLib.Real.powerMean` evaluates to the minimum entry. -/
@[simp]
theorem powerMean_bot {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    powerMean ⊥ hk a = Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a := by
  rfl

/-- At `r = ⊤` (`+∞`), `PaperLib.Real.powerMean` evaluates to the maximum entry. -/
@[simp]
theorem powerMean_top {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    powerMean ⊤ hk a = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a := by
  rfl

/-- At `r = 0`, `PaperLib.Real.powerMean` evaluates to the geometric mean. -/
@[simp]
theorem powerMean_zero {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    powerMean 0 hk a = (∏ i : Fin k, a i) ^ (1 / (k : ℝ)) := by
  change (if (0 : ℝ) = 0 then (∏ i : Fin k, a i) ^ (1 / (k : ℝ)) else _) = _
  simp

/-- Evaluation of `PaperLib.Real.powerMean` at a nonzero real order `(p : ℝ)`. -/
theorem powerMean_coe_ne_zero {p : ℝ} (hp : p ≠ 0) {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    powerMean (p : EReal) hk a =
      if p < 0 ∧ ∃ i, a i ≤ 0 then 0
      else ((1 / (k : ℝ)) * ∑ i : Fin k, (a i) ^ p) ^ (1 / p) := by
  change (if p = 0 then _ else _) = _
  simp [hp]

/-- Evaluation of `PaperLib.Real.powerMean` at a nonzero real order `(p : ℝ)` on positive
inputs. -/
theorem powerMean_coe_of_pos {p : ℝ} (hp : p ≠ 0) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) :
    powerMean (p : EReal) hk a = ((1 / (k : ℝ)) * ∑ i : Fin k, (a i) ^ p) ^ (1 / p) := by
  rw [powerMean_coe_ne_zero hp hk a]
  split_ifs with h
  · rcases h with ⟨_, i, hi⟩
    exact absurd hi (ha i).not_ge
  · rfl

/-- Evaluation of `PaperLib.Real.powerMean` at a nonzero real order `(p : ℝ)` on nonnegative
inputs when `0 < p`. -/
theorem powerMean_coe_of_pos_order {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    powerMean (p : EReal) hk a = ((1 / (k : ℝ)) * ∑ i : Fin k, (a i) ^ p) ^ (1 / p) := by
  rw [powerMean_coe_ne_zero hp.ne' hk a]
  split_ifs with h
  · exact absurd h.1 hp.not_gt
  · rfl

/-- At `r = 1`, `PaperLib.Real.powerMean` evaluates to the arithmetic mean
`(1 / k) * ∑ i, a i`. -/
@[simp]
theorem powerMean_one {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    powerMean 1 hk a = (1 / (k : ℝ)) * ∑ i : Fin k, a i := by
  have h1 : (1 : EReal) = ((1 : ℝ) : EReal) := rfl
  rw [h1, powerMean_coe_of_pos_order zero_lt_one hk a]
  simp

/-- At `r = -1`, `PaperLib.Real.powerMean` evaluates to the harmonic mean
`((1 / k) * ∑ i, (a i)⁻¹)⁻¹` on positive inputs. -/
theorem powerMean_neg_one {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    powerMean (-1 : EReal) hk a = ((1 / (k : ℝ)) * ∑ i : Fin k, (a i)⁻¹)⁻¹ := by
  have hm1 : (-1 : EReal) = ((-1 : ℝ) : EReal) := rfl
  rw [hm1, powerMean_coe_of_pos (by norm_num) hk ha]
  simp [rpow_neg_one]

/-- Strict positivity of `PaperLib.Real.powerMean r hk a` for all `r : EReal` when every
`a i > 0`. -/
theorem powerMean_pos (r : EReal) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    0 < powerMean r hk a := by
  cases r with
  | bot =>
    rw [powerMean_bot]
    exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ ha i
  | top =>
    rw [powerMean_top]
    exact (Finset.lt_sup'_iff _).mpr ⟨⟨0, hk⟩, Finset.mem_univ _, ha ⟨0, hk⟩⟩
  | coe p =>
    by_cases hp : p = 0
    · subst hp
      rw [EReal.coe_zero, powerMean_zero]
      exact rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ ha i) _
    · rw [powerMean_coe_of_pos hp hk ha]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hsum : 0 < ∑ i : Fin k, a i ^ p :=
        Finset.sum_pos (fun i _ ↦ rpow_pos_of_pos (ha i) p) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      exact rpow_pos_of_pos (mul_pos (one_div_pos.mpr hk_pos) hsum) _

/-- Nonnegativity of `PaperLib.Real.powerMean r hk a` for all `r : EReal` when every
`0 ≤ a i`. -/
theorem powerMean_nonneg (r : EReal) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ powerMean r hk a := by
  cases r with
  | bot =>
    rw [powerMean_bot]
    exact Finset.le_inf' _ _ fun i _ ↦ ha i
  | top =>
    rw [powerMean_top]
    exact (Finset.le_sup'_iff _).mpr ⟨⟨0, hk⟩, Finset.mem_univ _, ha ⟨0, hk⟩⟩
  | coe p =>
    by_cases hp : p = 0
    · subst hp
      rw [EReal.coe_zero, powerMean_zero]
      exact rpow_nonneg (Finset.prod_nonneg fun i _ ↦ ha i) _
    · rw [powerMean_coe_ne_zero hp hk a]
      split_ifs
      · exact le_rfl
      · exact rpow_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ ↦ rpow_nonneg (ha i) p)) _

/-- Constant family identity: `powerMean r hk (fun _ ↦ c) = c` for all `r : EReal` and `0 ≤ c`. -/
@[simp]
theorem powerMean_const (r : EReal) {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) :
    powerMean r hk (fun _ ↦ c) = c := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  cases r with
  | bot =>
    rw [powerMean_bot]
    exact le_antisymm (Finset.inf'_le (fun _ : Fin k ↦ c) (Finset.mem_univ ⟨0, hk⟩))
      (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  | top =>
    rw [powerMean_top]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin k ↦ c) (Finset.mem_univ ⟨0, hk⟩))
  | coe p =>
    by_cases hp : p = 0
    · subst hp
      rw [EReal.coe_zero, powerMean_zero, Finset.prod_const, Finset.card_fin, ← rpow_natCast,
        ← rpow_mul hc, mul_one_div_cancel hk_ne, rpow_one]
    · rw [powerMean_coe_ne_zero hp hk]
      split_ifs with hneg
      · rcases hneg with ⟨hp_neg, _, hc_le⟩
        have hc0 : c = 0 := le_antisymm hc_le hc
        exact hc0.symm
      · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hk_ne, one_mul, ← rpow_mul hc, mul_one_div_cancel hp, rpow_one]

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Every power mean is bounded below by the minimum coordinate
(`powerMean ⊥ hk a ≤ powerMean r hk a`) when `∀ i, 0 ≤ a i`. -/
theorem bot_le_powerMean (r : EReal) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) :
    powerMean ⊥ hk a ≤ powerMean r hk a := by
  set m := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a
  have hm_nonneg : 0 ≤ m := Finset.le_inf' _ _ fun i _ ↦ ha i
  have hm_le : ∀ i, m ≤ a i := fun i ↦ Finset.inf'_le a (Finset.mem_univ i)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [powerMean_bot]
  change m ≤ powerMean r hk a
  cases r with
  | bot => exact le_rfl
  | top => exact le_trans (hm_le ⟨0, hk⟩) (Finset.le_sup' a (Finset.mem_univ ⟨0, hk⟩))
  | coe p =>
    by_cases hp : p = 0
    · subst hp
      rw [EReal.coe_zero, powerMean_zero]
      have hprod : m ^ k ≤ ∏ i : Fin k, a i := by
        have h : (∏ _i : Fin k, m) ≤ ∏ i : Fin k, a i :=
          finset_prod_le_prod Finset.univ (fun _ _ ↦ hm_nonneg) fun i _ ↦ hm_le i
        simpa [Finset.prod_const, Finset.card_fin] using h
      calc m = (m ^ k) ^ (1 / (k : ℝ)) := by
              rw [← rpow_natCast, ← rpow_mul hm_nonneg, mul_one_div_cancel hk_ne, rpow_one]
        _ ≤ (∏ i : Fin k, a i) ^ (1 / (k : ℝ)) := rpow_le_rpow (pow_nonneg hm_nonneg k) hprod
              (one_div_nonneg.mpr hk_pos.le)
    · rw [powerMean_coe_ne_zero hp hk a]
      split_ifs with hneg
      · rcases hneg with ⟨_, i, hi⟩
        exact le_trans (hm_le i) hi
      · rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
        · have ha_pos : ∀ i, 0 < a i := fun i ↦ lt_of_not_ge fun hi ↦ hneg ⟨hp_neg, i, hi⟩
          have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ ↦ ha_pos i
          have hsum_le : (1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p ≤ m ^ p := by
            have hle : ∀ i : Fin k, a i ^ p ≤ m ^ p := fun i ↦
              rpow_le_rpow_of_nonpos hm_pos (hm_le i) hp_neg.le
            calc (1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p
                ≤ (1 / (k : ℝ)) * ∑ _i : Fin k, m ^ p :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) (by positivity)
              _ = m ^ p := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
                    one_div_mul_cancel hk_ne, one_mul]
          have hsum_pos : 0 < (1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p :=
            mul_pos (one_div_pos.mpr hk_pos)
              (Finset.sum_pos (fun i _ ↦ rpow_pos_of_pos (ha_pos i) p)
                ⟨⟨0, hk⟩, Finset.mem_univ _⟩)
          calc m = (m ^ p) ^ (1 / p) := by
                rw [← rpow_mul hm_pos.le, mul_one_div_cancel hp, rpow_one]
            _ ≤ ((1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p) ^ (1 / p) :=
                rpow_le_rpow_of_nonpos hsum_pos hsum_le (one_div_nonpos.mpr hp_neg.le)
        · have hle_sum : m ^ p ≤ (1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p := by
            have hle : ∀ i : Fin k, m ^ p ≤ a i ^ p := fun i ↦
              rpow_le_rpow hm_nonneg (hm_le i) hp_pos.le
            calc m ^ p = (1 / (k : ℝ)) * ∑ _i : Fin k, m ^ p := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
                    one_div_mul_cancel hk_ne, one_mul]
              _ ≤ (1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) (by positivity)
          calc m = (m ^ p) ^ (1 / p) := by
                rw [← rpow_mul hm_nonneg, mul_one_div_cancel hp, rpow_one]
            _ ≤ ((1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p) ^ (1 / p) :=
                rpow_le_rpow (rpow_nonneg hm_nonneg p) hle_sum (one_div_nonneg.mpr hp_pos.le)

/-- Every power mean is bounded above by the maximum coordinate
(`powerMean r hk a ≤ powerMean ⊤ hk a`) when `∀ i, 0 ≤ a i`. -/
theorem powerMean_le_top (r : EReal) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) :
    powerMean r hk a ≤ powerMean ⊤ hk a := by
  set M := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a
  have hM_nonneg : 0 ≤ M := le_trans (ha ⟨0, hk⟩) (Finset.le_sup' a (Finset.mem_univ ⟨0, hk⟩))
  have h_le_M : ∀ i, a i ≤ M := fun i ↦ Finset.le_sup' a (Finset.mem_univ i)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [powerMean_top]
  change powerMean r hk a ≤ M
  cases r with
  | bot => exact le_trans (Finset.inf'_le a (Finset.mem_univ ⟨0, hk⟩)) (h_le_M ⟨0, hk⟩)
  | top => exact le_rfl
  | coe p =>
    by_cases hp : p = 0
    · subst hp
      rw [EReal.coe_zero, powerMean_zero]
      have hprod : ∏ i : Fin k, a i ≤ M ^ k := by
        have h : (∏ i : Fin k, a i) ≤ ∏ _i : Fin k, M :=
          finset_prod_le_prod Finset.univ (fun i _ ↦ ha i) fun i _ ↦ h_le_M i
        simpa [Finset.prod_const, Finset.card_fin] using h
      calc (∏ i : Fin k, a i) ^ (1 / (k : ℝ))
          ≤ (M ^ k) ^ (1 / (k : ℝ)) :=
            rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ ha i) hprod (one_div_nonneg.mpr hk_pos.le)
        _ = M := by rw [← rpow_natCast, ← rpow_mul hM_nonneg, mul_one_div_cancel hk_ne, rpow_one]
    · rw [powerMean_coe_ne_zero hp hk a]
      split_ifs with hneg
      · exact hM_nonneg
      · rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
        · have ha_pos : ∀ i, 0 < a i := fun i ↦ lt_of_not_ge fun hi ↦ hneg ⟨hp_neg, i, hi⟩
          have hM_pos : 0 < M := lt_of_lt_of_le (ha_pos ⟨0, hk⟩) (h_le_M ⟨0, hk⟩)
          have hM_le_sum : M ^ p ≤ (1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p := by
            have hle : ∀ i : Fin k, M ^ p ≤ a i ^ p := fun i ↦
              rpow_le_rpow_of_nonpos (ha_pos i) (h_le_M i) hp_neg.le
            calc M ^ p = (1 / (k : ℝ)) * ∑ _i : Fin k, M ^ p := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
                    one_div_mul_cancel hk_ne, one_mul]
              _ ≤ (1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) (by positivity)
          calc ((1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p) ^ (1 / p)
              ≤ (M ^ p) ^ (1 / p) :=
                rpow_le_rpow_of_nonpos (rpow_pos_of_pos hM_pos p) hM_le_sum
                  (one_div_nonpos.mpr hp_neg.le)
            _ = M := by rw [← rpow_mul hM_pos.le, mul_one_div_cancel hp, rpow_one]
        · have hsum_le : (1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p ≤ M ^ p := by
            have hle : ∀ i : Fin k, a i ^ p ≤ M ^ p := fun i ↦
              rpow_le_rpow (ha i) (h_le_M i) hp_pos.le
            calc (1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p
                ≤ (1 / (k : ℝ)) * ∑ _i : Fin k, M ^ p :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) (by positivity)
              _ = M ^ p := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
                    one_div_mul_cancel hk_ne, one_mul]
          calc ((1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p) ^ (1 / p)
              ≤ (M ^ p) ^ (1 / p) :=
                rpow_le_rpow (mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun i _ ↦ rpow_nonneg (ha i) p)) hsum_le
                  (one_div_nonneg.mpr hp_pos.le)
            _ = M := by rw [← rpow_mul hM_nonneg, mul_one_div_cancel hp, rpow_one]

/-- Every extended-order power mean of nonnegative entries is bounded above by their sum
`∑ i, a i`. -/
theorem powerMean_le_sum_of_nonneg (r : EReal) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    powerMean r hk a ≤ ∑ i : Fin k, a i := by
  refine (powerMean_le_top r hk ha).trans ?_
  rw [powerMean_top]
  exact Finset.sup'_le _ _ fun i _ ↦
    Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i)

/-- Positive homogeneity: `powerMean r hk (fun i ↦ c * a i) = c * powerMean r hk a` for `0 < c`
and `∀ i, 0 ≤ a i`. -/
theorem powerMean_smul (r : EReal) {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 < c) {a : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    powerMean r hk (fun i ↦ c * a i) = c * powerMean r hk a := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  cases r with
  | bot =>
    simp only [powerMean_bot]
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a
      rw [hi₀]
      exact Finset.inf'_le (fun i ↦ c * a i) (Finset.mem_univ i₀)
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le a (Finset.mem_univ i)) hc.le
  | top =>
    simp only [powerMean_top]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' a (Finset.mem_univ i)) hc.le
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a
      rw [hi₀]
      exact Finset.le_sup' (fun i ↦ c * a i) (Finset.mem_univ i₀)
  | coe p =>
    by_cases hp : p = 0
    · subst hp
      rw [EReal.coe_zero, powerMean_zero, powerMean_zero, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin,
        mul_rpow (pow_nonneg hc.le k) (Finset.prod_nonneg fun i _ ↦ ha i),
        ← rpow_natCast, ← rpow_mul hc.le, mul_one_div_cancel hk_ne, rpow_one]
    · rw [powerMean_coe_ne_zero hp hk, powerMean_coe_ne_zero hp hk]
      have hex : (∃ i, c * a i ≤ 0) ↔ (∃ i, a i ≤ 0) :=
        exists_congr fun i ↦
          ⟨fun h ↦ nonpos_of_mul_nonpos_right h hc, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hc.le h⟩
      simp only [hex]
      split_ifs
      · ring
      · have hsum : (1 / (k : ℝ)) * ∑ i : Fin k, (c * a i) ^ p =
            c ^ p * ((1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p) := by
          simp_rw [mul_rpow hc.le (ha _), ← Finset.mul_sum]
          ring
        rw [hsum, mul_rpow (rpow_nonneg hc.le p)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ rpow_nonneg (ha i) p)),
          ← rpow_mul hc.le, mul_one_div_cancel hp, rpow_one]

/-- Order-reversal inversion law: `powerMean (-r) hk (fun i ↦ (a i)⁻¹) = (powerMean r hk a)⁻¹`
for all `r : EReal` and positive `a : Fin k → ℝ`. -/
theorem powerMean_inv (r : EReal) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    powerMean (-r) hk (fun i ↦ (a i)⁻¹) = (powerMean r hk a)⁻¹ := by
  have ha_inv : ∀ i, 0 < (a i)⁻¹ := fun i ↦ inv_pos.mpr (ha i)
  cases r with
  | bot =>
    change powerMean ⊤ hk (fun i ↦ (a i)⁻¹) = (powerMean ⊥ hk a)⁻¹
    rw [powerMean_top, powerMean_bot]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun i _ ↦
        inv_anti₀ ((Finset.lt_inf'_iff _).mpr fun j _ ↦ ha j)
          (Finset.inf'_le a (Finset.mem_univ i))
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a
      rw [hi₀]
      exact Finset.le_sup' (fun i ↦ (a i)⁻¹) (Finset.mem_univ i₀)
  | top =>
    change powerMean ⊥ hk (fun i ↦ (a i)⁻¹) = (powerMean ⊤ hk a)⁻¹
    rw [powerMean_bot, powerMean_top]
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a
      rw [hi₀]
      exact Finset.inf'_le (fun i ↦ (a i)⁻¹) (Finset.mem_univ i₀)
    · exact Finset.le_inf' _ _ fun i _ ↦
        inv_anti₀ (ha i) (Finset.le_sup' a (Finset.mem_univ i))
  | coe p =>
    change powerMean ((-p : ℝ) : EReal) hk (fun i ↦ (a i)⁻¹) = (powerMean (p : EReal) hk a)⁻¹
    by_cases hp : p = 0
    · subst hp
      simp only [neg_zero, EReal.coe_zero, powerMean_zero]
      rw [Finset.prod_inv_distrib, inv_rpow (Finset.prod_pos fun i _ ↦ ha i).le]
    · rw [powerMean_coe_of_pos (neg_ne_zero.mpr hp) hk ha_inv,
        powerMean_coe_of_pos hp hk ha]
      have hsum : (1 / (k : ℝ)) * ∑ i : Fin k, ((a i)⁻¹) ^ (-p) =
          ((1 / (k : ℝ)) * ∑ i : Fin k, (a i) ^ p) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inv_rpow (ha i).le, rpow_neg (ha i).le, inv_inv]
      have hsum_pos : 0 < (1 / (k : ℝ)) * ∑ i : Fin k, (a i) ^ p :=
        mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hk))
          (Finset.sum_pos (fun i _ ↦ rpow_pos_of_pos (ha i) p) ⟨⟨0, hk⟩, Finset.mem_univ _⟩)
      have hexp_eq : (1 : ℝ) / -p = -(1 / p) := by ring
      rw [hsum, hexp_eq, rpow_neg hsum_pos.le]

/-- Logarithmic identity at `r = 0`: `log (powerMean 0 hk a) = (1 / k) * ∑ i, log (a i)`. -/
theorem log_powerMean_zero {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    Real.log (powerMean 0 hk a) = (1 / (k : ℝ)) * ∑ i : Fin k, Real.log (a i) := by
  rw [powerMean_zero, Real.log_rpow (Finset.prod_pos fun i _ ↦ ha i),
    Real.log_prod fun i _ ↦ (ha i).ne']

/-- Logarithmic identity at nonzero real `p`:
`log (powerMean (p : EReal) hk a) = (1 / p) * log ((1 / k) * ∑ i, a i ^ p)`. -/
theorem log_powerMean_coe {p : ℝ} (hp : p ≠ 0) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) :
    Real.log (powerMean (p : EReal) hk a) =
      (1 / p) * Real.log ((1 / (k : ℝ)) * ∑ i : Fin k, (a i) ^ p) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum_pos : 0 < (1 / (k : ℝ)) * ∑ i : Fin k, (a i) ^ p :=
    mul_pos (one_div_pos.mpr hk_pos)
      (Finset.sum_pos (fun i _ ↦ rpow_pos_of_pos (ha i) p) ⟨⟨0, hk⟩, Finset.mem_univ _⟩)
  rw [powerMean_coe_of_pos hp hk ha, Real.log_rpow hsum_pos]

/-- Log-sum-exp identity at nonzero real `p`:
`log (powerMean (p : EReal) hk a) = (1 / p) * (log (∑ i, exp (p * log (a i))) - log k)`. -/
theorem log_powerMean_coe_eq_logsumexp {p : ℝ} (hp : p ≠ 0) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) :
    Real.log (powerMean (p : EReal) hk a) =
      (1 / p) * (Real.log (∑ i : Fin k, Real.exp (p * Real.log (a i))) - Real.log k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hexp : ∑ i : Fin k, (a i) ^ p = ∑ i : Fin k, Real.exp (p * Real.log (a i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [rpow_def_of_pos (ha i), mul_comm]
  have hsum_pos : 0 < ∑ i : Fin k, Real.exp (p * Real.log (a i)) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hdiv : (1 / (k : ℝ)) * ∑ i : Fin k, Real.exp (p * Real.log (a i)) =
      (∑ i : Fin k, Real.exp (p * Real.log (a i))) / k := by ring
  rw [log_powerMean_coe hp hk ha, hexp, hdiv, Real.log_div hsum_pos.ne' hk_pos.ne']

/-! ### 2. Continuity at `0` and convergence to `±∞` -/

/-- Continuity at `r = 0`: `powerMean (p : EReal) hk a → powerMean 0 hk a` as `p → 0`. -/
theorem tendsto_powerMean_zero {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    Tendsto (fun p : ℝ ↦ powerMean (p : EReal) hk a) (𝓝 0) (𝓝 (powerMean 0 hk a)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let f : ℝ → ℝ := fun p ↦ (1 / (k : ℝ)) * ∑ i : Fin k, Real.exp (p * Real.log (a i))
  have hf_pos : ∀ p, 0 < f p := fun p ↦
    mul_pos (one_div_pos.mpr hk_pos)
      (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩)
  have hf_zero : f 0 = 1 := by
    simp [f, hk_ne]
  have hf_deriv : HasDerivAt f ((1 / (k : ℝ)) * ∑ i : Fin k, Real.log (a i)) 0 := by
    have hterm : ∀ i : Fin k,
        HasDerivAt (fun p : ℝ ↦ Real.exp (p * Real.log (a i))) (Real.log (a i)) 0 := by
      intro i
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log (a i))).exp
    simpa [f] using (HasDerivAt.sum fun i _ ↦ hterm i).const_mul (1 / (k : ℝ))
  have hlog_deriv :
      HasDerivAt (fun p ↦ Real.log (f p)) ((1 / (k : ℝ)) * ∑ i : Fin k, Real.log (a i)) 0 := by
    simpa [hf_zero] using hf_deriv.log (hf_pos 0).ne'
  have hslope := hlog_deriv.tendsto_slope_zero
  have hexp_tendsto :
      Tendsto (fun p : ℝ ↦ Real.exp (p⁻¹ * (Real.log (f p) - Real.log (f 0))))
        (𝓝[≠] 0) (𝓝 (Real.exp ((1 / (k : ℝ)) * ∑ i : Fin k, Real.log (a i)))) := by
    convert Real.continuous_exp.continuousAt.tendsto.comp hslope using 2
    simp
  have hlim_eq :
      Real.exp ((1 / (k : ℝ)) * ∑ i : Fin k, Real.log (a i)) = powerMean 0 hk a := by
    rw [← log_powerMean_zero hk ha, Real.exp_log (powerMean_pos 0 hk ha)]
  rw [hlim_eq] at hexp_tendsto
  rw [Metric.tendsto_nhdsWithin_nhds] at hexp_tendsto
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hexp_tendsto ε hε
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    simpa using hε
  · have h1 : Real.exp (p⁻¹ * (Real.log (f p) - Real.log (f 0))) =
        powerMean (p : EReal) hk a := by
      have hfp : f p = (1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p := by
        simp only [f]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [rpow_def_of_pos (ha i), mul_comm]
      rw [hf_zero, Real.log_one, sub_zero, ← one_div, hfp, ← log_powerMean_coe hp0 hk ha,
        Real.exp_log (powerMean_pos (p : EReal) hk ha)]
    rw [← h1]
    exact hball hp0 hp

/-- Limit as `r → +∞`: `powerMean (p : EReal) hk a → powerMean ⊤ hk a` as `p → +∞`. -/
theorem tendsto_powerMean_top {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    Tendsto (fun p : ℝ ↦ powerMean (p : EReal) hk a) atTop (𝓝 (powerMean ⊤ hk a)) := by
  set M := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a
  have hi₀' : M = a i₀ := hi₀
  have hM_pos : 0 < M := hi₀' ▸ ha i₀
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlow_tendsto :
      Tendsto (fun p : ℝ ↦ (1 / (k : ℝ)) ^ (1 / p) * M) atTop (𝓝 M) := by
    have h1 : Tendsto (fun p : ℝ ↦ (1 / (k : ℝ)) ^ (1 / p)) atTop (𝓝 ((1 / (k : ℝ)) ^ (0 : ℝ))) :=
      (continuousAt_const_rpow (one_div_pos.mpr hk_pos).ne').tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using h1.mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    rw [powerMean_coe_of_pos hp.ne' hk ha]
    have hterm : M ^ p ≤ ∑ i : Fin k, a i ^ p := by
      rw [hi₀']
      exact Finset.single_le_sum (fun i _ ↦ rpow_nonneg (ha i).le p) (Finset.mem_univ i₀)
    calc (1 / (k : ℝ)) ^ (1 / p) * M
        = (1 / (k : ℝ)) ^ (1 / p) * (M ^ p) ^ (1 / p) := by
            rw [← rpow_mul hM_pos.le, mul_one_div_cancel hp.ne', rpow_one]
      _ = ((1 / (k : ℝ)) * M ^ p) ^ (1 / p) :=
            (mul_rpow (by positivity) (rpow_nonneg hM_pos.le p)).symm
      _ ≤ ((1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p) ^ (1 / p) :=
            rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hterm (by positivity)) (one_div_nonneg.mpr hp.le)
  · filter_upwards with p
    exact powerMean_le_top (p : EReal) hk fun i ↦ (ha i).le

/-- Limit as `r → -∞`: `powerMean (p : EReal) hk a → powerMean ⊥ hk a` as `p → -∞`. -/
theorem tendsto_powerMean_bot {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    Tendsto (fun p : ℝ ↦ powerMean (p : EReal) hk a) atBot (𝓝 (powerMean ⊥ hk a)) := by
  have ha_inv : ∀ i, 0 < (a i)⁻¹ := fun i ↦ inv_pos.mpr (ha i)
  have htop := (tendsto_powerMean_top hk ha_inv).comp tendsto_neg_atBot_atTop
  have hpos_top : 0 < powerMean ⊤ hk (fun i ↦ (a i)⁻¹) := powerMean_pos ⊤ hk ha_inv
  have hinv_tendsto := htop.inv₀ hpos_top.ne'
  have hbot : (powerMean ⊤ hk (fun i ↦ (a i)⁻¹))⁻¹ = powerMean ⊥ hk a := by
    have h1 : powerMean ⊤ hk (fun i ↦ (a i)⁻¹) = (powerMean ⊥ hk a)⁻¹ :=
      powerMean_inv ⊥ hk ha
    rw [h1, inv_inv]
  rw [hbot] at hinv_tendsto
  refine hinv_tendsto.congr fun p ↦ ?_
  simp only [Function.comp_apply]
  rw [EReal.coe_neg p, powerMean_inv (p : EReal) hk ha, inv_inv]

/-! ### 3. Hardy–Littlewood–Pólya extended power mean inequality -/

private noncomputable def uniformFinMeasure (k : ℕ) : Measure (Fin k) :=
  ((k : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_uniformFinMeasure {k : ℕ} (hk : 0 < k) :
    IsProbabilityMeasure (uniformFinMeasure k) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)

private lemma integral_uniformFinMeasure {k : ℕ} (f : Fin k → ℝ) :
    ∫ i, f i ∂(uniformFinMeasure k) = (1 / (k : ℝ)) * ∑ i : Fin k, f i := by
  rw [uniformFinMeasure, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, one_div]

private lemma ae_eq_const_uniformFinMeasure_iff {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    (∃ c : ℝ, a =ᵐ[uniformFinMeasure k] Function.const (Fin k) c) ↔ ∀ i j, a i = a j := by
  constructor
  · rintro ⟨c, hc⟩ i j
    have hi_meas : uniformFinMeasure k {i} ≠ 0 := by
      rw [uniformFinMeasure, smul_apply, smul_eq_mul,
        Measure.count_singleton' (MeasurableSet.singleton i), mul_one]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)
    have hj_meas : uniformFinMeasure k {j} ≠ 0 := by
      rw [uniformFinMeasure, smul_apply, smul_eq_mul,
        Measure.count_singleton' (MeasurableSet.singleton j), mul_one]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)
    have hai : a i = c := by
      by_contra hne
      have hsub : ({i} : Set (Fin k)) ⊆ {x | a x ≠ Function.const (Fin k) c x} := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hne
      exact hi_meas (measure_mono_null hsub (ae_iff.mp hc))
    have haj : a j = c := by
      by_contra hne
      have hsub : ({j} : Set (Fin k)) ⊆ {x | a x ≠ Function.const (Fin k) c x} := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hne
      exact hj_meas (measure_mono_null hsub (ae_iff.mp hc))
    exact hai.trans haj.symm
  · intro hconst
    refine ⟨a ⟨0, hk⟩, Eventually.of_forall fun i ↦ hconst i ⟨0, hk⟩⟩

private lemma powerMean_coe_le_and_eq_iff_of_pos {q p : ℝ} (hq : 0 < q) (hqp : q < p)
    {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    powerMean (q : EReal) hk a ≤ powerMean (p : EReal) hk a ∧
      (powerMean (q : EReal) hk a = powerMean (p : EReal) hk a ↔ ∀ i j, a i = a j) := by
  let ρ := uniformFinMeasure k
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_uniformFinMeasure hk
  have hp : 0 < p := hq.trans hqp
  rw [powerMean_coe_of_pos hq.ne' hk ha, powerMean_coe_of_pos hp.ne' hk ha]
  simp_rw [← integral_uniformFinMeasure]
  have hX : ∀ᵐ i ∂ρ, 0 ≤ a i := Eventually.of_forall fun i ↦ (ha i).le
  have hXq : Integrable (fun i ↦ a i ^ q) ρ := Integrable.of_finite
  have hXp : Integrable (fun i ↦ a i ^ p) ρ := Integrable.of_finite
  refine ⟨PaperLib.MeasureTheory.integral_rpow_le_rpow_of_le hq hqp.le hX hXq hXp, ?_⟩
  rw [PaperLib.MeasureTheory.integral_rpow_eq_rpow_iff hq hqp hX hXq hXp]
  exact ae_eq_const_uniformFinMeasure_iff hk a

private lemma powerMean_zero_le_and_eq_iff_of_pos {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 0 < k)
    {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    powerMean 0 hk a ≤ powerMean (p : EReal) hk a ∧
      (powerMean 0 hk a = powerMean (p : EReal) hk a ↔ ∀ i j, a i = a j) := by
  let ρ := uniformFinMeasure k
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_uniformFinMeasure hk
  let δ : Fin k → ℝ := fun i ↦ a i ^ p
  have hmem : ∀ᵐ i ∂ρ, δ i ∈ Set.Ioi (0 : ℝ) :=
    Eventually.of_forall fun i ↦ rpow_pos_of_pos (ha i) p
  have hδ : Integrable δ ρ := Integrable.of_finite
  have hlogδ : Integrable (fun i ↦ Real.log (δ i)) ρ := Integrable.of_finite
  have hjen_le : ∫ i, Real.log (δ i) ∂ρ ≤ Real.log (∫ i, δ i ∂ρ) :=
    PaperLib.ConcaveOn.le_map_integral_real strictConcaveOn_log_Ioi.concaveOn hmem hδ hlogδ
  have hjen_eq : ∫ i, Real.log (δ i) ∂ρ = Real.log (∫ i, δ i ∂ρ) ↔
      δ =ᵐ[ρ] Function.const (Fin k) (∫ i, δ i ∂ρ) :=
    PaperLib.StrictConcaveOn.map_integral_eq_iff_real strictConcaveOn_log_Ioi hmem hδ hlogδ
  have hint_log : ∫ i, Real.log (δ i) ∂ρ = p * Real.log (powerMean 0 hk a) := by
    rw [integral_uniformFinMeasure, log_powerMean_zero hk ha]
    have hlog_pow : ∀ i : Fin k, Real.log (δ i) = p * Real.log (a i) := fun i ↦
      Real.log_rpow (ha i) p
    simp_rw [hlog_pow, ← Finset.mul_sum]
    ring
  have hint_val : ∫ i, δ i ∂ρ = (1 / (k : ℝ)) * ∑ i : Fin k, a i ^ p :=
    integral_uniformFinMeasure δ
  have hlog_p : Real.log (powerMean (p : EReal) hk a) = (1 / p) * Real.log (∫ i, δ i ∂ρ) := by
    rw [log_powerMean_coe hp.ne' hk ha, hint_val]
  have hlog_le : Real.log (powerMean 0 hk a) ≤ Real.log (powerMean (p : EReal) hk a) := by
    rw [hint_log] at hjen_le
    rw [hlog_p]
    have hmul := mul_le_mul_of_nonneg_left hjen_le (one_div_nonneg.mpr hp.le)
    rwa [← mul_assoc, one_div_mul_cancel hp.ne', one_mul] at hmul
  have hm0_pos : 0 < powerMean 0 hk a := powerMean_pos 0 hk ha
  have hmp_pos : 0 < powerMean (p : EReal) hk a := powerMean_pos (p : EReal) hk ha
  refine ⟨(Real.log_le_log_iff hm0_pos hmp_pos).mp hlog_le, ?_⟩
  rw [← Real.log_injOn_pos.eq_iff hm0_pos hmp_pos, hlog_p]
  have hlog_iff : Real.log (powerMean 0 hk a) = (1 / p) * Real.log (∫ i, δ i ∂ρ) ↔
      ∫ i, Real.log (δ i) ∂ρ = Real.log (∫ i, δ i ∂ρ) := by
    rw [hint_log]
    constructor
    · intro h
      have h' := congrArg (fun t : ℝ ↦ p * t) h
      rwa [← mul_assoc, mul_one_div_cancel hp.ne', one_mul] at h'
    · intro h
      have h' := congrArg (fun t : ℝ ↦ (1 / p) * t) h
      rwa [← mul_assoc, one_div_mul_cancel hp.ne', one_mul] at h'
  rw [hlog_iff, hjen_eq]
  constructor
  · intro hconst
    have hex : ∃ c : ℝ, δ =ᵐ[ρ] Function.const (Fin k) c := ⟨∫ i, δ i ∂ρ, hconst⟩
    have hδ_const := (ae_eq_const_uniformFinMeasure_iff hk δ).mp hex
    intro i j
    have hij : a i ^ p = a j ^ p := hδ_const i j
    exact (Real.rpow_left_inj (ha i).le (ha j).le hp.ne').mp hij
  · intro hconst
    have hδ_const : ∀ i j, δ i = δ j := fun i j ↦ by simp [δ, hconst i j]
    obtain ⟨c, hc⟩ := (ae_eq_const_uniformFinMeasure_iff hk δ).mpr hδ_const
    have hint_c : ∫ i, δ i ∂ρ = c := by
      rw [integral_congr_ae hc]
      change ∫ _, c ∂ρ = c
      simp
    rwa [hint_c]

private lemma powerMean_coe_le_and_eq_iff_real {q p : ℝ} (hqp : q < p) {k : ℕ} (hk : 0 < k)
    {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    powerMean (q : EReal) hk a ≤ powerMean (p : EReal) hk a ∧
      (powerMean (q : EReal) hk a = powerMean (p : EReal) hk a ↔ ∀ i j, a i = a j) := by
  have ha_inv : ∀ i, 0 < (a i)⁻¹ := fun i ↦ inv_pos.mpr (ha i)
  have h0_inv : powerMean (0 : EReal) hk a =
      (powerMean (0 : EReal) hk (fun i ↦ (a i)⁻¹))⁻¹ := by
    have h := powerMean_inv 0 hk ha
    rw [neg_zero] at h
    rw [h, inv_inv]
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have hq_inv : powerMean (q : EReal) hk a =
        (powerMean ((-q : ℝ) : EReal) hk (fun i ↦ (a i)⁻¹))⁻¹ := by
      rw [EReal.coe_neg q, powerMean_inv (q : EReal) hk ha, inv_inv]
    rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
    · obtain ⟨hle, heq⟩ := powerMean_coe_le_and_eq_iff_of_pos (neg_pos.mpr hp_neg)
        (neg_lt_neg hqp) hk ha_inv
      have hp_inv : powerMean (p : EReal) hk a =
          (powerMean ((-p : ℝ) : EReal) hk (fun i ↦ (a i)⁻¹))⁻¹ := by
        rw [EReal.coe_neg p, powerMean_inv (p : EReal) hk ha, inv_inv]
      rw [hq_inv, hp_inv]
      have hpos_p : 0 < powerMean ((-p : ℝ) : EReal) hk (fun i ↦ (a i)⁻¹) :=
        powerMean_pos _ hk ha_inv
      refine ⟨inv_anti₀ hpos_p hle, ?_⟩
      rw [inv_inj, eq_comm, heq]
      exact forall₂_congr fun _ _ ↦ inv_inj
    · obtain ⟨hle, heq⟩ := powerMean_zero_le_and_eq_iff_of_pos (neg_pos.mpr hq_neg) hk ha_inv
      rw [EReal.coe_zero, hq_inv, h0_inv]
      refine ⟨inv_anti₀ (powerMean_pos _ hk ha_inv) hle, ?_⟩
      rw [inv_inj, eq_comm, heq]
      exact forall₂_congr fun _ _ ↦ inv_inj
    · obtain ⟨hle1, heq1⟩ := powerMean_zero_le_and_eq_iff_of_pos (neg_pos.mpr hq_neg) hk ha_inv
      obtain ⟨hle2, heq2⟩ := powerMean_zero_le_and_eq_iff_of_pos hp_pos hk ha
      have hle_q0 : powerMean (q : EReal) hk a ≤ powerMean 0 hk a := by
        rw [hq_inv, h0_inv]
        exact inv_anti₀ (powerMean_pos _ hk ha_inv) hle1
      refine ⟨hle_q0.trans hle2, ?_⟩
      constructor
      · intro heq_qp
        have heq_0p : powerMean 0 hk a = powerMean (p : EReal) hk a :=
          le_antisymm hle2 (heq_qp ▸ hle_q0)
        exact heq2.mp heq_0p
      · intro hconst
        have h1 : powerMean (0 : EReal) hk (fun i ↦ (a i)⁻¹) =
            powerMean ((-q : ℝ) : EReal) hk (fun i ↦ (a i)⁻¹) :=
          heq1.mpr fun i j ↦ congrArg Inv.inv (hconst i j)
        have hq0 : powerMean (q : EReal) hk a = powerMean 0 hk a := by
          rw [hq_inv, h0_inv, h1]
        exact hq0.trans (heq2.mpr hconst)
  · rw [EReal.coe_zero]
    exact powerMean_zero_le_and_eq_iff_of_pos hqp hk ha
  · exact powerMean_coe_le_and_eq_iff_of_pos hq_pos hqp hk ha

/-- **Hardy–Littlewood–Pólya Extended Power Mean Inequality (weak form)** for positive inputs:
for all extended real orders `r ≤ s` in `EReal`, `powerMean r hk a ≤ powerMean s hk a`. -/
theorem powerMean_le_powerMean {r s : EReal} (hrs : r ≤ s) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) :
    powerMean r hk a ≤ powerMean s hk a := by
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ (ha i).le
  cases r with
  | bot => exact bot_le_powerMean s hk ha_nn
  | top =>
    rw [top_le_iff] at hrs
    subst hrs
    exact le_rfl
  | coe q =>
    cases s with
    | bot =>
      rw [le_bot_iff] at hrs
      exact absurd hrs (EReal.coe_ne_bot q)
    | top => exact powerMean_le_top (q : EReal) hk ha_nn
    | coe p =>
      rw [EReal.coe_le_coe_iff] at hrs
      rcases eq_or_lt_of_le hrs with rfl | hqp
      · exact le_rfl
      · exact (powerMean_coe_le_and_eq_iff_real hqp hk ha).1

/-- **Hardy–Littlewood–Pólya Extended Power Mean Inequality (equality characterization)** for
positive inputs: for any strict inequality `r < s` in `EReal`, `powerMean r hk a = powerMean s hk a`
if and only if all coordinates `a i` are equal. -/
theorem powerMean_eq_iff {r s : EReal} (hrs : r < s) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) :
    powerMean r hk a = powerMean s hk a ↔ ∀ i j, a i = a j := by
  constructor
  · intro heq
    by_contra hne
    push Not at hne
    have hlt : powerMean r hk a < powerMean s hk a := by
      cases r with
      | bot =>
        cases s with
        | bot => exact absurd hrs (lt_irrefl _)
        | top =>
          have h01 := (powerMean_coe_le_and_eq_iff_real zero_lt_one hk ha).1
          have hne01 : powerMean (0 : EReal) hk a ≠ powerMean (1 : EReal) hk a := by
            intro h
            exact hne.elim fun i ⟨j, hij⟩ ↦
              hij ((powerMean_coe_le_and_eq_iff_real zero_lt_one hk ha).2.mp h i j)
          exact (bot_le_powerMean (0 : EReal) hk fun i ↦ (ha i).le).trans_lt
            ((lt_of_le_of_ne h01 hne01).trans_le
              (powerMean_le_top (1 : EReal) hk fun i ↦ (ha i).le))
        | coe p =>
          have hp1 : p - 1 < p := sub_one_lt p
          have hle := (powerMean_coe_le_and_eq_iff_real hp1 hk ha).1
          have hne_p : powerMean ((p - 1 : ℝ) : EReal) hk a ≠ powerMean (p : EReal) hk a := by
            intro h
            exact hne.elim fun i ⟨j, hij⟩ ↦
              hij ((powerMean_coe_le_and_eq_iff_real hp1 hk ha).2.mp h i j)
          exact (bot_le_powerMean ((p - 1 : ℝ) : EReal) hk fun i ↦ (ha i).le).trans_lt
            (lt_of_le_of_ne hle hne_p)
      | top => exact absurd hrs not_top_lt
      | coe q =>
        cases s with
        | bot => exact absurd hrs not_lt_bot
        | top =>
          have hq1 : q < q + 1 := lt_add_one q
          have hle := (powerMean_coe_le_and_eq_iff_real hq1 hk ha).1
          have hne_q : powerMean (q : EReal) hk a ≠ powerMean ((q + 1 : ℝ) : EReal) hk a := by
            intro h
            exact hne.elim fun i ⟨j, hij⟩ ↦
              hij ((powerMean_coe_le_and_eq_iff_real hq1 hk ha).2.mp h i j)
          exact (lt_of_le_of_ne hle hne_q).trans_le
            (powerMean_le_top ((q + 1 : ℝ) : EReal) hk fun i ↦ (ha i).le)
        | coe p =>
          rw [EReal.coe_lt_coe_iff] at hrs
          have hle := (powerMean_coe_le_and_eq_iff_real hrs hk ha).1
          have hne_qp : powerMean (q : EReal) hk a ≠ powerMean (p : EReal) hk a := by
            intro h
            exact hne.elim fun i ⟨j, hij⟩ ↦
              hij ((powerMean_coe_le_and_eq_iff_real hrs hk ha).2.mp h i j)
          exact lt_of_le_of_ne hle hne_qp
    exact hlt.ne heq
  · intro hconst
    have ha_eq : a = fun _ ↦ a ⟨0, hk⟩ := funext fun i ↦ hconst i ⟨0, hk⟩
    rw [ha_eq, powerMean_const r hk (ha ⟨0, hk⟩).le, powerMean_const s hk (ha ⟨0, hk⟩).le]

/-- Strict power mean inequality on positive inputs: if `r < s` in `EReal` and `a i ≠ a j` for
some indices `i, j`, then `powerMean r hk a < powerMean s hk a`. -/
theorem powerMean_lt_of_ne {r s : EReal} (hrs : r < s) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hne : ∃ i j, a i ≠ a j) :
    powerMean r hk a < powerMean s hk a := by
  refine lt_of_le_of_ne (powerMean_le_powerMean hrs.le hk ha) ?_
  intro heq
  rcases hne with ⟨i, j, hij⟩
  exact hij ((powerMean_eq_iff hrs hk ha).mp heq i j)

/-- **Hardy–Littlewood–Pólya Extended Power Mean Inequality** for nonnegative inputs: for all
`r ≤ s` in `EReal` and `∀ i, 0 ≤ a i`, `powerMean r hk a ≤ powerMean s hk a`. -/
theorem powerMean_le_powerMean_of_nonneg {r s : EReal} (hrs : r ≤ s) {k : ℕ} (hk : 0 < k)
    {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) :
    powerMean r hk a ≤ powerMean s hk a := by
  by_cases hpos : ∀ i, 0 < a i
  · exact powerMean_le_powerMean hrs hk hpos
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    have ha0 : a i₀ = 0 := le_antisymm hi₀ (ha i₀)
    have hzero_le : ∀ t : EReal, t ≤ 0 → powerMean t hk a = 0 := by
      intro t ht
      cases t with
      | bot =>
        rw [powerMean_bot]
        exact le_antisymm (ha0 ▸ Finset.inf'_le a (Finset.mem_univ i₀))
          (Finset.le_inf' _ _ fun i _ ↦ ha i)
      | top => exact absurd ht (not_le_of_gt (EReal.coe_lt_top 0))
      | coe p =>
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at ht
        rcases eq_or_lt_of_le ht with rfl | hp_neg
        · rw [EReal.coe_zero, powerMean_zero]
          have hprod0 : ∏ i : Fin k, a i = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) ha0
          rw [hprod0, zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))]
        · rw [powerMean_coe_ne_zero hp_neg.ne hk a]
          split_ifs with h
          · rfl
          · exact absurd ⟨hp_neg, i₀, hi₀⟩ h
    rcases le_or_gt r 0 with hr0 | hr0
    · rw [hzero_le r hr0]
      exact powerMean_nonneg s hk ha
    · cases r with
      | bot => exact absurd hr0 not_lt_bot
      | top =>
        rw [top_le_iff.mp hrs]
      | coe q =>
        cases s with
        | bot => exact absurd (hr0.trans_le hrs) not_lt_bot
        | top => exact powerMean_le_top (q : EReal) hk ha
        | coe p =>
          rw [EReal.coe_le_coe_iff] at hrs
          rcases eq_or_lt_of_le hrs with rfl | hqp
          · exact le_rfl
          · rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hr0
            have hp : 0 < p := hr0.trans hqp
            rw [powerMean_coe_of_pos_order hr0 hk a, powerMean_coe_of_pos_order hp hk a]
            let ρ := uniformFinMeasure k
            have : IsProbabilityMeasure ρ := isProbabilityMeasure_uniformFinMeasure hk
            simp_rw [← integral_uniformFinMeasure]
            exact PaperLib.MeasureTheory.integral_rpow_le_rpow_of_le hr0 hqp.le
              (Eventually.of_forall ha) Integrable.of_finite Integrable.of_finite

/-! ### 4. Concrete witnesses -/

/-- Concrete strict monotonicity chain on `(1, 2, 4)` across `⊥ < -1 < 0 < 1 < 2 < ⊤`. -/
private theorem powerMean_strict_chain_witness :
    let a : Fin 3 → ℝ := ![1, 2, 4]
    powerMean ⊥ (by decide) a < powerMean (-1 : EReal) (by decide) a ∧
      powerMean (-1 : EReal) (by decide) a < powerMean 0 (by decide) a ∧
      powerMean 0 (by decide) a < powerMean 1 (by decide) a ∧
      powerMean 1 (by decide) a < powerMean 2 (by decide) a ∧
      powerMean 2 (by decide) a < powerMean ⊤ (by decide) a := by
  intro a
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hne : ∃ i j, a i ≠ a j := ⟨0, 1, by norm_num [a]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact powerMean_lt_of_ne (EReal.bot_lt_coe (-1)) (by decide) ha hne
  · exact powerMean_lt_of_ne (EReal.coe_lt_coe (by norm_num)) (by decide) ha hne
  · exact powerMean_lt_of_ne (EReal.coe_lt_coe (by norm_num)) (by decide) ha hne
  · exact powerMean_lt_of_ne (EReal.coe_lt_coe (by norm_num)) (by decide) ha hne
  · exact powerMean_lt_of_ne (EReal.coe_lt_top 2) (by decide) ha hne

/-- Positivity-sharpness witness for `PaperLib.Real.powerMean_eq_iff`: on `(0, 1)`, the strict
equality characterization fails for negative orders because `powerMean ⊥ = 0` equals
`powerMean (-1 : EReal)` despite `0 ≠ 1`. -/
private theorem powerMean_neg_zero_sharpness_witness :
    let a : Fin 2 → ℝ := ![0, 1]
    a 0 ≠ a 1 ∧ powerMean ⊥ (by decide) a = powerMean (-1 : EReal) (by decide) a := by
  intro a
  refine ⟨by norm_num [a], ?_⟩
  have hbot : powerMean ⊥ (by decide) a = 0 := by
    rw [powerMean_bot]
    exact le_antisymm (by simpa [a] using Finset.inf'_le a (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [a])
  have hm1 : powerMean (-1 : EReal) (by decide) a = 0 := by
    have hm1_coe : (-1 : EReal) = ((-1 : ℝ) : EReal) := rfl
    rw [hm1_coe, powerMean_coe_ne_zero (by norm_num) (by decide) a]
    split_ifs with h
    · rfl
    · exact absurd ⟨by norm_num, 0, by norm_num [a]⟩ h
  rw [hbot, hm1]

end PaperLib.Real
