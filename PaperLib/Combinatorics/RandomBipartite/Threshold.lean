module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cuckoo Hashing and Random Hypergraph Orientation Thresholds

Defines and analyzes the critical density threshold `c*_k` for `k`-ary cuckoo hashing and random
`k`-uniform hypergraph / random bipartite graph orientability (`k ≥ 3`), governed by the unique
positive root `ξ*_k ∈ (k - 1, k)` of

  `f_k(ξ) = k (1 - e^{-ξ} - ξ e^{-ξ}) - ξ (1 - e^{-ξ}) = 0`

and given by

  `c*_k = ξ*_k / (k (1 - e^{-ξ*_k})^{k - 1}) = (1 - e^{-ξ*_k} - ξ*_k e^{-ξ*_k}) / (1 - e^{-ξ*_k})^k`
  for `k ≥ 3`.

We establish unimodality of `f_k` on `[0, ∞)`, existence and uniqueness of `ξ*_k`, the sharp
bracket `k - 1 < ξ*_k < k`, positivity and the sub-unit bound `0 < c*_k < 1` for all `k ≥ 3`,
the algebraic reformulation eliminating exponentials at `ξ*_k`, and the explicit numerical
bracket `9 / 10 < c*_3 < 93 / 100` for `k = 3` (via `21 / 10 < ξ*_3 < 22 / 10`, where
`c*_3 ≈ 0.917935`). All results are proved under standard Lean axioms.

## Main declarations

- `SimpleGraph.cuckooThresholdAux`, `cuckooThresholdAux_def`, `cuckooThresholdAux_zero`,
  `cuckooThresholdAux_eq_exp_mul`, `continuous_cuckooThresholdAux`,
  `differentiable_cuckooThresholdAux`, `hasDerivAt_cuckooThresholdAux`: auxiliary root function
  `f_k`, algebraic factorizations, regularity, and derivative formula.
- `SimpleGraph.cuckooThresholdAux_neg_self`, `existsUnique_cuckooRoot`,
  `cuckooThresholdAux_pos_of_le_sub_one`: unimodality analysis and unique positive root existence
  for `k ≥ 3`.
- `SimpleGraph.cuckooRoot`, `cuckooRoot_eq_of_three_le`, `cuckooRoot_eq_zero_of_lt_three`,
  `cuckooRoot_pos`, `cuckooRoot_gt_sub_one`, `cuckooRoot_lt`, `cuckooThresholdAux_cuckooRoot`,
  `cuckooRoot_unique`, `cuckooThresholdAux_pos_of_lt_cuckooRoot`,
  `cuckooThresholdAux_neg_of_cuckooRoot_lt`, `cuckooThresholdAux_pos_iff`,
  `cuckooThresholdAux_neg_iff`, `cuckooThresholdAux_nonneg_iff`: critical root `ξ*_k` and complete
  sign characterization of `f_k` on `(0, ∞)`.
- `SimpleGraph.cuckooThreshold`, `cuckooThreshold_eq_of_three_le`,
  `cuckooThreshold_eq_zero_of_lt_three`, `cuckooThreshold_pos`, `cuckooThreshold_alt_eq`,
  `cuckooThreshold_eq_alg`, `cuckooThreshold_lt_one`: critical threshold `c*_k`, equivalent
  ratios, and `0 < c*_k < 1`.
- `SimpleGraph.twenty_one_tenths_lt_cuckooRoot_three`,
  `cuckooRoot_three_lt_twenty_two_tenths`, `cuckooThreshold_three_eq`,
  `nine_tenths_lt_cuckooThreshold_three`, `cuckooThreshold_three_lt`: explicit numerical bounds
  `21 / 10 < ξ*_3 < 22 / 10` and `9 / 10 < c*_3 < 93 / 100` for `k = 3`.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set
open scoped Topology Nat

namespace SimpleGraph

/-! ### 1. Auxiliary root function and derivative -/

section AuxFunction

/-- Auxiliary function `f_k(ξ) = k (1 - e^{-ξ} - ξ e^{-ξ}) - ξ (1 - e^{-ξ})` whose unique positive
root `ξ*_k` determines the `k`-ary cuckoo hashing and random hypergraph orientation threshold. -/
noncomputable def cuckooThresholdAux (k : ℕ) (ξ : ℝ) : ℝ :=
  (k : ℝ) * (1 - Real.exp (-ξ) - ξ * Real.exp (-ξ)) - ξ * (1 - Real.exp (-ξ))

/-- Definitional unfolding of `cuckooThresholdAux k ξ`. -/
theorem cuckooThresholdAux_def (k : ℕ) (ξ : ℝ) :
    cuckooThresholdAux k ξ =
      (k : ℝ) * (1 - Real.exp (-ξ) - ξ * Real.exp (-ξ)) - ξ * (1 - Real.exp (-ξ)) :=
  rfl

/-- Evaluation of `cuckooThresholdAux k` at `ξ = 0`. -/
@[simp]
theorem cuckooThresholdAux_zero (k : ℕ) : cuckooThresholdAux k 0 = 0 := by
  simp [cuckooThresholdAux]

/-- Factored form `f_k(ξ) = e^{-ξ} ((k - ξ) e^ξ - (k + (k - 1) ξ))` of `cuckooThresholdAux`. -/
theorem cuckooThresholdAux_eq_exp_mul (k : ℕ) (ξ : ℝ) :
    cuckooThresholdAux k ξ =
      Real.exp (-ξ) * (((k : ℝ) - ξ) * Real.exp ξ - ((k : ℝ) + ((k : ℝ) - 1) * ξ)) := by
  have hexp : Real.exp (-ξ) * Real.exp ξ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [cuckooThresholdAux_def]
  calc
    (k : ℝ) * (1 - Real.exp (-ξ) - ξ * Real.exp (-ξ)) - ξ * (1 - Real.exp (-ξ))
        = ((k : ℝ) - ξ) * 1 - Real.exp (-ξ) * ((k : ℝ) + ((k : ℝ) - 1) * ξ) := by ring
    _ = ((k : ℝ) - ξ) * (Real.exp (-ξ) * Real.exp ξ) -
          Real.exp (-ξ) * ((k : ℝ) + ((k : ℝ) - 1) * ξ) := by rw [hexp]
    _ = Real.exp (-ξ) * (((k : ℝ) - ξ) * Real.exp ξ - ((k : ℝ) + ((k : ℝ) - 1) * ξ)) := by ring

/-- Continuity of `cuckooThresholdAux k` on `ℝ`. -/
theorem continuous_cuckooThresholdAux (k : ℕ) : Continuous (cuckooThresholdAux k) := by
  rw [show cuckooThresholdAux k = fun ξ ↦
    (k : ℝ) * (1 - Real.exp (-ξ) - ξ * Real.exp (-ξ)) - ξ * (1 - Real.exp (-ξ)) from rfl]
  fun_prop

/-- Differentiability of `cuckooThresholdAux k` on `ℝ`. -/
theorem differentiable_cuckooThresholdAux (k : ℕ) : Differentiable ℝ (cuckooThresholdAux k) := by
  rw [show cuckooThresholdAux k = fun ξ ↦
    (k : ℝ) * (1 - Real.exp (-ξ) - ξ * Real.exp (-ξ)) - ξ * (1 - Real.exp (-ξ)) from rfl]
  fun_prop

/-- Derivative formula `f_k'(ξ) = e^{-ξ} ((k - 1) ξ + 1 - e^ξ)` for `cuckooThresholdAux k`. -/
theorem hasDerivAt_cuckooThresholdAux (k : ℕ) (ξ : ℝ) :
    HasDerivAt (cuckooThresholdAux k)
      (Real.exp (-ξ) * (((k : ℝ) - 1) * ξ + 1 - Real.exp ξ)) ξ := by
  have h_id : HasDerivAt (fun x : ℝ ↦ x) 1 ξ := hasDerivAt_id ξ
  have h_exp_neg : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-ξ) * (-1)) ξ :=
    (h_id.neg).exp
  have h_one_sub : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (0 - Real.exp (-ξ) * (-1)) ξ :=
    (hasDerivAt_const ξ 1).sub h_exp_neg
  have h_term1 : HasDerivAt (fun x : ℝ ↦
      (k : ℝ) * (1 - Real.exp (-x) - x * Real.exp (-x)))
      ((k : ℝ) * ((0 - Real.exp (-ξ) * (-1)) -
        (1 * Real.exp (-ξ) + ξ * (Real.exp (-ξ) * (-1))))) ξ :=
    (h_one_sub.sub (h_id.mul h_exp_neg)).const_mul (k : ℝ)
  have h_term2 : HasDerivAt (fun x : ℝ ↦ x * (1 - Real.exp (-x)))
      (1 * (1 - Real.exp (-ξ)) + ξ * (0 - Real.exp (-ξ) * (-1))) ξ :=
    h_id.mul h_one_sub
  refine (h_term1.sub h_term2).congr_deriv ?_
  have hexp : Real.exp (-ξ) * Real.exp ξ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    (k : ℝ) * ((0 - Real.exp (-ξ) * (-1)) -
        (1 * Real.exp (-ξ) + ξ * (Real.exp (-ξ) * (-1)))) -
      (1 * (1 - Real.exp (-ξ)) + ξ * (0 - Real.exp (-ξ) * (-1)))
        = Real.exp (-ξ) * (((k : ℝ) - 1) * ξ + 1) - 1 := by ring
    _ = Real.exp (-ξ) * (((k : ℝ) - 1) * ξ + 1) - Real.exp (-ξ) * Real.exp ξ := by rw [hexp]
    _ = Real.exp (-ξ) * (((k : ℝ) - 1) * ξ + 1 - Real.exp ξ) := by ring

end AuxFunction

/-! ### 2. Unimodality and root analysis for `k ≥ 3` -/

section RootAnalysis

/-- Derivative factor `h_k(ξ) = (k - 1) ξ + 1 - e^ξ` controlling the sign of `f_k'(ξ)`. -/
private noncomputable def cuckooDerivFactor (k : ℕ) (ξ : ℝ) : ℝ :=
  ((k : ℝ) - 1) * ξ + 1 - Real.exp ξ

private lemma cuckooDerivFactor_zero (k : ℕ) : cuckooDerivFactor k 0 = 0 := by
  simp [cuckooDerivFactor]

private lemma continuous_cuckooDerivFactor (k : ℕ) : Continuous (cuckooDerivFactor k) := by
  unfold cuckooDerivFactor
  fun_prop

private lemma hasDerivAt_cuckooDerivFactor (k : ℕ) (ξ : ℝ) :
    HasDerivAt (cuckooDerivFactor k) (((k : ℝ) - 1) - Real.exp ξ) ξ := by
  have h_lin : HasDerivAt (fun x : ℝ ↦ ((k : ℝ) - 1) * x + 1) (((k : ℝ) - 1) * 1 + 0) ξ :=
    ((hasDerivAt_id ξ).const_mul ((k : ℝ) - 1)).add (hasDerivAt_const ξ 1)
  exact (h_lin.sub (Real.hasDerivAt_exp ξ)).congr_deriv (by ring)

private lemma sub_one_pos_of_three_le {k : ℕ} (hk : 3 ≤ k) : (0 : ℝ) < (k : ℝ) - 1 := by
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma log_sub_one_pos {k : ℕ} (hk : 3 ≤ k) : 0 < Real.log ((k : ℝ) - 1) := by
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact Real.log_pos (by linarith)

private lemma log_sub_one_lt {k : ℕ} (hk : 3 ≤ k) : Real.log ((k : ℝ) - 1) < (k : ℝ) := by
  have h1 : Real.log ((k : ℝ) - 1) + 1 ≤ Real.exp (Real.log ((k : ℝ) - 1)) :=
    Real.add_one_le_exp _
  rw [Real.exp_log (sub_one_pos_of_three_le hk)] at h1
  linarith

private lemma strictMonoOn_cuckooDerivFactor_Icc {k : ℕ} (hk : 3 ≤ k) :
    StrictMonoOn (cuckooDerivFactor k) (Icc 0 (Real.log ((k : ℝ) - 1))) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (Real.log ((k : ℝ) - 1)))
    (continuous_cuckooDerivFactor k).continuousOn
    (fun ξ _ ↦ (hasDerivAt_cuckooDerivFactor k ξ).hasDerivWithinAt) ?_
  intro ξ hξ
  rw [interior_Icc] at hξ
  have hexp : Real.exp ξ < (k : ℝ) - 1 := by
    calc
      Real.exp ξ < Real.exp (Real.log ((k : ℝ) - 1)) := Real.exp_lt_exp.mpr hξ.2
      _ = (k : ℝ) - 1 := Real.exp_log (sub_one_pos_of_three_le hk)
  linarith

private lemma strictAntiOn_cuckooDerivFactor_Ici {k : ℕ} (hk : 3 ≤ k) :
    StrictAntiOn (cuckooDerivFactor k) (Ici (Real.log ((k : ℝ) - 1))) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (Real.log ((k : ℝ) - 1)))
    (continuous_cuckooDerivFactor k).continuousOn
    (fun ξ _ ↦ (hasDerivAt_cuckooDerivFactor k ξ).hasDerivWithinAt) ?_
  intro ξ hξ
  rw [interior_Ici] at hξ
  have hexp : (k : ℝ) - 1 < Real.exp ξ := by
    calc
      (k : ℝ) - 1 = Real.exp (Real.log ((k : ℝ) - 1)) :=
        (Real.exp_log (sub_one_pos_of_three_le hk)).symm
      _ < Real.exp ξ := Real.exp_lt_exp.mpr hξ
  linarith

private lemma cuckooDerivFactor_self_neg {k : ℕ} (hk : 3 ≤ k) :
    cuckooDerivFactor k k < 0 := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsum : ∑ i ∈ range 4, (k : ℝ) ^ i / (i ! : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) 4
  have hsum_eval : ∑ i ∈ range 4, (k : ℝ) ^ i / (i ! : ℝ) =
      1 + (k : ℝ) + (k : ℝ) ^ 2 / 2 + (k : ℝ) ^ 3 / 6 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have hpoly : ((k : ℝ) - 1) * (k : ℝ) + 1 <
      1 + (k : ℝ) + (k : ℝ) ^ 2 / 2 + (k : ℝ) ^ 3 / 6 := by
    nlinarith
  unfold cuckooDerivFactor
  linarith

private lemma exists_cuckooDerivFactor_root {k : ℕ} (hk : 3 ≤ k) :
    ∃ ξ₀ ∈ Ioo (Real.log ((k : ℝ) - 1)) k, cuckooDerivFactor k ξ₀ = 0 := by
  set a := Real.log ((k : ℝ) - 1)
  have ha_pos : 0 < a := log_sub_one_pos hk
  have ha_lt_k : a < (k : ℝ) := log_sub_one_lt hk
  have hfa_pos : 0 < cuckooDerivFactor k a := by
    rw [← cuckooDerivFactor_zero k]
    exact strictMonoOn_cuckooDerivFactor_Icc hk
      (left_mem_Icc.mpr ha_pos.le) (right_mem_Icc.mpr ha_pos.le) ha_pos
  have hfk_neg : cuckooDerivFactor k k < 0 := cuckooDerivFactor_self_neg hk
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩ := intermediate_value_Ioo' ha_lt_k.le
    (continuous_cuckooDerivFactor k).continuousOn ⟨hfk_neg, hfa_pos⟩
  exact ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩

private lemma exists_unimodal_turning_point {k : ℕ} (hk : 3 ≤ k) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ < (k : ℝ) ∧
      StrictMonoOn (cuckooThresholdAux k) (Icc 0 ξ₀) ∧
      StrictAntiOn (cuckooThresholdAux k) (Ici ξ₀) := by
  set a := Real.log ((k : ℝ) - 1)
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩ := exists_cuckooDerivFactor_root hk
  have ha_pos : 0 < a := log_sub_one_pos hk
  have hξ₀_pos : 0 < ξ₀ := ha_pos.trans hξ₀_mem.1
  refine ⟨ξ₀, hξ₀_pos, hξ₀_mem.2, ?_, ?_⟩
  · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 ξ₀)
      (continuous_cuckooThresholdAux k).continuousOn
      (fun ξ _ ↦ (hasDerivAt_cuckooThresholdAux k ξ).hasDerivWithinAt) ?_
    intro ξ hξ
    rw [interior_Icc] at hξ
    refine mul_pos (Real.exp_pos (-ξ)) ?_
    change 0 < cuckooDerivFactor k ξ
    rcases le_or_gt ξ a with hle | hgt
    · rw [← cuckooDerivFactor_zero k]
      exact strictMonoOn_cuckooDerivFactor_Icc hk
        (left_mem_Icc.mpr ha_pos.le) ⟨hξ.1.le, hle⟩ hξ.1
    · rw [← hξ₀_eq]
      exact strictAntiOn_cuckooDerivFactor_Ici hk hgt.le hξ₀_mem.1.le hξ.2
  · refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici ξ₀)
      (continuous_cuckooThresholdAux k).continuousOn
      (fun ξ _ ↦ (hasDerivAt_cuckooThresholdAux k ξ).hasDerivWithinAt) ?_
    intro ξ hξ
    rw [interior_Ici] at hξ
    refine mul_neg_of_pos_of_neg (Real.exp_pos (-ξ)) ?_
    change cuckooDerivFactor k ξ < 0
    rw [← hξ₀_eq]
    exact strictAntiOn_cuckooDerivFactor_Ici hk hξ₀_mem.1.le (hξ₀_mem.1.le.trans hξ.le) hξ

/-- At `ξ = k` (`k ≥ 3`), `cuckooThresholdAux k k = -k^2 e^{-k} < 0`. -/
theorem cuckooThresholdAux_neg_self {k : ℕ} (hk : 3 ≤ k) : cuckooThresholdAux k k < 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_eq : cuckooThresholdAux k k = -((k : ℝ) ^ 2 * Real.exp (-(k : ℝ))) := by
    rw [cuckooThresholdAux_def]
    ring
  rw [h_eq]
  have hprod : 0 < (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) :=
    mul_pos (pow_pos hk_pos 2) (Real.exp_pos _)
  linarith

/-- For `k ≥ 3`, `cuckooThresholdAux k` has a unique positive root `ξ ∈ (0, ∞)`. -/
theorem existsUnique_cuckooRoot {k : ℕ} (hk : 3 ≤ k) :
    ∃! ξ : ℝ, 0 < ξ ∧ cuckooThresholdAux k ξ = 0 := by
  obtain ⟨ξ₀, hξ₀_pos, hξ₀_lt_k, hmono, hanti⟩ := exists_unimodal_turning_point hk
  have hfξ₀_pos : 0 < cuckooThresholdAux k ξ₀ := by
    rw [← cuckooThresholdAux_zero k]
    exact hmono (left_mem_Icc.mpr hξ₀_pos.le) (right_mem_Icc.mpr hξ₀_pos.le) hξ₀_pos
  have hfk_neg : cuckooThresholdAux k k < 0 := cuckooThresholdAux_neg_self hk
  obtain ⟨ξ_star, hξ_mem, hξ_eq⟩ := intermediate_value_Ioo' hξ₀_lt_k.le
    (continuous_cuckooThresholdAux k).continuousOn ⟨hfk_neg, hfξ₀_pos⟩
  refine ⟨ξ_star, ⟨hξ₀_pos.trans hξ_mem.1, hξ_eq⟩, ?_⟩
  intro ξ ⟨hξ_pos, hξ_zero⟩
  rcases le_or_gt ξ ξ₀ with hle | hgt
  · have hpos : 0 < cuckooThresholdAux k ξ := by
      rw [← cuckooThresholdAux_zero k]
      exact hmono (left_mem_Icc.mpr hξ₀_pos.le) ⟨hξ_pos.le, hle⟩ hξ_pos
    linarith
  · exact hanti.injOn hgt.le hξ_mem.1.le (hξ_zero.trans hξ_eq.symm)

end RootAnalysis

/-! ### 3. Critical root `cuckooRoot` and sign characterization -/

section CriticalRoot

/-- For `k ≥ 3`, `cuckooRoot k` is the unique positive root `ξ*_k ∈ (k - 1, k)` of
`cuckooThresholdAux k ξ = 0`; for `k < 3`, it defaults to `0`. -/
noncomputable def cuckooRoot (k : ℕ) : ℝ :=
  if hk : 3 ≤ k then (existsUnique_cuckooRoot hk).exists.choose else 0

/-- Unfolding of `cuckooRoot k` when `3 ≤ k`. -/
theorem cuckooRoot_eq_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    cuckooRoot k = (existsUnique_cuckooRoot hk).exists.choose := by
  rw [cuckooRoot]
  split_ifs
  rfl

/-- Default value `cuckooRoot k = 0` when `k < 3`. -/
@[simp]
theorem cuckooRoot_eq_zero_of_lt_three {k : ℕ} (hk : k < 3) : cuckooRoot k = 0 := by
  rw [cuckooRoot]
  split_ifs with h
  · omega
  · rfl

/-- Positivity of `cuckooRoot k` for `k ≥ 3`. -/
theorem cuckooRoot_pos {k : ℕ} (hk : 3 ≤ k) : 0 < cuckooRoot k := by
  rw [cuckooRoot_eq_of_three_le hk]
  exact (existsUnique_cuckooRoot hk).exists.choose_spec.1

/-- `cuckooRoot k` satisfies `cuckooThresholdAux k (cuckooRoot k) = 0` for `k ≥ 3`. -/
@[simp]
theorem cuckooThresholdAux_cuckooRoot {k : ℕ} (hk : 3 ≤ k) :
    cuckooThresholdAux k (cuckooRoot k) = 0 := by
  rw [cuckooRoot_eq_of_three_le hk]
  exact (existsUnique_cuckooRoot hk).exists.choose_spec.2

/-- Uniqueness characterization of `cuckooRoot k`: any positive root of `cuckooThresholdAux k`
equals `cuckooRoot k`. -/
theorem cuckooRoot_unique {k : ℕ} (hk : 3 ≤ k) {ξ : ℝ} (hξ : 0 < ξ)
    (h0 : cuckooThresholdAux k ξ = 0) : ξ = cuckooRoot k := by
  rw [cuckooRoot_eq_of_three_le hk]
  exact (existsUnique_cuckooRoot hk).unique ⟨hξ, h0⟩
    (existsUnique_cuckooRoot hk).exists.choose_spec

/-- Strict upper bound `cuckooRoot k < k` for `k ≥ 3`. -/
theorem cuckooRoot_lt {k : ℕ} (hk : 3 ≤ k) : cuckooRoot k < k := by
  obtain ⟨ξ₀, hξ₀_pos, hξ₀_lt_k, hmono, hanti⟩ := exists_unimodal_turning_point hk
  have hfξ₀_pos : 0 < cuckooThresholdAux k ξ₀ := by
    rw [← cuckooThresholdAux_zero k]
    exact hmono (left_mem_Icc.mpr hξ₀_pos.le) (right_mem_Icc.mpr hξ₀_pos.le) hξ₀_pos
  have hfk_neg : cuckooThresholdAux k k < 0 := cuckooThresholdAux_neg_self hk
  obtain ⟨ξ_star, hξ_mem, hξ_eq⟩ := intermediate_value_Ioo' hξ₀_lt_k.le
    (continuous_cuckooThresholdAux k).continuousOn ⟨hfk_neg, hfξ₀_pos⟩
  have h_eq : ξ_star = cuckooRoot k :=
    cuckooRoot_unique hk (hξ₀_pos.trans hξ_mem.1) hξ_eq
  rw [← h_eq]
  exact hξ_mem.2

private lemma exists_turning_point_lt_cuckooRoot {k : ℕ} (hk : 3 ≤ k) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ < cuckooRoot k ∧
      StrictMonoOn (cuckooThresholdAux k) (Icc 0 ξ₀) ∧
      StrictAntiOn (cuckooThresholdAux k) (Ici ξ₀) := by
  obtain ⟨ξ₀, hξ₀_pos, _, hmono, hanti⟩ := exists_unimodal_turning_point hk
  have hξ₀_lt_root : ξ₀ < cuckooRoot k := by
    by_contra! hle
    have hpos : 0 < cuckooThresholdAux k (cuckooRoot k) := by
      rw [← cuckooThresholdAux_zero k]
      exact hmono (left_mem_Icc.mpr hξ₀_pos.le) ⟨(cuckooRoot_pos hk).le, hle⟩
        (cuckooRoot_pos hk)
    linarith [cuckooThresholdAux_cuckooRoot hk]
  exact ⟨ξ₀, hξ₀_pos, hξ₀_lt_root, hmono, hanti⟩

/-- On `(0, cuckooRoot k)`, `cuckooThresholdAux k` is strictly positive (`k ≥ 3`). -/
theorem cuckooThresholdAux_pos_of_lt_cuckooRoot {k : ℕ} (hk : 3 ≤ k) {ξ : ℝ}
    (h0 : 0 < ξ) (hξ : ξ < cuckooRoot k) : 0 < cuckooThresholdAux k ξ := by
  obtain ⟨ξ₀, hξ₀_pos, hξ₀_lt_root, hmono, hanti⟩ := exists_turning_point_lt_cuckooRoot hk
  rcases le_or_gt ξ ξ₀ with hle | hgt
  · rw [← cuckooThresholdAux_zero k]
    exact hmono (left_mem_Icc.mpr hξ₀_pos.le) ⟨h0.le, hle⟩ h0
  · rw [← cuckooThresholdAux_cuckooRoot hk]
    exact hanti hgt.le hξ₀_lt_root.le hξ

/-- On `(cuckooRoot k, ∞)`, `cuckooThresholdAux k` is strictly negative (`k ≥ 3`). -/
theorem cuckooThresholdAux_neg_of_cuckooRoot_lt {k : ℕ} (hk : 3 ≤ k) {ξ : ℝ}
    (hξ : cuckooRoot k < ξ) : cuckooThresholdAux k ξ < 0 := by
  obtain ⟨ξ₀, _, hξ₀_lt_root, _, hanti⟩ := exists_turning_point_lt_cuckooRoot hk
  rw [← cuckooThresholdAux_cuckooRoot hk]
  exact hanti hξ₀_lt_root.le (hξ₀_lt_root.le.trans hξ.le) hξ

/-- For `k ≥ 3` and `ξ > 0`, `cuckooThresholdAux k ξ > 0` iff `ξ < cuckooRoot k`. -/
theorem cuckooThresholdAux_pos_iff {k : ℕ} (hk : 3 ≤ k) {ξ : ℝ} (h0 : 0 < ξ) :
    0 < cuckooThresholdAux k ξ ↔ ξ < cuckooRoot k := by
  refine ⟨fun hpos ↦ ?_, cuckooThresholdAux_pos_of_lt_cuckooRoot hk h0⟩
  rcases lt_trichotomy ξ (cuckooRoot k) with hlt | rfl | hgt
  · exact hlt
  · linarith [cuckooThresholdAux_cuckooRoot hk]
  · linarith [cuckooThresholdAux_neg_of_cuckooRoot_lt hk hgt]

/-- For `k ≥ 3` and `ξ > 0`, `cuckooThresholdAux k ξ < 0` iff `cuckooRoot k < ξ`. -/
theorem cuckooThresholdAux_neg_iff {k : ℕ} (hk : 3 ≤ k) {ξ : ℝ} (h0 : 0 < ξ) :
    cuckooThresholdAux k ξ < 0 ↔ cuckooRoot k < ξ := by
  refine ⟨fun hneg ↦ ?_, cuckooThresholdAux_neg_of_cuckooRoot_lt hk⟩
  rcases lt_trichotomy ξ (cuckooRoot k) with hlt | rfl | hgt
  · linarith [cuckooThresholdAux_pos_of_lt_cuckooRoot hk h0 hlt]
  · linarith [cuckooThresholdAux_cuckooRoot hk]
  · exact hgt

/-- For `k ≥ 3` and `ξ > 0`, `cuckooThresholdAux k ξ ≥ 0` iff `ξ ≤ cuckooRoot k`. -/
theorem cuckooThresholdAux_nonneg_iff {k : ℕ} (hk : 3 ≤ k) {ξ : ℝ} (h0 : 0 < ξ) :
    0 ≤ cuckooThresholdAux k ξ ↔ ξ ≤ cuckooRoot k := by
  rw [← not_lt, ← not_lt, not_iff_not]
  exact cuckooThresholdAux_neg_iff hk h0

private lemma cuckooThresholdAux_sub_one_pos {k : ℕ} (hk : 3 ≤ k) :
    0 < cuckooThresholdAux k ((k : ℝ) - 1) := by
  set m : ℝ := (k : ℝ) - 1
  have hm_ge : (2 : ℝ) ≤ m := by
    have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hm_nonneg : 0 ≤ m := by linarith
  have hsum : ∑ i ∈ range 6, m ^ i / (i ! : ℝ) ≤ Real.exp m :=
    Real.sum_le_exp_of_nonneg hm_nonneg 6
  have hsum_eval : ∑ i ∈ range 6, m ^ i / (i ! : ℝ) =
      1 + m + m ^ 2 / 2 + m ^ 3 / 6 + m ^ 4 / 24 + m ^ 5 / 120 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have hquad_le : m ^ 2 + m + 1 ≤
      1 + m + m ^ 2 / 2 + m ^ 3 / 6 + m ^ 4 / 24 := by
    have h_id : (1 + m + m ^ 2 / 2 + m ^ 3 / 6 + m ^ 4 / 24) - (m ^ 2 + m + 1) =
        m ^ 2 * (m - 2) * (m + 6) / 24 := by ring
    have h_nonneg : 0 ≤ m ^ 2 * (m - 2) * (m + 6) / 24 := by
      have h1 : 0 ≤ m ^ 2 := sq_nonneg m
      have h2 : 0 ≤ m - 2 := by linarith
      have h3 : 0 ≤ m + 6 := by linarith
      positivity
    linarith
  have hm5_pos : 0 < m ^ 5 / 120 := by positivity
  have hexp_gt : m ^ 2 + m + 1 < Real.exp m := by linarith
  have h_fac : cuckooThresholdAux k m =
      Real.exp (-m) * (Real.exp m - (m ^ 2 + m + 1)) := by
    rw [cuckooThresholdAux_eq_exp_mul]
    have hk_eq : (k : ℝ) = m + 1 := by simp [m]
    rw [hk_eq]
    ring_nf
  rw [h_fac]
  exact mul_pos (Real.exp_pos (-m)) (sub_pos.mpr hexp_gt)

/-- Strict lower bound `k - 1 < cuckooRoot k` for `k ≥ 3`. -/
theorem cuckooRoot_gt_sub_one {k : ℕ} (hk : 3 ≤ k) : (k : ℝ) - 1 < cuckooRoot k :=
  (cuckooThresholdAux_pos_iff hk (sub_one_pos_of_three_le hk)).mp
    (cuckooThresholdAux_sub_one_pos hk)

/-- Positivity of `cuckooThresholdAux k ξ` across the entire interval `0 < ξ ≤ k - 1` (`k ≥ 3`). -/
theorem cuckooThresholdAux_pos_of_le_sub_one {k : ℕ} (hk : 3 ≤ k) {ξ : ℝ}
    (h0 : 0 < ξ) (h1 : ξ ≤ (k : ℝ) - 1) : 0 < cuckooThresholdAux k ξ :=
  cuckooThresholdAux_pos_of_lt_cuckooRoot hk h0 (h1.trans_lt (cuckooRoot_gt_sub_one hk))

end CriticalRoot

/-! ### 4. Critical threshold `cuckooThreshold` and bounds -/

section CriticalThreshold

/-- Critical density threshold `c*_k = ξ*_k / (k (1 - e^{-ξ*_k})^{k - 1})` for `k`-ary cuckoo
hashing and random `k`-uniform hypergraph orientability (`k ≥ 3`); defaults to `0` for `k < 3`. -/
noncomputable def cuckooThreshold (k : ℕ) : ℝ :=
  if 3 ≤ k then
    cuckooRoot k / ((k : ℝ) * (1 - Real.exp (-cuckooRoot k)) ^ (k - 1))
  else 0

/-- Unfolding of `cuckooThreshold k` when `3 ≤ k`. -/
theorem cuckooThreshold_eq_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    cuckooThreshold k =
      cuckooRoot k / ((k : ℝ) * (1 - Real.exp (-cuckooRoot k)) ^ (k - 1)) := by
  rw [cuckooThreshold]
  split_ifs
  rfl

/-- Default value `cuckooThreshold k = 0` when `k < 3`. -/
@[simp]
theorem cuckooThreshold_eq_zero_of_lt_three {k : ℕ} (hk : k < 3) : cuckooThreshold k = 0 := by
  rw [cuckooThreshold]
  split_ifs with h
  · omega
  · rfl

private lemma one_sub_exp_neg_cuckooRoot_pos {k : ℕ} (hk : 3 ≤ k) :
    0 < 1 - Real.exp (-cuckooRoot k) := by
  have hneg : -cuckooRoot k < 0 := neg_lt_zero.mpr (cuckooRoot_pos hk)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)

/-- Positivity `0 < cuckooThreshold k` for `k ≥ 3`. -/
theorem cuckooThreshold_pos {k : ℕ} (hk : 3 ≤ k) : 0 < cuckooThreshold k := by
  rw [cuckooThreshold_eq_of_three_le hk]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < 1 - Real.exp (-cuckooRoot k) := one_sub_exp_neg_cuckooRoot_pos hk
  exact div_pos (cuckooRoot_pos hk) (mul_pos hk_pos (pow_pos hy_pos (k - 1)))

/-- Alternative ratio formula
`c*_k = (1 - e^{-ξ*_k} - ξ*_k e^{-ξ*_k}) / (1 - e^{-ξ*_k})^k` for `k ≥ 3`. -/
theorem cuckooThreshold_alt_eq {k : ℕ} (hk : 3 ≤ k) :
    cuckooThreshold k =
      (1 - Real.exp (-cuckooRoot k) - cuckooRoot k * Real.exp (-cuckooRoot k)) /
        (1 - Real.exp (-cuckooRoot k)) ^ k := by
  rw [cuckooThreshold_eq_of_three_le hk]
  set ξ := cuckooRoot k
  set y := 1 - Real.exp (-ξ)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy_ne : y ≠ 0 := (one_sub_exp_neg_cuckooRoot_pos hk).ne'
  have hroot : (k : ℝ) * (1 - Real.exp (-ξ) - ξ * Real.exp (-ξ)) = ξ * y := by
    have h0 := cuckooThresholdAux_cuckooRoot hk
    rw [cuckooThresholdAux_def] at h0
    dsimp only [ξ, y]
    linarith
  have hk_pow : y ^ k = y ^ (k - 1) * y := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hk_pow]
  calc
    ξ / ((k : ℝ) * y ^ (k - 1))
        = (ξ * y) / ((k : ℝ) * (y ^ (k - 1) * y)) := by
          rw [← mul_assoc, mul_div_mul_right _ _ hy_ne]
    _ = ((k : ℝ) * (1 - Real.exp (-ξ) - ξ * Real.exp (-ξ))) /
          ((k : ℝ) * (y ^ (k - 1) * y)) := by rw [hroot]
    _ = (1 - Real.exp (-ξ) - ξ * Real.exp (-ξ)) / (y ^ (k - 1) * y) :=
          mul_div_mul_left _ _ hk_ne

/-- Rational-function identity
`c*_k = (k + (k - 1) ξ*_k)^{k - 1} / (k^k (ξ*_k)^{k - 2})` eliminating exponentials (`k ≥ 3`). -/
theorem cuckooThreshold_eq_alg {k : ℕ} (hk : 3 ≤ k) :
    cuckooThreshold k =
      ((k : ℝ) + ((k : ℝ) - 1) * cuckooRoot k) ^ (k - 1) /
        ((k : ℝ) ^ k * cuckooRoot k ^ (k - 2)) := by
  rw [cuckooThreshold_eq_of_three_le hk]
  set ξ := cuckooRoot k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hξ_pos : 0 < ξ := cuckooRoot_pos hk
  have hden_pos : 0 < (k : ℝ) + ((k : ℝ) - 1) * ξ := by
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_one_pos_of_three_le hk
    positivity
  have hexp_eq : Real.exp (-ξ) = ((k : ℝ) - ξ) / ((k : ℝ) + ((k : ℝ) - 1) * ξ) := by
    have h0 := cuckooThresholdAux_cuckooRoot hk
    rw [cuckooThresholdAux_def] at h0
    have hlin : Real.exp (-ξ) * ((k : ℝ) + ((k : ℝ) - 1) * ξ) = (k : ℝ) - ξ := by
      dsimp only [ξ]
      linarith
    exact (eq_div_iff hden_pos.ne').mpr hlin
  have hy_eq : 1 - Real.exp (-ξ) = ((k : ℝ) * ξ) / ((k : ℝ) + ((k : ℝ) - 1) * ξ) := by
    rw [hexp_eq, one_sub_div hden_pos.ne']
    ring_nf
  have hk_pow : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
    conv_lhs => arg 2; rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  have hξ_pow : ξ ^ (k - 1) = ξ * ξ ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  rw [hy_eq, div_pow, mul_pow, hk_pow, hξ_pow]
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
  have hk1_ne : (k : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hk_ne
  have hξ2_ne : ξ ^ (k - 2) ≠ 0 := pow_ne_zero (k - 2) hξ_ne
  have hd_ne : ((k : ℝ) + ((k : ℝ) - 1) * ξ) ^ (k - 1) ≠ 0 :=
    pow_ne_zero (k - 1) hden_pos.ne'
  field_simp [hk_ne, hξ_ne, hk1_ne, hξ2_ne, hd_ne]

/-- Strict sub-unit upper bound `cuckooThreshold k < 1` for all `k ≥ 3`. -/
theorem cuckooThreshold_lt_one {k : ℕ} (hk : 3 ≤ k) : cuckooThreshold k < 1 := by
  rw [cuckooThreshold_alt_eq hk]
  set ξ := cuckooRoot k
  set x := Real.exp (-ξ)
  have hx_pos : 0 < x := Real.exp_pos (-ξ)
  have hx_lt_one : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (cuckooRoot_pos hk))
  have hy_pos : 0 < 1 - x := sub_pos.mpr hx_lt_one
  have hbern : 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
    have h := one_add_mul_le_pow (a := -x) (by linarith) k
    simpa only [sub_eq_add_neg, mul_neg] using h
  have hξ_gt : (k : ℝ) < 1 + ξ := by
    linarith [cuckooRoot_gt_sub_one hk]
  have hmul : (k : ℝ) * x < (1 + ξ) * x := mul_lt_mul_of_pos_right hξ_gt hx_pos
  have hnum_lt : 1 - x - ξ * x < (1 - x) ^ k := by linarith
  exact (div_lt_one (pow_pos hy_pos k)).mpr hnum_lt

end CriticalThreshold

/-! ### 5. Explicit numerical bracket for `k = 3` -/

section ThreeUniformBracket

private lemma exp_twenty_one_tenths_gt_eight : (8 : ℝ) < Real.exp ((21 : ℝ) / 10) := by
  have hsum : ∑ i ∈ range 7, ((21 : ℝ) / 10) ^ i / (i ! : ℝ) ≤ Real.exp ((21 : ℝ) / 10) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 7
  have hsum_gt : (8 : ℝ) < ∑ i ∈ range 7, ((21 : ℝ) / 10) ^ i / (i ! : ℝ) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  exact hsum_gt.trans_le hsum

private lemma exp_twenty_two_tenths_lt : Real.exp ((22 : ℝ) / 10) < (37 : ℝ) / 4 := by
  have hquarter : Real.exp ((11 : ℝ) / 20) ≤ (1734 : ℝ) / 1000 := by
    have hb := Real.exp_bound' (x := (11 : ℝ) / 20) (by norm_num) (by norm_num) (n := 4)
      (by norm_num)
    have hrhs : (∑ m ∈ range 4, ((11 : ℝ) / 20) ^ m / (m ! : ℝ)) +
        ((11 : ℝ) / 20) ^ 4 * ((4 : ℕ) + 1) / ((4 ! : ℝ) * (4 : ℕ)) ≤ (1734 : ℝ) / 1000 := by
      simp only [sum_range_succ, sum_range_zero, Nat.factorial]
      norm_num
    exact hb.trans hrhs
  have hpow : Real.exp ((22 : ℝ) / 10) = Real.exp ((11 : ℝ) / 20) ^ (4 : ℕ) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [hpow]
  have hpow_le : Real.exp ((11 : ℝ) / 20) ^ (4 : ℕ) ≤ ((1734 : ℝ) / 1000) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_nonneg _) hquarter 4
  have hnum : ((1734 : ℝ) / 1000) ^ (4 : ℕ) < (37 : ℝ) / 4 := by norm_num
  exact hpow_le.trans_lt hnum

/-- Lower bound `21 / 10 < cuckooRoot 3` on the `3`-ary critical root. -/
theorem twenty_one_tenths_lt_cuckooRoot_three : (21 : ℝ) / 10 < cuckooRoot 3 := by
  refine (cuckooThresholdAux_pos_iff (by norm_num : 3 ≤ 3) (by norm_num)).mp ?_
  rw [cuckooThresholdAux_eq_exp_mul]
  refine mul_pos (Real.exp_pos _) ?_
  have hexp := exp_twenty_one_tenths_gt_eight
  norm_num at hexp ⊢
  linarith

/-- Upper bound `cuckooRoot 3 < 22 / 10` on the `3`-ary critical root. -/
theorem cuckooRoot_three_lt_twenty_two_tenths : cuckooRoot 3 < (22 : ℝ) / 10 := by
  refine (cuckooThresholdAux_neg_iff (by norm_num : 3 ≤ 3) (by norm_num)).mp ?_
  rw [cuckooThresholdAux_eq_exp_mul]
  refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
  have hexp := exp_twenty_two_tenths_lt
  norm_num at hexp ⊢
  linarith

/-- Exact rational expression `cuckooThreshold 3 = 1 / (3 * ξ*_3) + 4 / 9 + 4 * ξ*_3 / 27`. -/
theorem cuckooThreshold_three_eq :
    cuckooThreshold 3 = 1 / (3 * cuckooRoot 3) + 4 / 9 + 4 * cuckooRoot 3 / 27 := by
  rw [cuckooThreshold_eq_alg (by norm_num : 3 ≤ 3)]
  have hξ_ne : cuckooRoot 3 ≠ 0 := (cuckooRoot_pos (by norm_num : 3 ≤ 3)).ne'
  norm_num
  field_simp [hξ_ne]
  ring

/-- Lower numerical bracket `9 / 10 < cuckooThreshold 3` for `3`-ary cuckoo hashing. -/
theorem nine_tenths_lt_cuckooThreshold_three : (9 : ℝ) / 10 < cuckooThreshold 3 := by
  rw [cuckooThreshold_three_eq]
  have hlo : (21 : ℝ) / 10 < cuckooRoot 3 := twenty_one_tenths_lt_cuckooRoot_three
  have hhi : cuckooRoot 3 < (22 : ℝ) / 10 := cuckooRoot_three_lt_twenty_two_tenths
  have hinv : 1 / (3 * ((22 : ℝ) / 10)) < 1 / (3 * cuckooRoot 3) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  linarith

/-- Upper numerical bracket `cuckooThreshold 3 < 93 / 100` for `3`-ary cuckoo hashing. -/
theorem cuckooThreshold_three_lt : cuckooThreshold 3 < (93 : ℝ) / 100 := by
  rw [cuckooThreshold_three_eq]
  have hlo : (21 : ℝ) / 10 < cuckooRoot 3 := twenty_one_tenths_lt_cuckooRoot_three
  have hhi : cuckooRoot 3 < (22 : ℝ) / 10 := cuckooRoot_three_lt_twenty_two_tenths
  have hinv : 1 / (3 * cuckooRoot 3) < 1 / (3 * ((21 : ℝ) / 10)) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  linarith

end ThreeUniformBracket

end SimpleGraph
