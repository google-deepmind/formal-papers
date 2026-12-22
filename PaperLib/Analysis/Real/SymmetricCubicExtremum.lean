/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetric Cubic Extrema for Fixed Sum and Product (Barbara 2005)

This module develops elementary symmetric three-variable inequalities and Barbara's (2005) sharp
bounds on `x * y + y * z + z * x` under prescribed positive sum `x + y + z = S` and product
`x * y * z = P` with `P < S ^ 3 / 27`.

Using the depressed cubic profile `t ↦ t ^ 2 - t ^ 3`, we establish strict monotonicity on
`[0, 2 / 3]` and strict antitonicity on `[2 / 3, ∞)`, unique level roots
`Real.barbaraLowerRoot k ∈ (0, 2 / 3)` and `Real.barbaraUpperRoot k ∈ (2 / 3, 1)` for
`k ∈ (0, 4 / 27)`, and the exact factorization identity comparing `x * y + y * z + z * x` against
`1 / 4 * S ^ 2 * (4 * r - 3 * r ^ 2)`, yielding sharp lower and upper bounds together with
exact equality characterizations and extremal witness triples.

## Main declarations

* `Real.mul_three_le_add_cube_div_twentySeven`, `Real.mul_three_eq_add_cube_div_twentySeven_iff`,
  `Real.mul_three_lt_add_cube_div_twentySeven`: elementary three-variable AM–GM inequality and
  strict inequality off the diagonal.
* `Real.strictMonoOn_sub_cube_Icc_zero_two_thirds`, `Real.strictAntiOn_sub_cube_Ici_two_thirds`:
  exact monotonicity regimes of `t ↦ t ^ 2 - t ^ 3`.
* `Real.existsUnique_sub_cube_eq_Ioo_zero_two_thirds`,
  `Real.existsUnique_sub_cube_eq_Ioo_two_thirds_one`: existence and uniqueness of the two interior
  roots `α ∈ (0, 2 / 3)` and `β ∈ (2 / 3, 1)` of `t ^ 2 - t ^ 3 = k` for `k ∈ (0, 4 / 27)`.
* `Real.barbaraLowerRoot`, `Real.barbaraUpperRoot`: canonical root definitions guarded outside
  `(0, 4 / 27)`, with `_spec`, `_mem_Ioo`, and `_eq` characterization lemmas.
* `Real.sum_mul_pair_mem_Icc_barbara`, `Real.sum_mul_pair_eq_lower_iff_barbara`,
  `Real.sum_mul_pair_eq_upper_iff_barbara`: Barbara's sharp two-sided bounds on
  `x * y + y * z + z * x` and exact permutation characterization of both extrema.
* `Real.barbara_lower_triplet`, `Real.barbara_upper_triplet`,
  `Real.barbara_strict_gap_witness`: canonical extremal triples and strict separation witness.

## References

* Doheon Kim, Myeong-Su Lee, Seok-Bae Yun, *Entropy production estimate for the ES-BGK model
  with the correct Prandtl number*, arXiv:2104.14328 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Real

/-! ### Elementary three-variable AM–GM -/

section ThreeVarAMGM

/-- Elementary three-variable AM–GM inequality for nonnegative reals:
`x * y * z ≤ (x + y + z) ^ 3 / 27`. -/
theorem mul_three_le_add_cube_div_twentySeven {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x + y + z) ^ 3 / 27 := by
  set S : ℝ := x + y + z
  set Q : ℝ := x * y + y * z + z * x
  have hQ : 3 * Q ≤ S ^ 2 := by
    have hsq : 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by positivity
    linarith [show (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 2 * (S ^ 2 - 3 * Q) by
      dsimp only [S, Q]; ring]
  have hQP : 3 * S * (x * y * z) ≤ Q ^ 2 := by
    have hsq : 0 ≤ (x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2 := by
      positivity
    linarith [show (x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2 =
        2 * (Q ^ 2 - 3 * S * (x * y * z)) by dsimp only [S, Q]; ring]
  have hS : 0 ≤ S := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hstep1 : 27 * S * (x * y * z) ≤ 9 * Q ^ 2 := by linarith
  have hstep2 : 9 * Q ^ 2 ≤ S ^ 4 := by
    have h1 : (3 * Q) ^ 2 ≤ (S ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hQ 2
    linarith
  have hmul : S * (27 * (x * y * z)) ≤ S * S ^ 3 := by linarith
  rcases hS.eq_or_lt with h0 | hpos
  · have hx0 : x = 0 := by linarith
    simp [hx0, h0.symm]
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 27)]
    exact le_of_mul_le_mul_left (by linarith) hpos

/-- Equality characterization in three-variable AM–GM for strictly positive reals. -/
theorem mul_three_eq_add_cube_div_twentySeven_iff {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x * y * z = (x + y + z) ^ 3 / 27 ↔ x = y ∧ y = z := by
  constructor
  · intro heq
    set S : ℝ := x + y + z
    set Q : ℝ := x * y + y * z + z * x
    have hS : 0 < S := by positivity
    have hQ0 : 0 ≤ Q := by positivity
    have hP : 27 * (x * y * z) = S ^ 3 := by linarith
    have hQ : 3 * Q ≤ S ^ 2 := by
      have hsq : 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by positivity
      linarith [show (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 2 * (S ^ 2 - 3 * Q) by
        dsimp only [S, Q]; ring]
    have hQP : 3 * S * (x * y * z) ≤ Q ^ 2 := by
      have hsq : 0 ≤ (x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2 := by
        positivity
      linarith [show (x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2 =
          2 * (Q ^ 2 - 3 * S * (x * y * z)) by dsimp only [S, Q]; ring]
    have hS4_le : S ^ 4 ≤ 9 * Q ^ 2 := by nlinarith
    have h9Q2_le : 9 * Q ^ 2 ≤ S ^ 4 := by
      have h1 : (3 * Q) ^ 2 ≤ (S ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hQ 2
      linarith
    have hQsq : (3 * Q) ^ 2 = (S ^ 2) ^ 2 := by linarith
    have h3Q_eq : 3 * Q = S ^ 2 :=
      ((pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0))).mp hQsq
    have hsum_sq : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 0 := by
      linarith [show (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 2 * (S ^ 2 - 3 * Q) by
        dsimp only [S, Q]; ring]
    have hxy : x - y = 0 := by nlinarith [sq_nonneg (y - z), sq_nonneg (z - x)]
    have hyz : y - z = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (z - x)]
    exact ⟨sub_eq_zero.mp hxy, sub_eq_zero.mp hyz⟩
  · rintro ⟨rfl, rfl⟩; ring

/-- Off the diagonal `x = y = z`, positive three-variable AM–GM is strict:
`x * y * z < (x + y + z) ^ 3 / 27`. -/
theorem mul_three_lt_add_cube_div_twentySeven {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hne : ¬ (x = y ∧ y = z)) :
    x * y * z < (x + y + z) ^ 3 / 27 :=
  (mul_three_le_add_cube_div_twentySeven hx.le hy.le hz.le).lt_of_ne
    (mt (mul_three_eq_add_cube_div_twentySeven_iff hx hy hz).mp hne)

end ThreeVarAMGM

/-! ### Monotonicity and roots of `t ↦ t ^ 2 - t ^ 3` -/

section SubCubeRoots

/-- `t ↦ t ^ 2 - t ^ 3` is strictly increasing on `[0, 2 / 3]`. -/
theorem strictMonoOn_sub_cube_Icc_zero_two_thirds :
    StrictMonoOn (fun t : ℝ ↦ t ^ 2 - t ^ 3) (Set.Icc 0 (2 / 3)) := by
  intro a ha b hb hab
  have hfac : (b ^ 2 - b ^ 3) - (a ^ 2 - a ^ 3) =
      (b - a) * ((2 - 3 * b) * a + (b - a) * (1 - b + a)) := by ring
  have h1 : 0 < b - a := sub_pos.mpr hab
  have h2 : 0 ≤ (2 - 3 * b) * a := mul_nonneg (by linarith [hb.2]) ha.1
  have h3 : 0 < (b - a) * (1 - b + a) := mul_pos h1 (by linarith [ha.1, hb.2])
  linarith [mul_pos h1 (add_pos_of_nonneg_of_pos h2 h3)]

/-- `t ↦ t ^ 2 - t ^ 3` is strictly decreasing on `[2 / 3, ∞)`. -/
theorem strictAntiOn_sub_cube_Ici_two_thirds :
    StrictAntiOn (fun t : ℝ ↦ t ^ 2 - t ^ 3) (Set.Ici (2 / 3)) := by
  intro a ha b hb hab
  have hfac : (a ^ 2 - a ^ 3) - (b ^ 2 - b ^ 3) =
      (b - a) * ((3 * a - 2) * a + (b - a) * (2 * a + b - 1)) := by ring
  have h1 : 0 < b - a := sub_pos.mpr hab
  have ha' : (2 : ℝ) / 3 ≤ a := ha
  have h2 : 0 ≤ (3 * a - 2) * a := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 < (b - a) * (2 * a + b - 1) := mul_pos h1 (by linarith)
  linarith [mul_pos h1 (add_pos_of_nonneg_of_pos h2 h3)]

/-- `t ↦ t ^ 2 - t ^ 3` has a unique root in `(0, 2 / 3)` for every `k ∈ (0, 4 / 27)`. -/
theorem existsUnique_sub_cube_eq_Ioo_zero_two_thirds {k : ℝ} (hk0 : 0 < k) (hk1 : k < 4 / 27) :
    ∃! α : ℝ, α ∈ Set.Ioo (0 : ℝ) (2 / 3) ∧ α ^ 2 - α ^ 3 = k := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2 - t ^ 3) (Set.Icc 0 (2 / 3)) :=
    ((continuous_pow 2).sub (continuous_pow 3)).continuousOn
  have hmem : k ∈ Set.Icc ((0 : ℝ) ^ 2 - 0 ^ 3) ((2 / 3 : ℝ) ^ 2 - (2 / 3) ^ 3) := by
    norm_num; exact ⟨hk0.le, hk1.le⟩
  obtain ⟨α, hα_Icc, hα_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2 / 3) hcont hmem
  have hα0 : 0 < α := lt_of_le_of_ne hα_Icc.1 fun h ↦ by rw [← h] at hα_eq; linarith
  have hα1 : α < 2 / 3 := lt_of_le_of_ne hα_Icc.2 fun h ↦ by
    rw [h] at hα_eq; norm_num at hα_eq; linarith
  refine ⟨α, ⟨⟨hα0, hα1⟩, hα_eq⟩, fun t ⟨ht_Ioo, ht_eq⟩ ↦ ?_⟩
  exact strictMonoOn_sub_cube_Icc_zero_two_thirds.injOn
    ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ hα_Icc (ht_eq.trans hα_eq.symm)

/-- `t ↦ t ^ 2 - t ^ 3` has a unique root in `(2 / 3, 1)` for every `k ∈ (0, 4 / 27)`. -/
theorem existsUnique_sub_cube_eq_Ioo_two_thirds_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 4 / 27) :
    ∃! β : ℝ, β ∈ Set.Ioo (2 / 3 : ℝ) 1 ∧ β ^ 2 - β ^ 3 = k := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2 - t ^ 3) (Set.Icc (2 / 3) 1) :=
    ((continuous_pow 2).sub (continuous_pow 3)).continuousOn
  have hmem : k ∈ Set.Icc ((1 : ℝ) ^ 2 - 1 ^ 3) ((2 / 3 : ℝ) ^ 2 - (2 / 3) ^ 3) := by
    norm_num; exact ⟨hk0.le, hk1.le⟩
  obtain ⟨β, hβ_Icc, hβ_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (2 / 3 : ℝ) ≤ 1) hcont hmem
  have hβ0 : 2 / 3 < β := lt_of_le_of_ne hβ_Icc.1 fun h ↦ by
    rw [← h] at hβ_eq; norm_num at hβ_eq; linarith
  have hβ1 : β < 1 := lt_of_le_of_ne hβ_Icc.2 fun h ↦ by rw [h] at hβ_eq; linarith
  refine ⟨β, ⟨⟨hβ0, hβ1⟩, hβ_eq⟩, fun t ⟨ht_Ioo, ht_eq⟩ ↦ ?_⟩
  exact strictAntiOn_sub_cube_Ici_two_thirds.injOn
    ht_Ioo.1.le hβ_Icc.1 (ht_eq.trans hβ_eq.symm)

/-- Canonical unique root `α ∈ (0, 2 / 3)` of `α ^ 2 - α ^ 3 = k` for `k ∈ (0, 4 / 27)`,
guarded to `0` outside `(0, 4 / 27)`. -/
noncomputable def barbaraLowerRoot (k : ℝ) : ℝ :=
  if hk : 0 < k ∧ k < 4 / 27 then
    Classical.choose (existsUnique_sub_cube_eq_Ioo_zero_two_thirds hk.1 hk.2).exists
  else 0

/-- Definitional unfolding of `Real.barbaraLowerRoot`. -/
theorem barbaraLowerRoot_def (k : ℝ) :
    barbaraLowerRoot k =
      if hk : 0 < k ∧ k < 4 / 27 then
        Classical.choose (existsUnique_sub_cube_eq_Ioo_zero_two_thirds hk.1 hk.2).exists
      else 0 := rfl

@[simp, grind =]
theorem barbaraLowerRoot_of_not_mem {k : ℝ} (hk : ¬ (0 < k ∧ k < 4 / 27)) :
    barbaraLowerRoot k = 0 := dite_eq_right hk

/-- Membership and root equation for `Real.barbaraLowerRoot k` when `k ∈ (0, 4 / 27)`. -/
theorem barbaraLowerRoot_spec {k : ℝ} (hk0 : 0 < k) (hk1 : k < 4 / 27) :
    barbaraLowerRoot k ∈ Set.Ioo (0 : ℝ) (2 / 3) ∧
      (barbaraLowerRoot k) ^ 2 - (barbaraLowerRoot k) ^ 3 = k := by
  have h := Classical.choose_spec
    (existsUnique_sub_cube_eq_Ioo_zero_two_thirds hk0 hk1).exists
  simpa only [barbaraLowerRoot_def, dite_eq_left (And.intro hk0 hk1)] using h

/-- `Real.barbaraLowerRoot k` lies in the open interval `(0, 2 / 3)` for `k ∈ (0, 4 / 27)`. -/
theorem barbaraLowerRoot_mem_Ioo {k : ℝ} (hk0 : 0 < k) (hk1 : k < 4 / 27) :
    barbaraLowerRoot k ∈ Set.Ioo (0 : ℝ) (2 / 3) := (barbaraLowerRoot_spec hk0 hk1).1

/-- `Real.barbaraLowerRoot k` satisfies `α ^ 2 - α ^ 3 = k` for `k ∈ (0, 4 / 27)`. -/
theorem barbaraLowerRoot_sq_sub_cube {k : ℝ} (hk0 : 0 < k) (hk1 : k < 4 / 27) :
    (barbaraLowerRoot k) ^ 2 - (barbaraLowerRoot k) ^ 3 = k :=
  (barbaraLowerRoot_spec hk0 hk1).2

/-- Uniqueness characterization of `Real.barbaraLowerRoot k` on `(0, 2 / 3)`. -/
theorem eq_barbaraLowerRoot_iff {k t : ℝ} (hk0 : 0 < k) (hk1 : k < 4 / 27)
    (ht : t ∈ Set.Ioo (0 : ℝ) (2 / 3)) :
    t = barbaraLowerRoot k ↔ t ^ 2 - t ^ 3 = k :=
  ⟨fun h ↦ h ▸ barbaraLowerRoot_sq_sub_cube hk0 hk1, fun h ↦
    (existsUnique_sub_cube_eq_Ioo_zero_two_thirds hk0 hk1).unique
      ⟨ht, h⟩ (barbaraLowerRoot_spec hk0 hk1)⟩

/-- Canonical unique root `β ∈ (2 / 3, 1)` of `β ^ 2 - β ^ 3 = k` for `k ∈ (0, 4 / 27)`,
guarded to `0` outside `(0, 4 / 27)`. -/
noncomputable def barbaraUpperRoot (k : ℝ) : ℝ :=
  if hk : 0 < k ∧ k < 4 / 27 then
    Classical.choose (existsUnique_sub_cube_eq_Ioo_two_thirds_one hk.1 hk.2).exists
  else 0

/-- Definitional unfolding of `Real.barbaraUpperRoot`. -/
theorem barbaraUpperRoot_def (k : ℝ) :
    barbaraUpperRoot k =
      if hk : 0 < k ∧ k < 4 / 27 then
        Classical.choose (existsUnique_sub_cube_eq_Ioo_two_thirds_one hk.1 hk.2).exists
      else 0 := rfl

@[simp, grind =]
theorem barbaraUpperRoot_of_not_mem {k : ℝ} (hk : ¬ (0 < k ∧ k < 4 / 27)) :
    barbaraUpperRoot k = 0 := dite_eq_right hk

/-- Membership and root equation for `Real.barbaraUpperRoot k` when `k ∈ (0, 4 / 27)`. -/
theorem barbaraUpperRoot_spec {k : ℝ} (hk0 : 0 < k) (hk1 : k < 4 / 27) :
    barbaraUpperRoot k ∈ Set.Ioo (2 / 3 : ℝ) 1 ∧
      (barbaraUpperRoot k) ^ 2 - (barbaraUpperRoot k) ^ 3 = k := by
  have h := Classical.choose_spec
    (existsUnique_sub_cube_eq_Ioo_two_thirds_one hk0 hk1).exists
  simpa only [barbaraUpperRoot_def, dite_eq_left (And.intro hk0 hk1)] using h

/-- `Real.barbaraUpperRoot k` lies in the open interval `(2 / 3, 1)` for `k ∈ (0, 4 / 27)`. -/
theorem barbaraUpperRoot_mem_Ioo {k : ℝ} (hk0 : 0 < k) (hk1 : k < 4 / 27) :
    barbaraUpperRoot k ∈ Set.Ioo (2 / 3 : ℝ) 1 := (barbaraUpperRoot_spec hk0 hk1).1

/-- `Real.barbaraUpperRoot k` satisfies `β ^ 2 - β ^ 3 = k` for `k ∈ (0, 4 / 27)`. -/
theorem barbaraUpperRoot_sq_sub_cube {k : ℝ} (hk0 : 0 < k) (hk1 : k < 4 / 27) :
    (barbaraUpperRoot k) ^ 2 - (barbaraUpperRoot k) ^ 3 = k :=
  (barbaraUpperRoot_spec hk0 hk1).2

/-- Uniqueness characterization of `Real.barbaraUpperRoot k` on `(2 / 3, 1)`. -/
theorem eq_barbaraUpperRoot_iff {k t : ℝ} (hk0 : 0 < k) (hk1 : k < 4 / 27)
    (ht : t ∈ Set.Ioo (2 / 3 : ℝ) 1) :
    t = barbaraUpperRoot k ↔ t ^ 2 - t ^ 3 = k :=
  ⟨fun h ↦ h ▸ barbaraUpperRoot_sq_sub_cube hk0 hk1, fun h ↦
    (existsUnique_sub_cube_eq_Ioo_two_thirds_one hk0 hk1).unique
      ⟨ht, h⟩ (barbaraUpperRoot_spec hk0 hk1)⟩

end SubCubeRoots

/-! ### Barbara's (2005) Symmetric Cubic Extremum Theorem -/

section BarbaraTheorem

private lemma barbara_k_mem {P S : ℝ} (hP : 0 < P) (hS : 0 < S) (hPS : P < S ^ 3 / 27) :
    0 < 4 * P / S ^ 3 ∧ 4 * P / S ^ 3 < 4 / 27 := by
  refine ⟨div_pos (by positivity) (pow_pos hS 3), ?_⟩
  rw [div_lt_div_iff₀ (pow_pos hS 3) (by norm_num : (0 : ℝ) < 27)]
  linarith

private lemma barbara_pivot_identity {P S u v w r : ℝ} (hS : 0 < S) (hu : 0 < u)
    (hsum : u + v + w = S) (hprod : u * v * w = P) (hr : r ^ 2 - r ^ 3 = 4 * P / S ^ 3) :
    0 < 1 - (1 - u / S) ∧
      (4 * P / S ^ 3 ≤ (1 - u / S) ^ 2 - (1 - u / S) ^ 3) ∧
      4 * (u * v + v * w + w * u) / S ^ 2 - (4 * r - 3 * r ^ 2) =
        ((1 - u / S) - r) * (2 * (1 - u / S) + r - 2) ^ 2 / (1 - (1 - u / S)) := by
  set t : ℝ := 1 - u / S
  have h1mt : 1 - t = u / S := by dsimp only [t]; ring
  have h1mt_pos : 0 < 1 - t := by rw [h1mt]; exact div_pos hu hS
  have hu_eq : u = S * (1 - t) := by rw [h1mt, mul_div_cancel₀ _ hS.ne']
  have hS1mt : S * (1 - t) ≠ 0 := (mul_pos hS h1mt_pos).ne'
  have hvw_sum : v + w = S * t := by
    have huS : S * (u / S) = u := mul_div_cancel₀ u hS.ne'
    dsimp only [t]
    linarith
  have hvw_mul : v * w = P / (S * (1 - t)) := by
    rw [← hu_eq]; exact eq_div_of_mul_eq hu.ne' (by linarith)
  have hk : 4 * P / S ^ 3 ≤ t ^ 2 - t ^ 3 := by
    have hdiff : 0 ≤ (v - w) ^ 2 := sq_nonneg _
    have hvw_diff : (v - w) ^ 2 = S ^ 2 * (t ^ 2 * (1 - t) - 4 * P / S ^ 3) / (1 - t) := by
      calc (v - w) ^ 2 = (v + w) ^ 2 - 4 * (v * w) := by ring
        _ = (S * t) ^ 2 - 4 * (P / (S * (1 - t))) := by rw [hvw_sum, hvw_mul]
        _ = S ^ 2 * (t ^ 2 * (1 - t) - 4 * P / S ^ 3) / (1 - t) := by
          field_simp [hS.ne', h1mt_pos.ne']
    rw [hvw_diff, div_nonneg_iff] at hdiff
    rcases hdiff with ⟨hnum, _⟩ | ⟨_, hden⟩
    · have hS2 : 0 < S ^ 2 := pow_pos hS 2
      have hsub : 0 ≤ t ^ 2 * (1 - t) - 4 * P / S ^ 3 := nonneg_of_mul_nonneg_right hnum hS2
      linarith
    · exact absurd h1mt_pos hden.not_gt
  have hid : 4 * (u * v + v * w + w * u) / S ^ 2 - (4 * r - 3 * r ^ 2) =
      (t - r) * (2 * t + r - 2) ^ 2 / (1 - t) := by
    have h1 : 4 * (u * v + v * w + w * u) =
        S ^ 2 * (4 * t * (1 - t) + 4 * P / (S ^ 3 * (1 - t))) := by
      have hrew : u * v + v * w + w * u = u * (v + w) + v * w := by ring
      rw [hrew, hu_eq, hvw_sum, hvw_mul]
      field_simp [hS.ne', h1mt_pos.ne']
    rw [h1]
    have hS2 : S ^ 2 ≠ 0 := (pow_pos hS 2).ne'
    have hr' : 4 * P / S ^ 3 = r ^ 2 - r ^ 3 := hr.symm
    have h4P : 4 * P / (S ^ 3 * (1 - t)) = (r ^ 2 - r ^ 3) / (1 - t) := by
      rw [← hr']; field_simp [hS.ne', h1mt_pos.ne']
    rw [mul_div_cancel_left₀ _ hS2, h4P]
    field_simp [h1mt_pos.ne']
    ring
  exact ⟨h1mt_pos, hk, hid⟩

/-- Helper reducing a three-variable triple satisfying `P, S` constraints to a sorted pivot. -/
private lemma barbara_lower_aux {P S u v w : ℝ} (hP : 0 < P) (hS : 0 < S) (hPS : P < S ^ 3 / 27)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (huv : v ≤ u) (huw : w ≤ u)
    (hsum : u + v + w = S) (hprod : u * v * w = P) :
    let α := barbaraLowerRoot (4 * P / S ^ 3)
    1 / 4 * S ^ 2 * (4 * α - 3 * α ^ 2) ≤ u * v + v * w + w * u ∧
      (u * v + v * w + w * u = 1 / 4 * S ^ 2 * (4 * α - 3 * α ^ 2) ↔
        u = S * (1 - α) ∧ v = S * α / 2 ∧ w = S * α / 2) := by
  intro α
  obtain ⟨hk0, hk1⟩ := barbara_k_mem hP hS hPS
  have hα_mem := barbaraLowerRoot_mem_Ioo hk0 hk1
  have hα_eq := barbaraLowerRoot_sq_sub_cube hk0 hk1
  obtain ⟨h1mt, hk_le, hid⟩ := barbara_pivot_identity hS hu hsum hprod hα_eq
  set t : ℝ := 1 - u / S
  have ht_pos : 0 < t := by
    have : t = (v + w) / S := by
      have huS : u = S * (u / S) := (mul_div_cancel₀ u hS.ne').symm
      rw [eq_div_iff hS.ne']
      dsimp only [t]
      linarith
    rw [this]; positivity
  have ht_upper : t ≤ 2 / 3 := by
    have h3u : S ≤ 3 * u := by linarith
    dsimp only [t]; rw [sub_le_iff_le_add]; nlinarith [div_mul_cancel₀ u hS.ne']
  have hα_le_t : α ≤ t := by
    by_contra hlt
    have ht_lt_α : t < α := lt_of_not_ge hlt
    have hmono := strictMonoOn_sub_cube_Icc_zero_two_thirds ⟨ht_pos.le, ht_upper⟩
      ⟨hα_mem.1.le, hα_mem.2.le⟩ ht_lt_α
    linarith
  have hfac_neg : 2 * t + α - 2 < 0 := by linarith [hα_mem.2]
  have hsq_pos : 0 < (2 * t + α - 2) ^ 2 := sq_pos_of_neg hfac_neg
  have hnum_nonneg : 0 ≤ (t - α) * (2 * t + α - 2) ^ 2 / (1 - t) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hα_le_t) hsq_pos.le) h1mt.le
  have hS2 : 0 < S ^ 2 := pow_pos hS 2
  have hle : 1 / 4 * S ^ 2 * (4 * α - 3 * α ^ 2) ≤ u * v + v * w + w * u := by
    have hmul : 4 * (u * v + v * w + w * u) / S ^ 2 - (4 * α - 3 * α ^ 2) ≥ 0 := hid ▸ hnum_nonneg
    nlinarith [div_mul_cancel₀ (4 * (u * v + v * w + w * u)) hS2.ne']
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨hu', hv', hw'⟩ ↦ ?_⟩⟩
  · have hzero : (t - α) * (2 * t + α - 2) ^ 2 / (1 - t) = 0 := by
      rw [← hid, heq]
      field_simp [hS2.ne']; ring
    have htα : t = α := by
      have h1 := (div_eq_zero_iff.mp hzero).resolve_right h1mt.ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hsq_pos.ne')
    have hu' : u = S * (1 - α) := by
      have h1mt_α : 1 - t = 1 - α := by rw [htα]
      dsimp only [t] at h1mt_α
      calc u = (u / S) * S := (div_mul_cancel₀ u hS.ne').symm
        _ = (1 - α) * S := by rw [show u / S = 1 - α by linarith]
        _ = S * (1 - α) := mul_comm _ _
    have hvw_sum : v + w = S * α := by linarith
    have hvw_mul : v * w = (S * α / 2) ^ 2 := by
      have hP_α : P = S ^ 3 * (α ^ 2 * (1 - α)) / 4 := by
        have := hα_eq
        field_simp [(pow_pos hS 3).ne'] at this ⊢; linarith
      have hmul_u : u * (v * w) = u * (S * α / 2) ^ 2 := by
        rw [← mul_assoc, hprod, hP_α, hu']; ring
      exact mul_left_cancel₀ hu.ne' hmul_u
    have hvw_eq : (v - w) ^ 2 = 0 := by
      rw [show (v - w) ^ 2 = (v + w) ^ 2 - 4 * (v * w) by ring, hvw_sum, hvw_mul]
      ring
    have hvw : v = w := sub_eq_zero.mp (sq_eq_zero_iff.mp hvw_eq)
    refine ⟨hu', by linarith, by linarith⟩
  · rw [hu', hv', hw']; ring

private lemma barbara_upper_aux {P S u v w : ℝ} (hP : 0 < P) (hS : 0 < S) (hPS : P < S ^ 3 / 27)
    (hu : 0 < u) (huv : u ≤ v) (huw : u ≤ w)
    (hsum : u + v + w = S) (hprod : u * v * w = P) :
    let β := barbaraUpperRoot (4 * P / S ^ 3)
    u * v + v * w + w * u ≤ 1 / 4 * S ^ 2 * (4 * β - 3 * β ^ 2) ∧
      (u * v + v * w + w * u = 1 / 4 * S ^ 2 * (4 * β - 3 * β ^ 2) ↔
        u = S * (1 - β) ∧ v = S * β / 2 ∧ w = S * β / 2) := by
  intro β
  obtain ⟨hk0, hk1⟩ := barbara_k_mem hP hS hPS
  have hβ_mem := barbaraUpperRoot_mem_Ioo hk0 hk1
  have hβ_eq := barbaraUpperRoot_sq_sub_cube hk0 hk1
  obtain ⟨h1mt, hk_le, hid⟩ := barbara_pivot_identity hS hu hsum hprod hβ_eq
  set t : ℝ := 1 - u / S
  have ht_lower : 2 / 3 ≤ t := by
    have h3u : 3 * u ≤ S := by linarith
    dsimp only [t]; rw [le_sub_iff_add_le]; nlinarith [div_mul_cancel₀ u hS.ne']
  have ht_le_β : t ≤ β := by
    by_contra hlt
    have hβ_lt_t : β < t := lt_of_not_ge hlt
    have hanti := strictAntiOn_sub_cube_Ici_two_thirds hβ_mem.1.le ht_lower hβ_lt_t
    linarith
  have hfac_pos : 0 < 2 * t + β - 2 := by linarith [hβ_mem.1]
  have hsq_pos : 0 < (2 * t + β - 2) ^ 2 := sq_pos_of_pos hfac_pos
  have hnum_nonpos : (t - β) * (2 * t + β - 2) ^ 2 / (1 - t) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht_le_β)
      hsq_pos.le) h1mt.le
  have hS2 : 0 < S ^ 2 := pow_pos hS 2
  have hle : u * v + v * w + w * u ≤ 1 / 4 * S ^ 2 * (4 * β - 3 * β ^ 2) := by
    have hmul : 4 * (u * v + v * w + w * u) / S ^ 2 - (4 * β - 3 * β ^ 2) ≤ 0 := hid ▸ hnum_nonpos
    nlinarith [div_mul_cancel₀ (4 * (u * v + v * w + w * u)) hS2.ne']
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨hu', hv', hw'⟩ ↦ ?_⟩⟩
  · have hzero : (t - β) * (2 * t + β - 2) ^ 2 / (1 - t) = 0 := by
      rw [← hid, heq]
      field_simp [hS2.ne']; ring
    have htβ : t = β := by
      have h1 := (div_eq_zero_iff.mp hzero).resolve_right h1mt.ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hsq_pos.ne')
    have hu' : u = S * (1 - β) := by
      have h1mt_β : 1 - t = 1 - β := by rw [htβ]
      dsimp only [t] at h1mt_β
      calc u = (u / S) * S := (div_mul_cancel₀ u hS.ne').symm
        _ = (1 - β) * S := by rw [show u / S = 1 - β by linarith]
        _ = S * (1 - β) := mul_comm _ _
    have hvw_sum : v + w = S * β := by linarith
    have hvw_mul : v * w = (S * β / 2) ^ 2 := by
      have hP_β : P = S ^ 3 * (β ^ 2 * (1 - β)) / 4 := by
        have := hβ_eq
        field_simp [(pow_pos hS 3).ne'] at this ⊢; linarith
      have hmul_u : u * (v * w) = u * (S * β / 2) ^ 2 := by
        rw [← mul_assoc, hprod, hP_β, hu']; ring
      exact mul_left_cancel₀ hu.ne' hmul_u
    have hvw_eq : (v - w) ^ 2 = 0 := by
      rw [show (v - w) ^ 2 = (v + w) ^ 2 - 4 * (v * w) by ring, hvw_sum, hvw_mul]
      ring
    have hvw : v = w := sub_eq_zero.mp (sq_eq_zero_iff.mp hvw_eq)
    refine ⟨hu', by linarith, by linarith⟩
  · rw [hu', hv', hw']; ring

/-- **Barbara's (2005) Theorem** (two-sided bounds): for `P, S > 0` with `P < S ^ 3 / 27` and
any positive `x, y, z` satisfying `x + y + z = S` and `x * y * z = P`, with
`α = barbaraLowerRoot (4 * P / S ^ 3) ∈ (0, 2 / 3)` and
`β = barbaraUpperRoot (4 * P / S ^ 3) ∈ (2 / 3, 1)`, one has `x * y + y * z + z * x` inside
`[1 / 4 * S ^ 2 * (4 * α - 3 * α ^ 2), 1 / 4 * S ^ 2 * (4 * β - 3 * β ^ 2)]`. -/
theorem sum_mul_pair_mem_Icc_barbara {P S x y z : ℝ} (hP : 0 < P) (hS : 0 < S)
    (hPS : P < S ^ 3 / 27) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hsum : x + y + z = S) (hprod : x * y * z = P) :
    let α := barbaraLowerRoot (4 * P / S ^ 3)
    let β := barbaraUpperRoot (4 * P / S ^ 3)
    1 / 4 * S ^ 2 * (4 * α - 3 * α ^ 2) ≤ x * y + y * z + z * x ∧
      x * y + y * z + z * x ≤ 1 / 4 * S ^ 2 * (4 * β - 3 * β ^ 2) := by
  have hlo : 1 / 4 * S ^ 2 * (4 * barbaraLowerRoot (4 * P / S ^ 3) -
      3 * barbaraLowerRoot (4 * P / S ^ 3) ^ 2) ≤ x * y + y * z + z * x := by
    rcases le_total y x with hyx | hxy
    · rcases le_total z x with hzx | hxz
      · exact (barbara_lower_aux hP hS hPS hx hy hz hyx hzx hsum hprod).1
      · simpa only [show z * x + x * y + y * z = x * y + y * z + z * x by ring] using
          (barbara_lower_aux hP hS hPS hz hx hy hxz (hyx.trans hxz) (by linarith)
            (by linear_combination hprod)).1
    · rcases le_total z y with hzy | hyz
      · simpa only [show y * z + z * x + x * y = x * y + y * z + z * x by ring] using
          (barbara_lower_aux hP hS hPS hy hz hx hzy hxy (by linarith)
            (by linear_combination hprod)).1
      · simpa only [show z * x + x * y + y * z = x * y + y * z + z * x by ring] using
          (barbara_lower_aux hP hS hPS hz hx hy (hxy.trans hyz) hyz (by linarith)
            (by linear_combination hprod)).1
  have hhi : x * y + y * z + z * x ≤ 1 / 4 * S ^ 2 * (4 * barbaraUpperRoot (4 * P / S ^ 3) -
      3 * barbaraUpperRoot (4 * P / S ^ 3) ^ 2) := by
    rcases le_total x y with hxy | hyx
    · rcases le_total x z with hxz | hzx
      · exact (barbara_upper_aux hP hS hPS hx hxy hxz hsum hprod).1
      · simpa only [show z * x + x * y + y * z = x * y + y * z + z * x by ring] using
          (barbara_upper_aux hP hS hPS hz hzx (hzx.trans hxy) (by linarith)
            (by linear_combination hprod)).1
    · rcases le_total y z with hyz | hzy
      · simpa only [show y * z + z * x + x * y = x * y + y * z + z * x by ring] using
          (barbara_upper_aux hP hS hPS hy hyz hyx (by linarith)
            (by linear_combination hprod)).1
      · simpa only [show z * x + x * y + y * z = x * y + y * z + z * x by ring] using
          (barbara_upper_aux hP hS hPS hz (hzy.trans hyx) hzy (by linarith)
            (by linear_combination hprod)).1
  exact ⟨hlo, hhi⟩

/-- **Barbara's (2005) Theorem** (lower equality characterization): equality holds in the lower
bound iff `(x, y, z)` is a permutation of `(S * α / 2, S * α / 2, S * (1 - α))`. -/
theorem sum_mul_pair_eq_lower_iff_barbara {P S x y z : ℝ} (hP : 0 < P) (hS : 0 < S)
    (hPS : P < S ^ 3 / 27) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hsum : x + y + z = S) (hprod : x * y * z = P) :
    let α := barbaraLowerRoot (4 * P / S ^ 3)
    x * y + y * z + z * x = 1 / 4 * S ^ 2 * (4 * α - 3 * α ^ 2) ↔
      (x = S * (1 - α) ∧ y = S * α / 2 ∧ z = S * α / 2) ∨
        (x = S * α / 2 ∧ y = S * (1 - α) ∧ z = S * α / 2) ∨
        (x = S * α / 2 ∧ y = S * α / 2 ∧ z = S * (1 - α)) := by
  intro α
  constructor
  · intro heq
    rcases le_total y x with hyx | hxy
    · rcases le_total z x with hzx | hxz
      · exact Or.inl ((barbara_lower_aux hP hS hPS hx hy hz hyx hzx hsum hprod).2.mp heq)
      · have hz' := (barbara_lower_aux hP hS hPS hz hx hy hxz (hyx.trans hxz) (by linarith)
          (by linear_combination hprod)).2.mp (by linear_combination heq)
        exact Or.inr (Or.inr ⟨hz'.2.1, hz'.2.2, hz'.1⟩)
    · rcases le_total z y with hzy | hyz
      · have hy' := (barbara_lower_aux hP hS hPS hy hz hx hzy hxy (by linarith)
          (by linear_combination hprod)).2.mp (by linear_combination heq)
        exact Or.inr (Or.inl ⟨hy'.2.2, hy'.1, hy'.2.1⟩)
      · have hz' := (barbara_lower_aux hP hS hPS hz hx hy (hxy.trans hyz) hyz (by linarith)
          (by linear_combination hprod)).2.mp (by linear_combination heq)
        exact Or.inr (Or.inr ⟨hz'.2.1, hz'.2.2, hz'.1⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> ring

/-- **Barbara's (2005) Theorem** (upper equality characterization): equality holds in the upper
bound iff `(x, y, z)` is a permutation of `(S * β / 2, S * β / 2, S * (1 - β))`. -/
theorem sum_mul_pair_eq_upper_iff_barbara {P S x y z : ℝ} (hP : 0 < P) (hS : 0 < S)
    (hPS : P < S ^ 3 / 27) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hsum : x + y + z = S) (hprod : x * y * z = P) :
    let β := barbaraUpperRoot (4 * P / S ^ 3)
    x * y + y * z + z * x = 1 / 4 * S ^ 2 * (4 * β - 3 * β ^ 2) ↔
      (x = S * (1 - β) ∧ y = S * β / 2 ∧ z = S * β / 2) ∨
        (x = S * β / 2 ∧ y = S * (1 - β) ∧ z = S * β / 2) ∨
        (x = S * β / 2 ∧ y = S * β / 2 ∧ z = S * (1 - β)) := by
  intro β
  constructor
  · intro heq
    rcases le_total x y with hxy | hyx
    · rcases le_total x z with hxz | hzx
      · exact Or.inl ((barbara_upper_aux hP hS hPS hx hxy hxz hsum hprod).2.mp heq)
      · have hz' := (barbara_upper_aux hP hS hPS hz hzx (hzx.trans hxy) (by linarith)
          (by linear_combination hprod)).2.mp (by linear_combination heq)
        exact Or.inr (Or.inr ⟨hz'.2.1, hz'.2.2, hz'.1⟩)
    · rcases le_total y z with hyz | hzy
      · have hy' := (barbara_upper_aux hP hS hPS hy hyz hyx (by linarith)
          (by linear_combination hprod)).2.mp (by linear_combination heq)
        exact Or.inr (Or.inl ⟨hy'.2.2, hy'.1, hy'.2.1⟩)
      · have hz' := (barbara_upper_aux hP hS hPS hz (hzy.trans hyx) hzy (by linarith)
          (by linear_combination hprod)).2.mp (by linear_combination heq)
        exact Or.inr (Or.inr ⟨hz'.2.1, hz'.2.2, hz'.1⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> ring

/-- Canonical lower extremizer triple `(S * (1 - α), S * α / 2, S * α / 2)` for fixed `P, S`
with `P < S ^ 3 / 27`: all components are positive, strictly ordered (`S * α / 2 < S * (1 - α)`),
and achieve the prescribed sum, product, and minimum pairwise sum. -/
theorem barbara_lower_triplet {P S : ℝ} (hP : 0 < P) (hS : 0 < S) (hPS : P < S ^ 3 / 27) :
    let α := barbaraLowerRoot (4 * P / S ^ 3)
    0 < S * (1 - α) ∧ 0 < S * α / 2 ∧ S * α / 2 < S * (1 - α) ∧
      S * (1 - α) + S * α / 2 + S * α / 2 = S ∧
      S * (1 - α) * (S * α / 2) * (S * α / 2) = P ∧
      S * (1 - α) * (S * α / 2) + S * α / 2 * (S * α / 2) + S * α / 2 * (S * (1 - α)) =
        1 / 4 * S ^ 2 * (4 * α - 3 * α ^ 2) := by
  intro α
  obtain ⟨hk0, hk1⟩ := barbara_k_mem hP hS hPS
  have hα := barbaraLowerRoot_mem_Ioo hk0 hk1
  have hα_eq := barbaraLowerRoot_sq_sub_cube hk0 hk1
  have hP_eq : S ^ 3 * (α ^ 2 - α ^ 3) / 4 = P := by
    rw [hα_eq]; field_simp [(pow_pos hS 3).ne']
  refine ⟨mul_pos hS (by linarith [hα.2]), div_pos (mul_pos hS hα.1) two_pos, ?_, by ring, ?_,
    by ring⟩
  · nlinarith [hα.2]
  · linear_combination hP_eq

/-- Canonical upper extremizer triple `(S * (1 - β), S * β / 2, S * β / 2)` for fixed `P, S`
with `P < S ^ 3 / 27`: all components are positive, strictly ordered (`S * (1 - β) < S * β / 2`),
and achieve the prescribed sum, product, and maximum pairwise sum. -/
theorem barbara_upper_triplet {P S : ℝ} (hP : 0 < P) (hS : 0 < S) (hPS : P < S ^ 3 / 27) :
    let β := barbaraUpperRoot (4 * P / S ^ 3)
    0 < S * (1 - β) ∧ 0 < S * β / 2 ∧ S * (1 - β) < S * β / 2 ∧
      S * (1 - β) + S * β / 2 + S * β / 2 = S ∧
      S * (1 - β) * (S * β / 2) * (S * β / 2) = P ∧
      S * (1 - β) * (S * β / 2) + S * β / 2 * (S * β / 2) + S * β / 2 * (S * (1 - β)) =
        1 / 4 * S ^ 2 * (4 * β - 3 * β ^ 2) := by
  intro β
  obtain ⟨hk0, hk1⟩ := barbara_k_mem hP hS hPS
  have hβ := barbaraUpperRoot_mem_Ioo hk0 hk1
  have hβ_eq := barbaraUpperRoot_sq_sub_cube hk0 hk1
  have hP_eq : S ^ 3 * (β ^ 2 - β ^ 3) / 4 = P := by
    rw [hβ_eq]; field_simp [(pow_pos hS 3).ne']
  refine ⟨mul_pos hS (by linarith [hβ.2]), div_pos (mul_pos hS (by linarith [hβ.1])) two_pos, ?_,
    by ring, ?_, by ring⟩
  · nlinarith [hβ.1]
  · linear_combination hP_eq

/-- Concrete non-vacuity and sharpness witness (`S = 6`, `P = 6`, `(1, 2, 3)`): both bounds in
Barbara's theorem are attained on distinct extremizers and separate `(1, 2, 3)` strictly from
the two symmetric extrema (`α < 2 / 3 < β`). -/
theorem barbara_strict_gap_witness :
    let α := barbaraLowerRoot (4 * 6 / (6 : ℝ) ^ 3)
    let β := barbaraUpperRoot (4 * 6 / (6 : ℝ) ^ 3)
    α < 2 / 3 ∧ 2 / 3 < β ∧
      1 / 4 * (6 : ℝ) ^ 2 * (4 * α - 3 * α ^ 2) < 1 * 2 + 2 * 3 + 3 * 1 ∧
      1 * 2 + 2 * 3 + 3 * 1 < 1 / 4 * (6 : ℝ) ^ 2 * (4 * β - 3 * β ^ 2) := by
  intro α β
  have hk0 : (0 : ℝ) < 4 * 6 / (6 : ℝ) ^ 3 := by norm_num
  have hk1 : 4 * (6 : ℝ) / (6 : ℝ) ^ 3 < 4 / 27 := by norm_num
  have hα := barbaraLowerRoot_mem_Ioo hk0 hk1
  have hβ := barbaraUpperRoot_mem_Ioo hk0 hk1
  have hbounds := sum_mul_pair_mem_Icc_barbara (P := 6) (S := 6) (x := 1) (y := 2) (z := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hne_lo : (1 : ℝ) * 2 + 2 * 3 + 3 * 1 ≠ 1 / 4 * 6 ^ 2 * (4 * α - 3 * α ^ 2) := by
    intro heq
    rcases (sum_mul_pair_eq_lower_iff_barbara (P := 6) (S := 6) (x := 1) (y := 2) (z := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mp heq with h | h | h <;> linarith
  have hne_hi : (1 : ℝ) * 2 + 2 * 3 + 3 * 1 ≠ 1 / 4 * 6 ^ 2 * (4 * β - 3 * β ^ 2) := by
    intro heq
    rcases (sum_mul_pair_eq_upper_iff_barbara (P := 6) (S := 6) (x := 1) (y := 2) (z := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mp heq with h | h | h <;> linarith
  exact ⟨hα.2, hβ.1, hbounds.1.lt_of_ne' hne_lo, hbounds.2.lt_of_ne hne_hi⟩

end BarbaraTheorem

end Real
