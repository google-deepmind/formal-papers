/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Canonical Fréchet Metrics and Linear Isometry Characterizations

This module develops the two canonical translation-invariant metrics induced by a countable
(typically monotone) sequence of seminorms `p : ℕ → Seminorm 𝕜 E`:
\[
  d_{\min}(x, y) = \sum_{k=0}^\infty 2^{-(k+1)} \min\bigl(1, p_k(x - y)\bigr),
  \qquad
  d_{\mathrm{quot}}(x, y) = \sum_{k=0}^\infty 2^{-(k+1)} \frac{p_k(x - y)}{1 + p_k(x - y)},
\]
their `1`-indexed variants (`frechetMinDistOne` and `frechetQuotDistOne` on `ℕ+`), compatibility
with `WithSeminorms`, `T2Space`/`T1Space`, uniformities, convergence filters, and `IsFrechetSpace`,
together with elementary proofs under standard Lean axioms of both Fréchet linear isometry
theorems over `[RCLike 𝕜]`.

## Main declarations

- `Seminorm.frechetMinDist`, `Seminorm.frechetQuotDist`, `Seminorm.frechetMinDist_def`,
  `Seminorm.frechetQuotDist_def`: the two canonical dyadic-weighted Fréchet distances and their
  definitional unfoldings.
- `Seminorm.frechetMinDist_self`, `Seminorm.frechetQuotDist_self`,
  `Seminorm.frechetMinDist_comm`, `Seminorm.frechetQuotDist_comm`,
  `Seminorm.frechetMinDist_nonneg`, `Seminorm.frechetQuotDist_nonneg`,
  `Seminorm.frechetMinDist_triangle`, `Seminorm.frechetQuotDist_triangle`,
  `Seminorm.frechetMinDist_eq_zero_iff`, `Seminorm.frechetQuotDist_eq_zero_iff`:
  pseudometric axioms, upper bounds, translation invariance, and kernel characterizations.
- `Seminorm.frechetMinDist_eq_zero_iff_eq`, `Seminorm.frechetQuotDist_eq_zero_iff_eq`,
  `Seminorm.hasBasis_nhds_frechetMinDist`, `Seminorm.hasBasis_nhds_frechetQuotDist`,
  `Seminorm.tendsto_frechetMinDist_iff`, `Seminorm.tendsto_frechetQuotDist_iff`,
  `Seminorm.uniformity_eq_frechetMinDist`, `Seminorm.uniformity_eq_frechetQuotDist`,
  `Seminorm.frechetMinMetricSpace`, `Seminorm.frechetQuotMetricSpace`,
  `Seminorm.exists_monotone_frechetMetrics_of_isFrechetSpace`:
  Hausdorff separation, neighborhood/filter convergence equivalence, uniformity identification,
  compatible `MetricSpace` structures, and complete Fréchet space realization.
- `Seminorm.isometry_frechetMinDist_iff`, `Seminorm.frechetMinDistOne`,
  `Seminorm.frechetMinDistOne_def`, `Seminorm.frechetMinDistOne_eq_frechetMinDist`,
  `Seminorm.isometry_frechetMinDistOne_iff`: the **First Fréchet Isometry Theorem** in both
  `0`-indexed (`ℕ`) and `1`-indexed (`ℕ+`) forms.
- `Seminorm.isometry_frechetQuotDist_iff`, `Seminorm.frechetQuotDistOne`,
  `Seminorm.frechetQuotDistOne_def`, `Seminorm.frechetQuotDistOne_eq_frechetQuotDist`,
  `Seminorm.isometry_frechetQuotDistOne_iff`: the **Second Fréchet Isometry Theorem** proved
  under standard Lean axioms via asymptotic moment matching and dyadic-weighted antitone
  uniqueness.
- `Seminorm.frechetMetric_euclideanSpace_fin_two_witness`,
  `Seminorm.frechetMetric_double_id_not_isometry_witness`,
  `Seminorm.frechetMetric_coordSwap_sharpness_witness`: concrete nontrivial positive and
  negative witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* I. Chalendar, L. Oger, J. R. Partington, *Linear isometries of Hol(D)*, arXiv:2402.14671
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped NNReal Uniformity

namespace Seminorm

/-! ### Auxiliary geometric series and monotone real inequalities -/

private theorem summable_inv_two_pow_succ :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) := by
  simpa only [pow_succ'] using
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left (2 : ℝ)⁻¹

private theorem tsum_inv_two_pow_succ :
    ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) = 1 := by
  have hgeom : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k = 2 := by
    simpa only [one_div] using tsum_geometric_two
  calc
    ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1)
        = ∑' k : ℕ, (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k := by simp only [pow_succ']
    _ = (2 : ℝ)⁻¹ * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k := tsum_mul_left
    _ = (2 : ℝ)⁻¹ * 2 := by rw [hgeom]
    _ = 1 := by norm_num

private theorem min_one_le_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a + b) :
    min 1 c ≤ min 1 a + min 1 b := by
  by_cases ha1 : 1 ≤ a
  · calc
      min 1 c ≤ 1 := min_le_left 1 c
      _ = min 1 a := (min_eq_left ha1).symm
      _ ≤ min 1 a + min 1 b := le_add_of_nonneg_right (le_min zero_le_one hb)
  · by_cases hb1 : 1 ≤ b
    · calc
        min 1 c ≤ 1 := min_le_left 1 c
        _ = min 1 b := (min_eq_left hb1).symm
        _ ≤ min 1 a + min 1 b := le_add_of_nonneg_left (le_min zero_le_one ha)
    · push Not at ha1 hb1
      rw [min_eq_right ha1.le, min_eq_right hb1.le]
      exact (min_le_right 1 c).trans hc

private theorem div_one_add_le_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcab : c ≤ a + b) : c / (1 + c) ≤ a / (1 + a) + b / (1 + b) := by
  have h1 : c / (1 + c) ≤ (a + b) / (1 + (a + b)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h2 : a / (1 + (a + b)) ≤ a / (1 + a) :=
    div_le_div_of_nonneg_left ha (by linarith) (by linarith)
  have h3 : b / (1 + (a + b)) ≤ b / (1 + b) :=
    div_le_div_of_nonneg_left hb (by linarith) (by linarith)
  calc
    c / (1 + c) ≤ (a + b) / (1 + (a + b)) := h1
    _ = a / (1 + (a + b)) + b / (1 + (a + b)) := add_div a b (1 + (a + b))
    _ ≤ a / (1 + a) + b / (1 + b) := add_le_add h2 h3

private theorem div_one_add_le_min_one {t : ℝ} (ht : 0 ≤ t) : t / (1 + t) ≤ min 1 t :=
  le_min ((div_le_one (by linarith)).2 (by linarith)) (div_le_self ht (by linarith))

/-! ### Canonical Fréchet metrics and pseudometric properties -/

section MetricDefs

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The canonical min-truncated Fréchet distance induced by a sequence of seminorms
`p : ℕ → Seminorm 𝕜 E`:
`∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (p k (x - y))`. -/
noncomputable def frechetMinDist (p : ℕ → Seminorm 𝕜 E) (x y : E) : ℝ :=
  ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (p k (x - y))

/-- Definitional unfolding of `Seminorm.frechetMinDist`. -/
theorem frechetMinDist_def (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetMinDist p x y = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (p k (x - y)) :=
  rfl

/-- The canonical quotient-saturated Fréchet distance induced by a sequence of seminorms
`p : ℕ → Seminorm 𝕜 E`:
`∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * (p k (x - y) / (1 + p k (x - y)))`. -/
noncomputable def frechetQuotDist (p : ℕ → Seminorm 𝕜 E) (x y : E) : ℝ :=
  ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * (p k (x - y) / (1 + p k (x - y)))

/-- Definitional unfolding of `Seminorm.frechetQuotDist`. -/
theorem frechetQuotDist_def (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetQuotDist p x y = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * (p k (x - y) / (1 + p k (x - y))) :=
  rfl

/-- Summability of the defining series of `Seminorm.frechetMinDist`. -/
theorem summable_frechetMinDist (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (p k (x - y)) := by
  refine summable_inv_two_pow_succ.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · exact mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg (p k) _))
  · exact mul_le_of_le_one_right (by positivity) (min_le_left 1 _)

/-- Summability of the defining series of `Seminorm.frechetQuotDist`. -/
theorem summable_frechetQuotDist (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * (p k (x - y) / (1 + p k (x - y))) := by
  refine summable_inv_two_pow_succ.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · have hk : 0 ≤ p k (x - y) := apply_nonneg (p k) _
    exact mul_nonneg (by positivity) (div_nonneg hk (by linarith))
  · have hk : 0 ≤ p k (x - y) := apply_nonneg (p k) _
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))

/-- Self-distance vanishes for `Seminorm.frechetMinDist`. -/
@[simp, grind =]
theorem frechetMinDist_self (p : ℕ → Seminorm 𝕜 E) (x : E) :
    frechetMinDist p x x = 0 := by simp [frechetMinDist_def]

/-- Self-distance vanishes for `Seminorm.frechetQuotDist`. -/
@[simp, grind =]
theorem frechetQuotDist_self (p : ℕ → Seminorm 𝕜 E) (x : E) :
    frechetQuotDist p x x = 0 := by simp [frechetQuotDist_def]

/-- Symmetry of `Seminorm.frechetMinDist`. -/
theorem frechetMinDist_comm (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetMinDist p x y = frechetMinDist p y x := by simp only [frechetMinDist_def, map_sub_rev]

/-- Symmetry of `Seminorm.frechetQuotDist`. -/
theorem frechetQuotDist_comm (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetQuotDist p x y = frechetQuotDist p y x := by simp only [frechetQuotDist_def, map_sub_rev]

/-- Nonnegativity of `Seminorm.frechetMinDist`. -/
theorem frechetMinDist_nonneg (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    0 ≤ frechetMinDist p x y :=
  tsum_nonneg fun k ↦ mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg (p k) _))

/-- Nonnegativity of `Seminorm.frechetQuotDist`. -/
theorem frechetQuotDist_nonneg (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    0 ≤ frechetQuotDist p x y :=
  tsum_nonneg fun k ↦ mul_nonneg (by positivity)
    (div_nonneg (apply_nonneg (p k) _) (by linarith [apply_nonneg (p k) (x - y)]))

/-- Universal upper bound `frechetMinDist p x y ≤ 1`. -/
theorem frechetMinDist_le_one (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetMinDist p x y ≤ 1 := by
  calc
    frechetMinDist p x y ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) :=
      (summable_frechetMinDist p x y).tsum_le_tsum
        (fun k ↦ mul_le_of_le_one_right (by positivity) (min_le_left 1 _))
        summable_inv_two_pow_succ
    _ = 1 := tsum_inv_two_pow_succ

/-- Pointwise comparison `frechetQuotDist p x y ≤ frechetMinDist p x y`. -/
theorem frechetQuotDist_le_frechetMinDist (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetQuotDist p x y ≤ frechetMinDist p x y := by
  refine (summable_frechetQuotDist p x y).tsum_le_tsum (fun k ↦ ?_)
    (summable_frechetMinDist p x y)
  exact mul_le_mul_of_nonneg_left (div_one_add_le_min_one (apply_nonneg (p k) _)) (by positivity)

/-- Strict upper bound `frechetQuotDist p x y < 1`. -/
theorem frechetQuotDist_lt_one (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetQuotDist p x y < 1 := by
  calc
    frechetQuotDist p x y < ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) := by
      refine (summable_frechetQuotDist p x y).tsum_lt_tsum ?_ ?_ summable_inv_two_pow_succ (i := 0)
      · intro k
        have hk : 0 ≤ p k (x - y) := apply_nonneg (p k) _
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
      · have hk0 : 0 ≤ p 0 (x - y) := apply_nonneg (p 0) _
        have hlt : p 0 (x - y) / (1 + p 0 (x - y)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        exact mul_lt_of_lt_one_right (by positivity) hlt
    _ = 1 := tsum_inv_two_pow_succ

/-- Right translation invariance of `Seminorm.frechetMinDist`. -/
theorem frechetMinDist_add_right (p : ℕ → Seminorm 𝕜 E) (x y z : E) :
    frechetMinDist p (x + z) (y + z) = frechetMinDist p x y := by
  simp only [frechetMinDist_def, add_sub_add_right_eq_sub]

/-- Right translation invariance of `Seminorm.frechetQuotDist`. -/
theorem frechetQuotDist_add_right (p : ℕ → Seminorm 𝕜 E) (x y z : E) :
    frechetQuotDist p (x + z) (y + z) = frechetQuotDist p x y := by
  simp only [frechetQuotDist_def, add_sub_add_right_eq_sub]

/-- Triangle inequality for `Seminorm.frechetMinDist`. -/
theorem frechetMinDist_triangle (p : ℕ → Seminorm 𝕜 E) (x y z : E) :
    frechetMinDist p x z ≤ frechetMinDist p x y + frechetMinDist p y z := by
  rw [frechetMinDist_def, frechetMinDist_def, frechetMinDist_def,
    ← (summable_frechetMinDist p x y).tsum_add (summable_frechetMinDist p y z)]
  refine (summable_frechetMinDist p x z).tsum_le_tsum (fun k ↦ ?_)
    ((summable_frechetMinDist p x y).add (summable_frechetMinDist p y z))
  have htri : p k (x - z) ≤ p k (x - y) + p k (y - z) := by
    simpa only [sub_add_sub_cancel] using map_add_le_add (p k) (x - y) (y - z)
  have hmin := min_one_le_add (apply_nonneg (p k) _) (apply_nonneg (p k) _) htri
  simpa only [mul_add] using
    mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1))

/-- Triangle inequality for `Seminorm.frechetQuotDist`. -/
theorem frechetQuotDist_triangle (p : ℕ → Seminorm 𝕜 E) (x y z : E) :
    frechetQuotDist p x z ≤ frechetQuotDist p x y + frechetQuotDist p y z := by
  rw [frechetQuotDist_def, frechetQuotDist_def, frechetQuotDist_def,
    ← (summable_frechetQuotDist p x y).tsum_add (summable_frechetQuotDist p y z)]
  refine (summable_frechetQuotDist p x z).tsum_le_tsum (fun k ↦ ?_)
    ((summable_frechetQuotDist p x y).add (summable_frechetQuotDist p y z))
  have htri : p k (x - z) ≤ p k (x - y) + p k (y - z) := by
    simpa only [sub_add_sub_cancel] using map_add_le_add (p k) (x - y) (y - z)
  have hq :=
    div_one_add_le_add (apply_nonneg (p k) _) (apply_nonneg (p k) _) (apply_nonneg (p k) _) htri
  simpa only [mul_add] using
    mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1))

/-- Single-term lower bound for `Seminorm.frechetMinDist`. -/
theorem inv_two_pow_mul_min_le_frechetMinDist (p : ℕ → Seminorm 𝕜 E) (x y : E) (k : ℕ) :
    (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (p k (x - y)) ≤ frechetMinDist p x y :=
  (summable_frechetMinDist p x y).le_tsum k fun j _ ↦
    mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg (p j) _))

/-- Single-term lower bound for `Seminorm.frechetQuotDist`. -/
theorem inv_two_pow_mul_quot_le_frechetQuotDist (p : ℕ → Seminorm 𝕜 E) (x y : E) (k : ℕ) :
    (2 : ℝ)⁻¹ ^ (k + 1) * (p k (x - y) / (1 + p k (x - y))) ≤ frechetQuotDist p x y :=
  (summable_frechetQuotDist p x y).le_tsum k fun j _ ↦
    mul_nonneg (by positivity)
      (div_nonneg (apply_nonneg (p j) _) (by linarith [apply_nonneg (p j) (x - y)]))

/-- Vanishing of `Seminorm.frechetMinDist` characterizes simultaneous vanishing of all seminorms
`p k (x - y)`. -/
theorem frechetMinDist_eq_zero_iff (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetMinDist p x y = 0 ↔ ∀ k : ℕ, p k (x - y) = 0 := by
  constructor
  · intro h k
    have hle : (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (p k (x - y)) ≤ 0 :=
      (inv_two_pow_mul_min_le_frechetMinDist p x y k).trans h.le
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (p k (x - y)) :=
      mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg (p k) _))
    have h0 : min 1 (p k (x - y)) = 0 :=
      (mul_eq_zero.mp (le_antisymm hle hnn)).resolve_left (by positivity)
    rcases min_eq_iff.mp h0 with h1 | h2
    · exact absurd h1.1 one_ne_zero
    · exact h2.1
  · intro h
    simp [frechetMinDist_def, h]

/-- Vanishing of `Seminorm.frechetQuotDist` characterizes simultaneous vanishing of all seminorms
`p k (x - y)`. -/
theorem frechetQuotDist_eq_zero_iff (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetQuotDist p x y = 0 ↔ ∀ k : ℕ, p k (x - y) = 0 := by
  constructor
  · intro h k
    have hle : (2 : ℝ)⁻¹ ^ (k + 1) * (p k (x - y) / (1 + p k (x - y))) ≤ 0 :=
      (inv_two_pow_mul_quot_le_frechetQuotDist p x y k).trans h.le
    have hk : 0 ≤ p k (x - y) := apply_nonneg (p k) _
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ (k + 1) * (p k (x - y) / (1 + p k (x - y))) :=
      mul_nonneg (by positivity) (div_nonneg hk (by linarith))
    have hq0 : p k (x - y) / (1 + p k (x - y)) = 0 :=
      (mul_eq_zero.mp (le_antisymm hle hnn)).resolve_left (by positivity)
    exact (div_eq_zero_iff.mp hq0).resolve_right (by linarith)
  · intro h
    simp [frechetQuotDist_def, h]

/-- `frechetMinDist` and `frechetQuotDist` share the exact same zero locus. -/
theorem frechetMinDist_eq_zero_iff_frechetQuotDist_eq_zero (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetMinDist p x y = 0 ↔ frechetQuotDist p x y = 0 := by
  rw [frechetMinDist_eq_zero_iff, frechetQuotDist_eq_zero_iff]

/-- Reduction of `frechetMinDist` isometry for a linear map `T` to distance from `0`. -/
theorem frechetMinDist_map_zero_iff_isometry (p : ℕ → Seminorm 𝕜 E) (T : E →ₗ[𝕜] E) :
    (∀ x y : E, frechetMinDist p (T x) (T y) = frechetMinDist p x y) ↔
      ∀ x : E, frechetMinDist p (T x) 0 = frechetMinDist p x 0 := by
  constructor
  · intro h x
    simpa only [map_zero] using h x 0
  · intro h x y
    have hxy := h (x - y)
    simpa only [frechetMinDist_def, map_sub, sub_zero] using hxy

/-- Reduction of `frechetQuotDist` isometry for a linear map `T` to distance from `0`. -/
theorem frechetQuotDist_map_zero_iff_isometry (p : ℕ → Seminorm 𝕜 E) (T : E →ₗ[𝕜] E) :
    (∀ x y : E, frechetQuotDist p (T x) (T y) = frechetQuotDist p x y) ↔
      ∀ x : E, frechetQuotDist p (T x) 0 = frechetQuotDist p x 0 := by
  constructor
  · intro h x
    simpa only [map_zero] using h x 0
  · intro h x y
    have hxy := h (x - y)
    simpa only [frechetQuotDist_def, map_sub, sub_zero] using hxy

end MetricDefs

/-! ### Compatibility with `WithSeminorms`, topologies, uniformities, and Fréchet spaces -/

section TopologyCompat

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

section T1Sep

variable [TopologicalSpace E] [T1Space E]

/-- When `p` generates a `T1` (in particular Hausdorff `T2`) topology on `E`, `frechetMinDist p`
is point-separating. -/
theorem frechetMinDist_eq_zero_iff_eq {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (x y : E) :
    frechetMinDist p x y = 0 ↔ x = y := by
  rw [frechetMinDist_eq_zero_iff]
  constructor
  · intro h
    by_contra hne
    obtain ⟨k, hk⟩ := hp.separating_of_T1 (x - y) (sub_ne_zero.mpr hne)
    exact hk (h k)
  · rintro rfl k
    simp

/-- When `p` generates a `T1` (in particular Hausdorff `T2`) topology on `E`, `frechetQuotDist p`
is point-separating. -/
theorem frechetQuotDist_eq_zero_iff_eq {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (x y : E) :
    frechetQuotDist p x y = 0 ↔ x = y := by
  rw [← frechetMinDist_eq_zero_iff_frechetQuotDist_eq_zero]
  exact frechetMinDist_eq_zero_iff_eq hp x y

end T1Sep

section NhdsBasis

private theorem exists_finset_ball_subset_frechetMinDist {p : ℕ → Seminorm 𝕜 E}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (r : ℝ), 0 < r ∧
      (s.sup p).ball 0 r ⊆ {y : E | frechetMinDist p y 0 < ε} := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨Finset.range N, ε / 2, half_pos hε, fun y hy ↦ ?_⟩
  rw [Seminorm.mem_ball_zero] at hy
  rw [Set.mem_ofPred_eq, frechetMinDist_def]
  have hsum : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (p k (y - 0)) :=
    summable_frechetMinDist p y 0
  rw [← hsum.sum_add_tsum_nat_add N]
  have hhead : ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (p k (y - 0)) < ε / 2 := by
    have hle1 : ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (p k (y - 0)) ≤
        (∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1)) * (ε / 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : min 1 (p k (y - 0)) ≤ ε / 2 := by
        rw [sub_zero]
        exact (min_le_right 1 _).trans ((Finset.le_sup (f := p) hk y).trans hy.le)
      exact mul_le_mul_of_nonneg_left hk_lt (by positivity)
    have hgeom_lt : ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) < 1 := by
      rw [← tsum_inv_two_pow_succ, ← summable_inv_two_pow_succ.sum_add_tsum_nat_add N]
      have hsum_tail : Summable fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + N + 1) :=
        (summable_nat_add_iff N).2 summable_inv_two_pow_succ
      have htail_pos : 0 < ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + N + 1) :=
        lt_of_lt_of_le (by positivity) (hsum_tail.le_tsum 0 fun m _ ↦ by positivity)
      linarith
    exact hle1.trans_lt ((mul_lt_iff_lt_one_left (half_pos hε)).2 hgeom_lt)
  have htail : ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + N + 1) * min 1 (p (m + N) (y - 0)) < ε / 2 := by
    have hsum_m : Summable fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + N + 1) * min 1 (p (m + N) (y - 0)) :=
      (summable_nat_add_iff N).2 hsum
    have hsum_b : Summable fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (m + 1) :=
      summable_inv_two_pow_succ.mul_left _
    have hle2 : ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + N + 1) * min 1 (p (m + N) (y - 0)) ≤
        ∑' m : ℕ, (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (m + 1) := by
      refine hsum_m.tsum_le_tsum (fun m ↦ ?_) hsum_b
      have hpow : (2 : ℝ)⁻¹ ^ (m + N + 1) = (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (m + 1) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow]
      exact mul_le_of_le_one_right (by positivity) (min_le_left 1 _)
    have hval : ∑' m : ℕ, (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ ^ N := by
      rw [tsum_mul_left, tsum_inv_two_pow_succ, mul_one]
    rw [hval] at hle2
    exact hle2.trans_lt hN
  linarith

variable [TopologicalSpace E]

private theorem hasBasis_nhds_zero_frechetMinDist {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) :
    (𝓝 (0 : E)).HasBasis (0 < ·) fun ε ↦ {y : E | frechetMinDist p y 0 < ε} := by
  refine hp.hasBasis_zero_ball.to_hasBasis ?_ ?_
  · rintro ⟨s, r⟩ hr
    by_cases hs : s.Nonempty
    · let ε : ℝ := s.inf' hs fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1) * min 1 r
      have hε : 0 < ε := by
        rw [Finset.lt_inf'_iff]
        intro k _
        exact mul_pos (by positivity) (lt_min zero_lt_one hr)
      refine ⟨ε, hε, fun y hy ↦ ?_⟩
      rw [Set.mem_ofPred_eq] at hy
      rw [Seminorm.mem_ball_zero]
      refine Seminorm.finset_sup_apply_lt hr fun k hk ↦ ?_
      have hterm := (inv_two_pow_mul_min_le_frechetMinDist p y 0 k).trans_lt
        (hy.trans_le (Finset.inf'_le _ hk))
      have hmin : min 1 (p k (y - 0)) < min 1 r := lt_of_mul_lt_mul_left hterm (by positivity)
      rcases min_cases 1 (p k (y - 0)) with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact absurd heq (hmin.trans_le (min_le_left 1 r)).ne
      · rw [heq, sub_zero] at hmin
        exact hmin.trans_le (min_le_right 1 r)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      refine ⟨1, one_pos, fun y _ ↦ ?_⟩
      simp [hs, Seminorm.bot_eq_zero, hr]
  · intro ε hε
    obtain ⟨s, r, hr, hsub⟩ := exists_finset_ball_subset_frechetMinDist (p := p) hε
    exact ⟨⟨s, r⟩, hr, hsub⟩

private theorem hasBasis_nhds_zero_frechetQuotDist {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) :
    (𝓝 (0 : E)).HasBasis (0 < ·) fun ε ↦ {y : E | frechetQuotDist p y 0 < ε} := by
  refine hp.hasBasis_zero_ball.to_hasBasis ?_ ?_
  · rintro ⟨s, r⟩ hr
    by_cases hs : s.Nonempty
    · let ε : ℝ := s.inf' hs fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1) * (r / (1 + r))
      have hε : 0 < ε := by
        rw [Finset.lt_inf'_iff]
        intro k _
        exact mul_pos (by positivity) (div_pos hr (by linarith))
      refine ⟨ε, hε, fun y hy ↦ ?_⟩
      rw [Set.mem_ofPred_eq] at hy
      rw [Seminorm.mem_ball_zero]
      refine Seminorm.finset_sup_apply_lt hr fun k hk ↦ ?_
      have hterm := (inv_two_pow_mul_quot_le_frechetQuotDist p y 0 k).trans_lt
        (hy.trans_le (Finset.inf'_le _ hk))
      have hq : p k (y - 0) / (1 + p k (y - 0)) < r / (1 + r) :=
        lt_of_mul_lt_mul_left hterm (by positivity)
      rw [div_lt_div_iff₀ (by linarith [apply_nonneg (p k) (y - 0)]) (by linarith), sub_zero] at hq
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      refine ⟨1, one_pos, fun y _ ↦ ?_⟩
      simp [hs, Seminorm.bot_eq_zero, hr]
  · intro ε hε
    obtain ⟨s, r, hr, hsub⟩ := exists_finset_ball_subset_frechetMinDist (p := p) hε
    exact ⟨⟨s, r⟩, hr, hsub.trans fun y hy ↦ (frechetQuotDist_le_frechetMinDist p y 0).trans_lt hy⟩

/-- Neighborhood basis at any point `x : E` for `frechetMinDist p` when `WithSeminorms p`. -/
theorem hasBasis_nhds_frechetMinDist {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (x : E) :
    (𝓝 x).HasBasis (0 < ·) fun ε ↦ {y : E | frechetMinDist p x y < ε} := by
  have := hp.isTopologicalAddGroup
  rw [← map_add_left_nhds_zero x]
  convert (hasBasis_nhds_zero_frechetMinDist hp).map (x + ·) using 1
  ext ε y
  simp only [Set.mem_image, Set.mem_ofPred_eq, frechetMinDist_def, sub_zero]
  constructor
  · intro hy
    refine ⟨-x + y, ?_, add_neg_cancel_left x y⟩
    simpa only [show -x + y = -(x - y) by abel, map_neg_eq_map] using hy
  · rintro ⟨z, hz, rfl⟩
    simpa only [show x - (x + z) = -z by abel, map_neg_eq_map] using hz

/-- Neighborhood basis at any point `x : E` for `frechetQuotDist p` when `WithSeminorms p`. -/
theorem hasBasis_nhds_frechetQuotDist {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (x : E) :
    (𝓝 x).HasBasis (0 < ·) fun ε ↦ {y : E | frechetQuotDist p x y < ε} := by
  have := hp.isTopologicalAddGroup
  rw [← map_add_left_nhds_zero x]
  convert (hasBasis_nhds_zero_frechetQuotDist hp).map (x + ·) using 1
  ext ε y
  simp only [Set.mem_image, Set.mem_ofPred_eq, frechetQuotDist_def, sub_zero]
  constructor
  · intro hy
    refine ⟨-x + y, ?_, add_neg_cancel_left x y⟩
    simpa only [show -x + y = -(x - y) by abel, map_neg_eq_map] using hy
  · rintro ⟨z, hz, rfl⟩
    simpa only [show x - (x + z) = -z by abel, map_neg_eq_map] using hz

/-- Filter convergence in `E` is equivalent to convergence to `0` in `frechetMinDist p`. -/
theorem tendsto_frechetMinDist_iff {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p)
    {α : Type*} {l : Filter α} {u : α → E} {x : E} :
    Filter.Tendsto u l (𝓝 x) ↔ Filter.Tendsto (fun a ↦ frechetMinDist p (u a) x) l (𝓝 0) := by
  rw [(hasBasis_nhds_frechetMinDist hp x).tendsto_right_iff, Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (frechetMinDist_nonneg p _ _),
    frechetMinDist_comm p x]
  rfl

/-- Filter convergence in `E` is equivalent to convergence to `0` in `frechetQuotDist p`. -/
theorem tendsto_frechetQuotDist_iff {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p)
    {α : Type*} {l : Filter α} {u : α → E} {x : E} :
    Filter.Tendsto u l (𝓝 x) ↔ Filter.Tendsto (fun a ↦ frechetQuotDist p (u a) x) l (𝓝 0) := by
  rw [(hasBasis_nhds_frechetQuotDist hp x).tendsto_right_iff, Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (frechetQuotDist_nonneg p _ _),
    frechetQuotDist_comm p x]
  rfl

end NhdsBasis

section UniformityCompat

variable [UniformSpace E] [IsUniformAddGroup E]

/-- Uniformity basis of `E` in terms of `Seminorm.frechetMinDist p`. -/
theorem hasBasis_uniformity_frechetMinDist {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) :
    (𝓤 E).HasBasis (0 < ·) fun ε ↦ {z : E × E | frechetMinDist p z.1 z.2 < ε} := by
  rw [uniformity_eq_comap_nhds_zero_swapped]
  convert (hasBasis_nhds_zero_frechetMinDist hp).comap (fun z : E × E ↦ z.1 - z.2) using 1
  ext ε z
  simp [frechetMinDist_def]

/-- Uniformity basis of `E` in terms of `Seminorm.frechetQuotDist p`. -/
theorem hasBasis_uniformity_frechetQuotDist {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) :
    (𝓤 E).HasBasis (0 < ·) fun ε ↦ {z : E × E | frechetQuotDist p z.1 z.2 < ε} := by
  rw [uniformity_eq_comap_nhds_zero_swapped]
  convert (hasBasis_nhds_zero_frechetQuotDist hp).comap (fun z : E × E ↦ z.1 - z.2) using 1
  ext ε z
  simp [frechetQuotDist_def]

/-- Equality between the uniformity of `E` and the uniformity induced by `frechetMinDist p`. -/
theorem uniformity_eq_frechetMinDist {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) :
    𝓤 E = ⨅ ε > 0, 𝓟 {z : E × E | frechetMinDist p z.1 z.2 < ε} :=
  (hasBasis_uniformity_frechetMinDist hp).eq_biInf

/-- Equality between the uniformity of `E` and the uniformity induced by `frechetQuotDist p`. -/
theorem uniformity_eq_frechetQuotDist {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) :
    𝓤 E = ⨅ ε > 0, 𝓟 {z : E × E | frechetQuotDist p z.1 z.2 < ε} :=
  (hasBasis_uniformity_frechetQuotDist hp).eq_biInf

/-- `PseudoMetricSpace E` structure induced by `frechetMinDist p` whose underlying `UniformSpace`
is definitionally equal to the ambient `UniformSpace E`. -/
@[instance_reducible]
noncomputable def frechetMinPseudoMetricSpace {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) :
    PseudoMetricSpace E :=
  let m : PseudoMetricSpace E :=
    { dist := frechetMinDist p
      dist_self := frechetMinDist_self p
      dist_comm := frechetMinDist_comm p
      dist_triangle := frechetMinDist_triangle p }
  @PseudoMetricSpace.replaceUniformity E _ m (uniformity_eq_frechetMinDist hp)

/-- `PseudoMetricSpace E` structure induced by `frechetQuotDist p` whose underlying
`UniformSpace` is definitionally equal to the ambient `UniformSpace E`. -/
@[instance_reducible]
noncomputable def frechetQuotPseudoMetricSpace {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) :
    PseudoMetricSpace E :=
  let m : PseudoMetricSpace E :=
    { dist := frechetQuotDist p
      dist_self := frechetQuotDist_self p
      dist_comm := frechetQuotDist_comm p
      dist_triangle := frechetQuotDist_triangle p }
  @PseudoMetricSpace.replaceUniformity E _ m (uniformity_eq_frechetQuotDist hp)

@[simp]
theorem frechetMinPseudoMetricSpace_dist {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p)
    (x y : E) : (frechetMinPseudoMetricSpace hp).dist x y = frechetMinDist p x y :=
  rfl

@[simp]
theorem frechetQuotPseudoMetricSpace_dist {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p)
    (x y : E) : (frechetQuotPseudoMetricSpace hp).dist x y = frechetQuotDist p x y :=
  rfl

/-- `MetricSpace E` structure induced by `frechetMinDist p` on a `T1Space` (in particular `T2Space`)
uniform additive group `E`, compatible with the ambient `UniformSpace E`. -/
@[instance_reducible]
noncomputable def frechetMinMetricSpace [T1Space E] {p : ℕ → Seminorm 𝕜 E}
    (hp : WithSeminorms p) : MetricSpace E :=
  { frechetMinPseudoMetricSpace hp with
    eq_of_dist_eq_zero := (frechetMinDist_eq_zero_iff_eq hp _ _).mp }

/-- `MetricSpace E` structure induced by `frechetQuotDist p` on a `T1Space` (in particular
`T2Space`) uniform additive group `E`, compatible with the ambient `UniformSpace E`. -/
@[instance_reducible]
noncomputable def frechetQuotMetricSpace [T1Space E] {p : ℕ → Seminorm 𝕜 E}
    (hp : WithSeminorms p) : MetricSpace E :=
  { frechetQuotPseudoMetricSpace hp with
    eq_of_dist_eq_zero := (frechetQuotDist_eq_zero_iff_eq hp _ _).mp }

@[simp]
theorem frechetMinMetricSpace_dist [T1Space E] {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p)
    (x y : E) : (frechetMinMetricSpace hp).dist x y = frechetMinDist p x y :=
  rfl

@[simp]
theorem frechetQuotMetricSpace_dist [T1Space E] {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p)
    (x y : E) : (frechetQuotMetricSpace hp).dist x y = frechetQuotDist p x y :=
  rfl

end UniformityCompat

end TopologyCompat

section FrechetCompat

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E]

/-- Every Fréchet space admits a monotone sequence of seminorms `p : ℕ → Seminorm 𝕜 E`
generating its topology, such that both `frechetMinDist p` and `frechetQuotDist p` induce the
ambient uniformity of `E` and yield complete `MetricSpace` structures on `E`. -/
theorem exists_monotone_frechetMetrics_of_isFrechetSpace [h : IsFrechetSpace 𝕜 E] :
    ∃ p : ℕ → Seminorm 𝕜 E, Monotone p ∧ WithSeminorms p ∧
      (𝓤 E = ⨅ ε > 0, 𝓟 {z : E × E | frechetMinDist p z.1 z.2 < ε}) ∧
      (𝓤 E = ⨅ ε > 0, 𝓟 {z : E × E | frechetQuotDist p z.1 z.2 < ε}) ∧
      (∃ (m₁ m₂ : MetricSpace E),
        (∀ x y, m₁.dist x y = frechetMinDist p x y) ∧
        (∀ x y, m₂.dist x y = frechetQuotDist p x y) ∧
        @CompleteSpace E m₁.toUniformSpace ∧ @CompleteSpace E m₂.toUniformSpace) := by
  have := h.isUniformAddGroup
  have := h.t2Space
  have hcomp := h.completeSpace
  obtain ⟨p, hp_mono, hp_ws⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  exact ⟨p, hp_mono, hp_ws, uniformity_eq_frechetMinDist hp_ws,
    uniformity_eq_frechetQuotDist hp_ws, frechetMinMetricSpace hp_ws,
    frechetQuotMetricSpace hp_ws, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hcomp, hcomp⟩

end FrechetCompat

/-! ### First Fréchet Isometry Theorem and `1`-indexed variants -/

section FirstIsometry

private theorem min_tsum_lt_of_first_lt {a b : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (hb_nn : ∀ k, 0 ≤ b k) (hb_mono : Monotone b) {k₀ : ℕ}
    (hlt_eq : ∀ j < k₀, a j = b j) (hk₀ : a k₀ < b k₀) (hb1 : b k₀ = 1) :
    (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (a k)) <
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (b k) := by
  have hsum1 : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (a k) :=
    summable_inv_two_pow_succ.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (le_min zero_le_one (ha_nn k)))
      (fun k ↦ mul_le_of_le_one_right (by positivity) (min_le_left 1 _))
  have hsum2 : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (b k) :=
    summable_inv_two_pow_succ.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (le_min zero_le_one (hb_nn k)))
      (fun k ↦ mul_le_of_le_one_right (by positivity) (min_le_left 1 _))
  refine hsum1.tsum_lt_tsum (i := k₀) (fun k ↦ ?_) ?_ hsum2
  · rcases lt_trichotomy k k₀ with hk | heq | hk
    · rw [hlt_eq k hk]
    · subst heq
      have ha1 : a k < 1 := hb1 ▸ hk₀
      rw [hb1]
      exact mul_le_mul_of_nonneg_left (min_le_min_left 1 ha1.le) (by positivity)
    · have h1 : 1 ≤ b k := hb1 ▸ hb_mono hk.le
      calc
        (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (a k) ≤ (2 : ℝ)⁻¹ ^ (k + 1) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left 1 _) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (b k) := by rw [min_eq_left h1]
  · have ha1 : a k₀ < 1 := hb1 ▸ hk₀
    rw [hb1, min_eq_left le_rfl, min_eq_right ha1.le]
    exact mul_lt_mul_of_pos_left ha1 (by positivity)

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

private theorem frechetMinDist_strict_lt_of_ne {p : ℕ → Seminorm 𝕜 E} (hp : Monotone p)
    {T : E →ₗ[𝕜] E} {x : E} (hne : ∃ k : ℕ, p k (T x) ≠ p k x) :
    ∃ y : E, frechetMinDist p (T y) 0 ≠ frechetMinDist p y 0 := by
  classical
  let k₀ := Nat.find hne
  have hk₀_ne : p k₀ (T x) ≠ p k₀ x := Nat.find_spec hne
  have hlt_eq : ∀ j < k₀, p j (T x) = p j x := fun j hj ↦ by
    by_contra h
    exact Nat.find_min hne hj h
  have hscale : ∀ (u v : E), (∀ j < k₀, p j u = p j v) → p k₀ u < p k₀ v →
      (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 ((p k₀ v)⁻¹ * p k u)) <
        ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 ((p k₀ v)⁻¹ * p k v) := by
    intro u v huv_lt huv_k₀
    have hpos : 0 < p k₀ v := (apply_nonneg (p k₀) _).trans_lt huv_k₀
    have hc_pos : 0 < (p k₀ v)⁻¹ := inv_pos.mpr hpos
    refine min_tsum_lt_of_first_lt
      (fun k ↦ mul_nonneg hc_pos.le (apply_nonneg (p k) u))
      (fun k ↦ mul_nonneg hc_pos.le (apply_nonneg (p k) v))
      (fun m n hmn ↦ mul_le_mul_of_nonneg_left (hp hmn v) hc_pos.le)
      (fun j hj ↦ by rw [huv_lt j hj])
      (mul_lt_mul_of_pos_left huv_k₀ hc_pos) (inv_mul_cancel₀ hpos.ne')
  rcases lt_or_gt_of_ne hk₀_ne with hlt | hgt
  · have hpos : 0 < p k₀ x := (apply_nonneg (p k₀) _).trans_lt hlt
    let y : E := (((p k₀ x)⁻¹ : ℝ) : 𝕜) • x
    have hnorm : ‖(((p k₀ x)⁻¹ : ℝ) : 𝕜)‖ = (p k₀ x)⁻¹ := by
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos)]
    have hlt_dist := hscale (T x) x hlt_eq hlt
    refine ⟨y, ?_⟩
    simpa only [frechetMinDist_def, sub_zero, y, map_smul, map_smul_eq_mul, hnorm] using
      hlt_dist.ne
  · have hpos : 0 < p k₀ (T x) := (apply_nonneg (p k₀) _).trans_lt hgt
    let z : E := (((p k₀ (T x))⁻¹ : ℝ) : 𝕜) • x
    have hnorm : ‖(((p k₀ (T x))⁻¹ : ℝ) : 𝕜)‖ = (p k₀ (T x))⁻¹ := by
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos)]
    have hlt_dist := hscale x (T x) (fun j hj ↦ (hlt_eq j hj).symm) hgt
    refine ⟨z, ?_⟩
    simpa only [frechetMinDist_def, sub_zero, z, map_smul, map_smul_eq_mul, hnorm] using
      hlt_dist.ne'

/-- **First Fréchet Isometry Theorem**: for a monotone sequence of seminorms `p : ℕ → Seminorm 𝕜 E`
over `[RCLike 𝕜]` and a linear map `T : E →ₗ[𝕜] E`, `T` is an isometry for `frechetMinDist p` if
and only if `T` preserves every seminorm `p k`. -/
theorem isometry_frechetMinDist_iff {p : ℕ → Seminorm 𝕜 E} (hp : Monotone p) (T : E →ₗ[𝕜] E) :
    (∀ x y : E, frechetMinDist p (T x) (T y) = frechetMinDist p x y) ↔
      ∀ (x : E) (k : ℕ), p k (T x) = p k x := by
  rw [frechetMinDist_map_zero_iff_isometry]
  constructor
  · intro hiso x k
    by_contra hne
    obtain ⟨y, hy⟩ := frechetMinDist_strict_lt_of_ne hp ⟨k, hne⟩
    exact hy (hiso y)
  · intro hpres x
    simp only [frechetMinDist_def, sub_zero, hpres]

end FirstIsometry

section OneIndexed

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- `1`-indexed min-truncated Fréchet distance induced by `p₁ : ℕ+ → Seminorm 𝕜 E`:
`∑' k : ℕ+, (2 : ℝ)⁻¹ ^ (k : ℕ) * min 1 (p₁ k (x - y))`. -/
noncomputable def frechetMinDistOne (p₁ : ℕ+ → Seminorm 𝕜 E) (x y : E) : ℝ :=
  ∑' k : ℕ+, (2 : ℝ)⁻¹ ^ (k : ℕ) * min 1 (p₁ k (x - y))

/-- Definitional unfolding of `Seminorm.frechetMinDistOne`. -/
theorem frechetMinDistOne_def (p₁ : ℕ+ → Seminorm 𝕜 E) (x y : E) :
    frechetMinDistOne p₁ x y = ∑' k : ℕ+, (2 : ℝ)⁻¹ ^ (k : ℕ) * min 1 (p₁ k (x - y)) :=
  rfl

/-- `1`-indexed quotient-saturated Fréchet distance induced by `p₁ : ℕ+ → Seminorm 𝕜 E`:
`∑' k : ℕ+, (2 : ℝ)⁻¹ ^ (k : ℕ) * (p₁ k (x - y) / (1 + p₁ k (x - y)))`. -/
noncomputable def frechetQuotDistOne (p₁ : ℕ+ → Seminorm 𝕜 E) (x y : E) : ℝ :=
  ∑' k : ℕ+, (2 : ℝ)⁻¹ ^ (k : ℕ) * (p₁ k (x - y) / (1 + p₁ k (x - y)))

/-- Definitional unfolding of `Seminorm.frechetQuotDistOne`. -/
theorem frechetQuotDistOne_def (p₁ : ℕ+ → Seminorm 𝕜 E) (x y : E) :
    frechetQuotDistOne p₁ x y =
      ∑' k : ℕ+, (2 : ℝ)⁻¹ ^ (k : ℕ) * (p₁ k (x - y) / (1 + p₁ k (x - y))) :=
  rfl

/-- Equivalence between `1`-indexed `frechetMinDistOne p₁` and `0`-indexed `frechetMinDist`. -/
theorem frechetMinDistOne_eq_frechetMinDist (p₁ : ℕ+ → Seminorm 𝕜 E) (x y : E) :
    frechetMinDistOne p₁ x y = frechetMinDist (fun k : ℕ ↦ p₁ k.succPNat) x y := by
  rw [frechetMinDistOne_def, frechetMinDist_def]
  have h := (Equiv.pnatEquivNat.symm.tsum_eq fun k : ℕ+ ↦
    (2 : ℝ)⁻¹ ^ (k : ℕ) * min 1 (p₁ k (x - y))).symm
  simpa only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe] using h

/-- Equivalence between `1`-indexed `frechetQuotDistOne p₁` and `0`-indexed `frechetQuotDist`. -/
theorem frechetQuotDistOne_eq_frechetQuotDist (p₁ : ℕ+ → Seminorm 𝕜 E) (x y : E) :
    frechetQuotDistOne p₁ x y = frechetQuotDist (fun k : ℕ ↦ p₁ k.succPNat) x y := by
  rw [frechetQuotDistOne_def, frechetQuotDist_def]
  have h := (Equiv.pnatEquivNat.symm.tsum_eq fun k : ℕ+ ↦
    (2 : ℝ)⁻¹ ^ (k : ℕ) * (p₁ k (x - y) / (1 + p₁ k (x - y)))).symm
  simpa only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe] using h

/-- Expressing `0`-indexed `frechetMinDist p` as `frechetMinDistOne`. -/
theorem frechetMinDist_eq_frechetMinDistOne (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetMinDist p x y = frechetMinDistOne (fun k : ℕ+ ↦ p (k - 1)) x y := by
  rw [frechetMinDistOne_eq_frechetMinDist]
  simp only [Nat.succPNat_coe, Nat.succ_sub_one]

/-- Expressing `0`-indexed `frechetQuotDist p` as `frechetQuotDistOne`. -/
theorem frechetQuotDist_eq_frechetQuotDistOne (p : ℕ → Seminorm 𝕜 E) (x y : E) :
    frechetQuotDist p x y = frechetQuotDistOne (fun k : ℕ+ ↦ p (k - 1)) x y := by
  rw [frechetQuotDistOne_eq_frechetQuotDist]
  simp only [Nat.succPNat_coe, Nat.succ_sub_one]

/-- Self-distance vanishes for `Seminorm.frechetMinDistOne`. -/
@[simp, grind =]
theorem frechetMinDistOne_self (p₁ : ℕ+ → Seminorm 𝕜 E) (x : E) :
    frechetMinDistOne p₁ x x = 0 := by rw [frechetMinDistOne_eq_frechetMinDist, frechetMinDist_self]

/-- Self-distance vanishes for `Seminorm.frechetQuotDistOne`. -/
@[simp, grind =]
theorem frechetQuotDistOne_self (p₁ : ℕ+ → Seminorm 𝕜 E) (x : E) :
    frechetQuotDistOne p₁ x x = 0 := by
  rw [frechetQuotDistOne_eq_frechetQuotDist, frechetQuotDist_self]

/-- Symmetry of `Seminorm.frechetMinDistOne`. -/
theorem frechetMinDistOne_comm (p₁ : ℕ+ → Seminorm 𝕜 E) (x y : E) :
    frechetMinDistOne p₁ x y = frechetMinDistOne p₁ y x := by
  simp only [frechetMinDistOne_eq_frechetMinDist, frechetMinDist_comm]

/-- Symmetry of `Seminorm.frechetQuotDistOne`. -/
theorem frechetQuotDistOne_comm (p₁ : ℕ+ → Seminorm 𝕜 E) (x y : E) :
    frechetQuotDistOne p₁ x y = frechetQuotDistOne p₁ y x := by
  simp only [frechetQuotDistOne_eq_frechetQuotDist, frechetQuotDist_comm]

/-- Nonnegativity of `Seminorm.frechetMinDistOne`. -/
theorem frechetMinDistOne_nonneg (p₁ : ℕ+ → Seminorm 𝕜 E) (x y : E) :
    0 ≤ frechetMinDistOne p₁ x y :=
  frechetMinDistOne_eq_frechetMinDist p₁ x y ▸ frechetMinDist_nonneg _ x y

/-- Nonnegativity of `Seminorm.frechetQuotDistOne`. -/
theorem frechetQuotDistOne_nonneg (p₁ : ℕ+ → Seminorm 𝕜 E) (x y : E) :
    0 ≤ frechetQuotDistOne p₁ x y :=
  frechetQuotDistOne_eq_frechetQuotDist p₁ x y ▸ frechetQuotDist_nonneg _ x y

/-- Triangle inequality for `Seminorm.frechetMinDistOne`. -/
theorem frechetMinDistOne_triangle (p₁ : ℕ+ → Seminorm 𝕜 E) (x y z : E) :
    frechetMinDistOne p₁ x z ≤ frechetMinDistOne p₁ x y + frechetMinDistOne p₁ y z := by
  simp only [frechetMinDistOne_eq_frechetMinDist]
  exact frechetMinDist_triangle _ x y z

/-- Triangle inequality for `Seminorm.frechetQuotDistOne`. -/
theorem frechetQuotDistOne_triangle (p₁ : ℕ+ → Seminorm 𝕜 E) (x y z : E) :
    frechetQuotDistOne p₁ x z ≤ frechetQuotDistOne p₁ x y + frechetQuotDistOne p₁ y z := by
  simp only [frechetQuotDistOne_eq_frechetQuotDist]
  exact frechetQuotDist_triangle _ x y z

end OneIndexed

section OneIndexedCompat

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

private theorem withSeminorms_succPNat {p₁ : ℕ+ → Seminorm 𝕜 E} (hp₁ : WithSeminorms p₁) :
    WithSeminorms (fun k : ℕ ↦ p₁ k.succPNat) :=
  hp₁.congr_equiv Equiv.pnatEquivNat.symm

/-- Separation of points for `frechetMinDistOne p₁` when `p₁` generates a `T1` topology. -/
theorem frechetMinDistOne_eq_zero_iff_eq [T1Space E] {p₁ : ℕ+ → Seminorm 𝕜 E}
    (hp₁ : WithSeminorms p₁) (x y : E) : frechetMinDistOne p₁ x y = 0 ↔ x = y := by
  rw [frechetMinDistOne_eq_frechetMinDist]
  exact frechetMinDist_eq_zero_iff_eq (withSeminorms_succPNat hp₁) x y

/-- Separation of points for `frechetQuotDistOne p₁` when `p₁` generates a `T1` topology. -/
theorem frechetQuotDistOne_eq_zero_iff_eq [T1Space E] {p₁ : ℕ+ → Seminorm 𝕜 E}
    (hp₁ : WithSeminorms p₁) (x y : E) : frechetQuotDistOne p₁ x y = 0 ↔ x = y := by
  rw [frechetQuotDistOne_eq_frechetQuotDist]
  exact frechetQuotDist_eq_zero_iff_eq (withSeminorms_succPNat hp₁) x y

/-- Convergence equivalence in `E` for `1`-indexed `frechetMinDistOne p₁`. -/
theorem tendsto_frechetMinDistOne_iff {p₁ : ℕ+ → Seminorm 𝕜 E} (hp₁ : WithSeminorms p₁)
    {α : Type*} {l : Filter α} {u : α → E} {x : E} :
    Filter.Tendsto u l (𝓝 x) ↔ Filter.Tendsto (fun a ↦ frechetMinDistOne p₁ (u a) x) l (𝓝 0) := by
  simp only [frechetMinDistOne_eq_frechetMinDist]
  exact tendsto_frechetMinDist_iff (withSeminorms_succPNat hp₁)

/-- Convergence equivalence in `E` for `1`-indexed `frechetQuotDistOne p₁`. -/
theorem tendsto_frechetQuotDistOne_iff {p₁ : ℕ+ → Seminorm 𝕜 E} (hp₁ : WithSeminorms p₁)
    {α : Type*} {l : Filter α} {u : α → E} {x : E} :
    Filter.Tendsto u l (𝓝 x) ↔
      Filter.Tendsto (fun a ↦ frechetQuotDistOne p₁ (u a) x) l (𝓝 0) := by
  simp only [frechetQuotDistOne_eq_frechetQuotDist]
  exact tendsto_frechetQuotDist_iff (withSeminorms_succPNat hp₁)

end OneIndexedCompat

section OneIndexedIsometry

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- **First Fréchet Isometry Theorem** (`1`-indexed `ℕ+` form). -/
theorem isometry_frechetMinDistOne_iff {p₁ : ℕ+ → Seminorm 𝕜 E} (hp₁ : Monotone p₁)
    (T : E →ₗ[𝕜] E) :
    (∀ x y : E, frechetMinDistOne p₁ (T x) (T y) = frechetMinDistOne p₁ x y) ↔
      ∀ (x : E) (k : ℕ+), p₁ k (T x) = p₁ k x := by
  simp only [frechetMinDistOne_eq_frechetMinDist]
  have hp_mono : Monotone fun k : ℕ ↦ p₁ k.succPNat :=
    fun m n hmn ↦ hp₁ (Nat.succ_le_succ hmn)
  rw [isometry_frechetMinDist_iff hp_mono T]
  constructor
  · intro h x k
    simpa only [PNat.succPNat_natPred] using h x k.natPred
  · intro h x k
    exact h x k.succPNat

end OneIndexedIsometry

/-! ### Second Fréchet Isometry Theorem via Asymptotic Moment Matching -/

section SecondIsometry

private theorem one_div_one_add_sub_sum_neg_pow (r : ℝ) (hr : 1 + r ≠ 0) (n : ℕ) :
    1 / (1 + r) - ∑ j ∈ Finset.range n, (-r) ^ j = (-r) ^ n / (1 + r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ]
    field_simp
    ring

private theorem summable_if_lt_inv_two_pow_mul_pow {α : ℕ → ℝ} {k₀ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hα_nn : ∀ k, k₀ ≤ k → 0 ≤ α k) (hα_le : ∀ k, k₀ ≤ k → α k ≤ M) (n : ℕ) :
    Summable fun k : ℕ ↦ if k < k₀ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ n := by
  refine (summable_inv_two_pow_succ.mul_right (M ^ n)).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · split_ifs with hk
    · exact le_rfl
    · exact mul_nonneg (by positivity) (pow_nonneg (hα_nn k (not_lt.mp hk)) n)
  · split_ifs with hk
    · exact mul_nonneg (by positivity) (pow_nonneg hM n)
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hα_nn k (not_lt.mp hk)) (hα_le k (not_lt.mp hk)) n) (by positivity)

private theorem one_add_decomp_tsum {α : ℕ → ℝ} {k₀ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hα_nn : ∀ k, k₀ ≤ k → 0 ≤ α k) (hα_le : ∀ k, k₀ ≤ k → α k ≤ M)
    {u : ℝ} (hu : 0 < u) (n : ℕ) :
    (∑' k : ℕ, (if k < k₀ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) / (1 + u * α k))) -
      ∑ j ∈ Finset.range n, (-u) ^ j *
        ∑' k : ℕ, (if k < k₀ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ j) =
      (-u) ^ n *
        ∑' k : ℕ, (if k < k₀ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ n / (1 + u * α k)) := by
  have hsum_u : Summable fun k : ℕ ↦
      if k < k₀ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) / (1 + u * α k) := by
    refine summable_inv_two_pow_succ.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    · split_ifs with hk
      · exact le_rfl
      · have hden : 0 < 1 + u * α k := by nlinarith [hα_nn k (not_lt.mp hk)]
        exact div_nonneg (by positivity) hden.le
    · split_ifs with hk
      · positivity
      · have hden : 1 ≤ 1 + u * α k := by nlinarith [hα_nn k (not_lt.mp hk)]
        exact div_le_self (by positivity) hden
  have hsum_A := summable_if_lt_inv_two_pow_mul_pow hM hα_nn hα_le
  have hsum_fin : Summable fun k : ℕ ↦ ∑ j ∈ Finset.range n,
      (-u) ^ j * (if k < k₀ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ j) :=
    summable_sum fun j _ ↦ (hsum_A j).mul_left _
  have hswap : ∑ j ∈ Finset.range n, (-u) ^ j *
      ∑' k : ℕ, (if k < k₀ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ j) =
      ∑' k : ℕ, ∑ j ∈ Finset.range n,
        (-u) ^ j * (if k < k₀ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ j) := by
    rw [Summable.tsum_finsetSum (fun j _ ↦ (hsum_A j).mul_left _)]
    exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_left.symm
  rw [hswap, ← hsum_u.tsum_sub hsum_fin, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  split_ifs with hk
  · simp
  · have hden : 1 + u * α k ≠ 0 := by nlinarith [hα_nn k (not_lt.mp hk)]
    have hmul := congrArg (fun z : ℝ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * z)
      (one_div_one_add_sub_sum_neg_pow (u * α k) hden n)
    simp only [mul_sub, Finset.mul_sum] at hmul
    convert hmul using 1
    · congr 1
      · rw [mul_one_div]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show -(u * α k) = (-u) * α k by ring, mul_pow]; ring
    · rw [show -(u * α k) = (-u) * α k by ring, mul_pow]; ring

private theorem tendsto_tsum_if_lt_inv_two_pow_div_one_add {α : ℕ → ℝ} {k₀ : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hα_nn : ∀ k, k₀ ≤ k → 0 ≤ α k) (hα_le : ∀ k, k₀ ≤ k → α k ≤ M) (n : ℕ) :
    Tendsto
      (fun u : ℝ ↦ ∑' k : ℕ,
        (if k < k₀ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ n / (1 + u * α k)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' k : ℕ, (if k < k₀ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ n))) := by
  refine tendsto_tsum_of_dominated_convergence (summable_inv_two_pow_succ.mul_right (M ^ n))
    (fun k ↦ ?_) ?_
  · split_ifs with hk
    · exact tendsto_const_nhds
    · have hcont : ContinuousAt
          (fun u : ℝ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ n / (1 + u * α k)) 0 :=
        ContinuousAt.div continuousAt_const
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) k
    split_ifs with hk
    · simp only [norm_zero]
      exact mul_nonneg (by positivity) (pow_nonneg hM n)
    · have hden : 1 ≤ 1 + u * α k := by nlinarith [hα_nn k (not_lt.mp hk)]
      have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ n / (1 + u * α k) :=
        div_nonneg (mul_nonneg (by positivity) (pow_nonneg (hα_nn k (not_lt.mp hk)) n))
          (by linarith)
      rw [Real.norm_of_nonneg hnn]
      exact (div_le_self (mul_nonneg (by positivity)
        (pow_nonneg (hα_nn k (not_lt.mp hk)) n)) hden).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hα_nn k (not_lt.mp hk)) (hα_le k (not_lt.mp hk)) n) (by positivity))

private theorem moment_eq_of_one_add_tsum_eq {α β : ℕ → ℝ} {k₁ k₂ : ℕ} {M : ℝ} (hM : 0 < M)
    (hα_nn : ∀ k, k₁ ≤ k → 0 ≤ α k) (hα_le : ∀ k, k₁ ≤ k → α k ≤ M)
    (hβ_nn : ∀ k, k₂ ≤ k → 0 ≤ β k) (hβ_le : ∀ k, k₂ ≤ k → β k ≤ M)
    (heq : ∀ u : ℝ, 0 < u →
      ∑' k : ℕ, (if k < k₁ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) / (1 + u * α k)) =
      ∑' k : ℕ, (if k < k₂ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) / (1 + u * β k))) :
    ∀ n : ℕ,
      ∑' k : ℕ, (if k < k₁ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ n) =
      ∑' k : ℕ, (if k < k₂ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * β k ^ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hrem_eq : ∀ u : ℝ, 0 < u →
        ∑' k : ℕ, (if k < k₁ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ n / (1 + u * α k)) =
        ∑' k : ℕ, (if k < k₂ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * β k ^ n / (1 + u * β k)) := by
      intro u hu
      have hdA := one_add_decomp_tsum hM.le hα_nn hα_le hu n
      have hdB := one_add_decomp_tsum hM.le hβ_nn hβ_le hu n
      have hfin_eq :
          ∑ j ∈ Finset.range n, (-u) ^ j *
            ∑' k : ℕ, (if k < k₁ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ j) =
          ∑ j ∈ Finset.range n, (-u) ^ j *
            ∑' k : ℕ, (if k < k₂ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * β k ^ j) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
      have hprod_eq :
          (-u) ^ n *
            ∑' k : ℕ, (if k < k₁ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ n / (1 + u * α k)) =
          (-u) ^ n *
            ∑' k : ℕ, (if k < k₂ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * β k ^ n / (1 + u * β k)) := by
        rw [← hdA, ← hdB, heq u hu, hfin_eq]
      exact mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr hu.ne')) hprod_eq
    have htA := tendsto_tsum_if_lt_inv_two_pow_div_one_add hM.le hα_nn hα_le n
    have htB := tendsto_tsum_if_lt_inv_two_pow_div_one_add hM.le hβ_nn hβ_le n
    have htA' := htA.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu; exact hrem_eq u hu)
    exact tendsto_nhds_unique htA' htB

private theorem dyadic_moment_le_of {f g : ℕ → ℝ} (hf_ant : Antitone f)
    (hf_nn : ∀ j, 0 ≤ f j) (hg_nn : ∀ j, 0 ≤ g j) (hg_ant : Antitone g)
    (hmom : ∀ n : ℕ, ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * f j ^ n =
      ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * g j ^ n) : f 0 ≤ g 0 := by
  by_contra hlt
  push Not at hlt
  have hf0_pos : 0 < f 0 := (hg_nn 0).trans_lt hlt
  let r : ℝ := g 0 / f 0
  have hr_nn : 0 ≤ r := div_nonneg (hg_nn 0) hf0_pos.le
  have hr_lt : r < 1 := (div_lt_one hf0_pos).mpr hlt
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)) |>.exists
  have hdiv : ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * (f j / f 0) ^ n =
      ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * (g j / f 0) ^ n := by
    have hmul := congrArg (fun z : ℝ ↦ (f 0 ^ n)⁻¹ * z) (hmom n)
    simp only [← tsum_mul_left] at hmul
    have hL : (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1) * (f j / f 0) ^ n) =
        fun j : ℕ ↦ (f 0 ^ n)⁻¹ * ((2 : ℝ)⁻¹ ^ (j + 1) * f j ^ n) := by
      ext j; rw [div_pow]; ring
    have hR : (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1) * (g j / f 0) ^ n) =
        fun j : ℕ ↦ (f 0 ^ n)⁻¹ * ((2 : ℝ)⁻¹ ^ (j + 1) * g j ^ n) := by
      ext j; rw [div_pow]; ring
    rw [hL, hR, hmul]
  have hsum_div : ∀ h : ℕ → ℝ, (∀ j, 0 ≤ h j) → (∀ j, h j ≤ f 0) →
      Summable fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1) * (h j / f 0) ^ n := by
    intro h hh_nn hh_le
    refine summable_inv_two_pow_succ.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
    · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg (hh_nn j) hf0_pos.le) n)
    · have hle1 : (h j / f 0) ^ n ≤ 1 := pow_le_one₀ (div_nonneg (hh_nn j) hf0_pos.le)
        ((div_le_one hf0_pos).mpr (hh_le j))
      exact mul_le_of_le_one_right (by positivity) hle1
  have hf_sum := hsum_div f hf_nn (fun j ↦ hf_ant (Nat.zero_le j))
  have hg_sum := hsum_div g hg_nn (fun j ↦ (hg_ant (Nat.zero_le j)).trans hlt.le)
  have hlhs : (2 : ℝ)⁻¹ ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * (f j / f 0) ^ n := by
    calc
      (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ (0 + 1) * (f 0 / f 0) ^ n := by simp [div_self hf0_pos.ne']
      _ ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * (f j / f 0) ^ n :=
        hf_sum.le_tsum 0 fun j _ ↦
          mul_nonneg (by positivity) (pow_nonneg (div_nonneg (hf_nn j) hf0_pos.le) n)
  have hrhs : ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * (g j / f 0) ^ n ≤ r ^ n := by
    calc
      ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * (g j / f 0) ^ n
          ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * r ^ n := by
        refine hg_sum.tsum_le_tsum (fun j ↦ ?_) (summable_inv_two_pow_succ.mul_right _)
        have hgj : g j / f 0 ≤ r := div_le_div_of_nonneg_right (hg_ant (Nat.zero_le j)) hf0_pos.le
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (hg_nn j) hf0_pos.le) hgj n) (by positivity)
      _ = (∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1)) * r ^ n := tsum_mul_right
      _ = r ^ n := by rw [tsum_inv_two_pow_succ, one_mul]
  linarith [hlhs, hdiv, hrhs, hn]

private theorem tsum_shift_inv_two_pow_mul {f : ℕ → ℝ} (hf : Summable fun i : ℕ ↦
    (2 : ℝ)⁻¹ ^ (i + 1) * f i) (j : ℕ) :
    (∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) * f i) =
      (∑ i ∈ Finset.range j, (2 : ℝ)⁻¹ ^ (i + 1) * f i) +
        (2 : ℝ)⁻¹ ^ j * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) * f (m + j) := by
  rw [← hf.sum_add_tsum_nat_add j, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hpow : (2 : ℝ)⁻¹ ^ (m + j + 1) = (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ (m + 1) := by
    rw [← pow_add]; congr 1; ring
  rw [hpow, mul_assoc]

private theorem dyadic_moment_eq_imp_eq {f g : ℕ → ℝ} (hf_ant : Antitone f)
    (hg_ant : Antitone g) (hf_nn : ∀ j, 0 ≤ f j) (hg_nn : ∀ j, 0 ≤ g j)
    (hmom : ∀ n : ℕ, ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * f j ^ n =
      ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * g j ^ n) : ∀ j : ℕ, f j = g j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hshift : ∀ n : ℕ, ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) * f (m + j) ^ n =
        ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) * g (m + j) ^ n := fun n ↦ by
      have hf_sum : Summable fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1) * f i ^ n := by
        simpa using summable_if_lt_inv_two_pow_mul_pow (k₀ := 0) (hf_nn 0)
          (fun k _ ↦ hf_nn k) (fun k _ ↦ hf_ant (Nat.zero_le k)) n
      have hg_sum : Summable fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1) * g i ^ n := by
        simpa using summable_if_lt_inv_two_pow_mul_pow (k₀ := 0) (hg_nn 0)
          (fun k _ ↦ hg_nn k) (fun k _ ↦ hg_ant (Nat.zero_le k)) n
      have htot := hmom n
      rw [tsum_shift_inv_two_pow_mul hf_sum j, tsum_shift_inv_two_pow_mul hg_sum j] at htot
      have hfin : ∑ i ∈ Finset.range j, (2 : ℝ)⁻¹ ^ (i + 1) * f i ^ n =
          ∑ i ∈ Finset.range j, (2 : ℝ)⁻¹ ^ (i + 1) * g i ^ n :=
        Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
      exact mul_left_cancel₀ (by positivity) (by linarith :
        (2 : ℝ)⁻¹ ^ j * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) * f (m + j) ^ n =
        (2 : ℝ)⁻¹ ^ j * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) * g (m + j) ^ n)
    have h0 := le_antisymm
      (dyadic_moment_le_of (fun _ _ h ↦ hf_ant (Nat.add_le_add_right h j))
        (fun m ↦ hf_nn (m + j)) (fun m ↦ hg_nn (m + j))
        (fun _ _ h ↦ hg_ant (Nat.add_le_add_right h j)) hshift)
      (dyadic_moment_le_of (fun _ _ h ↦ hg_ant (Nat.add_le_add_right h j))
        (fun m ↦ hg_nn (m + j)) (fun m ↦ hf_nn (m + j))
        (fun _ _ h ↦ hf_ant (Nat.add_le_add_right h j)) fun n ↦ (hshift n).symm)
    simpa only [zero_add] using h0

private theorem tsum_if_lt_inv_two_pow_succ_mul {α : ℕ → ℝ} {k₀ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hα_nn : ∀ k, k₀ ≤ k → 0 ≤ α k) (hα_le : ∀ k, k₀ ≤ k → α k ≤ M) (n : ℕ) :
    ∑' k : ℕ, (if k < k₀ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) * α k ^ n) =
      (2 : ℝ)⁻¹ ^ k₀ * ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * α (j + k₀) ^ n := by
  have hsum := summable_if_lt_inv_two_pow_mul_pow hM hα_nn hα_le n
  rw [← hsum.sum_add_tsum_nat_add k₀, Finset.sum_eq_zero fun k hk ↦ by
    simp [Finset.mem_range.mp hk], zero_add, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hnot : ¬ j + k₀ < k₀ := by omega
  have hpow : (2 : ℝ)⁻¹ ^ (j + k₀ + 1) = (2 : ℝ)⁻¹ ^ k₀ * (2 : ℝ)⁻¹ ^ (j + 1) := by
    rw [← pow_add]; congr 1; ring
  simp only [hnot, ite_false, hpow, mul_assoc]

private theorem quot_tsum_eq_zero_imp_all_zero {b : ℕ → ℝ} (hb_nn : ∀ k, 0 ≤ b k)
    (h0 : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * (b k / (1 + b k)) = 0) : ∀ k : ℕ, b k = 0 := by
  intro k
  have hsum_b : Summable fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1) * (b j / (1 + b j)) :=
    summable_inv_two_pow_succ.of_nonneg_of_le
      (fun j ↦ mul_nonneg (by positivity) (div_nonneg (hb_nn j) (by linarith [hb_nn j])))
      (fun j ↦ mul_le_of_le_one_right (by positivity)
        ((div_le_one (by linarith [hb_nn j])).2 (by linarith [hb_nn j])))
  have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ (k + 1) * (b k / (1 + b k)) :=
    mul_nonneg (by positivity) (div_nonneg (hb_nn k) (by linarith [hb_nn k]))
  have hle : (2 : ℝ)⁻¹ ^ (k + 1) * (b k / (1 + b k)) ≤ 0 :=
    (hsum_b.le_tsum k fun j _ ↦
      mul_nonneg (by positivity) (div_nonneg (hb_nn j) (by linarith [hb_nn j]))).trans h0.le
  have hdiv0 : b k / (1 + b k) = 0 :=
    (mul_eq_zero.mp (le_antisymm hle hnn)).resolve_left (by positivity)
  exact (div_eq_zero_iff.mp hdiv0).resolve_right (by linarith [hb_nn k])

private theorem monotone_quot_tsum_eq_imp_eq {a b : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (hb_nn : ∀ k, 0 ≤ b k) (ha_mono : Monotone a) (hb_mono : Monotone b)
    (heq : ∀ t : ℝ, 0 < t →
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * ((t * a k) / (1 + t * a k)) =
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * ((t * b k) / (1 + t * b k))) :
    ∀ k : ℕ, a k = b k := by
  classical
  have hall_zero : (∀ k, a k = 0) → ∀ k, b k = 0 := fun ha0 ↦
    quot_tsum_eq_zero_imp_all_zero hb_nn <| by
      simpa only [one_mul, ha0, zero_div, mul_zero, tsum_zero] using (heq 1 one_pos).symm
  have hall_zero' : (∀ k, b k = 0) → ∀ k, a k = 0 := fun hb0 ↦
    quot_tsum_eq_zero_imp_all_zero ha_nn <| by
      simpa only [one_mul, hb0, zero_div, mul_zero, tsum_zero] using heq 1 one_pos
  by_cases ha_z : ∀ k, a k = 0
  · exact fun k ↦ by rw [ha_z k, hall_zero ha_z k]
  · have hb_nz : ¬ ∀ k, b k = 0 := fun hb_z ↦ ha_z (hall_zero' hb_z)
    have hex_a : ∃ k : ℕ, 0 < a k := by
      obtain ⟨k, hk⟩ := not_forall.mp ha_z
      exact ⟨k, lt_of_le_of_ne (ha_nn k) (Ne.symm hk)⟩
    have hex_b : ∃ k : ℕ, 0 < b k := by
      obtain ⟨k, hk⟩ := not_forall.mp hb_nz
      exact ⟨k, lt_of_le_of_ne (hb_nn k) (Ne.symm hk)⟩
    let k₁ := Nat.find hex_a; let k₂ := Nat.find hex_b
    have hk₁_pos : 0 < a k₁ := Nat.find_spec hex_a
    have hk₂_pos : 0 < b k₂ := Nat.find_spec hex_b
    have ha_lt : ∀ k < k₁, a k = 0 := fun k hk ↦
      le_antisymm (not_lt.mp (Nat.find_min hex_a hk)) (ha_nn k)
    have hb_lt : ∀ k < k₂, b k = 0 := fun k hk ↦
      le_antisymm (not_lt.mp (Nat.find_min hex_b hk)) (hb_nn k)
    have ha_ge_pos : ∀ k, k₁ ≤ k → 0 < a k := fun k hk ↦ hk₁_pos.trans_le (ha_mono hk)
    have hb_ge_pos : ∀ k, k₂ ≤ k → 0 < b k := fun k hk ↦ hk₂_pos.trans_le (hb_mono hk)
    let α : ℕ → ℝ := fun k ↦ (a k)⁻¹; let β : ℕ → ℝ := fun k ↦ (b k)⁻¹
    let M : ℝ := max (α k₁) (β k₂)
    have hM_pos : 0 < M := lt_of_lt_of_le (inv_pos.mpr hk₁_pos) (le_max_left _ _)
    have hα_nn : ∀ k, k₁ ≤ k → 0 ≤ α k := fun k hk ↦ (inv_pos.mpr (ha_ge_pos k hk)).le
    have hβ_nn : ∀ k, k₂ ≤ k → 0 ≤ β k := fun k hk ↦ (inv_pos.mpr (hb_ge_pos k hk)).le
    have hα_le : ∀ k, k₁ ≤ k → α k ≤ M := fun k hk ↦
      (inv_anti₀ hk₁_pos (ha_mono hk)).trans (le_max_left _ _)
    have hβ_le : ∀ k, k₂ ≤ k → β k ≤ M := fun k hk ↦
      (inv_anti₀ hk₂_pos (hb_mono hk)).trans (le_max_right _ _)
    have hu_eq : ∀ u : ℝ, 0 < u →
        ∑' k : ℕ, (if k < k₁ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) / (1 + u * α k)) =
        ∑' k : ℕ, (if k < k₂ then 0 else (2 : ℝ)⁻¹ ^ (k + 1) / (1 + u * β k)) := by
      have hrewrite : ∀ {s : ℕ → ℝ} {m : ℕ} (hs_lt : ∀ k < m, s k = 0)
          (hs_ge : ∀ k, m ≤ k → 0 < s k) {u : ℝ}, 0 < u →
          (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * ((u⁻¹ * s k) / (1 + u⁻¹ * s k))) =
            fun k : ℕ ↦ if k < m then 0 else (2 : ℝ)⁻¹ ^ (k + 1) / (1 + u * (s k)⁻¹) := by
        intro s m hs_lt hs_ge u hu; ext k; split_ifs with hk
        · simp [hs_lt k hk]
        · have hsk : s k ≠ 0 := (hs_ge k (not_lt.mp hk)).ne'
          field_simp [hu.ne', hsk]; ring
      intro u hu
      simpa only [hrewrite ha_lt ha_ge_pos hu, hrewrite hb_lt hb_ge_pos hu] using
        heq u⁻¹ (inv_pos.mpr hu)
    have hmom_raw := moment_eq_of_one_add_tsum_eq hM_pos hα_nn hα_le hβ_nn hβ_le hu_eq
    have hk₁₂ : k₁ = k₂ := by
      have h0 := hmom_raw 0
      have hA0 := tsum_if_lt_inv_two_pow_succ_mul hM_pos.le hα_nn hα_le 0
      have hB0 := tsum_if_lt_inv_two_pow_succ_mul hM_pos.le hβ_nn hβ_le 0
      simp only [pow_zero, mul_one, tsum_inv_two_pow_succ] at h0 hA0 hB0
      rw [hA0, hB0] at h0
      exact (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).injective h0
    have hmom_shift : ∀ n : ℕ,
        ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * α (j + k₁) ^ n =
        ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * β (j + k₁) ^ n := fun n ↦ by
      have hn := hmom_raw n; rw [← hk₁₂] at hn
      rw [tsum_if_lt_inv_two_pow_succ_mul hM_pos.le hα_nn hα_le n,
        tsum_if_lt_inv_two_pow_succ_mul hM_pos.le (fun k hk ↦ hβ_nn k (hk₁₂ ▸ hk))
          (fun k hk ↦ hβ_le k (hk₁₂ ▸ hk)) n] at hn
      exact mul_left_cancel₀ (by positivity) hn
    have hfg := dyadic_moment_eq_imp_eq
      (fun i j hij ↦ inv_anti₀ (ha_ge_pos (i + k₁) (by omega)) (ha_mono (by omega)))
      (fun i j hij ↦ inv_anti₀ (hb_ge_pos (i + k₁) (by omega)) (hb_mono (by omega)))
      (fun j ↦ hα_nn (j + k₁) (by omega)) (fun j ↦ hβ_nn (j + k₁) (by omega)) hmom_shift
    intro k
    by_cases hk : k < k₁
    · rw [ha_lt k hk, hb_lt k (hk₁₂ ▸ hk)]
    · have hk' : k₁ ≤ k := not_lt.mp hk
      have hjk := hfg (k - k₁); rw [Nat.sub_add_cancel hk'] at hjk
      exact inv_injective hjk

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- **Second Fréchet Isometry Theorem**: for a monotone sequence of seminorms
`p : ℕ → Seminorm 𝕜 E` over `[RCLike 𝕜]` and a linear map `T : E →ₗ[𝕜] E`, `T` is an isometry for
`frechetQuotDist p` if and only if `T` preserves every seminorm `p k`. -/
theorem isometry_frechetQuotDist_iff {p : ℕ → Seminorm 𝕜 E} (hp : Monotone p) (T : E →ₗ[𝕜] E) :
    (∀ x y : E, frechetQuotDist p (T x) (T y) = frechetQuotDist p x y) ↔
      ∀ (x : E) (k : ℕ), p k (T x) = p k x := by
  rw [frechetQuotDist_map_zero_iff_isometry]
  constructor
  · intro hiso x k
    have heq : ∀ t : ℝ, 0 < t →
        ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * ((t * p j x) / (1 + t * p j x)) =
        ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * ((t * p j (T x)) / (1 + t * p j (T x))) := by
      intro t ht
      have htz := hiso (((t : ℝ) : 𝕜) • x)
      have hnorm_t : ‖((t : ℝ) : 𝕜)‖ = t := by rw [RCLike.norm_ofReal, abs_of_pos ht]
      simp only [frechetQuotDist_def, sub_zero, map_smul, map_smul_eq_mul, hnorm_t] at htz
      exact htz.symm
    exact (monotone_quot_tsum_eq_imp_eq
      (fun j ↦ apply_nonneg (p j) x) (fun j ↦ apply_nonneg (p j) (T x))
      (fun i j hij ↦ hp hij x) (fun i j hij ↦ hp hij (T x)) heq k).symm
  · intro hpres x
    simp only [frechetQuotDist_def, sub_zero, hpres]

/-- **Second Fréchet Isometry Theorem** (`1`-indexed `ℕ+` form). -/
theorem isometry_frechetQuotDistOne_iff {p₁ : ℕ+ → Seminorm 𝕜 E} (hp₁ : Monotone p₁)
    (T : E →ₗ[𝕜] E) :
    (∀ x y : E, frechetQuotDistOne p₁ (T x) (T y) = frechetQuotDistOne p₁ x y) ↔
      ∀ (x : E) (k : ℕ+), p₁ k (T x) = p₁ k x := by
  simp only [frechetQuotDistOne_eq_frechetQuotDist]
  have hp_mono : Monotone fun k : ℕ ↦ p₁ k.succPNat :=
    fun m n hmn ↦ hp₁ (Nat.succ_le_succ hmn)
  rw [isometry_frechetQuotDist_iff hp_mono T]
  constructor
  · intro h x k
    simpa only [PNat.succPNat_natPred] using h x k.natPred
  · intro h x k
    exact h x k.succPNat

end SecondIsometry

/-! ### Concrete nontrivial positive and negative witnesses -/

section Witnesses

private noncomputable def finTwoScaledSeminorms (k : ℕ) :
    Seminorm ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ((k + 1 : ℕ) : ℝ≥0) • normSeminorm ℂ (EuclideanSpace ℂ (Fin 2))

private theorem monotone_finTwoScaledSeminorms : Monotone finTwoScaledSeminorms := by
  intro m n hmn x
  have hle : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
  simpa only [finTwoScaledSeminorms, smul_apply, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_natCast, coe_normSeminorm] using mul_le_mul_of_nonneg_right hle (norm_nonneg x)

private theorem withSeminorms_finTwoScaledSeminorms : WithSeminorms finTwoScaledSeminorms := by
  refine (norm_withSeminorms ℂ (EuclideanSpace ℂ (Fin 2))).congr ?_ ?_
  · intro k
    refine ⟨{()}, ((k + 1 : ℕ) : ℝ≥0), fun x ↦ ?_⟩
    simp only [finTwoScaledSeminorms, Seminorm.comp_apply, LinearMap.id_apply, smul_apply,
      NNReal.smul_def, smul_eq_mul, NNReal.coe_natCast, coe_normSeminorm, Finset.sup_singleton]
    exact le_rfl
  · intro _
    refine ⟨{0}, 1, fun x ↦ ?_⟩
    simp [finTwoScaledSeminorms]

/-- Positive nontrivial witness on `EuclideanSpace ℂ (Fin 2)`: with the strictly increasing
monotone generating seminorm sequence `p k = (k + 1 : ℝ≥0) • normSeminorm ℂ _`, the nontrivial
unitary map `T = Complex.I • LinearMap.id` preserves every seminorm and is an isometry for both
`frechetMinDist p` and `frechetQuotDist p`. -/
theorem frechetMetric_euclideanSpace_fin_two_witness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
    IsFrechetSpace ℂ (EuclideanSpace ℂ (Fin 2)) ∧
    ∃ (p : ℕ → Seminorm ℂ (EuclideanSpace ℂ (Fin 2)))
      (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      Monotone p ∧ WithSeminorms p ∧ T ≠ LinearMap.id ∧
      (∀ x y, frechetMinDist p (T x) (T y) = frechetMinDist p x y) ∧
      (∀ x y, frechetQuotDist p (T x) (T y) = frechetQuotDist p x y) ∧
      (∀ x k, p k (T x) = p k x) := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := Complex.I • LinearMap.id
  have hT_ne : T ≠ LinearMap.id := by
    intro h
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have h0 := congr_arg (fun f : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (f e₀) 0) h
    have he₀0 : e₀ 0 = 1 := rfl
    simp only [T, LinearMap.smul_apply, LinearMap.id_apply, PiLp.smul_apply, smul_eq_mul,
      he₀0, mul_one] at h0
    have him := congr_arg Complex.im h0
    norm_num at him
  have hpres : ∀ x k, finTwoScaledSeminorms k (T x) = finTwoScaledSeminorms k x := fun x k ↦ by
    simp [finTwoScaledSeminorms, T, map_smul_eq_mul]
  exact ⟨inferInstance, IsFrechetSpace.of_normed, finTwoScaledSeminorms, T,
    monotone_finTwoScaledSeminorms, withSeminorms_finTwoScaledSeminorms, hT_ne,
    (isometry_frechetMinDist_iff monotone_finTwoScaledSeminorms T).2 hpres,
    (isometry_frechetQuotDist_iff monotone_finTwoScaledSeminorms T).2 hpres, hpres⟩

/-- Negative scaling witness on `EuclideanSpace ℂ (Fin 2)`: `T = (2 : ℂ) • LinearMap.id` fails
to preserve `p 0`, hence fails to be an isometry for both `frechetMinDist p` and
`frechetQuotDist p`. -/
theorem frechetMetric_double_id_not_isometry_witness :
    ∃ (p : ℕ → Seminorm ℂ (EuclideanSpace ℂ (Fin 2)))
      (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      Monotone p ∧ WithSeminorms p ∧
      ¬ (∀ x y, frechetMinDist p (T x) (T y) = frechetMinDist p x y) ∧
      ¬ (∀ x y, frechetQuotDist p (T x) (T y) = frechetQuotDist p x y) := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • LinearMap.id
  have hnot_pres :
      ¬ ∀ (x : EuclideanSpace ℂ (Fin 2)) (k : ℕ),
        finTwoScaledSeminorms k (T x) = finTwoScaledSeminorms k x := by
    intro h
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have h0 := h e₀ 0
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        simp [e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      nlinarith [norm_nonneg e₀]
    simp only [finTwoScaledSeminorms, T, LinearMap.smul_apply, LinearMap.id_apply, smul_apply,
      NNReal.smul_def, smul_eq_mul, NNReal.coe_natCast, coe_normSeminorm, map_smul_eq_mul,
      Complex.norm_ofNat, he₀] at h0
    norm_num at h0
  exact ⟨finTwoScaledSeminorms, T, monotone_finTwoScaledSeminorms,
    withSeminorms_finTwoScaledSeminorms,
    fun h ↦ hnot_pres ((isometry_frechetMinDist_iff monotone_finTwoScaledSeminorms T).1 h),
    fun h ↦ hnot_pres ((isometry_frechetQuotDist_iff monotone_finTwoScaledSeminorms T).1 h)⟩

/-- Sharpness witness showing every seminorm index matters: on `EuclideanSpace ℂ (Fin 2)` with
`p 0 x = ‖x 0‖` and `p (k + 1) x = ‖x‖`, the coordinate swap `S (x₀, x₁) = (x₁, x₀)` preserves the
ambient Euclidean norm (`p (k + 1)` for all `k`) yet fails `p 0`, and therefore is neither a
`frechetMinDist p` nor a `frechetQuotDist p` isometry. -/
theorem frechetMetric_coordSwap_sharpness_witness :
    ∃ (p : ℕ → Seminorm ℂ (EuclideanSpace ℂ (Fin 2)))
      (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      Monotone p ∧ WithSeminorms p ∧ (∀ x, ‖S x‖ = ‖x‖) ∧
      ¬ (∀ x y, frechetMinDist p (S x) (S y) = frechetMinDist p x y) ∧
      ¬ (∀ x y, frechetQuotDist p (S x) (S y) = frechetQuotDist p x y) := by
  let proj0 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let q0 : Seminorm ℂ (EuclideanSpace ℂ (Fin 2)) := (normSeminorm ℂ ℂ).comp proj0
  let p : ℕ → Seminorm ℂ (EuclideanSpace ℂ (Fin 2)) := fun k ↦ match k with
    | 0 => q0
    | _ + 1 => normSeminorm ℂ (EuclideanSpace ℂ (Fin 2))
  let S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ x (Equiv.swap (0 : Fin 2) 1 i)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  have hq0_le : ∀ x : EuclideanSpace ℂ (Fin 2), q0 x ≤ ‖x‖ := fun x ↦ by
    change ‖x 0‖ ≤ ‖x‖
    exact PiLp.norm_apply_le x 0
  have hp_mono : Monotone p := fun m n hmn x ↦ by
    cases m with
    | zero =>
      cases n with
      | zero => exact le_rfl
      | succ n => exact hq0_le x
    | succ m =>
      cases n with
      | zero => omega
      | succ n => exact le_rfl
  have hp_ws : WithSeminorms p := by
    refine (norm_withSeminorms ℂ (EuclideanSpace ℂ (Fin 2))).congr ?_ ?_
    · intro k
      refine ⟨{()}, 1, fun x ↦ ?_⟩
      cases k with
      | zero => simpa [one_smul] using hq0_le x
      | succ k => simp [p]
    · intro _
      refine ⟨{1}, 1, fun x ↦ ?_⟩
      simp [p]
  have hS_norm : ∀ x : EuclideanSpace ℂ (Fin 2), ‖S x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖S x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖x (Equiv.swap (0 : Fin 2) 1 0)‖ ^ 2 + ‖x (Equiv.swap (0 : Fin 2) 1 1)‖ ^ 2 =
        ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
    nlinarith [norm_nonneg (S x), norm_nonneg x]
  have hnot_pres : ¬ ∀ (x : EuclideanSpace ℂ (Fin 2)) (k : ℕ), p k (S x) = p k x := by
    intro h
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have h0 := h e₀ 0
    have hSe₀ : (S e₀) 0 = 0 := rfl
    have he₀ : e₀ 0 = 1 := rfl
    change ‖(S e₀) 0‖ = ‖e₀ 0‖ at h0
    rw [hSe₀, he₀, norm_zero, norm_one] at h0
    norm_num at h0
  exact ⟨p, S, hp_mono, hp_ws, hS_norm,
    fun h ↦ hnot_pres ((isometry_frechetMinDist_iff hp_mono S).1 h),
    fun h ↦ hnot_pres ((isometry_frechetQuotDist_iff hp_mono S).1 h)⟩

end Witnesses

end Seminorm
