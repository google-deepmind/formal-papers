/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Radon's Inequality, Titu's Lemma, and the Weighted AM–HM Inequality

This module develops the finite-sum theory of **Radon's inequality**, its quadratic
specialization **Titu's / Engel's lemma** (Sedrakyan's inequality), and the **weighted
arithmetic–harmonic mean (AM–HM) inequality**, together with exact equality and strict inequality
characterizations and concrete sharpness witnesses on `Fin 2`.

For a nonempty finite index set `s : Finset ι`, nonnegative numerators `x : ι → ℝ`, positive
denominators `a : ι → ℝ`, and `p > 0`, **Radon's inequality** states
`(∑ i ∈ s, x i) ^ (p + 1) / (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, x i ^ (p + 1) / a i ^ p`,
proved via Jensen's inequality for the strictly convex map `t ↦ t ^ (p + 1)` on `[0, ∞)` with
normalized weights `a i / ∑ j ∈ s, a j`. Strict convexity yields exact proportionality equality:
equality holds if and only if `x i / a i = x j / a j` for all `i, j ∈ s`.

At `p = 1`, **Titu's / Engel's lemma** admits an exact algebraic sum-of-squares remainder identity
valid for arbitrary signed numerators `x : ι → ℝ` without `rpow` casts or nonemptiness
hypotheses. Restricting to the nonzero-weight support `{i ∈ s | ω i ≠ 0}` then yields the
denominator-cleared and quotient forms of the **weighted AM–HM inequality** for nonnegative weights
with positive sum, characterizing equality by constancy of `x` on the positive-weight support.

## Main declarations

* `Real.rpow_sum_div_sum_rpow_le`, `Real.rpow_sum_div_sum_rpow_eq_iff`,
  `Real.rpow_sum_div_sum_rpow_lt_iff`: Radon's inequality for `p > 0`, proportionality equality
  characterization, and strict inequality characterization.
* `Real.rpow_sum_le_sum_rpow_mul_sum_rpow_div`,
  `Real.rpow_sum_eq_sum_rpow_mul_sum_rpow_div_iff`: denominator-cleared Radon's inequality and
  equality characterization.
* `Real.rpow_sum_div_sum_rpow_sub_one_le`, `Real.rpow_sum_div_sum_rpow_sub_one_eq_iff`: `q > 1`
  exponent form of Radon's inequality and equality condition.
* `Real.pow_sum_div_sum_pow_le`, `Real.pow_sum_div_sum_pow_eq_iff`: natural-exponent Radon's
  inequality for `0 < n` without `rpow` casts.
* `Real.sum_sq_div_sub_sq_sum_div`, `Real.sq_sum_div_sum_le_sum_sq_div`,
  `Real.sq_sum_div_sum_eq_sum_sq_div_iff`, `Real.sq_sum_div_sum_lt_sum_sq_div_iff`,
  `Real.sq_sum_le_sum_mul_sum_sq_div`, `Real.sq_sum_eq_sum_mul_sum_sq_div_iff`: exact variance
  remainder identity, Titu's / Engel's lemma for arbitrary signed numerators, and
  denominator-cleared forms with equality characterizations.
* `Real.sum_sq_le_sum_mul_mul_sum_div`, `Real.sum_sq_eq_sum_mul_mul_sum_div_iff`,
  `Real.sum_sq_eq_sum_mul_mul_sum_div_iff_of_pos`: denominator-cleared weighted AM–HM inequality
  and equality characterizations for nonnegative and strictly positive weights.
* `Real.weightedHarmonicMean_le_weightedArithmeticMean`,
  `Real.weightedHarmonicMean_eq_weightedArithmeticMean_iff`,
  `Real.weightedHarmonicMean_lt_weightedArithmeticMean_iff`,
  `Real.weightedHarmonicMean_eq_weightedArithmeticMean_iff_of_pos`,
  `Real.weightedHarmonicMean_lt_weightedArithmeticMean_iff_of_pos`: quotient-form weighted AM–HM
  inequality, equality characterizations (general nonnegative and positive-weight), and strict
  inequality characterizations.
* `Real.inv_sum_div_le_sum_mul_of_sum_eq_one`, `Real.inv_sum_div_eq_sum_mul_iff_of_sum_eq_one`,
  `Real.harmonicMean_le_arithmeticMean`, `Real.card_sq_le_sum_mul_sum_inv`,
  `Real.harmonicMean_eq_arithmeticMean_iff`, `Real.card_sq_eq_sum_mul_sum_inv_iff`:
  probability-simplex and unweighted AM–HM specializations.
* `Real.radon_fin_two_strict_witness`, `Real.radon_fin_two_eq_witness`,
  `Real.weighted_am_hm_zero_weight_witness`, `Real.weighted_am_hm_neg_counterexample`,
  `Real.radon_fin_two_neg_x_counterexample`, `Real.titu_fin_two_neg_a_counterexample`: concrete
  `Fin 2` strict-inequality, non-constant equality, zero-weight sharpness, and negative-term
  counterexample witnesses.

## References

* Kinkar Chandra Das, B. R. Rakshith, Wojciech Macek, *Bounds on the Inverse symmetric division
  deg index and the relation with other topological indices of graphs*, arXiv:2408.05424 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

section Radon

variable {ι : Type*} {s : Finset ι} {x a : ι → ℝ} {p q : ℝ} {n : ℕ}

private lemma radon_jensen_lhs_eq (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, 0 < a i) (p : ℝ) :
    (∑ i ∈ s, (a i / ∑ j ∈ s, a j) • (x i / a i)) ^ (p + 1) =
      ((∑ i ∈ s, x i) ^ (p + 1) / (∑ i ∈ s, a i) ^ p) / ∑ i ∈ s, a i := by
  have hA : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hs
  have hsum_smul : ∑ i ∈ s, (a i / ∑ j ∈ s, a j) • (x i / a i) =
      (∑ i ∈ s, x i) / ∑ i ∈ s, a i := by
    have hterm : ∀ i ∈ s, (a i / ∑ j ∈ s, a j) • (x i / a i) = x i / ∑ j ∈ s, a j := by
      intro i hi
      rw [smul_eq_mul]
      field_simp [(ha i hi).ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  rw [hsum_smul, Real.div_rpow (Finset.sum_nonneg hx) hA.le, Real.rpow_add hA, Real.rpow_one,
    div_div]

private lemma radon_jensen_rhs_eq (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, 0 < a i) (p : ℝ) :
    ∑ i ∈ s, (a i / ∑ j ∈ s, a j) • ((x i / a i) ^ (p + 1)) =
      (∑ i ∈ s, x i ^ (p + 1) / a i ^ p) / ∑ i ∈ s, a i := by
  have hA : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hs
  have hterm : ∀ i ∈ s, (a i / ∑ j ∈ s, a j) • ((x i / a i) ^ (p + 1)) =
      (x i ^ (p + 1) / a i ^ p) / ∑ j ∈ s, a j := by
    intro i hi
    rw [smul_eq_mul, Real.div_rpow (hx i hi) (ha i hi).le, Real.rpow_add (ha i hi), Real.rpow_one]
    field_simp [(ha i hi).ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]

/-- **Radon's inequality** for real exponent `p > 0`: for a nonempty finite set `s`, nonnegative
`x` (`0 ≤ x i`, which covers `0 < x i` as well), and strictly positive `a` (`0 < a i`),
`(∑ i ∈ s, x i) ^ (p + 1) / (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, x i ^ (p + 1) / a i ^ p`. -/
theorem rpow_sum_div_sum_rpow_le (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, 0 < a i) (hp : 0 < p) :
    (∑ i ∈ s, x i) ^ (p + 1) / (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, x i ^ (p + 1) / a i ^ p := by
  have hA : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hs
  have hw₀ : ∀ i ∈ s, 0 ≤ a i / ∑ j ∈ s, a j := fun i hi ↦ div_nonneg (ha i hi).le hA.le
  have hw₁ : ∑ i ∈ s, a i / ∑ j ∈ s, a j = 1 := by
    rw [← Finset.sum_div, div_self hA.ne']
  have hz : ∀ i ∈ s, x i / a i ∈ Set.Ici (0 : ℝ) := fun i hi ↦
    div_nonneg (hx i hi) (ha i hi).le
  have hconv : StrictConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (p + 1)) :=
    strictConvexOn_rpow (by linarith)
  have hjensen := hconv.convexOn.map_sum_le hw₀ hw₁ hz
  rw [radon_jensen_lhs_eq hs hx ha p, radon_jensen_rhs_eq hs hx ha p] at hjensen
  exact (div_le_div_iff_of_pos_right hA).mp hjensen

/-- **Equality case of Radon's inequality** for `p > 0`: for a nonempty finite set `s`, nonnegative
`x` (including `0 < x i`), and positive `a`, equality holds if and only if `x i / a i = x j / a j`
for all `i, j ∈ s`. -/
theorem rpow_sum_div_sum_rpow_eq_iff (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, 0 < a i) (hp : 0 < p) :
    (∑ i ∈ s, x i) ^ (p + 1) / (∑ i ∈ s, a i) ^ p = ∑ i ∈ s, x i ^ (p + 1) / a i ^ p ↔
      ∀ i ∈ s, ∀ j ∈ s, x i / a i = x j / a j := by
  have hA : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hs
  have hw : ∀ i ∈ s, 0 < a i / ∑ j ∈ s, a j := fun i hi ↦ div_pos (ha i hi) hA
  have hw₁ : ∑ i ∈ s, a i / ∑ j ∈ s, a j = 1 := by
    rw [← Finset.sum_div, div_self hA.ne']
  have hz : ∀ i ∈ s, x i / a i ∈ Set.Ici (0 : ℝ) := fun i hi ↦
    div_nonneg (hx i hi) (ha i hi).le
  have hconv : StrictConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (p + 1)) :=
    strictConvexOn_rpow (by linarith)
  have hjensen := hconv.map_sum_eq_iff_of_pos hw hw₁ hz
  rw [radon_jensen_lhs_eq hs hx ha p, radon_jensen_rhs_eq hs hx ha p, div_left_inj₀ hA.ne']
    at hjensen
  exact hjensen.trans ⟨fun h i hi j hj ↦ h hi hj, fun h _ hi _ hj ↦ h _ hi _ hj⟩

/-- **Strict inequality characterization for Radon's inequality** (`p > 0`): strict inequality holds
if and only if the ratios `x i / a i` are not constant on `s`. -/
theorem rpow_sum_div_sum_rpow_lt_iff (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, 0 < a i) (hp : 0 < p) :
    (∑ i ∈ s, x i) ^ (p + 1) / (∑ i ∈ s, a i) ^ p < ∑ i ∈ s, x i ^ (p + 1) / a i ^ p ↔
      ∃ i ∈ s, ∃ j ∈ s, x i / a i ≠ x j / a j := by
  have hle := rpow_sum_div_sum_rpow_le hs hx ha hp
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, rpow_sum_div_sum_rpow_eq_iff hs hx ha hp]
  push Not
  rfl

/-- **Denominator-cleared Radon's inequality** for `p > 0`:
`(∑ i ∈ s, x i) ^ (p + 1) ≤ (∑ i ∈ s, a i) ^ p * ∑ i ∈ s, x i ^ (p + 1) / a i ^ p`. -/
theorem rpow_sum_le_sum_rpow_mul_sum_rpow_div (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, 0 < a i) (hp : 0 < p) :
    (∑ i ∈ s, x i) ^ (p + 1) ≤ (∑ i ∈ s, a i) ^ p * ∑ i ∈ s, x i ^ (p + 1) / a i ^ p := by
  have hAp : 0 < (∑ i ∈ s, a i) ^ p := Real.rpow_pos_of_pos (Finset.sum_pos ha hs) p
  rw [mul_comm]
  exact (div_le_iff₀ hAp).mp (rpow_sum_div_sum_rpow_le hs hx ha hp)

/-- **Equality case of denominator-cleared Radon's inequality** for `p > 0`: equality holds if
and only if `x i / a i = x j / a j` for all `i, j ∈ s`. -/
theorem rpow_sum_eq_sum_rpow_mul_sum_rpow_div_iff (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, 0 < a i) (hp : 0 < p) :
    (∑ i ∈ s, x i) ^ (p + 1) = (∑ i ∈ s, a i) ^ p * ∑ i ∈ s, x i ^ (p + 1) / a i ^ p ↔
      ∀ i ∈ s, ∀ j ∈ s, x i / a i = x j / a j := by
  have hAp : 0 < (∑ i ∈ s, a i) ^ p := Real.rpow_pos_of_pos (Finset.sum_pos ha hs) p
  rw [mul_comm, ← div_eq_iff hAp.ne']
  exact rpow_sum_div_sum_rpow_eq_iff hs hx ha hp

/-- **Radon's inequality** in `(q, q - 1)` exponent form for `q > 1`:
`(∑ i ∈ s, x i) ^ q / (∑ i ∈ s, a i) ^ (q - 1) ≤ ∑ i ∈ s, x i ^ q / a i ^ (q - 1)`. -/
theorem rpow_sum_div_sum_rpow_sub_one_le (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, 0 < a i) (hq : 1 < q) :
    (∑ i ∈ s, x i) ^ q / (∑ i ∈ s, a i) ^ (q - 1) ≤ ∑ i ∈ s, x i ^ q / a i ^ (q - 1) := by
  simpa only [sub_add_cancel] using rpow_sum_div_sum_rpow_le hs hx ha (sub_pos.mpr hq)

/-- **Equality case of Radon's inequality** in `(q, q - 1)` exponent form for `q > 1`: equality
holds if and only if `x i / a i = x j / a j` for all `i, j ∈ s`. -/
theorem rpow_sum_div_sum_rpow_sub_one_eq_iff (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, 0 < a i) (hq : 1 < q) :
    (∑ i ∈ s, x i) ^ q / (∑ i ∈ s, a i) ^ (q - 1) = ∑ i ∈ s, x i ^ q / a i ^ (q - 1) ↔
      ∀ i ∈ s, ∀ j ∈ s, x i / a i = x j / a j := by
  simpa only [sub_add_cancel] using rpow_sum_div_sum_rpow_eq_iff hs hx ha (sub_pos.mpr hq)

/-- **Natural-exponent Radon's inequality** for `0 < n` without `rpow` casts:
`(∑ i ∈ s, x i) ^ (n + 1) / (∑ i ∈ s, a i) ^ n ≤ ∑ i ∈ s, x i ^ (n + 1) / a i ^ n`. -/
theorem pow_sum_div_sum_pow_le (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, 0 < a i) (hn : 0 < n) :
    (∑ i ∈ s, x i) ^ (n + 1) / (∑ i ∈ s, a i) ^ n ≤ ∑ i ∈ s, x i ^ (n + 1) / a i ^ n := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hradon := rpow_sum_div_sum_rpow_le hs hx ha hp
  simpa only [← Nat.cast_succ, Real.rpow_natCast] using hradon

/-- **Equality case of natural-exponent Radon's inequality** for `0 < n`: equality holds if and
only if `x i / a i = x j / a j` for all `i, j ∈ s`. -/
theorem pow_sum_div_sum_pow_eq_iff (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, 0 < a i) (hn : 0 < n) :
    (∑ i ∈ s, x i) ^ (n + 1) / (∑ i ∈ s, a i) ^ n = ∑ i ∈ s, x i ^ (n + 1) / a i ^ n ↔
      ∀ i ∈ s, ∀ j ∈ s, x i / a i = x j / a j := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hradon := rpow_sum_div_sum_rpow_eq_iff hs hx ha hp
  simpa only [← Nat.cast_succ, Real.rpow_natCast] using hradon

end Radon

/-! ### Titu's / Engel's lemma (`p = 1`, signed numerators) -/

section Titu

variable {ι : Type*} {s : Finset ι} {x a : ι → ℝ}

/-- **Exact quadratic remainder identity for Titu's / Engel's lemma**: for arbitrary signed
`x : ι → ℝ` and positive denominators `a : ι → ℝ` (`0 < a i` on `s`),
`∑ i ∈ s, x i ^ 2 / a i - (∑ i ∈ s, x i) ^ 2 / ∑ i ∈ s, a i` equals the weighted variance
`∑ i ∈ s, a i * (x i / a i - (∑ j ∈ s, x j) / ∑ j ∈ s, a j) ^ 2`. -/
theorem sum_sq_div_sub_sq_sum_div (ha : ∀ i ∈ s, 0 < a i) :
    ∑ i ∈ s, x i ^ 2 / a i - (∑ i ∈ s, x i) ^ 2 / ∑ i ∈ s, a i =
      ∑ i ∈ s, a i * (x i / a i - (∑ j ∈ s, x j) / ∑ j ∈ s, a j) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hA : 0 < ∑ j ∈ s, a j := Finset.sum_pos ha hs
    set A : ℝ := ∑ j ∈ s, a j
    set X : ℝ := ∑ j ∈ s, x j
    have hterm : ∀ i ∈ s, a i * (x i / a i - X / A) ^ 2 =
        x i ^ 2 / a i - 2 * (X / A) * x i + (X / A) ^ 2 * a i := by
      intro i hi
      have hai : a i ≠ 0 := (ha i hi).ne'
      field_simp [hai]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    change ∑ i ∈ s, x i ^ 2 / a i - X ^ 2 / A =
      ∑ i ∈ s, x i ^ 2 / a i - 2 * (X / A) * X + (X / A) ^ 2 * A
    field_simp [hA.ne']
    ring

/-- **Titu's / Engel's lemma** (Sedrakyan's inequality, `p = 1` Radon without `rpow` casts): for
arbitrary signed `x : ι → ℝ` and positive `a : ι → ℝ` (`0 < a i` on `s`),
`(∑ i ∈ s, x i) ^ 2 / (∑ i ∈ s, a i) ≤ ∑ i ∈ s, x i ^ 2 / a i`. -/
theorem sq_sum_div_sum_le_sum_sq_div (ha : ∀ i ∈ s, 0 < a i) :
    (∑ i ∈ s, x i) ^ 2 / (∑ i ∈ s, a i) ≤ ∑ i ∈ s, x i ^ 2 / a i := by
  rw [← sub_nonneg, sum_sq_div_sub_sq_sum_div ha]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi).le (sq_nonneg _)

/-- **Equality case of Titu's / Engel's lemma**: for arbitrary signed `x : ι → ℝ` and positive
`a : ι → ℝ` (`0 < a i` on `s`), equality holds if and only if `x i / a i = x j / a j` for all
`i, j ∈ s`. -/
theorem sq_sum_div_sum_eq_sum_sq_div_iff (ha : ∀ i ∈ s, 0 < a i) :
    (∑ i ∈ s, x i) ^ 2 / (∑ i ∈ s, a i) = ∑ i ∈ s, x i ^ 2 / a i ↔
      ∀ i ∈ s, ∀ j ∈ s, x i / a i = x j / a j := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hA : 0 < ∑ j ∈ s, a j := Finset.sum_pos ha hs
    rw [eq_comm, ← sub_eq_zero, sum_sq_div_sub_sq_sum_div ha, Finset.sum_eq_zero_iff_of_nonneg]
    · constructor
      · intro h i hi j hj
        have hi0 := mul_eq_zero.mp (h i hi)
        have hj0 := mul_eq_zero.mp (h j hj)
        rcases hi0 with hai | hxi
        · exact absurd hai (ha i hi).ne'
        rcases hj0 with haj | hxj
        · exact absurd haj (ha j hj).ne'
        have hxi' : x i / a i = (∑ k ∈ s, x k) / ∑ k ∈ s, a k :=
          sub_eq_zero.mp (sq_eq_zero_iff.mp hxi)
        have hxj' : x j / a j = (∑ k ∈ s, x k) / ∑ k ∈ s, a k :=
          sub_eq_zero.mp (sq_eq_zero_iff.mp hxj)
        exact hxi'.trans hxj'.symm
      · intro h i hi
        have hconst : ∑ k ∈ s, x k = (∑ k ∈ s, a k) * (x i / a i) := by
          calc
            ∑ k ∈ s, x k = ∑ k ∈ s, a k * (x i / a i) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [← h k hk i hi, mul_div_cancel₀ _ (ha k hk).ne']
            _ = (∑ k ∈ s, a k) * (x i / a i) := (Finset.sum_mul s a (x i / a i)).symm
        rw [hconst, mul_div_cancel_left₀ _ hA.ne', sub_self, zero_pow two_ne_zero, mul_zero]
    · intro i hi
      exact mul_nonneg (ha i hi).le (sq_nonneg _)

/-- **Strict inequality characterization for Titu's / Engel's lemma**: strict inequality holds if
and only if `x i / a i ≠ x j / a j` for some `i, j ∈ s`. -/
theorem sq_sum_div_sum_lt_sum_sq_div_iff (ha : ∀ i ∈ s, 0 < a i) :
    (∑ i ∈ s, x i) ^ 2 / (∑ i ∈ s, a i) < ∑ i ∈ s, x i ^ 2 / a i ↔
      ∃ i ∈ s, ∃ j ∈ s, x i / a i ≠ x j / a j := by
  rw [lt_iff_le_and_ne, and_iff_right (sq_sum_div_sum_le_sum_sq_div ha), ne_eq,
    sq_sum_div_sum_eq_sum_sq_div_iff ha]
  push Not
  rfl

/-- **Denominator-cleared Titu's / Engel's lemma**: for arbitrary signed `x : ι → ℝ` and positive
`a : ι → ℝ` (`0 < a i` on `s`), `(∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, x i ^ 2 / a i`. -/
theorem sq_sum_le_sum_mul_sum_sq_div (ha : ∀ i ∈ s, 0 < a i) :
    (∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, x i ^ 2 / a i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [mul_comm, ← div_le_iff₀ (Finset.sum_pos ha hs)]
    exact sq_sum_div_sum_le_sum_sq_div ha

/-- **Equality case of denominator-cleared Titu's / Engel's lemma**: equality holds if and only
if `x i / a i = x j / a j` for all `i, j ∈ s`. -/
theorem sq_sum_eq_sum_mul_sum_sq_div_iff (ha : ∀ i ∈ s, 0 < a i) :
    (∑ i ∈ s, x i) ^ 2 = (∑ i ∈ s, a i) * ∑ i ∈ s, x i ^ 2 / a i ↔
      ∀ i ∈ s, ∀ j ∈ s, x i / a i = x j / a j := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [mul_comm, ← div_eq_iff (Finset.sum_pos ha hs).ne']
    exact sq_sum_div_sum_eq_sum_sq_div_iff ha

end Titu

/-! ### Weighted arithmetic–harmonic mean (AM–HM) inequality -/

section WeightedAMHM

variable {ι : Type*} {s : Finset ι} {ω x : ι → ℝ}

private lemma sum_div_pos_of_sum_pos (hω₀ : ∀ i ∈ s, 0 ≤ ω i) (hωsum : 0 < ∑ i ∈ s, ω i)
    (hx : ∀ i ∈ s, 0 < x i) :
    0 < ∑ i ∈ s, ω i / x i := by
  obtain ⟨i₀, hi₀, hωi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hωsum.ne'
  have hpos : 0 < ω i₀ / x i₀ := div_pos ((hω₀ i₀ hi₀).lt_of_ne' hωi₀) (hx i₀ hi₀)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun i hi ↦ div_nonneg (hω₀ i hi) (hx i hi).le) hi₀)

/-- **Denominator-cleared weighted AM–HM inequality**: for nonnegative weights `ω` and positive
values `x` on `s`, `(∑ i ∈ s, ω i) ^ 2 ≤ (∑ i ∈ s, ω i * x i) * (∑ i ∈ s, ω i / x i)`. -/
theorem sum_sq_le_sum_mul_mul_sum_div (hω₀ : ∀ i ∈ s, 0 ≤ ω i) (hx : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ω i) ^ 2 ≤ (∑ i ∈ s, ω i * x i) * (∑ i ∈ s, ω i / x i) := by
  classical
  let t : Finset ι := s.filter (fun i ↦ ω i ≠ 0)
  have ht_pos : ∀ i ∈ t, 0 < ω i * x i := by
    intro i hi
    obtain ⟨his, hωi⟩ := Finset.mem_filter.mp hi
    exact mul_pos ((hω₀ i his).lt_of_ne' hωi) (hx i his)
  have htitu := sq_sum_le_sum_mul_sum_sq_div (x := ω) ht_pos
  have hω_sum : ∑ i ∈ t, ω i = ∑ i ∈ s, ω i :=
    Finset.sum_filter_of_ne fun _ _ h ↦ h
  have hmul_sum : ∑ i ∈ t, ω i * x i = ∑ i ∈ s, ω i * x i :=
    Finset.sum_filter_of_ne fun _ _ h ↦ left_ne_zero_of_mul h
  have hdiv_sum : ∑ i ∈ t, ω i ^ 2 / (ω i * x i) = ∑ i ∈ s, ω i / x i := by
    calc
      ∑ i ∈ t, ω i ^ 2 / (ω i * x i) = ∑ i ∈ t, ω i / x i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hωi : ω i ≠ 0 := (Finset.mem_filter.mp hi).2
        field_simp [hωi]
      _ = ∑ i ∈ s, ω i / x i :=
        Finset.sum_filter_of_ne fun _ _ h ↦ left_ne_zero_of_mul h
  simpa only [hω_sum, hmul_sum, hdiv_sum] using htitu

/-- **Equality case of denominator-cleared weighted AM–HM**: for nonnegative weights `ω` and
positive values `x` on `s`, equality holds if and only if all entries of `x` with nonzero weight
are equal. -/
theorem sum_sq_eq_sum_mul_mul_sum_div_iff (hω₀ : ∀ i ∈ s, 0 ≤ ω i) (hx : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ω i) ^ 2 = (∑ i ∈ s, ω i * x i) * (∑ i ∈ s, ω i / x i) ↔
      ∀ i ∈ s, ∀ j ∈ s, ω i ≠ 0 → ω j ≠ 0 → x i = x j := by
  classical
  let t : Finset ι := s.filter (fun i ↦ ω i ≠ 0)
  have ht_pos : ∀ i ∈ t, 0 < ω i * x i := by
    intro i hi
    obtain ⟨his, hωi⟩ := Finset.mem_filter.mp hi
    exact mul_pos ((hω₀ i his).lt_of_ne' hωi) (hx i his)
  have htitu := sq_sum_eq_sum_mul_sum_sq_div_iff (x := ω) ht_pos
  have hω_sum : ∑ i ∈ t, ω i = ∑ i ∈ s, ω i :=
    Finset.sum_filter_of_ne fun _ _ h ↦ h
  have hmul_sum : ∑ i ∈ t, ω i * x i = ∑ i ∈ s, ω i * x i :=
    Finset.sum_filter_of_ne fun _ _ h ↦ left_ne_zero_of_mul h
  have hdiv_sum : ∑ i ∈ t, ω i ^ 2 / (ω i * x i) = ∑ i ∈ s, ω i / x i := by
    calc
      ∑ i ∈ t, ω i ^ 2 / (ω i * x i) = ∑ i ∈ t, ω i / x i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hωi : ω i ≠ 0 := (Finset.mem_filter.mp hi).2
        field_simp [hωi]
      _ = ∑ i ∈ s, ω i / x i :=
        Finset.sum_filter_of_ne fun _ _ h ↦ left_ne_zero_of_mul h
  rw [hω_sum, hmul_sum, hdiv_sum] at htitu
  refine htitu.trans ?_
  constructor
  · intro h i hi j hj hωi hωj
    have hij := h i (Finset.mem_filter.mpr ⟨hi, hωi⟩) j (Finset.mem_filter.mpr ⟨hj, hωj⟩)
    have hinv : (x i)⁻¹ = (x j)⁻¹ := by
      simpa only [div_mul_cancel_left₀ hωi, div_mul_cancel_left₀ hωj, one_div] using hij
    exact inv_inj.mp hinv
  · intro h i hi j hj
    obtain ⟨his, hωi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjs, hωj⟩ := Finset.mem_filter.mp hj
    have hxy := h i his j hjs hωi hωj
    field_simp [hωi, hωj]
    rw [hxy]

/-- **Equality case of denominator-cleared weighted AM–HM (positive weights)**: when `0 < ω i` and
`0 < x i` on `s`, equality holds if and only if `x` is constant on `s`. -/
theorem sum_sq_eq_sum_mul_mul_sum_div_iff_of_pos (hω : ∀ i ∈ s, 0 < ω i)
    (hx : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ω i) ^ 2 = (∑ i ∈ s, ω i * x i) * (∑ i ∈ s, ω i / x i) ↔
      ∀ i ∈ s, ∀ j ∈ s, x i = x j := by
  rw [sum_sq_eq_sum_mul_mul_sum_div_iff (fun i hi ↦ (hω i hi).le) hx]
  exact ⟨fun h i hi j hj ↦ h i hi j hj (hω i hi).ne' (hω j hj).ne',
    fun h i hi j hj _ _ ↦ h i hi j hj⟩

/-- **Weighted AM–HM inequality**: for nonnegative weights `ω` with positive sum `0 < ∑ i ∈ s, ω i`
and positive values `x`, `(∑ i ∈ s, ω i) / (∑ i ∈ s, ω i / x i) ≤ (∑ i ∈ s, ω i * x i) /
(∑ i ∈ s, ω i)`. -/
theorem weightedHarmonicMean_le_weightedArithmeticMean (hω₀ : ∀ i ∈ s, 0 ≤ ω i)
    (hωsum : 0 < ∑ i ∈ s, ω i) (hx : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ω i) / (∑ i ∈ s, ω i / x i) ≤ (∑ i ∈ s, ω i * x i) / (∑ i ∈ s, ω i) := by
  have hH : 0 < ∑ i ∈ s, ω i / x i := sum_div_pos_of_sum_pos hω₀ hωsum hx
  rw [div_le_div_iff₀ hH hωsum, ← sq]
  exact sum_sq_le_sum_mul_mul_sum_div hω₀ hx

/-- **Equality case of the weighted AM–HM inequality**: equality holds if and only if all entries
of `x` carrying a nonzero weight `ω i ≠ 0` are equal. -/
theorem weightedHarmonicMean_eq_weightedArithmeticMean_iff (hω₀ : ∀ i ∈ s, 0 ≤ ω i)
    (hωsum : 0 < ∑ i ∈ s, ω i) (hx : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ω i) / (∑ i ∈ s, ω i / x i) = (∑ i ∈ s, ω i * x i) / (∑ i ∈ s, ω i) ↔
      ∀ i ∈ s, ∀ j ∈ s, ω i ≠ 0 → ω j ≠ 0 → x i = x j := by
  have hH : 0 < ∑ i ∈ s, ω i / x i := sum_div_pos_of_sum_pos hω₀ hωsum hx
  rw [div_eq_div_iff hH.ne' hωsum.ne', ← sq]
  exact sum_sq_eq_sum_mul_mul_sum_div_iff hω₀ hx

/-- **Strict inequality characterization for weighted AM–HM**: strict inequality holds if and only
if two indices in `s` with nonzero weights have distinct values of `x`. -/
theorem weightedHarmonicMean_lt_weightedArithmeticMean_iff (hω₀ : ∀ i ∈ s, 0 ≤ ω i)
    (hωsum : 0 < ∑ i ∈ s, ω i) (hx : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ω i) / (∑ i ∈ s, ω i / x i) < (∑ i ∈ s, ω i * x i) / (∑ i ∈ s, ω i) ↔
      ∃ i ∈ s, ∃ j ∈ s, ω i ≠ 0 ∧ ω j ≠ 0 ∧ x i ≠ x j := by
  rw [lt_iff_le_and_ne,
    and_iff_right (weightedHarmonicMean_le_weightedArithmeticMean hω₀ hωsum hx), ne_eq,
    weightedHarmonicMean_eq_weightedArithmeticMean_iff hω₀ hωsum hx]
  push Not
  rfl

/-- **Equality case of the weighted AM–HM inequality (positive weights)**: on a nonempty `Finset`
with `0 < ω i` and `0 < x i`, equality holds if and only if `x` is constant on `s`. -/
theorem weightedHarmonicMean_eq_weightedArithmeticMean_iff_of_pos (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hx : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ω i) / (∑ i ∈ s, ω i / x i) = (∑ i ∈ s, ω i * x i) / (∑ i ∈ s, ω i) ↔
      ∀ i ∈ s, ∀ j ∈ s, x i = x j := by
  have hω₀ : ∀ i ∈ s, 0 ≤ ω i := fun i hi ↦ (hω i hi).le
  have hωsum : 0 < ∑ i ∈ s, ω i := Finset.sum_pos hω hs
  rw [weightedHarmonicMean_eq_weightedArithmeticMean_iff hω₀ hωsum hx]
  exact ⟨fun h i hi j hj ↦ h i hi j hj (hω i hi).ne' (hω j hj).ne',
    fun h i hi j hj _ _ ↦ h i hi j hj⟩

/-- **Strict inequality characterization for weighted AM–HM (positive weights)**: on a nonempty
`Finset` with `0 < ω i` and `0 < x i`, strict inequality holds if and only if `x` takes at least
two distinct values on `s`. -/
theorem weightedHarmonicMean_lt_weightedArithmeticMean_iff_of_pos (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hx : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ω i) / (∑ i ∈ s, ω i / x i) < (∑ i ∈ s, ω i * x i) / (∑ i ∈ s, ω i) ↔
      ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j := by
  have hω₀ : ∀ i ∈ s, 0 ≤ ω i := fun i hi ↦ (hω i hi).le
  have hωsum : 0 < ∑ i ∈ s, ω i := Finset.sum_pos hω hs
  rw [lt_iff_le_and_ne,
    and_iff_right (weightedHarmonicMean_le_weightedArithmeticMean hω₀ hωsum hx), ne_eq,
    weightedHarmonicMean_eq_weightedArithmeticMean_iff_of_pos hs hω hx]
  push Not
  rfl

/-- **Normalized-weight AM–HM inequality**: when `0 ≤ ω i`, `∑ i ∈ s, ω i = 1`, and `0 < x i`,
`(∑ i ∈ s, ω i / x i)⁻¹ ≤ ∑ i ∈ s, ω i * x i`. -/
theorem inv_sum_div_le_sum_mul_of_sum_eq_one (hω₀ : ∀ i ∈ s, 0 ≤ ω i)
    (hω₁ : ∑ i ∈ s, ω i = 1) (hx : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ω i / x i)⁻¹ ≤ ∑ i ∈ s, ω i * x i := by
  have h := weightedHarmonicMean_le_weightedArithmeticMean hω₀ (hω₁.symm ▸ zero_lt_one) hx
  simpa only [hω₁, one_div, div_one] using h

/-- **Equality case of normalized-weight AM–HM**: when `0 ≤ ω i`, `∑ i ∈ s, ω i = 1`, and
`0 < x i`, equality holds if and only if `x` is constant on the nonzero-weight support. -/
theorem inv_sum_div_eq_sum_mul_iff_of_sum_eq_one (hω₀ : ∀ i ∈ s, 0 ≤ ω i)
    (hω₁ : ∑ i ∈ s, ω i = 1) (hx : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ω i / x i)⁻¹ = ∑ i ∈ s, ω i * x i ↔
      ∀ i ∈ s, ∀ j ∈ s, ω i ≠ 0 → ω j ≠ 0 → x i = x j := by
  have h := weightedHarmonicMean_eq_weightedArithmeticMean_iff hω₀ (hω₁.symm ▸ zero_lt_one) hx
  simpa only [hω₁, one_div, div_one] using h

/-- **Unweighted AM–HM inequality**: for a nonempty `Finset` and positive `x`,
`(s.card : ℝ) / (∑ i ∈ s, (x i)⁻¹) ≤ (∑ i ∈ s, x i) / (s.card : ℝ)`. -/
theorem harmonicMean_le_arithmeticMean (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 < x i) :
    (s.card : ℝ) / (∑ i ∈ s, (x i)⁻¹) ≤ (∑ i ∈ s, x i) / (s.card : ℝ) := by
  have hcard : (0 : ℝ) < ∑ _ ∈ s, (1 : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using Nat.cast_pos.mpr hs.card_pos
  have h := weightedHarmonicMean_le_weightedArithmeticMean (ω := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) hcard hx
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, one_div] using h

/-- **Denominator-cleared unweighted AM–HM inequality**: for positive `x` on `s`,
`(s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, x i) * ∑ i ∈ s, (x i)⁻¹`. -/
theorem card_sq_le_sum_mul_sum_inv (hx : ∀ i ∈ s, 0 < x i) :
    (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, x i) * ∑ i ∈ s, (x i)⁻¹ := by
  have h := sum_sq_le_sum_mul_mul_sum_div (ω := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hx
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, one_div] using h

/-- **Equality case of unweighted AM–HM**: for a nonempty `Finset` and positive `x`, equality
holds if and only if `x` is constant on `s`. -/
theorem harmonicMean_eq_arithmeticMean_iff (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 < x i) :
    (s.card : ℝ) / (∑ i ∈ s, (x i)⁻¹) = (∑ i ∈ s, x i) / (s.card : ℝ) ↔
      ∀ i ∈ s, ∀ j ∈ s, x i = x j := by
  have h := weightedHarmonicMean_eq_weightedArithmeticMean_iff_of_pos hs (ω := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_lt_one) hx
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, one_div] using h

/-- **Equality case of denominator-cleared unweighted AM–HM**: for positive `x` on `s`,
`(s.card : ℝ) ^ 2 = (∑ i ∈ s, x i) * ∑ i ∈ s, (x i)⁻¹` if and only if `x` is constant on `s`. -/
theorem card_sq_eq_sum_mul_sum_inv_iff (hx : ∀ i ∈ s, 0 < x i) :
    (s.card : ℝ) ^ 2 = (∑ i ∈ s, x i) * ∑ i ∈ s, (x i)⁻¹ ↔
      ∀ i ∈ s, ∀ j ∈ s, x i = x j := by
  have h := sum_sq_eq_sum_mul_mul_sum_div_iff_of_pos (ω := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_lt_one) hx
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, one_div] using h

end WeightedAMHM

/-! ### Concrete `Fin 2` witnesses and sharpness counterexamples -/

section Witnesses

/-- Non-constant strict-inequality witness for Radon's inequality on `Fin 2`: with `x = ![1, 4]`
and `a = ![1, 2]`, both tuples are non-constant with distinct ratios `1 ≠ 2`, and strict inequality
holds for every `p > 0`. -/
theorem radon_fin_two_strict_witness {p : ℝ} (hp : 0 < p) :
    let x : Fin 2 → ℝ := ![1, 4]
    let a : Fin 2 → ℝ := ![1, 2]
    x 0 ≠ x 1 ∧ a 0 ≠ a 1 ∧ x 0 / a 0 ≠ x 1 / a 1 ∧
      (∑ i : Fin 2, x i) ^ (p + 1) / (∑ i : Fin 2, a i) ^ p <
        ∑ i : Fin 2, x i ^ (p + 1) / a i ^ p := by
  dsimp only
  let x : Fin 2 → ℝ := ![1, 4]
  let a : Fin 2 → ℝ := ![1, 2]
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ x i := fun i _ ↦ by
    fin_cases i <;> norm_num [x]
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < a i := fun i _ ↦ by
    fin_cases i <;> norm_num [a]
  have hne_x : x 0 ≠ x 1 := by norm_num [x]
  have hne_a : a 0 ≠ a 1 := by norm_num [a]
  have hne_r : x 0 / a 0 ≠ x 1 / a 1 := by norm_num [x, a]
  have hlt : (∑ i : Fin 2, x i) ^ (p + 1) / (∑ i : Fin 2, a i) ^ p <
      ∑ i : Fin 2, x i ^ (p + 1) / a i ^ p :=
    (rpow_sum_div_sum_rpow_lt_iff Finset.univ_nonempty hx ha hp).mpr
      ⟨0, Finset.mem_univ 0, 1, Finset.mem_univ 1, hne_r⟩
  exact ⟨hne_x, hne_a, hne_r, hlt⟩

/-- Non-constant equality witness for Radon's inequality on `Fin 2`: with `x = ![2, 6]` and
`a = ![1, 3]`, both tuples are non-constant while sharing the common ratio `2`, attaining equality
for every `p > 0`. -/
theorem radon_fin_two_eq_witness {p : ℝ} (hp : 0 < p) :
    let x : Fin 2 → ℝ := ![2, 6]
    let a : Fin 2 → ℝ := ![1, 3]
    x 0 ≠ x 1 ∧ a 0 ≠ a 1 ∧ x 0 / a 0 = x 1 / a 1 ∧
      (∑ i : Fin 2, x i) ^ (p + 1) / (∑ i : Fin 2, a i) ^ p =
        ∑ i : Fin 2, x i ^ (p + 1) / a i ^ p := by
  dsimp only
  let x : Fin 2 → ℝ := ![2, 6]
  let a : Fin 2 → ℝ := ![1, 3]
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ x i := fun i _ ↦ by
    fin_cases i <;> norm_num [x]
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < a i := fun i _ ↦ by
    fin_cases i <;> norm_num [a]
  have hne_x : x 0 ≠ x 1 := by norm_num [x]
  have hne_a : a 0 ≠ a 1 := by norm_num [a]
  have heq_r : x 0 / a 0 = x 1 / a 1 := by norm_num [x, a]
  have heq : (∑ i : Fin 2, x i) ^ (p + 1) / (∑ i : Fin 2, a i) ^ p =
      ∑ i : Fin 2, x i ^ (p + 1) / a i ^ p := by
    refine (rpow_sum_div_sum_rpow_eq_iff Finset.univ_nonempty hx ha hp).mpr fun i _ j _ ↦ ?_
    fin_cases i <;> fin_cases j <;> norm_num [x, a]
  exact ⟨hne_x, hne_a, heq_r, heq⟩

/-- Zero-weight sharpness witness for weighted AM–HM on `Fin 2`: taking `ω = ![0, 1]` and
`x = ![2, 3]`, we have `x 0 ≠ x 1` while the weighted harmonic and arithmetic means still coincide
(both equal `3`), showing that positive-weight constancy is the sharp equality condition. -/
theorem weighted_am_hm_zero_weight_witness :
    let ω : Fin 2 → ℝ := ![0, 1]
    let x : Fin 2 → ℝ := ![2, 3]
    (∀ i, 0 ≤ ω i) ∧ 0 < ∑ i : Fin 2, ω i ∧ (∀ i, 0 < x i) ∧ x 0 ≠ x 1 ∧
      (∑ i : Fin 2, ω i) / (∑ i : Fin 2, ω i / x i) =
        (∑ i : Fin 2, ω i * x i) / (∑ i : Fin 2, ω i) := by
  dsimp only
  let ω : Fin 2 → ℝ := ![0, 1]
  let x : Fin 2 → ℝ := ![2, 3]
  have hω₀ : ∀ i, 0 ≤ ω i := fun i ↦ by fin_cases i <;> norm_num [ω]
  have hωsum : 0 < ∑ i : Fin 2, ω i := by
    rw [Fin.sum_univ_two]
    norm_num [ω]
  have hx : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hne : x 0 ≠ x 1 := by norm_num [x]
  have heq : (∑ i : Fin 2, ω i) / (∑ i : Fin 2, ω i / x i) =
      (∑ i : Fin 2, ω i * x i) / (∑ i : Fin 2, ω i) := by
    rw [weightedHarmonicMean_eq_weightedArithmeticMean_iff
      (fun i _ ↦ hω₀ i) hωsum (fun i _ ↦ hx i)]
    intro i _ j _ hωi hωj
    fin_cases i <;> fin_cases j
    · exact absurd (by norm_num [ω]) hωi
    · exact absurd (by norm_num [ω]) hωi
    · exact absurd (by norm_num [ω]) hωj
    · rfl
  exact ⟨hω₀, hωsum, hx, hne, heq⟩

/-- Negative-term sharpness counterexample for weighted AM–HM on `Fin 2`: with `ω = ![1, 1]` and
`x = ![1, -2]`, all denominators and weight sums are strictly positive, yet the arithmetic mean
`-1 / 2` is strictly smaller than the harmonic mean `4` (and `-1 / 2 < 4` in denominator-cleared
form as well). -/
theorem weighted_am_hm_neg_counterexample :
    let ω : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℝ := ![1, -2]
    (∀ i, 0 < ω i) ∧ 0 < ∑ i : Fin 2, ω i ∧ 0 < ∑ i : Fin 2, ω i / x i ∧
      (∑ i : Fin 2, ω i * x i) / (∑ i : Fin 2, ω i) <
        (∑ i : Fin 2, ω i) / (∑ i : Fin 2, ω i / x i) ∧
      (∑ i : Fin 2, ω i * x i) * (∑ i : Fin 2, ω i / x i) < (∑ i : Fin 2, ω i) ^ 2 := by
  dsimp only
  let ω : Fin 2 → ℝ := ![1, 1]
  let x : Fin 2 → ℝ := ![1, -2]
  have hω : ∀ i, 0 < ω i := fun i ↦ by fin_cases i <;> norm_num [ω]
  have hωsum : 0 < ∑ i : Fin 2, ω i := by
    rw [Fin.sum_univ_two]
    norm_num [ω]
  have hHsum : 0 < ∑ i : Fin 2, ω i / x i := by
    rw [Fin.sum_univ_two]
    norm_num [ω, x]
  have hmean : (∑ i : Fin 2, ω i * x i) / (∑ i : Fin 2, ω i) <
      (∑ i : Fin 2, ω i) / (∑ i : Fin 2, ω i / x i) := by
    simp only [Fin.sum_univ_two]
    norm_num [ω, x]
  have hcleared : (∑ i : Fin 2, ω i * x i) * (∑ i : Fin 2, ω i / x i) <
      (∑ i : Fin 2, ω i) ^ 2 := by
    simp only [Fin.sum_univ_two]
    norm_num [ω, x]
  exact ⟨hω, hωsum, hHsum, hmean, hcleared⟩

/-- Negative-numerator sharpness counterexample for Radon's inequality at `p = 2`: with
`x = ![2, -1]` and `a = ![4, 1]`, we have `0 < a i` and `0 < ∑ i, x i`, yet
`∑ i, x i ^ 3 / a i ^ 2 = -1 / 2 < 1 / 25 = (∑ i, x i) ^ 3 / (∑ i, a i) ^ 2`, showing that
nonnegativity `0 ≤ x i` cannot be dropped for `p ≠ 1`. -/
theorem radon_fin_two_neg_x_counterexample :
    let x : Fin 2 → ℝ := ![2, -1]
    let a : Fin 2 → ℝ := ![4, 1]
    (∀ i, 0 < a i) ∧ 0 < ∑ i : Fin 2, x i ∧
      ∑ i : Fin 2, x i ^ ((2 : ℝ) + 1) / a i ^ (2 : ℝ) <
        (∑ i : Fin 2, x i) ^ ((2 : ℝ) + 1) / (∑ i : Fin 2, a i) ^ (2 : ℝ) := by
  dsimp only
  let x : Fin 2 → ℝ := ![2, -1]
  let a : Fin 2 → ℝ := ![4, 1]
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hxsum : 0 < ∑ i : Fin 2, x i := by
    rw [Fin.sum_univ_two]
    norm_num [x]
  have hviol : ∑ i : Fin 2, x i ^ ((2 : ℝ) + 1) / a i ^ (2 : ℝ) <
      (∑ i : Fin 2, x i) ^ ((2 : ℝ) + 1) / (∑ i : Fin 2, a i) ^ (2 : ℝ) := by
    simp only [Fin.sum_univ_two]
    have h3 : (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) := by norm_num
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h3, h2, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    norm_num [x, a]
  exact ⟨ha, hxsum, hviol⟩

/-- Negative-denominator sharpness counterexample for Titu's / Engel's lemma: with `x = ![1, 1]`
and `a = ![2, -1]`, both `0 < x i` and `0 < ∑ i, a i` hold, yet
`∑ i, x i ^ 2 / a i = -1 / 2 < 4 = (∑ i, x i) ^ 2 / (∑ i, a i)`. -/
theorem titu_fin_two_neg_a_counterexample :
    let x : Fin 2 → ℝ := ![1, 1]
    let a : Fin 2 → ℝ := ![2, -1]
    (∀ i, 0 < x i) ∧ 0 < ∑ i : Fin 2, a i ∧
      ∑ i : Fin 2, x i ^ 2 / a i < (∑ i : Fin 2, x i) ^ 2 / (∑ i : Fin 2, a i) := by
  dsimp only
  let x : Fin 2 → ℝ := ![1, 1]
  let a : Fin 2 → ℝ := ![2, -1]
  have hx : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hasum : 0 < ∑ i : Fin 2, a i := by
    rw [Fin.sum_univ_two]
    norm_num [a]
  have hviol : ∑ i : Fin 2, x i ^ 2 / a i < (∑ i : Fin 2, x i) ^ 2 / (∑ i : Fin 2, a i) := by
    simp only [Fin.sum_univ_two]
    norm_num [x, a]
  exact ⟨hx, hasum, hviol⟩

end Witnesses

end Real
