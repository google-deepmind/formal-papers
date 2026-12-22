module

public import PaperLib.NumberTheory.MultipleZeta.CubicZetaProduct
public import PaperLib.NumberTheory.MultipleZeta.MotivicEulerSum
public import PaperLib.NumberTheory.MultipleZeta.OneTwoRecurrence
public import PaperLib.NumberTheory.MultipleZeta.OneTwoZeros
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Analysis.Complex.GrowthToolkit.HadamardPhragmen
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation of Zhao's Alternating $(1, \overline{2})$-Block Euler Sums

This module completes the analytic proof of Zhao's alternating Euler sum evaluation
$$8^{\ell}\,\zeta(\{1, \overline{2}\}_{\ell}) = \zeta(\{3\}_{\ell})
  \qquad (\ell \in \mathbb{N})$$
under standard Lean axioms, by identifying the generating series
$$G(t) = \sum_{\ell = 0}^{\infty} (8t)^{\ell}\,\zeta(\{1, \overline{2}\}_{\ell})$$
with the repeated-three multiple zeta generating function
$$\Phi(t) = \sum_{\ell = 0}^{\infty} \zeta(\{3\}_{\ell})\,t^{\ell}
  = \prod_{j = 1}^{\infty} \left(1 + \frac{t}{j^{3}}\right).$$

## Main declarations

- `MultipleZeta.altOneTwoGen`, `MultipleZeta.altOneTwoGen_def`: complex generating series
  $G(t) = \sum_{\ell = 0}^{\infty} (8t)^{\ell}\,\zeta(\{1, \overline{2}\}_{\ell})$
- `MultipleZeta.altOneTwoGenReal`, `MultipleZeta.altOneTwoGenReal_def`,
  `MultipleZeta.ofReal_altOneTwoGenReal`, `MultipleZeta.altOneTwoGen_zero`,
  `MultipleZeta.altOneTwoGenReal_zero`: real restriction and evaluation at the origin
- `MultipleZeta.summable_norm_altOneTwo_mul_pow`: absolute convergence for every $t \in \mathbb{C}$
- `MultipleZeta.tendsto_altOneTwoPoly`, `MultipleZeta.tendsto_altOneTwoPolyReal`:
  convergence of the finite generating polynomials $S_{k}(t)$ to $G(t)$
- `MultipleZeta.hasFPowerSeriesAt_altOneTwoGen`, `MultipleZeta.differentiable_altOneTwoGen`:
  Taylor power series at $0$ and entireness of $G$
- `MultipleZeta.altOneTwoGen_neg_cube`: vanishing $G(-m^{3}) = 0$ for every $m \ge 1$
- `MultipleZeta.norm_altOneTwoGen_le_exp_of_norm_le_cube`: order-$1/3$ upper bound
  $\|G(t)\| \le \exp(5M)$ whenever $8\|t\| \le M^{3}$ ($M \ge 1$)
- `MultipleZeta.altOneTwoGen_eq_cubicZetaGen`: generating-function identity $G(t) = \Phi(t)$
- `MultipleZeta.eight_pow_mul_ascEulerSum_one_neg_two`: coefficient identity
  $8^{\ell}\,\zeta(\{1, \overline{2}\}_{\ell}) = \zeta(\{3\}_{\ell})$ for all
  $\ell \in \mathbb{N}$

## References

* Ce Xu, Jianqiang Zhao, *On Some Unramified Families of Motivic Euler Sums*, arXiv:2309.06925
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

/-! ### Step 1: Recursive $3/2$-elementary symmetric domination -/

private noncomputable def threeHalvesElemSymm : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, d + 1 =>
    threeHalvesElemSymm k (d + 1) +
      (1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) * threeHalvesElemSymm k d

private lemma threeHalvesElemSymm_nonneg (k d : ℕ) : 0 ≤ threeHalvesElemSymm k d := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero => simp [threeHalvesElemSymm]
    | succ d => simp [threeHalvesElemSymm]
  | succ k ih =>
    cases d with
    | zero => simp [threeHalvesElemSymm]
    | succ d =>
      simp only [threeHalvesElemSymm]
      have h1 := ih (d + 1)
      have h2 := ih d
      positivity

private lemma threeHalvesElemSymm_eq_zero_of_lt {k d : ℕ} (h : k < d) :
    threeHalvesElemSymm k d = 0 := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero => omega
    | succ d => rfl
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [threeHalvesElemSymm]
      rw [ih (by omega : k < d + 1), ih (by omega : k < d)]
      ring

private lemma sum_threeHalvesElemSymm_eq_prod (k : ℕ) (r : ℝ) :
    ∑ d ∈ Finset.range (k + 1), r ^ d * threeHalvesElemSymm k d =
      ∏ j ∈ Finset.range k,
        (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) := by
  induction k with
  | zero =>
    simp [threeHalvesElemSymm]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, mul_add, mul_one]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, threeHalvesElemSymm, mul_one]
    have hsplit :
        ∑ d ∈ Finset.range (k + 1),
            r ^ (d + 1) *
              (threeHalvesElemSymm k (d + 1) +
                1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
                  threeHalvesElemSymm k d) =
          (∑ d ∈ Finset.range (k + 1), r ^ (d + 1) * threeHalvesElemSymm k (d + 1)) +
            (∑ d ∈ Finset.range (k + 1),
              r ^ (d + 1) *
                (1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
                  threeHalvesElemSymm k d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hsplit]
    have hfirst :
        (∑ d ∈ Finset.range (k + 1), r ^ (d + 1) * threeHalvesElemSymm k (d + 1)) + 1 =
          ∑ d ∈ Finset.range (k + 1), r ^ d * threeHalvesElemSymm k d := by
      rw [Finset.sum_range_succ, threeHalvesElemSymm_eq_zero_of_lt (Nat.lt_succ_self k),
        mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp [threeHalvesElemSymm]
    have hsecond :
        (∑ d ∈ Finset.range (k + 1),
            r ^ (d + 1) *
              (1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
                threeHalvesElemSymm k d)) =
          (∑ d ∈ Finset.range (k + 1), r ^ d * threeHalvesElemSymm k d) *
            (r / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [pow_succ]
      ring
    linarith

private lemma inv_mul_sqrt_le_telescope {j : ℕ} (hj : 1 ≤ j) :
    1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤
      2 / Real.sqrt (j : ℝ) - 2 / Real.sqrt ((j + 1 : ℕ) : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hsj_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj_pos
  have hsj1_pos : 0 < Real.sqrt ((j + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hj1_pos
  have hsj_le : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
  have hsq_diff : Real.sqrt ((j + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (j : ℝ) ^ 2 = 1 := by
    rw [Real.sq_sqrt hj1_pos.le, Real.sq_sqrt hj_pos.le]
    push_cast
    ring
  have hprod_le :
      Real.sqrt (j : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) *
          (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)) ≤
        2 * (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
    have h1 : Real.sqrt (j : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      calc
        Real.sqrt (j : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)
            ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hsj_le hsj1_pos.le
        _ = ((j + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hj1_pos.le
    have h2 :
        Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) := by
      linarith
    have h3 :
        (Real.sqrt (j : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) *
            (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)) ≤
          ((j + 1 : ℕ) : ℝ) * (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hrew :
      2 / Real.sqrt (j : ℝ) - 2 / Real.sqrt ((j + 1 : ℕ) : ℝ) =
        2 / (Real.sqrt (j : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) *
          (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ))) := by
    have hsum_pos : 0 < Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ) := by positivity
    field_simp
    nlinarith [hsq_diff]
  rw [hrew]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma sum_Ico_inv_mul_sqrt_le {M k : ℕ} (hM : 1 ≤ M) (hMk : M ≤ k) :
    ∑ j ∈ Finset.Ico M k, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤
      2 / Real.sqrt (M : ℝ) := by
  have hstep :
      ∑ j ∈ Finset.Ico M k, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.Ico M k, (2 / Real.sqrt (j : ℝ) - 2 / Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    exact inv_mul_sqrt_le_telescope (hM.trans (Finset.mem_Ico.mp hj).1)
  have htel :
      ∀ n : ℕ, M ≤ n →
        ∑ j ∈ Finset.Ico M n, (2 / Real.sqrt (j : ℝ) - 2 / Real.sqrt ((j + 1 : ℕ) : ℝ)) =
          2 / Real.sqrt (M : ℝ) - 2 / Real.sqrt (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hn with rfl | hlt
      · simp
      · have hMn : M ≤ n := Nat.lt_succ_iff.mp hlt
        rw [Finset.sum_Ico_succ_top hMn, ih hMn]
        ring
  have hnonneg : (0 : ℝ) ≤ 2 / Real.sqrt (k : ℝ) := by positivity
  linarith [hstep, htel k hMk]

private lemma sum_range_inv_mul_sqrt_le (k : ℕ) :
    ∑ j ∈ Finset.range k, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤ 3 := by
  cases k with
  | zero => simp
  | succ k =>
    have hsplit :
        ∑ j ∈ Finset.range (k + 1), 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) =
          1 + ∑ j ∈ Finset.Ico 1 (k + 1),
            1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
      have h1 : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [h1, Finset.sum_insert (by simp)]
      simp
    rw [hsplit]
    have htail := sum_Ico_inv_mul_sqrt_le (M := 1) (k := k + 1) le_rfl (by omega)
    simp only [Nat.cast_one, Real.sqrt_one, div_one] at htail
    linarith

private lemma pow_add_mul_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    a ^ (d + 1) + ((d + 1 : ℕ) : ℝ) * a ^ d * b ≤ (a + b) ^ (d + 1) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have h1 :
        (a ^ (d + 1) + ((d + 1 : ℕ) : ℝ) * a ^ d * b) * (a + b) ≤
          (a + b) ^ (d + 1) * (a + b) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * a ^ d * b ^ 2 := by positivity
    rw [pow_succ (a + b) (d + 1)]
    have hcast : ((d + 2 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hid :
        (a ^ (d + 1) + ((d + 1 : ℕ) : ℝ) * a ^ d * b) * (a + b) =
          a ^ (d + 2) + ((d + 2 : ℕ) : ℝ) * a ^ (d + 1) * b +
            ((d + 1 : ℕ) : ℝ) * a ^ d * b ^ 2 := by
      rw [hcast, pow_succ a (d + 1), pow_succ a d]
      ring
    linarith

private lemma threeHalvesElemSymm_le_sum_pow_div_factorial (k d : ℕ) :
    threeHalvesElemSymm k d ≤
      (∑ j ∈ Finset.range k, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) ^ d /
        (d.factorial : ℝ) := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero => simp [threeHalvesElemSymm]
    | succ d => simp [threeHalvesElemSymm]
  | succ k ih =>
    cases d with
    | zero => simp [threeHalvesElemSymm]
    | succ d =>
      let S : ℝ :=
        ∑ j ∈ Finset.range k, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))
      let b : ℝ := 1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))
      have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ by positivity
      have hb : 0 ≤ b := by positivity
      have hsum :
          ∑ j ∈ Finset.range (k + 1),
              1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) = S + b := by
        simp [S, b, Finset.sum_range_succ]
      rw [hsum]
      simp only [threeHalvesElemSymm]
      have h1 : threeHalvesElemSymm k (d + 1) ≤ S ^ (d + 1) / ((d + 1).factorial : ℝ) := ih (d + 1)
      have h2 : threeHalvesElemSymm k d ≤ S ^ d / (d.factorial : ℝ) := ih d
      have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
      have hfac : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hcomb :
          S ^ (d + 1) / ((d + 1).factorial : ℝ) + b * (S ^ d / (d.factorial : ℝ)) =
            (S ^ (d + 1) + ((d + 1 : ℕ) : ℝ) * S ^ d * b) / ((d + 1).factorial : ℝ) := by
        rw [hfac]
        have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hdf : (d.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      calc
        threeHalvesElemSymm k (d + 1) + b * threeHalvesElemSymm k d
            ≤ S ^ (d + 1) / ((d + 1).factorial : ℝ) + b * (S ^ d / (d.factorial : ℝ)) := by
          gcongr
        _ = (S ^ (d + 1) + ((d + 1 : ℕ) : ℝ) * S ^ d * b) / ((d + 1).factorial : ℝ) := hcomb
        _ ≤ (S + b) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
          exact div_le_div_of_nonneg_right (pow_add_mul_le_add_pow hS hb d) hfac_pos.le

private lemma threeHalvesElemSymm_le_three_pow_div_factorial (k d : ℕ) :
    threeHalvesElemSymm k d ≤ (3 : ℝ) ^ d / (d.factorial : ℝ) := by
  have h1 := threeHalvesElemSymm_le_sum_pow_div_factorial k d
  have hS_nonneg :
      0 ≤ ∑ j ∈ Finset.range k, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have h2 :
      (∑ j ∈ Finset.range k, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) ^ d ≤
        (3 : ℝ) ^ d :=
    pow_le_pow_left₀ hS_nonneg (sum_range_inv_mul_sqrt_le k) d
  exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))

private lemma abs_altOneTwoHarmonic_and_odd_le (k : ℕ) :
    (∀ l : ℕ, |altOneTwoHarmonic k l| ≤ threeHalvesElemSymm k (2 * l)) ∧
    (∀ l : ℕ,
      |multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse)| ≤
        Real.sqrt ((k + 1 : ℕ) : ℝ) * threeHalvesElemSymm k (2 * l + 1)) := by
  induction k with
  | zero =>
    constructor
    · intro l
      cases l with
      | zero => simp [altOneTwoHarmonic_zero_right, threeHalvesElemSymm]
      | succ l =>
        rw [altOneTwoHarmonic_eq_zero_of_lt (by omega : 0 < 2 * (l + 1)), abs_zero]
        exact threeHalvesElemSymm_nonneg 0 (2 * (l + 1))
    · intro l
      rw [multipleHarmonic_zero_of_ne_nil (by simp), abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (threeHalvesElemSymm_nonneg 0 (2 * l + 1))
  | succ k ih =>
    rcases ih with ⟨ih_even, ih_odd⟩
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsk1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hsk_le : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (k + 1))
    constructor
    · intro l
      cases l with
      | zero => simp [altOneTwoHarmonic_zero_right, threeHalvesElemSymm]
      | succ l =>
        rw [altOneTwoHarmonic_def, altOneTwoList_succ_reverse, multipleHarmonic_cons_succ]
        rw [← altOneTwoList_succ_reverse, ← altOneTwoHarmonic_def]
        have hsgn : |SignedIndex.sgn (.neg 2) ^ (k + 1)| = 1 :=
          SignedIndex.abs_sgn_pow (.neg 2) (k + 1)
        have habs : SignedIndex.abs (.neg 2) = 2 := by simp [SignedIndex.neg_abs]
        have htri := abs_add_le (altOneTwoHarmonic k (l + 1))
          (SignedIndex.sgn (.neg 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ SignedIndex.abs (.neg 2)) *
            multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse))
        have hterm :
            |SignedIndex.sgn (.neg 2) ^ (k + 1) /
                (((k + 1 : ℕ) : ℝ) ^ SignedIndex.abs (.neg 2)) *
                multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse)| =
              1 / (((k + 1 : ℕ) : ℝ) ^ 2) *
                |multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse)| := by
          rw [abs_mul, abs_div, hsgn, habs,
            abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2)]
        have hidx : 2 * (l + 1) = (2 * l + 1) + 1 := by omega
        rw [hidx]
        simp only [threeHalvesElemSymm]
        have hstep1 :
            |altOneTwoHarmonic k (l + 1)| ≤ threeHalvesElemSymm k ((2 * l + 1) + 1) := by
          simpa [hidx] using ih_even (l + 1)
        have hstep2 :
            1 / (((k + 1 : ℕ) : ℝ) ^ 2) *
                |multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse)| ≤
              1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
                threeHalvesElemSymm k (2 * l + 1) := by
          have hmul := mul_le_mul_of_nonneg_left (ih_odd l)
            (by positivity : (0 : ℝ) ≤ 1 / (((k + 1 : ℕ) : ℝ) ^ 2))
          have halg :
              1 / (((k + 1 : ℕ) : ℝ) ^ 2) *
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) * threeHalvesElemSymm k (2 * l + 1)) =
                1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
                  threeHalvesElemSymm k (2 * l + 1) := by
            have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
              Real.sq_sqrt hk1_pos.le
            field_simp
            rw [hsq]
          linarith
        have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        linarith
    · intro l
      rw [multipleHarmonic_cons_succ, ← altOneTwoHarmonic_def]
      have hsgn : |SignedIndex.sgn (.pos 1) ^ (k + 1)| = 1 :=
        SignedIndex.abs_sgn_pow (.pos 1) (k + 1)
      have habs : SignedIndex.abs (.pos 1) = 1 := by simp [SignedIndex.pos_abs]
      have htri := abs_add_le (multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse))
        (SignedIndex.sgn (.pos 1) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ SignedIndex.abs (.pos 1)) *
          altOneTwoHarmonic k l)
      have hterm :
          |SignedIndex.sgn (.pos 1) ^ (k + 1) /
              (((k + 1 : ℕ) : ℝ) ^ SignedIndex.abs (.pos 1)) *
              altOneTwoHarmonic k l| =
            1 / ((k + 1 : ℕ) : ℝ) * |altOneTwoHarmonic k l| := by
        rw [abs_mul, abs_div, hsgn, habs, pow_one, abs_of_pos hk1_pos]
      have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      simp only [threeHalvesElemSymm]
      rw [mul_add]
      have h1 :
          |multipleHarmonic k (.pos 1 :: (altOneTwoList l).reverse)| ≤
            Real.sqrt ((k + 2 : ℕ) : ℝ) * threeHalvesElemSymm k (2 * l + 1) :=
        (ih_odd l).trans
          (mul_le_mul_of_nonneg_right hsk_le (threeHalvesElemSymm_nonneg k (2 * l + 1)))
      have hcoef :
          1 / ((k + 1 : ℕ) : ℝ) ≤
            Real.sqrt ((k + 2 : ℕ) : ℝ) *
              (1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
        have h1eq :
            1 / ((k + 1 : ℕ) : ℝ) =
              Real.sqrt ((k + 1 : ℕ) : ℝ) *
                (1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
          field_simp
        rw [h1eq]
        exact mul_le_mul_of_nonneg_right hsk_le (by positivity)
      have h2 :
          1 / ((k + 1 : ℕ) : ℝ) * |altOneTwoHarmonic k l| ≤
            Real.sqrt ((k + 2 : ℕ) : ℝ) *
              (1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
                threeHalvesElemSymm k (2 * l)) := by
        calc
          1 / ((k + 1 : ℕ) : ℝ) * |altOneTwoHarmonic k l|
              ≤ 1 / ((k + 1 : ℕ) : ℝ) * threeHalvesElemSymm k (2 * l) :=
            mul_le_mul_of_nonneg_left (ih_even l) (by positivity)
          _ ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) *
                (1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) *
                threeHalvesElemSymm k (2 * l) :=
            mul_le_mul_of_nonneg_right hcoef (threeHalvesElemSymm_nonneg k (2 * l))
          _ = Real.sqrt ((k + 2 : ℕ) : ℝ) *
                (1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
                  threeHalvesElemSymm k (2 * l)) := by ring
      linarith

private lemma abs_altOneTwoHarmonic_le_threeHalves (k l : ℕ) :
    |altOneTwoHarmonic k l| ≤ threeHalvesElemSymm k (2 * l) :=
  (abs_altOneTwoHarmonic_and_odd_le k).1 l

private lemma abs_altOneTwoHarmonic_le_nine_pow_div_factorial (k l : ℕ) :
    |altOneTwoHarmonic k l| ≤ (9 : ℝ) ^ l / (l.factorial : ℝ) := by
  have h1 := (abs_altOneTwoHarmonic_le_threeHalves k l).trans
    (threeHalvesElemSymm_le_three_pow_div_factorial k (2 * l))
  have hpow : (3 : ℝ) ^ (2 * l) = (9 : ℝ) ^ l := by
    rw [pow_mul]
    norm_num
  have hfac : (l.factorial : ℝ) ≤ ((2 * l).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : l ≤ 2 * l)
  rw [hpow] at h1
  exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac)

/-! ### Step 2: Generating functions, convergence, entireness, and negative-cube zeros -/

/-- The complex generating function of Zhao's alternating $(1, \overline{2})$-block Euler sums:
$$G(t) = \sum_{\ell = 0}^{\infty} (8t)^{\ell}\,\zeta(\{1, \overline{2}\}_{\ell}).$$ -/
noncomputable def altOneTwoGen (t : ℂ) : ℂ :=
  ∑' l : ℕ, (8 * t) ^ l * (ascEulerSum (altOneTwoList l) : ℂ)

/-- Definitional expansion of `altOneTwoGen`. -/
theorem altOneTwoGen_def (t : ℂ) :
    altOneTwoGen t = ∑' l : ℕ, (8 * t) ^ l * (ascEulerSum (altOneTwoList l) : ℂ) := by
  rfl

/-- The real generating function of Zhao's alternating $(1, \overline{2})$-block Euler sums:
$$G_{\mathbb{R}}(t) = \sum_{\ell = 0}^{\infty} (8t)^{\ell}\,\zeta(\{1, \overline{2}\}_{\ell}).$$ -/
noncomputable def altOneTwoGenReal (t : ℝ) : ℝ :=
  ∑' l : ℕ, (8 * t) ^ l * ascEulerSum (altOneTwoList l)

/-- Definitional expansion of `altOneTwoGenReal`. -/
theorem altOneTwoGenReal_def (t : ℝ) :
    altOneTwoGenReal t = ∑' l : ℕ, (8 * t) ^ l * ascEulerSum (altOneTwoList l) := by
  rfl

/-- Casting `altOneTwoGenReal` to `ℂ` agrees with `altOneTwoGen`. -/
theorem ofReal_altOneTwoGenReal (t : ℝ) :
    (altOneTwoGenReal t : ℂ) = altOneTwoGen (t : ℂ) := by
  rw [altOneTwoGenReal_def, altOneTwoGen_def, Complex.ofReal_tsum]
  congr 1
  ext l
  push_cast
  rfl

/-- The complex generating function `altOneTwoGen` evaluates to `1` at `0`. -/
@[simp]
theorem altOneTwoGen_zero : altOneTwoGen 0 = 1 := by
  rw [altOneTwoGen_def, tsum_eq_single 0]
  · simp [altOneTwoList_zero, ascEulerSum_nil]
  · intro l hl
    simp [zero_pow hl]

/-- The real generating function `altOneTwoGenReal` evaluates to `1` at `0`. -/
@[simp]
theorem altOneTwoGenReal_zero : altOneTwoGenReal 0 = 1 := by
  rw [altOneTwoGenReal_def, tsum_eq_single 0]
  · simp [altOneTwoList_zero, ascEulerSum_nil]
  · intro l hl
    simp [zero_pow hl]

private lemma tendsto_altOneTwoHarmonic (l : ℕ) :
    Tendsto (fun k ↦ altOneTwoHarmonic k l) atTop (𝓝 (ascEulerSum (altOneTwoList l))) := by
  have hhead : ∀ hne : (altOneTwoList l).reverse ≠ [],
      2 ≤ ((altOneTwoList l).reverse.head hne).abs := by
    intro hne
    cases l with
    | zero =>
      simp [altOneTwoList_zero] at hne
    | succ l =>
      have hrev := altOneTwoList_succ_reverse l
      simp [hrev, SignedIndex.neg_abs]
  have hlim := tendsto_multipleHarmonic hhead
  rw [← eulerSum_eq_tsum hhead, ← ascEulerSum_def] at hlim
  simpa [altOneTwoHarmonic_def] using hlim

private lemma abs_ascEulerSum_altOneTwo_le (l : ℕ) :
    |ascEulerSum (altOneTwoList l)| ≤ (9 : ℝ) ^ l / (l.factorial : ℝ) := by
  have hlim : Tendsto (fun k ↦ |altOneTwoHarmonic k l|) atTop
      (𝓝 |ascEulerSum (altOneTwoList l)|) :=
    (continuous_abs.tendsto _).comp (tendsto_altOneTwoHarmonic l)
  exact le_of_tendsto' hlim fun k ↦ abs_altOneTwoHarmonic_le_nine_pow_div_factorial k l

/-- The defining series of `altOneTwoGen t` converges absolutely for every $t \in \mathbb{C}$. -/
theorem summable_norm_altOneTwo_mul_pow (t : ℂ) :
    Summable fun l : ℕ ↦ ‖(8 * t) ^ l * (ascEulerSum (altOneTwoList l) : ℂ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    (Real.summable_pow_div_factorial (72 * ‖t‖))
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  calc
    (8 * ‖t‖) ^ l * |ascEulerSum (altOneTwoList l)|
        ≤ (8 * ‖t‖) ^ l * ((9 : ℝ) ^ l / (l.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (abs_ascEulerSum_altOneTwo_le l) (by positivity)
    _ = (72 * ‖t‖) ^ l / (l.factorial : ℝ) := by
      rw [← mul_div_assoc, ← mul_pow]
      ring_nf

/-- The finite generating polynomials `altOneTwoPoly k t` converge to `altOneTwoGen t` for every
$t \in \mathbb{C}$. -/
theorem tendsto_altOneTwoPoly (t : ℂ) :
    Tendsto (fun k ↦ altOneTwoPoly k t) atTop (𝓝 (altOneTwoGen t)) := by
  let f : ℕ → ℕ → ℂ := fun k l ↦
    if l ≤ k then (8 * t) ^ l * (altOneTwoHarmonic k l : ℂ) else 0
  have hf_tsum : ∀ k, altOneTwoPoly k t = ∑' l : ℕ, f k l := by
    intro k
    rw [altOneTwoPoly_def]
    symm
    rw [tsum_eq_sum (s := Finset.range (k + 1))]
    · exact Finset.sum_congr rfl fun l hl ↦ by
        simp [f, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)]
    · intro l hl
      rw [Finset.mem_range, Nat.lt_succ_iff] at hl
      simp [f, hl]
  simp_rw [hf_tsum, altOneTwoGen_def]
  refine tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (72 * ‖t‖))
    (fun l ↦ ?_) (Filter.Eventually.of_forall fun k l ↦ ?_)
  · have hlim :
        Tendsto (fun k ↦ (8 * t) ^ l * (altOneTwoHarmonic k l : ℂ))
          atTop (𝓝 ((8 * t) ^ l * (ascEulerSum (altOneTwoList l) : ℂ))) :=
      ((Complex.continuous_ofReal.tendsto _).comp (tendsto_altOneTwoHarmonic l)).const_mul _
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop l] with k hk
    simp [f, hk]
  · dsimp only [f]
    split_ifs with hlk
    · rw [norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      calc
        (8 * ‖t‖) ^ l * |altOneTwoHarmonic k l|
            ≤ (8 * ‖t‖) ^ l * ((9 : ℝ) ^ l / (l.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_altOneTwoHarmonic_le_nine_pow_div_factorial k l)
            (by positivity)
        _ = (72 * ‖t‖) ^ l / (l.factorial : ℝ) := by
          rw [← mul_div_assoc, ← mul_pow]
          ring_nf
    · rw [norm_zero]
      positivity

/-- The real finite generating polynomials `altOneTwoPolyReal k t` converge to `altOneTwoGenReal t`
for every $t \in \mathbb{R}$. -/
theorem tendsto_altOneTwoPolyReal (t : ℝ) :
    Tendsto (fun k ↦ altOneTwoPolyReal k t) atTop (𝓝 (altOneTwoGenReal t)) := by
  have hc := (Complex.continuous_re.tendsto (altOneTwoGen (t : ℂ))).comp
    (tendsto_altOneTwoPoly (t : ℂ))
  have h1 : (fun k ↦ (altOneTwoPoly k (t : ℂ)).re) = fun k ↦ altOneTwoPolyReal k t :=
    funext fun k ↦ by rw [← ofReal_altOneTwoPolyReal, Complex.ofReal_re]
  have h2 : (altOneTwoGen (t : ℂ)).re = altOneTwoGenReal t := by
    rw [← ofReal_altOneTwoGenReal, Complex.ofReal_re]
  simpa [Function.comp_def, h1, h2] using hc

/-- The complex generating function `altOneTwoGen` admits its defining Taylor power series at
`0`. -/
theorem hasFPowerSeriesAt_altOneTwoGen :
    HasFPowerSeriesAt altOneTwoGen
      (FormalMultilinearSeries.ofScalars ℂ
        fun l ↦ (8 : ℂ) ^ l * (ascEulerSum (altOneTwoList l) : ℂ)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine Filter.Eventually.of_forall fun z ↦ ?_
  have hs : Summable fun l : ℕ ↦ (8 * z) ^ l * (ascEulerSum (altOneTwoList l) : ℂ) :=
    (summable_norm_altOneTwo_mul_pow z).of_norm
  have hs' :
      HasSum (fun l : ℕ ↦ z ^ l * ((8 : ℂ) ^ l * (ascEulerSum (altOneTwoList l) : ℂ)))
        (altOneTwoGen z) := by
    rw [altOneTwoGen_def]
    exact hs.hasSum.congr_fun fun l ↦ by rw [mul_pow]; ring
  simpa [zero_add, smul_eq_mul] using hs'

/-- The complex generating function `altOneTwoGen` is entire. -/
theorem differentiable_altOneTwoGen : Differentiable ℂ altOneTwoGen := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [R, Metric.mem_ball]
  have hdiff : DifferentiableOn ℂ altOneTwoGen (Metric.ball (0 : ℂ) R) := by
    rw [show altOneTwoGen =
        fun w ↦ ∑' l : ℕ, (8 * w) ^ l * (ascEulerSum (altOneTwoList l) : ℂ) from
      funext altOneTwoGen_def]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun l ↦ (72 * R) ^ l / (l.factorial : ℝ))
      (Real.summable_pow_div_factorial (72 * R))
      (fun l ↦ (((differentiable_id.const_mul (8 : ℂ)).pow l).mul_const _).differentiableOn)
      Metric.isOpen_ball
      (fun l w hw ↦ ?_)
    have hwR : ‖w‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball] using hw)
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    calc
      (8 * ‖w‖) ^ l * |ascEulerSum (altOneTwoList l)|
          ≤ (8 * ‖w‖) ^ l * ((9 : ℝ) ^ l / (l.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_ascEulerSum_altOneTwo_le l) (by positivity)
      _ ≤ (8 * R) ^ l * ((9 : ℝ) ^ l / (l.factorial : ℝ)) := by
        gcongr
      _ = (72 * R) ^ l / (l.factorial : ℝ) := by
        rw [← mul_div_assoc, ← mul_pow]
        ring_nf
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

/-- The generating function `altOneTwoGen` vanishes at every negative cube $-m^{3}$ ($m \ge 1$). -/
theorem altOneTwoGen_neg_cube {m : ℕ} (hm : 1 ≤ m) :
    altOneTwoGen (-((m : ℂ) ^ 3)) = 0 :=
  tendsto_nhds_unique (tendsto_altOneTwoPoly _) (tendsto_altOneTwoPoly_neg_cube hm)

/-! ### Step 3: Order $1/3$ upper bound for `altOneTwoGen` -/

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  exact (Finset.single_le_sum (fun k _ ↦ by positivity) hmem).trans hsum

private lemma prod_range_sqrt_succ (M : ℕ) :
    ∏ j ∈ Finset.range M, Real.sqrt ((j + 1 : ℕ) : ℝ) = Real.sqrt (M.factorial : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    ring

private lemma prod_range_succ_eq_factorial (M : ℕ) :
    ∏ j ∈ Finset.range M, ((j + 1 : ℕ) : ℝ) = (M.factorial : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]
    ring

private lemma prod_threeHalves_factor_le_exp {M k : ℕ} (hM : 1 ≤ M) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (M : ℝ) * Real.sqrt (M : ℝ)) :
    ∏ j ∈ Finset.range k, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) ≤
      Real.exp (5 * (M : ℝ)) := by
  let K : ℕ := max k M
  have hkK : k ≤ K := le_max_left k M
  have hMK : M ≤ K := le_max_right k M
  have hge1 :
      ∀ j : ℕ, (1 : ℝ) ≤ 1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
    intro j
    have : (0 : ℝ) ≤ r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by positivity
    linarith
  have hmono :
      ∏ j ∈ Finset.range k, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) ≤
        ∏ j ∈ Finset.range K, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hkK)
      (fun j _ ↦ by linarith [hge1 j]) fun j _ _ ↦ hge1 j
  have hsplit :
      ∏ j ∈ Finset.range K, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) =
        (∏ j ∈ Finset.range M, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)))) *
          (∏ j ∈ Finset.Ico M K,
            (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)))) := by
    have hu : Finset.range K = Finset.range M ∪ Finset.Ico M K := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hd : Disjoint (Finset.range M) (Finset.Ico M K) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_Ico] at hj2
      omega
    rw [hu, Finset.prod_union hd]
  have hhead :
      ∏ j ∈ Finset.range M, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) ≤
        Real.exp (3 * (M : ℝ)) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hterm :
        ∀ j ∈ Finset.range M,
          1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤
            2 * ((M : ℝ) * Real.sqrt (M : ℝ)) /
              (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
      intro j hj
      have hjM : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hsjM : Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hjM
      have hden_le :
          ((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) * Real.sqrt (M : ℝ) :=
        mul_le_mul hjM hsjM (by positivity) hM_pos.le
      have hden_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) := by positivity
      have h1_le :
          1 ≤ ((M : ℝ) * Real.sqrt (M : ℝ)) /
            (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) :=
        (one_le_div hden_pos).mpr hden_le
      have hr_le :
          r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤
            ((M : ℝ) * Real.sqrt (M : ℝ)) /
              (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hr hden_pos.le
      rw [two_mul, add_div]
      linarith
    have hprod_le :
        ∏ j ∈ Finset.range M, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) ≤
          ∏ j ∈ Finset.range M,
            (2 * ((M : ℝ) * Real.sqrt (M : ℝ)) /
              (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) :=
      Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hge1 j]) hterm
    have hsqrt_pow : ∀ n : ℕ, Real.sqrt (M : ℝ) ^ n = Real.sqrt ((M : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, ih, Real.sqrt_mul (pow_nonneg hM_pos.le n)]
    have hprod_eq :
        ∏ j ∈ Finset.range M,
            (2 * ((M : ℝ) * Real.sqrt (M : ℝ)) /
              (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) =
          (2 : ℝ) ^ M * ((M : ℝ) ^ M / (M.factorial : ℝ)) *
            Real.sqrt ((M : ℝ) ^ M / (M.factorial : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_mul_distrib, prod_range_succ_eq_factorial, prod_range_sqrt_succ]
      rw [mul_pow, mul_pow, hsqrt_pow M, Real.sqrt_div (by positivity)]
      have hfac_ne : (M.factorial : ℝ) ≠ 0 := by positivity
      have hsfac_ne : Real.sqrt (M.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have h2pow : (2 : ℝ) ^ M ≤ Real.exp (M : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        (2 : ℝ) ^ M ≤ (Real.exp 1) ^ M := pow_le_pow_left₀ (by norm_num) h2e M
        _ = Real.exp (M : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
    have hfac_exp : (M : ℝ) ^ M / (M.factorial : ℝ) ≤ Real.exp (M : ℝ) :=
      pow_div_factorial_le_exp hM_pos.le M
    have hsqrt_exp : Real.sqrt ((M : ℝ) ^ M / (M.factorial : ℝ)) ≤ Real.exp (M : ℝ) := by
      have hs : Real.sqrt ((M : ℝ) ^ M / (M.factorial : ℝ)) ≤ Real.sqrt (Real.exp (M : ℝ)) :=
        Real.sqrt_le_sqrt hfac_exp
      have he1 : (1 : ℝ) ≤ Real.exp (M : ℝ) := Real.one_le_exp hM_pos.le
      have hsq_le : Real.sqrt (Real.exp (M : ℝ)) ≤ Real.exp (M : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      exact hs.trans hsq_le
    calc
      ∏ j ∈ Finset.range M, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)))
          ≤ (2 : ℝ) ^ M * ((M : ℝ) ^ M / (M.factorial : ℝ)) *
              Real.sqrt ((M : ℝ) ^ M / (M.factorial : ℝ)) := by
        rwa [← hprod_eq]
      _ ≤ Real.exp (M : ℝ) * Real.exp (M : ℝ) * Real.exp (M : ℝ) := by
        gcongr
      _ = Real.exp (3 * (M : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
  have htail :
      ∏ j ∈ Finset.Ico M K, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) ≤
        Real.exp (2 * (M : ℝ)) := by
    have h1 :
        ∏ j ∈ Finset.Ico M K, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) ≤
          ∏ j ∈ Finset.Ico M K,
            Real.exp (r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hge1 j]) fun j _ ↦ ?_
      linarith [Real.add_one_le_exp (r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)))]
    rw [← Real.exp_sum] at h1
    have hsum_eq :
        ∑ j ∈ Finset.Ico M K, r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) =
          r * ∑ j ∈ Finset.Ico M K, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hexp_arg :
        r * ∑ j ∈ Finset.Ico M K, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤
          2 * (M : ℝ) := by
      calc
        r * ∑ j ∈ Finset.Ico M K, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))
            ≤ r * (2 / Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ico_inv_mul_sqrt_le hM hMK) hr0
        _ ≤ ((M : ℝ) * Real.sqrt (M : ℝ)) * (2 / Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
        _ = 2 * (M : ℝ) := by
          field_simp
    exact h1.trans (by rw [hsum_eq]; exact Real.exp_le_exp.mpr hexp_arg)
  calc
    ∏ j ∈ Finset.range k, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)))
        ≤ (∏ j ∈ Finset.range M, (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)))) *
            (∏ j ∈ Finset.Ico M K,
              (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)))) := by
      rwa [← hsplit]
    _ ≤ Real.exp (3 * (M : ℝ)) * Real.exp (2 * (M : ℝ)) :=
      mul_le_mul hhead htail (Finset.prod_nonneg fun j _ ↦ by linarith [hge1 j])
        (Real.exp_pos _).le
    _ = Real.exp (5 * (M : ℝ)) := by
      rw [← Real.exp_add]
      ring_nf

/-- Order-$1/3$ upper bound for `altOneTwoGen`: if $M \ge 1$ and $8\|t\| \le M^{3}$, then
$\|G(t)\| \le \exp(5M)$. -/
theorem norm_altOneTwoGen_le_exp_of_norm_le_cube {M : ℕ} (hM : 1 ≤ M) {t : ℂ}
    (ht : 8 * ‖t‖ ≤ (M : ℝ) ^ 3) :
    ‖altOneTwoGen t‖ ≤ Real.exp (5 * (M : ℝ)) := by
  let r : ℝ := Real.sqrt (8 * ‖t‖)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := by positivity
  have hr_le : r ≤ (M : ℝ) * Real.sqrt (M : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : ((M : ℝ) * Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hM0]
      ring
    linarith
  have hpoly : ∀ k : ℕ, ‖altOneTwoPoly k t‖ ≤ Real.exp (5 * (M : ℝ)) := by
    intro k
    rw [altOneTwoPoly_def]
    have h1 :
        ‖∑ l ∈ Finset.range (k + 1), (8 * t) ^ l * (altOneTwoHarmonic k l : ℂ)‖ ≤
          ∑ l ∈ Finset.range (k + 1), r ^ (2 * l) * threeHalvesElemSymm k (2 * l) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      have hr2l : r ^ (2 * l) = (8 * ‖t‖) ^ l := by
        rw [pow_mul, Real.sq_sqrt (by positivity)]
      rw [hr2l]
      exact mul_le_mul_of_nonneg_left (abs_altOneTwoHarmonic_le_threeHalves k l) (by positivity)
    let S : Finset ℕ := (Finset.range (k + 1)).filter (fun l ↦ 2 * l ≤ k)
    have hfilter :
        ∑ l ∈ Finset.range (k + 1), r ^ (2 * l) * threeHalvesElemSymm k (2 * l) =
          ∑ l ∈ S, r ^ (2 * l) * threeHalvesElemSymm k (2 * l) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot ↦ ?_
      have hgt : k < 2 * l := by
        simp only [S, Finset.mem_filter, hl, true_and, not_le] at hnot
        exact hnot
      rw [threeHalvesElemSymm_eq_zero_of_lt hgt, mul_zero]
    have himg :
        ∑ l ∈ S, r ^ (2 * l) * threeHalvesElemSymm k (2 * l) =
          ∑ d ∈ S.image (fun l ↦ 2 * l), r ^ d * threeHalvesElemSymm k d := by
      symm
      refine Finset.sum_image fun a _ b _ hab ↦ by omega
    have hsub : S.image (fun l ↦ 2 * l) ⊆ Finset.range (k + 1) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨l, hl, rfl⟩
      have h2l : 2 * l ≤ k := (Finset.mem_filter.mp hl).2
      exact Finset.mem_range.mpr (by omega)
    have h2 :
        ∑ d ∈ S.image (fun l ↦ 2 * l), r ^ d * threeHalvesElemSymm k d ≤
          ∑ d ∈ Finset.range (k + 1), r ^ d * threeHalvesElemSymm k d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
        mul_nonneg (pow_nonneg hr0 d) (threeHalvesElemSymm_nonneg k d)
    calc
      ‖∑ l ∈ Finset.range (k + 1), (8 * t) ^ l * (altOneTwoHarmonic k l : ℂ)‖
          ≤ ∑ d ∈ Finset.range (k + 1), r ^ d * threeHalvesElemSymm k d := by
        rw [hfilter, himg] at h1
        exact h1.trans h2
      _ = ∏ j ∈ Finset.range k,
            (1 + r / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) :=
        sum_threeHalvesElemSymm_eq_prod k r
      _ ≤ Real.exp (5 * (M : ℝ)) := prod_threeHalves_factor_le_exp hM hr0 hr_le
  have hlim : Tendsto (fun k ↦ ‖altOneTwoPoly k t‖) atTop (𝓝 ‖altOneTwoGen t‖) :=
    (continuous_norm.tendsto _).comp (tendsto_altOneTwoPoly t)
  exact le_of_tendsto' hlim hpoly

/-! ### Step 4: Entire quotient $H = G / \Phi$ and growth estimates -/

private noncomputable def quotGen (t : ℂ) : ℂ :=
  if cubicZetaGen t = 0 then deriv altOneTwoGen t / deriv cubicZetaGen t
  else altOneTwoGen t / cubicZetaGen t

private lemma quotGen_mul_cubicZetaGen (t : ℂ) :
    quotGen t * cubicZetaGen t = altOneTwoGen t := by
  dsimp only [quotGen]
  split_ifs with h0
  · rw [h0, mul_zero]
    rcases (cubicZetaGen_eq_zero_iff t).mp h0 with ⟨m, hm, rfl⟩
    exact (altOneTwoGen_neg_cube hm).symm
  · exact div_mul_cancel₀ _ h0

private lemma quotGen_zero : quotGen 0 = 1 := by
  dsimp only [quotGen]
  rw [cubicZetaGen_zero, altOneTwoGen_zero]
  simp

private lemma differentiable_quotGen : Differentiable ℂ quotGen := by
  intro t₀
  by_cases h0 : cubicZetaGen t₀ = 0
  · rcases (cubicZetaGen_eq_zero_iff t₀).mp h0 with ⟨m, hm, rfl⟩
    rcases exists_holomorphic_factor_cubicZetaGen hm with ⟨Ψ, hΨ_diff, hΨ_ne, hΨ_eq⟩
    let c : ℂ := -((m : ℂ) ^ 3)
    have hc_mem : c ∈ Metric.ball c 1 := Metric.mem_ball_self one_pos
    have hΨ_at : DifferentiableAt ℂ Ψ c :=
      hΨ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hc_mem)
    have hderiv_phi : deriv cubicZetaGen c = Ψ c := by
      have hhd : HasDerivAt (fun t ↦ (t - c) * Ψ t) (1 * Ψ c + (c - c) * deriv Ψ c) c :=
        ((hasDerivAt_id c).sub_const c).mul hΨ_at.hasDerivAt
      simp only [one_mul, sub_self, zero_mul, add_zero] at hhd
      have hev : (fun t ↦ (t - c) * Ψ t) =ᶠ[𝓝 c] cubicZetaGen := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hc_mem] with t ht
        exact (hΨ_eq t ht).symm
      exact (hhd.congr_of_eventuallyEq hev.symm).deriv
    have hdslope_diff : Differentiable ℂ (dslope altOneTwoGen c) := by
      have h1 : DifferentiableOn ℂ (dslope altOneTwoGen c) Set.univ :=
        (Complex.differentiableOn_dslope Filter.univ_mem).mpr
          differentiable_altOneTwoGen.differentiableOn
      exact differentiableOn_univ.mp h1
    have hU_open : IsOpen {t : ℂ | t ∈ Metric.ball c 1 ∧ Ψ t ≠ 0} := by
      have hcont : ContinuousOn Ψ (Metric.ball c 1) := hΨ_diff.continuousOn
      have hpre : IsOpen {t : ℂ | t ∈ Metric.ball c 1 ∧ Ψ t ∈ ({0} : Set ℂ)ᶜ} :=
        hcont.isOpen_inter_preimage Metric.isOpen_ball isClosed_singleton.isOpen_compl
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hpre
    have hcU : c ∈ {t : ℂ | t ∈ Metric.ball c 1 ∧ Ψ t ≠ 0} := ⟨hc_mem, hΨ_ne⟩
    have hev : quotGen =ᶠ[𝓝 c] fun t ↦ dslope altOneTwoGen c t / Ψ t := by
      filter_upwards [hU_open.mem_nhds hcU] with t ht
      rcases ht with ⟨ht_ball, hΨt_ne⟩
      by_cases htc : t = c
      · subst htc
        dsimp only [quotGen]
        rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim, hderiv_phi, dslope_same]
      · have hphit : cubicZetaGen t = (t - c) * Ψ t := hΨ_eq t ht_ball
        have hphit_ne : cubicZetaGen t ≠ 0 := by
          rw [hphit]
          exact mul_ne_zero (sub_ne_zero.mpr htc) hΨt_ne
        have hGt : altOneTwoGen t = (t - c) * dslope altOneTwoGen c t := by
          have hs := sub_smul_dslope altOneTwoGen c t
          rw [smul_eq_mul, altOneTwoGen_neg_cube hm, sub_zero] at hs
          exact hs.symm
        dsimp only [quotGen]
        rw [ite_eq_right_iff.mpr fun h ↦ (hphit_ne h).elim, hGt, hphit,
          mul_div_mul_left _ _ (sub_ne_zero.mpr htc)]
    have hquot_at : DifferentiableAt ℂ (fun t ↦ dslope altOneTwoGen c t / Ψ t) c :=
      (hdslope_diff c).div hΨ_at hΨ_ne
    exact hquot_at.congr_of_eventuallyEq hev
  · have hopen : IsOpen {t : ℂ | cubicZetaGen t ≠ 0} :=
      isClosed_singleton.isOpen_compl.preimage differentiable_cubicZetaGen.continuous
    have hev : quotGen =ᶠ[𝓝 t₀] fun t ↦ altOneTwoGen t / cubicZetaGen t := by
      filter_upwards [hopen.mem_nhds h0] with t ht
      dsimp only [quotGen]
      rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
    have hdiv : DifferentiableAt ℂ (fun t ↦ altOneTwoGen t / cubicZetaGen t) t₀ :=
      (differentiable_altOneTwoGen t₀).div (differentiable_cubicZetaGen t₀) h0
    exact hdiv.congr_of_eventuallyEq hev

private lemma norm_quotGen_le_on_ball {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : ‖z‖ ≤ ((N : ℝ) + 1 / 2) ^ 3) :
    ‖quotGen z‖ ≤ Real.exp (15 * (N : ℝ) + 5) := by
  let R : ℝ := ((N : ℝ) + 1 / 2) ^ 3
  have hR_pos : 0 < R := by positivity
  have hbd : ∀ w ∈ frontier (Metric.ball (0 : ℂ) R), ‖quotGen w‖ ≤ Real.exp (15 * (N : ℝ) + 5) := by
    intro w hw
    rw [frontier_ball (0 : ℂ) hR_pos.ne', Metric.mem_sphere, dist_zero_right] at hw
    have hG : ‖altOneTwoGen w‖ ≤ Real.exp (5 * ((2 * N + 1 : ℕ) : ℝ)) := by
      refine norm_altOneTwoGen_le_exp_of_norm_le_cube (M := 2 * N + 1) (by omega) ?_
      rw [hw]
      have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      dsimp only [R]
      ring_nf
      exact le_rfl
    have hPhi := exp_neg_five_mul_le_norm_cubicZetaGen hN hw
    have hPhi_pos : 0 < ‖cubicZetaGen w‖ := lt_of_lt_of_le (Real.exp_pos _) hPhi
    have hmul : ‖quotGen w‖ * ‖cubicZetaGen w‖ = ‖altOneTwoGen w‖ := by
      rw [← norm_mul, quotGen_mul_cubicZetaGen]
    have hdiv : ‖quotGen w‖ = ‖altOneTwoGen w‖ / ‖cubicZetaGen w‖ :=
      eq_div_of_mul_eq hPhi_pos.ne' hmul
    rw [hdiv]
    calc
      ‖altOneTwoGen w‖ / ‖cubicZetaGen w‖
          ≤ Real.exp (5 * ((2 * N + 1 : ℕ) : ℝ)) / Real.exp (-5 * (N : ℝ)) :=
        div_le_div₀ (Real.exp_pos _).le hG (Real.exp_pos _) hPhi
      _ = Real.exp (15 * (N : ℝ) + 5) := by
        rw [← Real.exp_sub]
        congr 1
        push_cast
        ring
  have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) R) := by
    rw [closure_ball (0 : ℂ) hR_pos.ne', Metric.mem_closedBall, dist_zero_right]
    exact hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    differentiable_quotGen.diffContOnCl hbd hz_cl

private lemma norm_quotGen_le_global (z : ℂ) :
    ‖quotGen z‖ ≤ Real.exp 35 * Real.exp (15 * ‖z‖ ^ (1 / 3 : ℝ)) := by
  let N : ℕ := Nat.ceil (‖z‖ ^ (1 / 3 : ℝ)) + 1
  have hN : 1 ≤ N := Nat.le_add_left 1 _
  have hpow : (‖z‖ ^ (1 / 3 : ℝ)) ^ 3 = ‖z‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
    norm_num
  have hceil_le : ‖z‖ ^ (1 / 3 : ℝ) ≤ (N : ℝ) + 1 / 2 := by
    have h1 : ‖z‖ ^ (1 / 3 : ℝ) ≤ (Nat.ceil (‖z‖ ^ (1 / 3 : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) = (Nat.ceil (‖z‖ ^ (1 / 3 : ℝ)) : ℝ) + 1 := by
      simp [N]
    linarith
  have hz_le : ‖z‖ ≤ ((N : ℝ) + 1 / 2) ^ 3 := by
    rw [← hpow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg z) _) hceil_le 3
  have hN_le : (N : ℝ) ≤ ‖z‖ ^ (1 / 3 : ℝ) + 2 := by
    have h1 : (Nat.ceil (‖z‖ ^ (1 / 3 : ℝ)) : ℝ) < ‖z‖ ^ (1 / 3 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (norm_nonneg z) _)
    have h2 : (N : ℝ) = (Nat.ceil (‖z‖ ^ (1 / 3 : ℝ)) : ℝ) + 1 := by
      simp [N]
    linarith
  calc
    ‖quotGen z‖ ≤ Real.exp (15 * (N : ℝ) + 5) := norm_quotGen_le_on_ball hN hz_le
    _ ≤ Real.exp (35 + 15 * ‖z‖ ^ (1 / 3 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 35 * Real.exp (15 * ‖z‖ ^ (1 / 3 : ℝ)) := Real.exp_add _ _

private lemma norm_quotGen_ofReal_le_of_interval {t : ℝ} (ht : 0 ≤ t) {M : ℕ} (hM : 1 ≤ M)
    (hlo : ((M - 1 : ℕ) : ℝ) ^ 3 ≤ t) (hhi : t ≤ (M : ℝ) ^ 3) :
    ‖quotGen (t : ℂ)‖ ≤ 2 * (M : ℝ) ^ 2 + 3 * (M : ℝ) := by
  have hG_even : Tendsto (fun m ↦ altOneTwoPolyReal (2 * m) t) atTop (𝓝 (altOneTwoGenReal t)) :=
    (tendsto_altOneTwoPolyReal t).comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega)
      fun b ↦ ⟨b, by omega⟩)
  have hG_nonneg : 0 ≤ altOneTwoGenReal t := by
    refine ge_of_tendsto hG_even ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (altOneTwoPolyReal_pos_and_ratio hm ht).2.1.le
  have hG_le : altOneTwoGenReal t ≤ (2 * (M : ℝ) ^ 2 + 3 * (M : ℝ)) * cubicZetaGenReal t := by
    have hrhs :
        Tendsto (fun m ↦ (2 * (M : ℝ) ^ 2 + 3 * (M : ℝ)) * cubicPartialProd m t)
          atTop (𝓝 ((2 * (M : ℝ) ^ 2 + 3 * (M : ℝ)) * cubicZetaGenReal t)) :=
      (tendsto_cubicPartialProd t).const_mul _
    refine le_of_tendsto_of_tendsto hG_even hrhs ?_
    filter_upwards [Filter.eventually_ge_atTop M] with m hm
    exact altOneTwoPolyReal_even_le_poly_mul_cubicPartialProd ht hM hlo hhi hm
  have hPhi_pos : 0 < cubicZetaGenReal t := cubicZetaGenReal_pos ht
  have hPhi_ne : cubicZetaGen (t : ℂ) ≠ 0 := by
    rw [← ofReal_cubicZetaGenReal]
    exact Complex.ofReal_ne_zero.mpr hPhi_pos.ne'
  have hq : quotGen (t : ℂ) = ((altOneTwoGenReal t / cubicZetaGenReal t : ℝ) : ℂ) := by
    dsimp only [quotGen]
    rw [ite_eq_right_iff.mpr fun h ↦ (hPhi_ne h).elim, ← ofReal_altOneTwoGenReal,
      ← ofReal_cubicZetaGenReal, Complex.ofReal_div]
  rw [hq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hG_nonneg hPhi_pos.le)]
  exact (div_le_iff₀ hPhi_pos).mpr hG_le

private lemma norm_quotGen_cube_le {M : ℕ} (hM : 1 ≤ M) :
    ‖quotGen (((M : ℝ) ^ 3 : ℝ) : ℂ)‖ ≤ 2 * (M : ℝ) ^ 2 + 3 * (M : ℝ) := by
  have hlo : ((M - 1 : ℕ) : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := by
    gcongr
    exact_mod_cast Nat.sub_le M 1
  exact norm_quotGen_ofReal_le_of_interval (by positivity) hM hlo le_rfl

private lemma norm_quotGen_ofReal_le_linear {t : ℝ} (ht : 0 ≤ t) :
    ‖quotGen (t : ℂ)‖ ≤ 5 + 20 * t := by
  classical
  have hex : ∃ n : ℕ, t ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by
    refine ⟨Nat.ceil t, ?_⟩
    have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
    have h2 : (1 : ℝ) ≤ ((Nat.ceil t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have h3 : ((Nat.ceil t + 1 : ℕ) : ℝ) ≤ ((Nat.ceil t + 1 : ℕ) : ℝ) ^ 3 :=
      le_self_pow₀ h2 (by norm_num)
    have h4 : (Nat.ceil t : ℝ) ≤ ((Nat.ceil t + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (Nat.ceil t)
    linarith
  let n : ℕ := Nat.find hex
  let M : ℕ := n + 1
  have hM : 1 ≤ M := Nat.succ_pos n
  have hhi : t ≤ (M : ℝ) ^ 3 := Nat.find_spec hex
  have hlo : ((M - 1 : ℕ) : ℝ) ^ 3 ≤ t := by
    cases hn : n with
    | zero =>
      simp [M, hn, ht]
    | succ k =>
      have hlt : k < n := by omega
      have hnot := Nat.find_min hex hlt
      push Not at hnot
      have hsub : M - 1 = k + 1 := by omega
      rw [hsub]
      exact hnot.le
  have hbd := norm_quotGen_ofReal_le_of_interval ht hM hlo hhi
  rcases eq_or_lt_of_le hM with hM1 | hM2
  · rw [← hM1] at hbd
    norm_num at hbd
    linarith
  · have hu1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
    have hcast : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
      have : M = (M - 1) + 1 := by omega
      exact_mod_cast this
    have hpoly : 2 * (M : ℝ) ^ 2 + 3 * (M : ℝ) ≤ 5 + 20 * ((M - 1 : ℕ) : ℝ) ^ 3 := by
      rw [hcast]
      set u : ℝ := ((M - 1 : ℕ) : ℝ)
      have hdiff :
          5 + 20 * u ^ 3 - (2 * (u + 1) ^ 2 + 3 * (u + 1)) =
            (u - 1) * (20 * u ^ 2 + 18 * u + 11) + 11 := by ring
      have hpos : 0 ≤ (u - 1) * (20 * u ^ 2 + 18 * u + 11) + 11 := by nlinarith
      linarith
    linarith

/-! ### Step 5: Phragmén–Lindelöf, Liouville, and Taylor coefficient extraction -/

private lemma mem_closedPolarSector_zero_two_pi (z : ℂ) :
    z ∈ Complex.closedPolarSector 0 (2 * Real.pi) := by
  by_cases hz : z = 0
  · subst hz
    exact Complex.zero_mem_closedPolarSector 0 (2 * Real.pi)
  · by_cases harg : 0 ≤ z.arg
    · have hmem : z.arg ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨harg, z.arg_le_pi.trans (by linarith [Real.pi_pos])⟩
      have hrepr : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [hrepr]
      exact Complex.ofReal_mul_exp_mem_closedPolarSector (norm_nonneg z) hmem
    · push Not at harg
      have hmem : z.arg + 2 * Real.pi ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [z.neg_pi_lt_arg], by linarith⟩
      have hexp :
          Complex.exp (((z.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((z.arg : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [h2pi, Complex.exp_two_pi_mul_I, mul_one]
      have hrepr : z = (‖z‖ : ℂ) * Complex.exp (((z.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        rw [hexp]
        exact (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [hrepr]
      exact Complex.ofReal_mul_exp_mem_closedPolarSector (norm_nonneg z) hmem

private lemma quotGen_eq_one (z : ℂ) : quotGen z = 1 := by
  let Htilde : ℂ → ℂ := dslope quotGen 0
  have hH_diff : Differentiable ℂ Htilde := by
    have h1 : DifferentiableOn ℂ Htilde Set.univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr differentiable_quotGen.differentiableOn
    exact differentiableOn_univ.mp h1
  have hH_cont : Continuous Htilde := hH_diff.continuous
  have hcomp_Icc : IsCompact ((fun r : ℝ ↦ ‖Htilde (r : ℂ)‖) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (continuous_norm.comp (hH_cont.comp Complex.continuous_ofReal))
  rcases hcomp_Icc.bddAbove with ⟨B₁, hB₁⟩
  let B₀ : ℝ := max (max B₁ 0) 26
  have hB₀_ray : ∀ r : ℝ, 0 ≤ r → ‖Htilde (r : ℂ)‖ ≤ B₀ := by
    intro r hr
    by_cases hr1 : r ≤ 1
    · have hmem : ‖Htilde (r : ℂ)‖ ∈ (fun s : ℝ ↦ ‖Htilde (s : ℂ)‖) '' Set.Icc (0 : ℝ) 1 :=
        ⟨r, ⟨hr, hr1⟩, rfl⟩
      have hle : ‖Htilde (r : ℂ)‖ ≤ B₁ := hB₁ hmem
      exact hle.trans ((le_max_left B₁ 0).trans (le_max_left _ 26))
    · push Not at hr1
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hval : Htilde (r : ℂ) = (quotGen (r : ℂ) - 1) / (r : ℂ) := by
        dsimp only [Htilde]
        rw [dslope_of_ne _ hr0, slope_def_field, sub_zero, quotGen_zero]
      rw [hval, norm_div, Complex.norm_real, Real.norm_of_nonneg hr]
      have hnum : ‖quotGen (r : ℂ) - 1‖ ≤ 6 + 20 * r := by
        have htri := norm_sub_le (quotGen (r : ℂ)) 1
        rw [norm_one] at htri
        linarith [norm_quotGen_ofReal_le_linear hr]
      have hdiv : ‖quotGen (r : ℂ) - 1‖ / r ≤ 26 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      exact hdiv.trans (le_max_right _ 26)
  have hcomp_ball : IsCompact ((fun w : ℂ ↦ ‖Htilde w‖) '' Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image (continuous_norm.comp hH_cont)
  rcases hcomp_ball.bddAbove with ⟨A₁, hA₁⟩
  let A : ℝ := max (max A₁ 0) (Real.exp 35 + 1)
  have hgrowth :
      ∀ w : ℂ, ‖Htilde w‖ ≤ A * Real.exp (15 * ‖w‖ ^ (1 / 3 : ℝ)) := by
    intro w
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (15 * ‖w‖ ^ (1 / 3 : ℝ)) :=
      Real.one_le_exp (by positivity)
    by_cases hw1 : ‖w‖ ≤ 1
    · have hmem : ‖Htilde w‖ ∈ (fun u : ℂ ↦ ‖Htilde u‖) '' Metric.closedBall (0 : ℂ) 1 :=
        ⟨w, by simpa [Metric.mem_closedBall, dist_zero_right] using hw1, rfl⟩
      have h1 : ‖Htilde w‖ ≤ A :=
        (hA₁ hmem).trans ((le_max_left A₁ 0).trans (le_max_left _ _))
      have hA0 : 0 ≤ A := (le_max_right A₁ 0).trans (le_max_left _ _)
      nlinarith
    · push Not at hw1
      have hw0 : w ≠ 0 := by
        intro h
        rw [h, norm_zero] at hw1
        linarith
      have hval : Htilde w = (quotGen w - 1) / w := by
        dsimp only [Htilde]
        rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, quotGen_zero]
      rw [hval, norm_div]
      have hdiv_le : ‖quotGen w - 1‖ / ‖w‖ ≤ ‖quotGen w - 1‖ :=
        div_le_self (norm_nonneg _) hw1.le
      have hsub : ‖quotGen w - 1‖ ≤ ‖quotGen w‖ + 1 := by
        simpa [norm_one] using norm_sub_le (quotGen w) 1
      have hglob := norm_quotGen_le_global w
      have hA_ge : Real.exp 35 + 1 ≤ A := le_max_right _ _
      calc
        ‖quotGen w - 1‖ / ‖w‖ ≤ ‖quotGen w‖ + 1 := hdiv_le.trans hsub
        _ ≤ Real.exp 35 * Real.exp (15 * ‖w‖ ^ (1 / 3 : ℝ)) + 1 := by linarith
        _ ≤ Real.exp 35 * Real.exp (15 * ‖w‖ ^ (1 / 3 : ℝ)) +
              1 * Real.exp (15 * ‖w‖ ^ (1 / 3 : ℝ)) := by linarith
        _ = (Real.exp 35 + 1) * Real.exp (15 * ‖w‖ ^ (1 / 3 : ℝ)) := by ring
        _ ≤ A * Real.exp (15 * ‖w‖ ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hA_ge (Real.exp_pos _).le
  have hPL : ∀ w ∈ Complex.closedPolarSector 0 (2 * Real.pi), ‖Htilde w‖ ≤ B₀ := by
    refine Complex.GrowthToolkit.phragmen_lindelof_sector_subexp
      hH_diff.differentiableOn hH_cont.continuousOn ?_ ?_ ?_
    · refine ⟨A, 15, (1 / 3 : ℝ), ?_, fun w _ ↦ hgrowth w⟩
      have hdiv : Real.pi / (2 * Real.pi - 0) = 1 / 2 := by
        rw [sub_zero]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
      rw [hdiv]
      norm_num
    · intro r hr
      simpa using hB₀_ray r hr
    · intro r hr
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [h2pi, Complex.exp_two_pi_mul_I, mul_one]
      exact hB₀_ray r hr
  have hbd_all : ∀ w : ℂ, ‖Htilde w‖ ≤ B₀ :=
    fun w ↦ hPL w (mem_closedPolarSector_zero_two_pi w)
  have hbounded : Bornology.IsBounded (Set.range Htilde) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B₀, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hbd_all w
  have hconst : ∀ w : ℂ, Htilde w = Htilde 0 :=
    fun w ↦ hH_diff.apply_eq_apply_of_bounded hbounded w 0
  let c : ℂ := Htilde 0
  have hlin : ∀ w : ℂ, quotGen w = 1 + w * c := by
    intro w
    have hs := sub_smul_dslope quotGen 0 w
    rw [sub_zero, smul_eq_mul, quotGen_zero] at hs
    have hHw : dslope quotGen 0 w = c := hconst w
    rw [hHw] at hs
    linear_combination hs.symm
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    have hM_bound : ∀ M : ℕ, 1 ≤ M →
        ‖c‖ * (M : ℝ) ^ 3 ≤ 2 * (M : ℝ) ^ 2 + 3 * (M : ℝ) + 1 := by
      intro M hM
      have h1 := norm_quotGen_cube_le hM
      have h2 : quotGen (((M : ℝ) ^ 3 : ℝ) : ℂ) = 1 + (((M : ℝ) ^ 3 : ℝ) : ℂ) * c :=
        hlin (((M : ℝ) ^ 3 : ℝ) : ℂ)
      rw [h2] at h1
      have hrev : ‖(((M : ℝ) ^ 3 : ℝ) : ℂ) * c‖ - ‖(1 : ℂ)‖ ≤
          ‖1 + (((M : ℝ) ^ 3 : ℝ) : ℂ) * c‖ := by
        have htri := norm_add_le (1 + (((M : ℝ) ^ 3 : ℝ) : ℂ) * c) (-1)
        have hsimp : 1 + (((M : ℝ) ^ 3 : ℝ) : ℂ) * c + -1 = (((M : ℝ) ^ 3 : ℝ) : ℂ) * c := by
          ring
        rw [hsimp, norm_neg] at htri
        linarith
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hrev
      linarith
    let M : ℕ := Nat.ceil (6 / ‖c‖) + 1
    have hM1 : 1 ≤ M := Nat.le_add_left 1 _
    have hM_gt : 6 / ‖c‖ < (M : ℝ) := by
      have h1 : 6 / ‖c‖ ≤ (Nat.ceil (6 / ‖c‖) : ℝ) := Nat.le_ceil _
      have h2 : (M : ℝ) = (Nat.ceil (6 / ‖c‖) : ℝ) + 1 := by simp [M]
      linarith
    have h6_lt : 6 < ‖c‖ * (M : ℝ) := by
      have := (div_lt_iff₀ hc_pos).mp hM_gt
      linarith
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hle := hM_bound M hM1
    have hquad : 2 * (M : ℝ) ^ 2 + 3 * (M : ℝ) + 1 ≤ 6 * (M : ℝ) ^ 2 := by nlinarith
    have hstrict : 6 * (M : ℝ) ^ 2 < ‖c‖ * (M : ℝ) ^ 3 := by
      have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      have := mul_lt_mul_of_pos_right h6_lt hM2_pos
      linarith
    linarith
  rw [hlin z, hc_zero, mul_zero, add_zero]

/-- Generating-function identity: $G(t) = \Phi(t)$ for every $t \in \mathbb{C}$. -/
theorem altOneTwoGen_eq_cubicZetaGen (t : ℂ) :
    altOneTwoGen t = cubicZetaGen t := by
  have h := quotGen_mul_cubicZetaGen t
  rw [quotGen_eq_one t, one_mul] at h
  exact h.symm

/-- Zhao's alternating $(1, \overline{2})$-block Euler sum evaluation:
for every $\ell \in \mathbb{N}$,
$$8^{\ell}\,\zeta(\{1, \overline{2}\}_{\ell}) = \zeta(\{3\}_{\ell}).$$ -/
theorem eight_pow_mul_ascEulerSum_one_neg_two (l : ℕ) :
    (8 : ℝ) ^ l * ascEulerSum (altOneTwoList l) = mzv (List.replicate l 3) := by
  have hfun : altOneTwoGen = cubicZetaGen := funext altOneTwoGen_eq_cubicZetaGen
  have hseries := hasFPowerSeriesAt_altOneTwoGen.eq_formalMultilinearSeries
    (hfun ▸ hasFPowerSeriesAt_cubicZetaGen)
  have hcoeff := congrArg (fun p ↦ p l (fun _ : Fin l ↦ (1 : ℂ))) hseries
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hcoeff
  apply Complex.ofReal_injective
  push_cast
  exact hcoeff

end MultipleZeta
