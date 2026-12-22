/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Tie-Adjusted Finite Kendall's Tau-b Rank Correlation

This module formalizes the finite-sample tie-adjusted Kendall's $\tau_b$ rank correlation between
two real-valued score functions $x, y : \iota \to \mathbb{R}$ over a finite type $\iota$:

$$\tau_b(x, y) := \frac{\sum_{i,j \in \iota} \mathrm{sgn}(x_i - x_j)\,\mathrm{sgn}(y_i - y_j)}
  {\sqrt{\left(\sum_{i,j \in \iota} \mathrm{sgn}(x_i - x_j)^2\right)
         \left(\sum_{i,j \in \iota} \mathrm{sgn}(y_i - y_j)^2\right)}}.$$

In particular, $|\tau_b(x, y)| \le 1$ unconditionally by Finset Cauchy–Schwarz, $\tau_b$ is
symmetric and reverses sign under negation of either ranking, and whenever neither ranking is
constant (not all pairs are tied), $\tau_b(x, y) = 1$ holds if and only if $x$ and $y$ induce the
exact same weak order ($x_i \le x_j \iff y_i \le y_j$ for all $i, j \in \iota$).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.kendallConcordanceDiff`: sum of pairwise sign products.
- `PaperLib.ProbabilityTheory.kendallPairNonTies`: count of ordered non-tied pairs.
- `PaperLib.ProbabilityTheory.kendallTauB`: tie-adjusted finite Kendall's $\tau_b$ rank correlation.

## Main results

- `PaperLib.ProbabilityTheory.kendallPairNonTies_nonneg`,
  `PaperLib.ProbabilityTheory.kendallPairNonTies_pos_iff`,
  `PaperLib.ProbabilityTheory.kendallPairNonTies_neg`: nonnegativity, non-constancy
  characterization, and negation invariance for non-tie pair counts.
- `PaperLib.ProbabilityTheory.kendallTauB_symm`,
  `PaperLib.ProbabilityTheory.kendallTauB_neg_right`,
  `PaperLib.ProbabilityTheory.kendallTauB_neg_left`,
  `PaperLib.ProbabilityTheory.kendallTauB_self`,
  `PaperLib.ProbabilityTheory.abs_kendallTauB_le_one`,
  `PaperLib.ProbabilityTheory.kendallTauB_mem_Icc`: algebraic symmetries and Cauchy–Schwarz unit
  interval bounds.
- `PaperLib.ProbabilityTheory.kendallTauB_eq_one_iff`,
  `PaperLib.ProbabilityTheory.kendallTauB_eq_neg_one_iff`,
  `PaperLib.ProbabilityTheory.kendallTauB_strictMono_comp`,
  `PaperLib.ProbabilityTheory.kendallTauB_strictMono_comp_right`: exact weak-order
  agreement/reversal characterizations and invariance under strictly increasing transformations.

## References

- M. G. Kendall, *A new measure of rank correlation*, Biometrika 30(1–2), 81–93, 1938.
  DOI: 10.1093/biomet/30.1-2.81.
- M. G. Kendall, *The treatment of ties in ranking problems*, Biometrika 33(3), 239–251, 1945.
  DOI: 10.1093/biomet/33.3.239.
- M. Hollander, D. A. Wolfe, and E. Chicken, *Nonparametric Statistical Methods*, 3rd ed.,
  John Wiley & Sons, 2015. DOI: 10.1002/9781119196037.
* Leszek Szczecinski, *Ranking by points and ordinal models*, arXiv:2608.23859 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.ProbabilityTheory

private lemma sign_sub_eq_iff_le_iff {ι : Type*} (x y : ι → ℝ) :
    (∀ i j : ι, Real.sign (x i - x j) = Real.sign (y i - y j)) ↔
      (∀ i j : ι, x i ≤ x j ↔ y i ≤ y j) := by
  constructor
  · intro h i j
    have hij := h i j
    rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
    · have hneg : Real.sign (y i - y j) = -1 := by
        rw [← hij, Real.sign_of_neg (sub_neg.mpr hlt)]
      have hy : y i < y j := by
        rcases lt_trichotomy (y i) (y j) with hy | hy | hy
        · exact hy
        · simp [hy] at hneg
        · rw [Real.sign_of_pos (sub_pos.mpr hy)] at hneg
          norm_num at hneg
      exact ⟨fun _ ↦ hy.le, fun _ ↦ hlt.le⟩
    · have hzero : Real.sign (y i - y j) = 0 := by
        rw [← hij, heq, sub_self, Real.sign_zero]
      have hy : y i = y j := sub_eq_zero.mp (Real.sign_eq_zero_iff.mp hzero)
      simp [heq, hy]
    · have hpos : Real.sign (y i - y j) = 1 := by
        rw [← hij, Real.sign_of_pos (sub_pos.mpr hgt)]
      have hy : y j < y i := by
        rcases lt_trichotomy (y i) (y j) with hy | hy | hy
        · rw [Real.sign_of_neg (sub_neg.mpr hy)] at hpos
          norm_num at hpos
        · simp [hy] at hpos
        · exact hy
      exact ⟨fun hle ↦ absurd hle hgt.not_ge, fun hle ↦ absurd hle hy.not_ge⟩
  · intro h i j
    rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
    · have hy : y i < y j := lt_of_not_ge fun hle ↦ hlt.not_ge ((h j i).mpr hle)
      rw [Real.sign_of_neg (sub_neg.mpr hlt), Real.sign_of_neg (sub_neg.mpr hy)]
    · have hy : y i = y j :=
        le_antisymm ((h i j).mp heq.le) ((h j i).mp heq.symm.le)
      rw [heq, sub_self, hy, sub_self]
    · have hy : y j < y i := lt_of_not_ge fun hle ↦ hgt.not_ge ((h i j).mpr hle)
      rw [Real.sign_of_pos (sub_pos.mpr hgt), Real.sign_of_pos (sub_pos.mpr hy)]

section KendallTauB

variable {ι : Type*} [Fintype ι]

/-- Sum of pairwise sign products `∑ i, ∑ j, Real.sign (x i - x j) * Real.sign (y i - y j)`
(twice the difference between concordant and discordant pairs). -/
noncomputable def kendallConcordanceDiff (x y : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, Real.sign (x i - x j) * Real.sign (y i - y j)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.kendallConcordanceDiff`. -/
theorem kendallConcordanceDiff_def (x y : ι → ℝ) :
    kendallConcordanceDiff x y =
      ∑ i : ι, ∑ j : ι, Real.sign (x i - x j) * Real.sign (y i - y j) := by
  rfl

/-- Number of ordered non-tied pairs `∑ i, ∑ j, (Real.sign (x i - x j)) ^ 2`. -/
noncomputable def kendallPairNonTies (x : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, (Real.sign (x i - x j)) ^ 2

/-- Definitional expansion of `PaperLib.ProbabilityTheory.kendallPairNonTies`. -/
theorem kendallPairNonTies_def (x : ι → ℝ) :
    kendallPairNonTies x = ∑ i : ι, ∑ j : ι, (Real.sign (x i - x j)) ^ 2 := by
  rfl

/-- Tie-adjusted finite Kendall's $\tau_b$ rank correlation between `x` and `y`. Evaluates to `0`
if either ranking is constant. -/
noncomputable def kendallTauB (x y : ι → ℝ) : ℝ :=
  kendallConcordanceDiff x y / Real.sqrt (kendallPairNonTies x * kendallPairNonTies y)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.kendallTauB`. -/
theorem kendallTauB_def (x y : ι → ℝ) :
    kendallTauB x y =
      kendallConcordanceDiff x y / Real.sqrt (kendallPairNonTies x * kendallPairNonTies y) := by
  rfl

/-- `kendallConcordanceDiff` vanishes when the left ranking is constant. -/
@[simp]
theorem kendallConcordanceDiff_const_left (c : ℝ) (y : ι → ℝ) :
    kendallConcordanceDiff (fun _ ↦ c) y = 0 := by
  simp [kendallConcordanceDiff_def]

/-- `kendallConcordanceDiff` vanishes when the right ranking is constant. -/
@[simp]
theorem kendallConcordanceDiff_const_right (x : ι → ℝ) (c : ℝ) :
    kendallConcordanceDiff x (fun _ ↦ c) = 0 := by
  simp [kendallConcordanceDiff_def]

/-- `kendallPairNonTies` vanishes on any constant ranking. -/
@[simp]
theorem kendallPairNonTies_const (c : ℝ) : kendallPairNonTies (fun _ : ι ↦ c) = 0 := by
  simp [kendallPairNonTies_def]

/-- `kendallTauB` vanishes when the left ranking is constant. -/
@[simp]
theorem kendallTauB_const_left (c : ℝ) (y : ι → ℝ) : kendallTauB (fun _ ↦ c) y = 0 := by
  simp [kendallTauB_def]

/-- `kendallTauB` vanishes when the right ranking is constant. -/
@[simp]
theorem kendallTauB_const_right (x : ι → ℝ) (c : ℝ) : kendallTauB x (fun _ ↦ c) = 0 := by
  simp [kendallTauB_def]

/-- `kendallPairNonTies x` is always nonnegative. -/
theorem kendallPairNonTies_nonneg (x : ι → ℝ) : 0 ≤ kendallPairNonTies x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `kendallPairNonTies x` is strictly positive if and only if `x` is not constant. -/
theorem kendallPairNonTies_pos_iff (x : ι → ℝ) :
    0 < kendallPairNonTies x ↔ ∃ i j : ι, x i ≠ x j := by
  constructor
  · intro hpos
    by_contra hconst
    push Not at hconst
    have hzero : kendallPairNonTies x = 0 := by
      rw [kendallPairNonTies_def]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hconst i j, sub_self, Real.sign_zero, sq, mul_zero]
    linarith
  · rintro ⟨i, j, hne⟩
    have hsq : 0 < (Real.sign (x i - x j)) ^ 2 := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
      · simp [Real.sign_of_neg hlt]
      · simp [Real.sign_of_pos hgt]
    have hle : (Real.sign (x i - x j)) ^ 2 ≤ ∑ a : ι, (Real.sign (x i - x a)) ^ 2 :=
      Finset.single_le_sum (f := fun a : ι ↦ (Real.sign (x i - x a)) ^ 2)
        (fun a _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hle2 :
        (∑ a : ι, (Real.sign (x i - x a)) ^ 2) ≤ kendallPairNonTies x :=
      Finset.single_le_sum (f := fun b : ι ↦ ∑ a : ι, (Real.sign (x b - x a)) ^ 2)
        (fun b _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact lt_of_lt_of_le hsq (hle.trans hle2)

/-- Negating a ranking does not change `kendallPairNonTies`. -/
@[simp]
theorem kendallPairNonTies_neg (x : ι → ℝ) : kendallPairNonTies (-x) = kendallPairNonTies x := by
  simp only [kendallPairNonTies_def, Pi.neg_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : -x i - -x j = -(x i - x j) := by ring
  rw [hsub, Real.sign_neg, neg_sq]

/-- Symmetry of `kendallTauB`: `kendallTauB x y = kendallTauB y x`. -/
theorem kendallTauB_symm (x y : ι → ℝ) : kendallTauB x y = kendallTauB y x := by
  rw [kendallTauB_def, kendallTauB_def, mul_comm (kendallPairNonTies x)]
  congr 1
  simp only [kendallConcordanceDiff_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Negating the right ranking negates `kendallTauB`. -/
theorem kendallTauB_neg_right (x y : ι → ℝ) : kendallTauB x (-y) = -kendallTauB x y := by
  have hnum : kendallConcordanceDiff x (-y) = -kendallConcordanceDiff x y := by
    simp only [kendallConcordanceDiff_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : -y i - -y j = -(y i - y j) := by ring
    rw [hsub, Real.sign_neg, mul_neg]
  rw [kendallTauB_def, kendallTauB_def, hnum, kendallPairNonTies_neg, neg_div]

/-- Negating the left ranking negates `kendallTauB`. -/
theorem kendallTauB_neg_left (x y : ι → ℝ) : kendallTauB (-x) y = -kendallTauB x y := by
  rw [kendallTauB_symm, kendallTauB_neg_right, kendallTauB_symm]

/-- A non-constant ranking has `kendallTauB x x = 1`. -/
theorem kendallTauB_self {x : ι → ℝ} (hx : 0 < kendallPairNonTies x) :
    kendallTauB x x = 1 := by
  have hnum : kendallConcordanceDiff x x = kendallPairNonTies x := by
    simp only [kendallConcordanceDiff_def, kendallPairNonTies_def, sq]
  rw [kendallTauB_def, hnum, Real.sqrt_mul_self (kendallPairNonTies_nonneg x), div_self hx.ne']

/-- Unconditional unit bound: `|kendallTauB x y| ≤ 1`. -/
theorem abs_kendallTauB_le_one (x y : ι → ℝ) : |kendallTauB x y| ≤ 1 := by
  by_cases hzero : kendallPairNonTies x * kendallPairNonTies y = 0
  · rw [kendallTauB_def, hzero, Real.sqrt_zero, div_zero, abs_zero]
    norm_num
  · have hden_pos : 0 < Real.sqrt (kendallPairNonTies x * kendallPairNonTies y) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne
        (mul_nonneg (kendallPairNonTies_nonneg x) (kendallPairNonTies_nonneg y))
        (Ne.symm hzero))
    have hcs :
        (kendallConcordanceDiff x y) ^ 2 ≤ kendallPairNonTies x * kendallPairNonTies y := by
      have hprod := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
        (fun p ↦ Real.sign (x p.1 - x p.2)) (fun p ↦ Real.sign (y p.1 - y p.2))
      simpa only [Fintype.sum_prod_type, kendallConcordanceDiff_def, kendallPairNonTies_def]
        using hprod
    have habs :
        |kendallConcordanceDiff x y| ≤ Real.sqrt (kendallPairNonTies x * kendallPairNonTies y) :=
      Real.abs_le_sqrt hcs
    rw [kendallTauB_def, abs_div, abs_of_pos hden_pos]
    exact (div_le_one hden_pos).mpr habs

/-- `kendallTauB x y` always lies in `Set.Icc (-1) 1`. -/
theorem kendallTauB_mem_Icc (x y : ι → ℝ) : kendallTauB x y ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_kendallTauB_le_one x y)

/-- Whenever neither `x` nor `y` is constant, `kendallTauB x y = 1` holds if and only if `x` and
`y` induce the exact same weak order (`x i ≤ x j ↔ y i ≤ y j` for all `i, j`). -/
theorem kendallTauB_eq_one_iff {x y : ι → ℝ} (hx : 0 < kendallPairNonTies x)
    (hy : 0 < kendallPairNonTies y) :
    kendallTauB x y = 1 ↔ ∀ i j : ι, x i ≤ x j ↔ y i ≤ y j := by
  rw [← sign_sub_eq_iff_le_iff]
  have hden_pos : 0 < Real.sqrt (kendallPairNonTies x * kendallPairNonTies y) :=
    Real.sqrt_pos.mpr (mul_pos hx hy)
  constructor
  · intro htau
    have hnum :
        kendallConcordanceDiff x y = Real.sqrt (kendallPairNonTies x * kendallPairNonTies y) :=
      (div_eq_one_iff_eq hden_pos.ne').mp (by rwa [← kendallTauB_def])
    have hsq_zero :
        ∑ p : ι × ι,
          (Real.sqrt (kendallPairNonTies y) * Real.sign (x p.1 - x p.2) -
            Real.sqrt (kendallPairNonTies x) * Real.sign (y p.1 - y p.2)) ^ 2 = 0 := by
      have hexp :
          (∑ p : ι × ι,
            (Real.sqrt (kendallPairNonTies y) * Real.sign (x p.1 - x p.2) -
              Real.sqrt (kendallPairNonTies x) * Real.sign (y p.1 - y p.2)) ^ 2) =
            kendallPairNonTies y * kendallPairNonTies x -
              2 * Real.sqrt (kendallPairNonTies x * kendallPairNonTies y) *
                kendallConcordanceDiff x y +
              kendallPairNonTies x * kendallPairNonTies y := by
        have hsqrt_prod :
            Real.sqrt (kendallPairNonTies y) * Real.sqrt (kendallPairNonTies x) =
              Real.sqrt (kendallPairNonTies x * kendallPairNonTies y) := by
          rw [mul_comm (Real.sqrt (kendallPairNonTies y)),
            ← Real.sqrt_mul (kendallPairNonTies_nonneg x)]
        have hterm (p : ι × ι) :
            (Real.sqrt (kendallPairNonTies y) * Real.sign (x p.1 - x p.2) -
                Real.sqrt (kendallPairNonTies x) * Real.sign (y p.1 - y p.2)) ^ 2 =
              (Real.sqrt (kendallPairNonTies y)) ^ 2 * (Real.sign (x p.1 - x p.2)) ^ 2 -
                2 * (Real.sqrt (kendallPairNonTies y) * Real.sqrt (kendallPairNonTies x)) *
                  (Real.sign (x p.1 - x p.2) * Real.sign (y p.1 - y p.2)) +
                (Real.sqrt (kendallPairNonTies x)) ^ 2 * (Real.sign (y p.1 - y p.2)) ^ 2 := by
          ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Real.sq_sqrt (kendallPairNonTies_nonneg y),
          Real.sq_sqrt (kendallPairNonTies_nonneg x), hsqrt_prod,
          Fintype.sum_prod_type, kendallPairNonTies_def, kendallConcordanceDiff_def]
      rw [hexp, hnum, mul_assoc, Real.mul_self_sqrt (mul_nonneg hx.le hy.le)]
      ring
    have hpt :
        ∀ p : ι × ι,
          Real.sqrt (kendallPairNonTies y) * Real.sign (x p.1 - x p.2) =
            Real.sqrt (kendallPairNonTies x) * Real.sign (y p.1 - y p.2) := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq_zero
      intro p
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall p (Finset.mem_univ p)))
    intro i j
    have hij := hpt (i, j)
    have hsx : 0 < Real.sqrt (kendallPairNonTies x) := Real.sqrt_pos.mpr hx
    have hsy : 0 < Real.sqrt (kendallPairNonTies y) := Real.sqrt_pos.mpr hy
    rcases Real.sign_apply_eq (x i - x j) with h | h | h <;>
      rcases Real.sign_apply_eq (y i - y j) with h' | h' | h' <;>
      simp only [h, h', mul_zero, mul_one, mul_neg_one] at hij ⊢ <;>
      linarith
  · intro heq
    have hnum : kendallConcordanceDiff x y = kendallPairNonTies x := by
      simp only [kendallConcordanceDiff_def, kendallPairNonTies_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heq i j, sq]
    have hden : kendallPairNonTies y = kendallPairNonTies x := by
      simp only [kendallPairNonTies_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heq i j]
    rw [kendallTauB_def, hnum, hden, Real.sqrt_mul_self hx.le, div_self hx.ne']

/-- Whenever neither `x` nor `y` is constant, `kendallTauB x y = -1` holds if and only if `x` and
`y` induce strictly opposite weak orders (`x i ≤ x j ↔ y j ≤ y i` for all `i, j`). -/
theorem kendallTauB_eq_neg_one_iff {x y : ι → ℝ} (hx : 0 < kendallPairNonTies x)
    (hy : 0 < kendallPairNonTies y) :
    kendallTauB x y = -1 ↔ ∀ i j : ι, x i ≤ x j ↔ y j ≤ y i := by
  have hy_neg : 0 < kendallPairNonTies (-y) := by rwa [kendallPairNonTies_neg]
  rw [← neg_inj, neg_neg, ← kendallTauB_neg_right, kendallTauB_eq_one_iff hx hy_neg]
  simp [Pi.neg_apply]

/-- Composing a ranking with any strictly increasing transformation preserves `kendallTauB`. -/
theorem kendallTauB_strictMono_comp (x y : ι → ℝ) {f : ℝ → ℝ} (hf : StrictMono f) :
    kendallTauB (f ∘ x) y = kendallTauB x y := by
  have hsign (i j : ι) : Real.sign (f (x i) - f (x j)) = Real.sign (x i - x j) := by
    rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
    · rw [Real.sign_of_neg (sub_neg.mpr (hf hlt)), Real.sign_of_neg (sub_neg.mpr hlt)]
    · rw [heq, sub_self, sub_self]
    · rw [Real.sign_of_pos (sub_pos.mpr (hf hgt)), Real.sign_of_pos (sub_pos.mpr hgt)]
  simp only [kendallTauB_def, kendallConcordanceDiff_def, Function.comp_apply]
  simp_rw [kendallPairNonTies_def, Function.comp_apply, hsign]

/-- Composing the right ranking with any strictly increasing transformation preserves
`kendallTauB`. -/
theorem kendallTauB_strictMono_comp_right (x y : ι → ℝ) {f : ℝ → ℝ} (hf : StrictMono f) :
    kendallTauB x (f ∘ y) = kendallTauB x y := by
  rw [kendallTauB_symm, kendallTauB_strictMono_comp y x hf, kendallTauB_symm]

end KendallTauB

/-! ### Non-vacuity and tie-breaking examples -/

section Examples

/- Positive example on `Fin 3`: `![0, 1, 2]` and `![10, 20, 30]` have `kendallTauB = 1`. -/
example :
    kendallTauB (![0, 1, 2] : Fin 3 → ℝ) (![10, 20, 30] : Fin 3 → ℝ) = 1 := by
  have hx : 0 < kendallPairNonTies (![0, 1, 2] : Fin 3 → ℝ) :=
    (kendallPairNonTies_pos_iff _).mpr ⟨0, 1, by norm_num⟩
  have hy : 0 < kendallPairNonTies (![10, 20, 30] : Fin 3 → ℝ) :=
    (kendallPairNonTies_pos_iff _).mpr ⟨0, 1, by norm_num⟩
  refine (kendallTauB_eq_one_iff hx hy).mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> norm_num

/- Tie-breaking example on `Fin 3`: breaking a tie in `x = ![1, 1, 0]` via `y = ![2, 1, 0]`
forces `kendallTauB x y < 1`. -/
example :
    kendallTauB (![1, 1, 0] : Fin 3 → ℝ) (![2, 1, 0] : Fin 3 → ℝ) < 1 := by
  have hx : 0 < kendallPairNonTies (![1, 1, 0] : Fin 3 → ℝ) :=
    (kendallPairNonTies_pos_iff _).mpr ⟨0, 2, by norm_num⟩
  have hy : 0 < kendallPairNonTies (![2, 1, 0] : Fin 3 → ℝ) :=
    (kendallPairNonTies_pos_iff _).mpr ⟨0, 1, by norm_num⟩
  have hle : kendallTauB (![1, 1, 0] : Fin 3 → ℝ) (![2, 1, 0] : Fin 3 → ℝ) ≤ 1 :=
    (kendallTauB_mem_Icc _ _).2
  refine lt_of_le_of_ne hle fun h1 ↦ ?_
  have heq := ((kendallTauB_eq_one_iff hx hy).mp h1 0 1).mp (by norm_num)
  norm_num at heq

/- Boundary example: a constant ranking `fun _ : Fin 3 ↦ 5` has `kendallPairNonTies = 0` and
`kendallTauB = 0`. -/
example :
    kendallPairNonTies (fun _ : Fin 3 ↦ (5 : ℝ)) = 0 ∧
      kendallTauB (fun _ : Fin 3 ↦ (5 : ℝ)) (![0, 1, 2] : Fin 3 → ℝ) = 0 :=
  ⟨kendallPairNonTies_const 5, kendallTauB_const_left 5 _⟩

end Examples

end PaperLib.ProbabilityTheory
