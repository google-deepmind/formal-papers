/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Asymmetric Efron--Stein Inequality on Heterogeneous Finite Products

This module develops finite-product expectation, variance, Markov/Chebyshev tail inequalities,
concave fractional-power Jensen bounds, and the asymmetric Efron--Stein variance inequality on
finite product spaces `Fin M → α` equipped with heterogeneous coordinate weights
`w : Fin M → α → ℝ`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Probability.Concentration.finExpect`: product-measure expectation on `Fin M → α` for
  coordinate weights `w : Fin M → α → ℝ`.
* `PaperLib.Probability.Concentration.finVar`: product-measure variance on `Fin M → α` for
  coordinate weights `w : Fin M → α → ℝ`.

## Main results

* `PaperLib.Probability.Concentration.finVar_eq_sum`,
  `PaperLib.Probability.Concentration.prod_weight_nonneg`,
  `PaperLib.Probability.Concentration.sum_prod_weight`,
  `PaperLib.Probability.Concentration.finExpect_zero`,
  `PaperLib.Probability.Concentration.finVar_zero`,
  `PaperLib.Probability.Concentration.finExpect_const`,
  `PaperLib.Probability.Concentration.finExpect_add`,
  `PaperLib.Probability.Concentration.finExpect_sub`,
  `PaperLib.Probability.Concentration.finExpect_mul_left`,
  `PaperLib.Probability.Concentration.finExpect_le_finExpect`,
  `PaperLib.Probability.Concentration.finExpect_nonneg`,
  `PaperLib.Probability.Concentration.abs_finExpect_le`,
  `PaperLib.Probability.Concentration.finExpect_sum`: basic normalization, linearity, and
  monotonicity properties of finite-product expectation and variance.
* `PaperLib.Probability.Concentration.sq_sum_weight_le`: weighted Cauchy--Schwarz / Jensen
  inequality `(∑ x, p x * f x) ^ 2 ≤ ∑ x, p x * (f x) ^ 2`.
* `PaperLib.Probability.Concentration.finExpect_succ`: coordinate-peeling decomposition of
  `finExpect` on `Fin (M + 1) → α`.
* `PaperLib.Probability.Concentration.finVar_le_sum_asymmetric`: the asymmetric Efron--Stein
  inequality `finVar w F ≤ ∑ t : Fin M, finExpect w (fun ω ↦ (F ω - F_t t ω) ^ 2)` on
  heterogeneous finite products.
* `PaperLib.Probability.Concentration.finExpect_coord`,
  `PaperLib.Probability.Concentration.finVar_sum_coord_le`,
  `PaperLib.Probability.Concentration.finVar_sum_coord_le_mul_sq`: single-coordinate marginal
  expectation and variance bounds `≤ M * R ^ 2` for sums of coordinate functions with `|g i x| ≤ R`.
* `PaperLib.Probability.Concentration.finProb_ge_le_div`,
  `PaperLib.Probability.Concentration.finProb_abs_sub_ge_le`: weighted Markov and Chebyshev
  inequalities on `Fin M → α`.
* `PaperLib.Probability.Concentration.finExpect_rpow_inv_le`: concave Jensen inequality
  `finExpect w (fun ω ↦ (F ω) ^ (1 / p)) ≤ (finExpect w F) ^ (1 / p)` for `1 ≤ p`.

## References

* B. Efron and C. Stein, *The jackknife estimate of variance*, Ann. Statist. **9**(3) (1981),
  586--596, DOI `10.1214/aos/1176345462`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory
  of Independence*, Oxford University Press, 2013, Chapter 3 (Theorem 3.1),
  ISBN `978-0-19-953525-5`.
* Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces*,
  arXiv:2104.10494 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace PaperLib.Probability.Concentration

section WeightedSq

/-- Weighted Cauchy--Schwarz / Jensen inequality for squaring on a finite type. -/
lemma sq_sum_weight_le {β : Type*} [Fintype β] {p : β → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : β, p x = 1) (f : β → ℝ) :
    (∑ x : β, p x * f x) ^ 2 ≤ ∑ x : β, p x * (f x) ^ 2 := by
  set μ : ℝ := ∑ x : β, p x * f x
  have hnonneg : 0 ≤ ∑ x : β, p x * (f x - μ) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x) (sq_nonneg _)
  have hexpand :
      ∑ x : β, p x * (f x - μ) ^ 2 = ∑ x : β, p x * (f x) ^ 2 - μ ^ 2 := by
    calc
      ∑ x : β, p x * (f x - μ) ^ 2
        = ∑ x : β, (p x * (f x) ^ 2 - 2 * μ * (p x * f x) + μ ^ 2 * p x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
      _ = ∑ x : β, p x * (f x) ^ 2 - 2 * μ * ∑ x : β, p x * f x +
            μ ^ 2 * ∑ x : β, p x := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = ∑ x : β, p x * (f x) ^ 2 - μ ^ 2 := by
            rw [hsum]
            change ∑ x : β, p x * (f x) ^ 2 - 2 * μ * μ + μ ^ 2 * 1 =
              ∑ x : β, p x * (f x) ^ 2 - μ ^ 2
            ring
  linarith

/-- Variance minimization identity: centering at the weighted mean minimizes squared deviation. -/
private lemma sum_weight_sq_sub_mean_le {β : Type*} [Fintype β] {p : β → ℝ}
    (hsum : ∑ x : β, p x = 1) (f : β → ℝ) (c : ℝ) :
    ∑ x : β, p x * (f x - ∑ y : β, p y * f y) ^ 2 ≤ ∑ x : β, p x * (f x - c) ^ 2 := by
  set μ : ℝ := ∑ y : β, p y * f y
  have hdiff :
      ∑ x : β, p x * (f x - c) ^ 2 - ∑ x : β, p x * (f x - μ) ^ 2 = (μ - c) ^ 2 := by
    calc
      ∑ x : β, p x * (f x - c) ^ 2 - ∑ x : β, p x * (f x - μ) ^ 2
        = ∑ x : β, (p x * (f x - c) ^ 2 - p x * (f x - μ) ^ 2) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ x : β, (2 * (μ - c) * (p x * f x) + (c ^ 2 - μ ^ 2) * p x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
      _ = 2 * (μ - c) * ∑ x : β, p x * f x + (c ^ 2 - μ ^ 2) * ∑ x : β, p x := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (μ - c) ^ 2 := by
            rw [hsum]
            change 2 * (μ - c) * μ + (c ^ 2 - μ ^ 2) * 1 = (μ - c) ^ 2
            ring
  linarith [sq_nonneg (μ - c)]

end WeightedSq

section FiniteProb

variable {α : Type*} [Fintype α]

/-- Product-measure expectation on `Fin M → α` for coordinate weights `w : Fin M → α → ℝ`. -/
@[expose]
def finExpect {M : ℕ} (w : Fin M → α → ℝ) (F : (Fin M → α) → ℝ) : ℝ :=
  ∑ ω : Fin M → α, (∏ i : Fin M, w i (ω i)) * F ω

/-- Product-measure variance on `Fin M → α` for coordinate weights `w : Fin M → α → ℝ`. -/
@[expose]
def finVar {M : ℕ} (w : Fin M → α → ℝ) (F : (Fin M → α) → ℝ) : ℝ :=
  finExpect w (fun ω ↦ (F ω - finExpect w F) ^ 2)

/-- Expanded sum formula for `finVar`. -/
lemma finVar_eq_sum {M : ℕ} (w : Fin M → α → ℝ) (F : (Fin M → α) → ℝ) :
    finVar w F = ∑ ω : Fin M → α, (∏ i : Fin M, w i (ω i)) * (F ω - finExpect w F) ^ 2 :=
  rfl

omit [Fintype α] in
/-- Product weights of nonnegative coordinate weights are nonnegative. -/
lemma prod_weight_nonneg {M : ℕ} {w : Fin M → α → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (ω : Fin M → α) :
    0 ≤ ∏ i : Fin M, w i (ω i) :=
  Finset.prod_nonneg fun i _ ↦ hw i (ω i)

/-- The product weights over `Fin M → α` sum to `1` when each coordinate weight sums to `1`. -/
lemma sum_prod_weight {M : ℕ} {w : Fin M → α → ℝ} (hsum : ∀ i, ∑ x : α, w i x = 1) :
    ∑ ω : Fin M → α, (∏ i : Fin M, w i (ω i)) = 1 := by
  rw [← Fintype.prod_sum (fun i x ↦ w i x)]
  simp [hsum]

/-- Product expectation on `Fin 0 → α` evaluates the observable at `Fin.elim0`. -/
@[simp]
lemma finExpect_zero (w : Fin 0 → α → ℝ) (F : (Fin 0 → α) → ℝ) :
    finExpect w F = F Fin.elim0 := by
  rw [finExpect, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  exact congrArg F (Subsingleton.elim _ _)

/-- Product variance on `Fin 0 → α` vanishes identically. -/
@[simp]
lemma finVar_zero (w : Fin 0 → α → ℝ) (F : (Fin 0 → α) → ℝ) :
    finVar w F = 0 := by
  simp [finVar]

/-- Product expectation of a constant function equals that constant when weights sum to `1`. -/
lemma finExpect_const {M : ℕ} {w : Fin M → α → ℝ}
    (hsum : ∀ i, ∑ x : α, w i x = 1) (c : ℝ) :
    finExpect (M := M) w (fun _ ↦ c) = c := by
  simp only [finExpect, ← Finset.sum_mul, sum_prod_weight hsum, one_mul]

/-- Additivity of `finExpect`. -/
lemma finExpect_add {M : ℕ} (w : Fin M → α → ℝ) (F G : (Fin M → α) → ℝ) :
    finExpect w (fun ω ↦ F ω + G ω) = finExpect w F + finExpect w G := by
  simp only [finExpect, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `finExpect`. -/
lemma finExpect_sub {M : ℕ} (w : Fin M → α → ℝ) (F G : (Fin M → α) → ℝ) :
    finExpect w (fun ω ↦ F ω - G ω) = finExpect w F - finExpect w G := by
  simp only [finExpect, mul_sub, Finset.sum_sub_distrib]

/-- Scalar multiplication on the left pulls out of `finExpect`. -/
lemma finExpect_mul_left {M : ℕ} (w : Fin M → α → ℝ) (c : ℝ) (F : (Fin M → α) → ℝ) :
    finExpect w (fun ω ↦ c * F ω) = c * finExpect w F := by
  simp only [finExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  ring

/-- Pointwise monotonicity of `finExpect` under nonnegative coordinate weights. -/
lemma finExpect_le_finExpect {M : ℕ} {w : Fin M → α → ℝ} (hw : ∀ i x, 0 ≤ w i x)
    {F G : (Fin M → α) → ℝ} (h : ∀ ω, F ω ≤ G ω) :
    finExpect w F ≤ finExpect w G :=
  Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω) (prod_weight_nonneg hw ω)

/-- Nonnegativity of `finExpect` for pointwise nonnegative observables. -/
lemma finExpect_nonneg {M : ℕ} {w : Fin M → α → ℝ} (hw : ∀ i x, 0 ≤ w i x)
    {F : (Fin M → α) → ℝ} (h : ∀ ω, 0 ≤ F ω) :
    0 ≤ finExpect w F :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (prod_weight_nonneg hw ω) (h ω)

/-- Triangle inequality for `finExpect` under nonnegative coordinate weights. -/
lemma abs_finExpect_le {M : ℕ} {w : Fin M → α → ℝ} (hw : ∀ i x, 0 ≤ w i x)
    (F : (Fin M → α) → ℝ) :
    |finExpect w F| ≤ finExpect w (fun ω ↦ |F ω|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (prod_weight_nonneg hw ω)]

/-- Finite-sum linearity of `finExpect`. -/
lemma finExpect_sum {M : ℕ} {ι : Type*} (w : Fin M → α → ℝ) (s : Finset ι)
    (F : ι → (Fin M → α) → ℝ) :
    finExpect w (fun ω ↦ ∑ i ∈ s, F i ω) = ∑ i ∈ s, finExpect w (F i) := by
  simp only [finExpect, Finset.mul_sum]
  exact Finset.sum_comm

/-- Splitting `finExpect` on `Fin (M + 1) → α` into coordinate `0` and the tail `Fin M → α`. -/
lemma finExpect_succ {M : ℕ} (w : Fin (M + 1) → α → ℝ) (F : (Fin (M + 1) → α) → ℝ) :
    finExpect w F =
      finExpect (M := M) (fun i ↦ w i.succ) (fun τ ↦ ∑ x : α, w 0 x * F (Fin.cons x τ)) := by
  unfold finExpect
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (M + 1) ↦ α))]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  ring

omit [Fintype α] in
private lemma finCons_update_succ {M : ℕ} (x : α) (τ : Fin M → α) (j : Fin M) (y : α) :
    Fin.cons x (Function.update τ j y) =
      Function.update (Fin.cons x τ : Fin (M + 1) → α) j.succ y := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero]
  · intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Fin.succ_inj, hk]

omit [Fintype α] in
private lemma finCons_eq_update_zero {M : ℕ} (x x₀ : α) (τ : Fin M → α) :
    Fin.cons x τ = Function.update (Fin.cons x₀ τ : Fin (M + 1) → α) 0 x := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro k; simp

private lemma nonempty_of_sum_eq_one {w : α → ℝ} (hsum : ∑ x : α, w x = 1) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hsum

/-- **Asymmetric Efron--Stein inequality** on heterogeneous finite product spaces `Fin M → α`:
if each `F_t` is independent of the `t`-th coordinate, then
`finVar w F ≤ ∑ t : Fin M, finExpect w (fun ω ↦ (F ω - F_t t ω) ^ 2)`. -/
theorem finVar_le_sum_asymmetric {M : ℕ} {w : Fin M → α → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hsum : ∀ i, ∑ x : α, w i x = 1)
    (F : (Fin M → α) → ℝ) (F_t : Fin M → (Fin M → α) → ℝ)
    (hind : ∀ (t : Fin M) (ω : Fin M → α) (x : α), F_t t (Function.update ω t x) = F_t t ω) :
    finVar w F ≤ ∑ t : Fin M, finExpect w (fun ω ↦ (F ω - F_t t ω) ^ 2) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    let w' : Fin M → α → ℝ := fun i ↦ w i.succ
    have hw' : ∀ i x, 0 ≤ w' i x := fun i x ↦ hw i.succ x
    have hsum' : ∀ i, ∑ x : α, w' i x = 1 := fun i ↦ hsum i.succ
    let G : (Fin M → α) → ℝ := fun τ ↦ ∑ x : α, w 0 x * F (Fin.cons x τ)
    have hEF : finExpect w F = finExpect w' G := finExpect_succ w F
    have htot :
        finVar w F =
          finExpect w' (fun τ ↦ ∑ x : α, w 0 x * (F (Fin.cons x τ) - G τ) ^ 2) +
            finVar w' G := by
      rw [finVar, finExpect_succ w, hEF, finVar, ← finExpect_add]
      congr 1
      ext τ
      have hcross :
          ∑ x : α, w 0 x * (F (Fin.cons x τ) - finExpect w' G) ^ 2 =
            ∑ x : α, w 0 x * (F (Fin.cons x τ) - G τ) ^ 2 + (G τ - finExpect w' G) ^ 2 := by
        calc
          ∑ x : α, w 0 x * (F (Fin.cons x τ) - finExpect w' G) ^ 2
            = ∑ x : α, (w 0 x * (F (Fin.cons x τ) - G τ) ^ 2 +
                2 * (G τ - finExpect w' G) * (w 0 x * F (Fin.cons x τ)) -
                2 * (G τ - finExpect w' G) * G τ * w 0 x +
                (G τ - finExpect w' G) ^ 2 * w 0 x) := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  ring
          _ = ∑ x : α, w 0 x * (F (Fin.cons x τ) - G τ) ^ 2 +
                2 * (G τ - finExpect w' G) * (∑ x : α, w 0 x * F (Fin.cons x τ)) -
                2 * (G τ - finExpect w' G) * G τ * (∑ x : α, w 0 x) +
                (G τ - finExpect w' G) ^ 2 * (∑ x : α, w 0 x) := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = ∑ x : α, w 0 x * (F (Fin.cons x τ) - G τ) ^ 2 + (G τ - finExpect w' G) ^ 2 := by
                rw [hsum 0]
                change ∑ x : α, w 0 x * (F (Fin.cons x τ) - G τ) ^ 2 +
                    2 * (G τ - finExpect w' G) * G τ -
                    2 * (G τ - finExpect w' G) * G τ * 1 +
                    (G τ - finExpect w' G) ^ 2 * 1 =
                  ∑ x : α, w 0 x * (F (Fin.cons x τ) - G τ) ^ 2 + (G τ - finExpect w' G) ^ 2
                ring
      exact hcross
    have hα : Nonempty α := nonempty_of_sum_eq_one (hsum 0)
    obtain ⟨x₀⟩ := hα
    have hterm0 :
        finExpect w' (fun τ ↦ ∑ x : α, w 0 x * (F (Fin.cons x τ) - G τ) ^ 2) ≤
          finExpect w (fun ω ↦ (F ω - F_t 0 ω) ^ 2) := by
      rw [finExpect_succ w]
      refine finExpect_le_finExpect hw' fun τ ↦ ?_
      have hmin := sum_weight_sq_sub_mean_le (hsum 0) (fun x ↦ F (Fin.cons x τ))
        (F_t 0 (Fin.cons x₀ τ))
      have heq :
          ∑ x : α, w 0 x * (F (Fin.cons x τ) - F_t 0 (Fin.cons x₀ τ)) ^ 2 =
            ∑ x : α, w 0 x * (F (Fin.cons x τ) - F_t 0 (Fin.cons x τ)) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hF0 : F_t 0 (Fin.cons x τ) = F_t 0 (Fin.cons x₀ τ) := by
          rw [finCons_eq_update_zero x x₀ τ, hind 0 (Fin.cons x₀ τ) x]
        rw [hF0]
      exact hmin.trans_eq heq
    let G_t : Fin M → (Fin M → α) → ℝ :=
      fun j τ ↦ ∑ x : α, w 0 x * F_t j.succ (Fin.cons x τ)
    have hind' : ∀ (j : Fin M) (τ : Fin M → α) (y : α),
        G_t j (Function.update τ j y) = G_t j τ := by
      intro j τ y
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [finCons_update_succ, hind j.succ (Fin.cons x τ) y]
    have htail_ih := ih (w := w') hw' hsum' G G_t hind'
    have htail_step :
        ∀ j : Fin M,
          finExpect w' (fun τ ↦ (G τ - G_t j τ) ^ 2) ≤
            finExpect w (fun ω ↦ (F ω - F_t j.succ ω) ^ 2) := by
      intro j
      rw [finExpect_succ w]
      refine finExpect_le_finExpect hw' fun τ ↦ ?_
      have hdiff :
          G τ - G_t j τ = ∑ x : α, w 0 x * (F (Fin.cons x τ) - F_t j.succ (Fin.cons x τ)) := by
        simp only [G, G_t, ← Finset.sum_sub_distrib, mul_sub]
      rw [hdiff]
      exact sq_sum_weight_le (hw 0) (hsum 0)
        (fun x ↦ F (Fin.cons x τ) - F_t j.succ (Fin.cons x τ))
    have htail :
        finVar w' G ≤ ∑ j : Fin M, finExpect w (fun ω ↦ (F ω - F_t j.succ ω) ^ 2) :=
      htail_ih.trans (Finset.sum_le_sum fun j _ ↦ htail_step j)
    rw [htot, Fin.sum_univ_succ]
    exact add_le_add hterm0 htail

/-- Product expectation of a function depending on a single coordinate `i₀ : Fin M`. -/
lemma finExpect_coord {M : ℕ} {w : Fin M → α → ℝ} (hsum : ∀ i, ∑ x : α, w i x = 1)
    (i₀ : Fin M) (g : α → ℝ) :
    finExpect w (fun ω : Fin M → α ↦ g (ω i₀)) = ∑ x : α, w i₀ x * g x := by
  induction M with
  | zero => exact i₀.elim0
  | succ M ih =>
    rw [finExpect_succ]
    refine Fin.cases ?_ ?_ i₀
    · simp only [Fin.cons_zero]
      exact finExpect_const (fun i ↦ hsum i.succ) _
    · intro j
      simp only [Fin.cons_succ]
      have hconst :
          (fun τ : Fin M → α ↦ ∑ x : α, w 0 x * g (τ j)) = fun τ : Fin M → α ↦ g (τ j) := by
        ext τ
        rw [← Finset.sum_mul, hsum 0, one_mul]
      rw [hconst]
      exact ih (fun i ↦ hsum i.succ) j

/-- Variance of a sum of independent coordinate functions `∑ i, g i (ω i)`. -/
lemma finVar_sum_coord_le {M : ℕ} {w : Fin M → α → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hsum : ∀ i, ∑ x : α, w i x = 1)
    (g : Fin M → α → ℝ) :
    finVar w (fun ω ↦ ∑ i : Fin M, g i (ω i)) ≤
      ∑ i : Fin M, ∑ x : α, w i x * (g i x) ^ 2 := by
  let F : (Fin M → α) → ℝ := fun ω ↦ ∑ i : Fin M, g i (ω i)
  let F_t : Fin M → (Fin M → α) → ℝ :=
    fun t ω ↦ ∑ i ∈ Finset.univ.erase t, g i (ω i)
  have hind : ∀ (t : Fin M) (ω : Fin M → α) (x : α),
      F_t t (Function.update ω t x) = F_t t ω := by
    intro t ω x
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ t := (Finset.mem_erase.mp hi).1
    rw [Function.update_of_ne hne]
  have hsub : ∀ (t : Fin M) (ω : Fin M → α), F ω - F_t t ω = g t (ω t) := by
    intro t ω
    have hadd : F ω = g t (ω t) + F_t t ω := by
      simp [F, F_t]
    linarith
  calc
    finVar w F
      ≤ ∑ t : Fin M, finExpect w (fun ω ↦ (F ω - F_t t ω) ^ 2) :=
          finVar_le_sum_asymmetric hw hsum F F_t hind
    _ = ∑ t : Fin M, finExpect w (fun ω ↦ (g t (ω t)) ^ 2) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          congr 1; ext ω; rw [hsub]
    _ = ∑ t : Fin M, ∑ x : α, w t x * (g t x) ^ 2 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          exact finExpect_coord hsum t (fun x ↦ (g t x) ^ 2)

/-- Variance bound `≤ M * R ^ 2` for a sum of bounded coordinate functions (`|g i x| ≤ R`). -/
lemma finVar_sum_coord_le_mul_sq {M : ℕ} {w : Fin M → α → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hsum : ∀ i, ∑ x : α, w i x = 1)
    (g : Fin M → α → ℝ) {R : ℝ} (hgR : ∀ i x, |g i x| ≤ R) :
    finVar w (fun ω ↦ ∑ i : Fin M, g i (ω i)) ≤ (M : ℝ) * R ^ 2 := by
  refine (finVar_sum_coord_le hw hsum g).trans ?_
  calc
    ∑ i : Fin M, ∑ x : α, w i x * (g i x) ^ 2
      ≤ ∑ i : Fin M, ∑ x : α, w i x * R ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hw i x)
          calc
            (g i x) ^ 2 = |g i x| ^ 2 := (sq_abs (g i x)).symm
            _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hgR i x) 2
    _ = ∑ _i : Fin M, R ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul, hsum i, one_mul]
    _ = (M : ℝ) * R ^ 2 := by
          simp

/-- Weighted Markov's inequality on `Fin M → α` in indicator-expectation form. -/
lemma finProb_ge_le_div {M : ℕ} {w : Fin M → α → ℝ} (hw : ∀ i x, 0 ≤ w i x)
    {t : ℝ} (ht : 0 < t) {F : (Fin M → α) → ℝ} (hF : ∀ ω, 0 ≤ F ω) :
    finExpect w (fun ω : Fin M → α ↦ if t ≤ F ω then (1 : ℝ) else 0) ≤
      finExpect w F / t := by
  have hpt : ∀ ω : Fin M → α, (if t ≤ F ω then (1 : ℝ) else 0) ≤ (1 / t) * F ω := by
    intro ω
    split_ifs with h
    · rw [one_div, inv_mul_eq_div, le_div_iff₀ ht, one_mul]
      exact h
    · positivity [hF ω]
  refine (finExpect_le_finExpect hw hpt).trans ?_
  rw [finExpect_mul_left, one_div_mul_eq_div]

/-- Weighted Chebyshev's inequality on `Fin M → α` in indicator-expectation form. -/
lemma finProb_abs_sub_ge_le {M : ℕ} {w : Fin M → α → ℝ} (hw : ∀ i x, 0 ≤ w i x)
    {t : ℝ} (ht : 0 < t) (F : (Fin M → α) → ℝ) :
    finExpect w (fun ω : Fin M → α ↦ if t ≤ |F ω - finExpect w F| then (1 : ℝ) else 0) ≤
      finVar w F / t ^ 2 := by
  have hpt :
      ∀ ω : Fin M → α,
        (if t ≤ |F ω - finExpect w F| then (1 : ℝ) else 0) ≤
          if t ^ 2 ≤ (F ω - finExpect w F) ^ 2 then (1 : ℝ) else 0 := by
    intro ω
    split_ifs with h₁ h₂
    · exact le_rfl
    · exfalso
      apply h₂
      calc
        t ^ 2 ≤ |F ω - finExpect w F| ^ 2 := pow_le_pow_left₀ ht.le h₁ 2
        _ = (F ω - finExpect w F) ^ 2 := sq_abs _
    · exact zero_le_one
    · exact le_rfl
  refine (finExpect_le_finExpect hw hpt).trans ?_
  exact finProb_ge_le_div hw (sq_pos_of_pos ht) (fun _ ↦ sq_nonneg _)

/-- Concave Jensen inequality for `t ↦ t ^ (1 / p)` (`1 ≤ p`) on finite product spaces. -/
lemma finExpect_rpow_inv_le {M : ℕ} {w : Fin M → α → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hsum : ∀ i, ∑ x : α, w i x = 1)
    {p : ℝ} (hp : 1 ≤ p) {F : (Fin M → α) → ℝ} (hF : ∀ ω, 0 ≤ F ω) :
    finExpect w (fun ω ↦ (F ω) ^ (1 / p)) ≤ (finExpect w F) ^ (1 / p) := by
  have hr0 : 0 ≤ 1 / p := by positivity
  have hr1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp (by positivity)
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (1 / p)) :=
    Real.concaveOn_rpow hr0 hr1
  have hj := hconc.le_map_sum
    (t := Finset.univ)
    (w := fun ω : Fin M → α ↦ ∏ i : Fin M, w i (ω i))
    (p := F)
    (fun ω _ ↦ prod_weight_nonneg hw ω)
    (sum_prod_weight hsum)
    (fun ω _ ↦ hF ω)
  simpa only [smul_eq_mul, finExpect] using hj

end FiniteProb

section Witness

example :
    let w : Fin 2 → Bool → ℝ :=
      fun i b ↦ if i = 0 then (if b then (1 : ℝ) / 3 else 2 / 3)
        else (if b then (1 : ℝ) / 4 else 3 / 4)
    let g : Fin 2 → Bool → ℝ :=
      fun i b ↦ if i = 0 then (if b then (2 : ℝ) else -1)
        else (if b then (1 : ℝ) else -2)
    let H : (Fin 2 → Bool) → ℝ := fun ω ↦ if ω 0 = ω 1 then (2 : ℝ) else -1
    let H_t : Fin 2 → (Fin 2 → Bool) → ℝ :=
      fun t ω ↦ if t = 0 then (if ω 1 then (1 : ℝ) else 0)
        else (if ω 0 then (1 : ℝ) else 0)
    0 < finVar w H ∧
      finVar w H ≤ ∑ t : Fin 2, finExpect w (fun ω ↦ (H ω - H_t t ω) ^ 2) ∧
      0 < finVar w (fun ω ↦ ∑ i : Fin 2, g i (ω i)) ∧
      finVar w (fun ω ↦ ∑ i : Fin 2, g i (ω i)) ≤ (2 : ℝ) * (2 : ℝ) ^ 2 := by
  intro w g H H_t
  have hw : ∀ i x, 0 ≤ w i x := by
    intro i x
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> cases x <;> norm_num [w]
  have hsum : ∀ i, ∑ x : Bool, w i x = 1 := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [w] <;> norm_num
  have hind : ∀ (t : Fin 2) (ω : Fin 2 → Bool) (x : Bool),
      H_t t (Function.update ω t x) = H_t t ω := by
    intro t ω x
    refine Fin.cases ?_ (fun j ↦ ?_) t
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [H_t, hne]
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [H_t]
  have hgR : ∀ i x, |g i x| ≤ (2 : ℝ) := by
    intro i x
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> cases x <;> norm_num [g]
  refine ⟨?_, finVar_le_sum_asymmetric hw hsum H H_t hind, ?_,
    finVar_sum_coord_le_mul_sq hw hsum g hgR⟩
  · simp only [finVar, finExpect_succ, finExpect_zero, Fintype.sum_bool,
      Fin.cons_zero, Fin.succ_zero_eq_one, w, H]
    norm_num
  · simp only [finVar, finExpect_succ, finExpect_zero, Fintype.sum_bool,
      Fin.sum_univ_two, Fin.cons_zero, Fin.succ_zero_eq_one, w, g]
    norm_num

end Witness

end PaperLib.Probability.Concentration
