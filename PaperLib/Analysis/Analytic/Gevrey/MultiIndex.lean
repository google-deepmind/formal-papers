/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multi-Index Combinatorics, Gevrey Convolution, and Stechkin's Inequality

This module develops multi-index combinatorics on finitely supported sequences `ℕ →₀ ℕ`,
the Gevrey convolution estimate, finite and infinite multinomial identities, exponential
tail-sum bounds for no-singleton multi-indices, and Stechkin's tail-summability inequality
for nonnegative non-increasing `ℓ^p` sequences under standard Lean axioms.

## Main definitions

- `PaperLib.Gevrey.order`, `PaperLib.Gevrey.factorial`, `PaperLib.Gevrey.choose`,
  `PaperLib.Gevrey.weightPow`: multi-index order `|ν|`, factorial `ν!`, binomial coefficient
  `choose ν μ`, and weighted power `β^ν`.

## Main results

- `PaperLib.Gevrey.sum_choose_filter_order_eq`: generalized Vandermonde identity on `ℕ →₀ ℕ`.
- `PaperLib.Gevrey.gevrey_convolution`: Gevrey convolution estimate for `1 ≤ s`, `1 < η`.
- `PaperLib.Gevrey.sum_weightPow_div_factorial_finsuppAntidiag` and
  `PaperLib.Gevrey.tsum_weightPow_div_factorial_tail`: finite and tail-infinite multinomial
  identities.
- `PaperLib.Gevrey.sum_noOne_weightPow_div_factorial_le`: exponential upper bound on multi-index
  sums with no unit coordinate (`ν j ≠ 1`).
- `PaperLib.Gevrey.stechkin_inequality`: Stechkin's tail `ℓ^q` bound for nonnegative
  non-increasing `ℓ^p` sequences (`0 < p < q`).

## References

- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in
  Mathematics, Springer, 2003, doi:10.1007/978-3-642-61497-2, ISBN 9783540006626.
- L. Rodino, *Linear Partial Differential Operators in Gevrey Spaces*, World Scientific, 1993,
  doi:10.1142/1550, ISBN 9789810208455.
- L. Boutet de Monvel and P. Krée, "Pseudo-differential operators and Gevrey classes",
  *Annales de l'Institut Fourier* 17 (1967), no. 1, 295–323, doi:10.5802/aif.258.
- S. B. Stechkin, "On absolute convergence of orthogonal series" (in Russian), *Dokl. Akad. Nauk
  SSSR* 102 (1955), 37–40.
- A. B. Ferrari and E. S. Titi, "Gevrey regularity for nonlinear analytic parabolic equations",
  *Communications in Partial Differential Equations* 23 (1998), no. 1–2, 424–448,
  doi:10.1080/03605309808821336.
- R. W. Braun, R. Meise, and B. A. Taylor, "Ultradifferentiable functions and Fourier analysis",
  *Results in Mathematics* 17 (1990), no. 3–4, 206–237, doi:10.1007/bf03322459.
* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Nat

namespace PaperLib.Gevrey

/-! ### Multi-index order, factorial, binomial coefficient, and weighted powers -/

/-- Total order `|ν| = ∑ j, ν j` of a finitely supported multi-index `ν : ℕ →₀ ℕ`. -/
@[expose] def order (ν : ℕ →₀ ℕ) : ℕ :=
  ν.sum fun _ k ↦ k

/-- Multi-index factorial `ν! = ∏ j, (ν j)!` of a finitely supported multi-index `ν : ℕ →₀ ℕ`. -/
@[expose] def factorial (ν : ℕ →₀ ℕ) : ℕ :=
  ν.prod fun _ k ↦ k.factorial

/-- Multi-index binomial coefficient `∏ j ∈ supp ν ∪ supp μ, (ν j).choose (μ j)`.
Vanishes whenever `¬ (μ ≤ ν)` and equals `ν.prod (fun j k ↦ k.choose (μ j))` when `μ ≤ ν`. -/
@[expose] def choose (ν μ : ℕ →₀ ℕ) : ℕ :=
  ∏ j ∈ ν.support ∪ μ.support, (ν j).choose (μ j)

/-- Weighted multi-index power `β^ν = ∏ j ∈ supp ν, β j ^ (ν j)` for `β : ℕ → ℝ`. -/
@[expose] def weightPow (β : ℕ → ℝ) (ν : ℕ →₀ ℕ) : ℝ :=
  ν.prod fun j k ↦ β j ^ k

lemma order_def (ν : ℕ →₀ ℕ) : order ν = ν.sum fun _ k ↦ k := rfl

lemma factorial_def (ν : ℕ →₀ ℕ) : factorial ν = ν.prod fun _ k ↦ k.factorial := rfl

lemma choose_def (ν μ : ℕ →₀ ℕ) :
    choose ν μ = ∏ j ∈ ν.support ∪ μ.support, (ν j).choose (μ j) := rfl

lemma weightPow_def (β : ℕ → ℝ) (ν : ℕ →₀ ℕ) :
    weightPow β ν = ν.prod fun j k ↦ β j ^ k := rfl

@[simp, grind =]
lemma order_zero : order 0 = 0 := by
  simp [order]

@[simp, grind =]
lemma order_single (j k : ℕ) : order (Finsupp.single j k) = k := by
  simp [order]

@[simp, grind =]
lemma order_add (ν μ : ℕ →₀ ℕ) : order (ν + μ) = order ν + order μ := by
  simp only [order]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

lemma order_eq_sum_of_support_subset {ν : ℕ →₀ ℕ} {S : Finset ℕ} (hS : ν.support ⊆ S) :
    order ν = ∑ j ∈ S, ν j := by
  rw [order_def, Finsupp.sum]
  exact Finset.sum_subset hS fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj

lemma apply_le_order (ν : ℕ →₀ ℕ) (j : ℕ) : ν j ≤ order ν := by
  by_cases hj : j ∈ ν.support
  · exact Finset.single_le_sum (f := fun i ↦ ν i) (fun _ _ ↦ Nat.zero_le _) hj
  · simp [Finsupp.notMem_support_iff.mp hj]

lemma order_mono {μ ν : ℕ →₀ ℕ} (h : μ ≤ ν) : order μ ≤ order ν := by
  rw [order_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := ν.support)),
    order_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := μ.support))]
  exact Finset.sum_le_sum fun j _ ↦ h j

lemma order_sub {μ ν : ℕ →₀ ℕ} (h : μ ≤ ν) : order (ν - μ) = order ν - order μ := by
  have hord := congrArg order (tsub_add_cancel_of_le h)
  rw [order_add] at hord
  omega

@[simp, grind =]
lemma order_eq_zero {ν : ℕ →₀ ℕ} : order ν = 0 ↔ ν = 0 := by
  constructor
  · intro h
    ext j
    have := apply_le_order ν j
    simp only [FunLike.coe_zero, Pi.zero_apply]
    omega
  · rintro rfl
    exact order_zero

lemma order_pos_iff {ν : ℕ →₀ ℕ} : 0 < order ν ↔ ν ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, order_eq_zero]

@[simp, grind =]
lemma factorial_zero : factorial 0 = 1 := by
  simp [factorial]

@[simp, grind =]
lemma factorial_single (j k : ℕ) : factorial (Finsupp.single j k) = k.factorial := by
  rw [factorial_def, Finsupp.prod_single_index (by simp)]

lemma factorial_eq_prod_of_support_subset {ν : ℕ →₀ ℕ} {S : Finset ℕ} (hS : ν.support ⊆ S) :
    factorial ν = ∏ j ∈ S, (ν j).factorial := by
  rw [factorial_def, Finsupp.prod]
  exact Finset.prod_subset hS fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]

lemma factorial_pos (ν : ℕ →₀ ℕ) : 0 < factorial ν := by
  rw [factorial_def, Finsupp.prod]
  exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

lemma factorial_ne_zero (ν : ℕ →₀ ℕ) : factorial ν ≠ 0 :=
  (factorial_pos ν).ne'

lemma factorial_add_of_disjoint {ν μ : ℕ →₀ ℕ} (h : Disjoint ν.support μ.support) :
    factorial (ν + μ) = factorial ν * factorial μ := by
  simp only [factorial_def]
  exact Finsupp.prod_add_index_of_disjoint (g := fun _ k ↦ k.factorial) h

lemma factorial_mul_multinomial (ν : ℕ →₀ ℕ) :
    factorial ν * ν.multinomial = (order ν).factorial := by
  simpa [factorial_def, order_def, Finsupp.prod, Finsupp.sum, Finsupp.multinomial_eq] using
    Nat.multinomial_spec ν.support ν

lemma factorial_dvd_order_factorial (ν : ℕ →₀ ℕ) : factorial ν ∣ (order ν).factorial :=
  ⟨ν.multinomial, (factorial_mul_multinomial ν).symm⟩

lemma factorial_le_order_factorial (ν : ℕ →₀ ℕ) : factorial ν ≤ (order ν).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (factorial_dvd_order_factorial ν)

lemma choose_eq_prod_of_support_subset {ν μ : ℕ →₀ ℕ} {S : Finset ℕ}
    (hν : ν.support ⊆ S) (hμ : μ.support ⊆ S) :
    choose ν μ = ∏ j ∈ S, (ν j).choose (μ j) := by
  rw [choose_def]
  exact Finset.prod_subset (Finset.union_subset hν hμ) fun j _ hj ↦ by
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hj
    simp [hj.1, hj.2]

lemma choose_eq_prod_of_le {ν μ : ℕ →₀ ℕ} (h : μ ≤ ν) :
    choose ν μ = ν.prod fun j k ↦ k.choose (μ j) := by
  rw [choose_def, Finset.union_eq_left.mpr (Finsupp.support_mono h), Finsupp.prod]

lemma choose_eq_zero_of_not_le {ν μ : ℕ →₀ ℕ} (h : ¬ μ ≤ ν) : choose ν μ = 0 := by
  rw [Finsupp.le_def] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  have hjμ : j ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
  rw [choose_def]
  exact Finset.prod_eq_zero (Finset.mem_union_right _ hjμ) (Nat.choose_eq_zero_of_lt hj)

@[simp, grind =]
lemma choose_zero_right (ν : ℕ →₀ ℕ) : choose ν 0 = 1 := by
  simp [choose]

lemma choose_zero_left (μ : ℕ →₀ ℕ) : choose 0 μ = if μ = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · refine choose_eq_zero_of_not_le fun hle ↦ h (le_antisymm hle bot_le)

@[simp, grind =]
lemma choose_self (ν : ℕ →₀ ℕ) : choose ν ν = 1 := by
  simp [choose]

lemma choose_single_single (j a b : ℕ) :
    choose (Finsupp.single j a) (Finsupp.single j b) = a.choose b := by
  rw [choose_eq_prod_of_support_subset (S := {j}) Finsupp.support_single_subset
    Finsupp.support_single_subset]
  simp

lemma choose_symm {ν μ : ℕ →₀ ℕ} (h : μ ≤ ν) : choose ν (ν - μ) = choose ν μ := by
  rw [choose_eq_prod_of_support_subset Finset.Subset.rfl (Finsupp.support_mono tsub_le_self),
    choose_eq_prod_of_le h, Finsupp.prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa [Finsupp.tsub_apply] using Nat.choose_symm (h j)

lemma choose_pos_iff {ν μ : ℕ →₀ ℕ} : 0 < choose ν μ ↔ μ ≤ ν := by
  constructor
  · intro hpos
    by_contra h
    exact hpos.ne' (choose_eq_zero_of_not_le h)
  · intro h
    rw [choose_eq_prod_of_le h, Finsupp.prod]
    exact Finset.prod_pos fun j _ ↦ Nat.choose_pos (h j)

lemma choose_add_of_disjoint {ν₁ ν₂ μ₁ μ₂ : ℕ →₀ ℕ}
    (h1 : Disjoint ν₁.support ν₂.support) (h2 : Disjoint ν₁.support μ₂.support)
    (h3 : Disjoint μ₁.support ν₂.support) (h4 : Disjoint μ₁.support μ₂.support) :
    choose (ν₁ + ν₂) (μ₁ + μ₂) = choose ν₁ μ₁ * choose ν₂ μ₂ := by
  have hdisj : Disjoint (ν₁.support ∪ μ₁.support) (ν₂.support ∪ μ₂.support) := by
    simp [h1, h2, h3, h4]
  have hsupν : (ν₁ + ν₂).support ⊆ (ν₁.support ∪ μ₁.support) ∪ (ν₂.support ∪ μ₂.support) :=
    Finsupp.support_add.trans (Finset.union_subset_union Finset.subset_union_left
      Finset.subset_union_left)
  have hsupμ : (μ₁ + μ₂).support ⊆ (ν₁.support ∪ μ₁.support) ∪ (ν₂.support ∪ μ₂.support) :=
    Finsupp.support_add.trans (Finset.union_subset_union Finset.subset_union_right
      Finset.subset_union_right)
  rw [choose_eq_prod_of_support_subset hsupν hsupμ, Finset.prod_union hdisj, choose_def, choose_def]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj2 : j ∉ ν₂.support ∪ μ₂.support := Finset.disjoint_left.mp hdisj hj
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hj2
    simp [hj2.1, hj2.2]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : j ∉ ν₁.support ∪ μ₁.support := Finset.disjoint_right.mp hdisj hj
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hj1
    simp [hj1.1, hj1.2]

lemma choose_mul_factorial {ν μ : ℕ →₀ ℕ} (h : μ ≤ ν) :
    choose ν μ * factorial μ * factorial (ν - μ) = factorial ν := by
  rw [choose_eq_prod_of_le h, Finsupp.prod,
    factorial_eq_prod_of_support_subset (Finsupp.support_mono h),
    factorial_eq_prod_of_support_subset (Finsupp.support_mono tsub_le_self),
    factorial_def, Finsupp.prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa [Finsupp.tsub_apply, mul_assoc] using Nat.choose_mul_factorial_mul_factorial (h j)

@[simp, grind =]
lemma weightPow_zero (β : ℕ → ℝ) : weightPow β 0 = 1 := by
  simp [weightPow]

@[simp, grind =]
lemma weightPow_single (β : ℕ → ℝ) (j k : ℕ) :
    weightPow β (Finsupp.single j k) = β j ^ k := by
  simp [weightPow]

lemma weightPow_eq_prod_of_support_subset (β : ℕ → ℝ) {ν : ℕ →₀ ℕ} {S : Finset ℕ}
    (hS : ν.support ⊆ S) :
    weightPow β ν = ∏ j ∈ S, β j ^ ν j := by
  rw [weightPow_def, Finsupp.prod]
  exact Finset.prod_subset hS fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]

lemma weightPow_add (β : ℕ → ℝ) (ν μ : ℕ →₀ ℕ) :
    weightPow β (ν + μ) = weightPow β ν * weightPow β μ := by
  simp only [weightPow]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

lemma weightPow_mul (α β : ℕ → ℝ) (ν : ℕ →₀ ℕ) :
    weightPow (fun j ↦ α j * β j) ν = weightPow α ν * weightPow β ν := by
  simp only [weightPow, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]

lemma weightPow_const (c : ℝ) (ν : ℕ →₀ ℕ) : weightPow (fun _ ↦ c) ν = c ^ order ν := by
  rw [weightPow_def, order_def, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

lemma weightPow_smul (c : ℝ) (β : ℕ → ℝ) (ν : ℕ →₀ ℕ) :
    weightPow (fun j ↦ c * β j) ν = c ^ order ν * weightPow β ν := by
  rw [weightPow_mul, weightPow_const]

lemma weightPow_nonneg {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j) (ν : ℕ →₀ ℕ) :
    0 ≤ weightPow β ν := by
  rw [weightPow_def, Finsupp.prod]
  exact Finset.prod_nonneg fun j _ ↦ pow_nonneg (hβ j) _

lemma weightPow_pos {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (ν : ℕ →₀ ℕ) :
    0 < weightPow β ν := by
  rw [weightPow_def, Finsupp.prod]
  exact Finset.prod_pos fun j _ ↦ pow_pos (hβ j) _

lemma weightPow_mono {α β : ℕ → ℝ} (hα : ∀ j, 0 ≤ α j) (hle : ∀ j, α j ≤ β j) (ν : ℕ →₀ ℕ) :
    weightPow α ν ≤ weightPow β ν := by
  rw [weightPow_def, weightPow_def, Finsupp.prod, Finsupp.prod]
  exact Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (hα j) _)
    (fun j _ ↦ pow_le_pow_left₀ (hα j) (hle j) _)

lemma abs_weightPow (β : ℕ → ℝ) (ν : ℕ →₀ ℕ) :
    |weightPow β ν| = weightPow (fun j ↦ |β j|) ν := by
  rw [weightPow_def, weightPow_def, Finsupp.prod, Finsupp.prod, Finset.abs_prod]
  refine Finset.prod_congr rfl fun j _ ↦ abs_pow (β j) (ν j)

lemma weightPow_mul_sub (β : ℕ → ℝ) {μ ν : ℕ →₀ ℕ} (h : μ ≤ ν) :
    weightPow β μ * weightPow β (ν - μ) = weightPow β ν := by
  rw [← weightPow_add, add_tsub_cancel_of_le h]

lemma weightPow_congr {α β : ℕ → ℝ} {ν : ℕ →₀ ℕ} (h : ∀ j ∈ ν.support, α j = β j) :
    weightPow α ν = weightPow β ν := by
  rw [weightPow_def, weightPow_def, Finsupp.prod, Finsupp.prod]
  exact Finset.prod_congr rfl fun j hj ↦ by rw [h j hj]

/-! ### Elementary factorial and binomial inequalities -/

/-- For `1 ≤ s` and `k ≤ n`, `C(n, k) * (k!)^s * ((n - k)!)^s ≤ (n!)^s`. -/
theorem choose_mul_factorial_rpow_le {s : ℝ} (hs : 1 ≤ s) {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * (k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s ≤
      (n.factorial : ℝ) ^ s := by
  have h1 : (1 : ℝ) ≤ (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hpow : (n.choose k : ℝ) ≤ (n.choose k : ℝ) ^ s := by
    calc (n.choose k : ℝ) = (n.choose k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n.choose k : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le h1 hs
  have hfact : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  calc (n.choose k : ℝ) * (k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s
      ≤ (n.choose k : ℝ) ^ s * (k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s := by gcongr
    _ = ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) ^ s := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
    _ = (n.factorial : ℝ) ^ s := by rw [hfact]

/-- Elementary exponential bound `n + 1 ≤ 2 ^ n` for all `n : ℕ`. -/
theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc n + 1 + 1 ≤ (n + 1) + (n + 1) := by omega
      _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih ih
      _ = 2 ^ (n + 1) := by ring

/-- Submultiplicative factorial bound `(n + j)! ≤ 2 ^ (n + j) * n! * j!`. -/
theorem add_factorial_le (n j : ℕ) :
    (n + j).factorial ≤ 2 ^ (n + j) * n.factorial * j.factorial := by
  have h1 : (n + j).choose n * n.factorial * j.factorial = (n + j).factorial := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n j)
  have h2 : (n + j).choose n ≤ 2 ^ (n + j) := by
    calc (n + j).choose n
        ≤ ∑ r ∈ Finset.range (n + j + 1), (n + j).choose r :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (n + j) := Nat.sum_range_choose (n + j)
  rw [← h1]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)

/-! ### Generalized Vandermonde identity and Gevrey convolution estimate -/

/-- Generalized Vandermonde identity on finitely supported multi-indices:
for every `ν : ℕ →₀ ℕ` and `k : ℕ`, `∑_{μ ≤ ν, |μ| = k} choose ν μ = (order ν).choose k`. -/
theorem sum_choose_filter_order_eq (ν : ℕ →₀ ℕ) (k : ℕ) :
    ∑ μ ∈ (Finset.Iic ν).filter (fun μ ↦ order μ = k), choose ν μ = (order ν).choose k := by
  induction ν using Finsupp.induction generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst hk
      have hset : (Finset.Iic (0 : ℕ →₀ ℕ)).filter (fun μ ↦ order μ = 0) = {0} := by
        ext μ; simp
      rw [hset]
      simp
    · have hset : (Finset.Iic (0 : ℕ →₀ ℕ)).filter (fun μ ↦ order μ = k) = ∅ := by
        ext μ
        simp only [Finset.mem_filter, Finset.mem_Iic, nonpos_iff_eq_zero, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl
        simpa [order_zero] using Ne.symm hk
      rw [hset]
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
  | single_add j a ν' hj _ha ih =>
    have hdisj : Disjoint (Finsupp.single j a).support ν'.support :=
      Finset.disjoint_of_subset_left Finsupp.support_single_subset (by simpa using hj)
    have hcard_eq :
        ∑ μ ∈ (Finset.Iic (Finsupp.single j a + ν')).filter (fun μ ↦ order μ = k),
          choose (Finsupp.single j a + ν') μ =
        ∑ p ∈ Finset.antidiagonal k,
          a.choose p.1 *
            ∑ μ' ∈ (Finset.Iic ν').filter (fun μ' ↦ order μ' = p.2), choose ν' μ' := by
      have hbi :
          ∑ p ∈ Finset.antidiagonal k,
            ∑ b ∈ (Finset.Iic a).filter (· = p.1),
              ∑ μ' ∈ (Finset.Iic ν').filter (fun μ' ↦ order μ' = p.2),
                choose (Finsupp.single j a + ν') (Finsupp.single j b + μ') =
          ∑ μ ∈ (Finset.Iic (Finsupp.single j a + ν')).filter (fun μ ↦ order μ = k),
            choose (Finsupp.single j a + ν') μ := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij'
          (fun x ↦ Finsupp.single j x.1.2 + x.2)
          (fun μ ↦ ⟨⟨(μ j, order (μ - Finsupp.single j (μ j))), μ j⟩,
            μ - Finsupp.single j (μ j)⟩) ?_ ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
            Finset.mem_Iic] at hx ⊢
          rcases hx with ⟨⟨hp, hb, hbeq⟩, hμ'le, hμ'ord⟩
          refine ⟨add_le_add (Finsupp.single_le_single.mpr hb) hμ'le, ?_⟩
          rw [order_add, order_single, hbeq, hμ'ord, hp]
        · intro μ hμ
          simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_sigma,
            Finset.mem_antidiagonal] at hμ ⊢
          have hμj : μ j ≤ a := by
            simpa [Finsupp.notMem_support_iff.mp hj] using hμ.1 j
          have hsingle_le : Finsupp.single j (μ j) ≤ μ := by
            intro i
            by_cases hi : i = j
            · subst hi; simp
            · rw [Finsupp.single_eq_of_ne hi]; exact Nat.zero_le _
          have hsub_le : μ - Finsupp.single j (μ j) ≤ ν' := by
            intro i
            by_cases hi : i = j
            · subst hi; simp
            · have h1 := hμ.1 i
              rw [add_apply, Finsupp.single_eq_of_ne hi, zero_add] at h1
              rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi, tsub_zero]
              exact h1
          have hord : μ j + order (μ - Finsupp.single j (μ j)) = k := by
            rw [order_sub hsingle_le, order_single, hμ.2]
            have := apply_le_order μ j
            omega
          exact ⟨⟨hord, hμj, trivial⟩, hsub_le, trivial⟩
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
            Finset.mem_Iic] at hx
          rcases hx with ⟨⟨_, _, hbeq⟩, hμ'le, hμ'ord⟩
          have hjμ' : x.2 j = 0 := by
            have := hμ'le j
            rw [Finsupp.notMem_support_iff.mp hj] at this
            omega
          have hval : (Finsupp.single j x.1.2 + x.2) j = x.1.2 := by simp [hjμ']
          have hsub : Finsupp.single j x.1.2 + x.2 - Finsupp.single j x.1.2 = x.2 :=
            add_tsub_cancel_left _ _
          rcases x with ⟨⟨⟨p1, p2⟩, b⟩, μ'⟩
          simp only at hbeq hμ'ord hval hsub ⊢
          subst hbeq
          simp only [hval, hsub, hμ'ord]
        · intro μ _
          ext i
          by_cases hi : i = j
          · subst hi; simp
          · rw [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi,
              zero_add, tsub_zero]
        · intro _ _; rfl
      rw [← hbi]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hpa : p.1 ≤ a
      · have hfilt : (Finset.Iic a).filter (· = p.1) = {p.1} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hpa, h⟩⟩
        rw [hfilt, Finset.sum_singleton, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ' hμ' ↦ ?_
        have hμ'le : μ' ≤ ν' := Finset.mem_Iic.mp (Finset.mem_filter.mp hμ').1
        have hjμ' : j ∉ μ'.support := fun h ↦ hj (Finsupp.support_mono hμ'le h)
        have h2 : Disjoint (Finsupp.single j a).support μ'.support :=
          Finset.disjoint_of_subset_left Finsupp.support_single_subset (by simpa using hjμ')
        have h3 : Disjoint (Finsupp.single j p.1).support ν'.support :=
          Finset.disjoint_of_subset_left Finsupp.support_single_subset (by simpa using hj)
        have h4 : Disjoint (Finsupp.single j p.1).support μ'.support :=
          Finset.disjoint_of_subset_left Finsupp.support_single_subset (by simpa using hjμ')
        rw [choose_add_of_disjoint hdisj h2 h3 h4, choose_single_single]
      · have hfilt : (Finset.Iic a).filter (· = p.1) = ∅ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false, not_and]
          rintro hb rfl
          exact hpa hb
        rw [hfilt, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    rw [hcard_eq, order_add, order_single, Nat.add_choose_eq]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [ih p.2]

/-- Gevrey convolution estimate: for `1 ≤ s`, `1 < η`, and any `ν : ℕ →₀ ℕ`,
`∑_{0 < μ ≤ ν} C(ν, μ) * (|μ|!)^s * (|ν - μ|!)^s * η^|ν - μ| ≤ (|ν|!)^s * (η^|ν| / (η - 1))`. -/
theorem gevrey_convolution {s η : ℝ} (hs : 1 ≤ s) (hη : 1 < η) (ν : ℕ →₀ ℕ) :
    ∑ μ ∈ (Finset.Iic ν).filter (· ≠ 0),
      (choose ν μ : ℝ) * ((order μ).factorial : ℝ) ^ s *
        ((order (ν - μ)).factorial : ℝ) ^ s * η ^ (order (ν - μ)) ≤
      ((order ν).factorial : ℝ) ^ s * (η ^ (order ν) / (η - 1)) := by
  set n := order ν
  have hmaps : ∀ μ ∈ (Finset.Iic ν).filter (· ≠ 0), order μ ∈ Finset.Icc 1 n := by
    intro μ hμ
    simp only [Finset.mem_filter, Finset.mem_Iic] at hμ
    exact Finset.mem_Icc.mpr ⟨order_pos_iff.mpr hμ.2, order_mono hμ.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ k ∈ Finset.Icc 1 n,
      ∑ μ ∈ ((Finset.Iic ν).filter (· ≠ 0)).filter (fun μ ↦ order μ = k),
        (choose ν μ : ℝ) * ((order μ).factorial : ℝ) ^ s *
          ((order (ν - μ)).factorial : ℝ) ^ s * η ^ (order (ν - μ)) =
      (n.choose k : ℝ) * (k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s * η ^ (n - k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfilt : ((Finset.Iic ν).filter (· ≠ 0)).filter (fun μ ↦ order μ = k) =
        (Finset.Iic ν).filter (fun μ ↦ order μ = k) := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_Iic, and_assoc]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      intro h0; rw [h0, order_zero] at h; omega
    rw [hfilt]
    have hrewrite :
        ∑ μ ∈ (Finset.Iic ν).filter (fun μ ↦ order μ = k),
          (choose ν μ : ℝ) * ((order μ).factorial : ℝ) ^ s *
            ((order (ν - μ)).factorial : ℝ) ^ s * η ^ (order (ν - μ)) =
        (∑ μ ∈ (Finset.Iic ν).filter (fun μ ↦ order μ = k), (choose ν μ : ℝ)) *
          ((k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s * η ^ (n - k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Iic] at hμ
      rw [order_sub hμ.1, hμ.2]
      ring
    rw [hrewrite, ← Nat.cast_sum, sum_choose_filter_order_eq ν k]
    ring
  rw [Finset.sum_congr rfl hfiber]
  have hstep :
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s * η ^ (n - k) ≤
      ∑ k ∈ Finset.Icc 1 n, (n.factorial : ℝ) ^ s * η ^ (n - k) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (choose_mul_factorial_rpow_le hs (Finset.mem_Icc.mp hk).2) (pow_nonneg (by linarith) _)
  have hgeom : ∑ k ∈ Finset.Icc 1 n, η ^ (n - k) ≤ η ^ n / (η - 1) := by
    have hbij : ∑ k ∈ Finset.Icc 1 n, η ^ (n - k) = ∑ j ∈ Finset.range n, η ^ j := by
      refine Finset.sum_nbij' (fun k ↦ n - k) (fun j ↦ n - j)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega)
        (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)
        (fun _ _ ↦ rfl)
    rw [hbij, geom_sum_eq (ne_of_gt hη)]
    rw [div_le_div_iff_of_pos_right (sub_pos.mpr hη)]
    linarith
  calc _ ≤ ∑ k ∈ Finset.Icc 1 n, (n.factorial : ℝ) ^ s * η ^ (n - k) := hstep
    _ = (n.factorial : ℝ) ^ s * ∑ k ∈ Finset.Icc 1 n, η ^ (n - k) := by rw [Finset.mul_sum]
    _ ≤ (n.factorial : ℝ) ^ s * (η ^ n / (η - 1)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)

/-! ### Finite and infinite multinomial identities -/

private lemma sum_Ico_eq_sum_range_add (β : ℕ → ℝ) (s m : ℕ) :
    ∑ j ∈ Finset.Ico s (s + m), β j = ∑ j ∈ Finset.range m, β (s + j) := by
  refine Finset.sum_nbij' (fun j ↦ j - s) (fun j ↦ s + j)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
    (fun j hj ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hj; omega))
    (fun j hj ↦ by have := Finset.mem_Ico.mp hj; omega)
    (fun j _ ↦ by omega)
    (fun j hj ↦ by have := Finset.mem_Ico.mp hj; congr 1; omega)

/-- Finite multinomial identity in multi-index form:
`∑_{ν : supp ν ⊆ S, |ν| = n} β^ν / ν! = (∑_{j ∈ S} β j)^n / n!`. -/
theorem sum_weightPow_div_factorial_finsuppAntidiag (S : Finset ℕ) (β : ℕ → ℝ) (n : ℕ) :
    ∑ ν ∈ Finset.finsuppAntidiag S n, weightPow β ν / (factorial ν : ℝ) =
      (∑ j ∈ S, β j) ^ n / (n.factorial : ℝ) := by
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfact_ne, Finset.sum_mul,
    Finset.sum_pow_eq_sum_piAntidiag_of_commute S β (fun _ _ _ _ _ ↦ Commute.all _ _) n]
  refine Finset.sum_nbij'
    (fun ν j ↦ ν j)
    (fun f ↦ Finsupp.onFinset S (fun j ↦ if j ∈ S then f j else 0) fun j hj ↦ by
      by_contra h; simp [h] at hj) ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    rw [Finset.mem_finsuppAntidiag] at hν
    rw [Finset.mem_piAntidiag]
    exact ⟨hν.1, fun j hj ↦ hν.2 (Finsupp.mem_support_iff.mpr hj)⟩
  · intro f hf
    rw [Finset.mem_piAntidiag] at hf
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simpa [Finsupp.onFinset_apply] using hf.1
    · rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hj
      by_contra h; simp [h] at hj
  · intro ν hν
    rw [Finset.mem_finsuppAntidiag] at hν
    ext j
    rw [Finsupp.onFinset_apply]
    split_ifs with hj
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun h ↦ hj (hν.2 h)).symm
  · intro f hf
    rw [Finset.mem_piAntidiag] at hf
    ext j
    rw [Finsupp.onFinset_apply]
    split_ifs with hj
    · rfl
    · by_contra hne; exact hj (hf.2 j (Ne.symm hne))
  · intro ν hν
    rw [Finset.mem_finsuppAntidiag] at hν
    have hord : order ν = n := (order_eq_sum_of_support_subset hν.2).trans hν.1
    have hmul : (factorial ν : ℝ) * (Nat.multinomial S ν : ℝ) = (n.factorial : ℝ) := by
      rw [← hord, ← Finsupp.multinomial_eq_of_support_subset hν.2]
      exact_mod_cast factorial_mul_multinomial ν
    have hfn : (factorial ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_ne_zero ν)
    rw [Finset.noncommProd_eq_prod, ← weightPow_eq_prod_of_support_subset β hν.2, ← hmul]
    field_simp [hfn]

private lemma sum_tail_filter_le {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j) (hsumm : Summable β)
    (s n : ℕ) (F : Finset (ℕ →₀ ℕ)) :
    ∑ ν ∈ F, (if order ν = n ∧ ∀ j < s, ν j = 0 then weightPow β ν / (factorial ν : ℝ) else 0) ≤
      (∑' j : ℕ, β (s + j)) ^ n / (n.factorial : ℝ) := by
  let M : ℕ := F.sup (fun ν ↦ ν.support.sup id + 1)
  have hFsub : F.filter (fun ν ↦ order ν = n ∧ ∀ j < s, ν j = 0) ⊆
      Finset.finsuppAntidiag (Finset.Ico s (s + M)) n := by
    intro ν hν
    simp only [Finset.mem_filter] at hν
    rw [Finset.mem_finsuppAntidiag]
    have hsupp : ν.support ⊆ Finset.Ico s (s + M) := by
      intro j hj
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        exact Finsupp.mem_support_iff.mp hj (hν.2.2 j hlt)
      · have hj1 : j ≤ ν.support.sup id := Finset.le_sup (f := id) hj
        have hj2 : ν.support.sup id + 1 ≤ M :=
          Finset.le_sup (f := fun ν ↦ ν.support.sup id + 1) hν.1
        omega
    exact ⟨(order_eq_sum_of_support_subset hsupp).symm.trans hν.2.1, hsupp⟩
  have hshift_summ : Summable fun j : ℕ ↦ β (s + j) := by
    simpa [add_comm] using (summable_nat_add_iff s).mpr hsumm
  rw [← Finset.sum_filter]
  calc ∑ ν ∈ F.filter (fun ν ↦ order ν = n ∧ ∀ j < s, ν j = 0),
        weightPow β ν / (factorial ν : ℝ)
      ≤ ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s (s + M)) n,
        weightPow β ν / (factorial ν : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hFsub fun ν _ _ ↦
          div_nonneg (weightPow_nonneg hβ ν) (by positivity)
    _ = (∑ j ∈ Finset.Ico s (s + M), β j) ^ n / (n.factorial : ℝ) :=
        sum_weightPow_div_factorial_finsuppAntidiag _ _ _
    _ = (∑ j ∈ Finset.range M, β (s + j)) ^ n / (n.factorial : ℝ) := by
        rw [sum_Ico_eq_sum_range_add]
    _ ≤ (∑' j : ℕ, β (s + j)) ^ n / (n.factorial : ℝ) := by
        have hle := hshift_summ.sum_le_tsum (Finset.range M) fun j _ ↦ hβ (s + j)
        gcongr
        exact Finset.sum_nonneg fun j _ ↦ hβ (s + j)

/-- Summability of `β^ν / ν!` over tail multi-indices `{ν | order ν = n ∧ ∀ j < s, ν j = 0}`. -/
theorem summable_weightPow_div_factorial_tail {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hsumm : Summable β) (s n : ℕ) :
    Summable fun ν : ℕ →₀ ℕ ↦
      if order ν = n ∧ ∀ j < s, ν j = 0 then weightPow β ν / (factorial ν : ℝ) else 0 := by
  refine summable_of_sum_le (c := (∑' j : ℕ, β (s + j)) ^ n / (n.factorial : ℝ)) ?_
    (sum_tail_filter_le hβ hsumm s n)
  intro ν
  dsimp only
  split_ifs
  · exact div_nonneg (weightPow_nonneg hβ ν) (by positivity)
  · exact le_rfl

/-- Tail-infinite multinomial identity for nonnegative summable weight sequences `β`:
`∑'_{ν : |ν| = n, ν_j = 0 (j < s)} β^ν / ν! = (∑'_{j ≥ 0} β(s + j))^n / n!`. -/
theorem tsum_weightPow_div_factorial_tail {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hsumm : Summable β) (s n : ℕ) :
    ∑' ν : ℕ →₀ ℕ,
      (if order ν = n ∧ ∀ j < s, ν j = 0 then weightPow β ν / (factorial ν : ℝ) else 0) =
      (∑' j : ℕ, β (s + j)) ^ n / (n.factorial : ℝ) := by
  have hS := summable_weightPow_div_factorial_tail hβ hsumm s n
  have hshift_summ : Summable fun j : ℕ ↦ β (s + j) := by
    simpa [add_comm] using (summable_nat_add_iff s).mpr hsumm
  apply le_antisymm
  · exact hS.tsum_le_of_sum_le (sum_tail_filter_le hβ hsumm s n)
  · have htend : Filter.Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, β (s + j)) ^ n /
        (n.factorial : ℝ)) Filter.atTop
        (nhds ((∑' j : ℕ, β (s + j)) ^ n / (n.factorial : ℝ))) :=
      (hshift_summ.hasSum.tendsto_sum_nat.pow n).div_const _
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun m ↦ ?_)
    rw [← sum_Ico_eq_sum_range_add, ← sum_weightPow_div_factorial_finsuppAntidiag]
    have hsum_eq :
        ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s (s + m)) n,
          weightPow β ν / (factorial ν : ℝ) =
        ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s (s + m)) n,
          (if order ν = n ∧ ∀ j < s, ν j = 0 then weightPow β ν / (factorial ν : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      rw [Finset.mem_finsuppAntidiag] at hν
      have hcond : order ν = n ∧ ∀ j < s, ν j = 0 := by
        refine ⟨(order_eq_sum_of_support_subset hν.2).trans hν.1, fun j hj ↦ ?_⟩
        by_contra hne
        have := Finset.mem_Ico.mp (hν.2 (Finsupp.mem_support_iff.mpr hne))
        omega
      rw [ite_eq_left hcond]
    rw [hsum_eq]
    exact hS.sum_le_tsum _ fun ν _ ↦ by
      split_ifs
      · exact div_nonneg (weightPow_nonneg hβ ν) (by positivity)
      · exact le_rfl

/-! ### Exponential tail bound for multi-indices without unit coordinates -/

/-- For `0 ≤ α ≤ 1`, convexity of `exp` gives `exp(α * T) - 1 ≤ α * (exp T - 1)`. -/
theorem exp_mul_sub_one_le {α T : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Real.exp (α * T) - 1 ≤ α * (Real.exp T - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ T) (sub_nonneg.mpr hα1) hα0
    (sub_add_cancel 1 α)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  linarith

/-- Exponential upper bound on multi-index sums over `S` with order in `[2, k]` and no coordinate
equal to `1`: `∑_{ℓ=2}^k ∑_{ν : supp ν ⊆ S, |ν|=ℓ, ∀ j ∈ S, ν j ≠ 1} β^ν / ν! ≤`
`exp(exp(B) * ∑_{j ∈ S} β_j^2) - 1`. -/
theorem sum_noOne_weightPow_div_factorial_le (k : ℕ) (S : Finset ℕ) {β : ℕ → ℝ} {B : ℝ}
    (hβ0 : ∀ j ∈ S, 0 ≤ β j) (hβB : ∀ j ∈ S, β j ≤ B) :
    ∑ ℓ ∈ Finset.Icc 2 k,
      ∑ ν ∈ (Finset.finsuppAntidiag S ℓ).filter (fun ν ↦ ∀ j ∈ S, ν j ≠ 1),
        weightPow β ν / (factorial ν : ℝ) ≤
      Real.exp (Real.exp B * ∑ j ∈ S, β j ^ 2) - 1 := by
  let A : Finset ℕ := insert 0 (Finset.Icc 2 k)
  let T : Finset (ℕ →₀ ℕ) := S.finsupp (fun _ ↦ A)
  have hprod :
      ∏ j ∈ S, (∑ r ∈ A, β j ^ r / (r.factorial : ℝ)) =
        ∑ ν ∈ T, weightPow β ν / (factorial ν : ℝ) := by
    have h1 : ∏ j ∈ S, (∑ r ∈ A, β j ^ r / (r.factorial : ℝ)) =
        ∑ f ∈ Fintype.piFinset (fun _ : S ↦ A), ∏ j : S,
          (β j.val ^ f j / ((f j).factorial : ℝ)) := by
      rw [← Finset.prod_attach S]
      exact Finset.prod_univ_sum (t := fun _ : S ↦ A)
        (f := fun (j : S) r ↦ β j.val ^ r / (r.factorial : ℝ))
    rw [h1]
    refine Finset.sum_nbij'
      (fun f ↦ Finsupp.onFinset S (fun j ↦ if hj : j ∈ S then f ⟨j, hj⟩ else 0) fun j hj ↦ by
        by_contra h; simp [h] at hj)
      (fun ν j ↦ ν j.val) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      rw [Finset.mem_finsupp_iff]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hj
        by_contra h; simp [h] at hj
      · rw [Finsupp.onFinset_apply, dite_eq_left hj]
        exact hf ⟨j, hj⟩
    · intro ν hν
      rw [Finset.mem_finsupp_iff] at hν
      rw [Fintype.mem_piFinset]
      exact fun j ↦ hν.2 j.val j.property
    · intro f _
      ext j
      simp [Finsupp.onFinset_apply, j.property]
    · intro ν hν
      rw [Finset.mem_finsupp_iff] at hν
      ext j
      rw [Finsupp.onFinset_apply]
      split_ifs with hj
      · rfl
      · exact (Finsupp.notMem_support_iff.mp fun h ↦ hj (hν.1 h)).symm
    · intro f _
      set ν := Finsupp.onFinset S (fun j ↦ if hj : j ∈ S then f ⟨j, hj⟩ else 0) fun j hj ↦ by
        by_contra h; simp [h] at hj
      have hsub : ν.support ⊆ S := by
        intro j hj
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hj
        by_contra h; simp [h] at hj
      rw [weightPow_eq_prod_of_support_subset β hsub, factorial_eq_prod_of_support_subset hsub,
        Nat.cast_prod, ← Finset.prod_div_distrib, ← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [ν, Finsupp.onFinset_apply, j.property]
  have hzero_mem : (0 : ℕ →₀ ℕ) ∈ T := by
    rw [Finset.mem_finsupp_iff]
    exact ⟨by simp, fun _ _ ↦ Finset.mem_insert_self 0 _⟩
  let U : Finset (ℕ →₀ ℕ) :=
    (Finset.Icc 2 k).biUnion fun ℓ ↦
      (Finset.finsuppAntidiag S ℓ).filter (fun ν ↦ ∀ j ∈ S, ν j ≠ 1)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 k : Set ℕ)
      (fun ℓ ↦ (Finset.finsuppAntidiag S ℓ).filter (fun ν ↦ ∀ j ∈ S, ν j ≠ 1)) := by
    intro ℓ₁ _ ℓ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ν h1 h2
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag] at h1 h2
    exact hne (h1.1.1.symm.trans h2.1.1)
  have hU_sub : U ⊆ T.erase 0 := by
    intro ν hν
    simp only [U, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_finsuppAntidiag] at hν
    rcases hν with ⟨ℓ, ⟨hℓ2, hℓk⟩, ⟨hord, hsupp⟩, hno1⟩
    rw [Finset.mem_erase]
    refine ⟨fun h0 ↦ by subst h0; simp at hord; omega, ?_⟩
    rw [Finset.mem_finsupp_iff]
    refine ⟨hsupp, fun j hj ↦ ?_⟩
    by_cases hj0 : ν j = 0
    · rw [hj0]; exact Finset.mem_insert_self 0 _
    · refine Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
      · have := hno1 j hj; omega
      · have hle : ν j ≤ order ν := apply_le_order ν j
        have : order ν = ℓ := (order_eq_sum_of_support_subset hsupp).trans hord
        omega
  have hsum_le_T :
      ∑ ℓ ∈ Finset.Icc 2 k,
        ∑ ν ∈ (Finset.finsuppAntidiag S ℓ).filter (fun ν ↦ ∀ j ∈ S, ν j ≠ 1),
          weightPow β ν / (factorial ν : ℝ) ≤
        (∏ j ∈ S, (∑ r ∈ A, β j ^ r / (r.factorial : ℝ))) - 1 := by
    rw [← Finset.sum_biUnion hdisj, hprod]
    have hT0 : ∑ ν ∈ T.erase 0, weightPow β ν / (factorial ν : ℝ) =
        (∑ ν ∈ T, weightPow β ν / (factorial ν : ℝ)) - 1 := by
      have := Finset.add_sum_erase T (fun ν ↦ weightPow β ν / (factorial ν : ℝ)) hzero_mem
      simp only [weightPow_zero, factorial_zero, Nat.cast_one, div_one] at this
      linarith
    rw [← hT0]
    refine Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun ν hν _ ↦ ?_
    have hsupp : ν.support ⊆ S := (Finset.mem_finsupp_iff.mp (Finset.mem_erase.mp hν).2).1
    refine div_nonneg ?_ (by positivity)
    rw [weightPow_eq_prod_of_support_subset β hsupp]
    exact Finset.prod_nonneg fun j hj ↦ pow_nonneg (hβ0 j hj) _
  have hfactor : ∀ j ∈ S,
      ∑ r ∈ A, β j ^ r / (r.factorial : ℝ) ≤ Real.exp (Real.exp B * β j ^ 2) := by
    intro j hj
    have h0not : (0 : ℕ) ∉ Finset.Icc 2 k := by simp
    rw [Finset.sum_insert h0not, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have htail : ∑ r ∈ Finset.Icc 2 k, β j ^ r / (r.factorial : ℝ) ≤ Real.exp B * β j ^ 2 := by
      by_cases hk2 : k < 2
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        positivity
      · have hB0 : 0 ≤ B := (hβ0 j hj).trans (hβB j hj)
        have hbij : ∑ r ∈ Finset.Icc 2 k, β j ^ r / (r.factorial : ℝ) =
            ∑ m ∈ Finset.range (k - 1), β j ^ (m + 2) / ((m + 2).factorial : ℝ) := by
          refine Finset.sum_nbij' (fun r ↦ r - 2) (fun m ↦ m + 2)
            (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
            (fun m hm ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega))
            (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega)
            (fun m _ ↦ by omega)
            (fun r hr ↦ by
              have h2 : r - 2 + 2 = r := by have := Finset.mem_Icc.mp hr; omega
              rw [h2])
        rw [hbij]
        have hterm : ∑ m ∈ Finset.range (k - 1), β j ^ (m + 2) / ((m + 2).factorial : ℝ) ≤
            (∑ m ∈ Finset.range (k - 1), B ^ m / (m.factorial : ℝ)) * β j ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [pow_add, mul_div_right_comm]
          have hmf : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          have h2 : β j ^ m / ((m + 2).factorial : ℝ) ≤ B ^ m / (m.factorial : ℝ) := by
            calc β j ^ m / ((m + 2).factorial : ℝ)
                ≤ B ^ m / ((m + 2).factorial : ℝ) :=
                  div_le_div_of_nonneg_right (pow_le_pow_left₀ (hβ0 j hj) (hβB j hj) m)
                    (by positivity)
              _ ≤ B ^ m / (m.factorial : ℝ) :=
                  div_le_div_of_nonneg_left (pow_nonneg hB0 m) (by positivity) hmf
          exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        exact hterm.trans (mul_le_mul_of_nonneg_right
          (Real.sum_le_exp_of_nonneg hB0 (k - 1)) (sq_nonneg _))
    calc 1 + ∑ r ∈ Finset.Icc 2 k, β j ^ r / (r.factorial : ℝ)
        ≤ 1 + Real.exp B * β j ^ 2 := by linarith
      _ ≤ Real.exp (Real.exp B * β j ^ 2) := by
          linarith [Real.add_one_le_exp (Real.exp B * β j ^ 2)]
  have hprod_le :
      ∏ j ∈ S, (∑ r ∈ A, β j ^ r / (r.factorial : ℝ)) ≤
        Real.exp (Real.exp B * ∑ j ∈ S, β j ^ 2) := by
    calc ∏ j ∈ S, (∑ r ∈ A, β j ^ r / (r.factorial : ℝ))
        ≤ ∏ j ∈ S, Real.exp (Real.exp B * β j ^ 2) :=
          Finset.prod_le_prod₀
            (fun j hj ↦ Finset.sum_nonneg fun r _ ↦
              div_nonneg (pow_nonneg (hβ0 j hj) r) (by positivity))
            hfactor
      _ = Real.exp (∑ j ∈ S, Real.exp B * β j ^ 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (Real.exp B * ∑ j ∈ S, β j ^ 2) := by rw [← Finset.mul_sum]
  linarith

/-! ### Stechkin's inequality -/

/-- If `0 < p < q` and `β : ℕ → ℝ` is nonnegative and non-increasing with `∑ β_j^p < ∞`,
then `∑ β_j^q < ∞`. -/
theorem summable_rpow_of_antitone {p q : ℝ} (hp : 0 < p) (hpq : p < q) {β : ℕ → ℝ}
    (hanti : Antitone β) (hβ0 : ∀ j, 0 ≤ β j) (hsumm : Summable fun j ↦ β j ^ p) :
    Summable fun j ↦ β j ^ q := by
  refine Summable.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (hβ0 j) q) (fun j ↦ ?_)
    (hsumm.mul_left (β 0 ^ (q - p)))
  have hq : q = (q - p) + p := by ring
  conv_lhs => rw [hq]
  rw [Real.rpow_add' (hβ0 j) (by linarith)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (hβ0 j) (hanti (Nat.zero_le j)) (by linarith))
    (Real.rpow_nonneg (hβ0 j) p)

/-- **Stechkin's inequality**: for `0 < p < q`, a nonnegative non-increasing sequence `β : ℕ → ℝ`
with `Summable (fun j ↦ β j ^ p)`, and `s ≥ 1`,
`∑'_{j ≥ 0} β(s + j)^q ≤ (∑' j, β j ^ p)^(q / p) * s^(-(q / p) + 1)`. -/
theorem stechkin_inequality {p q : ℝ} (hp : 0 < p) (hpq : p < q) {β : ℕ → ℝ}
    (hanti : Antitone β) (hβ0 : ∀ j, 0 ≤ β j) (hsumm : Summable fun j ↦ β j ^ p)
    {s : ℕ} (hs : 1 ≤ s) :
    ∑' j : ℕ, β (s + j) ^ q ≤
      (∑' j : ℕ, β j ^ p) ^ (q / p) * (s : ℝ) ^ (-(q / p) + 1) := by
  set S : ℝ := ∑' j : ℕ, β j ^ p
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun j ↦ Real.rpow_nonneg (hβ0 j) p
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have htail_p_summ : Summable fun j : ℕ ↦ β (s + j) ^ p := by
    simpa [add_comm] using (summable_nat_add_iff s).mpr hsumm
  have htail_q_summ : Summable fun j : ℕ ↦ β (s + j) ^ q := by
    simpa [add_comm] using
      (summable_nat_add_iff s).mpr (summable_rpow_of_antitone hp hpq hanti hβ0 hsumm)
  have hstep1 : ∑' j : ℕ, β (s + j) ^ q ≤ β s ^ (q - p) * ∑' j : ℕ, β (s + j) ^ p := by
    rw [← tsum_mul_left]
    refine htail_q_summ.tsum_le_tsum (fun j ↦ ?_) (htail_p_summ.mul_left _)
    have hq : q = (q - p) + p := by ring
    conv_lhs => rw [hq]
    rw [Real.rpow_add' (hβ0 (s + j)) (by linarith)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hβ0 (s + j)) (hanti (Nat.le_add_right s j)) (by linarith))
      (Real.rpow_nonneg (hβ0 (s + j)) p)
  have htail_le_S : ∑' j : ℕ, β (s + j) ^ p ≤ S := by
    have hsplit : ∑ i ∈ Finset.range s, β i ^ p + ∑' j : ℕ, β (s + j) ^ p = S := by
      simpa [add_comm] using hsumm.sum_add_tsum_nat_add s
    have hhead : 0 ≤ ∑ j ∈ Finset.range s, β j ^ p :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hβ0 j) p
    linarith
  have hβs_p : (s : ℝ) * β s ^ p ≤ S := by
    calc (s : ℝ) * β s ^ p
        = ∑ _j ∈ Finset.range s, β s ^ p := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range s, β j ^ p :=
          Finset.sum_le_sum fun j hj ↦
            Real.rpow_le_rpow (hβ0 s) (hanti (Finset.mem_range.mp hj).le) hp.le
      _ ≤ S := hsumm.sum_le_tsum _ fun j _ ↦ Real.rpow_nonneg (hβ0 j) p
  have hβs_qp : β s ^ (q - p) ≤ (S / (s : ℝ)) ^ ((q - p) / p) := by
    have hle : β s ^ p ≤ S / (s : ℝ) := (le_div_iff₀' hs_pos).mpr hβs_p
    have hexp : (β s ^ p) ^ ((q - p) / p) = β s ^ (q - p) := by
      rw [← Real.rpow_mul (hβ0 s)]
      congr 1; field_simp [hp.ne']
    rw [← hexp]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (hβ0 s) p) hle (div_nonneg (by linarith) hp.le)
  have hdiv_rpow : (S / (s : ℝ)) ^ ((q - p) / p) =
      S ^ (q / p - 1) * (s : ℝ) ^ (-(q / p) + 1) := by
    rw [Real.div_rpow hS_nonneg hs_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le]
    congr 1
    · congr 1; field_simp [hp.ne']
    · congr 1; field_simp [hp.ne']; ring
  by_cases hS0 : S = 0
  · have htail0 : ∑' j : ℕ, β (s + j) ^ p = 0 :=
      le_antisymm (htail_le_S.trans hS0.le) (tsum_nonneg fun j ↦ Real.rpow_nonneg (hβ0 _) p)
    calc ∑' j : ℕ, β (s + j) ^ q
        ≤ β s ^ (q - p) * ∑' j : ℕ, β (s + j) ^ p := hstep1
      _ = 0 := by rw [htail0, mul_zero]
      _ ≤ S ^ (q / p) * (s : ℝ) ^ (-(q / p) + 1) := by positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    calc ∑' j : ℕ, β (s + j) ^ q
        ≤ β s ^ (q - p) * ∑' j : ℕ, β (s + j) ^ p := hstep1
      _ ≤ (S / (s : ℝ)) ^ ((q - p) / p) * S :=
          mul_le_mul hβs_qp htail_le_S
            (tsum_nonneg fun j ↦ Real.rpow_nonneg (hβ0 _) p)
            (Real.rpow_nonneg (div_nonneg hS_nonneg hs_pos.le) _)
      _ = S ^ (q / p - 1) * S * (s : ℝ) ^ (-(q / p) + 1) := by rw [hdiv_rpow]; ring
      _ = S ^ (q / p) * (s : ℝ) ^ (-(q / p) + 1) := by
          congr 1
          calc S ^ (q / p - 1) * S = S ^ (q / p - 1) * S ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = S ^ (q / p - 1 + 1) := (Real.rpow_add hS_pos _ _).symm
            _ = S ^ (q / p) := by ring_nf


/-! ### Non-vacuity witnesses -/

/-- Concrete nontrivial witness evaluating `order`, `factorial`, `choose`, and `weightPow` on
`ν = 2 e₀ + 3 e₁` and `μ = e₀ + e₁`. -/
private theorem multiIndex_nontrivial_witness :
    let ν : ℕ →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 3
    let μ : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    order ν = 5 ∧ factorial ν = 12 ∧ choose ν μ = 6 ∧ choose μ ν = 0 ∧
      weightPow (fun j ↦ (j + 2 : ℝ)) ν = 108 := by
  have hdisj : Disjoint (Finsupp.single (0 : ℕ) 2).support (Finsupp.single (1 : ℕ) 3).support := by
    simp
  have hdisj1 : Disjoint (Finsupp.single (0 : ℕ) 2).support (Finsupp.single (1 : ℕ) 1).support := by
    simp
  have hdisj2 : Disjoint (Finsupp.single (0 : ℕ) 1).support (Finsupp.single (1 : ℕ) 3).support := by
    simp
  have hdisj3 : Disjoint (Finsupp.single (0 : ℕ) 1).support (Finsupp.single (1 : ℕ) 1).support := by
    simp
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [factorial_add_of_disjoint hdisj, factorial_single, factorial_single]
    norm_num
  · rw [choose_add_of_disjoint hdisj hdisj1 hdisj2 hdisj3, choose_single_single,
      choose_single_single]
    norm_num
  · refine choose_eq_zero_of_not_le fun hle ↦ ?_
    have := hle 0
    simp at this
  · rw [weightPow_add, weightPow_single, weightPow_single]
    norm_num

end PaperLib.Gevrey
