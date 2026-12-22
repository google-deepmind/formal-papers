/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic Cost-Bound Calculus and Linearithmic Bounds

This module defines Guéneau–Charguéraud–Pottier asymptotic cost bounds
(`PaperLib.Complexity.CostIsBigO`) and develops compositional algebra and logarithmic comparison
lemmas, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a preorder `ι`, a filter `l : Filter ι`, a growth rate `g : ι → ℝ`, a size measure
`size : α → ι`, and an integer operation count `cost : α → ℕ`,
`PaperLib.Complexity.CostIsBigO l g size cost` asserts the existence of a single monotone
nonnegative bounding function `f : ι → ℝ` satisfying `f =O[l] g` and
`∀ x, (cost x : ℝ) ≤ f (size x)`. We establish basic export/monotonicity lemmas and closure of
`CostIsBigO` under constants, sequential addition, constant multiples, and products, together with
ceiling-logarithm inequalities linking `n * Nat.clog 2 n` to `n * Real.log n` and quadratic
domination `n * Real.log n =O[atTop] n ^ 2`.

## Main definitions

* `PaperLib.Complexity.CostIsBigO`: an operation count bounded by a single monotone, nonnegative
  function `f =O[l] g` of the input size.

## Main results

* `PaperLib.Complexity.CostIsBigO.of_le_nat`, `PaperLib.Complexity.CostIsBigO.mono`,
  `PaperLib.Complexity.CostIsBigO.trans_isBigO`, `PaperLib.Complexity.CostIsBigO.of_le_add_mul`:
  basic constructors and weakening lemmas for `CostIsBigO`.
* `PaperLib.Complexity.costIsBigO_const`: bounded constant operation counts satisfy
  `PaperLib.Complexity.CostIsBigO l (fun _ ↦ 1) size cost`.
* `PaperLib.Complexity.costIsBigO_add`, `PaperLib.Complexity.costIsBigO_add_of_isBigO`: sequential
  composition of asymptotic cost bounds.
* `PaperLib.Complexity.costIsBigO_const_mul`, `PaperLib.Complexity.costIsBigO_mul`: constant-factor
  and multiplicative loop composition of asymptotic cost bounds.
* `PaperLib.Complexity.clog_two_le_self`: `Nat.clog 2 n ≤ n` for every natural number `n`.
* `PaperLib.Complexity.cast_clog_two_le_mul_log`:
  `(Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log n` for all `n ≥ 2`.
* `PaperLib.Complexity.isBigO_mul_clog_mul_log`: `n * Nat.clog 2 n =O[atTop] n * Real.log n`.
* `PaperLib.Complexity.costIsBigO_of_le_linear_add_mul_clog`: any operation count bounded by
  `a + b * size x + c * (size x * Nat.clog 2 (size x))` satisfies `O(n * Real.log n)` in
  `PaperLib.Complexity.CostIsBigO`.
* `PaperLib.Complexity.isBigO_mul_log_sq`: `n * Real.log n =O[atTop] n ^ 2`.

## References

* A. Guéneau, A. Charguéraud, and F. Pottier, *A Fistful of Dollars: Formalizing Asymptotic
  Complexity Claims via Deductive Program Verification*, Programming Languages and Systems
  (ESOP 2018), Lecture Notes in Computer Science **10801**, Springer, pp. 533–560 (2018),
  doi:10.1007/978-3-319-89884-1_19.
* T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*, 4th ed.,
  MIT Press, Cambridge, MA (2022), Chapter 3, ISBN 978-0-262-04630-5.
* Aadesh Salecha, *Time Complexity Analysis of an Evolutionary Algorithm for approximating Nash
  Equilibriums*, arXiv:2110.13563 (2021) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter

namespace PaperLib.Complexity

section Definition

variable {α ι : Type*} [Preorder ι]

/-- The cost of every input `a` is at most `f (size a)` for one monotone, nonnegative cost
function `f` with `f =O[l] g`. -/
@[expose] def CostIsBigO (l : Filter ι) (g : ι → ℝ) (size : α → ι) (cost : α → ℕ) : Prop :=
  ∃ f : ι → ℝ, Monotone f ∧ 0 ≤ f ∧ f =O[l] g ∧ ∀ a, (cost a : ℝ) ≤ f (size a)

namespace CostIsBigO

variable {l : Filter ι} {g : ι → ℝ} {size : α → ι} {cost : α → ℕ}

/-- An exact monotone natural-number bound that is `O(g)` gives an asymptotic cost bound. -/
theorem of_le_nat {F : ι → ℕ} (hF : Monotone F) (hO : (fun n ↦ (F n : ℝ)) =O[l] g)
    (h : ∀ a, cost a ≤ F (size a)) : CostIsBigO l g size cost :=
  ⟨fun n ↦ F n, fun _ _ hab ↦ Nat.cast_le.mpr (hF hab), fun _ ↦ Nat.cast_nonneg _, hO,
    fun a ↦ Nat.cast_le.mpr (h a)⟩

/-- A cost below a bounded cost has the same bound. -/
theorem mono {cost' : α → ℕ} (h : CostIsBigO l g size cost) (hle : ∀ a, cost' a ≤ cost a) :
    CostIsBigO l g size cost' := by
  obtain ⟨f, hf, hf0, hO, hb⟩ := h
  exact ⟨f, hf, hf0, hO, fun a ↦ (Nat.cast_le.mpr (hle a)).trans (hb a)⟩

/-- A cost that is `O(g)` is `O(g')` whenever `g =O[l] g'`. -/
theorem trans_isBigO {g' : ι → ℝ} (h : CostIsBigO l g size cost) (hg : g =O[l] g') :
    CostIsBigO l g' size cost := by
  obtain ⟨f, hf, hf0, hO, hb⟩ := h
  exact ⟨f, hf, hf0, hO.trans hg, hb⟩

/-- A cost at most `a + b * size` is `O(size)` along `atTop`. -/
theorem of_le_add_mul {size : α → ℕ} (a b : ℕ) (h : ∀ x, cost x ≤ a + b * size x) :
    CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ)) size cost := by
  refine of_le_nat (F := fun n ↦ a + b * n)
    (fun _ _ hmn ↦ Nat.add_le_add_left (Nat.mul_le_mul_left b hmn) a) ?_ h
  refine IsBigO.of_bound ((a : ℝ) + b) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : (a : ℝ) ≤ (a : ℝ) * (n : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg a) hn'
  push_cast
  linarith

end CostIsBigO

end Definition

section Combinators

variable {α ι : Type*} [Preorder ι] {l : Filter ι} {size : α → ι}

/-- A cost uniformly bounded by a constant `c : ℕ` is `O(1)` along any filter `l`. -/
theorem costIsBigO_const {cost : α → ℕ} (c : ℕ) (hc : ∀ x, cost x ≤ c) :
    CostIsBigO l (fun _ ↦ (1 : ℝ)) size cost := by
  refine CostIsBigO.of_le_nat (F := fun _ ↦ c) monotone_const ?_ hc
  refine IsBigO.of_bound (c : ℝ) (Eventually.of_forall fun _ ↦ ?_)
  simp

/-- Sequential sum of two costs sharing the same asymptotic bound `g`. -/
theorem costIsBigO_add {g : ι → ℝ} {cost₁ cost₂ : α → ℕ}
    (h₁ : CostIsBigO l g size cost₁) (h₂ : CostIsBigO l g size cost₂) :
    CostIsBigO l g size (fun x ↦ cost₁ x + cost₂ x) := by
  obtain ⟨f₁, hf₁_mono, hf₁_nn, hf₁_O, hb₁⟩ := h₁
  obtain ⟨f₂, hf₂_mono, hf₂_nn, hf₂_O, hb₂⟩ := h₂
  refine ⟨fun i ↦ f₁ i + f₂ i, hf₁_mono.add hf₂_mono, add_nonneg hf₁_nn hf₂_nn, hf₁_O.add hf₂_O,
    fun x ↦ ?_⟩
  push_cast
  exact add_le_add (hb₁ x) (hb₂ x)

/-- Sequential sum of two costs whose respective bounds `g₁, g₂` are each `O(g)`. -/
theorem costIsBigO_add_of_isBigO {g₁ g₂ g : ι → ℝ} {cost₁ cost₂ : α → ℕ}
    (h₁ : CostIsBigO l g₁ size cost₁) (h₂ : CostIsBigO l g₂ size cost₂)
    (hg₁ : g₁ =O[l] g) (hg₂ : g₂ =O[l] g) :
    CostIsBigO l g size (fun x ↦ cost₁ x + cost₂ x) :=
  costIsBigO_add (h₁.trans_isBigO hg₁) (h₂.trans_isBigO hg₂)

/-- Scaling an operation count by a constant `c : ℕ` preserves `CostIsBigO`. -/
theorem costIsBigO_const_mul {g : ι → ℝ} {cost : α → ℕ} (c : ℕ)
    (h : CostIsBigO l g size cost) :
    CostIsBigO l g size (fun x ↦ c * cost x) := by
  obtain ⟨f, hf_mono, hf_nn, hf_O, hb⟩ := h
  refine ⟨fun i ↦ (c : ℝ) * f i, hf_mono.const_mul (Nat.cast_nonneg c),
    fun i ↦ mul_nonneg (Nat.cast_nonneg c) (hf_nn i), hf_O.const_mul_left (c : ℝ), fun x ↦ ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_left (hb x) (Nat.cast_nonneg c)

/-- Product of two `CostIsBigO` bounds yields a `CostIsBigO` bound for the pointwise product
`fun i ↦ g₁ i * g₂ i`. -/
theorem costIsBigO_mul {g₁ g₂ : ι → ℝ} {cost₁ cost₂ : α → ℕ}
    (h₁ : CostIsBigO l g₁ size cost₁) (h₂ : CostIsBigO l g₂ size cost₂) :
    CostIsBigO l (fun i ↦ g₁ i * g₂ i) size (fun x ↦ cost₁ x * cost₂ x) := by
  obtain ⟨f₁, hf₁_mono, hf₁_nn, hf₁_O, hb₁⟩ := h₁
  obtain ⟨f₂, hf₂_mono, hf₂_nn, hf₂_O, hb₂⟩ := h₂
  refine ⟨fun i ↦ f₁ i * f₂ i, hf₁_mono.mul hf₂_mono hf₁_nn hf₂_nn,
    fun i ↦ mul_nonneg (hf₁_nn i) (hf₂_nn i), hf₁_O.mul hf₂_O, fun x ↦ ?_⟩
  push_cast
  exact mul_le_mul (hb₁ x) (hb₂ x) (Nat.cast_nonneg _) (hf₁_nn (size x))

end Combinators

section Logarithmic

/-- The binary ceiling logarithm satisfies `Nat.clog 2 n ≤ n` for every `n : ℕ`. -/
theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact Nat.lt_two_pow_self.le

/-- For `n ≥ 2`, `(Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log n`. -/
theorem cast_clog_two_le_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log n := by
  set k := Nat.clog 2 n
  have hk_pos : 1 ≤ k := by
    have h2 : Nat.clog 2 2 = 1 := by decide
    rw [← h2]
    exact Nat.clog_mono_right 2 hn
  have hpow_lt : 2 ^ (k - 1) < n := by
    by_contra hge
    push Not at hge
    have hk_le : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
    omega
  have hpow_real : ((2 : ℝ) ^ (k - 1)) ≤ (n : ℝ) := by
    exact_mod_cast hpow_lt.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_pow : ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow_real
  have hlog_two_le : Real.log 2 ≤ Real.log n :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn)
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hk_pos
  have hmul : (k : ℝ) * Real.log 2 ≤ 2 * Real.log n := by
    calc
      (k : ℝ) * Real.log 2 = (((k - 1 : ℕ) : ℝ) + 1) * Real.log 2 := by rw [hk_cast]
      _ = ((k - 1 : ℕ) : ℝ) * Real.log 2 + Real.log 2 := by ring
      _ ≤ Real.log n + Real.log n := add_le_add hlog_pow hlog_two_le
      _ = 2 * Real.log n := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
  exact hmul

/-- `n * Nat.clog 2 n` is `O(n * Real.log n)` as `n → ∞`. -/
theorem isBigO_mul_clog_mul_log :
    (fun n : ℕ ↦ (n : ℝ) * (Nat.clog 2 n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  refine IsBigO.of_bound (2 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast ( by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hclog := cast_clog_two_le_mul_log hn
  calc
    (n : ℝ) * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) * ((2 / Real.log 2) * Real.log n) :=
      mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg n)
    _ = 2 / Real.log 2 * ((n : ℝ) * Real.log n) := by ring

/-- Any operation count bounded by `a + b * size x + c * (size x * Nat.clog 2 (size x))` satisfies
`PaperLib.Complexity.CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n) size cost`. -/
theorem costIsBigO_of_le_linear_add_mul_clog {α : Type*} {size : α → ℕ} {cost : α → ℕ}
    (a b c : ℕ)
    (h : ∀ x, cost x ≤ a + b * size x + c * (size x * Nat.clog 2 (size x))) :
    CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n) size cost := by
  refine CostIsBigO.of_le_nat
    (F := fun n ↦ a + b * n + c * (n * Nat.clog 2 n))
    (fun m n hmn ↦ Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left b hmn) a)
      (Nat.mul_le_mul_left c (Nat.mul_le_mul hmn (Nat.clog_mono_right 2 hmn)))) ?_ h
  refine IsBigO.of_bound (((a : ℝ) + b + 2 * c) / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn)
  have hlogn_nn : 0 ≤ Real.log n := le_trans hlog2_pos.le hlog_ge
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * ((n : ℝ) * Real.log n) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos, one_mul]
    calc
      Real.log 2 ≤ 1 * Real.log n := by linarith
      _ ≤ (n : ℝ) * Real.log n := mul_le_mul_of_nonneg_right hn_ge1 hlogn_nn
  have hn_le : (n : ℝ) ≤ (1 / Real.log 2) * ((n : ℝ) * Real.log n) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos]
    exact mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg n)
  have hclog_le : (n : ℝ) * (Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * ((n : ℝ) * Real.log n) := by
    calc
      (n : ℝ) * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) * ((2 / Real.log 2) * Real.log n) :=
        mul_le_mul_of_nonneg_left (cast_clog_two_le_mul_log hn) (Nat.cast_nonneg n)
      _ = (2 / Real.log 2) * ((n : ℝ) * Real.log n) := by ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  push_cast
  have ha := mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg a)
  have hb := mul_le_mul_of_nonneg_left hn_le (Nat.cast_nonneg b)
  have hc := mul_le_mul_of_nonneg_left hclog_le (Nat.cast_nonneg c)
  linarith [show (a : ℝ) * (1 / Real.log 2 * ((n : ℝ) * Real.log n)) +
      (b : ℝ) * (1 / Real.log 2 * ((n : ℝ) * Real.log n)) +
      (c : ℝ) * (2 / Real.log 2 * ((n : ℝ) * Real.log n)) =
      ((a : ℝ) + b + 2 * c) / Real.log 2 * ((n : ℝ) * Real.log n) by ring]

/-- Linearithmic growth `n * Real.log n` is dominated by quadratic growth `n ^ 2` as `n → ∞`. -/
theorem isBigO_mul_log_sq :
    (fun n : ℕ ↦ (n : ℝ) * Real.log n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hlog_le : Real.log n ≤ (n : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos hn_pos
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul, sq]
  exact mul_le_mul_of_nonneg_left hlog_le hn_pos.le

end Logarithmic

end PaperLib.Complexity
