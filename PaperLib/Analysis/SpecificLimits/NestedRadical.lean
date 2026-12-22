module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity

/-!
# Affine Nested Power Radicals and Fixed-Point Convergence Criteria

This module develops a reusable analytic framework for finite and infinite nested radicals of the
form
`(a₀ + b₀ * (a₁ + b₁ * (⋯ (a_{N-1} + b_{N-1} * t) ^ α ⋯)) ^ α) ^ α`
on `ℝ` for exponents `0 < α < 1`, together with the square-root specialization using `Real.sqrt`.
Given a positive trajectory `x : ℕ → ℝ` solving the one-step functional relation
`x k = (a k + b k * x (k + 1)) ^ α`, formal substitution gives exact finite identities
`nestedRadical α a b N (x N) = x 0` at every depth `N`, whereas analytic convergence of the
truncated approximants `nestedRadical α a b N 0` (or `nestedRadical α a b N (t N)` for `0 ≤ t N ≤
x N`) requires asymptotic control of `(a N ^ α / x N) ^ (α ^ N) → 1`.

## Main declarations

* `Real.nestedRadical`: depth-`N` nested `α`-power radical on sequences `a, b : ℕ → ℝ` with
  terminal value `t : ℝ`.
* `Real.nestedSqrt`: depth-`N` nested square-root radical built from `Real.sqrt`.
* `Real.nestedRadical_shift`, `Real.nestedSqrt_shift`: inner-step unfolding identities appending a
  single radical layer at depth `N`.
* `Real.nestedRadical_nonneg`, `Real.nestedRadical_mono_tail`, `Real.nestedRadical_mono_depth`:
  positivity and monotonicity properties for nonnegative coefficients.
* `Real.nestedRadical_le_of_fixedPoint`, `Real.nestedSqrt_le_of_fixedPoint`: exactness at `t = x N`
  and upper bound `≤ x 0` for `0 ≤ t ≤ x N`.
* `Real.rpow_pow_le_nestedRadical_div`: normalized ratio lower bound
  `(t / x N) ^ (α ^ N) ≤ nestedRadical α a b N t / x 0`.
* `Real.tendsto_nestedRadical_of_fixedPoint`, `Real.tendsto_nestedRadical_zero_of_fixedPoint`,
  `Real.tendsto_nestedSqrt_of_fixedPoint`, `Real.tendsto_nestedSqrt_zero_of_fixedPoint`:
  convergence of truncated nested radicals to `x 0` when `(a N ^ α / x N) ^ (α ^ N) → 1`.
* `Real.exists_nestedSqrt_lt_fixedPoint`: Vijayaraghavan-type superexponential sharpness witness
  with `a k > 0`, `b k > 0`, `x k > 0`, and `x k = √(a k + b k * x (k + 1))` whose zero-terminated
  approximants converge to a finite limit `≤ (2 / 3) * x 0 < x 0`.

## References

* Aung Phone Maw, *Revisiting an infinitely nested radical*, arXiv:2602.07122 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

namespace Real

/-! ### Finite nested power radicals -/

/-- The depth-`N` nested `α`-power radical with coefficient sequences `a, b : ℕ → ℝ` and terminal
value `t : ℝ`, defined recursively by `nestedRadical α a b 0 t = t` and
`nestedRadical α a b (N + 1) t = (a 0 + b 0 * nestedRadical α (fun k ↦ a (k + 1))
(fun k ↦ b (k + 1)) N t) ^ α`. -/
noncomputable def nestedRadical (α : ℝ) (a b : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | N + 1, t =>
      (a 0 + b 0 * nestedRadical α (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) N t) ^ α

theorem nestedRadical_def (α : ℝ) (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    nestedRadical α a b N t =
      match N with
      | 0 => t
      | m + 1 =>
          (a 0 + b 0 * nestedRadical α (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m t) ^ α := by
  cases N <;> rfl

@[simp]
theorem nestedRadical_zero (α : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    nestedRadical α a b 0 t = t := by
  rfl

@[simp]
theorem nestedRadical_succ (α : ℝ) (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    nestedRadical α a b (N + 1) t =
      (a 0 + b 0 * nestedRadical α (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) N t) ^ α := by
  rfl

/-- Appending one innermost radical layer at depth `N` folds `(a N + b N * t) ^ α` into the
terminal slot of the depth-`N` nested radical. -/
theorem nestedRadical_shift (α : ℝ) (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    nestedRadical α a b (N + 1) t =
      nestedRadical α a b N ((a N + b N * t) ^ α) := by
  induction N generalizing a b with
  | zero => simp
  | succ N ih =>
    rw [nestedRadical_succ (α := α) (a := a) (b := b) (N := N + 1),
      ih (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)), nestedRadical_succ]

/-- For nonnegative coefficients `a, b` and terminal value `t ≥ 0`, `nestedRadical α a b N t` is
nonnegative. -/
theorem nestedRadical_nonneg {α : ℝ} {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ nestedRadical α a b N t := by
  induction N generalizing a b with
  | zero => exact ht
  | succ N ih =>
    rw [nestedRadical_succ]
    have hinner : 0 ≤ nestedRadical α (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) N t :=
      ih (fun k ↦ ha (k + 1)) (fun k ↦ hb (k + 1))
    exact rpow_nonneg (add_nonneg (ha 0) (mul_nonneg (hb 0) hinner)) α

/-- For `α ≥ 0` and nonnegative coefficients `a, b`, `nestedRadical α a b N` is monotone in its
nonnegative terminal argument. -/
theorem nestedRadical_mono_tail {α : ℝ} (hα : 0 ≤ α) {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (N : ℕ) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    nestedRadical α a b N t₁ ≤ nestedRadical α a b N t₂ := by
  induction N generalizing a b with
  | zero => exact hle
  | succ N ih =>
    rw [nestedRadical_succ, nestedRadical_succ]
    have h1 : 0 ≤ nestedRadical α (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) N t₁ :=
      nestedRadical_nonneg (fun k ↦ ha (k + 1)) (fun k ↦ hb (k + 1)) N ht₁
    have hsub :
        nestedRadical α (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) N t₁ ≤
          nestedRadical α (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) N t₂ :=
      ih (fun k ↦ ha (k + 1)) (fun k ↦ hb (k + 1))
    apply rpow_le_rpow (add_nonneg (ha 0) (mul_nonneg (hb 0) h1)) _ hα
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsub (hb 0)) (a 0)

/-- For `α ≥ 0` and nonnegative coefficients `a, b`, the zero-terminated nested radical sequence
`N ↦ nestedRadical α a b N 0` is monotone nondecreasing. -/
theorem nestedRadical_mono_depth {α : ℝ} (hα : 0 ≤ α) {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    Monotone (fun N ↦ nestedRadical α a b N 0) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  rw [nestedRadical_shift]
  exact nestedRadical_mono_tail hα ha hb N le_rfl
    (rpow_nonneg (by linarith [ha N]) α)

/-- Exact finite-depth evaluation along a trajectory `x` satisfying
`x k = (a k + b k * x (k + 1)) ^ α` for all `k < N`. -/
theorem nestedRadical_eq_of_fixedPoint {α : ℝ} {a b x : ℕ → ℝ} {N : ℕ}
    (hx : ∀ k < N, x k = (a k + b k * x (k + 1)) ^ α) :
    nestedRadical α a b N (x N) = x 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [nestedRadical_shift, ← hx N (Nat.lt_succ_self N)]
    exact ih fun k hk ↦ hx k (Nat.lt_succ_of_lt hk)

/-- Any terminal value `0 ≤ t ≤ x N` along a nonnegative fixed-point trajectory `x` yields an
approximant bounded above by `x 0`. -/
theorem nestedRadical_le_of_fixedPoint {α : ℝ} (hα : 0 ≤ α) {a b x : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hx_eq : ∀ k, x k = (a k + b k * x (k + 1)) ^ α)
    (N : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (htx : t ≤ x N) :
    nestedRadical α a b N t ≤ x 0 := by
  calc
    nestedRadical α a b N t ≤ nestedRadical α a b N (x N) :=
      nestedRadical_mono_tail hα ha hb N ht₀ htx
    _ = x 0 := nestedRadical_eq_of_fixedPoint fun k _ ↦ hx_eq k

/-! ### Finite nested square-root radicals -/

/-- The depth-`N` nested square-root radical with coefficient sequences `a, b : ℕ → ℝ` and
terminal value `t : ℝ`, defined recursively using `Real.sqrt`. -/
noncomputable def nestedSqrt (a b : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | N + 1, t =>
      √(a 0 + b 0 * nestedSqrt (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) N t)

theorem nestedSqrt_def (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    nestedSqrt a b N t =
      match N with
      | 0 => t
      | m + 1 => √(a 0 + b 0 * nestedSqrt (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m t) := by
  cases N <;> rfl

@[simp]
theorem nestedSqrt_zero (a b : ℕ → ℝ) (t : ℝ) :
    nestedSqrt a b 0 t = t := by
  rfl

@[simp]
theorem nestedSqrt_succ (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    nestedSqrt a b (N + 1) t =
      √(a 0 + b 0 * nestedSqrt (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) N t) := by
  rfl

/-- Appending one innermost square-root layer at depth `N` folds `√(a N + b N * t)` into the
terminal slot of the depth-`N` nested square root. -/
theorem nestedSqrt_shift (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    nestedSqrt a b (N + 1) t = nestedSqrt a b N √(a N + b N * t) := by
  induction N generalizing a b with
  | zero => simp
  | succ N ih =>
    rw [nestedSqrt_succ (a := a) (b := b) (N := N + 1),
      ih (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)), nestedSqrt_succ]

/-- Exact finite-depth evaluation of `nestedSqrt` along a trajectory `x` satisfying
`x k = √(a k + b k * x (k + 1))` for all `k < N`. -/
theorem nestedSqrt_eq_of_fixedPoint {a b x : ℕ → ℝ} {N : ℕ}
    (hx : ∀ k < N, x k = √(a k + b k * x (k + 1))) :
    nestedSqrt a b N (x N) = x 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [nestedSqrt_shift, ← hx N (Nat.lt_succ_self N)]
    exact ih fun k hk ↦ hx k (Nat.lt_succ_of_lt hk)

/-- `nestedSqrt a b N t` agrees identically with `nestedRadical (1 / 2) a b N t`. -/
theorem nestedSqrt_eq_nestedRadical (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    nestedSqrt a b N t = nestedRadical (1 / 2) a b N t := by
  induction N generalizing a b with
  | zero => simp
  | succ N ih =>
    rw [nestedSqrt_succ, nestedRadical_succ,
      ih (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)), sqrt_eq_rpow]

theorem nestedSqrt_nonneg {a b : ℕ → ℝ} (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ nestedSqrt a b N t := by
  cases N with
  | zero => exact ht
  | succ N =>
    rw [nestedSqrt_succ]
    exact sqrt_nonneg _

theorem nestedSqrt_mono_tail {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (N : ℕ) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    nestedSqrt a b N t₁ ≤ nestedSqrt a b N t₂ := by
  rw [nestedSqrt_eq_nestedRadical, nestedSqrt_eq_nestedRadical]
  exact nestedRadical_mono_tail (by norm_num) ha hb N ht₁ hle

theorem nestedSqrt_mono_depth {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    Monotone (fun N ↦ nestedSqrt a b N 0) := by
  intro m n hmn
  dsimp only
  rw [nestedSqrt_eq_nestedRadical, nestedSqrt_eq_nestedRadical]
  exact nestedRadical_mono_depth (by norm_num) ha hb hmn

/-- Any terminal value `0 ≤ t ≤ x N` along a nonnegative square-root fixed-point trajectory `x`
yields `nestedSqrt a b N t ≤ x 0`. -/
theorem nestedSqrt_le_of_fixedPoint {a b x : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hx_eq : ∀ k, x k = √(a k + b k * x (k + 1)))
    (N : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (htx : t ≤ x N) :
    nestedSqrt a b N t ≤ x 0 := by
  calc
    nestedSqrt a b N t ≤ nestedSqrt a b N (x N) :=
      nestedSqrt_mono_tail ha hb N ht₀ htx
    _ = x 0 := nestedSqrt_eq_of_fixedPoint fun k _ ↦ hx_eq k

/-! ### Normalized ratio bounds and fixed-point convergence -/

private lemma affine_step_ratio_ge {α a₀ b₀ u x₀ x₁ : ℝ}
    (hα₀ : 0 < α) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hu₀ : 0 ≤ u)
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hux : u ≤ x₁)
    (heq : x₀ = (a₀ + b₀ * x₁) ^ α) :
    (u / x₁) ^ α ≤ (a₀ + b₀ * u) ^ α / x₀ := by
  have hsum_nonneg : 0 ≤ a₀ + b₀ * x₁ :=
    add_nonneg ha₀ (mul_nonneg hb₀ hx₁.le)
  have hsum_pos : 0 < a₀ + b₀ * x₁ := by
    by_contra hle
    push Not at hle
    have hzero : a₀ + b₀ * x₁ = 0 := le_antisymm hle hsum_nonneg
    rw [hzero, zero_rpow hα₀.ne'] at heq
    linarith
  rw [heq, ← div_rpow (add_nonneg ha₀ (mul_nonneg hb₀ hu₀)) hsum_nonneg]
  apply rpow_le_rpow (div_nonneg hu₀ hx₁.le) _ hα₀.le
  rw [div_le_div_iff₀ hx₁ hsum_pos]
  nlinarith [mul_le_mul_of_nonneg_left hux ha₀]

/-- Normalized ratio lower bound: along a positive fixed-point trajectory
`x k = (a k + b k * x (k + 1)) ^ α` with `0 < α` and `a, b ≥ 0`, every terminal value
`0 ≤ t ≤ x N` satisfies `(t / x N) ^ (α ^ N) ≤ nestedRadical α a b N t / x 0`. -/
theorem rpow_pow_le_nestedRadical_div {α : ℝ} (hα₀ : 0 < α)
    {a b x : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hx_pos : ∀ k, 0 < x k) (hx_eq : ∀ k, x k = (a k + b k * x (k + 1)) ^ α)
    (N : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (htx : t ≤ x N) :
    (t / x N) ^ (α ^ N) ≤ nestedRadical α a b N t / x 0 := by
  induction N generalizing a b x with
  | zero =>
    simp
  | succ N ih =>
    rw [nestedRadical_succ]
    set u := nestedRadical α (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) N t
    have hu₀ : 0 ≤ u :=
      nestedRadical_nonneg (fun k ↦ ha (k + 1)) (fun k ↦ hb (k + 1)) N ht₀
    have hux : u ≤ x 1 :=
      nestedRadical_le_of_fixedPoint hα₀.le (fun k ↦ ha (k + 1)) (fun k ↦ hb (k + 1))
        (fun k ↦ hx_eq (k + 1)) N ht₀ htx
    have hih : (t / x (N + 1)) ^ (α ^ N) ≤ u / x 1 :=
      ih (fun k ↦ ha (k + 1)) (fun k ↦ hb (k + 1)) (fun k ↦ hx_pos (k + 1))
        (fun k ↦ hx_eq (k + 1)) htx
    have hstep : (u / x 1) ^ α ≤ (a 0 + b 0 * u) ^ α / x 0 :=
      affine_step_ratio_ge hα₀ (ha 0) (hb 0) hu₀ (hx_pos 0) (hx_pos 1) hux (hx_eq 0)
    have hpow : ((t / x (N + 1)) ^ (α ^ N)) ^ α = (t / x (N + 1)) ^ (α ^ (N + 1)) := by
      rw [← rpow_mul (div_nonneg ht₀ (hx_pos (N + 1)).le), pow_succ]
    rw [← hpow]
    exact (rpow_le_rpow (rpow_nonneg (div_nonneg ht₀ (hx_pos (N + 1)).le) _) hih hα₀.le).trans hstep

private lemma rpow_pow_a_le_nestedRadical_succ_div {α : ℝ} (hα₀ : 0 < α)
    {a b x : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hx_pos : ∀ k, 0 < x k) (hx_eq : ∀ k, x k = (a k + b k * x (k + 1)) ^ α)
    (N : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) :
    (a N ^ α / x N) ^ (α ^ N) ≤ nestedRadical α a b (N + 1) t / x 0 := by
  have ha_le : a N ^ α ≤ x N := by
    rw [hx_eq N]
    apply rpow_le_rpow (ha N) _ hα₀.le
    linarith [mul_nonneg (hb N) (hx_pos (N + 1)).le]
  have h1 :
      (a N ^ α / x N) ^ (α ^ N) ≤ nestedRadical α a b N (a N ^ α) / x 0 :=
    rpow_pow_le_nestedRadical_div hα₀ ha hb hx_pos hx_eq N (rpow_nonneg (ha N) α) ha_le
  have h2 : nestedRadical α a b N (a N ^ α) ≤ nestedRadical α a b (N + 1) t := by
    calc
      nestedRadical α a b N (a N ^ α) = nestedRadical α a b (N + 1) 0 := by
        rw [nestedRadical_shift, mul_zero, add_zero]
      _ ≤ nestedRadical α a b (N + 1) t :=
        nestedRadical_mono_tail hα₀.le ha hb (N + 1) le_rfl ht₀
  exact h1.trans (div_le_div_of_nonneg_right h2 (hx_pos 0).le)

/-- Fixed-point convergence criterion for affine nested `α`-power radicals: if `x k > 0` solves
`x k = (a k + b k * x (k + 1)) ^ α` with `0 < α`, `a, b ≥ 0`, and
`(a N ^ α / x N) ^ (α ^ N) → 1`, then `nestedRadical α a b N (t N) → x 0` for every eventually
dominated nonnegative tail sequence `0 ≤ t N ≤ x N`. -/
theorem tendsto_nestedRadical_of_fixedPoint {α : ℝ} (hα₀ : 0 < α)
    {a b x t : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hx_pos : ∀ k, 0 < x k) (hx_eq : ∀ k, x k = (a k + b k * x (k + 1)) ^ α)
    (hlim : Tendsto (fun N ↦ (a N ^ α / x N) ^ (α ^ N)) atTop (𝓝 1))
    (ht : ∀ᶠ N in atTop, 0 ≤ t N ∧ t N ≤ x N) :
    Tendsto (fun N ↦ nestedRadical α a b N (t N)) atTop (𝓝 (x 0)) := by
  suffices hsucc :
      Tendsto (fun N ↦ nestedRadical α a b (N + 1) (t (N + 1))) atTop (𝓝 (x 0)) by
    exact (tendsto_add_atTop_iff_nat 1).mp hsucc
  have hdiv :
      Tendsto (fun N ↦ nestedRadical α a b (N + 1) (t (N + 1)) / x 0) atTop (𝓝 1) := by
    have ht_succ : ∀ᶠ N in atTop, 0 ≤ t (N + 1) ∧ t (N + 1) ≤ x (N + 1) :=
      (tendsto_add_atTop_nat 1).eventually ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [ht_succ] with N hN
      exact rpow_pow_a_le_nestedRadical_succ_div hα₀ ha hb hx_pos hx_eq N hN.1
    · filter_upwards [ht_succ] with N hN
      rw [div_le_one (hx_pos 0)]
      exact nestedRadical_le_of_fixedPoint hα₀.le ha hb hx_eq (N + 1) hN.1 hN.2
  have hmul := hdiv.mul_const (x 0)
  simpa [one_mul, div_mul_cancel₀ _ (hx_pos 0).ne'] using hmul

/-- Zero-terminated convergence criterion for affine nested `α`-power radicals. -/
theorem tendsto_nestedRadical_zero_of_fixedPoint {α : ℝ} (hα₀ : 0 < α)
    {a b x : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hx_pos : ∀ k, 0 < x k) (hx_eq : ∀ k, x k = (a k + b k * x (k + 1)) ^ α)
    (hlim : Tendsto (fun N ↦ (a N ^ α / x N) ^ (α ^ N)) atTop (𝓝 1)) :
    Tendsto (fun N ↦ nestedRadical α a b N 0) atTop (𝓝 (x 0)) :=
  tendsto_nestedRadical_of_fixedPoint hα₀ ha hb hx_pos hx_eq hlim
    (Eventually.of_forall fun N ↦ ⟨le_rfl, (hx_pos N).le⟩)

/-- Fixed-point convergence criterion for affine nested square-root radicals. -/
theorem tendsto_nestedSqrt_of_fixedPoint
    {a b x t : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hx_pos : ∀ k, 0 < x k) (hx_eq : ∀ k, x k = √(a k + b k * x (k + 1)))
    (hlim : Tendsto (fun N ↦ (√(a N) / x N) ^ ((1 / 2 : ℝ) ^ N)) atTop (𝓝 1))
    (ht : ∀ᶠ N in atTop, 0 ≤ t N ∧ t N ≤ x N) :
    Tendsto (fun N ↦ nestedSqrt a b N (t N)) atTop (𝓝 (x 0)) := by
  have hx_rpow : ∀ k, x k = (a k + b k * x (k + 1)) ^ (1 / 2 : ℝ) := by
    intro k
    rw [← sqrt_eq_rpow, hx_eq k]
  have hlim' :
      Tendsto (fun N ↦ (a N ^ (1 / 2 : ℝ) / x N) ^ ((1 / 2 : ℝ) ^ N)) atTop (𝓝 1) := by
    simpa [sqrt_eq_rpow] using hlim
  have hrad :=
    tendsto_nestedRadical_of_fixedPoint (by norm_num : (0 : ℝ) < 1 / 2) ha hb hx_pos hx_rpow
      hlim' ht
  simpa only [nestedSqrt_eq_nestedRadical] using hrad

/-- Zero-terminated convergence criterion for affine nested square-root radicals. -/
theorem tendsto_nestedSqrt_zero_of_fixedPoint
    {a b x : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hx_pos : ∀ k, 0 < x k) (hx_eq : ∀ k, x k = √(a k + b k * x (k + 1)))
    (hlim : Tendsto (fun N ↦ (√(a N) / x N) ^ ((1 / 2 : ℝ) ^ N)) atTop (𝓝 1)) :
    Tendsto (fun N ↦ nestedSqrt a b N 0) atTop (𝓝 (x 0)) :=
  tendsto_nestedSqrt_of_fixedPoint ha hb hx_pos hx_eq hlim
    (Eventually.of_forall fun N ↦ ⟨le_rfl, (hx_pos N).le⟩)

/-! ### Superexponential sharpness of the convergence criterion -/

private lemma add_one_le_two_pow (i : ℕ) : i + 1 ≤ 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    omega

private lemma sum_inv_nine_two_pow_lt_one (k : ℕ) :
    ∑ i ∈ Finset.range k, ((1 / 9 : ℝ) ^ (2 ^ i)) < 1 := by
  have hterm : ∀ i ∈ Finset.range k, ((1 / 9 : ℝ) ^ (2 ^ i)) ≤ (1 / 9 : ℝ) ^ (i + 1) := by
    intro i _
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (add_one_le_two_pow i)
  have hgeom : ∑ i ∈ Finset.range k, (1 / 9 : ℝ) ^ (i + 1) < 1 := by
    have hsum :
        (∑ i ∈ Finset.range k, (1 / 9 : ℝ) ^ (i + 1)) =
          (1 / 9 : ℝ) * ∑ i ∈ Finset.range k, (1 / 9 : ℝ) ^ i := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [hsum, geom_sum_eq (by norm_num : (1 / 9 : ℝ) ≠ 1)]
    have hpow : 0 ≤ (1 / 9 : ℝ) ^ k := by positivity
    have hcalc : (1 / 9 : ℝ) * (((1 / 9 : ℝ) ^ k - 1) / (1 / 9 - 1)) =
        (1 - (1 / 9 : ℝ) ^ k) / 8 := by ring
    rw [hcalc]
    linarith
  exact (Finset.sum_le_sum hterm).trans_lt hgeom

private lemma nestedSqrt_superexp_upper
    {a b : ℕ → ℝ} (M : ℕ → ℝ) (hM_nonneg : ∀ k, 0 ≤ M k)
    (hstep : ∀ k, a k + b k * M (k + 1) ≤ M k ^ 2)
    (hb : ∀ k, 0 ≤ b k) :
    ∀ N k, nestedSqrt (fun j ↦ a (k + j)) (fun j ↦ b (k + j)) N 0 ≤ M k
  | 0, k => by
    rw [nestedSqrt_zero]
    exact hM_nonneg k
  | N + 1, k => by
    rw [nestedSqrt_succ]
    simp only [Nat.add_zero]
    have hih :
        nestedSqrt (fun j ↦ a (k + 1 + j)) (fun j ↦ b (k + 1 + j)) N 0 ≤ M (k + 1) :=
      nestedSqrt_superexp_upper M hM_nonneg hstep hb N (k + 1)
    have heq :
        nestedSqrt (fun j ↦ a (k + (j + 1))) (fun j ↦ b (k + (j + 1))) N 0 =
          nestedSqrt (fun j ↦ a (k + 1 + j)) (fun j ↦ b (k + 1 + j)) N 0 := by
      congr 1 <;> ext j <;> ring_nf
    rw [heq, sqrt_le_left (hM_nonneg k)]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hih (hb k)) (a k)).trans (hstep k)

/-- Sharpness of the asymptotic growth condition in `tendsto_nestedSqrt_zero_of_fixedPoint`:
there exist strictly positive sequences `a, b, x : ℕ → ℝ` satisfying the exact square-root
functional equation `x k = √(a k + b k * x (k + 1))` at every step, yet whose zero-terminated
nested radicals converge to a limit `L ≤ (2 / 3) * x 0 < x 0`. -/
theorem exists_nestedSqrt_lt_fixedPoint :
    ∃ a b x : ℕ → ℝ,
      (∀ k, 0 < a k) ∧ (∀ k, 0 < b k) ∧ (∀ k, 0 < x k) ∧
      (∀ k, x k = √(a k + b k * x (k + 1))) ∧
      (∀ N, nestedSqrt a b N 0 ≤ (2 / 3 : ℝ) * x 0) ∧
      ∃ L : ℝ, L < x 0 ∧ Tendsto (fun N ↦ nestedSqrt a b N 0) atTop (𝓝 L) := by
  let n : ℕ → ℝ := fun k ↦ (1 / 9 : ℝ) ^ (2 ^ k)
  let x : ℕ → ℝ := fun k ↦ 2 + ∑ i ∈ Finset.range k, n i
  let a : ℕ → ℝ := fun k ↦ n k ^ 2
  let b : ℕ → ℝ := fun k ↦ x k - n k
  let M : ℕ → ℝ := fun k ↦ 4 * (1 / 3 : ℝ) ^ (2 ^ k)
  have hn_pos : ∀ k, 0 < n k := fun k ↦ by positivity
  have hn_le : ∀ k, n k ≤ 1 / 9 := fun k ↦ by
    dsimp [n]
    have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 9) (by norm_num)
      (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
    simpa only [pow_one] using hpow
  have hx_ge : ∀ k, 2 ≤ x k := fun k ↦ by
    have hsum : 0 ≤ ∑ i ∈ Finset.range k, n i :=
      Finset.sum_nonneg fun i _ ↦ (hn_pos i).le
    linarith
  have hx_lt : ∀ k, x k < 3 := fun k ↦ by
    have hsum : ∑ i ∈ Finset.range k, n i < 1 := sum_inv_nine_two_pow_lt_one k
    linarith
  have ha_pos : ∀ k, 0 < a k := fun k ↦ sq_pos_of_pos (hn_pos k)
  have hb_pos : ∀ k, 0 < b k := fun k ↦ by
    have h1 := hx_ge k
    have h2 := hn_le k
    dsimp [b]
    linarith
  have hx_pos : ∀ k, 0 < x k := fun k ↦ by linarith [hx_ge k]
  have hx_succ : ∀ k, x (k + 1) = x k + n k := fun k ↦ by
    dsimp [x]
    rw [Finset.sum_range_succ]
    ring
  have hx_eq : ∀ k, x k = √(a k + b k * x (k + 1)) := fun k ↦ by
    have hrad : a k + b k * x (k + 1) = x k ^ 2 := by
      rw [hx_succ k]
      dsimp [a, b]
      ring
    rw [hrad, sqrt_sq (hx_pos k).le]
  have hM_nonneg : ∀ k, 0 ≤ M k := fun k ↦ by positivity
  have hM_step : ∀ k, a k + b k * M (k + 1) ≤ M k ^ 2 := fun k ↦ by
    have h9 : (1 / 9 : ℝ) ^ (2 ^ k) = ((1 / 3 : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h3_succ : (1 / 3 : ℝ) ^ (2 ^ (k + 1)) = ((1 / 3 : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    set u := ((1 / 3 : ℝ) ^ (2 ^ k)) ^ 2
    have hu_pos : 0 < u := by positivity
    have hu_le_one : u ≤ 1 := by
      dsimp [u]
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
    have ha_le : a k ≤ u := by
      dsimp [a, n]
      rw [h9]
      nlinarith
    have hb_lt : b k ≤ 3 := by
      have h1 := hx_lt k
      have h2 := (hn_pos k).le
      dsimp [b]
      linarith
    have hM1 : M (k + 1) = 4 * u := by
      dsimp [M]
      rw [h3_succ]
    have hMk2 : M k ^ 2 = 16 * u := by
      dsimp [M, u]
      ring
    rw [hM1, hMk2]
    nlinarith [mul_le_mul_of_nonneg_right hb_lt (by positivity : 0 ≤ 4 * u)]
  have hbound : ∀ N, nestedSqrt a b N 0 ≤ (2 / 3 : ℝ) * x 0 := by
    intro N
    have h0 : nestedSqrt a b N 0 ≤ M 0 := by
      simpa using nestedSqrt_superexp_upper M hM_nonneg hM_step (fun k ↦ (hb_pos k).le) N 0
    have hx0 : (2 / 3 : ℝ) * x 0 = M 0 := by
      norm_num [x, M]
    exact hx0 ▸ h0
  have hmono : Monotone (fun N ↦ nestedSqrt a b N 0) :=
    nestedSqrt_mono_depth (fun k ↦ (ha_pos k).le) (fun k ↦ (hb_pos k).le)
  have hbdd : BddAbove (Set.range fun N ↦ nestedSqrt a b N 0) :=
    ⟨(2 / 3 : ℝ) * x 0, by rintro _ ⟨N, rfl⟩; exact hbound N⟩
  refine ⟨a, b, x, ha_pos, hb_pos, hx_pos, hx_eq, hbound,
    ⨆ N, nestedSqrt a b N 0, ?_, tendsto_atTop_ciSup hmono hbdd⟩
  refine (ciSup_le hbound).trans_lt ?_
  have hx0_pos : 0 < x 0 := hx_pos 0
  linarith

end Real
