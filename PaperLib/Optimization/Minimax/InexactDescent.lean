/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Smooth Exact and Inexact Descent, Telescoping Rates, and Strongly Concave Ascent

Coordinate-free first-order descent and ascent theory on real inner product spaces built over
`TauCeti.HasLipschitzGrad`, `TauCeti.IsPolyakLojasiewicz`, and `StrongConcaveOn`.

## Main declarations

* **One-step smooth descent and ascent**:
  * `Optimization.inexact_descent_step_le`: quadratic upper bound after an inexact gradient step
    `x - η • g'` for arbitrary `η : ℝ`.
  * `Optimization.inexact_descent_inv_le`: step-size `L⁻¹` inexact descent splitting into
    `-(2 * L)⁻¹ * ‖g x‖ ^ 2 + (2 * L)⁻¹ * ‖g' - g x‖ ^ 2`.
  * `Optimization.exact_descent_step_le`, `Optimization.exact_descent_inv_le`: exact descent
    lemmas for general `η : ℝ` and `η = L⁻¹`.
  * `Optimization.exact_ascent_step_ge`: exact ascent lower bound for arbitrary `η : ℝ`.
  * `Optimization.conditional_monotone_inexact_step`: monotonicity `f (x - L⁻¹ • g') ≤ f x`
    whenever the gradient error satisfies `‖g' - g x‖ ≤ e ≤ ‖g x‖`.
* **Telescoping stationarity rates and inexact-gradient dichotomy**:
  * `Optimization.sum_norm_grad_sq_le_of_exact_descent`,
    `Optimization.exists_lt_norm_grad_sq_le_of_exact_descent`: exact gradient descent telescoping
    sum and `O(1 / N)` minimum squared gradient norm.
  * `Optimization.sum_norm_grad_sq_le_of_ascent`,
    `Optimization.exists_le_norm_grad_sq_le_of_ascent`: gradient ascent telescoping sum and
    complexity bound including the boundary case `T = 0` via Fermat stationarity.
  * `Optimization.exists_lt_inexact_descent_dichotomy`: sublevel-preserving `O(1 / N) + e ^ 2`
    stationarity dichotomy for inexact gradient descent with step size `L⁻¹`.
* **Strongly concave smooth ascent and logarithmic contraction**:
  * `Optimization.isPolyakLojasiewicz_neg_of_strongConcaveOn`: a `μ`-strongly concave
    differentiable function `q` with a stationary point `w` satisfies the Polyak–Łojasiewicz
    inequality for `(-q, -gq)`.
  * `Optimization.ascent_gap_contraction_of_strongConcaveOn`,
    `Optimization.ascent_gap_iter_contraction_of_strongConcaveOn`: one-step and `t`-step linear
    contraction of the suboptimality gap `q w - q (u t)`.
  * `Optimization.ascent_norm_contraction_of_strongConcaveOn`: squared distance contraction
    `‖u t - w‖ ^ 2 ≤ (L / μ) * (1 - η * μ) ^ t * ‖u 0 - w‖ ^ 2`.
  * `Optimization.banach_prox_ascent_norm_contraction`: proximal-ascent fixed-point contraction
    `‖v t - w‖ ≤ (Ly / p) ^ t * ‖v 0 - w‖` on real normed spaces.
  * `Optimization.pow_mul_le_of_log_ceil`, `Optimization.pow_mul_le_of_nonneg_of_log_ceil`:
    logarithmic iteration complexity bounds for geometric decay `r ^ T * R ≤ δ`.
* **Concrete `[Nontrivial]` non-vacuity and sharpness witnesses**:
  * `Optimization.exists_exact_descent_one_step_witness`: exact `η = 1` convergence in one step
    for `x ↦ ‖x‖ ^ 2 / 2` (`L = 1`).
  * `Optimization.exists_strongConcave_ascent_witness`: strong-concavity and PL witness on
    `x ↦ -(‖x‖ ^ 2 / 2)`.
  * `Optimization.exact_descent_diverge_of_large_stepsize`: sharpness counterexample with
    `η = 3 > 2 / L`, where iterates satisfy `‖z k‖ = 2 ^ k * ‖x₀‖` and diverge unboundedly.
  * `Optimization.not_conditional_monotone_of_error_gt_grad`: sharpness counterexample when the
    gradient error exceeds `‖g x‖`.
  * `Optimization.not_pow_mul_le_of_zero_ratio_zero_steps`: sharpness witness showing why
    `0 < r` (or `1 ≤ T` when `r = 0`) cannot be omitted in the logarithmic complexity bound.

## References

* Ilya Kuruzov, Mohammad Alkousa, Fedor Stonyakin, Alexander Gasnikov, *Gradient-Type Methods
  For Decentralized Optimization Problems With Polyak-{\L}ojasiewicz Condition Over Time-Varying
  Networks*, arXiv:2210.03810 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Set TauCeti
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Private averaging helper -/

private lemma exists_lt_le_of_sum_range_le {a : ℕ → ℝ} {N : ℕ} {B : ℝ} (hN : 1 ≤ N)
    (hsum : ∑ k ∈ range N, a k ≤ (N : ℝ) * B) : ∃ k < N, a k ≤ B := by
  by_contra h
  push Not at h
  have hlt : ∑ k ∈ range N, B < ∑ k ∈ range N, a k :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega))
      fun k hk ↦ h k (mem_range.1 hk)
  simp only [sum_const, card_range, nsmul_eq_mul] at hlt
  linarith

/-! ### Smooth exact and inexact one-step descent and ascent -/

section OneStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Inexact smooth descent lemma.** For an `L`-smooth function `f` with gradient `g` on a real
inner product space, any step size `η : ℝ` and arbitrary direction `g' : E` satisfy
`f (x - η • g') ≤ f x - η * ⟪g x, g'⟫_ℝ + (L / 2) * η ^ 2 * ‖g'‖ ^ 2`. -/
theorem inexact_descent_step_le {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (η : ℝ) (x g' : E) :
    f (x - η • g') ≤ f x - η * ⟪g x, g'⟫ + L / 2 * η ^ 2 * ‖g'‖ ^ 2 := by
  have hq := h.apply_le_add_inner_add_div_norm_sq x (x - η • g')
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hq
  linarith

/-- **Inexact descent at stepsize `L⁻¹`.** For `0 < L` and an `L`-smooth pair `(f, g)`,
`f (x - L⁻¹ • g') ≤ f x - (2 * L)⁻¹ * ‖g x‖ ^ 2 + (2 * L)⁻¹ * ‖g' - g x‖ ^ 2`. -/
theorem inexact_descent_inv_le {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) (x g' : E) :
    f (x - L⁻¹ • g') ≤ f x - (2 * L)⁻¹ * ‖g x‖ ^ 2 + (2 * L)⁻¹ * ‖g' - g x‖ ^ 2 := by
  have hstep := inexact_descent_step_le h L⁻¹ x g'
  have hsq : ‖g' - g x‖ ^ 2 = ‖g'‖ ^ 2 - 2 * ⟪g x, g'⟫ + ‖g x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hLne : L ≠ 0 := hL.ne'
  have hid :
      -L⁻¹ * ⟪g x, g'⟫ + L / 2 * (L⁻¹) ^ 2 * ‖g'‖ ^ 2 =
        -(2 * L)⁻¹ * ‖g x‖ ^ 2 + (2 * L)⁻¹ * (‖g'‖ ^ 2 - 2 * ⟪g x, g'⟫ + ‖g x‖ ^ 2) := by
    field_simp
    ring
  rw [hsq]
  linarith

/-- **Exact smooth descent lemma.** For an `L`-smooth pair `(f, g)` and arbitrary `η : ℝ`,
`f (x - η • g x) ≤ f x - η * (2 - η * L) / 2 * ‖g x‖ ^ 2`. -/
theorem exact_descent_step_le {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (η : ℝ) (x : E) :
    f (x - η • g x) ≤ f x - η * (2 - η * L) / 2 * ‖g x‖ ^ 2 := by
  have hstep := inexact_descent_step_le h η x (g x)
  rw [real_inner_self_eq_norm_sq] at hstep
  linarith

/-- **Exact descent at stepsize `L⁻¹`.** For `0 < L` and an `L`-smooth pair `(f, g)`,
`f (x - L⁻¹ • g x) ≤ f x - (2 * L)⁻¹ * ‖g x‖ ^ 2`. -/
theorem exact_descent_inv_le {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) (x : E) :
    f (x - L⁻¹ • g x) ≤ f x - (2 * L)⁻¹ * ‖g x‖ ^ 2 := by
  have hstep := inexact_descent_inv_le h hL x (g x)
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hstep
  exact hstep

/-- **Exact smooth ascent lemma.** For an `L`-smooth pair `(f, g)` and arbitrary `η : ℝ`,
`f x + η * (2 - η * L) / 2 * ‖g x‖ ^ 2 ≤ f (x + η • g x)`. -/
theorem exact_ascent_step_ge {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (η : ℝ) (x : E) :
    f x + η * (2 - η * L) / 2 * ‖g x‖ ^ 2 ≤ f (x + η • g x) := by
  have hneg := exact_descent_step_le h.neg η x
  simp only [Pi.neg_apply, smul_neg, sub_neg_eq_add, norm_neg] at hneg
  linarith

/-- **Conditional monotonicity of an inexact `L⁻¹`-gradient step.** If `0 < L`, `‖g' - g x‖ ≤ e`,
and `e ≤ ‖g x‖`, then the inexact step does not increase `f`: `f (x - L⁻¹ • g') ≤ f x`. -/
theorem conditional_monotone_inexact_step {L e : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) {x g' : E}
    (herr : ‖g' - g x‖ ≤ e) (hge : e ≤ ‖g x‖) :
    f (x - L⁻¹ • g') ≤ f x := by
  have hstep := inexact_descent_inv_le h hL x g'
  have hnorm : ‖g' - g x‖ ≤ ‖g x‖ := herr.trans hge
  have hsq : ‖g' - g x‖ ^ 2 ≤ ‖g x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hinv : 0 ≤ (2 * L)⁻¹ := by positivity
  nlinarith

end OneStep

/-! ### Telescoping stationarity rates and inexact gradient descent dichotomy -/

section Telescoping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact gradient descent telescoping sum.** For `z (k + 1) = z k - η • g (z k)` (`k < N`) and
arbitrary `η : ℝ`, `(η * (2 - η * L) / 2) * ∑ k ∈ range N, ‖g (z k)‖ ^ 2 ≤ f (z 0) - f (z N)`. -/
theorem sum_norm_grad_sq_le_of_exact_descent {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (η : ℝ) {z : ℕ → E} {N : ℕ}
    (hz : ∀ k < N, z (k + 1) = z k - η • g (z k)) :
    η * (2 - η * L) / 2 * ∑ k ∈ range N, ‖g (z k)‖ ^ 2 ≤ f (z 0) - f (z N) := by
  rw [mul_sum]
  calc ∑ k ∈ range N, η * (2 - η * L) / 2 * ‖g (z k)‖ ^ 2
      ≤ ∑ k ∈ range N, (f (z k) - f (z (k + 1))) := by
        refine sum_le_sum fun k hk ↦ ?_
        have hstep := exact_descent_step_le h η (z k)
        rw [← hz k (mem_range.1 hk)] at hstep
        linarith
    _ = f (z 0) - f (z N) := sum_range_sub' (fun k ↦ f (z k)) N

/-- **Minimum squared gradient norm along exact `L⁻¹`-gradient descent.** For `1 ≤ N`, `0 < L`,
and `fStar ≤ f (z N)`, there exists `k < N` with `‖g (z k)‖ ^ 2 ≤ 2 * L * (f (z 0) - fStar) / N`. -/
theorem exists_lt_norm_grad_sq_le_of_exact_descent {L fStar : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) {z : ℕ → E} {N : ℕ} (hN : 1 ≤ N)
    (hfStar : fStar ≤ f (z N)) (hz : ∀ k < N, z (k + 1) = z k - L⁻¹ • g (z k)) :
    ∃ k < N, ‖g (z k)‖ ^ 2 ≤ 2 * L * (f (z 0) - fStar) / N := by
  have hsum := sum_norm_grad_sq_le_of_exact_descent h L⁻¹ hz
  have hcoef : L⁻¹ * (2 - L⁻¹ * L) / 2 = (2 * L)⁻¹ := by
    have hLne : L ≠ 0 := hL.ne'
    field_simp
    ring
  rw [hcoef] at hsum
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsum' : ∑ k ∈ range N, ‖g (z k)‖ ^ 2 ≤
      (N : ℝ) * (2 * L * (f (z 0) - fStar) / N) := by
    rw [mul_div_cancel₀ _ hNpos.ne']
    have hmul : (2 * L) * ((2 * L)⁻¹ * ∑ k ∈ range N, ‖g (z k)‖ ^ 2) ≤
        2 * L * (f (z 0) - fStar) :=
      mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) (by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * L : ℝ) ≠ 0), one_mul] at hmul
  exact exists_lt_le_of_sum_range_le hN hsum'

/-- **Gradient ascent telescoping sum.** For `u (t + 1) = u t + α • g (u t)` (`t < T`) and
arbitrary `α : ℝ`, `(α * (2 - α * L) / 2) * ∑ t ∈ range T, ‖g (u t)‖ ^ 2 ≤ f (u T) - f (u 0)`. -/
theorem sum_norm_grad_sq_le_of_ascent {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (α : ℝ) {u : ℕ → E} {T : ℕ}
    (hu : ∀ t < T, u (t + 1) = u t + α • g (u t)) :
    α * (2 - α * L) / 2 * ∑ t ∈ range T, ‖g (u t)‖ ^ 2 ≤ f (u T) - f (u 0) := by
  rw [mul_sum]
  calc ∑ t ∈ range T, α * (2 - α * L) / 2 * ‖g (u t)‖ ^ 2
      ≤ ∑ t ∈ range T, (f (u (t + 1)) - f (u t)) := by
        refine sum_le_sum fun t ht ↦ ?_
        have hstep := exact_ascent_step_ge h α (u t)
        rw [← hu t (mem_range.1 ht)] at hstep
        linarith
    _ = f (u T) - f (u 0) := sum_range_sub (fun t ↦ f (u t)) T

/-- **Gradient ascent iteration complexity to `tol`-stationarity.** Given an `L`-smooth function
bounded above by `M`, step size `0 < α` with `α * L < 2`, and tolerance `0 < tol`, any `T : ℕ`
with `2 * (M - f (u 0)) / (α * (2 - α * L) * tol) ≤ T` yields an iterate `t ≤ T` satisfying
`‖g (u t)‖ ^ 2 ≤ tol`. The boundary case `T = 0` is handled via Fermat stationarity. -/
theorem exists_le_norm_grad_sq_le_of_ascent {L α M tol : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hα : 0 < α) (hαL : α * L < 2) (hM : ∀ y, f y ≤ M)
    (htol : 0 < tol) {u : ℕ → E} {T : ℕ} (hu : ∀ t < T, u (t + 1) = u t + α • g (u t))
    (hT : 2 * (M - f (u 0)) / (α * (2 - α * L) * tol) ≤ T) :
    ∃ t ≤ T, ‖g (u t)‖ ^ 2 ≤ tol := by
  have hden : 0 < α * (2 - α * L) * tol := by
    have h2 : 0 < 2 - α * L := by linarith
    positivity
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · refine ⟨0, le_rfl, ?_⟩
    have hle0 : 2 * (M - f (u 0)) ≤ 0 := by
      rw [Nat.cast_zero, div_le_iff₀ hden, zero_mul] at hT
      exact hT
    have hmin : IsMinOn (-f) univ (u 0) := fun y _ ↦ by
      change -f (u 0) ≤ -f y
      linarith [hM y]
    have hg0 : (-g) (u 0) = 0 := h.neg.grad_eq_zero_of_isMin hmin
    have hgz : g (u 0) = 0 := neg_eq_zero.1 hg0
    rw [hgz, norm_zero, zero_pow two_ne_zero]
    exact htol.le
  · have hsum := sum_norm_grad_sq_le_of_ascent h α hu
    have hcoef : 0 < α * (2 - α * L) / 2 := by
      have h2 : 0 < 2 - α * L := by linarith
      positivity
    have hbound : 2 * (M - f (u 0)) ≤ (T : ℝ) * (α * (2 - α * L) * tol) :=
      (div_le_iff₀ hden).1 hT
    have hsum_le : ∑ t ∈ range T, ‖g (u t)‖ ^ 2 ≤ (T : ℝ) * tol := by
      have hfT : f (u T) - f (u 0) ≤ M - f (u 0) := by linarith [hM (u T)]
      have h1 : α * (2 - α * L) / 2 * ∑ t ∈ range T, ‖g (u t)‖ ^ 2 ≤
          α * (2 - α * L) / 2 * ((T : ℝ) * tol) := by linarith
      exact le_of_mul_le_mul_left h1 hcoef
    obtain ⟨t, ht, hgt⟩ := exists_lt_le_of_sum_range_le hTpos hsum_le
    exact ⟨t, ht.le, hgt⟩

/-- **Inexact gradient descent dichotomy.** Suppose `f` is `L`-smooth (`0 < L`), bounded below by
`fStar` on the sublevel set `{x | f x ≤ C₀}`, `f (z 0) ≤ C₀`, and for `k < N` (`1 ≤ N`),
`z (k + 1) = z k - L⁻¹ • g' k` with gradient error `‖g' k - g (z k)‖ ≤ e` (so `0 ≤ e` holds
automatically). Then there exists `k < N` such that the entire prefix `j ≤ k` remains in the
sublevel set `f (z j) ≤ C₀` and `‖g (z k)‖ ^ 2 ≤ 2 * L * (C₀ - fStar) / N + e ^ 2`. -/
theorem exists_lt_inexact_descent_dichotomy {L e C₀ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) {z g' : ℕ → E} {N : ℕ} (hN : 1 ≤ N)
    (hz : ∀ k < N, z (k + 1) = z k - L⁻¹ • g' k)
    (herr : ∀ k < N, ‖g' k - g (z k)‖ ≤ e)
    (hC₀ : f (z 0) ≤ C₀) (hfStar : ∀ x, f x ≤ C₀ → fStar ≤ f x) :
    ∃ k < N, (∀ j ≤ k, f (z j) ≤ C₀) ∧
      ‖g (z k)‖ ^ 2 ≤ 2 * L * (C₀ - fStar) / N + e ^ 2 := by
  classical
  have hsublevel : ∀ m ≤ N, (∀ j < m, e ≤ ‖g (z j)‖) → ∀ j ≤ m, f (z j) ≤ C₀ := by
    intro m hm hge j hj
    induction j with
    | zero => exact hC₀
    | succ j ih =>
      have hjm : j < m := by omega
      have hjN : j < N := lt_of_lt_of_le hjm hm
      have hmono : f (z (j + 1)) ≤ f (z j) := by
        rw [hz j hjN]
        exact conditional_monotone_inexact_step h hL (herr j hjN) (hge j hjm)
      exact hmono.trans (ih (by omega))
  by_cases hhit : ∃ k, k < N ∧ ‖g (z k)‖ < e
  · let k₀ := Nat.find hhit
    have hk₀ : k₀ < N ∧ ‖g (z k₀)‖ < e := Nat.find_spec hhit
    have hge : ∀ j < k₀, e ≤ ‖g (z j)‖ := fun j hj ↦ by
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hhit hj ⟨lt_trans hj hk₀.1, hlt⟩
    refine ⟨k₀, hk₀.1, hsublevel k₀ hk₀.1.le hge, ?_⟩
    have hgap : 0 ≤ C₀ - fStar := sub_nonneg.2 ((hfStar (z 0) hC₀).trans hC₀)
    have hterm : 0 ≤ 2 * L * (C₀ - fStar) / N := by positivity
    have hsq : ‖g (z k₀)‖ ^ 2 ≤ e ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hk₀.2.le 2
    linarith
  · push Not at hhit
    have hall : ∀ j ≤ N, f (z j) ≤ C₀ := hsublevel N le_rfl hhit
    have hlowN : fStar ≤ f (z N) := hfStar (z N) (hall N le_rfl)
    have htele :
        (2 * L)⁻¹ * ∑ k ∈ range N, (‖g (z k)‖ ^ 2 - e ^ 2) ≤ f (z 0) - f (z N) := by
      rw [mul_sum]
      calc ∑ k ∈ range N, (2 * L)⁻¹ * (‖g (z k)‖ ^ 2 - e ^ 2)
          ≤ ∑ k ∈ range N, (f (z k) - f (z (k + 1))) := by
            refine sum_le_sum fun k hk ↦ ?_
            have hkN : k < N := mem_range.1 hk
            have hstep := inexact_descent_inv_le h hL (z k) (g' k)
            rw [← hz k hkN] at hstep
            have hesq : ‖g' k - g (z k)‖ ^ 2 ≤ e ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (herr k hkN) 2
            have hinv : 0 ≤ (2 * L)⁻¹ := by positivity
            nlinarith
        _ = f (z 0) - f (z N) := sum_range_sub' (fun k ↦ f (z k)) N
    have hsum_sub : ∑ k ∈ range N, (‖g (z k)‖ ^ 2 - e ^ 2) ≤ 2 * L * (C₀ - fStar) := by
      have hmul : (2 * L) * ((2 * L)⁻¹ * ∑ k ∈ range N, (‖g (z k)‖ ^ 2 - e ^ 2)) ≤
          2 * L * (C₀ - fStar) :=
        mul_le_mul_of_nonneg_left (htele.trans (by linarith)) (by positivity)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * L : ℝ) ≠ 0), one_mul] at hmul
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum_sub
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hsum_le : ∑ k ∈ range N, ‖g (z k)‖ ^ 2 ≤
        (N : ℝ) * (2 * L * (C₀ - fStar) / N + e ^ 2) := by
      rw [mul_add, mul_div_cancel₀ _ hNpos.ne']
      linarith
    obtain ⟨k, hk, hgk⟩ := exists_lt_le_of_sum_range_le hN hsum_le
    exact ⟨k, hk, fun j hj ↦ hall j (hj.trans hk.le), hgk⟩

end Telescoping

/-! ### Strongly concave smooth ascent and logarithmic contraction -/

section StronglyConcaveAscent

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Polyak–Łojasiewicz inequality for strongly concave differentiable functions.** If `q` is
`μ`-strongly concave on `univ` (`0 < μ`), globally Fréchet differentiable with gradient `gq`, and
stationary at `w` (`gq w = 0`), then `(-q, -gq)` satisfies
`IsPolyakLojasiewicz μ (-q w) (-q) (-gq)`. -/
theorem isPolyakLojasiewicz_neg_of_strongConcaveOn {μ : ℝ} {q : E → ℝ} {gq : E → E} {w : E}
    (hq : StrongConcaveOn univ μ q) (hμ : 0 < μ)
    (hd : ∀ x, HasFDerivAt q (innerSL ℝ (gq x)) x) (hw : gq w = 0) :
    IsPolyakLojasiewicz μ (-q w) (-q) (-gq) := by
  have hconv : StrongConvexOn univ μ (-q) := UniformConcaveOn.neg hq
  have hd_neg : ∀ x, HasFDerivAt (-q) (innerSL ℝ ((-gq) x)) x := fun x ↦ by
    simpa only [Pi.neg_apply, map_neg] using (hd x).neg
  refine ⟨hμ, fun x ↦ ⟨?_, ?_⟩⟩
  · have hlow := hconv.add_inner_add_half_le_of_hasFDerivAt (hd_neg w) x
    simp only [Pi.neg_apply, hw, neg_zero, inner_zero_left, add_zero] at hlow
    have hquad : 0 ≤ μ / 2 * ‖x - w‖ ^ 2 := by positivity
    change -q w ≤ -q x
    linarith
  · have hlow := hconv.add_inner_add_half_le_of_hasFDerivAt (hd_neg x) w
    have hcomp : 0 ≤ μ / 2 * ‖(w - x) + μ⁻¹ • (-gq x)‖ ^ 2 := by positivity
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, real_inner_comm] at hcomp
    have hμne : μ ≠ 0 := hμ.ne'
    have hexpand :
        μ / 2 * (‖w - x‖ ^ 2 + 2 * (μ⁻¹ * ⟪-gq x, w - x⟫) + (μ⁻¹) ^ 2 * ‖-gq x‖ ^ 2) =
          μ / 2 * ‖w - x‖ ^ 2 + ⟪-gq x, w - x⟫ + (2 * μ)⁻¹ * ‖-gq x‖ ^ 2 := by
      field_simp
    rw [hexpand] at hcomp
    simp only [Pi.neg_apply] at hlow ⊢
    have hmul : 2 * μ * (-q x - -q w) ≤ 2 * μ * ((2 * μ)⁻¹ * ‖-gq x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * μ : ℝ) ≠ 0), one_mul] at hmul

/-- **One-step suboptimality gap contraction for strongly concave smooth ascent.** For
`μ`-strongly concave (`0 < μ`), `L`-smooth `(q, gq)` with `gq w = 0`, and `0 ≤ η` with `η * L ≤ 1`,
`q w - q (v + η • gq v) ≤ (1 - η * μ) * (q w - q v)`. -/
theorem ascent_gap_contraction_of_strongConcaveOn {L μ η : ℝ} {q : E → ℝ} {gq : E → E} {w : E}
    (hq : StrongConcaveOn univ μ q) (hμ : 0 < μ) (hsmooth : HasLipschitzGrad L q gq)
    (hw : gq w = 0) (hη : 0 ≤ η) (hηL : η * L ≤ 1) (v : E) :
    q w - q (v + η • gq v) ≤ (1 - η * μ) * (q w - q v) := by
  have hpl := isPolyakLojasiewicz_neg_of_strongConcaveOn hq hμ hsmooth.hasFDerivAt hw
  have hpl_v : 2 * μ * (q w - q v) ≤ ‖gq v‖ ^ 2 := by
    have h := hpl.two_mul_sub_le_norm_sq v
    simp only [Pi.neg_apply, norm_neg] at h
    linarith
  have hasc := exact_ascent_step_ge hsmooth η v
  have hstep : η / 2 * ‖gq v‖ ^ 2 ≤ η * (2 - η * L) / 2 * ‖gq v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ‖gq v‖)
  nlinarith

private lemma ascent_fixed_of_gap_eq_zero {μ η : ℝ} {q : E → ℝ} {gq : E → E} {w : E}
    (hq : StrongConcaveOn univ μ q) (hμ : 0 < μ) (hmin : IsMinOn (-q) univ w)
    (hw : gq w = 0) {u : ℕ → E} {t : ℕ}
    (hu : ∀ k < t, u (k + 1) = u k + η • gq (u k)) (h0 : 0 = q w - q (u 0)) :
    ∀ k ≤ t, u k = w := by
  have hconv : StrongConvexOn univ μ (-q) := UniformConcaveOn.neg hq
  have hu0 : u 0 = w := by
    have hquad := hconv.half_mul_norm_sub_sq_le_of_isMin hmin (u 0)
    simp only [Pi.neg_apply] at hquad
    have hsq0 : ‖u 0 - w‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))
  intro k hk
  induction k with
  | zero => exact hu0
  | succ k ih => rw [hu k (by omega), ih (by omega), hw, smul_zero, add_zero]

/-- **Iterated suboptimality gap contraction for strongly concave smooth ascent.** Under the
hypotheses of `ascent_gap_contraction_of_strongConcaveOn`, any sequence satisfying
`u (k + 1) = u k + η • gq (u k)` for `k < t` obeys
`q w - q (u t) ≤ (1 - η * μ) ^ t * (q w - q (u 0))`. -/
theorem ascent_gap_iter_contraction_of_strongConcaveOn {L μ η : ℝ} {q : E → ℝ} {gq : E → E} {w : E}
    (hq : StrongConcaveOn univ μ q) (hμ : 0 < μ) (hsmooth : HasLipschitzGrad L q gq)
    (hw : gq w = 0) (hη : 0 ≤ η) (hηL : η * L ≤ 1) {u : ℕ → E} {t : ℕ}
    (hu : ∀ k < t, u (k + 1) = u k + η • gq (u k)) :
    q w - q (u t) ≤ (1 - η * μ) ^ t * (q w - q (u 0)) := by
  have hpl := isPolyakLojasiewicz_neg_of_strongConcaveOn hq hμ hsmooth.hasFDerivAt hw
  have hmin : IsMinOn (-q) univ w := fun y _ ↦ hpl.le_apply y
  have hnonneg : ∀ y : E, 0 ≤ q w - q y := fun y ↦ by
    have h := hpl.sub_nonneg y
    simp only [Pi.neg_apply] at h
    linarith
  rcases (hnonneg (u 0)).eq_or_lt with h0 | hpos
  · have hfixed := ascent_fixed_of_gap_eq_zero hq hμ hmin hw hu h0
    rw [hfixed t le_rfl, ← h0, sub_self, mul_zero]
  · have hstep1 := ascent_gap_contraction_of_strongConcaveOn hq hμ hsmooth hw hη hηL (u 0)
    have h1ημ : 0 ≤ 1 - η * μ :=
      nonneg_of_mul_nonneg_left ((hnonneg _).trans hstep1) hpos
    have hind : ∀ k ≤ t, q w - q (u k) ≤ (1 - η * μ) ^ k * (q w - q (u 0)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hu k (by omega), pow_succ', mul_assoc]
        exact (ascent_gap_contraction_of_strongConcaveOn hq hμ hsmooth hw hη hηL (u k)).trans
          (mul_le_mul_of_nonneg_left (ih (by omega)) h1ημ)
    exact hind t le_rfl

/-- **Squared-distance contraction for strongly concave smooth ascent.** For `μ`-strongly concave
(`0 < μ`), `L`-smooth `(q, gq)` with `gq w = 0`, `0 ≤ η`, and `η * L ≤ 1`,
`‖u t - w‖ ^ 2 ≤ (L / μ) * (1 - η * μ) ^ t * ‖u 0 - w‖ ^ 2`. -/
theorem ascent_norm_contraction_of_strongConcaveOn {L μ η : ℝ} {q : E → ℝ} {gq : E → E} {w : E}
    (hq : StrongConcaveOn univ μ q) (hμ : 0 < μ) (hsmooth : HasLipschitzGrad L q gq)
    (hw : gq w = 0) (hη : 0 ≤ η) (hηL : η * L ≤ 1) {u : ℕ → E} {t : ℕ}
    (hu : ∀ k < t, u (k + 1) = u k + η • gq (u k)) :
    ‖u t - w‖ ^ 2 ≤ (L / μ) * (1 - η * μ) ^ t * ‖u 0 - w‖ ^ 2 := by
  have hpl := isPolyakLojasiewicz_neg_of_strongConcaveOn hq hμ hsmooth.hasFDerivAt hw
  have hconv : StrongConvexOn univ μ (-q) := UniformConcaveOn.neg hq
  have hmin : IsMinOn (-q) univ w := fun y _ ↦ hpl.le_apply y
  have hnonneg : ∀ y : E, 0 ≤ q w - q y := fun y ↦ by
    have h := hpl.sub_nonneg y
    simp only [Pi.neg_apply] at h
    linarith
  rcases (hnonneg (u 0)).eq_or_lt with h0 | hpos
  · have hfixed := ascent_fixed_of_gap_eq_zero hq hμ hmin hw hu h0
    rw [hfixed t le_rfl, hfixed 0 (Nat.zero_le t), sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero]
  · have hstep1 := ascent_gap_contraction_of_strongConcaveOn hq hμ hsmooth hw hη hηL (u 0)
    have h1ημ : 0 ≤ 1 - η * μ :=
      nonneg_of_mul_nonneg_left ((hnonneg _).trans hstep1) hpos
    have hlow : μ / 2 * ‖u t - w‖ ^ 2 ≤ q w - q (u t) := by
      have h := hconv.half_mul_norm_sub_sq_le_of_isMin hmin (u t)
      simp only [Pi.neg_apply] at h
      linarith
    have hgap := ascent_gap_iter_contraction_of_strongConcaveOn hq hμ hsmooth hw hη hηL hu
    have hupp : q w - q (u 0) ≤ L / 2 * ‖u 0 - w‖ ^ 2 := by
      have h := hsmooth.neg.sub_le_half_mul_norm_sub_sq_of_isMin hmin (u 0)
      simp only [Pi.neg_apply] at h
      linarith
    have hcomb : μ / 2 * ‖u t - w‖ ^ 2 ≤
        (1 - η * μ) ^ t * (L / 2 * ‖u 0 - w‖ ^ 2) :=
      hlow.trans (hgap.trans (mul_le_mul_of_nonneg_left hupp (pow_nonneg h1ημ t)))
    have hμne : μ ≠ 0 := hμ.ne'
    have hscale : 2 / μ * (μ / 2 * ‖u t - w‖ ^ 2) ≤
        2 / μ * ((1 - η * μ) ^ t * (L / 2 * ‖u 0 - w‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcomb (by positivity)
    have hlhs : 2 / μ * (μ / 2 * ‖u t - w‖ ^ 2) = ‖u t - w‖ ^ 2 := by
      field_simp
    have hrhs : 2 / μ * ((1 - η * μ) ^ t * (L / 2 * ‖u 0 - w‖ ^ 2)) =
        L / μ * (1 - η * μ) ^ t * ‖u 0 - w‖ ^ 2 := by
      field_simp
    linarith

end InnerProduct

section ProximalAscent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Proximal-ascent Banach contraction bound.** If `g : E → E` is `Ly`-Lipschitz (`0 ≤ Ly`),
`0 < p`, `g w = p • (w - y)`, and `v (k + 1) = v k + p⁻¹ • (g (v k) - p • (v k - y))` for `k < t`,
then `‖v t - w‖ ≤ (Ly / p) ^ t * ‖v 0 - w‖`. When `Ly < p`, this gives geometric contraction with
factor `Ly / p ∈ [0, 1)`. -/
theorem banach_prox_ascent_norm_contraction {Ly p : ℝ} {g : E → E} {w y : E}
    (hLy : 0 ≤ Ly) (hp : 0 < p) (hlip : ∀ v₁ v₂, ‖g v₁ - g v₂‖ ≤ Ly * ‖v₁ - v₂‖)
    (hw : g w = p • (w - y)) {v : ℕ → E} {t : ℕ}
    (hv : ∀ k < t, v (k + 1) = v k + p⁻¹ • (g (v k) - p • (v k - y))) :
    ‖v t - w‖ ≤ (Ly / p) ^ t * ‖v 0 - w‖ := by
  have hpne : p ≠ 0 := hp.ne'
  have hstep : ∀ k < t, ‖v (k + 1) - w‖ ≤ (Ly / p) * ‖v k - w‖ := fun k hk ↦ by
    have hdiff : v (k + 1) - w = p⁻¹ • (g (v k) - g w) := by
      rw [hv k hk, smul_sub, smul_smul, inv_mul_cancel₀ hpne, one_smul, hw, smul_sub,
        smul_smul, inv_mul_cancel₀ hpne, one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le)]
    calc p⁻¹ * ‖g (v k) - g w‖
        ≤ p⁻¹ * (Ly * ‖v k - w‖) :=
          mul_le_mul_of_nonneg_left (hlip (v k) w) (inv_nonneg.2 hp.le)
      _ = (Ly / p) * ‖v k - w‖ := by ring
  have hind : ∀ k ≤ t, ‖v k - w‖ ≤ (Ly / p) ^ k * ‖v 0 - w‖ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hstep k (by omega)).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (div_nonneg hLy hp.le))
  exact hind t le_rfl

end ProximalAscent

section LogComplexity

/-- **Logarithmic iteration complexity for strict geometric decay.** For `0 < r < 1`, `0 < R`,
and `0 < δ`, if `Real.log (R / δ) / Real.log r⁻¹ ≤ T`, then `r ^ T * R ≤ δ`. -/
theorem pow_mul_le_of_log_ceil {r R δ : ℝ} {T : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hR : 0 < R) (hδ : 0 < δ)
    (hT : Real.log (R / δ) / Real.log r⁻¹ ≤ T) :
    r ^ T * R ≤ δ := by
  have hinv_gt : 1 < r⁻¹ := one_lt_inv_iff₀.2 ⟨hr0, hr1⟩
  have hlog_pos : 0 < Real.log r⁻¹ := Real.log_pos hinv_gt
  have hmul : Real.log (R / δ) ≤ (T : ℝ) * Real.log r⁻¹ :=
    (div_le_iff₀ hlog_pos).1 hT
  have hlog_pow : Real.log (r ^ T * R) ≤ Real.log δ := by
    rw [Real.log_mul (pow_pos hr0 T).ne' hR.ne', Real.log_pow]
    rw [Real.log_div hR.ne' hδ.ne', Real.log_inv] at hmul
    linarith
  exact (Real.log_le_log_iff (mul_pos (pow_pos hr0 T) hR) hδ).1 hlog_pow

/-- **Logarithmic iteration complexity for nonnegative contraction ratio `0 ≤ r < 1`.** Guards the
`r = 0` boundary via `1 ≤ T` (so `0 ^ T = 0`) and `R = 0` via `0 ≤ R`, avoiding Mathlib's totalized
value `Real.log 0 = 0`. -/
theorem pow_mul_le_of_nonneg_of_log_ceil {r R δ : ℝ} {T : ℕ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hR : 0 ≤ R) (hδ : 0 < δ) (hT1 : 1 ≤ T)
    (hT : 0 < r → 0 < R → Real.log (R / δ) / Real.log r⁻¹ ≤ T) :
    r ^ T * R ≤ δ := by
  rcases hr0.eq_or_lt with rfl | hrpos
  · rw [zero_pow (by omega : T ≠ 0), zero_mul]
    exact hδ.le
  · rcases hR.eq_or_lt with rfl | hRpos
    · rw [mul_zero]
      exact hδ.le
    · exact pow_mul_le_of_log_ceil hrpos hr1 hRpos hδ (hT hrpos hRpos)

end LogComplexity

end StronglyConcaveAscent

/-! ### Concrete `[Nontrivial]` non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive non-vacuity witness on any `[Nontrivial E]`: for `f x = ‖x‖ ^ 2 / 2` (`L = 1`,
`g = id`), exact gradient descent with step size `η = 1` converges to `0` in one step from any
nonzero point `x₀`, strictly decreasing `f`. -/
theorem exists_exact_descent_one_step_witness [Nontrivial E] :
    ∃ x₀ : E, x₀ ≠ 0 ∧
      HasLipschitzGrad 1 (fun x : E ↦ ‖x‖ ^ 2 / 2) id ∧
      x₀ - (1 : ℝ) • id x₀ = 0 ∧
      (fun x : E ↦ ‖x‖ ^ 2 / 2) (x₀ - (1 : ℝ) • id x₀) = 0 ∧
      0 < (fun x : E ↦ ‖x‖ ^ 2 / 2) x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  refine ⟨x₀, hx₀, hasLipschitzGrad_half_norm_sq, by simp, by simp, ?_⟩
  have hpos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  positivity

/-- Positive witness for strongly concave smooth ascent on any `[Nontrivial E]`: the quadratic
`q x = -(‖x‖ ^ 2 / 2)` is `1`-strongly concave and `1`-smooth with gradient `-id`, stationary at
`0`, satisfies the Polyak–Łojasiewicz inequality for `(-q, -(-id))`, and converges to `0` in one
ascent step at `η = 1`. -/
theorem exists_strongConcave_ascent_witness [Nontrivial E] :
    ∃ x₀ : E, x₀ ≠ 0 ∧
      StrongConcaveOn univ (1 : ℝ) (fun x : E ↦ -(‖x‖ ^ 2 / 2)) ∧
      HasLipschitzGrad 1 (fun x : E ↦ -(‖x‖ ^ 2 / 2)) (-id) ∧
      (-id : E → E) 0 = 0 ∧
      IsPolyakLojasiewicz 1 0 (fun x : E ↦ ‖x‖ ^ 2 / 2) id ∧
      x₀ + (1 : ℝ) • (-id : E → E) x₀ = 0 ∧
      -(‖x₀‖ ^ 2 / 2) < -(‖(0 : E)‖ ^ 2 / 2) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hsc : StrongConcaveOn univ (1 : ℝ) (fun x : E ↦ -(‖x‖ ^ 2 / 2)) := by
    rw [strongConcaveOn_iff_convex]
    have hzero : (fun x : E ↦ -(‖x‖ ^ 2 / 2) + 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext x
      ring
    rw [hzero]
    exact concaveOn_const 0 convex_univ
  have hsm : HasLipschitzGrad 1 (fun x : E ↦ -(‖x‖ ^ 2 / 2)) (-id) :=
    hasLipschitzGrad_half_norm_sq.neg
  have hpl_raw := isPolyakLojasiewicz_neg_of_strongConcaveOn hsc one_pos hsm.hasFDerivAt
    (by simp : (-id : E → E) 0 = 0)
  have hpl : IsPolyakLojasiewicz 1 0 (fun x : E ↦ ‖x‖ ^ 2 / 2) id := by
    convert hpl_raw using 1
    · simp
    · ext x; simp
    · ext x; simp
  refine ⟨x₀, hx₀, hsc, hsm, by simp, hpl, by simp [add_neg_cancel], ?_⟩
  have hpos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  simp only [norm_zero, zero_pow two_ne_zero, zero_div, neg_zero]
  linarith [sq_pos_of_pos hpos]

/-- **Sharpness counterexample (`η > 2 / L`).** On any `[Nontrivial E]`, taking
`f x = ‖x‖ ^ 2 / 2` (`L = 1`, `g = id`) with step size `η = 3 > 2 / 1` produces iterates
`z (k + 1) = z k - 3 • z k = -2 • z k` satisfying `‖z k‖ = 2 ^ k * ‖z 0‖`, so both `‖z k‖` and
`f (z k)` diverge above every real bound `M` when `z 0 ≠ 0`. -/
theorem exact_descent_diverge_of_large_stepsize [Nontrivial E] :
    ∃ z : ℕ → E, z 0 ≠ 0 ∧
      HasLipschitzGrad 1 (fun x : E ↦ ‖x‖ ^ 2 / 2) id ∧
      (∀ k : ℕ, z (k + 1) = z k - (3 : ℝ) • id (z k)) ∧
      (∀ k : ℕ, ‖z k‖ = 2 ^ k * ‖z 0‖) ∧
      (∀ M : ℝ, ∃ k : ℕ, M < ‖z k‖ ∧ M < ‖z k‖ ^ 2 / 2) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let z : ℕ → E := fun k ↦ ((-2 : ℝ) ^ k) • x₀
  have hz0 : z 0 = x₀ := by simp [z]
  have hrec : ∀ k : ℕ, z (k + 1) = z k - (3 : ℝ) • id (z k) := fun k ↦ by
    simp only [z, id_eq, smul_smul, pow_succ']
    rw [← sub_smul]
    congr 1
    ring
  have hnorm : ∀ k : ℕ, ‖z k‖ = 2 ^ k * ‖z 0‖ := fun k ↦ by
    simp only [z, hz0, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, Nat.abs_ofNat]
  refine ⟨z, by rwa [hz0], hasLipschitzGrad_half_norm_sq, hrec, hnorm, fun M ↦ ?_⟩
  have hxpos : 0 < ‖z 0‖ := norm_pos_iff.2 (by rwa [hz0])
  have hfxpos : 0 < ‖z 0‖ ^ 2 / 2 := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (M / ‖z 0‖)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (M / (‖z 0‖ ^ 2 / 2))
  let k := max n₁ n₂
  refine ⟨k, ?_, ?_⟩
  · rw [hnorm k]
    have hlt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hn1_le : (n₁ : ℝ) ≤ k := by exact_mod_cast le_max_left n₁ n₂
    have h1 : M / ‖z 0‖ < 2 ^ k := hn₁.trans (lt_of_le_of_lt hn1_le hlt)
    exact (div_lt_iff₀ hxpos).1 h1
  · rw [hnorm k, mul_pow]
    have hlt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hpow : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hn2_le : (n₂ : ℝ) ≤ k := by exact_mod_cast le_max_right n₁ n₂
    have h2 : M / (‖z 0‖ ^ 2 / 2) < ((2 : ℝ) ^ k) ^ 2 :=
      hn₂.trans ((hn2_le.trans_lt hlt).trans_le hpow)
    have hmul := (div_lt_iff₀ hfxpos).1 h2
    linarith

/-- Sharpness counterexample for `conditional_monotone_inexact_step`: when `‖g' - g x‖ > ‖g x‖`,
the inexact `L⁻¹`-step can strictly increase `f`. -/
theorem not_conditional_monotone_of_error_gt_grad [Nontrivial E] :
    ∃ g' : E,
      HasLipschitzGrad 1 (fun x : E ↦ ‖x‖ ^ 2 / 2) id ∧
      ‖id (0 : E)‖ < ‖g' - id (0 : E)‖ ∧
      (fun x : E ↦ ‖x‖ ^ 2 / 2) (0 : E) <
        (fun x : E ↦ ‖x‖ ^ 2 / 2) ((0 : E) - (1 : ℝ)⁻¹ • g') := by
  obtain ⟨g', hg'⟩ := exists_ne (0 : E)
  refine ⟨g', hasLipschitzGrad_half_norm_sq, ?_, ?_⟩
  · simpa [norm_pos_iff] using hg'
  · simp only [norm_zero, zero_pow two_ne_zero, zero_div, inv_one, one_smul, zero_sub, norm_neg]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.2 hg')) two_pos

/-- Sharpness witness for `pow_mul_le_of_log_ceil` at `r = 0, T = 0`: the totalized formula
`Real.log (2 / 1) / Real.log 0⁻¹ ≤ 0` holds vacuously via `Real.log 0 = 0`, yet `0 ^ 0 * 2 > 1`. -/
theorem not_pow_mul_le_of_zero_ratio_zero_steps :
    Real.log ((2 : ℝ) / 1) / Real.log (0 : ℝ)⁻¹ ≤ (0 : ℕ) ∧
      ¬ ((0 : ℝ) ^ (0 : ℕ) * 2 ≤ 1) := by
  refine ⟨?_, by norm_num⟩
  simp [inv_zero, Real.log_zero, div_zero]

end Witnesses

end Optimization

end
