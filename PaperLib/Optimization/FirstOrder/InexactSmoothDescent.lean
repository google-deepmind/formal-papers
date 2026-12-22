/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Inexact Smooth Gradient Descent and Finite-Time Stationarity Bounds

First-order convergence theory for gradient descent with additive gradient errors on real inner
product spaces under coordinate-free `L`-smoothness (`TauCeti.HasLipschitzGrad`):

1. **Inexact gradient descent trajectories**: the recursive sequence `Optimization.inexactGradSeq`
   defined by `x_{t + 1} = x_t - η • (g (x_t) + e_t)` and the trajectory predicate
   `Optimization.IsInexactGradDescentSeq`, with full unfolding, step-zero, shift, and trajectory
   identification APIs.
2. **One-step descent with additive gradient errors**: the general quadratic expansion
   `Optimization.apply_sub_smul_add_le` and exact identity
   `Optimization.apply_sub_smul_add_le_exact`, stepsize bounds for `0 ≤ η` with `η * L ≤ 1`
   (`Optimization.apply_inexactGrad_sub_le_of_mul_le_one`) and `L * η < 2`
   (`Optimization.apply_inexactGrad_sub_le_of_mul_lt_two`), cross-term cancellation at `η = L⁻¹`
   (`Optimization.apply_inexactGrad_sub_le`), and conditional monotonicity
   (`Optimization.monotone_inexactGrad_sub_of_norm_le`).
3. **Finite-time telescoping and stationarity rates**: telescoping squared gradient norm bounds
   (`Optimization.sum_sq_norm_grad_le_add_sum_sq_err`,
   `Optimization.sum_sq_norm_grad_le_of_inexactGrad`,
   `Optimization.sum_sq_norm_grad_le_of_inexactGrad_step`), lower-bounded variants
   (`Optimization.sum_sq_norm_grad_le_of_bddBelow`), average squared gradient norm bounds
   (`Optimization.avg_sq_norm_grad_le_of_inexactGrad`), and minimum squared gradient norm
   existence (`Optimization.exists_sq_norm_grad_le_of_inexactGrad`).
4. **Positive and sharpness witnesses on `ℝ`**: exact one-step convergence and bound attainment
   for `t ↦ t ^ 2 / 2` with zero error `e t = 0`, contrasted with persistent stalling and strict
   ascent under constant unit error `e t = 1`.

## Main declarations

- **Sequences & predicates**: `Optimization.inexactGradSeq`, `Optimization.inexactGradSeq_def`,
  `Optimization.inexactGradSeq_zero`, `Optimization.inexactGradSeq_succ`,
  `Optimization.inexactGradSeq_zero_step`, `Optimization.inexactGradSeq_add`,
  `Optimization.IsInexactGradDescentSeq`, `Optimization.isInexactGradDescentSeq_def`,
  `Optimization.isInexactGradDescentSeq_iff`,
  `Optimization.isInexactGradDescentSeq_inexactGradSeq`,
  `Optimization.IsInexactGradDescentSeq.step`,
  `Optimization.eq_inexactGradSeq_of_isInexactGradDescentSeq`,
  `Optimization.isInexactGradDescentSeq_iff_eq_inexactGradSeq`,
  `Optimization.eq_inexactGradSeq_of_lt`.
- **One-step descent**: `Optimization.apply_sub_smul_add_le`,
  `Optimization.apply_sub_smul_add_le_exact`,
  `Optimization.apply_inexactGrad_sub_le_of_mul_le_one`,
  `Optimization.apply_inexactGrad_sub_le_of_mul_lt_two`,
  `Optimization.apply_inexactGrad_sub_le`,
  `Optimization.monotone_inexactGrad_sub_of_norm_le`.
- **Finite-time stationarity bounds**: `Optimization.sum_sq_norm_grad_le_add_sum_sq_err`,
  `Optimization.sum_sq_norm_grad_le_of_inexactGrad`,
  `Optimization.sum_sq_norm_grad_le_of_inexactGrad_step`,
  `Optimization.sum_sq_norm_grad_le_of_bddBelow`,
  `Optimization.avg_sq_norm_grad_le_of_inexactGrad`,
  `Optimization.exists_sq_norm_grad_le_of_inexactGrad`,
  `Optimization.IsInexactGradDescentSeq.sum_sq_norm_grad_le`,
  `Optimization.IsInexactGradDescentSeq.sum_sq_norm_grad_le_of_bddBelow`,
  `Optimization.IsInexactGradDescentSeq.avg_sq_norm_grad_le`,
  `Optimization.IsInexactGradDescentSeq.exists_sq_norm_grad_le`.
- **Witnesses**: `Optimization.hasLipschitzGrad_half_sq_real`,
  `Optimization.inexactGradSeq_half_sq_zero_err`,
  `Optimization.inexactGradSeq_half_sq_const_err`,
  `Optimization.exists_inexactGrad_half_sq_witness`,
  `Optimization.inexactGradSeq_half_sq_sharp_witness`.

## References

* Xian Yu, Minheng Xiao, Lei Ying, *On the Approximation and Convergence of Distributional
  Policy Gradient Algorithms for Risk-Sensitive Reinforcement Learning*, arXiv:2405.14749 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Finset TauCeti
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Inexact gradient descent sequences and trajectory predicate -/

section SequenceDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Inexact gradient descent iterate sequence `x_{t + 1} = x_t - η • (g (x_t) + e_t)`
starting from `x₀`, with gradient map `g`, additive error sequence `e`, and step size `η`. -/
def inexactGradSeq (g : E → E) (e : ℕ → E) (η : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => inexactGradSeq g e η x₀ t - η • (g (inexactGradSeq g e η x₀ t) + e t)

/-- Defining stepwise equation for `Optimization.inexactGradSeq`. -/
theorem inexactGradSeq_def (g : E → E) (e : ℕ → E) (η : ℝ) (x₀ : E) :
    ∀ t : ℕ,
      inexactGradSeq g e η x₀ t =
        match t with
        | 0 => x₀
        | m + 1 => inexactGradSeq g e η x₀ m - η • (g (inexactGradSeq g e η x₀ m) + e m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial iterate of `Optimization.inexactGradSeq` at index `0`. -/
@[simp, grind =]
theorem inexactGradSeq_zero (g : E → E) (e : ℕ → E) (η : ℝ) (x₀ : E) :
    inexactGradSeq g e η x₀ 0 = x₀ :=
  (rfl)

/-- Recursive update of `Optimization.inexactGradSeq` at index `t + 1`. -/
@[simp, grind =]
theorem inexactGradSeq_succ (g : E → E) (e : ℕ → E) (η : ℝ) (x₀ : E) (t : ℕ) :
    inexactGradSeq g e η x₀ (t + 1) =
      inexactGradSeq g e η x₀ t - η • (g (inexactGradSeq g e η x₀ t) + e t) :=
  (rfl)

/-- At step size `η = 0`, `inexactGradSeq` remains fixed at the initial point `x₀`. -/
theorem inexactGradSeq_zero_step (g : E → E) (e : ℕ → E) (x₀ : E) (t : ℕ) :
    inexactGradSeq g e 0 x₀ t = x₀ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Time-shift composition identity for `Optimization.inexactGradSeq`. -/
theorem inexactGradSeq_add (g : E → E) (e : ℕ → E) (η : ℝ) (x₀ : E) (m n : ℕ) :
    inexactGradSeq g e η x₀ (m + n) =
      inexactGradSeq g (fun k ↦ e (m + k)) η (inexactGradSeq g e η x₀ m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, inexactGradSeq_succ, inexactGradSeq_succ, ih]

/-- Trajectory predicate stating that `x : ℕ → E` satisfies the inexact gradient descent
recurrence `x (t + 1) = x t - η • (g (x t) + e t)` for all `t : ℕ`. -/
def IsInexactGradDescentSeq (g : E → E) (e : ℕ → E) (η : ℝ) (x : ℕ → E) : Prop :=
  ∀ t : ℕ, x (t + 1) = x t - η • (g (x t) + e t)

/-- Definitional equality for `Optimization.IsInexactGradDescentSeq`. -/
theorem isInexactGradDescentSeq_def (g : E → E) (e : ℕ → E) (η : ℝ) (x : ℕ → E) :
    IsInexactGradDescentSeq g e η x =
      ∀ t : ℕ, x (t + 1) = x t - η • (g (x t) + e t) :=
  (rfl)

/-- Characterization of `Optimization.IsInexactGradDescentSeq`. -/
@[simp, grind =]
theorem isInexactGradDescentSeq_iff {g : E → E} {e : ℕ → E} {η : ℝ} {x : ℕ → E} :
    IsInexactGradDescentSeq g e η x ↔
      ∀ t : ℕ, x (t + 1) = x t - η • (g (x t) + e t) :=
  Iff.rfl

/-- The canonical sequence `inexactGradSeq g e η x₀` satisfies `IsInexactGradDescentSeq`. -/
@[grind =]
theorem isInexactGradDescentSeq_inexactGradSeq (g : E → E) (e : ℕ → E) (η : ℝ) (x₀ : E) :
    IsInexactGradDescentSeq g e η (inexactGradSeq g e η x₀) :=
  fun _ ↦ rfl

/-- One-step update extracted from `Optimization.IsInexactGradDescentSeq`. -/
theorem IsInexactGradDescentSeq.step {g : E → E} {e : ℕ → E} {η : ℝ} {x : ℕ → E}
    (hx : IsInexactGradDescentSeq g e η x) (t : ℕ) :
    x (t + 1) = x t - η • (g (x t) + e t) :=
  hx t

/-- Every sequence satisfying `IsInexactGradDescentSeq g e η x` coincides pointwise with
`inexactGradSeq g e η (x 0)`. -/
theorem eq_inexactGradSeq_of_isInexactGradDescentSeq {g : E → E} {e : ℕ → E} {η : ℝ}
    {x : ℕ → E} (hx : IsInexactGradDescentSeq g e η x) (t : ℕ) :
    x t = inexactGradSeq g e η (x 0) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hx.step t, ih, inexactGradSeq_succ]

/-- Equivalence between `IsInexactGradDescentSeq g e η x` and global equality with
`inexactGradSeq g e η (x 0)`. -/
theorem isInexactGradDescentSeq_iff_eq_inexactGradSeq {g : E → E} {e : ℕ → E} {η : ℝ}
    {x : ℕ → E} :
    IsInexactGradDescentSeq g e η x ↔ ∀ t : ℕ, x t = inexactGradSeq g e η (x 0) t := by
  refine ⟨eq_inexactGradSeq_of_isInexactGradDescentSeq, fun heq t ↦ ?_⟩
  rw [heq (t + 1), heq t, inexactGradSeq_succ]

/-- Any finite-horizon sequence satisfying `x (t + 1) = x t - η • (g (x t) + e t)` for all
`t < T` matches `inexactGradSeq g e η (x 0)` at every index `t ≤ T`. -/
theorem eq_inexactGradSeq_of_lt {g : E → E} {e : ℕ → E} {η : ℝ} {x : ℕ → E} {T : ℕ}
    (hx : ∀ t < T, x (t + 1) = x t - η • (g (x t) + e t)) {t : ℕ} (ht : t ≤ T) :
    x t = inexactGradSeq g e η (x 0) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hx t (by omega), ih (by omega), inexactGradSeq_succ]

end SequenceDefs

/-! ### One-step smooth descent with additive gradient errors -/

section OneStepDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General one-step quadratic upper bound for an inexact gradient step `x - η • (g x + e)`
under `TauCeti.HasLipschitzGrad L f g`, exposing the cross term `η * (L * η - 1) * ⟪g x, e⟫`. -/
theorem apply_sub_smul_add_le {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (η : ℝ) (x e : E) :
    f (x - η • (g x + e)) ≤
      f x - η * (2 - L * η) / 2 * ‖g x‖ ^ 2 + η * (L * η - 1) * ⟪g x, e⟫ +
        L * η ^ 2 / 2 * ‖e‖ ^ 2 := by
  have hq := h.apply_le_add_inner_add_div_norm_sq x (x - η • (g x + e))
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_add_sq_real] at hq
  linarith

/-- Exact one-step quadratic upper bound in completed-square form:
`f (x - η • (g x + e)) ≤ f x - η / 2 * ‖g x‖ ^ 2 + η / 2 * ‖e‖ ^ 2 -`
`η * (1 - L * η) / 2 * ‖g x + e‖ ^ 2`. -/
theorem apply_sub_smul_add_le_exact {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (η : ℝ) (x e : E) :
    f (x - η • (g x + e)) ≤
      f x - η / 2 * ‖g x‖ ^ 2 + η / 2 * ‖e‖ ^ 2 -
        η * (1 - L * η) / 2 * ‖g x + e‖ ^ 2 := by
  have hq := apply_sub_smul_add_le h η x e
  have hsq : ‖g x + e‖ ^ 2 = ‖g x‖ ^ 2 + 2 * ⟪g x, e⟫ + ‖e‖ ^ 2 := norm_add_sq_real (g x) e
  have hid :
      f x - η * (2 - L * η) / 2 * ‖g x‖ ^ 2 + η * (L * η - 1) * ⟪g x, e⟫ +
          L * η ^ 2 / 2 * ‖e‖ ^ 2 =
        f x - η / 2 * ‖g x‖ ^ 2 + η / 2 * ‖e‖ ^ 2 -
          η * (1 - L * η) / 2 * (‖g x‖ ^ 2 + 2 * ⟪g x, e⟫ + ‖e‖ ^ 2) := by
    ring
  rw [← hsq] at hid
  linarith

/-- One-step inexact descent bound for any step size `0 ≤ η` satisfying `η * L ≤ 1`:
`f (x - η • (g x + e)) ≤ f x - η / 2 * ‖g x‖ ^ 2 + η / 2 * ‖e‖ ^ 2`. -/
theorem apply_inexactGrad_sub_le_of_mul_le_one {L η : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hη : 0 ≤ η) (hηL : η * L ≤ 1) (x e : E) :
    f (x - η • (g x + e)) ≤ f x - η / 2 * ‖g x‖ ^ 2 + η / 2 * ‖e‖ ^ 2 := by
  have hq := apply_sub_smul_add_le_exact h η x e
  have h1 : 0 ≤ 1 - L * η := by linarith
  have hrem : 0 ≤ η * (1 - L * η) / 2 * ‖g x + e‖ ^ 2 := by positivity
  linarith

/-- One-step inexact descent bound across the full stability range `0 ≤ η`, `L * η < 2`:
`f (x - η • (g x + e)) ≤ f x - η * (2 - L * η) / 4 * ‖g x‖ ^ 2 +`
`(L * η ^ 2 / 2 + η * (L * η - 1) ^ 2 / (2 - L * η)) * ‖e‖ ^ 2`. -/
theorem apply_inexactGrad_sub_le_of_mul_lt_two {L η : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hη : 0 ≤ η) (hηL : L * η < 2) (x e : E) :
    f (x - η • (g x + e)) ≤
      f x - η * (2 - L * η) / 4 * ‖g x‖ ^ 2 +
        (L * η ^ 2 / 2 + η * (L * η - 1) ^ 2 / (2 - L * η)) * ‖e‖ ^ 2 := by
  have hq := apply_sub_smul_add_le h η x e
  have h2 : 0 < 2 - L * η := sub_pos.2 hηL
  have hsq : 0 ≤ ‖((2 - L * η) / 2) • g x - (L * η - 1) • e‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs] at hsq
  have hscaled :
      0 ≤ η / (2 - L * η) *
        (((2 - L * η) / 2) ^ 2 * ‖g x‖ ^ 2 -
          2 * ((2 - L * η) / 2 * ((L * η - 1) * ⟪g x, e⟫)) +
          (L * η - 1) ^ 2 * ‖e‖ ^ 2) :=
    mul_nonneg (div_nonneg hη h2.le) hsq
  have ha : η / (2 - L * η) * (((2 - L * η) / 2) ^ 2 * ‖g x‖ ^ 2) =
      η * (2 - L * η) / 4 * ‖g x‖ ^ 2 := by
    field_simp [h2.ne']
    ring
  have hb : η / (2 - L * η) * (2 * ((2 - L * η) / 2 * ((L * η - 1) * ⟪g x, e⟫))) =
      η * (L * η - 1) * ⟪g x, e⟫ := by
    rw [show η / (2 - L * η) * (2 * ((2 - L * η) / 2 * ((L * η - 1) * ⟪g x, e⟫))) =
        ((2 - L * η) / (2 - L * η)) * (η * (L * η - 1) * ⟪g x, e⟫) by ring,
      div_self h2.ne', one_mul]
  have hc : η / (2 - L * η) * ((L * η - 1) ^ 2 * ‖e‖ ^ 2) =
      η * (L * η - 1) ^ 2 / (2 - L * η) * ‖e‖ ^ 2 := by
    ring
  rw [mul_add, mul_sub, ha, hb, hc] at hscaled
  have hcomb :
      f (x - η • (g x + e)) ≤
        f x - η * (2 - L * η) / 2 * ‖g x‖ ^ 2 + η * (L * η - 1) * ⟪g x, e⟫ +
          L * η ^ 2 / 2 * ‖e‖ ^ 2 +
          (η * (2 - L * η) / 4 * ‖g x‖ ^ 2 - η * (L * η - 1) * ⟪g x, e⟫ +
            η * (L * η - 1) ^ 2 / (2 - L * η) * ‖e‖ ^ 2) := by
    linarith
  have hrhs :
      f x - η * (2 - L * η) / 2 * ‖g x‖ ^ 2 + η * (L * η - 1) * ⟪g x, e⟫ +
          L * η ^ 2 / 2 * ‖e‖ ^ 2 +
          (η * (2 - L * η) / 4 * ‖g x‖ ^ 2 - η * (L * η - 1) * ⟪g x, e⟫ +
            η * (L * η - 1) ^ 2 / (2 - L * η) * ‖e‖ ^ 2) =
        f x - η * (2 - L * η) / 4 * ‖g x‖ ^ 2 +
          (L * η ^ 2 / 2 + η * (L * η - 1) ^ 2 / (2 - L * η)) * ‖e‖ ^ 2 := by
    ring
  rwa [hrhs] at hcomb

/-- **One-step inexact smooth descent lemma at step size `L⁻¹`**: for `0 < L` and an
`L`-smooth pair `(f, g)`, the cross term `⟪g x, e⟫` cancels identically and yields
`f (x - L⁻¹ • (g x + e)) ≤ f x - (2 * L)⁻¹ * ‖g x‖ ^ 2 + (2 * L)⁻¹ * ‖e‖ ^ 2`. -/
theorem apply_inexactGrad_sub_le {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) (x e : E) :
    f (x - L⁻¹ • (g x + e)) ≤ f x - (2 * L)⁻¹ * ‖g x‖ ^ 2 + (2 * L)⁻¹ * ‖e‖ ^ 2 := by
  have hq := apply_sub_smul_add_le h L⁻¹ x e
  have hLne : L ≠ 0 := hL.ne'
  have hc1 : L⁻¹ * (2 - L * L⁻¹) / 2 = (2 * L)⁻¹ := by field_simp; ring
  have hc2 : L⁻¹ * (L * L⁻¹ - 1) = 0 := by field_simp; ring
  have hc3 : L * L⁻¹ ^ 2 / 2 = (2 * L)⁻¹ := by field_simp
  rw [hc1, hc2, hc3, zero_mul, add_zero] at hq
  exact hq

/-- Conditional monotonicity of an inexact gradient step: whenever `0 ≤ η`, `η * L ≤ 1`, and
`‖e‖ ≤ ‖g x‖`, the objective does not increase (`f (x - η • (g x + e)) ≤ f x`). -/
theorem monotone_inexactGrad_sub_of_norm_le {L η : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hη : 0 ≤ η) (hηL : η * L ≤ 1) {x e : E}
    (he : ‖e‖ ≤ ‖g x‖) : f (x - η • (g x + e)) ≤ f x := by
  have hq := apply_inexactGrad_sub_le_of_mul_le_one h hη hηL x e
  have hsq : ‖e‖ ^ 2 ≤ ‖g x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg e) he 2
  nlinarith

end OneStepDescent

/-! ### Finite-time telescoping, average, and minimum gradient norm bounds -/

section Telescoping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_mem_range_le_of_sum_le {a : ℕ → ℝ} {T : ℕ} {B : ℝ} (hT : 0 < T)
    (hsum : ∑ t ∈ range T, a t ≤ (T : ℝ) * B) :
    ∃ t ∈ range T, a t ≤ B := by
  by_contra h
  push Not at h
  have hlt : ∑ t ∈ range T, B < ∑ t ∈ range T, a t :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hT.ne') h
  simp only [sum_const, card_range, nsmul_eq_mul] at hlt
  linarith

/-- Telescoping squared gradient norm bound with exact per-step squared errors: for `0 < L` and
`x (t + 1) = x t - L⁻¹ • (g (x t) + e t)` (`t < T`),
`∑ t ∈ Finset.range T, ‖g (x t)‖ ^ 2 ≤ 2 * L * (f (x 0) - f (x T)) +`
`∑ t ∈ Finset.range T, ‖e t‖ ^ 2`. -/
theorem sum_sq_norm_grad_le_add_sum_sq_err {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) {e x : ℕ → E} {T : ℕ}
    (hx : ∀ t < T, x (t + 1) = x t - L⁻¹ • (g (x t) + e t)) :
    ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤
      2 * L * (f (x 0) - f (x T)) + ∑ t ∈ range T, ‖e t‖ ^ 2 := by
  have hsum :
      ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤
        ∑ t ∈ range T, (2 * L * (f (x t) - f (x (t + 1))) + ‖e t‖ ^ 2) := by
    refine sum_le_sum fun t ht ↦ ?_
    have hstep := apply_inexactGrad_sub_le h hL (x t) (e t)
    rw [← hx t (mem_range.1 ht)] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 2 * L by positivity)
    have hcancel : (2 * L) * (2 * L)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have h1 :
        2 * L * (f (x t) - (2 * L)⁻¹ * ‖g (x t)‖ ^ 2 + (2 * L)⁻¹ * ‖e t‖ ^ 2) =
          2 * L * f (x t) - ‖g (x t)‖ ^ 2 + ‖e t‖ ^ 2 := by
      calc 2 * L * (f (x t) - (2 * L)⁻¹ * ‖g (x t)‖ ^ 2 + (2 * L)⁻¹ * ‖e t‖ ^ 2)
          = 2 * L * f (x t) - ((2 * L) * (2 * L)⁻¹) * ‖g (x t)‖ ^ 2 +
              ((2 * L) * (2 * L)⁻¹) * ‖e t‖ ^ 2 := by ring
        _ = 2 * L * f (x t) - ‖g (x t)‖ ^ 2 + ‖e t‖ ^ 2 := by rw [hcancel, one_mul, one_mul]
    linarith
  rw [sum_add_distrib, ← mul_sum, sum_range_sub' (fun t ↦ f (x t)) T] at hsum
  exact hsum

/-- Telescoping finite-time squared gradient norm bound for inexact gradient descent at step size
`L⁻¹` with uniformly bounded errors `‖e t‖ ≤ C` (`t < T`):
`∑ t ∈ Finset.range T, ‖g (x t)‖ ^ 2 ≤ 2 * L * (f (x 0) - f (x T)) + T * C ^ 2`. -/
theorem sum_sq_norm_grad_le_of_inexactGrad {L C : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) {e x : ℕ → E} {T : ℕ}
    (he : ∀ t < T, ‖e t‖ ≤ C)
    (hx : ∀ t < T, x (t + 1) = x t - L⁻¹ • (g (x t) + e t)) :
    ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤ 2 * L * (f (x 0) - f (x T)) + (T : ℝ) * C ^ 2 := by
  have herr : ∑ t ∈ range T, ‖e t‖ ^ 2 ≤ (T : ℝ) * C ^ 2 := by
    calc ∑ t ∈ range T, ‖e t‖ ^ 2 ≤ ∑ _t ∈ range T, C ^ 2 :=
          sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (he t (mem_range.1 ht)) 2
      _ = (T : ℝ) * C ^ 2 := by simp [nsmul_eq_mul]
  exact (sum_sq_norm_grad_le_add_sum_sq_err h hL hx).trans (by linarith)

/-- General-stepsize telescoping finite-time squared gradient norm bound for `0 < η`, `η * L ≤ 1`,
and uniformly bounded errors `‖e t‖ ≤ C` (`t < T`):
`∑ t ∈ Finset.range T, ‖g (x t)‖ ^ 2 ≤ 2 / η * (f (x 0) - f (x T)) + T * C ^ 2`. -/
theorem sum_sq_norm_grad_le_of_inexactGrad_step {L η C : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hη : 0 < η) (hηL : η * L ≤ 1) {e x : ℕ → E} {T : ℕ}
    (he : ∀ t < T, ‖e t‖ ≤ C)
    (hx : ∀ t < T, x (t + 1) = x t - η • (g (x t) + e t)) :
    ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤ 2 / η * (f (x 0) - f (x T)) + (T : ℝ) * C ^ 2 := by
  have hsum :
      ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤
        ∑ t ∈ range T, (2 / η * (f (x t) - f (x (t + 1))) + C ^ 2) := by
    refine sum_le_sum fun t ht ↦ ?_
    have htT : t < T := mem_range.1 ht
    have hstep := apply_inexactGrad_sub_le_of_mul_le_one h hη.le hηL (x t) (e t)
    rw [← hx t htT] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 2 / η by positivity)
    have h1 : 2 / η * (f (x t) - η / 2 * ‖g (x t)‖ ^ 2 + η / 2 * ‖e t‖ ^ 2) =
        2 / η * f (x t) - ‖g (x t)‖ ^ 2 + ‖e t‖ ^ 2 := by
      field_simp [hη.ne']
    have hesq : ‖e t‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (he t htT) 2
    linarith
  rw [sum_add_distrib, ← mul_sum, sum_range_sub' (fun t ↦ f (x t)) T, sum_const, card_range,
    nsmul_eq_mul] at hsum
  exact hsum

/-- Lower-bounded telescoping finite-time squared gradient norm bound: if `fStar ≤ f u` for all
`u : E`, `0 < L`, `‖e t‖ ≤ C`, and `x (t + 1) = x t - L⁻¹ • (g (x t) + e t)` for all `t < T`, then
`∑ t ∈ Finset.range T, ‖g (x t)‖ ^ 2 ≤ 2 * L * (f (x 0) - fStar) + T * C ^ 2`. -/
theorem sum_sq_norm_grad_le_of_bddBelow {L C fStar : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) {e x : ℕ → E} {T : ℕ}
    (hfStar : ∀ u : E, fStar ≤ f u) (he : ∀ t < T, ‖e t‖ ≤ C)
    (hx : ∀ t < T, x (t + 1) = x t - L⁻¹ • (g (x t) + e t)) :
    ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤ 2 * L * (f (x 0) - fStar) + (T : ℝ) * C ^ 2 := by
  have hsum := sum_sq_norm_grad_le_of_inexactGrad h hL he hx
  have hlow : fStar ≤ f (x T) := hfStar (x T)
  nlinarith

/-- Average squared gradient norm bound over `0 ≤ t < T` (`0 < T`) for inexact gradient descent
at step size `L⁻¹`:
`(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖g (x t)‖ ^ 2 ≤ 2 * L * (f (x 0) - fStar) / T + C ^ 2`. -/
theorem avg_sq_norm_grad_le_of_inexactGrad {L C fStar : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) {e x : ℕ → E} {T : ℕ} (hT : 0 < T)
    (hfStar : ∀ u : E, fStar ≤ f u) (he : ∀ t < T, ‖e t‖ ≤ C)
    (hx : ∀ t < T, x (t + 1) = x t - L⁻¹ • (g (x t) + e t)) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤
      2 * L * (f (x 0) - fStar) / T + C ^ 2 := by
  have hsum := sum_sq_norm_grad_le_of_bddBelow h hL hfStar he hx
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hTpos.le)
  have hid :
      (T : ℝ)⁻¹ * (2 * L * (f (x 0) - fStar) + (T : ℝ) * C ^ 2) =
        2 * L * (f (x 0) - fStar) / T + C ^ 2 := by
    field_simp [hTpos.ne']
  rwa [hid] at hmul

/-- Minimum squared gradient norm existence over `0 ≤ t < T` (`0 < T`) for inexact gradient
descent at step size `L⁻¹`:
`∃ t ∈ Finset.range T, ‖g (x t)‖ ^ 2 ≤ 2 * L * (f (x 0) - fStar) / T + C ^ 2`. -/
theorem exists_sq_norm_grad_le_of_inexactGrad {L C fStar : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hL : 0 < L) {e x : ℕ → E} {T : ℕ} (hT : 0 < T)
    (hfStar : ∀ u : E, fStar ≤ f u) (he : ∀ t < T, ‖e t‖ ≤ C)
    (hx : ∀ t < T, x (t + 1) = x t - L⁻¹ • (g (x t) + e t)) :
    ∃ t ∈ range T, ‖g (x t)‖ ^ 2 ≤ 2 * L * (f (x 0) - fStar) / T + C ^ 2 := by
  have havg := avg_sq_norm_grad_le_of_inexactGrad h hL hT hfStar he hx
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hmul := mul_le_mul_of_nonneg_left havg hTpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hTpos.ne', one_mul] at hmul
  exact exists_mem_range_le_of_sum_le hT hmul

/-- Telescoping squared gradient norm bound along a global `IsInexactGradDescentSeq`. -/
theorem IsInexactGradDescentSeq.sum_sq_norm_grad_le {L C : ℝ} {f : E → ℝ} {g : E → E}
    {e x : ℕ → E} (hx : IsInexactGradDescentSeq g e L⁻¹ x) (h : HasLipschitzGrad L f g)
    (hL : 0 < L) {T : ℕ} (he : ∀ t < T, ‖e t‖ ≤ C) :
    ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤ 2 * L * (f (x 0) - f (x T)) + (T : ℝ) * C ^ 2 :=
  Optimization.sum_sq_norm_grad_le_of_inexactGrad h hL he fun t _ ↦ hx.step t

/-- Lower-bounded telescoping squared gradient norm bound along a global
`IsInexactGradDescentSeq`. -/
theorem IsInexactGradDescentSeq.sum_sq_norm_grad_le_of_bddBelow {L C fStar : ℝ} {f : E → ℝ}
    {g : E → E} {e x : ℕ → E} (hx : IsInexactGradDescentSeq g e L⁻¹ x)
    (h : HasLipschitzGrad L f g) (hL : 0 < L) {T : ℕ} (hfStar : ∀ u : E, fStar ≤ f u)
    (he : ∀ t < T, ‖e t‖ ≤ C) :
    ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤ 2 * L * (f (x 0) - fStar) + (T : ℝ) * C ^ 2 :=
  Optimization.sum_sq_norm_grad_le_of_bddBelow h hL hfStar he fun t _ ↦ hx.step t

/-- Average squared gradient norm bound over `0 ≤ t < T` along a global
`IsInexactGradDescentSeq`. -/
theorem IsInexactGradDescentSeq.avg_sq_norm_grad_le {L C fStar : ℝ} {f : E → ℝ} {g : E → E}
    {e x : ℕ → E} (hx : IsInexactGradDescentSeq g e L⁻¹ x) (h : HasLipschitzGrad L f g)
    (hL : 0 < L) {T : ℕ} (hT : 0 < T) (hfStar : ∀ u : E, fStar ≤ f u)
    (he : ∀ t < T, ‖e t‖ ≤ C) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤
      2 * L * (f (x 0) - fStar) / T + C ^ 2 :=
  Optimization.avg_sq_norm_grad_le_of_inexactGrad h hL hT hfStar he fun t _ ↦ hx.step t

/-- Minimum squared gradient norm existence over `0 ≤ t < T` along a global
`IsInexactGradDescentSeq`. -/
theorem IsInexactGradDescentSeq.exists_sq_norm_grad_le {L C fStar : ℝ} {f : E → ℝ} {g : E → E}
    {e x : ℕ → E} (hx : IsInexactGradDescentSeq g e L⁻¹ x) (h : HasLipschitzGrad L f g)
    (hL : 0 < L) {T : ℕ} (hT : 0 < T) (hfStar : ∀ u : E, fStar ≤ f u)
    (he : ∀ t < T, ‖e t‖ ≤ C) :
    ∃ t ∈ range T, ‖g (x t)‖ ^ 2 ≤ 2 * L * (f (x 0) - fStar) / T + C ^ 2 :=
  Optimization.exists_sq_norm_grad_le_of_inexactGrad h hL hT hfStar he fun t _ ↦ hx.step t

end Telescoping

/-! ### Positive and sharpness witnesses on `ℝ` -/

section Witnesses

/-- On `ℝ`, the quadratic objective `t ↦ t ^ 2 / 2` has `1`-Lipschitz gradient `id`. -/
private theorem hasLipschitzGrad_half_sq_real : HasLipschitzGrad 1 (fun t : ℝ ↦ t ^ 2 / 2) id := by
  convert (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)) using 1
  ext t
  simp

/-- Exact gradient descent on `t ↦ t ^ 2 / 2` (`g = id`, `e = 0`, `η = 1`) converges to `0`
in one step from any starting point `x₀ : ℝ`. -/
theorem inexactGradSeq_half_sq_zero_err (x₀ : ℝ) :
    inexactGradSeq id (fun _ ↦ 0) 1 x₀ 0 = x₀ ∧
      ∀ t : ℕ, inexactGradSeq id (fun _ ↦ 0) 1 x₀ (t + 1) = 0 := by
  refine ⟨rfl, fun t ↦ ?_⟩
  rw [inexactGradSeq_succ]
  simp

/-- Inexact gradient descent on `t ↦ t ^ 2 / 2` with constant error `e t = c` and step size
`η = 1` reaches `-c` in one step and remains at `-c` thereafter. -/
theorem inexactGradSeq_half_sq_const_err (c x₀ : ℝ) :
    inexactGradSeq id (fun _ ↦ c) 1 x₀ 0 = x₀ ∧
      ∀ t : ℕ, inexactGradSeq id (fun _ ↦ c) 1 x₀ (t + 1) = -c := by
  refine ⟨rfl, fun t ↦ ?_⟩
  rw [inexactGradSeq_succ]
  simp

/-- Positive non-vacuity witness on `ℝ`: for `f t = t ^ 2 / 2` with `g = id`
(`L = 1`, `fStar = 0`), the one-step inequality holds with equality for all `x, e : ℝ`, and the
zero-error sequence starting at `x₀ = 1` attains exact equality in the cumulative gradient-norm
bound for every `T ≥ 1`. -/
theorem exists_inexactGrad_half_sq_witness :
    HasLipschitzGrad 1 (fun t : ℝ ↦ t ^ 2 / 2) id ∧
      (∀ x e : ℝ,
        (x - (1 : ℝ)⁻¹ • (id x + e)) ^ 2 / 2 =
          x ^ 2 / 2 - (2 * 1)⁻¹ * ‖id x‖ ^ 2 + (2 * 1)⁻¹ * ‖e‖ ^ 2) ∧
      (∀ T : ℕ, 1 ≤ T →
        let x := inexactGradSeq id (fun _ ↦ (0 : ℝ)) 1 1
        ∑ t ∈ range T, ‖id (x t)‖ ^ 2 =
          2 * 1 * ((x 0) ^ 2 / 2 - 0) + (T : ℝ) * (0 : ℝ) ^ 2) := by
  refine ⟨hasLipschitzGrad_half_sq_real, fun x e ↦ ?_, fun T hT ↦ ?_⟩
  · simp only [id_eq, inv_one, one_smul, sub_add_cancel_left, neg_sq, Real.norm_eq_abs, sq_abs]
    ring
  · intro x
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT
    have hstep : ∀ t : ℕ, x (t + 1) = 0 := (inexactGradSeq_half_sq_zero_err 1).2
    have htail : ∑ t ∈ range m, ‖id (x (t + 1))‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [hstep t]
    have hx0 : x 0 = 1 := rfl
    rw [Finset.sum_range_succ', htail, hx0]
    norm_num

/-- Sharpness witness on `ℝ`: for `f t = t ^ 2 / 2` (`L = 1`, `fStar = 0`) and constant unit error
`e t = 1` (`C = 1`):
(1) initializing at `x₀ = -1` produces the stationary trajectory `x t = -1`, attaining exact
equality in `sum_sq_norm_grad_le_of_inexactGrad` for every `T : ℕ`;
(2) for every `T ≥ 2`, every iterate satisfies `‖id (x t)‖ ^ 2 = 1 > 2 * 1 * (f (x 0) - 0) / T`,
showing that the `C ^ 2` error floor cannot be omitted from the average or minimum bounds;
(3) initializing at `x₀ = 0` yields `f (x 0) = 0 < 1 / 2 = f (x 1)`, showing that monotonic
objective decrease fails when `‖e 0‖ > ‖g (x 0)‖`. -/
theorem inexactGradSeq_half_sq_sharp_witness :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let e : ℕ → ℝ := fun _ ↦ 1
    let x := inexactGradSeq id e 1 (-1)
    let y := inexactGradSeq id e 1 0
    HasLipschitzGrad 1 f id ∧
      (∀ t : ℕ, x t = -1) ∧
      (∀ T : ℕ,
        ∑ t ∈ range T, ‖id (x t)‖ ^ 2 =
          2 * 1 * (f (x 0) - f (x T)) + (T : ℝ) * (1 : ℝ) ^ 2) ∧
      (∀ T : ℕ, 2 ≤ T →
        ¬ ∃ t ∈ range T, ‖id (x t)‖ ^ 2 ≤ 2 * 1 * (f (x 0) - 0) / T) ∧
      f (y 0) < f (y 1) := by
  intro f e x y
  have hx : ∀ t : ℕ, x t = -1 := fun t ↦ by
    cases t with
    | zero => rfl
    | succ k => exact (inexactGradSeq_half_sq_const_err 1 (-1)).2 k
  refine ⟨hasLipschitzGrad_half_sq_real, hx, fun T ↦ ?_, fun T hT ⟨t, _, ht⟩ ↦ ?_, ?_⟩
  · have hxT : x T = -1 := hx T
    have hx0 : x 0 = -1 := hx 0
    have hsum : ∑ t ∈ range T, ‖id (x t)‖ ^ 2 = (T : ℝ) := by
      trans ∑ _t ∈ range T, (1 : ℝ)
      · exact Finset.sum_congr rfl fun t _ ↦ by simp [hx t]
      · simp
    rw [hsum, hx0, hxT]
    ring
  · have hnorm : ‖id (x t)‖ ^ 2 = 1 := by simp [hx t]
    have hf0 : f (x 0) = 1 / 2 := by simp [f, hx 0]
    have hTpos : (0 : ℝ) < T := by positivity
    have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    rw [hnorm, hf0] at ht
    have hlt : 2 * 1 * ((1 / 2 : ℝ) - 0) / T < 1 := by
      rw [div_lt_one hTpos]
      linarith
    linarith
  · have hy0 : y 0 = 0 := rfl
    have hy1 : y 1 = -1 := (inexactGradSeq_half_sq_const_err 1 0).2 0
    simp only [f, hy0, hy1]
    norm_num

end Witnesses

end Optimization

end
