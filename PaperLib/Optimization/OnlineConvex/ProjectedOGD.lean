/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.OnlineConvex.ProjectedGradient
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import TauCeti.Analysis.Convex.Differentiability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projected Online Gradient Descent and Static Regret

Reusable optimization infrastructure for projected online gradient descent (OGD) on closed
convex subsets `X` of a complete real inner product space `H`:

1. **Projected OGD trajectory and step-length stability**: `Optimization.ogdTraj` and
   `Optimization.ogdConvexTraj`, feasibility invariance (`Optimization.ogdTraj_mem`,
   `Optimization.ogdConvexTraj_mem`), single-step Lipschitz stability
   `‖z (t + 1) - z t‖ ≤ |η| * ‖g t‖` (`Optimization.norm_ogdTraj_succ_sub_le`), and multi-step
   drift bound `‖z (t + τ) - z t‖ ≤ τ * |η| * G` (`Optimization.norm_ogdTraj_add_sub_le`).
2. **One-step inequality and telescoping static regret**: the fundamental inner-product inequality
   `Optimization.ogd_one_step_inner_le`, telescoping linearized regret bounds
   (`Optimization.ogd_linear_regret_le`, `Optimization.ogd_linear_regret_const_bound_le`),
   differentiable convex regret (`Optimization.ogd_convex_regret_le`), and the optimal
   `O(D * G * √T)` bound at `η = D / (G * √T)` (`Optimization.ogd_convex_regret_sqrt_le`,
   `Optimization.ogd_convex_regret_sqrt_le_of_mem`).
3. **Non-vacuity and sharpness witnesses**: nonconvex two-point counterexample
   (`Optimization.exists_ogd_step_gt_without_proj_on_nonconvex`), plus a `private` 4-round
   projected OGD witness on the closed unit ball in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Optimization.ogdTraj`, `Optimization.ogdTraj_def`, `Optimization.ogdTraj_zero`,
  `Optimization.ogdTraj_succ`, `Optimization.ogdTraj_mem`.
- `Optimization.norm_ogdTraj_succ_sub_le`, `Optimization.norm_ogdTraj_add_sub_le`.
- `Optimization.ogd_one_step_inner_le`, `Optimization.ogd_linear_regret_le`,
  `Optimization.ogd_linear_regret_const_bound_le`.
- `Optimization.ogdConvexTraj`, `Optimization.ogdConvexTraj_def`, `Optimization.ogdConvexTraj_zero`,
  `Optimization.ogdConvexTraj_succ`, `Optimization.ogdConvexTraj_eq_ogdTraj`,
  `Optimization.ogdConvexTraj_mem`, `Optimization.ogd_convex_regret_le`,
  `Optimization.ogd_convex_regret_sqrt_le`, `Optimization.ogd_convex_regret_sqrt_le_of_mem`.
- `Optimization.exists_ogd_step_gt_without_proj_on_nonconvex`.

## References

* Vijeth Hebbar, Cédric Langbort, *Revisiting Regret Benchmarks in Online Non-Stochastic
  Control*, arXiv:2504.16581 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Optimization

/-! ### Projected OGD trajectory and step-length stability -/

section Trajectory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Projected online gradient descent (OGD) iterate sequence on `X : Set H` with step size
`η : ℝ`, initial point `z₀ : H`, and feedback vector sequence `g : ℕ → H`:
`z 0 = z₀` and `z (t + 1) = metricProj X (z t - η • g t)`. -/
@[expose] noncomputable def ogdTraj (X : Set H) (η : ℝ) (z₀ : H) (g : ℕ → H) : ℕ → H :=
  timeVaryingOgdIterate X z₀ (fun _ ↦ η) g

/-- Definitional unfolding of `Optimization.ogdTraj`. -/
theorem ogdTraj_def (X : Set H) (η : ℝ) (z₀ : H) (g : ℕ → H) :
    ogdTraj X η z₀ g = fun t ↦ match t with
      | 0 => z₀
      | s + 1 => metricProj X (ogdTraj X η z₀ g s - η • g s) := by
  ext t
  cases t <;> rfl

/-- Initial iterate of `Optimization.ogdTraj`. -/
@[simp, grind =] theorem ogdTraj_zero (X : Set H) (η : ℝ) (z₀ : H) (g : ℕ → H) :
    ogdTraj X η z₀ g 0 = z₀ := rfl

/-- Recursive step of `Optimization.ogdTraj`. -/
@[simp, grind =] theorem ogdTraj_succ (X : Set H) (η : ℝ) (z₀ : H) (g : ℕ → H) (t : ℕ) :
    ogdTraj X η z₀ g (t + 1) = metricProj X (ogdTraj X η z₀ g t - η • g t) := rfl

/-- Feasibility invariance: for closed convex `X` and `z₀ ∈ X`, every iterate
`ogdTraj X η z₀ g t` lies in `X`. -/
theorem ogdTraj_mem {X : Set H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (η : ℝ)
    {z₀ : H} (hz₀ : z₀ ∈ X) (g : ℕ → H) (t : ℕ) :
    ogdTraj X η z₀ g t ∈ X :=
  timeVaryingOgdIterate_mem hX_closed hX_conv hz₀ (fun _ ↦ η) g t

/-- Single-step stability: for closed convex `X` and `z₀ ∈ X`,
`‖ogdTraj X η z₀ g (t + 1) - ogdTraj X η z₀ g t‖ ≤ |η| * ‖g t‖`. -/
theorem norm_ogdTraj_succ_sub_le {X : Set H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (η : ℝ) {z₀ : H} (hz₀ : z₀ ∈ X) (g : ℕ → H) (t : ℕ) :
    ‖ogdTraj X η z₀ g (t + 1) - ogdTraj X η z₀ g t‖ ≤ |η| * ‖g t‖ := by
  have hzt : ogdTraj X η z₀ g t ∈ X := ogdTraj_mem hX_closed hX_conv η hz₀ g t
  have hproj : metricProj X (ogdTraj X η z₀ g t) = ogdTraj X η z₀ g t := metricProj_eq_self hzt
  have hLip := (lipschitzWith_one_metricProj X).norm_sub_le
    (ogdTraj X η z₀ g t - η • g t) (ogdTraj X η z₀ g t)
  have hdiff : (ogdTraj X η z₀ g t - η • g t) - ogdTraj X η z₀ g t = -(η • g t) := by abel
  rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, NNReal.coe_one, one_mul, hproj] at hLip
  exact hLip

/-- Multi-step drift bound: if `X` is closed and convex, `z₀ ∈ X`, and `‖g s‖ ≤ G` for all
`s < t + τ`, then `‖ogdTraj X η z₀ g (t + τ) - ogdTraj X η z₀ g t‖ ≤ (τ : ℝ) * |η| * G`. -/
theorem norm_ogdTraj_add_sub_le {X : Set H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (η : ℝ) {z₀ : H} (hz₀ : z₀ ∈ X) {g : ℕ → H} {G : ℝ} (t τ : ℕ)
    (hg : ∀ s < t + τ, ‖g s‖ ≤ G) :
    ‖ogdTraj X η z₀ g (t + τ) - ogdTraj X η z₀ g t‖ ≤ (τ : ℝ) * |η| * G := by
  induction τ with
  | zero => simp
  | succ k ih =>
    have hprev := ih fun s hs ↦ hg s (Nat.lt_succ_of_lt hs)
    have hstep := norm_ogdTraj_succ_sub_le hX_closed hX_conv η hz₀ g (t + k)
    have hgk : |η| * ‖g (t + k)‖ ≤ |η| * G :=
      mul_le_mul_of_nonneg_left (hg (t + k) (by omega)) (abs_nonneg η)
    calc ‖ogdTraj X η z₀ g (t + (k + 1)) - ogdTraj X η z₀ g t‖
        = ‖(ogdTraj X η z₀ g ((t + k) + 1) - ogdTraj X η z₀ g (t + k)) +
            (ogdTraj X η z₀ g (t + k) - ogdTraj X η z₀ g t)‖ := by
          congr 1
          rw [add_assoc]
          abel
      _ ≤ ‖ogdTraj X η z₀ g ((t + k) + 1) - ogdTraj X η z₀ g (t + k)‖ +
            ‖ogdTraj X η z₀ g (t + k) - ogdTraj X η z₀ g t‖ := norm_add_le _ _
      _ ≤ |η| * ‖g (t + k)‖ + (k : ℝ) * |η| * G := add_le_add hstep hprev
      _ ≤ |η| * G + (k : ℝ) * |η| * G := add_le_add hgk le_rfl
      _ = ((k + 1 : ℕ) : ℝ) * |η| * G := by push_cast; ring

end Trajectory

/-! ### One-step inner-product inequality and telescoping regret bounds -/

section Regret

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fundamental one-step inner-product inequality for projected OGD: for closed convex `X`,
`0 < η`, `x ∈ X`, and any `t : ℕ`,
`⟪g t, ogdTraj X η z₀ g t - x⟫_ℝ ≤ (‖ogdTraj X η z₀ g t - x‖ ^ 2 -`
`‖ogdTraj X η z₀ g (t + 1) - x‖ ^ 2) / (2 * η) + (η / 2) * ‖g t‖ ^ 2`. -/
theorem ogd_one_step_inner_le {X : Set H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {η : ℝ} (hη : 0 < η) {x : H} (hx : x ∈ X) (z₀ : H) (g : ℕ → H) (t : ℕ) :
    ⟪g t, ogdTraj X η z₀ g t - x⟫_ℝ ≤
      (‖ogdTraj X η z₀ g t - x‖ ^ 2 - ‖ogdTraj X η z₀ g (t + 1) - x‖ ^ 2) / (2 * η) +
        (η / 2) * ‖g t‖ ^ 2 := by
  simpa only [ogdTraj, one_div, inv_mul_eq_div] using
    inner_timeVaryingOgdIterate_sub_le hX_closed hX_conv z₀ (η := fun _ ↦ η) g hx (t := t) hη

/-- Linearized static regret bound for projected OGD over `T` rounds:
`∑ t ∈ Finset.range T, ⟪g t, ogdTraj X η z₀ g t - x⟫_ℝ ≤`
`‖z₀ - x‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2`. -/
theorem ogd_linear_regret_le {X : Set H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {η : ℝ} (hη : 0 < η) {x : H} (hx : x ∈ X) (z₀ : H) (g : ℕ → H) (T : ℕ) :
    ∑ t ∈ Finset.range T, ⟪g t, ogdTraj X η z₀ g t - x⟫_ℝ ≤
      ‖z₀ - x‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  have htel : ∑ t ∈ Finset.range T,
      (‖ogdTraj X η z₀ g t - x‖ ^ 2 - ‖ogdTraj X η z₀ g (t + 1) - x‖ ^ 2) / (2 * η) =
      (‖z₀ - x‖ ^ 2 - ‖ogdTraj X η z₀ g T - x‖ ^ 2) / (2 * η) := by
    rw [← Finset.sum_div, Finset.sum_range_sub' (fun t ↦ ‖ogdTraj X η z₀ g t - x‖ ^ 2) T,
      ogdTraj_zero]
  have hT_le : (‖z₀ - x‖ ^ 2 - ‖ogdTraj X η z₀ g T - x‖ ^ 2) / (2 * η) ≤
      ‖z₀ - x‖ ^ 2 / (2 * η) := by
    have h2η : 0 < 2 * η := by positivity
    exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) h2η.le
  calc ∑ t ∈ Finset.range T, ⟪g t, ogdTraj X η z₀ g t - x⟫_ℝ
      ≤ ∑ t ∈ Finset.range T,
          ((‖ogdTraj X η z₀ g t - x‖ ^ 2 - ‖ogdTraj X η z₀ g (t + 1) - x‖ ^ 2) / (2 * η) +
            (η / 2) * ‖g t‖ ^ 2) :=
        Finset.sum_le_sum fun t _ ↦ ogd_one_step_inner_le hX_closed hX_conv hη hx z₀ g t
    _ = ∑ t ∈ Finset.range T,
          (‖ogdTraj X η z₀ g t - x‖ ^ 2 - ‖ogdTraj X η z₀ g (t + 1) - x‖ ^ 2) / (2 * η) +
          (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (‖z₀ - x‖ ^ 2 - ‖ogdTraj X η z₀ g T - x‖ ^ 2) / (2 * η) +
          (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by rw [htel]
    _ ≤ ‖z₀ - x‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 :=
        add_le_add hT_le le_rfl

/-- Uniformly bounded linearized static regret for projected OGD when `‖z₀ - x‖ ≤ D_diam` and
`‖g t‖ ≤ G` for all `t < T`. -/
theorem ogd_linear_regret_const_bound_le {X : Set H} (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) {η : ℝ} (hη : 0 < η) {z₀ x : H} (hx : x ∈ X)
    {g : ℕ → H} {D_diam G : ℝ} {T : ℕ} (hD : ‖z₀ - x‖ ≤ D_diam)
    (hg : ∀ t < T, ‖g t‖ ≤ G) :
    ∑ t ∈ Finset.range T, ⟪g t, ogdTraj X η z₀ g t - x⟫_ℝ ≤
      D_diam ^ 2 / (2 * η) + (η / 2) * (T : ℝ) * G ^ 2 := by
  have hD_sq : ‖z₀ - x‖ ^ 2 / (2 * η) ≤ D_diam ^ 2 / (2 * η) := by
    have h2η : 0 < 2 * η := by positivity
    have hsq : ‖z₀ - x‖ ^ 2 ≤ D_diam ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hD 2
    exact div_le_div_of_nonneg_right hsq h2η.le
  have hG_sum : (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ (η / 2) * (T : ℝ) * G ^ 2 := by
    have hsum : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ (T : ℝ) * G ^ 2 := by
      calc ∑ t ∈ Finset.range T, ‖g t‖ ^ 2
          ≤ ∑ _t ∈ Finset.range T, G ^ 2 :=
            Finset.sum_le_sum fun t ht ↦
              pow_le_pow_left₀ (norm_nonneg _) (hg t (Finset.mem_range.mp ht)) 2
        _ = (T : ℝ) * G ^ 2 := by simp
    calc (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2
        ≤ (η / 2) * ((T : ℝ) * G ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (η / 2) * (T : ℝ) * G ^ 2 := by ring
  exact (ogd_linear_regret_le hX_closed hX_conv hη hx z₀ g T).trans
    (add_le_add hD_sq hG_sum)

end Regret

/-! ### Differentiable convex OGD trajectory and `O(√T)` static regret -/

section ConvexOGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Projected online gradient descent iterate sequence for differentiable loss functions
`f : ℕ → H → ℝ` on `X : Set H` with step size `η : ℝ` and initial point `z₀ : H`:
`z 0 = z₀` and `z (t + 1) = metricProj X (z t - η • gradient (f t) (z t))`. -/
@[expose] noncomputable def ogdConvexTraj (X : Set H) (η : ℝ) (z₀ : H) (f : ℕ → H → ℝ) :
    ℕ → H
  | 0 => z₀
  | t + 1 =>
      metricProj X (ogdConvexTraj X η z₀ f t - η • gradient (f t) (ogdConvexTraj X η z₀ f t))

/-- Definitional unfolding of `Optimization.ogdConvexTraj`. -/
theorem ogdConvexTraj_def (X : Set H) (η : ℝ) (z₀ : H) (f : ℕ → H → ℝ) :
    ogdConvexTraj X η z₀ f = fun t ↦ match t with
      | 0 => z₀
      | s + 1 =>
          metricProj X
            (ogdConvexTraj X η z₀ f s - η • gradient (f s) (ogdConvexTraj X η z₀ f s)) := by
  ext t
  cases t <;> rfl

/-- Initial iterate of `Optimization.ogdConvexTraj`. -/
@[simp, grind =] theorem ogdConvexTraj_zero (X : Set H) (η : ℝ) (z₀ : H) (f : ℕ → H → ℝ) :
    ogdConvexTraj X η z₀ f 0 = z₀ := rfl

/-- Recursive step of `Optimization.ogdConvexTraj`. -/
@[simp, grind =] theorem ogdConvexTraj_succ (X : Set H) (η : ℝ) (z₀ : H) (f : ℕ → H → ℝ)
    (t : ℕ) :
    ogdConvexTraj X η z₀ f (t + 1) =
      metricProj X (ogdConvexTraj X η z₀ f t - η • gradient (f t) (ogdConvexTraj X η z₀ f t)) := rfl

/-- Identification of `ogdConvexTraj X η z₀ f` with `ogdTraj` driven by the realized gradient
sequence `t ↦ gradient (f t) (ogdConvexTraj X η z₀ f t)`. -/
theorem ogdConvexTraj_eq_ogdTraj (X : Set H) (η : ℝ) (z₀ : H) (f : ℕ → H → ℝ) (t : ℕ) :
    ogdConvexTraj X η z₀ f t =
      ogdTraj X η z₀ (fun s ↦ gradient (f s) (ogdConvexTraj X η z₀ f s)) t := by
  induction t with
  | zero => rfl
  | succ s ih => rw [ogdConvexTraj_succ, ogdTraj_succ, ih]

/-- Feasibility invariance for `Optimization.ogdConvexTraj`. -/
theorem ogdConvexTraj_mem {X : Set H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (η : ℝ)
    {z₀ : H} (hz₀ : z₀ ∈ X) (f : ℕ → H → ℝ) (t : ℕ) :
    ogdConvexTraj X η z₀ f t ∈ X := by
  rw [ogdConvexTraj_eq_ogdTraj]
  exact ogdTraj_mem hX_closed hX_conv η hz₀ _ t

/-- Static regret bound for projected OGD on differentiable convex loss functions
`f : ℕ → H → ℝ`:
`∑ t ∈ Finset.range T, (f t (z t) - f t x) ≤`
`‖z₀ - x‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖gradient (f t) (z t)‖ ^ 2`. -/
theorem ogd_convex_regret_le {X : Set H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {η : ℝ} (hη : 0 < η) (z₀ : H) {x : H} (hx : x ∈ X) {f : ℕ → H → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_diff : ∀ t, Differentiable ℝ (f t))
    (T : ℕ) :
    ∑ t ∈ Finset.range T, (f t (ogdConvexTraj X η z₀ f t) - f t x) ≤
      ‖z₀ - x‖ ^ 2 / (2 * η) +
        (η / 2) * ∑ t ∈ Finset.range T, ‖gradient (f t) (ogdConvexTraj X η z₀ f t)‖ ^ 2 := by
  let g : ℕ → H := fun t ↦ gradient (f t) (ogdConvexTraj X η z₀ f t)
  have hfirst : ∀ t : ℕ,
      f t (ogdConvexTraj X η z₀ f t) - f t x ≤ ⟪g t, ogdTraj X η z₀ g t - x⟫_ℝ := by
    intro t
    have hgrad := (hf_conv t).inner_gradient_sub_le ((hf_diff t) (ogdConvexTraj X η z₀ f t)) x
    rw [← ogdConvexTraj_eq_ogdTraj X η z₀ f t]
    have hneg : ⟪g t, ogdConvexTraj X η z₀ f t - x⟫_ℝ =
        -⟪gradient (f t) (ogdConvexTraj X η z₀ f t), x - ogdConvexTraj X η z₀ f t⟫_ℝ := by
      rw [← inner_neg_right]
      congr 1
      abel
    rw [hneg]
    linarith
  calc ∑ t ∈ Finset.range T, (f t (ogdConvexTraj X η z₀ f t) - f t x)
      ≤ ∑ t ∈ Finset.range T, ⟪g t, ogdTraj X η z₀ g t - x⟫_ℝ :=
        Finset.sum_le_sum fun t _ ↦ hfirst t
    _ ≤ ‖z₀ - x‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 :=
        ogd_linear_regret_le hX_closed hX_conv hη hx z₀ g T

/-- Optimal `O(D_diam * G * √T)` static regret bound for projected OGD on differentiable convex
losses with step size `η = D_diam / (G * Real.sqrt T)`. -/
theorem ogd_convex_regret_sqrt_le {X : Set H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (z₀ : H) {x : H} (hx : x ∈ X) {f : ℕ → H → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_diff : ∀ t, Differentiable ℝ (f t))
    {D_diam G : ℝ} (hD_pos : 0 < D_diam) (hG_pos : 0 < G) {T : ℕ} (hT : 0 < T)
    (hD : ‖z₀ - x‖ ≤ D_diam)
    (hg : ∀ t < T,
      ‖gradient (f t) (ogdConvexTraj X (D_diam / (G * Real.sqrt T)) z₀ f t)‖ ≤ G) :
    let η := D_diam / (G * Real.sqrt T)
    ∑ t ∈ Finset.range T, (f t (ogdConvexTraj X η z₀ f t) - f t x) ≤
      D_diam * G * Real.sqrt T := by
  intro η
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hη : 0 < η := by positivity
  let g : ℕ → H := fun t ↦ gradient (f t) (ogdConvexTraj X η z₀ f t)
  have hfirst : ∀ t : ℕ,
      f t (ogdConvexTraj X η z₀ f t) - f t x ≤ ⟪g t, ogdTraj X η z₀ g t - x⟫_ℝ := by
    intro t
    have hgrad := (hf_conv t).inner_gradient_sub_le ((hf_diff t) (ogdConvexTraj X η z₀ f t)) x
    rw [← ogdConvexTraj_eq_ogdTraj X η z₀ f t]
    have hneg : ⟪g t, ogdConvexTraj X η z₀ f t - x⟫_ℝ =
        -⟪gradient (f t) (ogdConvexTraj X η z₀ f t), x - ogdConvexTraj X η z₀ f t⟫_ℝ := by
      rw [← inner_neg_right]
      congr 1
      abel
    rw [hneg]
    linarith
  have hsqrt_sq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
  have halg : D_diam ^ 2 / (2 * η) + (η / 2) * (T : ℝ) * G ^ 2 = D_diam * G * Real.sqrt T := by
    dsimp [η]
    field_simp
    rw [hsqrt_sq]
    ring
  calc ∑ t ∈ Finset.range T, (f t (ogdConvexTraj X η z₀ f t) - f t x)
      ≤ ∑ t ∈ Finset.range T, ⟪g t, ogdTraj X η z₀ g t - x⟫_ℝ :=
        Finset.sum_le_sum fun t _ ↦ hfirst t
    _ ≤ D_diam ^ 2 / (2 * η) + (η / 2) * (T : ℝ) * G ^ 2 :=
        ogd_linear_regret_const_bound_le hX_closed hX_conv hη hx hD hg
    _ = D_diam * G * Real.sqrt T := halg

/-- Optimal `O(D_diam * G * √T)` static regret bound when `z₀ ∈ X` and gradients are uniformly
bounded by `G` across all `y ∈ X`. -/
theorem ogd_convex_regret_sqrt_le_of_mem {X : Set H} (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) {z₀ : H} (hz₀ : z₀ ∈ X) {x : H} (hx : x ∈ X)
    {f : ℕ → H → ℝ} (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t))
    (hf_diff : ∀ t, Differentiable ℝ (f t)) {D_diam G : ℝ} (hD_pos : 0 < D_diam)
    (hG_pos : 0 < G) {T : ℕ} (hT : 0 < T) (hD : ‖z₀ - x‖ ≤ D_diam)
    (hg : ∀ t < T, ∀ y ∈ X, ‖gradient (f t) y‖ ≤ G) :
    let η := D_diam / (G * Real.sqrt T)
    ∑ t ∈ Finset.range T, (f t (ogdConvexTraj X η z₀ f t) - f t x) ≤
      D_diam * G * Real.sqrt T :=
  ogd_convex_regret_sqrt_le hX_closed hX_conv z₀ hx hf_conv hf_diff hD_pos hG_pos hT hD
    fun t ht ↦ hg t ht _ (ogdConvexTraj_mem hX_closed hX_conv _ hz₀ f t)

end ConvexOGD

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma hasGradientAt_neg_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v u : H) :
    HasGradientAt (fun w ↦ -⟪v, w⟫_ℝ) (-v) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfn : (fun w ↦ -⟪v, w⟫_ℝ) = (InnerProductSpace.toDual ℝ H (-v)) := by
    ext w
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hfn]
  exact (InnerProductSpace.toDual ℝ H (-v)).hasFDerivAt

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two]

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: a 4-round projected OGD rollout on
the closed unit ball `Metric.closedBall 0 1` with boundary comparator `x = (1, 0)` and alternating
linear losses stays inside the unit ball, activates projection at round `2`, and satisfies the
`D_diam * G * √T` static regret bound. -/
private theorem ogd_finTwo_unitBall_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let z₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let c : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ if Even t then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 1 (1 : ℝ)
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t u ↦ -⟪c t, u⟫_ℝ
    let T : ℕ := 4
    let D_diam : ℝ := 1
    let G : ℝ := 1
    let η : ℝ := D_diam / (G * Real.sqrt T)
    z₀ ∈ X ∧ x ∈ X ∧ (∀ t, ogdConvexTraj X η z₀ f t ∈ X) ∧
      ogdConvexTraj X η z₀ f 2 - η • gradient (f 2) (ogdConvexTraj X η z₀ f 2) ∉ X ∧
      ∑ t ∈ Finset.range T, (f t (ogdConvexTraj X η z₀ f t) - f t x) ≤
        D_diam * G * Real.sqrt T := by
  intro X z₀ x c f T D_diam G η
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη_eq : η = (1 / 2 : ℝ) := by
    dsimp [η, D_diam, G, T]
    norm_num [h4]
  have hz₀ : z₀ ∈ X := by simp [X, z₀]
  have hx : x ∈ X := by simp [X, x]
  have hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t) := fun t ↦
    ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
      simp only [f, inner_add_right, inner_smul_right, smul_eq_mul]
      linarith⟩
  have hf_grad : ∀ t u, HasGradientAt (f t) (-c t) u := fun t u ↦
    hasGradientAt_neg_inner (c t) u
  have hf_diff : ∀ t, Differentiable ℝ (f t) := fun t u ↦
    (hf_grad t u).differentiableAt
  have hc_norm : ∀ t, ‖c t‖ = 1 := fun t ↦ by
    by_cases ht : Even t <;> simp [c, ht]
  have hg : ∀ t < T, ∀ y ∈ X, ‖gradient (f t) y‖ ≤ G := fun t _ y _ ↦ by
    rw [(hf_grad t y).gradient, norm_neg, hc_norm t]
  have hD : ‖z₀ - x‖ ≤ D_diam := by simp [z₀, x, D_diam]
  have hmem : ∀ t, ogdConvexTraj X η z₀ f t ∈ X :=
    ogdConvexTraj_mem Metric.isClosed_closedBall (convex_closedBall 0 1) η hz₀ f
  have hreg := ogd_convex_regret_sqrt_le_of_mem Metric.isClosed_closedBall
    (convex_closedBall 0 1) hz₀ hx hf_conv hf_diff zero_lt_one zero_lt_one (by decide) hD hg
  have hz1 : ogdConvexTraj X η z₀ f 1 = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] := by
    rw [ogdConvexTraj_succ, ogdConvexTraj_zero, (hf_grad 0 z₀).gradient, hη_eq]
    have hc0 : c 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := ite_eq_left (by decide)
    rw [hc0]
    have hin : (0 : EuclideanSpace ℝ (Fin 2)) -
        (1 / 2 : ℝ) • (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ X := by
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_fin2]
      norm_num
    rw [metricProj_eq_self hin]
    ext i
    fin_cases i <;> simp
  have hz2 : ogdConvexTraj X η z₀ f 2 = WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] := by
    rw [ogdConvexTraj_succ, hz1, (hf_grad 1 _).gradient, hη_eq]
    have hc1 : c 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := ite_eq_right (by decide)
    rw [hc1]
    have hin : WithLp.toLp 2 ![(1 / 2 : ℝ), 0] -
        (1 / 2 : ℝ) • (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈ X := by
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_fin2]
      norm_num
    rw [metricProj_eq_self hin]
    ext i
    fin_cases i <;> norm_num
  have hout :
      ogdConvexTraj X η z₀ f 2 - η • gradient (f 2) (ogdConvexTraj X η z₀ f 2) ∉ X := by
    rw [hz2, (hf_grad 2 _).gradient, hη_eq]
    have hc2 : c 2 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := ite_eq_left (by decide)
    rw [hc2, Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : 1 < ‖WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] -
        (1 / 2 : ℝ) • (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 := by
      rw [norm_sq_fin2]
      norm_num
    have hnn : 0 ≤ ‖WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] -
        (1 / 2 : ℝ) • (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ := norm_nonneg _
    nlinarith
  exact ⟨hz₀, hx, hmem, hout, hreg⟩

/-- Sharpness witness on the nonconvex two-point set `X = {(0, 0), (2, 0)}` in
`EuclideanSpace ℝ (Fin 2)`: `X` is nonempty and closed but nonconvex, the unprojected step leaves
`X`, and any nearest-point projection onto `X` both violates non-expansiveness and exceeds the
`|η| * ‖g 0‖` single-step bound. -/
theorem exists_ogd_step_gt_without_proj_on_nonconvex :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁}
    let η : ℝ := 1
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(-3 / 2 : ℝ), 0]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 4 : ℝ), 0]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(5 / 4 : ℝ), 0]
    X.Nonempty ∧ IsClosed X ∧ ¬ Convex ℝ X ∧ p₀ ∈ X ∧ ogdTraj X η p₀ g 1 ∉ X ∧
      ∀ π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        (∀ w, π w ∈ X ∧ ∀ y ∈ X, ‖w - π w‖ ≤ ‖w - y‖) →
        ‖u - v‖ < ‖π u - π v‖ ∧ |η| * ‖g 0‖ < ‖π (p₀ - η • g 0) - p₀‖ := by
  intro p₀ p₁ X η g u v
  have hne : X.Nonempty := ⟨p₀, Set.mem_insert p₀ {p₁}⟩
  have hcl : IsClosed X := (Set.toFinite X).isClosed
  have hp₀ : p₀ ∈ X := Set.mem_insert p₀ {p₁}
  have hp₁ : p₁ ∈ X := Set.mem_insert_of_mem p₀ (Set.mem_singleton p₁)
  have hnonconv : ¬ Convex ℝ X := by
    intro hconv
    have hmid := hconv hp₀ hp₁ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    rcases hmid with h0 | h1
    · have hc := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      norm_num [p₀, p₁] at hc
    · have hc := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h1
      norm_num [p₀, p₁] at hc
  have hout : ogdTraj X η p₀ g 1 ∉ X := by
    rw [ogdTraj_succ, ogdTraj_zero, metricProj_of_not (fun h ↦ hnonconv h.2.2)]
    rintro (h0 | h1)
    · have hc := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      norm_num [p₀, p₁, η, g] at hc
    · have hc := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h1
      norm_num [p₀, p₁, η, g] at hc
  refine ⟨hne, hcl, hnonconv, hp₀, hout, fun π hπ ↦ ?_⟩
  have hπu : π u = p₀ := by
    rcases (hπ u).1 with h0 | h1
    · exact h0
    · exfalso
      have hle := pow_le_pow_left₀ (norm_nonneg _) ((hπ u).2 p₀ hp₀) 2
      rw [h1, norm_sq_fin2, norm_sq_fin2] at hle
      norm_num [u, p₀, p₁] at hle
  have hπv : π v = p₁ := by
    rcases (hπ v).1 with h0 | h1
    · exfalso
      have hle := pow_le_pow_left₀ (norm_nonneg _) ((hπ v).2 p₁ hp₁) 2
      rw [h0, norm_sq_fin2, norm_sq_fin2] at hle
      norm_num [v, p₀, p₁] at hle
    · exact h1
  have hπw : π (p₀ - η • g 0) = p₁ := by
    rcases (hπ (p₀ - η • g 0)).1 with h0 | h1
    · exfalso
      have hle := pow_le_pow_left₀ (norm_nonneg _) ((hπ (p₀ - η • g 0)).2 p₁ hp₁) 2
      rw [h0, norm_sq_fin2, norm_sq_fin2] at hle
      norm_num [p₀, p₁, η, g] at hle
    · exact h1
  have hdist_uv : ‖u - v‖ < ‖π u - π v‖ := by
    rw [hπu, hπv]
    have huv_sq : ‖u - v‖ ^ 2 < ‖p₀ - p₁‖ ^ 2 := by
      rw [norm_sq_fin2, norm_sq_fin2]
      norm_num [u, v, p₀, p₁]
    nlinarith [norm_nonneg (u - v), norm_nonneg (p₀ - p₁)]
  have hstep_gt : |η| * ‖g 0‖ < ‖π (p₀ - η • g 0) - p₀‖ := by
    rw [hπw]
    have hsq : (|η| * ‖g 0‖) ^ 2 < ‖p₁ - p₀‖ ^ 2 := by
      rw [mul_pow, sq_abs, norm_sq_fin2, norm_sq_fin2]
      norm_num [p₀, p₁, η, g]
    nlinarith [mul_nonneg (abs_nonneg η) (norm_nonneg (g 0)), norm_nonneg (p₁ - p₀)]
  exact ⟨hdist_uv, hstep_gt⟩

end Witnesses

end Optimization
