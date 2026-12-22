/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Wiener's Coefficient Bound, Ruscheweyh's Higher Schwarz–Pick Inequality, and Blaschke Involutions

This module develops the foundational coefficient, maximum-modulus, and higher-order derivative
inequalities for bounded holomorphic functions on the open unit disk `Metric.ball (0 : ℂ) 1`
required across Bohr-radius and Bohr–Rogosinski theory:

1. **Taylor-coefficient algebra and $H^\infty(B(0, 1))$ rescaling**:
   linearity and disk-congruence rules for `Complex.taylorCoeffZero`, vanishing characterization of
   `Complex.BoundedHolomorphicAlg.supNorm` on `Metric.ball (0 : ℂ) 1`, normalized unit-ball
   rescaling `f / supNorm`, and the homogeneous Pick bound
   `Complex.IsBoundedHolomorphicOn.mul_norm_le_supNorm_mul_add`.
2. **Unimodular maximum-modulus dichotomy on `Metric.ball (0 : ℂ) 1`**:
   a holomorphic map `f : B(0, 1) → closedBall 0 1` attaining norm `1` at any interior point is
   constant (`Complex.eqOn_const_of_mapsTo_closedBall_of_norm_eq_one`), whereas a single strict
   interior point `‖f z₀‖ < 1` forces `MapsTo f (ball 0 1) (ball 0 1)`
   (`Complex.mapsTo_ball_of_mapsTo_closedBall_of_norm_lt_one`).
3. **Wiener's inequality**:
   for every holomorphic `f : B(0, 1) → closedBall 0 1` and `n ≥ 1`,
   `‖taylorCoeffZero f n‖ ≤ 1 - ‖f 0‖ ^ 2` (`Complex.norm_taylorCoeffZero_le_one_sub_norm_sq`),
   together with its `n = 1` specialization `Complex.norm_deriv_zero_le_one_sub_norm_sq` and
   homogeneous `H^\infty` forms `Complex.IsBoundedHolomorphicOn.supNorm_mul_norm_taylorCoeffZero_le`
   and `Complex.IsBoundedHolomorphicOn.norm_taylorCoeffZero_le_supNorm_sub_div`.
4. **Ruscheweyh's higher-order Schwarz–Pick inequality**:
   for every holomorphic `f : B(0, 1) → closedBall 0 1`, `z ∈ B(0, 1)`, and `n ≥ 1`,
   `‖iteratedDeriv n f z‖ / n! ≤ (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2))`
   (`Complex.norm_iteratedDeriv_div_factorial_le`) and the equivalent factored form
   `‖iteratedDeriv n f z‖ / n! ≤ (1 - ‖f z‖ ^ 2) / ((1 + ‖z‖) * (1 - ‖z‖) ^ n)`
   (`Complex.norm_iteratedDeriv_div_factorial_le'`), specializing at `n = 1` to the classical
   Schwarz–Pick derivative bound `Complex.norm_deriv_le_one_sub_norm_sq_div_one_sub_norm_sq`.
5. **Real Blaschke involutions and extremal sharpness**:
   the real Möbius involution `Complex.blaschkeInvol a z = (a - z) / (1 - a * z)` (`|a| < 1`),
   its `H^\infty(B(0, 1))` norm `1`, exact Taylor coefficients, exact `n`-th derivatives, and
   sharpness of Pick's inequality, Wiener's inequality (for all `n ≥ 1`), the first-order
   Schwarz–Pick inequality, and Ruscheweyh's higher-order Schwarz–Pick inequality as `a → 1⁻`.

## Main declarations

- `Complex.taylorCoeffZero_congr_on_ball`, `Complex.taylorCoeffZero_const_mul`,
  `Complex.taylorCoeffZero_smul`, `Complex.taylorCoeffZero_div_const`,
  `Complex.taylorCoeffZero_neg`, `Complex.taylorCoeffZero_add`, `Complex.taylorCoeffZero_sub`,
  `Complex.taylorCoeffZero_const_of_ne_zero`.
- `Complex.IsBoundedHolomorphicOn.eqOn_zero_of_supNorm_ball_eq_zero`,
  `Complex.IsBoundedHolomorphicOn.taylorCoeffZero_eq_zero_of_supNorm_ball_eq_zero`,
  `Complex.IsBoundedHolomorphicOn.supNorm_ball_pos_iff`,
  `Complex.IsBoundedHolomorphicOn.differentiableOn_div_supNorm`,
  `Complex.IsBoundedHolomorphicOn.mapsTo_closedBall_div_supNorm`,
  `Complex.IsBoundedHolomorphicOn.mul_norm_le_supNorm_mul_add`.
- `Complex.eqOn_const_of_mapsTo_closedBall_of_norm_eq_one`,
  `Complex.mapsTo_ball_of_mapsTo_closedBall_of_norm_lt_one`,
  `Complex.taylorCoeffZero_eq_zero_of_mapsTo_closedBall_of_norm_zero_eq_one`.
- `Complex.norm_taylorCoeffZero_le_one_sub_norm_sq`,
  `Complex.norm_deriv_zero_le_one_sub_norm_sq`,
  `Complex.IsBoundedHolomorphicOn.supNorm_mul_norm_taylorCoeffZero_le`,
  `Complex.IsBoundedHolomorphicOn.norm_taylorCoeffZero_le_supNorm_sub_div`.
- `Complex.norm_iteratedDeriv_div_factorial_le`,
  `Complex.norm_iteratedDeriv_div_factorial_le'`,
  `Complex.norm_deriv_le_one_sub_norm_sq_div_one_sub_norm_sq`,
  `Complex.IsBoundedHolomorphicOn.supNorm_mul_iteratedDeriv_div_factorial_le`.
- `Complex.blaschkeInvol`, `Complex.differentiableOn_blaschkeInvol`,
  `Complex.mapsTo_ball_blaschkeInvol`, `Complex.mapsTo_closedBall_blaschkeInvol`,
  `Complex.isBoundedHolomorphicOn_blaschkeInvol`, `Complex.supNorm_blaschkeInvol_eq_one`,
  `Complex.taylorCoeffZero_blaschkeInvol`, `Complex.iteratedDeriv_blaschkeInvol_div_factorial`,
  `Complex.norm_blaschkeInvol_neg_ofReal_eq_pick`,
  `Complex.norm_taylorCoeffZero_blaschkeInvol_comp_pow_eq`,
  `Complex.norm_deriv_blaschkeInvol_eq_schwarzPick`,
  `Complex.tendsto_ruscheweyh_ratio_blaschkeInvol_one`.

## References

* Raju Biswas, Rajib Mandal, *The Bohr's Phenomenon for the class of K-quasiconformal harmonic
  mappings*, arXiv:2411.03352 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter Metric Real Set Topology
open scoped ComplexConjugate ContDiff Nat

/-! ### 1. Taylor-coefficient algebra and bounded-holomorphic rescaling -/

section TaylorAndRescaling

/-- Two functions agreeing on the open unit disk `Metric.ball (0 : ℂ) 1` have identical Taylor
coefficients at the origin. -/
theorem taylorCoeffZero_congr_on_ball {f g : ℂ → ℂ}
    (h : EqOn f g (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeffZero f n = taylorCoeffZero g n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def,
    h.iteratedDeriv_of_isOpen isOpen_ball n (mem_ball_self one_pos)]

/-- Left multiplication by a complex constant scales `Complex.taylorCoeffZero` linearly. -/
@[simp]
theorem taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) n = c * taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Complex scalar multiplication scales `Complex.taylorCoeffZero` linearly. -/
@[simp]
theorem taylorCoeffZero_smul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (c • f) n = c * taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_smul_field, smul_eq_mul,
    mul_div_assoc]

/-- Division by a complex constant scales `Complex.taylorCoeffZero` by `c⁻¹`. -/
@[simp]
theorem taylorCoeffZero_div_const (f : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z / c) n = taylorCoeffZero f n / c := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_div_const, div_right_comm]

/-- Pointwise negation negates every Taylor coefficient at the origin. -/
@[simp]
theorem taylorCoeffZero_neg (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (-f) n = -taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_neg, neg_div]

/-- Every Taylor coefficient of the zero function `(0 : ℂ → ℂ)` vanishes. -/
@[simp]
theorem taylorCoeffZero_zero_fun (n : ℕ) :
    taylorCoeffZero (0 : ℂ → ℂ) n = 0 := by
  have h0 : (0 : ℂ → ℂ) = fun z ↦ (0 : ℂ) * z := funext fun _ ↦ (zero_mul _).symm
  rw [h0, taylorCoeffZero_const_mul, zero_mul]

/-- Every positive-order Taylor coefficient (`n ≠ 0`) of a constant function vanishes. -/
theorem taylorCoeffZero_const_of_ne_zero (c : ℂ) {n : ℕ} (hn : n ≠ 0) :
    taylorCoeffZero (fun _ ↦ c) n = 0 := by
  rw [taylorCoeffZero_def, iteratedDeriv_const]
  simp [hn]

/-- Additivity of `Complex.taylorCoeffZero` for holomorphic functions on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_add {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeffZero (f + g) n = taylorCoeffZero f n + taylorCoeffZero g n := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun m ↦ taylorCoeffZero f m + taylorCoeffZero g m) (fun z hz ↦ ?_) n
  exact ((hasSum_taylorCoeffZero_mul_pow hf hz).add
    (hasSum_taylorCoeffZero_mul_pow hg hz)).congr_fun fun m ↦ add_mul _ _ _

/-- Subtractivity of `Complex.taylorCoeffZero` for holomorphic functions on
`Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_sub {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeffZero (f - g) n = taylorCoeffZero f n - taylorCoeffZero g n := by
  rw [sub_eq_add_neg, taylorCoeffZero_add hf hg.neg, taylorCoeffZero_neg, ← sub_eq_add_neg]

/-- If $f \in H^\infty(B(0, 1))$ has supremum seminorm $0$, then $f$ vanishes identically on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedHolomorphicOn.eqOn_zero_of_supNorm_ball_eq_zero {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f)
    (h0 : BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f = 0) :
    EqOn f 0 (ball (0 : ℂ) 1) := by
  intro z hz
  have hle : ‖f z‖ ≤ 0 := h0 ▸ BoundedHolomorphicAlg.norm_apply_le_supNorm hf hz
  exact norm_le_zero_iff.mp hle

/-- If $f \in H^\infty(B(0, 1))$ has supremum seminorm $0$, then all its Taylor coefficients at the
origin vanish. -/
theorem IsBoundedHolomorphicOn.taylorCoeffZero_eq_zero_of_supNorm_ball_eq_zero {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f)
    (h0 : BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f = 0) (n : ℕ) :
    taylorCoeffZero f n = 0 := by
  rw [taylorCoeffZero_congr_on_ball (hf.eqOn_zero_of_supNorm_ball_eq_zero h0),
    taylorCoeffZero_zero_fun]

/-- For $f \in H^\infty(B(0, 1))$, the supremum seminorm on `Metric.ball (0 : ℂ) 1` is strictly
positive if and only if $f$ does not vanish identically on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedHolomorphicOn.supNorm_ball_pos_iff {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f) :
    0 < BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f ↔
      ∃ z ∈ ball (0 : ℂ) 1, f z ≠ 0 := by
  constructor
  · intro hpos
    by_contra! hall
    have hle : BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f ≤ 0 :=
      BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le le_rfl fun z hz ↦ by
        simp [hall z hz]
    linarith
  · rintro ⟨z, hz, hne⟩
    exact (norm_pos_iff.mpr hne).trans_le (BoundedHolomorphicAlg.norm_apply_le_supNorm hf hz)

/-- Rescaling $f \in H^\infty(B(0, 1))$ by its supremum seminorm preserves holomorphicity on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedHolomorphicOn.differentiableOn_div_supNorm {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f) :
    DifferentiableOn ℂ
      (fun z ↦ f z / (BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f : ℂ))
      (ball (0 : ℂ) 1) :=
  hf.differentiableOn.div_const _

/-- Rescaling $f \in H^\infty(B(0, 1))$ by its supremum seminorm maps `Metric.ball (0 : ℂ) 1` into
`Metric.closedBall (0 : ℂ) 1`. -/
theorem IsBoundedHolomorphicOn.mapsTo_closedBall_div_supNorm {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f) :
    MapsTo
      (fun z ↦ f z / (BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f : ℂ))
      (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f
  have hM_nn : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg (ball (0 : ℂ) 1) f
  intro z hz
  rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hM_nn]
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · simp [← hM0]
  · exact (div_le_one hMpos).mpr (BoundedHolomorphicAlg.norm_apply_le_supNorm hf hz)

/-- Homogeneous $H^\infty(B(0, 1))$ form of Pick's invariant Schwarz inequality: for
$f \in H^\infty(B(0, 1))$ with $M = \|f\|_{H^\infty(B(0, 1))}$ and every $z \in B(0, 1)$,
$$(M + \|f(0)\| \|z\|) \|f(z)\| \le M (M \|z\| + \|f(0)\|).$$ -/
theorem IsBoundedHolomorphicOn.mul_norm_le_supNorm_mul_add {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f + ‖f 0‖ * ‖z‖) * ‖f z‖ ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f *
        (BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f * ‖z‖ + ‖f 0‖) := by
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f
  have hM_nn : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg (ball (0 : ℂ) 1) f
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hfz : f z = 0 := hf.eqOn_zero_of_supNorm_ball_eq_zero hM0.symm hz
    simp [← hM0, hfz]
  · have hpick := PaperLib.Complex.norm_le_add_div_one_add_mul
      hf.differentiableOn_div_supNorm hf.mapsTo_closedBall_div_supNorm hz
    have hnormM : ‖(BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f : ℂ)‖ = M :=
      Complex.norm_of_nonneg hM_nn
    simp only [norm_div, hnormM] at hpick
    have hden_pos : 0 < 1 + ‖f 0‖ / M * ‖z‖ := by positivity
    have hdenM_pos : 0 < M + ‖f 0‖ * ‖z‖ := by positivity
    rw [div_le_div_iff₀ hMpos hden_pos] at hpick
    have hmul := mul_le_mul_of_nonneg_left hpick hM_nn
    calc
      (M + ‖f 0‖ * ‖z‖) * ‖f z‖
          = M * (‖f z‖ * (1 + ‖f 0‖ / M * ‖z‖)) := by
            field_simp [hMpos.ne']
      _ ≤ M * ((‖z‖ + ‖f 0‖ / M) * M) := hmul
      _ = M * (M * ‖z‖ + ‖f 0‖) := by
            congr 1
            field_simp [hMpos.ne']

end TaylorAndRescaling

/-! ### 2. Unimodular maximum-modulus constant dichotomy on `Metric.ball (0 : ℂ) 1` -/

section MaximumModulusDichotomy

/-- Strict maximum-modulus constant theorem on `Metric.ball (0 : ℂ) 1`: if a holomorphic map
$f : B(0, 1) \to \overline{B(0, 1)}$ attains modulus $1$ at some interior point $z_0 \in B(0, 1)$,
then $f$ is identically equal to $f(z_0)$ on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_const_of_mapsTo_closedBall_of_norm_eq_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hnorm : ‖f z₀‖ = 1) :
    EqOn f (fun _ ↦ f z₀) (ball (0 : ℂ) 1) := by
  have hmax : IsMaxOn (norm ∘ f) (ball (0 : ℂ) 1) z₀ := fun z hz ↦ by
    simp only [Function.comp_apply, hnorm]
    exact mem_closedBall_zero_iff.mp (hmaps hz)
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hf hz₀ hmax

/-- Open-target upgrade on `Metric.ball (0 : ℂ) 1`: if $f : B(0, 1) \to \overline{B(0, 1)}$ is
holomorphic and strictly smaller than $1$ in modulus at a single point $z_0 \in B(0, 1)$, then
$f$ maps `Metric.ball (0 : ℂ) 1` into the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem mapsTo_ball_of_mapsTo_closedBall_of_norm_lt_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hlt : ‖f z₀‖ < 1) :
    MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp (hmaps hz)) fun heq ↦ ?_
  have hconst := eqOn_const_of_mapsTo_closedBall_of_norm_eq_one hf hmaps hz heq hz₀
  exact hlt.ne (hconst.symm ▸ heq)

/-- If a holomorphic map $f : B(0, 1) \to \overline{B(0, 1)}$ satisfies $\|f(0)\| = 1$, then every
positive-order Taylor coefficient $a_n(f)$ ($n \ge 1$) vanishes. -/
theorem taylorCoeffZero_eq_zero_of_mapsTo_closedBall_of_norm_zero_eq_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hnorm : ‖f 0‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero f n = 0 := by
  have heq := eqOn_const_of_mapsTo_closedBall_of_norm_eq_one hf hmaps (mem_ball_self one_pos) hnorm
  rw [taylorCoeffZero_congr_on_ball heq]
  exact taylorCoeffZero_const_of_ne_zero (f 0) (Nat.pos_iff_ne_zero.mp hn)

end MaximumModulusDichotomy

/-! ### Shared iterated-`dslope` Taylor expansion with holomorphic remainder -/

section TaylorRemainderAux

private noncomputable def iterDslope : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | k + 1, f => dslope (iterDslope k f) 0

private lemma differentiableOn_iterDslope (N : ℕ) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (iterDslope N F) (ball (0 : ℂ) 1) := by
  induction N with
  | zero => exact hF
  | succ k ih =>
    exact (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).mpr ih

private lemma eq_sum_add_pow_mul_iterDslope (N : ℕ) (F : ℂ → ℂ) (w : ℂ) :
    F w = (∑ j ∈ Finset.range N, iterDslope j F 0 * w ^ j) + w ^ N * iterDslope N F w := by
  induction N with
  | zero => simp [iterDslope]
  | succ k ih =>
    have hstep := sub_smul_dslope (iterDslope k F) 0 w
    rw [sub_zero, smul_eq_mul] at hstep
    have hrec : iterDslope k F w = iterDslope k F 0 + w * iterDslope (k + 1) F w := by
      change iterDslope k F w = iterDslope k F 0 + w * dslope (iterDslope k F) 0 w
      linear_combination -hstep
    rw [ih, hrec, Finset.sum_range_succ]
    ring

private lemma iteratedDeriv_pow_succ_mul_zero (N : ℕ) {H : ℂ → ℂ} (hH : ContDiffAt ℂ N H 0) :
    iteratedDeriv N (fun v : ℂ ↦ v ^ (N + 1) * H v) 0 = 0 := by
  have hpow : ContDiffAt ℂ N (fun v : ℂ ↦ v ^ (N + 1)) 0 :=
    (contDiff_id.pow (N + 1)).contDiffAt
  change iteratedDeriv N ((fun v : ℂ ↦ v ^ (N + 1)) * H) 0 = 0
  rw [iteratedDeriv_mul hpow hH]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_ne : i ≠ N + 1 := (Finset.mem_range.mp hi).ne
  rw [iteratedDeriv_fun_pow_zero]
  simp [hi_ne]

private lemma iterDslope_zero_eq_taylorCoeffZero (N : ℕ) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) :
    iterDslope N F 0 = taylorCoeffZero F N := by
  have hfun : F = fun w ↦ (∑ j ∈ Finset.range (N + 1), iterDslope j F 0 * w ^ j) +
      w ^ (N + 1) * iterDslope (N + 1) F w :=
    funext (eq_sum_add_pow_mul_iterDslope (N + 1) F)
  have hpoly_cd : ContDiffAt ℂ N
      (fun w : ℂ ↦ ∑ j ∈ Finset.range (N + 1), iterDslope j F 0 * w ^ j) 0 :=
    ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (contDiff_id.pow j).contDiffAt
  have hrem_fun_cd : ContDiffAt ℂ N (iterDslope (N + 1) F) 0 :=
    (((differentiableOn_iterDslope (N + 1) hF).contDiffOn (n := ∞) isOpen_ball).contDiffAt
      (ball_mem_nhds 0 one_pos)).of_le (by simp)
  have hrem_cd : ContDiffAt ℂ N (fun w : ℂ ↦ w ^ (N + 1) * iterDslope (N + 1) F w) 0 :=
    (contDiff_id.pow (N + 1)).contDiffAt.mul hrem_fun_cd
  have hiter : iteratedDeriv N F 0 =
      iteratedDeriv N (fun w : ℂ ↦ ∑ j ∈ Finset.range (N + 1), iterDslope j F 0 * w ^ j) 0 +
        iteratedDeriv N (fun w : ℂ ↦ w ^ (N + 1) * iterDslope (N + 1) F w) 0 := by
    conv_lhs => rw [hfun]
    exact iteratedDeriv_fun_add hpoly_cd hrem_cd
  rw [iteratedDeriv_pow_succ_mul_zero N hrem_fun_cd, add_zero,
    iteratedDeriv_fun_sum fun j _ ↦ contDiffAt_const.mul (contDiff_id.pow j).contDiffAt] at hiter
  have hsum_eval :
      (∑ j ∈ Finset.range (N + 1),
        iteratedDeriv N (fun w : ℂ ↦ iterDslope j F 0 * w ^ j) 0) =
        iterDslope N F 0 * (N.factorial : ℂ) := by
    rw [Finset.sum_eq_single N]
    · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      simp
    · intro j _ hj_ne
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      simp [hj_ne.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hmem
  rw [hsum_eval] at hiter
  have hfact_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [taylorCoeffZero_def, hiter, mul_div_cancel_right₀ _ hfact_ne]

private lemma eq_sum_taylorCoeffZero_add_pow_mul_iterDslope (N : ℕ) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (w : ℂ) :
    F w = (∑ j ∈ Finset.range N, taylorCoeffZero F j * w ^ j) + w ^ N * iterDslope N F w := by
  rw [eq_sum_add_pow_mul_iterDslope N F w]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterDslope_zero_eq_taylorCoeffZero j hF]

end TaylorRemainderAux

/-! ### 3. Wiener's coefficient inequality -/

section WienerInequality

private lemma rootOfUnity_pow_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) ^ m = 1 ↔ n ∣ m := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [← exp_natCast_mul]
  constructor
  · intro hexp
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hrew :
        (m : ℂ) * (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) =
          (((m : ℝ) / (n : ℝ) : ℝ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hrew] at hk
    have heq_c := mul_right_cancel₀ h2pi hk
    have hre : (m : ℝ) / (n : ℝ) = (k : ℝ) := by
      have h1 := congrArg Complex.re heq_c
      simpa using h1
    have hmul : ((m : ℤ) : ℝ) = (((n : ℤ) * k : ℤ) : ℝ) := by
      push_cast
      field_simp [hn_ne] at hre
      linarith
    have hint : (m : ℤ) = (n : ℤ) * k := by exact_mod_cast hmul
    exact Int.ofNat_dvd.mp ⟨k, hint⟩
  · rintro ⟨q, rfl⟩
    have harg :
        ((n * q : ℕ) : ℂ) * (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) =
          (q : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      push_cast
      field_simp [hn_c]
    rw [harg]
    exact Complex.exp_eq_one_iff.mpr ⟨q, rfl⟩

private lemma inv_natCast_mul_sum_rootOfUnity_pow {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n,
        (Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) ^ m) ^ j =
      if n ∣ m then 1 else 0 := by
  set ζ : ℂ := Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I)
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  split_ifs with hdvd
  · have h1 : ζ ^ m = 1 := (rootOfUnity_pow_eq_one_iff hn m).mpr hdvd
    simp [h1, hn_c]
  · have hne1 : ζ ^ m ≠ 1 := fun h1 ↦ hdvd ((rootOfUnity_pow_eq_one_iff hn m).mp h1)
    have hzn : ζ ^ n = 1 := (rootOfUnity_pow_eq_one_iff hn n).mpr dvd_rfl
    rw [geom_sum_eq hne1, ← pow_mul, mul_comm m n, pow_mul, hzn, one_pow, sub_self, zero_div,
      mul_zero]

private lemma norm_zero_le_one_of_differentiableOn_of_pow_mul_le {n : ℕ} {Q : ℂ → ℂ}
    (hQ : DifferentiableOn ℂ Q (ball (0 : ℂ) 1))
    (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ n * Q z‖ ≤ 1) :
    ‖Q 0‖ ≤ 1 := by
  have hioo : Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi (1 / 2 : ℝ), isOpen_Ioi.mem_nhds (by norm_num), fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  have hlim : Tendsto (fun r : ℝ ↦ (r ^ n)⁻¹) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun r : ℝ ↦ (r ^ n)⁻¹) 1 :=
      (continuousAt_id.pow n).inv₀ (by simp)
    simpa using hc.continuousWithinAt (s := Iio 1) |>.tendsto
  refine ge_of_tendsto hlim ?_
  filter_upwards [hioo] with r hr
  have hr_pos : 0 < r := lt_trans (by norm_num) hr.1
  have hcl_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr.2
  have hdcc : DiffContOnCl ℂ Q (ball (0 : ℂ) r) :=
    ⟨hQ.mono (ball_subset_closedBall.trans hcl_sub),
      hQ.continuousOn.mono (closure_ball_subset_closedBall.trans hcl_sub)⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdcc ?_
    (subset_closure (mem_ball_self hr_pos))
  intro w hw
  have hw_norm : ‖w‖ = r := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw)
  have hw_ball : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hw_norm]
    exact hr.2
  have hle := hbd w hw_ball
  rw [norm_mul, norm_pow, hw_norm] at hle
  have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
  rwa [← mul_one (r ^ n)⁻¹, le_inv_mul_iff₀ hrn_pos]

/-- **Wiener's coefficient inequality**: if $f : \mathbb{C} \to \mathbb{C}$ is holomorphic on
`Metric.ball (0 : ℂ) 1` and maps `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`, then
for every integer $n \ge 1$,
$$\|a_n(f)\| \le 1 - \|f(0)\|^2.$$ -/
theorem norm_taylorCoeffZero_le_one_sub_norm_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  have hf0_le : ‖f 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  rcases eq_or_lt_of_le hf0_le with hf0_eq | hf0_lt
  · rw [taylorCoeffZero_eq_zero_of_mapsTo_closedBall_of_norm_zero_eq_one hf hmaps hf0_eq hn,
      hf0_eq, norm_zero, one_pow, sub_self]
  · set ζ : ℂ := Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I)
    have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I (2 * Real.pi / n)
    have hn_pos : 0 < n := hn
    have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hrot_maps : ∀ j : ℕ, MapsTo (fun z : ℂ ↦ ζ ^ j * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro j z hz
      rw [mem_ball_zero_iff, norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
      exact mem_ball_zero_iff.mp hz
    let F : ℂ → ℂ := fun z ↦ (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, f (ζ ^ j * z)
    have hF_sum : DifferentiableOn ℂ (∑ j ∈ Finset.range n, fun z ↦ f (ζ ^ j * z))
        (ball (0 : ℂ) 1) :=
      DifferentiableOn.sum fun j _ ↦ hf.comp (differentiableOn_id.const_mul (ζ ^ j)) (hrot_maps j)
    have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) := by
      simpa only [F, Finset.sum_apply] using hF_sum.const_mul (n : ℂ)⁻¹
    have hF_closed : MapsTo F (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
      intro z hz
      rw [mem_closedBall_zero_iff]
      calc
        ‖F z‖ = ‖(n : ℂ)⁻¹‖ * ‖∑ j ∈ Finset.range n, f (ζ ^ j * z)‖ := norm_mul _ _
        _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖f (ζ ^ j * z)‖ := by
          rw [norm_inv, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _j ∈ Finset.range n, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          exact mem_closedBall_zero_iff.mp (hmaps (hrot_maps j hz))
        _ = 1 := by simp [hn_r]
    have hF0 : F 0 = f 0 := by
      simp [F, hn_c]
    have hF_open : MapsTo F (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      mapsTo_ball_of_mapsTo_closedBall_of_norm_lt_one hF_diff hF_closed (mem_ball_self one_pos)
        (hF0 ▸ hf0_lt)
    have hF_hasSum : ∀ z ∈ ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ (if n ∣ m then taylorCoeffZero f m else 0) * z ^ m) (F z) := by
      intro z hz
      have hsum_j : ∀ j ∈ Finset.range n,
          HasSum (fun m : ℕ ↦ taylorCoeffZero f m * (ζ ^ j * z) ^ m) (f (ζ ^ j * z)) :=
        fun j _ ↦ hasSum_taylorCoeffZero_mul_pow hf (hrot_maps j hz)
      have havg := (hasSum_sum hsum_j).mul_left (n : ℂ)⁻¹
      refine havg.congr_fun fun m ↦ ?_
      have hterm :
          (n : ℂ)⁻¹ * (∑ j ∈ Finset.range n, taylorCoeffZero f m * (ζ ^ j * z) ^ m) =
            taylorCoeffZero f m * ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (ζ ^ m) ^ j) * z ^ m := by
        have hrew : ∀ j : ℕ,
            taylorCoeffZero f m * (ζ ^ j * z) ^ m =
              (taylorCoeffZero f m * z ^ m) * (ζ ^ m) ^ j := fun j ↦ by
          rw [mul_pow, ← pow_mul, mul_comm j m, pow_mul]
          ring
        simp_rw [hrew, ← Finset.mul_sum]
        ring
      rw [hterm, inv_natCast_mul_sum_rootOfUnity_pow hn m]
      split_ifs <;> ring
    have hF_coeff : ∀ m : ℕ,
        taylorCoeffZero F m = if n ∣ m then taylorCoeffZero f m else 0 :=
      taylorCoeffZero_eq_of_hasSum_on_ball hF_hasSum
    have hF_sub : ∀ z : ℂ, F z - f 0 = z ^ n * iterDslope n F z := by
      intro z
      have hexp := eq_sum_taylorCoeffZero_add_pow_mul_iterDslope n hF_diff z
      have hinit : ∑ j ∈ Finset.range n, taylorCoeffZero F j * z ^ j = f 0 := by
        rw [Finset.sum_eq_single 0]
        · simp [hF0]
        · intro j hj hj0
          have hndvd : ¬ n ∣ j := fun hdvd ↦
            (Finset.mem_range.mp hj).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdvd)
          simp [hF_coeff j, hndvd]
        · intro hmem
          exact absurd (Finset.mem_range.mpr hn_pos) hmem
      rw [hinit] at hexp
      linear_combination hexp
    let Q : ℂ → ℂ := fun z ↦ iterDslope n F z / (1 - conj (f 0) * F z)
    have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, (1 : ℂ) - conj (f 0) * F z ≠ 0 := by
      intro z hz
      exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp (hF_open hz)).le hf0_lt
    have hQ_diff : DifferentiableOn ℂ Q (ball (0 : ℂ) 1) :=
      (differentiableOn_iterDslope n hF_diff).div
        ((differentiableOn_const (1 : ℂ)).sub (hF_diff.const_mul (conj (f 0)))) hden_ne
    have hQ_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ n * Q z‖ ≤ 1 := by
      intro z hz
      have hmoeb : z ^ n * Q z = (F z - f 0) / (1 - conj (f 0) * F z) := by
        dsimp only [Q]
        rw [← mul_div_assoc, ← hF_sub z]
      rw [hmoeb]
      exact (mem_ball_zero_iff.mp
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hf0_lt (hF_open hz))).le
    have hQ0_le : ‖Q 0‖ ≤ 1 := norm_zero_le_one_of_differentiableOn_of_pow_mul_le hQ_diff hQ_bd
    have hR0 : iterDslope n F 0 = taylorCoeffZero f n := by
      simp [iterDslope_zero_eq_taylorCoeffZero n hF_diff, hF_coeff n]
    have hden0 : ‖(1 : ℂ) - conj (f 0) * f 0‖ = 1 - ‖f 0‖ ^ 2 :=
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hf0_lt.le
    have h1f0_pos : 0 < 1 - ‖f 0‖ ^ 2 := by nlinarith [norm_nonneg (f 0)]
    dsimp only [Q] at hQ0_le
    rw [hR0, hF0, norm_div, hden0, div_le_one h1f0_pos] at hQ0_le
    exact hQ0_le

/-- Specialization of Wiener's inequality at $n = 1$: for every holomorphic map
$f : B(0, 1) \to \overline{B(0, 1)}$, $\|f'(0)\| \le 1 - \|f(0)\|^2$. -/
theorem norm_deriv_zero_le_one_sub_norm_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    ‖deriv f 0‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  simpa only [taylorCoeffZero_one] using norm_taylorCoeffZero_le_one_sub_norm_sq hf hmaps le_rfl

/-- Homogeneous $H^\infty(B(0, 1))$ form of Wiener's inequality: for $f \in H^\infty(B(0, 1))$
with $M = \|f\|_{H^\infty(B(0, 1))}$ and every $n \ge 1$,
$$M \|a_n(f)\| \le M^2 - \|f(0)\|^2.$$ -/
theorem IsBoundedHolomorphicOn.supNorm_mul_norm_taylorCoeffZero_le {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f) {n : ℕ} (hn : 1 ≤ n) :
    BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f * ‖taylorCoeffZero f n‖ ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f ^ 2 - ‖f 0‖ ^ 2 := by
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f
  have hM_nn : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg (ball (0 : ℂ) 1) f
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hf0 : f 0 = 0 :=
      hf.eqOn_zero_of_supNorm_ball_eq_zero hM0.symm (mem_ball_self one_pos)
    simp [← hM0, hf0]
  · have hw := norm_taylorCoeffZero_le_one_sub_norm_sq
      hf.differentiableOn_div_supNorm hf.mapsTo_closedBall_div_supNorm hn
    rw [taylorCoeffZero_div_const, norm_div, norm_div, Complex.norm_of_nonneg hM_nn,
      div_pow] at hw
    have hmul := mul_le_mul_of_nonneg_left hw (sq_nonneg M)
    calc
      M * ‖taylorCoeffZero f n‖
          = M ^ 2 * (‖taylorCoeffZero f n‖ / M) := by field_simp [hMpos.ne']
      _ ≤ M ^ 2 * (1 - ‖f 0‖ ^ 2 / M ^ 2) := hmul
      _ = M ^ 2 - ‖f 0‖ ^ 2 := by
            field_simp [hMpos.ne']

/-- Divided $H^\infty(B(0, 1))$ form of Wiener's inequality when
$M = \|f\|_{H^\infty(B(0, 1))} > 0$: for every $n \ge 1$,
$\|a_n(f)\| \le M - \|f(0)\|^2 / M$. -/
theorem IsBoundedHolomorphicOn.norm_taylorCoeffZero_le_supNorm_sub_div {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f)
    (hpos : 0 < BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f -
        ‖f 0‖ ^ 2 / BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f := by
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f
  have h := hf.supNorm_mul_norm_taylorCoeffZero_le hn
  rw [← le_div_iff₀' hpos] at h
  dsimp only [M] at *
  refine h.trans_eq ?_
  field_simp [hpos.ne']

end WienerInequality

/-! ### 4. Ruscheweyh's higher-order Schwarz–Pick inequality -/

section RuscheweyhInequality

private lemma hasDerivAt_inv_one_sub_mul_pow (α : ℂ) (j : ℕ) {v : ℂ} (hv : 1 - α * v ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ ((1 - α * w) ^ (j + 1))⁻¹)
      (((j + 1 : ℕ) : ℂ) * α * ((1 - α * v) ^ (j + 2))⁻¹) v := by
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - α * w) (-α) v := by
    simpa using ((hasDerivAt_id v).const_mul α).const_sub (1 : ℂ)
  have hpow : HasDerivAt (fun w : ℂ ↦ (1 - α * w) ^ (j + 1))
      (((j + 1 : ℕ) : ℂ) * (1 - α * v) ^ j * (-α)) v := by
    simpa only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right] using hlin.fun_pow (j + 1)
  refine (hpow.inv (pow_ne_zero (j + 1) hv)).congr_deriv ?_
  field_simp [hv]
  ring

private lemma iteratedDeriv_inv_one_sub_mul_pow_zero (α : ℂ) (m j : ℕ) :
    iteratedDeriv m (fun v : ℂ ↦ ((1 - α * v) ^ (j + 1))⁻¹) 0 =
      (((m + j).choose m * m.factorial : ℕ) : ℂ) * α ^ m := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    let U : Set ℂ := {v : ℂ | 1 - α * v ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have h0U : (0 : ℂ) ∈ U := by simp [U]
    have hderiv_eq : EqOn (deriv (fun w : ℂ ↦ ((1 - α * w) ^ (j + 1))⁻¹))
        (fun w : ℂ ↦ ((j + 1 : ℕ) : ℂ) * α * ((1 - α * w) ^ (j + 2))⁻¹) U :=
      fun _ hv ↦ (hasDerivAt_inv_one_sub_mul_pow α j hv).deriv
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_of_isOpen hU_open m h0U,
      iteratedDeriv_const_mul_field, ih (j + 1)]
    have hchoose : (m + j + 1).choose (m + 1) * (m + 1) = (m + j + 1).choose m * (j + 1) := by
      have h := Nat.choose_succ_right_eq (m + j + 1) m
      rw [show m + j + 1 - m = j + 1 by omega] at h
      exact h
    have hnat :
        (j + 1) * ((m + (j + 1)).choose m * m.factorial) =
          (m + 1 + j).choose (m + 1) * (m + 1).factorial := by
      rw [Nat.factorial_succ, show m + (j + 1) = m + j + 1 by omega]
      calc
        (j + 1) * ((m + j + 1).choose m * m.factorial)
            = ((m + j + 1).choose m * (j + 1)) * m.factorial := by ring
        _ = ((m + j + 1).choose (m + 1) * (m + 1)) * m.factorial := by rw [← hchoose]
        _ = (m + 1 + j).choose (m + 1) * ((m + 1) * m.factorial) := by
          have heq : m + j + 1 = m + 1 + j := by omega
          rw [heq]
          ring
    calc
      ((j + 1 : ℕ) : ℂ) * α * ((((m + (j + 1)).choose m * m.factorial : ℕ) : ℂ) * α ^ m)
          = (((j + 1) * ((m + (j + 1)).choose m * m.factorial) : ℕ) : ℂ) * (α * α ^ m) := by
            push_cast
            ring
      _ = (((m + 1 + j).choose (m + 1) * (m + 1).factorial : ℕ) : ℂ) * α ^ (m + 1) := by
            rw [hnat, pow_succ']

private lemma iteratedDeriv_pow_mul_inv_one_sub_mul_pow_zero (α : ℂ) (p j : ℕ) (hj : j ≤ p) :
    iteratedDeriv (p + 1) (fun v : ℂ ↦ v ^ (j + 1) * ((1 - α * v) ^ (j + 1))⁻¹) 0 =
      (((p + 1).factorial * p.choose j : ℕ) : ℂ) * α ^ (p - j) := by
  have hpow_cd : ContDiffAt ℂ (p + 1) (fun v : ℂ ↦ v ^ (j + 1)) 0 :=
    (contDiff_id.pow (j + 1)).contDiffAt
  have hinv_cd : ContDiffAt ℂ (p + 1) (fun v : ℂ ↦ ((1 - α * v) ^ (j + 1))⁻¹) 0 :=
    ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).pow (j + 1)).inv (by simp)
  change iteratedDeriv (p + 1)
    ((fun v : ℂ ↦ v ^ (j + 1)) * (fun v : ℂ ↦ ((1 - α * v) ^ (j + 1))⁻¹)) 0 = _
  rw [iteratedDeriv_mul hpow_cd hinv_cd, Finset.sum_eq_single (j + 1)]
  · have hsub : p + 1 - (j + 1) = p - j := Nat.succ_sub_succ_eq_sub p j
    have hadd : p - j + j = p := Nat.sub_add_cancel hj
    rw [iteratedDeriv_fun_pow_zero]
    simp only [↓reduceIte, hsub, iteratedDeriv_inv_one_sub_mul_pow_zero α (p - j) j, hadd,
      Nat.choose_symm hj]
    have hfact : (p + 1).choose (j + 1) * (j + 1).factorial * (p - j).factorial =
        (p + 1).factorial := by
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hj)
    calc
      ((p + 1).choose (j + 1) : ℂ) * ((j + 1).factorial : ℂ) *
          (((p.choose j * (p - j).factorial : ℕ) : ℂ) * α ^ (p - j))
          = ((((p + 1).choose (j + 1) * (j + 1).factorial * (p - j).factorial) *
              p.choose j : ℕ) : ℂ) * α ^ (p - j) := by
            push_cast
            ring
      _ = (((p + 1).factorial * p.choose j : ℕ) : ℂ) * α ^ (p - j) := by rw [hfact]
  · intro i _ hi_ne
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi_ne]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.succ_le_succ hj))) hmem

private lemma iteratedDeriv_div_factorial_eq_sum_moebius {f : ℂ → ℂ}
    {z : ℂ} (hz_lt : ‖z‖ < 1) (p : ℕ)
    (hF_diff : DifferentiableOn ℂ (f ∘ fun w ↦ (w - (-z)) / (1 - conj (-z) * w)) (ball (0 : ℂ) 1)) :
    iteratedDeriv (p + 1) f z / ((p + 1).factorial : ℂ) =
      ∑ j ∈ Finset.range (p + 1),
        taylorCoeffZero (f ∘ fun w ↦ (w - (-z)) / (1 - conj (-z) * w)) (j + 1) *
          (1 - conj z * z)⁻¹ ^ (j + 1) * (p.choose j : ℂ) *
          (conj z / (1 - conj z * z)) ^ (p - j) := by
  let mob : ℂ → ℂ := fun w ↦ (w - (-z)) / (1 - conj (-z) * w)
  let F : ℂ → ℂ := f ∘ mob
  have hF0 : F 0 = f z := by simp [F, mob]
  let δ : ℂ := 1 - conj z * z
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z_pos : 0 < 1 - ‖z‖ := by linarith
  have hδ_norm : ‖δ‖ = 1 - ‖z‖ ^ 2 :=
    TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hz_lt.le
  have hδ_ne : δ ≠ 0 := norm_ne_zero_iff.mp (hδ_norm.symm ▸ h1z2_pos.ne')
  let α : ℂ := conj z / δ
  let ψ : ℂ → ℂ := fun v ↦ ((z + v) - z) / (1 - conj z * (z + v))
  have hshift_maps : MapsTo (fun v : ℂ ↦ z + v) (ball (0 : ℂ) (1 - ‖z‖)) (ball (0 : ℂ) 1) := by
    intro v hv
    rw [mem_ball_zero_iff] at hv ⊢
    linarith [norm_add_le z v]
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) (1 - ‖z‖)) (ball (0 : ℂ) 1) := fun v hv ↦
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz_lt (hshift_maps hv)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) (1 - ‖z‖)) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hz_lt).comp
      (differentiableOn_id.const_add z) hshift_maps
  have hden_eq : ∀ v : ℂ, 1 - conj z * (z + v) = δ * (1 - α * v) := fun v ↦ by
    dsimp only [α]
    field_simp [hδ_ne]
    dsimp only [δ]
    ring
  have h1αv_ne : ∀ v ∈ ball (0 : ℂ) (1 - ‖z‖), 1 - α * v ≠ 0 := by
    intro v hv h0
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hshift_maps hv)).le hz_lt (by rw [hden_eq v, h0, mul_zero])
  have hψ_fac : ∀ v : ℂ, ψ v = δ⁻¹ * v * (1 - α * v)⁻¹ := fun v ↦ by
    dsimp only [ψ]; rw [add_sub_cancel_left, hden_eq v, div_eq_mul_inv, mul_inv]; ring
  let H : ℂ → ℂ := fun v ↦ (δ⁻¹ * (1 - α * v)⁻¹) ^ (p + 2) * iterDslope (p + 2) F (ψ v)
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) (1 - ‖z‖)) :=
    (((((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul α)).inv h1αv_ne
      |>.const_mul δ⁻¹).pow (p + 2)).mul
      ((differentiableOn_iterDslope (p + 2) hF_diff).comp hψ_diff hψ_maps))
  have hH_cd : ContDiffAt ℂ ((p + 1 : ℕ) : WithTop ℕ∞) H 0 :=
    ((hH_diff.contDiffOn (n := ∞) isOpen_ball).contDiffAt (ball_mem_nhds 0 h1z_pos)).of_le
      (by simp)
  let S : ℂ → ℂ := fun v ↦ f z +
    ((∑ j ∈ Finset.range (p + 1),
      (taylorCoeffZero F (j + 1) * δ⁻¹ ^ (j + 1)) *
        (v ^ (j + 1) * ((1 - α * v) ^ (j + 1))⁻¹)) + v ^ (p + 2) * H v)
  have heq_on : EqOn (fun v : ℂ ↦ f (z + v)) S (ball (0 : ℂ) (1 - ‖z‖)) := by
    intro v hv
    have hinv_mob_ψ : mob (ψ v) = z + v := by
      simpa [mob, ψ] using
        TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz_lt (hshift_maps hv)
    have hfzv : f (z + v) = F (ψ v) := by simp [F, hinv_mob_ψ]
    have hF_exp : F (ψ v) =
        ∑ j ∈ Finset.range (p + 2), taylorCoeffZero F j * (ψ v) ^ j +
          (ψ v) ^ (p + 2) * iterDslope (p + 2) F (ψ v) :=
      eq_sum_taylorCoeffZero_add_pow_mul_iterDslope (p + 2) hF_diff (ψ v)
    dsimp only
    rw [hfzv, hF_exp, Finset.sum_range_succ', taylorCoeffZero_zero, hF0, pow_zero, mul_one]
    dsimp only [S, H]
    have hsum_eq :
        (∑ j ∈ Finset.range (p + 1), taylorCoeffZero F (j + 1) * (ψ v) ^ (j + 1)) =
        ∑ j ∈ Finset.range (p + 1), (taylorCoeffZero F (j + 1) * δ⁻¹ ^ (j + 1)) *
          (v ^ (j + 1) * ((1 - α * v) ^ (j + 1))⁻¹) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hψ_fac v, mul_pow, inv_pow]
      ring
    have hrem_eq :
        (ψ v) ^ (p + 2) * iterDslope (p + 2) F (ψ v) =
          v ^ (p + 2) * ((δ⁻¹ * (1 - α * v)⁻¹) ^ (p + 2) * iterDslope (p + 2) F (ψ v)) := by
      nth_rw 1 [hψ_fac v]; rw [mul_pow, mul_pow, mul_pow]; ring
    rw [hsum_eq, hrem_eq]; ring
  have hiter_shift : iteratedDeriv (p + 1) f z = iteratedDeriv (p + 1) S 0 := by
    have h1 : iteratedDeriv (p + 1) (fun v : ℂ ↦ f (z + v)) 0 = iteratedDeriv (p + 1) f z := by
      simpa using congr_fun (iteratedDeriv_comp_const_add (p + 1) f z) 0
    rw [← h1]
    exact heq_on.iteratedDeriv_of_isOpen isOpen_ball (p + 1) (mem_ball_self h1z_pos)
  have hterm_cd : ∀ j ∈ Finset.range (p + 1), ContDiffAt ℂ ((p + 1 : ℕ) : WithTop ℕ∞)
      (fun v : ℂ ↦ (taylorCoeffZero F (j + 1) * δ⁻¹ ^ (j + 1)) *
        (v ^ (j + 1) * ((1 - α * v) ^ (j + 1))⁻¹)) 0 := fun j _ ↦
    contDiffAt_const.mul ((contDiffAt_id.pow (j + 1)).mul
      (((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).pow (j + 1)).inv (by simp)))
  have hpoly_cd : ContDiffAt ℂ ((p + 1 : ℕ) : WithTop ℕ∞)
      (fun v : ℂ ↦ ∑ j ∈ Finset.range (p + 1),
        (taylorCoeffZero F (j + 1) * δ⁻¹ ^ (j + 1)) *
          (v ^ (j + 1) * ((1 - α * v) ^ (j + 1))⁻¹)) 0 := by
    simpa only [Finset.sum_apply] using ContDiffAt.sum hterm_cd
  have hrem_cd : ContDiffAt ℂ ((p + 1 : ℕ) : WithTop ℕ∞)
      (fun v : ℂ ↦ v ^ (p + 2) * H v) 0 :=
    (contDiffAt_id.pow (p + 2)).mul hH_cd
  have hS_deriv : iteratedDeriv (p + 1) S 0 =
      ∑ j ∈ Finset.range (p + 1),
        iteratedDeriv (p + 1) (fun v : ℂ ↦ (taylorCoeffZero F (j + 1) * δ⁻¹ ^ (j + 1)) *
          (v ^ (j + 1) * ((1 - α * v) ^ (j + 1))⁻¹)) 0 := by
    dsimp only [S]
    rw [iteratedDeriv_const_add (Nat.succ_pos p),
      iteratedDeriv_fun_add hpoly_cd hrem_cd,
      iteratedDeriv_pow_succ_mul_zero (p + 1) hH_cd, add_zero,
      iteratedDeriv_fun_sum hterm_cd]
  rw [hS_deriv] at hiter_shift
  have hfact_c : ((p + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 1))
  rw [hiter_shift, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_pow_mul_inv_one_sub_mul_pow_zero α p j hj_le]
  have hF_c : taylorCoeffZero F (j + 1) =
      taylorCoeffZero (f ∘ fun w ↦ (w - (-z)) / (1 - conj (-z) * w)) (j + 1) := rfl
  rw [← hF_c]
  dsimp only [δ, α]
  push_cast
  have hcancel : ∀ X : ℂ,
      (X * (1 - conj z * z)⁻¹ ^ (j + 1) *
        (((p + 1).factorial : ℂ) * (p.choose j : ℂ) *
          (conj z / (1 - conj z * z)) ^ (p - j))) / ((p + 1).factorial : ℂ) =
      X * (1 - conj z * z)⁻¹ ^ (j + 1) * (p.choose j : ℂ) *
        (conj z / (1 - conj z * z)) ^ (p - j) := fun X ↦ by
    have h1 : X * (1 - conj z * z)⁻¹ ^ (j + 1) *
        (((p + 1).factorial : ℂ) * (p.choose j : ℂ) *
          (conj z / (1 - conj z * z)) ^ (p - j)) =
        (X * (1 - conj z * z)⁻¹ ^ (j + 1) * (p.choose j : ℂ) *
          (conj z / (1 - conj z * z)) ^ (p - j)) * ((p + 1).factorial : ℂ) := by ring
    rw [h1, mul_div_cancel_right₀ _ hfact_c]
  simpa only [← mul_assoc] using hcancel (taylorCoeffZero F (j + 1))

/-- **Ruscheweyh's higher-order Schwarz–Pick inequality**: if $f : \mathbb{C} \to \mathbb{C}$ is
holomorphic on `Metric.ball (0 : ℂ) 1` and maps `Metric.ball (0 : ℂ) 1` into
`Metric.closedBall (0 : ℂ) 1`, then for every $z \in B(0, 1)$ and every integer $n \ge 1$,
$$\frac{\|f^{(n)}(z)\|}{n!} \le \frac{1 - \|f(z)\|^2}{(1 - \|z\|)^{n - 1} (1 - \|z\|^2)}.$$ -/
theorem norm_iteratedDeriv_div_factorial_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n f z‖ / (n.factorial : ℝ) ≤
      (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2)) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hfz_le : ‖f z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps hz)
  rcases eq_or_lt_of_le hfz_le with hfz_eq | hfz_lt
  · have hconst := eqOn_const_of_mapsTo_closedBall_of_norm_eq_one hf hmaps hz hfz_eq
    have hiter0 : iteratedDeriv n f z = 0 := by
      rw [hconst.iteratedDeriv_of_isOpen isOpen_ball n hz, iteratedDeriv_const]
      simp [Nat.pos_iff_ne_zero.mp hn]
    rw [hiter0, norm_zero, zero_div, hfz_eq, one_pow, sub_self, zero_div]
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hneg_z : ‖(-z : ℂ)‖ < 1 := by simpa using hz_lt
    let mob : ℂ → ℂ := fun w ↦ (w - (-z)) / (1 - conj (-z) * w)
    let F : ℂ → ℂ := f ∘ mob
    have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
      hf.comp (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_z)
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_z)
    have hF_maps : MapsTo F (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
      hmaps.comp (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_z)
    have hF0 : F 0 = f z := by simp [F, mob]
    let δ : ℂ := 1 - conj z * z
    let α : ℂ := conj z / δ
    have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1z_pos : 0 < 1 - ‖z‖ := by linarith
    have h1z2_inv_nn : 0 ≤ (1 - ‖z‖ ^ 2)⁻¹ := inv_nonneg.mpr h1z2_pos.le
    have hδ_norm : ‖δ‖ = 1 - ‖z‖ ^ 2 :=
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hz_lt.le
    have hnorm_lhs :
        ‖iteratedDeriv (p + 1) f z‖ / ((p + 1).factorial : ℝ) =
          ‖iteratedDeriv (p + 1) f z / ((p + 1).factorial : ℂ)‖ := by
      rw [norm_div, Complex.norm_natCast]
    rw [hnorm_lhs, iteratedDeriv_div_factorial_eq_sum_moebius hz_lt p hF_diff]
    have hwiener : ∀ j : ℕ, ‖taylorCoeffZero F (j + 1)‖ ≤ 1 - ‖f z‖ ^ 2 := fun j ↦ by
      simpa [hF0] using norm_taylorCoeffZero_le_one_sub_norm_sq hF_diff hF_maps (Nat.succ_pos j)
    have h1fz_nn : 0 ≤ 1 - ‖f z‖ ^ 2 := by nlinarith [norm_nonneg (f z)]
    have hα_norm : ‖α‖ = ‖z‖ * (1 - ‖z‖ ^ 2)⁻¹ := by
      dsimp only [α]
      rw [norm_div, norm_conj, hδ_norm, div_eq_mul_inv]
    have hδ_inv_norm : ‖δ⁻¹‖ = (1 - ‖z‖ ^ 2)⁻¹ := by
      rw [norm_inv, hδ_norm]
    calc
      ‖∑ j ∈ Finset.range (p + 1),
          taylorCoeffZero F (j + 1) * δ⁻¹ ^ (j + 1) * (p.choose j : ℂ) * α ^ (p - j)‖
          ≤ ∑ j ∈ Finset.range (p + 1),
              ‖taylorCoeffZero F (j + 1) * δ⁻¹ ^ (j + 1) * (p.choose j : ℂ) * α ^ (p - j)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (p + 1),
            (1 - ‖f z‖ ^ 2) *
              ((1 - ‖z‖ ^ 2)⁻¹ ^ (j + 1) * (p.choose j : ℝ) * ‖α‖ ^ (p - j)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hδ_inv_norm,
              Complex.norm_natCast, mul_assoc, mul_assoc,
              ← mul_assoc ((1 - ‖z‖ ^ 2)⁻¹ ^ (j + 1))]
            exact mul_le_mul_of_nonneg_right (hwiener j)
              (mul_nonneg (mul_nonneg (pow_nonneg h1z2_inv_nn _) (Nat.cast_nonneg _))
                (pow_nonneg (norm_nonneg α) _))
      _ = (1 - ‖f z‖ ^ 2) * (1 - ‖z‖ ^ 2)⁻¹ *
            ∑ j ∈ Finset.range (p + 1),
              ((1 - ‖z‖ ^ 2)⁻¹) ^ j * ‖α‖ ^ (p - j) * (p.choose j : ℝ) := by
            rw [← Finset.mul_sum, mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_succ']
            ring
      _ = (1 - ‖f z‖ ^ 2) * (1 - ‖z‖ ^ 2)⁻¹ * ((1 - ‖z‖ ^ 2)⁻¹ + ‖α‖) ^ p := by
            rw [← add_pow]
      _ = (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ ((p + 1) - 1) * (1 - ‖z‖ ^ 2)) := by
            have hsum_inv : (1 - ‖z‖ ^ 2)⁻¹ + ‖α‖ = (1 - ‖z‖)⁻¹ := by
              rw [hα_norm]
              have hfac : 1 - ‖z‖ ^ 2 = (1 + ‖z‖) * (1 - ‖z‖) := by ring
              have h1pz_ne : 1 + ‖z‖ ≠ 0 := by positivity
              rw [hfac]
              field_simp [h1pz_ne, h1z_pos.ne']
            rw [hsum_inv, Nat.add_sub_cancel, inv_pow]
            field_simp [h1z_pos.ne', h1z2_pos.ne']

/-- Factored denominator form of Ruscheweyh's higher-order Schwarz–Pick inequality: for every
holomorphic $f : B(0, 1) \to \overline{B(0, 1)}$, $z \in B(0, 1)$, and $n \ge 1$,
$$\frac{\|f^{(n)}(z)\|}{n!} \le \frac{1 - \|f(z)\|^2}{(1 + \|z\|) (1 - \|z\|)^n}.$$ -/
theorem norm_iteratedDeriv_div_factorial_le' {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n f z‖ / (n.factorial : ℝ) ≤
      (1 - ‖f z‖ ^ 2) / ((1 + ‖z‖) * (1 - ‖z‖) ^ n) := by
  refine (norm_iteratedDeriv_div_factorial_le hf hmaps hz hn).trans_eq ?_
  congr 1
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, pow_succ]
  ring

/-- Classical Schwarz–Pick derivative bound on `Metric.closedBall (0 : ℂ) 1`: for every holomorphic
map $f : B(0, 1) \to \overline{B(0, 1)}$ and $z \in B(0, 1)$,
$$\|f'(z)\| \le \frac{1 - \|f(z)\|^2}{1 - \|z\|^2}.$$ -/
theorem norm_deriv_le_one_sub_norm_sq_div_one_sub_norm_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv f z‖ ≤ (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  simpa [iteratedDeriv_one] using norm_iteratedDeriv_div_factorial_le hf hmaps hz le_rfl

/-- Homogeneous $H^\infty(B(0, 1))$ form of Ruscheweyh's higher-order Schwarz–Pick inequality: for
$f \in H^\infty(B(0, 1))$ with $M = \|f\|_{H^\infty(B(0, 1))}$, $z \in B(0, 1)$, and $n \ge 1$,
$$M \frac{\|f^{(n)}(z)\|}{n!} \le \frac{M^2 - \|f(z)\|^2}{(1 - \|z\|)^{n - 1} (1 - \|z\|^2)}.$$ -/
theorem IsBoundedHolomorphicOn.supNorm_mul_iteratedDeriv_div_factorial_le {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n) :
    BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f *
        (‖iteratedDeriv n f z‖ / (n.factorial : ℝ)) ≤
      (BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f ^ 2 - ‖f z‖ ^ 2) /
        ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2)) := by
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f
  have hM_nn : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg (ball (0 : ℂ) 1) f
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hfz : f z = 0 := hf.eqOn_zero_of_supNorm_ball_eq_zero hM0.symm hz
    simp [← hM0, hfz]
  · have hr := norm_iteratedDeriv_div_factorial_le
      hf.differentiableOn_div_supNorm hf.mapsTo_closedBall_div_supNorm hz hn
    rw [iteratedDeriv_div_const, norm_div, norm_div, Complex.norm_of_nonneg hM_nn,
      div_pow] at hr
    have hmul := mul_le_mul_of_nonneg_left hr (sq_nonneg M)
    have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    calc
      M * (‖iteratedDeriv n f z‖ / (n.factorial : ℝ))
          = M ^ 2 * (‖iteratedDeriv n f z‖ / M / (n.factorial : ℝ)) := by
            field_simp [hMpos.ne', hfact_ne]
      _ ≤ M ^ 2 * ((1 - ‖f z‖ ^ 2 / M ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2))) := hmul
      _ = (M ^ 2 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2)) := by
            rw [← mul_div_assoc]
            congr 1
            field_simp [hMpos.ne']

end RuscheweyhInequality

/-! ### 5. Real Blaschke involutions and extremal sharpness -/

section BlaschkeInvolution

/-- The real Möbius involution $h_a(z) = \frac{a - z}{1 - a z}$ on the unit disk (`a : ℝ`). -/
noncomputable def blaschkeInvol (a : ℝ) (z : ℂ) : ℂ :=
  ((a : ℂ) - z) / (1 - (a : ℂ) * z)

/-- Function-level unfolding of `Complex.blaschkeInvol`. -/
theorem blaschkeInvol_def (a : ℝ) :
    blaschkeInvol a = fun z : ℂ ↦ ((a : ℂ) - z) / (1 - (a : ℂ) * z) := rfl

/-- Pointwise evaluation of `Complex.blaschkeInvol`. -/
@[simp, grind =]
theorem blaschkeInvol_apply (a : ℝ) (z : ℂ) :
    blaschkeInvol a z = ((a : ℂ) - z) / (1 - (a : ℂ) * z) := rfl

/-- At the origin, `blaschkeInvol a 0 = a`. -/
theorem blaschkeInvol_zero_right (a : ℝ) :
    blaschkeInvol a 0 = (a : ℂ) := by
  simp [blaschkeInvol_apply]

/-- Along the negative real ray, `blaschkeInvol a (-r) = (a + r) / (1 + a * r)`. -/
theorem blaschkeInvol_neg_ofReal (a r : ℝ) :
    blaschkeInvol a (-(r : ℂ)) = (((a + r) / (1 + a * r) : ℝ) : ℂ) := by
  rw [blaschkeInvol_apply]
  push_cast
  ring

private lemma blaschkeInvol_eq_neg_moebius (a : ℝ) (z : ℂ) :
    blaschkeInvol a z = -((z - (a : ℂ)) / (1 - conj (a : ℂ) * z)) := by
  rw [blaschkeInvol_apply, Complex.conj_ofReal, ← neg_div, neg_sub]

/-- For $|a| < 1$, `Complex.blaschkeInvol a` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_blaschkeInvol {a : ℝ} (ha : |a| < 1) :
    DifferentiableOn ℂ (blaschkeInvol a) (ball (0 : ℂ) 1) := by
  have ha_c : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
  have hfun : blaschkeInvol a = fun z ↦ -((z - (a : ℂ)) / (1 - conj (a : ℂ) * z)) :=
    funext (blaschkeInvol_eq_neg_moebius a)
  rw [hfun]
  exact (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_c).neg

/-- For $|a| < 1$, `Complex.blaschkeInvol a` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_ball_blaschkeInvol {a : ℝ} (ha : |a| < 1) :
    MapsTo (blaschkeInvol a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have ha_c : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
  intro z hz
  rw [mem_ball_zero_iff, blaschkeInvol_eq_neg_moebius, norm_neg]
  exact mem_ball_zero_iff.mp
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_c hz)

/-- For $|a| < 1$, `Complex.blaschkeInvol a` maps `Metric.ball (0 : ℂ) 1` into
`Metric.closedBall (0 : ℂ) 1`. -/
theorem mapsTo_closedBall_blaschkeInvol {a : ℝ} (ha : |a| < 1) :
    MapsTo (blaschkeInvol a) (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
  (mapsTo_ball_blaschkeInvol ha).mono_right ball_subset_closedBall

/-- For $|a| < 1$, `Complex.blaschkeInvol a` belongs to $H^\infty(B(0, 1))$. -/
theorem isBoundedHolomorphicOn_blaschkeInvol {a : ℝ} (ha : |a| < 1) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (blaschkeInvol a) :=
  ⟨differentiableOn_blaschkeInvol ha, 1, zero_le_one,
    fun _ hz ↦ mem_closedBall_zero_iff.mp (mapsTo_closedBall_blaschkeInvol ha hz)⟩

/-- For $|a| < 1$, the $H^\infty(B(0, 1))$ supremum seminorm of `Complex.blaschkeInvol a` is
exactly $1$. -/
theorem supNorm_blaschkeInvol_eq_one {a : ℝ} (ha : |a| < 1) :
    BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) (blaschkeInvol a) = 1 := by
  refine le_antisymm
    (BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le zero_le_one
      fun _ hz ↦ mem_closedBall_zero_iff.mp (mapsTo_closedBall_blaschkeInvol ha hz)) ?_
  have ha_gt : -1 < a := (abs_lt.mp ha).1
  have h1pa_pos : 0 < 1 + a := by linarith
  have hioo : Ioo (max 0 (-a)) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi (max 0 (-a)), isOpen_Ioi.mem_nhds (max_lt zero_lt_one (by linarith)),
        fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  have hlim : Tendsto (fun r : ℝ ↦ (a + r) / (1 + a * r)) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun r : ℝ ↦ (a + r) / (1 + a * r)) 1 :=
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by linarith)
    have hval : (a + 1) / (1 + a * 1) = 1 := by
      rw [mul_one, add_comm a 1, div_self h1pa_pos.ne']
    simpa [mul_one, add_comm a 1, h1pa_pos.ne'] using
      hc.continuousWithinAt (s := Iio 1) |>.tendsto
  refine le_of_tendsto hlim ?_
  filter_upwards [hioo] with r hr
  have hr_nn : 0 ≤ r := (le_max_left 0 (-a)).trans hr.1.le
  have har_nn : 0 ≤ a + r := by linarith [le_max_right 0 (-a), hr.1]
  have hden_pos : 0 < 1 + a * r := by
    nlinarith [abs_lt.mp ha, hr.2]
  have hz_ball : -(r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hr_nn]
    exact hr.2
  have hle := BoundedHolomorphicAlg.norm_apply_le_supNorm
    (isBoundedHolomorphicOn_blaschkeInvol ha) hz_ball
  rwa [blaschkeInvol_neg_ofReal, Complex.norm_of_nonneg (div_nonneg har_nn hden_pos.le)] at hle

/-- Exact derivative of `Complex.blaschkeInvol a` at any point $z \in \mathbb{C}$ where
$1 - a z \ne 0$. -/
theorem hasDerivAt_blaschkeInvol (a : ℝ) {z : ℂ} (hz : (1 : ℂ) - (a : ℂ) * z ≠ 0) :
    HasDerivAt (blaschkeInvol a) (-((1 - (a : ℂ) ^ 2) / (1 - (a : ℂ) * z) ^ 2)) z := by
  have h := (TauCeti.hasDerivAt_unitDiscMoebiusFormula (a : ℂ) z
    (by simpa [Complex.conj_ofReal] using hz)).neg
  have hfun : (-fun w : ℂ ↦ (w - (a : ℂ)) / (1 - conj (a : ℂ) * w)) = blaschkeInvol a :=
    funext fun w ↦ (blaschkeInvol_eq_neg_moebius a w).symm
  rw [hfun, Complex.conj_ofReal, ← sq] at h
  exact h

/-- Exact $n$-th derivative ($n \ge 1$) of `Complex.blaschkeInvol a` divided by $n!$ whenever
$1 - a z \ne 0$:
$$\frac{h_a^{(n)}(z)}{n!} = -\frac{a^{n - 1} (1 - a^2)}{(1 - a z)^{n + 1}}.$$ -/
theorem iteratedDeriv_blaschkeInvol_div_factorial (a : ℝ) {z : ℂ}
    (hz : (1 : ℂ) - (a : ℂ) * z ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (blaschkeInvol a) z / (n.factorial : ℂ) =
      -((a : ℂ) ^ (n - 1) * (1 - (a : ℂ) ^ 2)) / (1 - (a : ℂ) * z) ^ (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let U : Set ℂ := {w : ℂ | (1 : ℂ) - (a : ℂ) * w ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
  have hzU : z ∈ U := hz
  have hderiv_eq : EqOn (deriv (blaschkeInvol a))
      (fun w : ℂ ↦ -((1 - (a : ℂ) ^ 2) * ((1 - (a : ℂ) * w) ^ 2)⁻¹)) U := by
    intro w hw
    rw [(hasDerivAt_blaschkeInvol a hw).deriv, div_eq_mul_inv]
  have hshift :
      iteratedDeriv m (fun w : ℂ ↦ -((1 - (a : ℂ) ^ 2) * ((1 - (a : ℂ) * w) ^ 2)⁻¹)) z =
        iteratedDeriv m
          (fun v : ℂ ↦ (-(1 - (a : ℂ) ^ 2) * ((1 - (a : ℂ) * z) ^ 2)⁻¹) *
            ((1 - ((a : ℂ) / (1 - (a : ℂ) * z)) * v) ^ 2)⁻¹) 0 := by
    have hc := congr_fun
      (iteratedDeriv_comp_const_add m
        (fun w : ℂ ↦ -((1 - (a : ℂ) ^ 2) * ((1 - (a : ℂ) * w) ^ 2)⁻¹)) z) 0
    simp only [add_zero] at hc
    rw [← hc]
    congr 1
    ext v
    have hlin : (1 : ℂ) - (a : ℂ) * (z + v) =
        (1 - (a : ℂ) * z) * (1 - ((a : ℂ) / (1 - (a : ℂ) * z)) * v) := by
      field_simp [hz]
      ring
    rw [hlin, mul_pow, mul_inv]
    ring
  rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_of_isOpen hU_open m hzU, hshift,
    iteratedDeriv_const_mul_field,
    iteratedDeriv_inv_one_sub_mul_pow_zero ((a : ℂ) / (1 - (a : ℂ) * z)) m 1]
  have hchoose : (m + 1).choose m * m.factorial = (m + 1).factorial := by
    rw [Nat.choose_succ_self_right, Nat.factorial_succ]
  have hfact_c : ((m + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  rw [hchoose, Nat.add_sub_cancel, div_pow]
  field_simp [hz, hfact_c]
  ring

/-- Positive-order Taylor coefficients ($n \ge 1$) of `Complex.blaschkeInvol a`:
$a_n(h_a) = -a^{n - 1} (1 - a^2)$. -/
theorem taylorCoeffZero_blaschkeInvol (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (blaschkeInvol a) n = -((a : ℂ) ^ (n - 1) * (1 - (a : ℂ) ^ 2)) := by
  rw [taylorCoeffZero_def,
    iteratedDeriv_blaschkeInvol_div_factorial a (by simp) hn]
  simp

/-- Power series expansion of `Complex.blaschkeInvol a` on `Metric.ball (0 : ℂ) 1` for
$|a| < 1$. -/
theorem hasSum_blaschkeInvol {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (if n = 0 then (a : ℂ) else -((a : ℂ) ^ (n - 1) * (1 - (a : ℂ) ^ 2))) *
      z ^ n) (blaschkeInvol a z) := by
  refine (hasSum_taylorCoeffZero_mul_pow (differentiableOn_blaschkeInvol ha) hz).congr_fun
    fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · simp [hn0, taylorCoeffZero_blaschkeInvol a (Nat.pos_of_ne_zero hn0)]

/-- Sharpness of Pick's invariant Schwarz upper bound
(`PaperLib.Complex.norm_le_add_div_one_add_mul`):
for every $a \ge 0$ and $r \ge 0$ (in particular $a, r \in [0, 1)$), `Complex.blaschkeInvol a`
attains exact equality at $z = -r$. -/
theorem norm_blaschkeInvol_neg_ofReal_eq_pick {a r : ℝ} (ha0 : 0 ≤ a) (hr0 : 0 ≤ r) :
    ‖blaschkeInvol a (-(r : ℂ))‖ =
      (‖(-(r : ℂ))‖ + ‖blaschkeInvol a 0‖) /
        (1 + ‖blaschkeInvol a 0‖ * ‖(-(r : ℂ))‖) := by
  have hden_pos : 0 < 1 + a * r := by positivity
  rw [blaschkeInvol_neg_ofReal, blaschkeInvol_zero_right, norm_neg,
    Complex.norm_of_nonneg hr0, Complex.norm_of_nonneg ha0,
    Complex.norm_of_nonneg (div_nonneg (by positivity) hden_pos.le), add_comm r a]

/-- Sharpness of Wiener's inequality (`Complex.norm_taylorCoeffZero_le_one_sub_norm_sq`) for every
order $n \ge 1$ and every initial modulus $a \in [0, 1)$: the holomorphic unit-disk self-map
$z \mapsto h_a(z^n)$ has value $a$ at $0$ and $n$-th Taylor coefficient of norm $1 - a^2$. -/
theorem norm_taylorCoeffZero_blaschkeInvol_comp_pow_eq {a : ℝ}
    (ha : |a| < 1) {n : ℕ} (hn : 1 ≤ n) :
    DifferentiableOn ℂ (fun z : ℂ ↦ blaschkeInvol a (z ^ n)) (ball (0 : ℂ) 1) ∧
      MapsTo (fun z : ℂ ↦ blaschkeInvol a (z ^ n)) (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      ‖taylorCoeffZero (fun z : ℂ ↦ blaschkeInvol a (z ^ n)) n‖ =
        1 - ‖(fun z : ℂ ↦ blaschkeInvol a (z ^ n)) 0‖ ^ 2 := by
  have hpow_maps : MapsTo (fun z : ℂ ↦ z ^ n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (Nat.pos_iff_ne_zero.mp hn)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ blaschkeInvol a (z ^ n)) (ball (0 : ℂ) 1) :=
    (differentiableOn_blaschkeInvol ha).comp (differentiableOn_id.pow n) hpow_maps
  have hmaps : MapsTo (fun z : ℂ ↦ blaschkeInvol a (z ^ n))
      (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
    (mapsTo_closedBall_blaschkeInvol ha).comp hpow_maps
  refine ⟨hdiff, hmaps, ?_⟩
  let H : ℂ → ℂ := fun z ↦
    -((a : ℂ) * (1 - (a : ℂ) ^ 2) * z ^ (n - 1) / (1 - (a : ℂ) * z ^ n))
  have hden_ne : (1 : ℂ) - (a : ℂ) * (0 : ℂ) ^ n ≠ 0 := by
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hn), mul_zero, sub_zero]
    exact one_ne_zero
  have hH_cd : ContDiffAt ℂ n H 0 := by
    dsimp only [H]
    fun_prop (disch := exact hden_ne)
  have hdecomp : ∀ z ∈ ball (0 : ℂ) 1,
      blaschkeInvol a (z ^ n) = (a : ℂ) - (1 - (a : ℂ) ^ 2) * z ^ n + z ^ (n + 1) * H z := by
    intro z hz
    have h1azn : (1 : ℂ) - (a : ℂ) * z ^ n ≠ 0 := by
      have ha_c : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
      simpa [Complex.conj_ofReal] using
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp (hpow_maps hz)).le ha_c
    have hpow_split : z ^ (n + 1) * z ^ (n - 1) = z ^ n * z ^ n := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    dsimp only [blaschkeInvol, H]
    field_simp [h1azn]
    linear_combination (a : ℂ) * ((1 : ℂ) - (a : ℂ) ^ 2) * hpow_split
  have hiter_eq : iteratedDeriv n (fun z : ℂ ↦ blaschkeInvol a (z ^ n)) 0 =
      iteratedDeriv n (fun z : ℂ ↦ (a : ℂ) - (1 - (a : ℂ) ^ 2) * z ^ n + z ^ (n + 1) * H z) 0 :=
    (EqOn.iteratedDeriv_of_isOpen hdecomp isOpen_ball n (mem_ball_self one_pos))
  have hlin_cd : ContDiffAt ℂ n (fun z : ℂ ↦ (a : ℂ) - (1 - (a : ℂ) ^ 2) * z ^ n) 0 :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiff_id.pow n).contDiffAt)
  have hrem_cd : ContDiffAt ℂ n (fun z : ℂ ↦ z ^ (n + 1) * H z) 0 :=
    (contDiff_id.pow (n + 1)).contDiffAt.mul hH_cd
  have hrew_lin :
      (fun z : ℂ ↦ (a : ℂ) - (1 - (a : ℂ) ^ 2) * z ^ n) =
        fun z : ℂ ↦ (a : ℂ) + (-(1 - (a : ℂ) ^ 2)) * z ^ n :=
    funext fun _ ↦ by ring
  rw [iteratedDeriv_fun_add hlin_cd hrem_cd, iteratedDeriv_pow_succ_mul_zero n hH_cd, add_zero,
    hrew_lin, iteratedDeriv_const_add hn, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero] at hiter_eq
  simp only [↓reduceIte] at hiter_eq
  have hfact_c : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcoeff : taylorCoeffZero (fun z : ℂ ↦ blaschkeInvol a (z ^ n)) n =
      -(1 - (a : ℂ) ^ 2) := by
    rw [taylorCoeffZero_def, hiter_eq, mul_div_cancel_right₀ _ hfact_c]
  have ha2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith [abs_lt.mp ha]
  dsimp only
  rw [hcoeff, norm_neg, show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg ha2_nn, zero_pow (Nat.pos_iff_ne_zero.mp hn), blaschkeInvol_zero_right,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Global interior sharpness of the first-order Schwarz–Pick bound
(`Complex.norm_deriv_le_one_sub_norm_sq_div_one_sub_norm_sq`): for $|a| < 1$,
`Complex.blaschkeInvol a` attains exact equality at every point $z \in B(0, 1)$. -/
theorem norm_deriv_blaschkeInvol_eq_schwarzPick {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (blaschkeInvol a) z‖ =
      (1 - ‖blaschkeInvol a z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha_c : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
  have hden_ne : (1 : ℂ) - (a : ℂ) * z ≠ 0 := by
    simpa [Complex.conj_ofReal] using
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz_lt.le ha_c
  have hden_pos : 0 < ‖(1 : ℂ) - (a : ℂ) * z‖ := norm_pos_iff.mpr hden_ne
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1a2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith [abs_lt.mp ha]
  rw [(hasDerivAt_blaschkeInvol a hden_ne).deriv, norm_neg, norm_div, norm_pow,
    show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg h1a2_nn]
  have hsq_id :
      ‖(1 : ℂ) - (a : ℂ) * z‖ ^ 2 - ‖(a : ℂ) - z‖ ^ 2 = (1 - a ^ 2) * (1 - ‖z‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  rw [blaschkeInvol_apply, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden_pos.ne'), hsq_id]
  field_simp [hden_pos.ne', h1z2_pos.ne']

/-- Asymptotic sharpness of Ruscheweyh's higher-order Schwarz–Pick inequality
(`Complex.norm_iteratedDeriv_div_factorial_le`) for every order $n \ge 1$ and radius
$r \in [0, 1)$: at $z = r$, the ratio of LHS to RHS for `Complex.blaschkeInvol a` equals
$\bigl(\frac{a (1 - r)}{1 - a r}\bigr)^{n - 1}$, which converges to $1$ as $a \to 1^-$. -/
theorem tendsto_ruscheweyh_ratio_blaschkeInvol_one {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {n : ℕ} (hn : 1 ≤ n) :
    (∀ a ∈ Ico (0 : ℝ) 1,
      ‖iteratedDeriv n (blaschkeInvol a) (r : ℂ)‖ / (n.factorial : ℝ) =
        (a * (1 - r) / (1 - a * r)) ^ (n - 1) *
          ((1 - ‖blaschkeInvol a (r : ℂ)‖ ^ 2) /
            ((1 - ‖(r : ℂ)‖) ^ (n - 1) * (1 - ‖(r : ℂ)‖ ^ 2)))) ∧
      Tendsto (fun a : ℝ ↦ (a * (1 - r) / (1 - a * r)) ^ (n - 1)) (𝓝[<] 1) (𝓝 1) := by
  have h1r_pos : 0 < 1 - r := by linarith
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · rcases ha with ⟨ha0, ha1⟩
    have h1ar_pos : 0 < 1 - a * r := by nlinarith
    have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith
    have hden_c : (1 : ℂ) - (a : ℂ) * (r : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr h1ar_pos.ne'
    have hiter := iteratedDeriv_blaschkeInvol_div_factorial a hden_c hn
    have hnorm_lhs :
        ‖iteratedDeriv n (blaschkeInvol a) (r : ℂ)‖ / (n.factorial : ℝ) =
          a ^ (n - 1) * (1 - a ^ 2) / (1 - a * r) ^ (n + 1) := by
      have hquot :
          ‖iteratedDeriv n (blaschkeInvol a) (r : ℂ)‖ / (n.factorial : ℝ) =
            ‖iteratedDeriv n (blaschkeInvol a) (r : ℂ) / (n.factorial : ℂ)‖ := by
        rw [norm_div, Complex.norm_natCast]
      rw [hquot, hiter, neg_div, norm_neg, norm_div, norm_mul, norm_pow, norm_pow,
        Complex.norm_of_nonneg ha0,
        show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg h1a2_pos.le,
        show (1 : ℂ) - (a : ℂ) * (r : ℂ) = ((1 - a * r : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg h1ar_pos.le]
    have hnorm_rhs :
        1 - ‖blaschkeInvol a (r : ℂ)‖ ^ 2 =
          (1 - a ^ 2) * (1 - r ^ 2) / (1 - a * r) ^ 2 := by
      rw [blaschkeInvol_apply,
        show ((a : ℂ) - (r : ℂ)) / (1 - (a : ℂ) * (r : ℂ)) =
          (((a - r) / (1 - a * r) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        one_sub_div (pow_ne_zero 2 h1ar_pos.ne')]
      congr 1
      ring
    rw [hnorm_lhs, hnorm_rhs, Complex.norm_of_nonneg hr0]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, div_pow, mul_pow, show m + 1 + 1 = m + 2 by omega, pow_add]
    field_simp [h1ar_pos.ne', h1r_pos.ne', h1r2_pos.ne']
  · have hc : ContinuousAt (fun a : ℝ ↦ (a * (1 - r) / (1 - a * r)) ^ (n - 1)) 1 :=
      ((continuousAt_id.mul continuousAt_const).div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
        (by simpa [sub_ne_zero] using hr1.ne.symm)).pow (n - 1)
    have hval : (1 * (1 - r) / (1 - 1 * r)) ^ (n - 1) = 1 := by
      rw [one_mul, one_mul, div_self h1r_pos.ne', one_pow]
    simpa [one_mul, div_self h1r_pos.ne'] using hc.continuousWithinAt (s := Iio 1) |>.tendsto

end BlaschkeInvolution

end Complex
