/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.SaddleOperator
public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Convex.Strong

/-!
# Primal--Dual Duality Gap and Strongly Convex--Strongly Concave Saddle Operators

First-order primal--dual theory built on `Optimization.saddleGradOp`, Mathlib's
`_root_.IsSaddlePointOn`, and `TauCeti.HasLipschitzGrad` on real inner product and Hilbert spaces:

1. **Primal--dual duality gap (`Optimization.dualityGapOn`)**:
   `sSup ((fun v ↦ f x v) '' Y_set) - sInf ((fun u ↦ f u y) '' X_set)` on `X_set × Y_set`,
   uniform difference upper bounds (`Optimization.dualityGapOn_le_of_forall_sub_le`),
   nonnegativity (`Optimization.dualityGapOn_nonneg`,
   `Optimization.dualityGapOn_nonneg_of_isSaddlePointOn`), and zero-gap equivalence with
   `_root_.IsSaddlePointOn` under slice boundedness
   (`Optimization.isSaddlePointOn_iff_dualityGapOn_eq_zero`).
2. **Product-space norm, inner-product, and squared Lipschitz estimates for
   `Optimization.saddleGradOp`**: inner-product evaluations
   (`Optimization.inner_saddleGradOp_apply`, `Optimization.inner_saddleGradOp_sub`), `L²`-product
   squared-norm identity and `√2 * G` operator-norm bounds (`Optimization.norm_saddleGradOp_sq_eq`,
   `Optimization.norm_saddleGradOp_sq_le`, `Optimization.norm_saddleGradOp_le`), and squared joint
   `4 * L ^ 2`-Lipschitz bound (`Optimization.norm_saddleGradOp_sub_sq_le`).
3. **Strongly convex--strongly concave cocoercivity and unique saddle-point existence**:
   four-point smoothness and strong-monotonicity inner-product bounds
   (`Optimization.inner_saddleGradOp_sub_le_mul_norm_sq`,
   `Optimization.mul_norm_sq_le_inner_saddleGradOp_sub`), `(μ / (4 * L ^ 2))`-cocoercivity
   (`Optimization.mul_norm_saddleGradOp_sub_sq_le_inner`), and Banach contraction existence and
   uniqueness of global saddle points
   (`Optimization.existsUnique_isSaddlePoint_of_strongConvex_strongConcave`).
4. **Nontrivial benchmark and sharpness witnesses**: coupled bilinear-quadratic strongly
   convex--strongly concave saddle witness (`Optimization.saddleGradOp_bilinear_witness`), exact
   `√2 * G` operator-norm sharpness (`Optimization.saddleGradOp_norm_sharpness_witness`), and
   failure of unique saddle-point existence without strong convexity--strong concavity
   (`Optimization.not_existsUnique_isSaddlePoint_without_strongConvexity`).

## Main declarations

- **Primal--dual duality gap**: `Optimization.dualityGapOn`, `Optimization.dualityGapOn_def`,
  `Optimization.dualityGapOn_le_of_forall_sub_le`, `Optimization.dualityGapOn_nonneg`,
  `Optimization.dualityGapOn_nonneg_of_isSaddlePointOn`,
  `Optimization.isSaddlePointOn_iff_dualityGapOn_eq_zero`.
- **Saddle gradient operator pairings & norm bounds**: `Optimization.inner_saddleGradOp_apply`,
  `Optimization.inner_saddleGradOp_sub`, `Optimization.norm_saddleGradOp_sq_eq`,
  `Optimization.norm_saddleGradOp_sq_le`, `Optimization.norm_saddleGradOp_le`,
  `Optimization.norm_saddleGradOp_sub_sq_le`.
- **Strong convexity--concavity**: `Optimization.inner_saddleGradOp_sub_le_mul_norm_sq`,
  `Optimization.mul_norm_sq_le_inner_saddleGradOp_sub`,
  `Optimization.mul_norm_saddleGradOp_sub_sq_le_inner`,
  `Optimization.existsUnique_isSaddlePoint_of_strongConvex_strongConcave`.
- **Witnesses**: `Optimization.saddleGradOp_bilinear_witness`,
  `Optimization.saddleGradOp_norm_sharpness_witness`,
  `Optimization.not_existsUnique_isSaddlePoint_without_strongConvexity`.

## References

* Arman Adibi, Aritra Mitra, Hamed Hassani, *Min-Max Optimization under Delays*,
  arXiv:2307.06886 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### Primal--dual duality gap -/

section SaddlePointAndGap

variable {X Y : Type*}

/-- The **primal--dual duality gap** of `f : X → Y → ℝ` on `X_set × Y_set` at `(x, y)`,
defined as `sSup ((fun v ↦ f x v) '' Y_set) - sInf ((fun u ↦ f u y) '' X_set)`. -/
def dualityGapOn (f : X → Y → ℝ) (X_set : Set X) (Y_set : Set Y) (x : X) (y : Y) : ℝ :=
  sSup ((fun v ↦ f x v) '' Y_set) - sInf ((fun u ↦ f u y) '' X_set)

/-- Definitional unfolding of `Optimization.dualityGapOn`. -/
theorem dualityGapOn_def (f : X → Y → ℝ) (X_set : Set X) (Y_set : Set Y) (x : X) (y : Y) :
    dualityGapOn f X_set Y_set x y =
      sSup ((fun v ↦ f x v) '' Y_set) - sInf ((fun u ↦ f u y) '' X_set) :=
  rfl

/-- Uniform pairwise difference bound: if `X_set` and `Y_set` are nonempty and
`f x₀ y - f x y₀ ≤ B` for all `x ∈ X_set` and `y ∈ Y_set`, then
`dualityGapOn f X_set Y_set x₀ y₀ ≤ B`. -/
theorem dualityGapOn_le_of_forall_sub_le {f : X → Y → ℝ} {X_set : Set X} {Y_set : Set Y}
    {x₀ : X} {y₀ : Y} {B : ℝ}
    (hX : X_set.Nonempty) (hY : Y_set.Nonempty)
    (hB : ∀ x ∈ X_set, ∀ y ∈ Y_set, f x₀ y - f x y₀ ≤ B) :
    dualityGapOn f X_set Y_set x₀ y₀ ≤ B := by
  have hsup : ∀ x ∈ X_set, sSup ((fun v ↦ f x₀ v) '' Y_set) ≤ B + f x y₀ := by
    intro x hx
    refine csSup_le (hY.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [hB x hx y hy]
  have hinf : sSup ((fun v ↦ f x₀ v) '' Y_set) - B ≤ sInf ((fun u ↦ f u y₀) '' X_set) := by
    refine le_csInf (hX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [hsup x hx]
  rw [dualityGapOn_def]
  linarith

/-- Nonnegativity of `dualityGapOn` at any feasible pair `(x₀, y₀)` with bounded slices. -/
theorem dualityGapOn_nonneg {f : X → Y → ℝ} {X_set : Set X} {Y_set : Set Y}
    {x₀ : X} {y₀ : Y} (hx₀ : x₀ ∈ X_set) (hy₀ : y₀ ∈ Y_set)
    (hbdd_above : BddAbove ((fun v ↦ f x₀ v) '' Y_set))
    (hbdd_below : BddBelow ((fun u ↦ f u y₀) '' X_set)) :
    0 ≤ dualityGapOn f X_set Y_set x₀ y₀ := by
  rw [dualityGapOn_def]
  have hle_sup : f x₀ y₀ ≤ sSup ((fun v ↦ f x₀ v) '' Y_set) :=
    le_csSup hbdd_above ⟨y₀, hy₀, rfl⟩
  have hinf_le : sInf ((fun u ↦ f u y₀) '' X_set) ≤ f x₀ y₀ :=
    csInf_le hbdd_below ⟨x₀, hx₀, rfl⟩
  linarith

/-- Nonnegativity of `dualityGapOn` at any constrained saddle point `(xStar, yStar)`. -/
theorem dualityGapOn_nonneg_of_isSaddlePointOn {f : X → Y → ℝ} {X_set : Set X}
    {Y_set : Set Y} {xStar : X} {yStar : Y}
    (hxStar : xStar ∈ X_set) (hyStar : yStar ∈ Y_set)
    (hs : _root_.IsSaddlePointOn X_set Y_set f xStar yStar) :
    0 ≤ dualityGapOn f X_set Y_set xStar yStar := by
  have hbdd_above : BddAbove ((fun v ↦ f xStar v) '' Y_set) := by
    refine ⟨f xStar yStar, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hs xStar hxStar y hy
  have hbdd_below : BddBelow ((fun u ↦ f u yStar) '' X_set) := by
    refine ⟨f xStar yStar, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hs x hx yStar hyStar
  exact dualityGapOn_nonneg hxStar hyStar hbdd_above hbdd_below

/-- Characterization of constrained saddle points via vanishing of `dualityGapOn` under slice
boundedness. -/
theorem isSaddlePointOn_iff_dualityGapOn_eq_zero {f : X → Y → ℝ} {X_set : Set X}
    {Y_set : Set Y} {x₀ : X} {y₀ : Y}
    (hx₀ : x₀ ∈ X_set) (hy₀ : y₀ ∈ Y_set)
    (hbdd_above : BddAbove ((fun v ↦ f x₀ v) '' Y_set))
    (hbdd_below : BddBelow ((fun u ↦ f u y₀) '' X_set)) :
    _root_.IsSaddlePointOn X_set Y_set f x₀ y₀ ↔ dualityGapOn f X_set Y_set x₀ y₀ = 0 := by
  refine ⟨fun hs ↦ le_antisymm ?_ (dualityGapOn_nonneg_of_isSaddlePointOn hx₀ hy₀ hs),
    fun hgap ↦ ?_⟩
  · refine dualityGapOn_le_of_forall_sub_le ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ fun x hx y hy ↦ ?_
    linarith [hs x hx y hy]
  · rw [dualityGapOn_def, sub_eq_zero] at hgap
    have hle_sup : f x₀ y₀ ≤ sSup ((fun v ↦ f x₀ v) '' Y_set) :=
      le_csSup hbdd_above ⟨y₀, hy₀, rfl⟩
    have hinf_le : sInf ((fun u ↦ f u y₀) '' X_set) ≤ f x₀ y₀ :=
      csInf_le hbdd_below ⟨x₀, hx₀, rfl⟩
    have hsup_eq : sSup ((fun v ↦ f x₀ v) '' Y_set) = f x₀ y₀ := by linarith
    have hinf_eq : sInf ((fun u ↦ f u y₀) '' X_set) = f x₀ y₀ := by linarith
    intro x hx y hy
    exact ((le_csSup hbdd_above ⟨y, hy, rfl⟩).trans_eq hsup_eq).trans
      (hinf_eq.symm.trans_le (csInf_le hbdd_below ⟨x, hx, rfl⟩))

end SaddlePointAndGap

/-! ### Inner product and norm bounds for `Optimization.saddleGradOp` -/

section SaddleGradOpInner

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Inner product evaluation of `Optimization.saddleGradOp` on `WithLp.toLp 2` pairs. -/
theorem inner_saddleGradOp_apply (gx : X → Y → X) (gy : X → Y → Y)
    (x₁ x₂ : X) (y₁ y₂ : Y) :
    ⟪saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)), WithLp.toLp 2 (x₂, y₂)⟫_ℝ =
      ⟪gx x₁ y₁, x₂⟫_ℝ - ⟪gy x₁ y₁, y₂⟫_ℝ := by
  rw [saddleGradOp_apply, WithLp.prod_inner_apply]
  simp [sub_eq_add_neg]

/-- Expansion of `⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ` into primal and
dual inner-product differences. -/
theorem inner_saddleGradOp_sub (gx : X → Y → X) (gy : X → Y → Y)
    (z₁ z₂ : WithLp 2 (X × Y)) :
    ⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ =
      ⟪gx (WithLp.ofLp z₁).1 (WithLp.ofLp z₁).2 -
        gx (WithLp.ofLp z₂).1 (WithLp.ofLp z₂).2,
        (WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1⟫_ℝ -
      ⟪gy (WithLp.ofLp z₁).1 (WithLp.ofLp z₁).2 -
        gy (WithLp.ofLp z₂).1 (WithLp.ofLp z₂).2,
        (WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2⟫_ℝ := by
  rw [inner_sub_left, saddleGradOp_def, saddleGradOp_def,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪gx (WithLp.ofLp z₁).1 (WithLp.ofLp z₁).2,
        (WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1⟫_ℝ +
      ⟪-gy (WithLp.ofLp z₁).1 (WithLp.ofLp z₁).2,
        (WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2⟫_ℝ -
    (⟪gx (WithLp.ofLp z₂).1 (WithLp.ofLp z₂).2,
        (WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1⟫_ℝ +
      ⟪-gy (WithLp.ofLp z₂).1 (WithLp.ofLp z₂).2,
        (WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2⟫_ℝ) = _
  simp only [inner_neg_left, inner_sub_left]
  ring

end SaddleGradOpInner

section SaddleGradOpNorm

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Squared `L²`-product norm identity for `Optimization.saddleGradOp`. -/
theorem norm_saddleGradOp_sq_eq (gx : X → Y → X) (gy : X → Y → Y)
    (z : WithLp 2 (X × Y)) :
    ‖saddleGradOp gx gy z‖ ^ 2 =
      ‖gx (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ^ 2 +
        ‖gy (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ^ 2 := by
  rw [saddleGradOp_def, WithLp.prod_norm_sq_eq_of_L2]
  change ‖gx (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ^ 2 +
    ‖-gy (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ^ 2 = _
  rw [norm_neg]

/-- Squared norm bound `‖saddleGradOp gx gy z‖ ^ 2 ≤ 2 * G ^ 2` when both partial gradients
have norm at most `G`. -/
theorem norm_saddleGradOp_sq_le {gx : X → Y → X} {gy : X → Y → Y} {z : WithLp 2 (X × Y)}
    {G : ℝ} (hgx : ‖gx (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ≤ G)
    (hgy : ‖gy (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ≤ G) :
    ‖saddleGradOp gx gy z‖ ^ 2 ≤ 2 * G ^ 2 := by
  rw [norm_saddleGradOp_sq_eq]
  have h1 : ‖gx (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ^ 2 ≤ G ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgx 2
  have h2 : ‖gy (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ^ 2 ≤ G ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgy 2
  linarith

/-- Norm bound `‖saddleGradOp gx gy z‖ ≤ Real.sqrt 2 * G` when both partial gradients have
norm at most `G`. -/
theorem norm_saddleGradOp_le {gx : X → Y → X} {gy : X → Y → Y} {z : WithLp 2 (X × Y)}
    {G : ℝ} (hgx : ‖gx (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ≤ G)
    (hgy : ‖gy (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ≤ G) :
    ‖saddleGradOp gx gy z‖ ≤ Real.sqrt 2 * G := by
  have hG : 0 ≤ G := (norm_nonneg _).trans hgx
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  exact norm_saddleGradOp_sq_le hgx hgy

private lemma norm_sub_sq_le_two_mul_L_sq_of_coord_lip {α β γ : Type*}
    [NormedAddCommGroup α] [NormedAddCommGroup β] [NormedAddCommGroup γ]
    {L : ℝ} {h : α → β → γ}
    (hh₁ : ∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hh₂ : ∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ L * ‖y₁ - y₂‖)
    (x₁ x₂ : α) (y₁ y₂ : β) :
    ‖h x₁ y₁ - h x₂ y₂‖ ^ 2 ≤ 2 * L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have htri : ‖h x₁ y₁ - h x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
    calc
      ‖h x₁ y₁ - h x₂ y₂‖ ≤ ‖h x₁ y₁ - h x₂ y₁‖ + ‖h x₂ y₁ - h x₂ y₂‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * ‖x₁ - x₂‖ + L * ‖y₁ - y₂‖ := add_le_add (hh₁ x₁ x₂ y₁) (hh₂ x₂ y₁ y₂)
      _ = L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring
  have hsq : ‖h x₁ y₁ - h x₂ y₂‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ^ 2 := by
    calc
      ‖h x₁ y₁ - h x₂ y₂‖ ^ 2 ≤ (L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = L ^ 2 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ^ 2 := by ring
  have hsum : (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ^ 2 ≤ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x₁ - x₂‖ - ‖y₁ - y₂‖)]
  calc
    ‖h x₁ y₁ - h x₂ y₂‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ^ 2 := hsq
    _ ≤ L ^ 2 * (2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg L)
    _ = 2 * L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by ring

/-- Squared joint Lipschitz bound `‖saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂‖ ^ 2 ≤
4 * L ^ 2 * ‖z₁ - z₂‖ ^ 2` when each partial gradient is `L`-Lipschitz in each argument. -/
theorem norm_saddleGradOp_sub_sq_le {L : ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (hgx₁ : ∀ x₁ x₂ y, ‖gx x₁ y - gx x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hgx₂ : ∀ x y₁ y₂, ‖gx x y₁ - gx x y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hgy₁ : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hgy₂ : ∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ L * ‖y₁ - y₂‖)
    (z₁ z₂ : WithLp 2 (X × Y)) :
    ‖saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂‖ ^ 2 ≤ 4 * L ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
  let x₁ : X := (WithLp.ofLp z₁).1
  let y₁ : Y := (WithLp.ofLp z₁).2
  let x₂ : X := (WithLp.ofLp z₂).1
  let y₂ : Y := (WithLp.ofLp z₂).2
  have hdiff : ‖saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂‖ ^ 2 =
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 + ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 := by
    rw [saddleGradOp_def, saddleGradOp_def]
    have hsub : WithLp.toLp 2 (gx x₁ y₁, -gy x₁ y₁) - WithLp.toLp 2 (gx x₂ y₂, -gy x₂ y₂) =
        WithLp.toLp 2 (gx x₁ y₁ - gx x₂ y₂, -(gy x₁ y₁ - gy x₂ y₂)) := by
      rw [WithLp.ext_iff]
      ext <;> simp [sub_eq_add_neg, add_comm]
    change ‖WithLp.toLp 2 (gx x₁ y₁, -gy x₁ y₁) - WithLp.toLp 2 (gx x₂ y₂, -gy x₂ y₂)‖ ^ 2 = _
    rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_sub_rev]
  have hx_bound : ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ 2 * L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
    norm_sub_sq_le_two_mul_L_sq_of_coord_lip hgx₁ hgx₂ x₁ x₂ y₁ y₂
  have hy_bound : ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ 2 * L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
    norm_sub_sq_le_two_mul_L_sq_of_coord_lip hgy₁ hgy₂ x₁ x₂ y₁ y₂
  have hznorm : ‖z₁ - z₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  rw [hdiff, hznorm]
  linarith

end SaddleGradOpNorm

/-! ### Strongly convex--concave bounds, cocoercivity, and unique saddle-point existence -/

section MonotoneAndStrong

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma le_add_inner_sub_half_of_strongConcaveOn_univ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} {h : E → ℝ} {gh : E → E}
    (hh : StrongConcaveOn Set.univ μ h) (hd : ∀ y, HasFDerivAt h (innerSL ℝ (gh y)) y)
    (y₁ y₂ : E) :
    h y₂ ≤ h y₁ + ⟪gh y₁, y₂ - y₁⟫_ℝ - μ / 2 * ‖y₂ - y₁‖ ^ 2 := by
  have hneg : StrongConvexOn Set.univ μ (-h) := UniformConcaveOn.neg hh
  have hle := hneg.add_add_le_of_hasFDerivWithinAt
    (Set.mem_univ y₁) (Set.mem_univ y₂) (hd y₁).neg.hasFDerivWithinAt
  simp only [Pi.neg_apply, neg_apply, innerSL_apply_apply] at hle
  linarith

private lemma saddleGradOp_eq_zero_of_isSaddlePointOn_univ {f : X → Y → ℝ}
    {gx : X → Y → X} {gy : X → Y → Y} {xStar : X} {yStar : Y}
    (hgx : HasFDerivAt (fun x ↦ f x yStar) (innerSL ℝ (gx xStar yStar)) xStar)
    (hgy : HasFDerivAt (fun y ↦ f xStar y) (innerSL ℝ (gy xStar yStar)) yStar)
    (hs : _root_.IsSaddlePointOn Set.univ Set.univ f xStar yStar) :
    saddleGradOp gx gy (WithLp.toLp 2 (xStar, yStar)) = 0 := by
  have hmin : IsLocalMin (fun x ↦ f x yStar) xStar :=
    Eventually.of_forall fun x ↦ hs x (Set.mem_univ x) yStar (Set.mem_univ yStar)
  have hmax : IsLocalMax (fun y ↦ f xStar y) yStar :=
    Eventually.of_forall fun y ↦ hs xStar (Set.mem_univ xStar) y (Set.mem_univ y)
  have hfx0 : innerSL ℝ (gx xStar yStar) = 0 := IsLocalMin.hasFDerivAt_eq_zero hmin hgx
  have hfy0 : innerSL ℝ (gy xStar yStar) = 0 := IsLocalMax.hasFDerivAt_eq_zero hmax hgy
  have hgx0 : gx xStar yStar = 0 := by
    have hev := DFunLike.congr_fun hfx0 (gx xStar yStar)
    simp only [innerSL_apply_apply, zero_apply,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hev
    exact hev
  have hgy0 : gy xStar yStar = 0 := by
    have hev := DFunLike.congr_fun hfy0 (gy xStar yStar)
    simp only [innerSL_apply_apply, zero_apply,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hev
    exact hev
  simp [hgx0, hgy0]

/-- **Four-point smoothness inner bound**: under slice `L`-smoothness of `f(·, y)` and
`-f(x, ·)`, `⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ ≤ L * ‖z₁ - z₂‖ ^ 2`. -/
theorem inner_saddleGradOp_sub_le_mul_norm_sq {L : ℝ} {f : X → Y → ℝ}
    {gx : X → Y → X} {gy : X → Y → Y}
    (hLx : ∀ y : Y, TauCeti.HasLipschitzGrad L (fun x ↦ f x y) (fun x ↦ gx x y))
    (hLy : ∀ x : X, TauCeti.HasLipschitzGrad L (fun y ↦ -f x y) (fun y ↦ -gy x y))
    (z₁ z₂ : WithLp 2 (X × Y)) :
    ⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ ≤ L * ‖z₁ - z₂‖ ^ 2 := by
  let x₁ : X := (WithLp.ofLp z₁).1
  let y₁ : Y := (WithLp.ofLp z₁).2
  let x₂ : X := (WithLp.ofLp z₂).1
  let y₂ : Y := (WithLp.ofLp z₂).2
  have hx12 := (hLx y₁).apply_le_add_inner_add_div_norm_sq x₁ x₂
  have hx21 := (hLx y₂).apply_le_add_inner_add_div_norm_sq x₂ x₁
  have hy12 := (hLy x₁).apply_le_add_inner_add_div_norm_sq y₁ y₂
  have hy21 := (hLy x₂).apply_le_add_inner_add_div_norm_sq y₂ y₁
  have hrev_x : x₂ - x₁ = -(x₁ - x₂) := by abel
  have hrev_y : y₂ - y₁ = -(y₁ - y₂) := by abel
  rw [hrev_x, inner_neg_right, norm_neg] at hx12
  rw [hrev_y, inner_neg_right, norm_neg] at hy12
  simp only [inner_neg_left] at hy12 hy21
  have hznorm : ‖z₁ - z₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  rw [inner_saddleGradOp_sub gx gy z₁ z₂, hznorm]
  change ⟪gx x₁ y₁ - gx x₂ y₂, x₁ - x₂⟫_ℝ - ⟪gy x₁ y₁ - gy x₂ y₂, y₁ - y₂⟫_ℝ ≤
    L * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)
  rw [inner_sub_left, inner_sub_left]
  linarith

/-- **Four-point strong monotonicity**: if `f(·, y)` is `μ`-strongly convex and `f(x, ·)` is
`μ`-strongly concave on `Set.univ`, then
`μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ`. -/
theorem mul_norm_sq_le_inner_saddleGradOp_sub {μ : ℝ} {f : X → Y → ℝ}
    {gx : X → Y → X} {gy : X → Y → Y}
    (hμx : ∀ y : Y, StrongConvexOn Set.univ μ (fun x ↦ f x y))
    (hμy : ∀ x : X, StrongConcaveOn Set.univ μ (fun y ↦ f x y))
    (hgx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hgy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    (z₁ z₂ : WithLp 2 (X × Y)) :
    μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ := by
  let x₁ : X := (WithLp.ofLp z₁).1
  let y₁ : Y := (WithLp.ofLp z₁).2
  let x₂ : X := (WithLp.ofLp z₂).1
  let y₂ : Y := (WithLp.ofLp z₂).2
  have hx12 := (hμx y₁).add_add_le_of_hasFDerivWithinAt
    (Set.mem_univ x₁) (Set.mem_univ x₂) (hgx x₁ y₁).hasFDerivWithinAt
  have hx21 := (hμx y₂).add_add_le_of_hasFDerivWithinAt
    (Set.mem_univ x₂) (Set.mem_univ x₁) (hgx x₂ y₂).hasFDerivWithinAt
  simp only [innerSL_apply_apply] at hx12 hx21
  have hy12 := le_add_inner_sub_half_of_strongConcaveOn_univ (hμy x₁) (hgy x₁) y₁ y₂
  have hy21 := le_add_inner_sub_half_of_strongConcaveOn_univ (hμy x₂) (hgy x₂) y₂ y₁
  have hrev_x : x₂ - x₁ = -(x₁ - x₂) := by abel
  have hrev_y : y₂ - y₁ = -(y₁ - y₂) := by abel
  rw [hrev_x, inner_neg_right, norm_neg] at hx12
  rw [hrev_y, inner_neg_right, norm_neg] at hy12
  have hznorm : ‖z₁ - z₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  rw [inner_saddleGradOp_sub gx gy z₁ z₂, hznorm]
  change μ * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) ≤
    ⟪gx x₁ y₁ - gx x₂ y₂, x₁ - x₂⟫_ℝ - ⟪gy x₁ y₁ - gy x₂ y₂, y₁ - y₂⟫_ℝ
  rw [inner_sub_left, inner_sub_left]
  linarith

/-- **Cocoercivity of `Optimization.saddleGradOp`**: under partial `L`-smoothness (`0 < L`) and
`μ`-strong convexity--strong concavity (`0 ≤ μ`), `saddleGradOp gx gy` is `(μ / (4 * L ^ 2))`-
cocoercive on `WithLp 2 (X × Y)`. -/
theorem mul_norm_saddleGradOp_sub_sq_le_inner {L μ : ℝ} {f : X → Y → ℝ}
    {gx : X → Y → X} {gy : X → Y → Y}
    (hL : 0 < L) (hμ : 0 ≤ μ)
    (hLx : ∀ y : Y, TauCeti.HasLipschitzGrad L (fun x ↦ f x y) (fun x ↦ gx x y))
    (hLy : ∀ x : X, TauCeti.HasLipschitzGrad L (fun y ↦ -f x y) (fun y ↦ -gy x y))
    (hgx_y : ∀ x y₁ y₂, ‖gx x y₁ - gx x y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hgy_x : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hμx : ∀ y : Y, StrongConvexOn Set.univ μ (fun x ↦ f x y))
    (hμy : ∀ x : X, StrongConcaveOn Set.univ μ (fun y ↦ f x y))
    (z₁ z₂ : WithLp 2 (X × Y)) :
    (μ / (4 * L ^ 2)) * ‖saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂‖ ^ 2 ≤
      ⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ := by
  have hgy_y : ∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ L * ‖y₁ - y₂‖ := by
    intro x y₁ y₂
    have h := (hLy x).lipschitz y₁ y₂
    simp only [neg_sub_neg, norm_sub_rev] at h
    exact h
  have hlip_sq := norm_saddleGradOp_sub_sq_le
    (fun x₁ x₂ y ↦ (hLx y).lipschitz x₁ x₂) hgx_y hgy_x hgy_y z₁ z₂
  have hgx_fd : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x :=
    fun x y ↦ (hLx y).hasFDerivAt x
  have hgy_fd : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y := by
    intro x y
    have h := ((hLy x).hasFDerivAt y).neg
    have hfun : -(fun y' : Y ↦ -f x y') = fun y' : Y ↦ f x y' := by
      funext y'; simp
    rw [hfun] at h
    refine h.congr_fderiv ?_
    ext v
    simp
  have hsm := mul_norm_sq_le_inner_saddleGradOp_sub hμx hμy hgx_fd hgy_fd z₁ z₂
  have hL4 : 0 < 4 * L ^ 2 := by positivity
  calc
    (μ / (4 * L ^ 2)) * ‖saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂‖ ^ 2
        ≤ (μ / (4 * L ^ 2)) * (4 * L ^ 2 * ‖z₁ - z₂‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlip_sq (by positivity)
    _ = μ * ‖z₁ - z₂‖ ^ 2 := by
          rw [← mul_assoc, div_mul_cancel₀ _ hL4.ne']
    _ ≤ ⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ := hsm

/-- **Existence and uniqueness of a global saddle point** for partially `L`-smooth (`0 < L`),
`μ`-strongly convex--strongly concave (`0 < μ`) objectives on complete real inner product spaces,
proved via Banach's fixed-point theorem (`ContractingWith`) on the gradient-descent-ascent map
`z ↦ z - (μ / (4 * L ^ 2 + μ ^ 2)) • saddleGradOp gx gy z`. -/
theorem existsUnique_isSaddlePoint_of_strongConvex_strongConcave
    [CompleteSpace X] [CompleteSpace Y]
    {L μ : ℝ} {f : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (hL : 0 < L) (hμ : 0 < μ)
    (hLx : ∀ y : Y, TauCeti.HasLipschitzGrad L (fun x ↦ f x y) (fun x ↦ gx x y))
    (hLy : ∀ x : X, TauCeti.HasLipschitzGrad L (fun y ↦ -f x y) (fun y ↦ -gy x y))
    (hgx_y : ∀ x y₁ y₂, ‖gx x y₁ - gx x y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hgy_x : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hμx : ∀ y : Y, StrongConvexOn Set.univ μ (fun x ↦ f x y))
    (hμy : ∀ x : X, StrongConcaveOn Set.univ μ (fun y ↦ f x y)) :
    ∃! p : X × Y, _root_.IsSaddlePointOn Set.univ Set.univ f p.1 p.2 := by
  have hgy_y : ∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ L * ‖y₁ - y₂‖ := by
    intro x y₁ y₂
    have h := (hLy x).lipschitz y₁ y₂
    simp only [neg_sub_neg, norm_sub_rev] at h
    exact h
  have hgx_fd : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x :=
    fun x y ↦ (hLx y).hasFDerivAt x
  have hgy_fd : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y := by
    intro x y
    have h := ((hLy x).hasFDerivAt y).neg
    have hfun : -(fun y' : Y ↦ -f x y') = fun y' : Y ↦ f x y' := by
      funext y'; simp
    rw [hfun] at h
    refine h.congr_fderiv ?_
    ext v
    simp
  let den : ℝ := 4 * L ^ 2 + μ ^ 2
  have hden : 0 < den := by positivity
  let γ : ℝ := μ / den
  have hγ : 0 < γ := div_pos hμ hden
  let r : ℝ := 4 * L ^ 2 / den
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    rw [div_lt_one hden]
    linarith [sq_pos_of_pos hμ]
  let K : ℝ≥0 := ⟨Real.sqrt r, Real.sqrt_nonneg r⟩
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_coe]
    change Real.sqrt r < 1
    exact (Real.sqrt_lt_sqrt hr_nonneg hr_lt_one).trans_eq Real.sqrt_one
  let T : WithLp 2 (X × Y) → WithLp 2 (X × Y) := fun z ↦ z - γ • saddleGradOp gx gy z
  have hK_lip : LipschitzWith K T := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    have hK_sq : (K : ℝ) ^ 2 = r := Real.sq_sqrt hr_nonneg
    rw [hK_sq]
    have hsub_T : T z₁ - T z₂ =
        (z₁ - z₂) - γ • (saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂) := by
      simp only [T, smul_sub]
      abel
    have hexp : ‖T z₁ - T z₂‖ ^ 2 =
        ‖z₁ - z₂‖ ^ 2 -
          2 * γ * ⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ +
          γ ^ 2 * ‖saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂‖ ^ 2 := by
      rw [hsub_T, norm_sub_sq_real, inner_smul_right,
        real_inner_comm (z₁ - z₂) (saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂),
        norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
      ring
    have hsm := mul_norm_sq_le_inner_saddleGradOp_sub hμx hμy hgx_fd hgy_fd z₁ z₂
    have hlip := norm_saddleGradOp_sub_sq_le
      (fun x₁ x₂ y ↦ (hLx y).lipschitz x₁ x₂) hgx_y hgy_x hgy_y z₁ z₂
    have hcoeff : 1 - 2 * γ * μ + γ ^ 2 * (4 * L ^ 2) ≤ r := by
      have hden_ne : den ≠ 0 := hden.ne'
      have hdiff_eq : r - (1 - 2 * γ * μ + γ ^ 2 * (4 * L ^ 2)) = μ ^ 4 / den ^ 2 := by
        simp only [γ, r, den]
        field_simp
        ring
      have hnonneg : 0 ≤ μ ^ 4 / den ^ 2 := by positivity
      linarith
    have hmul_sm : 2 * γ * (μ * ‖z₁ - z₂‖ ^ 2) ≤
        2 * γ * ⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ :=
      mul_le_mul_of_nonneg_left hsm (by positivity)
    have hmul_lip : γ ^ 2 * ‖saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂‖ ^ 2 ≤
        γ ^ 2 * (4 * L ^ 2 * ‖z₁ - z₂‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlip (sq_nonneg γ)
    calc
      ‖T z₁ - T z₂‖ ^ 2 ≤ (1 - 2 * γ * μ + γ ^ 2 * (4 * L ^ 2)) * ‖z₁ - z₂‖ ^ 2 := by
        linarith
      _ ≤ r * ‖z₁ - z₂‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hcontract : ContractingWith K T := ⟨hK_lt, hK_lip⟩
  let zStar : WithLp 2 (X × Y) := hcontract.fixedPoint T
  have hfix_iff : ∀ z : WithLp 2 (X × Y),
      T z = z ↔ _root_.IsSaddlePointOn Set.univ Set.univ f (WithLp.ofLp z).1 (WithLp.ofLp z).2 := by
    intro z
    have hTz : T z = z ↔ saddleGradOp gx gy z = 0 := by
      simp only [T, sub_eq_self, smul_eq_zero, hγ.ne', false_or]
    rw [hTz, saddleGradOp_eq_zero_iff]
    refine ⟨fun ⟨hgx0, hgy0⟩ x' _ y' _ ↦ ?_, fun hs ↦ ?_⟩
    · have hle_y := le_add_inner_sub_half_of_strongConcaveOn_univ (hμy (WithLp.ofLp z).1)
        (hgy_fd (WithLp.ofLp z).1) (WithLp.ofLp z).2 y'
      have hgy_z : gy (WithLp.ofLp z).1 (WithLp.ofLp z).2 = 0 := hgy0
      rw [hgy_z, inner_zero_left, add_zero] at hle_y
      have hquad_y : 0 ≤ μ / 2 * ‖y' - (WithLp.ofLp z).2‖ ^ 2 := by positivity
      have hle_x := (hμx (WithLp.ofLp z).2).add_add_le_of_hasFDerivWithinAt
        (Set.mem_univ (WithLp.ofLp z).1) (Set.mem_univ x')
        (hgx_fd (WithLp.ofLp z).1 (WithLp.ofLp z).2).hasFDerivWithinAt
      have hgx_z : gx (WithLp.ofLp z).1 (WithLp.ofLp z).2 = 0 := hgx0
      simp only [innerSL_apply_apply, hgx_z, inner_zero_left, add_zero] at hle_x
      have hquad_x : 0 ≤ μ / 2 * ‖x' - (WithLp.ofLp z).1‖ ^ 2 := by positivity
      linarith
    · have hzero := saddleGradOp_eq_zero_of_isSaddlePointOn_univ
        (hgx_fd (WithLp.ofLp z).1 (WithLp.ofLp z).2)
        (hgy_fd (WithLp.ofLp z).1 (WithLp.ofLp z).2) hs
      rw [saddleGradOp_eq_zero_iff] at hzero
      exact hzero
  refine ⟨WithLp.ofLp zStar, (hfix_iff zStar).1 hcontract.fixedPoint_isFixedPt, fun p hp ↦ ?_⟩
  have hzp : T (WithLp.toLp 2 p) = WithLp.toLp 2 p := (hfix_iff (WithLp.toLp 2 p)).2 hp
  have heq : WithLp.toLp 2 p = zStar := hcontract.fixedPoint_unique hzp
  simpa using congrArg WithLp.ofLp heq

end MonotoneAndStrong

/-! ### Nontrivial benchmark and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Positive coupled bilinear-quadratic witness**: on any nontrivial Hilbert space `E`,
`f x y = ⟪x, y⟫_ℝ + (1 / 2) * ‖x‖ ^ 2 - (1 / 2) * ‖y‖ ^ 2` with partial gradients
`gx x y = y + x` and `gy x y = x - y` is partially `1`-smooth and `1`-strongly convex--strongly
concave with `saddleGradOp gx gy (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (y + x, y - x)`,
admitting `(0, 0)` as its unique global saddle point with strict saddle separation at nonzero
vectors. -/
theorem saddleGradOp_bilinear_witness [CompleteSpace E] [Nontrivial E] :
    let f : E → E → ℝ := fun x y ↦ ⟪x, y⟫_ℝ + (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2
    let gx : E → E → E := fun x y ↦ y + x
    let gy : E → E → E := fun x y ↦ x - y
    (∀ x y : E, saddleGradOp gx gy (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (y + x, y - x)) ∧
    (∃! p : E × E, _root_.IsSaddlePointOn Set.univ Set.univ f p.1 p.2) ∧
    _root_.IsSaddlePointOn Set.univ Set.univ f 0 0 ∧
    (∃ v : E, v ≠ 0 ∧ saddleGradOp gx gy (WithLp.toLp 2 (v, 0)) ≠ 0 ∧
      f 0 v < f 0 0 ∧ f 0 0 < f v 0) := by
  let f : E → E → ℝ := fun x y ↦ ⟪x, y⟫_ℝ + (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2
  let gx : E → E → E := fun x y ↦ y + x
  let gy : E → E → E := fun x y ↦ x - y
  have hhalf_fderiv : ∀ u : E, HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ u) u := by
    intro u
    have hsq := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ)
    refine hsq.congr_fderiv ?_
    ext w
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply]
    ring
  have hLx : ∀ y : E, TauCeti.HasLipschitzGrad 1 (fun x ↦ f x y) (fun x ↦ gx x y) := by
    intro y
    refine ⟨zero_le_one, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
    · have hlin : HasFDerivAt (fun x' : E ↦ ⟪y, x'⟫_ℝ) (innerSL ℝ y) x :=
        (innerSL ℝ y).hasFDerivAt
      have hcomm : (fun x' : E ↦ ⟪y, x'⟫_ℝ) = (fun x' : E ↦ ⟪x', y⟫_ℝ) :=
        funext fun x' ↦ real_inner_comm x' y
      rw [hcomm] at hlin
      have hadd := (hlin.add (hhalf_fderiv x)).sub_const ((1 / 2 : ℝ) * ‖y‖ ^ 2)
      refine hadd.congr_fderiv ?_
      ext w
      simp [gx]
    · have hsub : (y + x₁) - (y + x₂) = x₁ - x₂ := by abel
      rw [hsub, one_mul]
  have hLy : ∀ x : E, TauCeti.HasLipschitzGrad 1 (fun y ↦ -f x y) (fun y ↦ -gy x y) := by
    intro x
    refine ⟨zero_le_one, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
    · have hlin : HasFDerivAt (fun y' : E ↦ ⟪x, y'⟫_ℝ) (innerSL ℝ x) y :=
        (innerSL ℝ x).hasFDerivAt
      have hfun : (fun y' : E ↦ -f x y') =
          fun y' : E ↦ (1 / 2 : ℝ) * ‖y'‖ ^ 2 - ⟪x, y'⟫_ℝ - (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
        funext y'; simp only [f]; ring
      rw [hfun]
      have hsub := ((hhalf_fderiv y).sub hlin).sub_const ((1 / 2 : ℝ) * ‖x‖ ^ 2)
      refine hsub.congr_fderiv ?_
      ext w
      simp [gy, sub_eq_add_neg]
    · have hsub : -(x - y₁) - -(x - y₂) = y₁ - y₂ := by abel
      rw [hsub, one_mul]
  have haff_conv : ∀ c : ℝ, ∀ u : E, ConvexOn ℝ Set.univ (fun w : E ↦ ⟪w, u⟫_ℝ + c) := by
    intro c u
    refine ⟨convex_univ, fun w₁ _ w₂ _ a b _ _ hab ↦ ?_⟩
    simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
    linarith [show c = a * c + b * c by rw [← add_mul, hab, one_mul]]
  have haff_conc : ∀ c : ℝ, ∀ u : E, ConcaveOn ℝ Set.univ (fun w : E ↦ ⟪w, u⟫_ℝ + c) := by
    intro c u
    refine ⟨convex_univ, fun w₁ _ w₂ _ a b _ _ hab ↦ ?_⟩
    simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
    linarith [show c = a * c + b * c by rw [← add_mul, hab, one_mul]]
  have hμx : ∀ y : E, StrongConvexOn Set.univ 1 (fun x ↦ f x y) := by
    intro y
    rw [strongConvexOn_iff_convex]
    have hfun : (fun x : E ↦ f x y - 1 / 2 * ‖x‖ ^ 2) =
        fun x : E ↦ ⟪x, y⟫_ℝ + (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by
      funext x; simp only [f]; ring
    rw [hfun]
    exact haff_conv _ y
  have hμy : ∀ x : E, StrongConcaveOn Set.univ 1 (fun y ↦ f x y) := by
    intro x
    rw [strongConcaveOn_iff_convex]
    have hfun : (fun y : E ↦ f x y + 1 / 2 * ‖y‖ ^ 2) =
        fun y : E ↦ ⟪y, x⟫_ℝ + (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
      funext y; simp only [f, real_inner_comm x y]; ring
    rw [hfun]
    exact haff_conc _ x
  have hex := existsUnique_isSaddlePoint_of_strongConvex_strongConcave
    zero_lt_one zero_lt_one hLx hLy
    (fun x y₁ y₂ ↦ by
      have hsub : gx x y₁ - gx x y₂ = y₁ - y₂ := by simp only [gx]; abel
      rw [hsub, one_mul])
    (fun x₁ x₂ y ↦ by
      have hsub : gy x₁ y - gy x₂ y = x₁ - x₂ := by simp only [gy]; abel
      rw [hsub, one_mul])
    hμx hμy
  have hs0 : _root_.IsSaddlePointOn Set.univ Set.univ f 0 0 := by
    intro x _ y _
    simp only [f, inner_zero_left, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, sub_zero, zero_sub]
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  refine ⟨fun x y ↦ by simp [saddleGradOp_apply], hex, hs0, v, hv, ?_, ?_, ?_⟩
  · intro hzero
    have hfst := congrArg (fun z : WithLp 2 (E × E) ↦ (WithLp.ofLp z).1) hzero
    simp [saddleGradOp_apply, hv] at hfst
  · simp only [inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, sub_zero, zero_sub]
    linarith
  · simp only [inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, sub_zero]
    linarith

/-- **Operator-norm sharpness witness**: on any nontrivial real inner product space `E` and any
`G ≥ 0`, there exist partial gradients `gx, gy` of a bilinear--linear saddle function with
`‖gx x y‖ = G` and `‖gy x y‖ = G` everywhere such that `‖saddleGradOp gx gy z‖ = Real.sqrt 2 * G`
attains the `√2 * G` upper bound. -/
theorem saddleGradOp_norm_sharpness_witness [Nontrivial E] {G : ℝ} (hG : 0 ≤ G) :
    ∃ (f : E → E → ℝ) (gx gy : E → E → E),
      (∀ x y : E, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x) ∧
      (∀ x y : E, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y) ∧
      (∀ x y : E, ‖gx x y‖ = G) ∧
      (∀ x y : E, ‖gy x y‖ = G) ∧
      (∀ z : WithLp 2 (E × E), ‖saddleGradOp gx gy z‖ = Real.sqrt 2 * G) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  let e : E := (‖u‖)⁻¹ • u
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hun.le), inv_mul_cancel₀ hun.ne']
  let v : E := G • e
  have hv_norm : ‖v‖ = G := by
    rw [norm_smul, Real.norm_of_nonneg hG, he, mul_one]
  let f : E → E → ℝ := fun x y ↦ ⟪v, x⟫_ℝ + ⟪v, y⟫_ℝ
  let gx : E → E → E := fun _ _ ↦ v
  let gy : E → E → E := fun _ _ ↦ v
  refine ⟨f, gx, gy, ?_, ?_, fun _ _ ↦ hv_norm, fun _ _ ↦ hv_norm, fun z ↦ ?_⟩
  · intro x y
    simpa [f, gx] using ((innerSL ℝ v).hasFDerivAt (x := x)).add_const ⟪v, y⟫_ℝ
  · intro x y
    simpa [f, gy] using ((innerSL ℝ v).hasFDerivAt (x := y)).const_add ⟪v, x⟫_ℝ
  · refine le_antisymm (norm_saddleGradOp_le (le_of_eq hv_norm) (le_of_eq hv_norm)) ?_
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt zero_le_two, norm_saddleGradOp_sq_eq]
    simp only [gx, gy, hv_norm]
    linarith

/-- **Sharpness of strong convexity--strong concavity**: on any nontrivial real inner product
space `E`, relaxing `0 < μ` to `μ = 0` breaks unique saddle-point existence even for smooth
convex--concave functions with `1`-Lipschitz gradients — both via non-existence (`f x y = ⟪v, x⟫_ℝ`
with `v ≠ 0`) and via non-uniqueness (`f x y = 0`). -/
theorem not_existsUnique_isSaddlePoint_without_strongConvexity [Nontrivial E] :
    (∃ (f : E → E → ℝ) (gx gy : E → E → E),
      (∀ y : E, TauCeti.HasLipschitzGrad 1 (fun x ↦ f x y) (fun x ↦ gx x y)) ∧
      (∀ x : E, TauCeti.HasLipschitzGrad 1 (fun y ↦ -f x y) (fun y ↦ -gy x y)) ∧
      (∀ y : E, StrongConvexOn Set.univ 0 (fun x ↦ f x y)) ∧
      (∀ x : E, StrongConcaveOn Set.univ 0 (fun y ↦ f x y)) ∧
      ¬ ∃ p : E × E, _root_.IsSaddlePointOn Set.univ Set.univ f p.1 p.2) ∧
    (¬ ∃! p : E × E, _root_.IsSaddlePointOn Set.univ Set.univ (fun _ _ : E ↦ (0 : ℝ)) p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let f : E → E → ℝ := fun x _ ↦ ⟪v, x⟫_ℝ
    let gx : E → E → E := fun _ _ ↦ v
    let gy : E → E → E := fun _ _ ↦ 0
    refine ⟨f, gx, gy, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      refine ⟨zero_le_one, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
      · simpa [f, gx] using (innerSL ℝ v).hasFDerivAt (x := x)
      · simp [gx]
    · intro x
      refine ⟨zero_le_one, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
      · have hconst : (fun _ : E ↦ -f x 0) = fun y' : E ↦ -f x y' := rfl
        rw [← hconst]
        simpa [gy] using hasFDerivAt_const (-f x 0) y
      · simp [gy]
    · intro _
      rw [strongConvexOn_zero]
      refine ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩
      simp only [f, inner_add_right, inner_smul_right, smul_eq_mul, le_rfl]
    · intro _
      rw [strongConcaveOn_zero]
      exact concaveOn_const _ convex_univ
    · rintro ⟨⟨xStar, yStar⟩, hs⟩
      have hle := hs (xStar - v) (Set.mem_univ _) yStar (Set.mem_univ _)
      simp only [f, inner_sub_right, real_inner_self_eq_norm_sq] at hle
      have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
      linarith
  · rintro ⟨⟨xStar, yStar⟩, _, huniq⟩
    obtain ⟨u₁, u₂, hne⟩ := exists_pair_ne E
    have h1 : (u₁, yStar) = (xStar, yStar) :=
      huniq (u₁, yStar) fun _ _ _ _ ↦ le_rfl
    have h2 : (u₂, yStar) = (xStar, yStar) :=
      huniq (u₂, yStar) fun _ _ _ _ ↦ le_rfl
    exact hne (Prod.mk.inj (h1.trans h2.symm)).1

end Witnesses

end Optimization

end
