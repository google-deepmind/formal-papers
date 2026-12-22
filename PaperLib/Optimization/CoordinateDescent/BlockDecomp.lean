/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Orthogonal Block Decompositions and Blockwise Lipschitz Gradients

This module develops coordinate-free orthogonal block decompositions of real Hilbert spaces,
block-weighted inner products and norms, blockwise Lipschitz continuity of Fréchet gradients with
the associated blockwise quadratic descent lemma, composition with bounded linear adjoints, and the
canonical instantiation on `EuclideanSpace ℝ (Fin m)` induced by any row-index partition
`blockOf : Fin m → Fin M` (including contiguous block sizes `∑ i, m i = m`).

## Main declarations

- `Optimization.IsOrthogonalBlockFamily`, `Optimization.isOrthogonalBlockFamily_def`,
  `Optimization.isOrthogonalBlockFamily_iff`: orthogonal family of isometric block lifts
  `U i : B i →L[ℝ] E` satisfying `U_i† ∘ U_i = id` and `∑ i, U_i ∘ U_i† = id`.
- `Optimization.IsOrthogonalBlockFamily.adjoint_comp_eq_zero_of_ne`,
  `Optimization.IsOrthogonalBlockFamily.inner_lift_eq_zero_of_ne`,
  `Optimization.IsOrthogonalBlockFamily.inner_lift_self`,
  `Optimization.IsOrthogonalBlockFamily.norm_lift`,
  `Optimization.IsOrthogonalBlockFamily.sum_lift_adjoint`,
  `Optimization.IsOrthogonalBlockFamily.norm_sq_eq_sum_adjoint`,
  `Optimization.IsOrthogonalBlockFamily.inner_eq_sum_adjoint`: orthogonality, Pythagoras, and
  block reconstruction identities.
- `Optimization.blockWeightedNormSq`, `Optimization.blockWeightedInner`,
  `Optimization.blockWeightedNormSq_nonneg`, `Optimization.blockWeightedInner_self`: block-weighted
  norms `∑ i, w i * ‖U_i† x‖ ^ 2` and inner products.
- `Optimization.HasBlockLipschitzGrad`, `Optimization.HasBlockLipschitzGrad.block_descent_le`,
  `Optimization.HasBlockLipschitzGrad.of_hasLipschitzGrad`,
  `Optimization.HasBlockLipschitzGrad.comp_adjoint`: blockwise gradient smoothness and descent.
- `Optimization.partitionBlockIndex`, `Optimization.partitionBlockU`,
  `Optimization.isOrthogonalBlockFamily_partition`, `Optimization.contiguousBlockOf`,
  `Optimization.matrixBlockNormSq_pos`: Euclidean row-partition instantiation and nonzero-block
  matrix norm positivity.
- `Optimization.exists_nontrivial_partitionBlock_witness`,
  `Optimization.exists_nonorthogonal_not_isOrthogonalBlockFamily`: positive and negative witnesses.

## References

* Lionel Tondji, Ion Necoara, Dirk A. Lorenz, *Acceleration and restart for the randomized
  Bregman-Kaczmarz method*, arXiv:2310.17338 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Optimization

section OrthogonalBlockFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A finite family of continuous linear maps `U i : B i →L[ℝ] E` between real Hilbert spaces is an
*orthogonal block family* if each `U i` is an isometric embedding (`U_i† ∘ U_i = id`) and the
associated orthogonal projections resolve the identity (`∑ i, U_i ∘ U_i† = id`). -/
def IsOrthogonalBlockFamily {M : ℕ} {B : Fin M → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]
    (U : ∀ i : Fin M, B i →L[ℝ] E) : Prop :=
  (∀ i : Fin M, (U i).adjoint.comp (U i) = ContinuousLinearMap.id ℝ (B i)) ∧
    (∑ i : Fin M, (U i).comp (U i).adjoint = ContinuousLinearMap.id ℝ E)

/-- Defining formula for `Optimization.IsOrthogonalBlockFamily`. -/
theorem isOrthogonalBlockFamily_def {M : ℕ} {B : Fin M → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]
    (U : ∀ i : Fin M, B i →L[ℝ] E) :
    IsOrthogonalBlockFamily U =
      ((∀ i : Fin M, (U i).adjoint.comp (U i) = ContinuousLinearMap.id ℝ (B i)) ∧
        (∑ i : Fin M, (U i).comp (U i).adjoint = ContinuousLinearMap.id ℝ E)) :=
  rfl

/-- Unfolding equivalence for `Optimization.IsOrthogonalBlockFamily`. -/
@[simp, grind =]
theorem isOrthogonalBlockFamily_iff {M : ℕ} {B : Fin M → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]
    {U : ∀ i : Fin M, B i →L[ℝ] E} :
    IsOrthogonalBlockFamily U ↔
      (∀ i : Fin M, (U i).adjoint.comp (U i) = ContinuousLinearMap.id ℝ (B i)) ∧
        (∑ i : Fin M, (U i).comp (U i).adjoint = ContinuousLinearMap.id ℝ E) :=
  Iff.rfl

namespace IsOrthogonalBlockFamily

variable {M : ℕ} {B : Fin M → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]
  {U : ∀ i : Fin M, B i →L[ℝ] E}

/-- Applying `U_i†` to `U_i v` recovers `v`. -/
theorem adjoint_lift (hU : IsOrthogonalBlockFamily U) (i : Fin M) (v : B i) :
    (U i).adjoint (U i v) = v := by
  have h := DFunLike.congr_fun (hU.1 i) v
  simpa using h

/-- Reconstruction identity: `∑ i, U_i (U_i† x) = x`. -/
theorem sum_lift_adjoint (hU : IsOrthogonalBlockFamily U) (x : E) :
    ∑ i : Fin M, U i ((U i).adjoint x) = x := by
  have h := DFunLike.congr_fun hU.2 x
  simpa [sum_apply] using h

/-- Each block lift `U i` preserves inner products: `⟪U_i u, U_i v⟫_ℝ = ⟪u, v⟫_ℝ`. -/
theorem inner_lift_self (hU : IsOrthogonalBlockFamily U) (i : Fin M) (u v : B i) :
    ⟪U i u, U i v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, hU.adjoint_lift]

/-- Each block lift `U i` is norm-preserving: `‖U_i u‖ = ‖u‖`. -/
theorem norm_lift (hU : IsOrthogonalBlockFamily U) (i : Fin M) (u : B i) :
    ‖U i u‖ = ‖u‖ := by
  have hsq : ‖U i u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hU.inner_lift_self]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg u) (by rw [← sq, ← sq, hsq]) |>.antisymm
    (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg (U i u)) (by rw [← sq, ← sq, hsq]))

/-- Operator-norm bound `‖(U i).adjoint x‖ ≤ ‖x‖` and norm-squared Pythagoras identity. -/
theorem norm_sq_eq_sum_adjoint (hU : IsOrthogonalBlockFamily U) (x : E) :
    ‖x‖ ^ 2 = ∑ i : Fin M, ‖(U i).adjoint x‖ ^ 2 := by
  calc ‖x‖ ^ 2
      = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq x).symm
    _ = ⟪x, ∑ i : Fin M, U i ((U i).adjoint x)⟫_ℝ := by rw [hU.sum_lift_adjoint]
    _ = ∑ i : Fin M, ⟪x, U i ((U i).adjoint x)⟫_ℝ := inner_sum _ _ _
    _ = ∑ i : Fin M, ⟪(U i).adjoint x, (U i).adjoint x⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ContinuousLinearMap.adjoint_inner_left]
    _ = ∑ i : Fin M, ‖(U i).adjoint x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq _

/-- Inner product Pythagoras identity `⟪x, y⟫_ℝ = ∑ i, ⟪U_i† x, U_i† y⟫_ℝ`. -/
theorem inner_eq_sum_adjoint (hU : IsOrthogonalBlockFamily U) (x y : E) :
    ⟪x, y⟫_ℝ = ∑ i : Fin M, ⟪(U i).adjoint x, (U i).adjoint y⟫_ℝ := by
  calc ⟪x, y⟫_ℝ
      = ⟪x, ∑ i : Fin M, U i ((U i).adjoint y)⟫_ℝ := by rw [hU.sum_lift_adjoint]
    _ = ∑ i : Fin M, ⟪x, U i ((U i).adjoint y)⟫_ℝ := inner_sum _ _ _
    _ = ∑ i : Fin M, ⟪(U i).adjoint x, (U i).adjoint y⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ContinuousLinearMap.adjoint_inner_left]

/-- Distinct blocks are orthogonal: for `i ≠ j`, `(U i).adjoint.comp (U j) = 0`. -/
theorem adjoint_comp_eq_zero_of_ne (hU : IsOrthogonalBlockFamily U) {i j : Fin M} (hij : i ≠ j) :
    (U i).adjoint.comp (U j) = 0 := by
  ext1 v
  have hsum := hU.norm_sq_eq_sum_adjoint (U j v)
  rw [hU.norm_lift] at hsum
  have hzero_all : ∑ k : Fin M, ‖(U k).adjoint (U j v)‖ ^ 2 - ‖(U j).adjoint (U j v)‖ ^ 2 = 0 := by
    rw [hU.adjoint_lift]; linarith
  have hdrop : ∑ k ∈ Finset.univ.erase j, ‖(U k).adjoint (U j v)‖ ^ 2 = 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ ‖(U k).adjoint (U j v)‖ ^ 2)
      (Finset.mem_univ j)] at hzero_all
    linarith
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hle := Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖(U k).adjoint (U j v)‖) hi_mem
  rw [hdrop] at hle
  have hsq : ‖(U i).adjoint (U j v)‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Distinct block lifts are orthogonal: `⟪U_i u, U_j v⟫_ℝ = 0` for `i ≠ j`. -/
theorem inner_lift_eq_zero_of_ne (hU : IsOrthogonalBlockFamily U) {i j : Fin M} (hij : i ≠ j)
    (u : B i) (v : B j) : ⟪U i u, U j v⟫_ℝ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  have hcomp : (U i).adjoint (U j v) = 0 :=
    DFunLike.congr_fun (hU.adjoint_comp_eq_zero_of_ne hij) v
  rw [hcomp, inner_zero_right]

/-- Adjoint projection preserves norm bounds: `‖(U i).adjoint x‖ ≤ ‖x‖`. -/
theorem norm_adjoint_le (hU : IsOrthogonalBlockFamily U) (i : Fin M) (x : E) :
    ‖(U i).adjoint x‖ ≤ ‖x‖ := by
  have hle : ‖(U i).adjoint x‖ ^ 2 ≤ ∑ j : Fin M, ‖(U j).adjoint x‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(U j).adjoint x‖) (Finset.mem_univ i)
  rw [← hU.norm_sq_eq_sum_adjoint] at hle
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa [sq] using hle)

/-- Operator norm bound `‖U i‖ ≤ 1` and `‖(U i).adjoint‖ ≤ 1`. -/
theorem opNorm_adjoint_le_one (hU : IsOrthogonalBlockFamily U) (i : Fin M) :
    ‖(U i).adjoint‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using hU.norm_adjoint_le i x

/-- Block-coordinate update identity: `(U j).adjoint (x + U i h) = (U j).adjoint x` for `j ≠ i`,
and `(U i).adjoint (x + U i h) = (U i).adjoint x + h`. -/
theorem adjoint_add_lift (hU : IsOrthogonalBlockFamily U) (i j : Fin M) (x : E) (h : B i) :
    (U j).adjoint (x + U i h) =
      if hij : j = i then (U j).adjoint x + hij ▸ h else (U j).adjoint x := by
  rw [map_add]
  split_ifs with hij
  · subst hij; simp [hU.adjoint_lift]
  · have hzero : (U j).adjoint (U i h) = 0 :=
      DFunLike.congr_fun (hU.adjoint_comp_eq_zero_of_ne hij) h
    simp [hzero]

end IsOrthogonalBlockFamily

section BlockWeightedNorm

variable {M : ℕ} {B : Fin M → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]

/-- Block-weighted squared norm `‖x‖_w^2 = ∑ i, w i * ‖U_i† x‖^2`. -/
noncomputable def blockWeightedNormSq (U : ∀ i : Fin M, B i →L[ℝ] E) (w : Fin M → ℝ) (x : E) : ℝ :=
  ∑ i : Fin M, w i * ‖(U i).adjoint x‖ ^ 2

/-- Defining formula for `Optimization.blockWeightedNormSq`. -/
theorem blockWeightedNormSq_def (U : ∀ i : Fin M, B i →L[ℝ] E) (w : Fin M → ℝ) (x : E) :
    blockWeightedNormSq U w x = ∑ i : Fin M, w i * ‖(U i).adjoint x‖ ^ 2 :=
  rfl

/-- Evaluation formula for `Optimization.blockWeightedNormSq`. -/
@[simp, grind =]
theorem blockWeightedNormSq_apply (U : ∀ i : Fin M, B i →L[ℝ] E) (w : Fin M → ℝ) (x : E) :
    blockWeightedNormSq U w x = ∑ i : Fin M, w i * ‖(U i).adjoint x‖ ^ 2 :=
  rfl

/-- Block-weighted squared norm vanishes at `0`. -/
theorem blockWeightedNormSq_zero (U : ∀ i : Fin M, B i →L[ℝ] E) (w : Fin M → ℝ) :
    blockWeightedNormSq U w 0 = 0 := by
  simp

/-- Block-weighted squared norm is symmetric under negation. -/
theorem blockWeightedNormSq_neg (U : ∀ i : Fin M, B i →L[ℝ] E) (w : Fin M → ℝ) (x : E) :
    blockWeightedNormSq U w (-x) = blockWeightedNormSq U w x := by
  simp

/-- Nonnegativity of `blockWeightedNormSq` when weights `w i` are nonnegative. -/
theorem blockWeightedNormSq_nonneg {U : ∀ i : Fin M, B i →L[ℝ] E} {w : Fin M → ℝ}
    (hw : ∀ i, 0 ≤ w i) (x : E) : 0 ≤ blockWeightedNormSq U w x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Monotonicity of `blockWeightedNormSq` in the block weights. -/
theorem blockWeightedNormSq_mono (U : ∀ i : Fin M, B i →L[ℝ] E) {w₁ w₂ : Fin M → ℝ}
    (hw : ∀ i, w₁ i ≤ w₂ i) (x : E) :
    blockWeightedNormSq U w₁ x ≤ blockWeightedNormSq U w₂ x :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)

/-- With unit weights `w = 1`, `blockWeightedNormSq U 1 x = ‖x‖ ^ 2`. -/
theorem blockWeightedNormSq_one {U : ∀ i : Fin M, B i →L[ℝ] E} (hU : IsOrthogonalBlockFamily U)
    (x : E) : blockWeightedNormSq U (fun _ ↦ 1) x = ‖x‖ ^ 2 := by
  simp [hU.norm_sq_eq_sum_adjoint]

/-- Upper bound by maximum weight: `blockWeightedNormSq U w x ≤ C * ‖x‖ ^ 2` if `∀ i, w i ≤ C`. -/
theorem blockWeightedNormSq_le_mul_norm_sq {U : ∀ i : Fin M, B i →L[ℝ] E}
    (hU : IsOrthogonalBlockFamily U) {w : Fin M → ℝ} {C : ℝ} (hw : ∀ i, w i ≤ C) (x : E) :
    blockWeightedNormSq U w x ≤ C * ‖x‖ ^ 2 := by
  calc blockWeightedNormSq U w x
      ≤ blockWeightedNormSq U (fun _ ↦ C) x := blockWeightedNormSq_mono U hw x
    _ = C * ∑ i : Fin M, ‖(U i).adjoint x‖ ^ 2 := by
        simp only [blockWeightedNormSq_def, Finset.mul_sum]
    _ = C * ‖x‖ ^ 2 := by rw [← hU.norm_sq_eq_sum_adjoint]

/-- Lower bound by minimum weight: `c * ‖x‖ ^ 2 ≤ blockWeightedNormSq U w x` if `∀ i, c ≤ w i`. -/
theorem mul_norm_sq_le_blockWeightedNormSq {U : ∀ i : Fin M, B i →L[ℝ] E}
    (hU : IsOrthogonalBlockFamily U) {w : Fin M → ℝ} {c : ℝ} (hw : ∀ i, c ≤ w i) (x : E) :
    c * ‖x‖ ^ 2 ≤ blockWeightedNormSq U w x := by
  calc c * ‖x‖ ^ 2
      = c * ∑ i : Fin M, ‖(U i).adjoint x‖ ^ 2 := by rw [← hU.norm_sq_eq_sum_adjoint]
    _ = blockWeightedNormSq U (fun _ ↦ c) x := by
        simp only [blockWeightedNormSq_def, Finset.mul_sum]
    _ ≤ blockWeightedNormSq U w x := blockWeightedNormSq_mono U hw x

/-- Block-weighted inner product `⟨x, y⟩_w = ∑ i, w i * ⟪U_i† x, U_i† y⟫_ℝ`. -/
noncomputable def blockWeightedInner (U : ∀ i : Fin M, B i →L[ℝ] E) (w : Fin M → ℝ) (x y : E) :
    ℝ :=
  ∑ i : Fin M, w i * ⟪(U i).adjoint x, (U i).adjoint y⟫_ℝ

/-- Defining formula for `Optimization.blockWeightedInner`. -/
theorem blockWeightedInner_def (U : ∀ i : Fin M, B i →L[ℝ] E) (w : Fin M → ℝ) (x y : E) :
    blockWeightedInner U w x y = ∑ i : Fin M, w i * ⟪(U i).adjoint x, (U i).adjoint y⟫_ℝ :=
  rfl

/-- Evaluation formula for `Optimization.blockWeightedInner`. -/
@[simp, grind =]
theorem blockWeightedInner_apply (U : ∀ i : Fin M, B i →L[ℝ] E) (w : Fin M → ℝ) (x y : E) :
    blockWeightedInner U w x y = ∑ i : Fin M, w i * ⟪(U i).adjoint x, (U i).adjoint y⟫_ℝ :=
  rfl

/-- Diagonal evaluation `blockWeightedInner U w x x = blockWeightedNormSq U w x`. -/
theorem blockWeightedInner_self (U : ∀ i : Fin M, B i →L[ℝ] E) (w : Fin M → ℝ) (x : E) :
    blockWeightedInner U w x x = blockWeightedNormSq U w x := by
  simp

/-- Symmetry of `blockWeightedInner`. -/
theorem blockWeightedInner_symm (U : ∀ i : Fin M, B i →L[ℝ] E) (w : Fin M → ℝ) (x y : E) :
    blockWeightedInner U w x y = blockWeightedInner U w y x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]

/-- Three-point quadratic expansion for `blockWeightedNormSq`. -/
theorem blockWeightedNormSq_sub_eq (U : ∀ i : Fin M, B i →L[ℝ] E) (w : Fin M → ℝ) (a b : E) :
    blockWeightedNormSq U w (a - b) =
      blockWeightedNormSq U w a - 2 * blockWeightedInner U w a b + blockWeightedNormSq U w b := by
  simp only [blockWeightedNormSq_def, blockWeightedInner_def, map_sub, norm_sub_sq_real,
    mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  ring_nf

/-- Single-block update expansion for `blockWeightedNormSq` when `U` is orthogonal: updating
coordinate `i` by `U i h` changes `blockWeightedNormSq U w` only in block `i`. -/
theorem blockWeightedNormSq_add_lift {U : ∀ i : Fin M, B i →L[ℝ] E}
    (hU : IsOrthogonalBlockFamily U) (w : Fin M → ℝ) (i : Fin M) (x : E) (h : B i) :
    blockWeightedNormSq U w (x + U i h) =
      blockWeightedNormSq U w x + 2 * w i * ⟪(U i).adjoint x, h⟫_ℝ + w i * ‖h‖ ^ 2 := by
  simp only [blockWeightedNormSq_def]
  have hdiff : ∑ j : Fin M, w j * ‖(U j).adjoint (x + U i h)‖ ^ 2 -
      ∑ j : Fin M, w j * ‖(U j).adjoint x‖ ^ 2 =
      w i * (‖(U i).adjoint x + h‖ ^ 2 - ‖(U i).adjoint x‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [hU.adjoint_lift, mul_sub]
    · intro j _ hji
      have hzero : (U j).adjoint (U i h) = 0 :=
        DFunLike.congr_fun (hU.adjoint_comp_eq_zero_of_ne hji) h
      simp [map_add, hzero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [norm_add_sq_real] at hdiff
  linarith

end BlockWeightedNorm

end OrthogonalBlockFamily

section BlockSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : ℕ} {B : Fin M → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]

/-- Blockwise Lipschitz continuity of the gradient of `f : E → ℝ` with gradient `g : E → E` along
a family `U i : B i →L[ℝ] E` with block Lipschitz constants `L : Fin M → ℝ`. -/
def HasBlockLipschitzGrad (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ)
    (f : E → ℝ) (g : E → E) : Prop :=
  (∀ i : Fin M, 0 ≤ L i) ∧
    (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ (i : Fin M) (x : E) (h : B i),
      ‖(U i).adjoint (g (x + U i h)) - (U i).adjoint (g x)‖ ≤ L i * ‖h‖

/-- Defining formula for `Optimization.HasBlockLipschitzGrad`. -/
theorem hasBlockLipschitzGrad_def (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ)
    (f : E → ℝ) (g : E → E) :
    HasBlockLipschitzGrad U L f g =
      ((∀ i : Fin M, 0 ≤ L i) ∧
        (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ (i : Fin M) (x : E) (h : B i),
          ‖(U i).adjoint (g (x + U i h)) - (U i).adjoint (g x)‖ ≤ L i * ‖h‖) :=
  rfl

/-- Unfolding equivalence for `Optimization.HasBlockLipschitzGrad`. -/
@[simp, grind =]
theorem hasBlockLipschitzGrad_iff {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ}
    {f : E → ℝ} {g : E → E} :
    HasBlockLipschitzGrad U L f g ↔
      (∀ i : Fin M, 0 ≤ L i) ∧
        (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ (i : Fin M) (x : E) (h : B i),
          ‖(U i).adjoint (g (x + U i h)) - (U i).adjoint (g x)‖ ≤ L i * ‖h‖ :=
  Iff.rfl

namespace HasBlockLipschitzGrad

/-- Nonnegativity of each block Lipschitz constant `L i`. -/
theorem nonneg {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E}
    (h : HasBlockLipschitzGrad U L f g) (i : Fin M) : 0 ≤ L i :=
  h.1 i

/-- Global Fréchet differentiability with inner-product gradient `g x`. -/
theorem hasFDerivAt {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E}
    (h : HasBlockLipschitzGrad U L f g) (x : E) : HasFDerivAt f (innerSL ℝ (g x)) x :=
  h.2.1 x

/-- Blockwise Lipschitz gradient bound along block `i`. -/
theorem block_lipschitz {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E}
    (hLip : HasBlockLipschitzGrad U L f g) (i : Fin M) (x : E) (h : B i) :
    ‖(U i).adjoint (g (x + U i h)) - (U i).adjoint (g x)‖ ≤ L i * ‖h‖ :=
  hLip.2.2 i x h

/-- **Blockwise descent lemma**: if `f` has `L`-blockwise Lipschitz gradient `g` along `U`, then
for every `i`, `x : E`, and `h : B i`,
`f (x + U_i h) ≤ f x + ⟪U_i† (g x), h⟫_ℝ + L_i / 2 * ‖h‖ ^ 2`. -/
theorem block_descent_le {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E}
    (hLip : HasBlockLipschitzGrad U L f g) (i : Fin M) (x : E) (h : B i) :
    f (x + U i h) ≤ f x + ⟪(U i).adjoint (g x), h⟫_ℝ + L i / 2 * ‖h‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • U i h
  let φ : ℝ → ℝ := f ∘ γ
  let bound : ℝ → ℝ := fun t ↦ f x + t * ⟪(U i).adjoint (g x), h⟫_ℝ + L i * ‖h‖ ^ 2 * (t * t / 2)
  have hγ : ∀ t : ℝ, HasDerivAt γ (U i h) t := fun t ↦ by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (U i h)).const_add x
  have hφ : ∀ t : ℝ, HasDerivAt φ ⟪(U i).adjoint (g (γ t)), h⟫_ℝ t := fun t ↦ by
    have hcomp := (hLip.hasFDerivAt (γ t)).comp_hasDerivAt t (hγ t)
    simpa [φ, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left] using hcomp
  have hB : ∀ t : ℝ, HasDerivAt bound (⟪(U i).adjoint (g x), h⟫_ℝ + L i * ‖h‖ ^ 2 * t) t :=
    fun t ↦ by
      have hid := (hasDerivAt_id' t).mul_const ⟪(U i).adjoint (g x), h⟫_ℝ
      rw [one_mul] at hid
      have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
        HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
      change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
      have hcm := (hss.div_const (2 : ℝ)).const_mul (L i * ‖h‖ ^ 2)
      rw [show L i * ‖h‖ ^ 2 * ((1 * t + t * 1) / 2) = L i * ‖h‖ ^ 2 * t by ring] at hcm
      exact (hid.const_add (f x)).add hcm
  have hderiv_le : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪(U i).adjoint (g (γ t)), h⟫_ℝ ≤ ⟪(U i).adjoint (g x), h⟫_ℝ + L i * ‖h‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm ((U i).adjoint (g (γ t)) - (U i).adjoint (g x)) h
    rw [inner_sub_left] at hcs
    have hstep := hLip.block_lipschitz i x (t • h)
    have hγt : γ t = x + U i (t • h) := by simp [γ, map_smul]
    rw [← hγt, norm_smul, Real.norm_of_nonneg ht.1] at hstep
    have hmul : ‖(U i).adjoint (g (γ t)) - (U i).adjoint (g x)‖ * ‖h‖ ≤ L i * ‖h‖ ^ 2 * t := by
      nlinarith [mul_le_mul_of_nonneg_right hstep (norm_nonneg h)]
    linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ t).hasDerivWithinAt) (by simp [φ, bound, γ])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hderiv_le (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f (x + U i h) := by simp [φ, γ]
  have hB1 : bound 1 = f x + ⟪(U i).adjoint (g x), h⟫_ℝ + L i / 2 * ‖h‖ ^ 2 := by
    simp [bound]; ring
  rwa [hφ1, hB1] at hle

/-- Every globally `L_all`-smooth function has blockwise Lipschitz gradient along any orthogonal
block family with constants `fun _ ↦ L_all`. -/
theorem of_hasLipschitzGrad {L_all : ℝ} {f : E → ℝ} {g : E → E}
    {U : ∀ i : Fin M, B i →L[ℝ] E} (hU : IsOrthogonalBlockFamily U)
    (hLip : TauCeti.HasLipschitzGrad L_all f g) :
    HasBlockLipschitzGrad U (fun _ ↦ L_all) f g := by
  refine ⟨fun _ ↦ hLip.nonneg, hLip.hasFDerivAt, fun i x h ↦ ?_⟩
  rw [← map_sub]
  calc ‖(U i).adjoint (g (x + U i h) - g x)‖
      ≤ ‖g (x + U i h) - g x‖ := hU.norm_adjoint_le i _
    _ ≤ L_all * ‖(x + U i h) - x‖ := hLip.lipschitz _ _
    _ = L_all * ‖h‖ := by rw [add_sub_cancel_left, hU.norm_lift]

/-- **Dual composition block smoothness**: if `φ : F → ℝ` has `Lf`-Lipschitz gradient `gφ : F → F`
and `A : F →L[ℝ] E` is a bounded linear map, then `y ↦ φ (A.adjoint y)` has gradient
`y ↦ A (gφ (A.adjoint y))` and blockwise Lipschitz constants `L i = Lf * ‖(U i).adjoint.comp A‖ ^ 2`
along any block family `U`. -/
theorem comp_adjoint {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Lf : ℝ} {φ : F → ℝ} {gφ : F → F} (hφ : TauCeti.HasLipschitzGrad Lf φ gφ)
    (U : ∀ i : Fin M, B i →L[ℝ] E) (A : F →L[ℝ] E) :
    HasBlockLipschitzGrad U (fun i ↦ Lf * ‖(U i).adjoint.comp A‖ ^ 2)
      (fun y ↦ φ (A.adjoint y)) (fun y ↦ A (gφ (A.adjoint y))) := by
  refine ⟨fun i ↦ mul_nonneg hφ.nonneg (sq_nonneg _), fun y ↦ ?_, fun i y h ↦ ?_⟩
  · have hcomp := (hφ.hasFDerivAt (A.adjoint y)).comp y A.adjoint.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  · rw [← map_sub]
    have hcomp_adj : A.adjoint (U i h) = ((U i).adjoint.comp A).adjoint h := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]; rfl
    have hnorm_adj : ‖((U i).adjoint.comp A).adjoint‖ = ‖(U i).adjoint.comp A‖ :=
      ContinuousLinearMap.adjoint.norm_map _
    calc ‖(U i).adjoint (A (gφ (A.adjoint (y + U i h))) - A (gφ (A.adjoint y)))‖
        = ‖((U i).adjoint.comp A) (gφ (A.adjoint y + A.adjoint (U i h)) - gφ (A.adjoint y))‖ := by
            rw [← map_sub, map_add]; rfl
      _ ≤ ‖(U i).adjoint.comp A‖ * ‖gφ (A.adjoint y + A.adjoint (U i h)) - gφ (A.adjoint y)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(U i).adjoint.comp A‖ * (Lf * ‖(A.adjoint y + A.adjoint (U i h)) - A.adjoint y‖) := by
            gcongr; exact hφ.lipschitz _ _
      _ = ‖(U i).adjoint.comp A‖ * (Lf * ‖((U i).adjoint.comp A).adjoint h‖) := by
            rw [add_sub_cancel_left, hcomp_adj]
      _ ≤ ‖(U i).adjoint.comp A‖ * (Lf * (‖(U i).adjoint.comp A‖ * ‖h‖)) := by
            gcongr
            · exact hφ.nonneg
            · simpa only [hnorm_adj] using ((U i).adjoint.comp A).adjoint.le_opNorm h
      _ = (Lf * ‖(U i).adjoint.comp A‖ ^ 2) * ‖h‖ := by ring

end HasBlockLipschitzGrad

end BlockSmoothness

section EuclideanPartition

/-- Subtype of coordinates in `Fin m` belonging to block `i : Fin M`. -/
abbrev partitionBlockIndex {m M : ℕ} (blockOf : Fin m → Fin M) (i : Fin M) : Type :=
  {r : Fin m // blockOf r = i}

/-- Zero-padded isometric block embedding `U_i : EuclideanSpace ℝ {r // blockOf r = i} →L[ℝ]
EuclideanSpace ℝ (Fin m)`. -/
noncomputable def partitionBlockU {m M : ℕ} (blockOf : Fin m → Fin M) (i : Fin M) :
    EuclideanSpace ℝ (partitionBlockIndex blockOf i) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  let f : EuclideanSpace ℝ (partitionBlockIndex blockOf i) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun r : Fin m ↦
        if hr : blockOf r = i then v ⟨r, hr⟩ else 0
      map_add' := fun u v ↦ by
        ext r
        change (if hr : blockOf r = i then (u + v) ⟨r, hr⟩ else 0) =
          (if hr : blockOf r = i then u ⟨r, hr⟩ else 0) +
            (if hr : blockOf r = i then v ⟨r, hr⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext r
        change (if hr : blockOf r = i then (c • u) ⟨r, hr⟩ else 0) =
          c * (if hr : blockOf r = i then u ⟨r, hr⟩ else 0)
        split_ifs <;> simp }
  f.toContinuousLinearMap

/-- Defining formula for `Optimization.partitionBlockU`. -/
theorem partitionBlockU_apply {m M : ℕ} (blockOf : Fin m → Fin M) (i : Fin M)
    (v : EuclideanSpace ℝ (partitionBlockIndex blockOf i)) (r : Fin m) :
    partitionBlockU blockOf i v r = if hr : blockOf r = i then v ⟨r, hr⟩ else 0 :=
  rfl

/-- Explicit coordinate formula for the adjoint of `partitionBlockU`. -/
theorem adjoint_partitionBlockU_apply {m M : ℕ} (blockOf : Fin m → Fin M) (i : Fin M)
    (y : EuclideanSpace ℝ (Fin m)) (r : partitionBlockIndex blockOf i) :
    (partitionBlockU blockOf i).adjoint y r = y r.val := by
  classical
  have h := ContinuousLinearMap.adjoint_inner_right (partitionBlockU blockOf i)
    (EuclideanSpace.single r (1 : ℝ)) y
  have h1 : ⟪EuclideanSpace.single r (1 : ℝ), (partitionBlockU blockOf i).adjoint y⟫_ℝ =
      (partitionBlockU blockOf i).adjoint y r := by
    simp [EuclideanSpace.inner_single_left]
  have h2 : ⟪partitionBlockU blockOf i (EuclideanSpace.single r (1 : ℝ)), y⟫_ℝ = y r.val := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, partitionBlockU_apply]
    rw [Finset.sum_eq_single r.val]
    · simp [r.property]
    · intro s _ hsr
      split_ifs with hs
      · have hne : (⟨s, hs⟩ : partitionBlockIndex blockOf i) ≠ r := by
          intro heq; exact hsr (congrArg Subtype.val heq)
        simp [hne]
      · simp
    · intro hr; exact absurd (Finset.mem_univ r.val) hr
  linarith

/-- Any partition `blockOf : Fin m → Fin M` induces an orthogonal block family on
`EuclideanSpace ℝ (Fin m)`. -/
theorem isOrthogonalBlockFamily_partition {m M : ℕ} (blockOf : Fin m → Fin M) :
    IsOrthogonalBlockFamily (partitionBlockU blockOf) := by
  constructor
  · intro i
    ext1 v
    ext1 r
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      adjoint_partitionBlockU_apply, partitionBlockU_apply]
    simp [r.property]
  · ext1 y
    ext1 r
    simp only [sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply]
    have hsum : (∑ i : Fin M,
        partitionBlockU blockOf i ((partitionBlockU blockOf i).adjoint y)).ofLp r =
        ∑ i : Fin M,
          ((partitionBlockU blockOf i ((partitionBlockU blockOf i).adjoint y)).ofLp r) := by
      simp [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum, Finset.sum_eq_single (blockOf r)]
    · rw [partitionBlockU_apply]
      simp [adjoint_partitionBlockU_apply]
    · intro j _ hjb
      rw [partitionBlockU_apply]
      simp [hjb.symm]
    · intro hb; exact absurd (Finset.mem_univ (blockOf r)) hb

/-- Contiguous block index map for prescribed block sizes `blockSizes : Fin M → ℕ` summing to
`m`. -/
def contiguousBlockOf {M : ℕ} (blockSizes : Fin M → ℕ) (r : Fin (∑ i : Fin M, blockSizes i)) :
    Fin M :=
  (finSigmaFinEquiv.symm r).1

/-- Defining formula for `Optimization.contiguousBlockOf`. -/
theorem contiguousBlockOf_def {M : ℕ} (blockSizes : Fin M → ℕ)
    (r : Fin (∑ i : Fin M, blockSizes i)) :
    contiguousBlockOf blockSizes r = (finSigmaFinEquiv.symm r).1 :=
  rfl

/-- Surjectivity of `contiguousBlockOf` when every block size is strictly positive. -/
theorem surjective_contiguousBlockOf {M : ℕ} {blockSizes : Fin M → ℕ}
    (hpos : ∀ i : Fin M, 0 < blockSizes i) :
    Function.Surjective (contiguousBlockOf blockSizes) := by
  intro i
  refine ⟨finSigmaFinEquiv ⟨i, ⟨0, hpos i⟩⟩, ?_⟩
  simp [contiguousBlockOf_def]

/-- If every row of `A : Matrix (Fin m) (Fin n) ℝ` is nonzero and `blockOf : Fin m → Fin M` is
surjective, then every row-block operator `(partitionBlockU blockOf i).adjoint.comp A_clm` has
strictly positive squared operator norm. -/
theorem matrixBlockNormSq_pos {m n M : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0) (blockOf : Fin m → Fin M)
    (hsurj : Function.Surjective blockOf) (i : Fin M) :
    0 < ‖(partitionBlockU blockOf i).adjoint.comp
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap A)‖ ^ 2 := by
  obtain ⟨r, rfl⟩ := hsurj i
  obtain ⟨c, hrc⟩ := hrow r
  let T := (partitionBlockU blockOf (blockOf r)).adjoint.comp
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
      LinearMap.toContinuousLinearMap A)
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single c (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hTe : T e ⟨r, rfl⟩ = A r c := by
    change ((partitionBlockU blockOf (blockOf r)).adjoint
      ((Matrix.toEuclideanLin A) e)).ofLp ⟨r, rfl⟩ = A r c
    rw [adjoint_partitionBlockU_apply]
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single c]
    · simp [e]
    · intro k _ hkc
      simp [e, hkc]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  have hnorm_pos : 0 < ‖T‖ := by
    have hcomp : ‖T e‖ ≤ ‖T‖ * ‖e‖ := T.le_opNorm e
    rw [he, mul_one] at hcomp
    have hcoord : |A r c| ≤ ‖T e‖ := by
      have hle := PiLp.norm_apply_le (T e) ⟨r, rfl⟩
      simpa [hTe, Real.norm_eq_abs] using hle
    exact lt_of_lt_of_le (abs_pos.mpr hrc) (hcoord.trans hcomp)
  exact sq_pos_of_pos hnorm_pos

end EuclideanPartition

section Witnesses

/-- Positive witness: partitioning `Fin 3` into two blocks (`0, 1 ↦ 0` and `2 ↦ 1`) yields an
orthogonal block family on `EuclideanSpace ℝ (Fin 3)` and blockwise smoothness for the quadratic
potential `x ↦ (1 / 2) * ‖x‖ ^ 2`. -/
theorem exists_nontrivial_partitionBlock_witness :
    ∃ (blockOf : Fin 3 → Fin 2),
      Function.Surjective blockOf ∧
      IsOrthogonalBlockFamily (partitionBlockU blockOf) ∧
      HasBlockLipschitzGrad (partitionBlockU blockOf) (fun _ ↦ (1 : ℝ))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id := by
  let blockOf : Fin 3 → Fin 2 := fun r ↦ if r.val < 2 then 0 else 1
  have hsurj : Function.Surjective blockOf := fun i ↦ by
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  have hU := isOrthogonalBlockFamily_partition blockOf
  have hsmooth : TauCeti.HasLipschitzGrad (1 : ℝ)
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id := by
    simpa [div_eq_inv_mul] using
      (TauCeti.hasLipschitzGrad_half_norm_sq : TauCeti.HasLipschitzGrad (1 : ℝ)
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2 / 2) id)
  exact ⟨blockOf, hsurj, hU, HasBlockLipschitzGrad.of_hasLipschitzGrad hU hsmooth⟩

/-- Negative witness: duplicating the identity map twice as a `Fin 2` family violates
`IsOrthogonalBlockFamily` on any nontrivial Hilbert space (`∑ i, id ∘ id = 2 • id ≠ id`). -/
theorem exists_nonorthogonal_not_isOrthogonalBlockFamily
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ¬ IsOrthogonalBlockFamily (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ E) := by
  intro hU
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hsum := DFunLike.congr_fun hU.2 v
  simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    Fin.sum_univ_two] at hsum
  exact hv (by
    have h2 : (2 : ℝ) • v = v := by simpa [two_smul] using hsum
    have h1 : (1 : ℝ) • v = 0 := by
      have : (2 : ℝ) • v - (1 : ℝ) • v = 0 := by rw [h2]; simp
      rwa [← sub_smul, show (2 : ℝ) - 1 = 1 by norm_num] at this
    simpa using h1)

end Witnesses

end Optimization
