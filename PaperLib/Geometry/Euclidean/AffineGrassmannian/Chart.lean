/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Geometry.Euclidean.AffineGrassmannian.Basic
public import PaperLib.Topology.MetricSpace.LowerBoxDimension

/-!
# Coordinate Graph Charts, Bi-Lipschitz Estimates, and Box Dimension for Affine Grassmannians

This module develops coordinate graph charts, sharp bi-Lipschitz estimates, and exact box-counting
dimensions on `TauCeti.finiteGrassmannian.WithGap ℝ 1 d` and
`EuclideanGeometry.AffineGrassmannian d 1`.

## Main definitions

* `EuclideanGeometry.coordHeadVec`, `EuclideanGeometry.coordTailIdx`,
  `EuclideanGeometry.coordTailEmb`, `EuclideanGeometry.coordTailProj`: orthogonal splitting
  `ℝ^d = ℝ e₀ ⊕ ι (ℝ^(d - 1))`.
* `EuclideanGeometry.graphUnitVec`, `EuclideanGeometry.graphDirSubmodule`,
  `EuclideanGeometry.graphLineDir`, `EuclideanGeometry.graphAffineLine`: coordinate graph charts
  into `TauCeti.finiteGrassmannian.WithGap ℝ 1 d` and `EuclideanGeometry.AffineGrassmannian d 1`.
* `EuclideanGeometry.centeredGraphChart`: transitive orthogonal-frame chart centered at any
  `L₀ : EuclideanGeometry.AffineGrassmannian d 1`.

## Main results

* `EuclideanGeometry.dist_graphLineDir_sq_eq`, `EuclideanGeometry.dist_graphLineDir_le`,
  `EuclideanGeometry.le_dist_graphLineDir`,
  `EuclideanGeometry.biLipschitzOnWith_graphLineDir_closedBall`,
  `EuclideanGeometry.biLipschitzOnWith_graphLineDir_of_le_one`,
  `EuclideanGeometry.biLipschitzOnWith_graphLineDir`,
  `EuclideanGeometry.biLipschitzOnWith_graphAffineLine_half`,
  `EuclideanGeometry.biLipschitzOnWith_graphAffineLine`: sharp bi-Lipschitz estimates for
  `graphLineDir` and `graphAffineLine`.
* `EuclideanGeometry.exists_linearIsometryEquiv_coordHeadVec`,
  `EuclideanGeometry.centeredGraphChart_zero`,
  `EuclideanGeometry.biLipschitzOnWith_centeredGraphChart`,
  `EuclideanGeometry.closedBall_subset_image_centeredGraphChart`: transitive orthogonal frames and
  bi-Lipschitz local chart neighborhoods around arbitrary `L₀`.
* `EuclideanGeometry.coveringNumber_closedBall_euclideanSpace_le`,
  `EuclideanGeometry.exists_isSeparated_closedBall_euclideanSpace`,
  `EuclideanGeometry.hasBoxScaling_closedBall_euclideanSpace`,
  `EuclideanGeometry.upperBoxDim_closedBall_euclideanSpace`,
  `EuclideanGeometry.lowerBoxDim_closedBall_euclideanSpace`: Euclidean closed-ball covering,
  separated-packing, and exact box-dimension bounds.
* `EuclideanGeometry.hasBoxScaling_univ_withGap_one`,
  `EuclideanGeometry.upperBoxDim_univ_withGap_one`,
  `EuclideanGeometry.lowerBoxDim_univ_withGap_one`: exact box dimensions `d - 1` on
  `TauCeti.finiteGrassmannian.WithGap ℝ 1 d`.

## References

* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*,
  Cambridge University Press, 1995. DOI: `10.1017/cbo9780511623813`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012.
  DOI: `10.1007/978-1-4419-9982-5`.
* H. Federer, *Curvature Measures*, Trans. Amer. Math. Soc. 93 (1959), 418–491.
  DOI: `10.1090/s0002-9947-1959-0110078-1`.
* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008.
  DOI: `10.1007/978-3-540-78859-1`.
* Jonathan M. Fraser, *On variants of the Furstenberg set problem*, arXiv:2409.03678 (2024)
  (source licensed under CC BY 4.0).

## Tags

affine Grassmannian, Grassmannian, coordinate chart, bi-Lipschitz, box dimension, covering number
-/

public section

open Bornology Module Set
open scoped InnerProductSpace NNReal ENNReal

namespace EuclideanGeometry

open AffineGrassmannian

noncomputable section

/-! ### 1. Coordinate graph parameterization -/

section CoordinateChart

/-- The zeroth standard basis vector `e₀ : EuclideanSpace ℝ (Fin d)` when `1 ≤ d`. -/
@[expose] def coordHeadVec (d : ℕ) (hd : 1 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ 1

/-- Definitional unfolding of `coordHeadVec`. -/
theorem coordHeadVec_def (d : ℕ) (hd : 1 ≤ d) :
    coordHeadVec d hd = EuclideanSpace.single ⟨0, hd⟩ 1 := rfl

/-- The norm of `coordHeadVec d hd` is `1`. -/
@[simp] theorem norm_coordHeadVec (d : ℕ) (hd : 1 ≤ d) : ‖coordHeadVec d hd‖ = 1 := by
  simp [coordHeadVec]

/-- The inner product of `x` with `coordHeadVec d hd` equals its zeroth coordinate `x ⟨0, hd⟩`. -/
@[simp] theorem inner_coordHeadVec_right (d : ℕ) (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) : ⟪x, coordHeadVec d hd⟫_ℝ = x ⟨0, hd⟩ := by
  simp [coordHeadVec, EuclideanSpace.inner_single_right]

/-- Index embedding `i ↦ i + 1` from `Fin (d - 1)` into `Fin d` when `1 ≤ d`. -/
@[expose] def coordTailIdx (d : ℕ) (hd : 1 ≤ d) : Fin (d - 1) ↪ Fin d :=
  ⟨fun i ↦ ⟨i.val + 1, by omega⟩, fun i j h ↦
    Fin.ext (by have hv : i.val + 1 = j.val + 1 := congrArg Fin.val h; omega)⟩

/-- Definitional unfolding of `coordTailIdx`. -/
theorem coordTailIdx_def (d : ℕ) (hd : 1 ≤ d) :
    coordTailIdx d hd = ⟨fun i ↦ ⟨i.val + 1, by omega⟩, fun i j h ↦
      Fin.ext (by have hv : i.val + 1 = j.val + 1 := congrArg Fin.val h; omega)⟩ := rfl

private lemma sum_fin_eq_zero_add_tail {d : ℕ} (hd : 1 ≤ d) (f : Fin d → ℝ) :
    ∑ j : Fin d, f j = f ⟨0, hd⟩ + ∑ i : Fin (d - 1), f ⟨i.val + 1, by omega⟩ := by
  rw [← (finCongr (Nat.sub_add_cancel hd)).sum_comp, Fin.sum_univ_succ]; rfl

/-- Isometric embedding of `EuclideanSpace ℝ (Fin (d - 1))` onto trailing `d - 1` coords. -/
@[expose] def coordTailEmb (d : ℕ) (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin (d - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ (coordTailIdx d hd)

/-- Definitional unfolding of `coordTailEmb`. -/
theorem coordTailEmb_def (d : ℕ) (hd : 1 ≤ d) :
    coordTailEmb d hd = LinearIsometry.piLpExtendByZero 2 ℝ ℝ (coordTailIdx d hd) := rfl

/-- The zeroth coordinate of `coordTailEmb d hd v` vanishes. -/
@[simp] theorem coordTailEmb_apply_zero (d : ℕ) (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin (d - 1))) : coordTailEmb d hd v ⟨0, hd⟩ = 0 :=
  LinearIsometry.piLpExtendByZero_apply_eq_zero
    (fun ⟨_, hi⟩ ↦ by have h0 := congrArg Fin.val hi; simp [coordTailIdx] at h0) v

/-- Evaluating `coordTailEmb d hd v` at shifted index `i + 1` recovers `v i`. -/
@[simp] theorem coordTailEmb_apply_succ (d : ℕ) (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin (d - 1))) (i : Fin (d - 1)) :
    coordTailEmb d hd v ⟨i.val + 1, by omega⟩ = v i :=
  LinearIsometry.piLpExtendByZero_apply_apply (coordTailIdx d hd) v i

/-- `coordHeadVec d hd` is orthogonal to the range of `coordTailEmb d hd`. -/
@[simp] theorem inner_coordHeadVec_coordTailEmb (d : ℕ) (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin (d - 1))) : ⟪coordHeadVec d hd, coordTailEmb d hd v⟫_ℝ = 0 := by
  rw [coordHeadVec, EuclideanSpace.inner_single_left]; simp

/-- `coordTailEmb d hd` preserves the real inner product. -/
theorem inner_coordTailEmb (d : ℕ) (hd : 1 ≤ d) (v₁ v₂ : EuclideanSpace ℝ (Fin (d - 1))) :
    ⟪coordTailEmb d hd v₁, coordTailEmb d hd v₂⟫_ℝ = ⟪v₁, v₂⟫_ℝ :=
  (coordTailEmb d hd).inner_map_map v₁ v₂

/-- Orthogonal projection from `EuclideanSpace ℝ (Fin d)` onto the trailing `d - 1` coords. -/
@[expose] def coordTailProj (d : ℕ) (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin (d - 1) ↦ x ⟨i.val + 1, by omega⟩
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }
    1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, sum_fin_eq_zero_add_tail hd]
      exact le_add_of_nonneg_left (sq_nonneg _)

/-- Definitional unfolding of `coordTailProj`. -/
theorem coordTailProj_def (d : ℕ) (hd : 1 ≤ d) :
    coordTailProj d hd =
      LinearMap.mkContinuous
        { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin (d - 1) ↦ x ⟨i.val + 1, by omega⟩
          map_add' := fun _ _ ↦ by ext _; rfl
          map_smul' := fun _ _ ↦ by ext _; rfl }
        1 fun x ↦ by
          rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
            EuclideanSpace.real_norm_sq_eq, sum_fin_eq_zero_add_tail hd]
          exact le_add_of_nonneg_left (sq_nonneg _) := rfl

/-- Evaluation of `coordTailProj d hd` at coordinate `i`. -/
@[simp] theorem coordTailProj_apply (d : ℕ) (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin (d - 1)) : coordTailProj d hd x i = x ⟨i.val + 1, by omega⟩ := rfl

/-- `coordTailProj d hd` is a left inverse to `coordTailEmb d hd`. -/
@[simp] theorem coordTailProj_coordTailEmb (d : ℕ) (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin (d - 1))) : coordTailProj d hd (coordTailEmb d hd v) = v := by
  ext i; simp

/-- `coordTailProj d hd` annihilates `coordHeadVec d hd`. -/
@[simp] theorem coordTailProj_coordHeadVec (d : ℕ) (hd : 1 ≤ d) :
    coordTailProj d hd (coordHeadVec d hd) = 0 := by
  ext i; have hne : (⟨i.val + 1, by omega⟩ : Fin d) ≠ ⟨0, hd⟩ := by simp [Fin.ext_iff]
  simp [coordHeadVec, hne]

/-- Orthogonal coordinate decomposition `x = x₀ e₀ + ι (coordTailProj x)` in `ℝ^d`. -/
theorem eq_coordHeadVec_add_coordTailEmb (d : ℕ) (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    x = x ⟨0, hd⟩ • coordHeadVec d hd + coordTailEmb d hd (coordTailProj d hd x) := by
  ext j; rcases Nat.eq_zero_or_pos j.val with hj | hj
  · have h0 : j = ⟨0, hd⟩ := Fin.ext hj; subst h0; simp [coordHeadVec]
  · let i : Fin (d - 1) := ⟨j.val - 1, by omega⟩
    have hij : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hne : (⟨i.val + 1, by omega⟩ : Fin d) ≠ ⟨0, hd⟩ := by simp [Fin.ext_iff]
    rw [hij]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coordHeadVec,
      PiLp.single_apply, hne, ↓reduceIte, mul_zero, zero_add, coordTailEmb_apply_succ,
      coordTailProj_apply]

/-- Pythagorean norm-squared identity for `coordTailProj d hd`. -/
theorem norm_sq_eq_head_sq_add_tail_sq (d : ℕ) (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = x ⟨0, hd⟩ ^ 2 + ‖coordTailProj d hd x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    sum_fin_eq_zero_add_tail hd]; rfl

/-- Unit direction vector `(e₀ + ι v) / √(1 + ‖v‖²)` of the graph line with slope `v`. -/
@[expose] def graphUnitVec (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin (d - 1))) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • (coordHeadVec d hd + coordTailEmb d hd v)

/-- Definitional unfolding of `graphUnitVec`. -/
theorem graphUnitVec_def (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin (d - 1))) :
    graphUnitVec d hd v =
      (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • (coordHeadVec d hd + coordTailEmb d hd v) := rfl

/-- `graphUnitVec d hd v` has norm `1`. -/
@[simp] theorem norm_graphUnitVec (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖graphUnitVec d hd v‖ = 1 := by
  have hsq : ‖coordHeadVec d hd + coordTailEmb d hd v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        (inner_coordHeadVec_coordTailEmb d hd v),
      ← sq, ← sq, norm_coordHeadVec, (coordTailEmb d hd).norm_map, one_pow]
  have hnorm : ‖coordHeadVec d hd + coordTailEmb d hd v‖ = Real.sqrt (1 + ‖v‖ ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hpos : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [graphUnitVec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hnorm,
    inv_mul_cancel₀ hpos.ne']

/-- Inner product formula for two graph unit vectors. -/
theorem inner_graphUnitVec (d : ℕ) (hd : 1 ≤ d) (v₁ v₂ : EuclideanSpace ℝ (Fin (d - 1))) :
    ⟪graphUnitVec d hd v₁, graphUnitVec d hd v₂⟫_ℝ =
      (1 + ⟪v₁, v₂⟫_ℝ) / Real.sqrt ((1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2)) := by
  have h0 : ⟪coordTailEmb d hd v₁, coordHeadVec d hd⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_coordHeadVec_coordTailEmb]
  have hinner : ⟪coordHeadVec d hd + coordTailEmb d hd v₁,
      coordHeadVec d hd + coordTailEmb d hd v₂⟫_ℝ = 1 + ⟪v₁, v₂⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      norm_coordHeadVec, one_pow, inner_coordHeadVec_coordTailEmb, h0, inner_coordTailEmb]; ring
  rw [graphUnitVec, graphUnitVec, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, hinner, Real.sqrt_mul (by positivity), div_eq_inv_mul, mul_inv]; ring

/-- The 1-dimensional subspace spanned by `graphUnitVec d hd v`. -/
@[expose] def graphDirSubmodule (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin (d - 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {graphUnitVec d hd v}

/-- Definitional unfolding of `graphDirSubmodule`. -/
theorem graphDirSubmodule_def (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin (d - 1))) :
    graphDirSubmodule d hd v = Submodule.span ℝ {graphUnitVec d hd v} := rfl

/-- `graphDirSubmodule d hd v` has dimension `1`. -/
@[simp] theorem finrank_graphDirSubmodule (d : ℕ) (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin (d - 1))) : Module.finrank ℝ (graphDirSubmodule d hd v) = 1 :=
  finrank_span_singleton fun h0 ↦ by have hn := congrArg norm h0; simp at hn

/-- Coordinate graph chart into `TauCeti.finiteGrassmannian.WithGap ℝ 1 d`. -/
@[expose] def graphLineDir (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin (d - 1))) :
    TauCeti.finiteGrassmannian.WithGap ℝ 1 d :=
  toDirectionGrassmannian (graphDirSubmodule d hd v) (finrank_graphDirSubmodule d hd v)

/-- Definitional unfolding of `graphLineDir`. -/
theorem graphLineDir_def (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin (d - 1))) :
    graphLineDir d hd v =
      toDirectionGrassmannian (graphDirSubmodule d hd v) (finrank_graphDirSubmodule d hd v) := rfl

/-- Coordinate graph chart into `AffineGrassmannian d 1`. -/
@[expose] def graphAffineLine (d : ℕ) (hd : 1 ≤ d) (v w : EuclideanSpace ℝ (Fin (d - 1))) :
    AffineGrassmannian d 1 :=
  mkOfDirectionPoint (graphDirSubmodule d hd v) (finrank_graphDirSubmodule d hd v)
    (coordTailEmb d hd w)

/-- Definitional unfolding of `graphAffineLine`. -/
theorem graphAffineLine_def (d : ℕ) (hd : 1 ≤ d) (v w : EuclideanSpace ℝ (Fin (d - 1))) :
    graphAffineLine d hd v w =
      mkOfDirectionPoint (graphDirSubmodule d hd v) (finrank_graphDirSubmodule d hd v)
        (coordTailEmb d hd w) := rfl

/-- Direction subspace of `graphAffineLine d hd v w`. -/
@[simp] theorem direction_graphAffineLine (d : ℕ) (hd : 1 ≤ d)
    (v w : EuclideanSpace ℝ (Fin (d - 1))) :
    (graphAffineLine d hd v w).direction = graphDirSubmodule d hd v :=
  direction_mkOfDirectionPoint _ _ _

/-- Grassmannian direction of `graphAffineLine d hd v w`. -/
@[simp] theorem directionGrassmannian_graphAffineLine (d : ℕ) (hd : 1 ≤ d)
    (v w : EuclideanSpace ℝ (Fin (d - 1))) :
    (graphAffineLine d hd v w).directionGrassmannian = graphLineDir d hd v :=
  directionGrassmannian_mkOfDirectionPoint _ _ _

/-- Orthogonal basepoint of `graphAffineLine d hd v w`. -/
@[simp] theorem basePoint_graphAffineLine (d : ℕ) (hd : 1 ≤ d)
    (v w : EuclideanSpace ℝ (Fin (d - 1))) : (graphAffineLine d hd v w).basePoint =
      (graphDirSubmodule d hd v)ᗮ.starProjection (coordTailEmb d hd w) :=
  basePoint_mkOfDirectionPoint _ _ _

private lemma norm_sq_slope_of_unit {d : ℕ} (hd : 1 ≤ d) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    ‖(u ⟨0, hd⟩)⁻¹ • coordTailProj d hd u‖ ^ 2 = (1 - u ⟨0, hd⟩ ^ 2) / u ⟨0, hd⟩ ^ 2 := by
  have hpy := norm_sq_eq_head_sq_add_tail_sq d hd u
  rw [hu, one_pow] at hpy
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, div_eq_inv_mul]
  congr 1
  linarith

private lemma graphUnitVec_slope_mem_span {d : ℕ} (hd : 1 ≤ d) {u : EuclideanSpace ℝ (Fin d)}
    (hhead : u ⟨0, hd⟩ ≠ 0) :
    graphUnitVec d hd ((u ⟨0, hd⟩)⁻¹ • coordTailProj d hd u) ∈ Submodule.span ℝ {u} := by
  have hu_eq :
      (u ⟨0, hd⟩)⁻¹ • u =
        coordHeadVec d hd + coordTailEmb d hd ((u ⟨0, hd⟩)⁻¹ • coordTailProj d hd u) := by
    nth_rw 2 [eq_coordHeadVec_add_coordTailEmb d hd u]
    rw [smul_add, map_smul, smul_smul, inv_mul_cancel₀ hhead, one_smul]
  rw [graphUnitVec, ← hu_eq]
  exact Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u)))

end CoordinateChart

/-! ### 2. Sharp bi-Lipschitz estimates -/

section BiLipschitz

private lemma gram_identity {d : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2) - (1 + ⟪v₁, v₂⟫_ℝ) ^ 2 =
      ‖v₁ - v₂‖ ^ 2 + (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁, v₂⟫_ℝ ^ 2) := by rw [norm_sub_sq_real]; ring

private lemma gram_sub_identity {d : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁, v₂⟫_ℝ ^ 2 =
      ‖v₁ - v₂‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁ - v₂, v₂⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]; ring

/-- Exact squared gap distance between `graphLineDir d hd v₁` and `graphLineDir d hd v₂`. -/
theorem dist_graphLineDir_sq_eq (d : ℕ) (hd : 1 ≤ d) (v₁ v₂ : EuclideanSpace ℝ (Fin (d - 1))) :
    dist (graphLineDir d hd v₁) (graphLineDir d hd v₂) ^ 2 =
      (‖v₁ - v₂‖ ^ 2 + (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁, v₂⟫_ℝ ^ 2)) /
        ((1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2)) := by
  have h1 : dist (graphLineDir d hd v₁) (graphLineDir d hd v₂) =
      Real.sqrt (1 - ⟪graphUnitVec d hd v₁, graphUnitVec d hd v₂⟫_ℝ ^ 2) := by
    rw [graphLineDir, graphLineDir, dist_toDirectionGrassmannian, graphDirSubmodule,
      graphDirSubmodule, norm_starProjection_span_sub_eq_sqrt
        (norm_graphUnitVec d hd v₁) (norm_graphUnitVec d hd v₂)]
  have hD : (0 : ℝ) < (1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2) := by positivity
  have hcs : ⟪v₁, v₂⟫_ℝ ^ 2 ≤ ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v₁ v₂) 2
  have hnn : 0 ≤ 1 - ⟪graphUnitVec d hd v₁, graphUnitVec d hd v₂⟫_ℝ ^ 2 := by
    rw [inner_graphUnitVec, div_pow, Real.sq_sqrt hD.le, one_sub_div hD.ne', gram_identity]
    exact div_nonneg (add_nonneg (sq_nonneg _) (sub_nonneg.mpr hcs)) hD.le
  rw [h1, Real.sq_sqrt hnn, inner_graphUnitVec, div_pow, Real.sq_sqrt hD.le, one_sub_div hD.ne',
    gram_identity]

/-- `graphLineDir d hd` is `1`-Lipschitz everywhere on `EuclideanSpace ℝ (Fin (d - 1))`. -/
theorem dist_graphLineDir_le (d : ℕ) (hd : 1 ≤ d) (v₁ v₂ : EuclideanSpace ℝ (Fin (d - 1))) :
    dist (graphLineDir d hd v₁) (graphLineDir d hd v₂) ≤ dist v₁ v₂ := by
  have hD : (0 : ℝ) < (1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2) := by positivity
  have h1 : (0 : ℝ) < 1 + ‖v₁‖ ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + ‖v₂‖ ^ 2 := by positivity
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_graphLineDir_sq_eq, gram_sub_identity, dist_eq_norm]
  have hnum : ‖v₁ - v₂‖ ^ 2 + (‖v₁ - v₂‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁ - v₂, v₂⟫_ℝ ^ 2) ≤
      ‖v₁ - v₂‖ ^ 2 * (1 + ‖v₂‖ ^ 2) := by linarith [sq_nonneg ⟪v₁ - v₂, v₂⟫_ℝ]
  calc (‖v₁ - v₂‖ ^ 2 + (‖v₁ - v₂‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁ - v₂, v₂⟫_ℝ ^ 2)) /
        ((1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2))
    _ ≤ (‖v₁ - v₂‖ ^ 2 * (1 + ‖v₂‖ ^ 2)) / ((1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2)) :=
        div_le_div_of_nonneg_right hnum hD.le
    _ = ‖v₁ - v₂‖ ^ 2 / (1 + ‖v₁‖ ^ 2) := by field_simp [h1.ne', h2.ne']
    _ ≤ ‖v₁ - v₂‖ ^ 2 := div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖v₁‖])

/-- Sharp pointwise antilipschitz lower bound for `graphLineDir d hd`. -/
theorem le_dist_graphLineDir (d : ℕ) (hd : 1 ≤ d) (v₁ v₂ : EuclideanSpace ℝ (Fin (d - 1))) :
    (1 / Real.sqrt ((1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2))) * dist v₁ v₂ ≤
      dist (graphLineDir d hd v₁) (graphLineDir d hd v₂) := by
  have hD : (0 : ℝ) < (1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2) := by positivity
  have hcs : 0 ≤ ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁, v₂⟫_ℝ ^ 2 := by
    rw [sub_nonneg, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v₁ v₂) 2
  refine (sq_le_sq₀ (by positivity) dist_nonneg).mp ?_
  rw [dist_graphLineDir_sq_eq, mul_pow, div_pow, one_pow, Real.sq_sqrt hD.le, one_div,
    inv_mul_eq_div, dist_eq_norm]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hcs) hD.le

/-- `graphLineDir d hd` is `(1 + r², 1)`-bi-Lipschitz on `Metric.closedBall 0 r`. -/
theorem biLipschitzOnWith_graphLineDir_closedBall (d : ℕ) (hd : 1 ≤ d) (r : ℝ) :
    BiLipschitzOnWith (1 + Real.toNNReal (r ^ 2)) 1 (graphLineDir d hd)
      (Metric.closedBall 0 r) := by
  refine biLipschitzOnWith_iff_dist.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hv₁ hv₂
  have hr : 0 ≤ r := (norm_nonneg v₁).trans hv₁
  have h1 : 1 + ‖v₁‖ ^ 2 ≤ 1 + r ^ 2 := by nlinarith [norm_nonneg v₁]
  have h2 : 1 + ‖v₂‖ ^ 2 ≤ 1 + r ^ 2 := by nlinarith [norm_nonneg v₂]
  have hsqrt : Real.sqrt ((1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2)) ≤ 1 + r ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg r]⟩
  have hD : 0 < Real.sqrt ((1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2)) := Real.sqrt_pos.mpr (by positivity)
  have hle : dist v₁ v₂ ≤ (1 + r ^ 2) * dist (graphLineDir d hd v₁) (graphLineDir d hd v₂) :=
    (by field_simp [hD.ne'] : dist v₁ v₂ = Real.sqrt ((1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2)) *
        ((1 / Real.sqrt ((1 + ‖v₁‖ ^ 2) * (1 + ‖v₂‖ ^ 2))) * dist v₁ v₂)) ▸
      mul_le_mul hsqrt (le_dist_graphLineDir d hd v₁ v₂) (by positivity) (by positivity)
  exact ⟨by push_cast; rwa [Real.coe_toNNReal _ (sq_nonneg r)],
    by push_cast; rw [one_mul]; exact dist_graphLineDir_le d hd v₁ v₂⟩

/-- `graphLineDir d hd` is `(2, 1)`-bi-Lipschitz on `Metric.closedBall 0 r` for all `r ≤ 1`. -/
theorem biLipschitzOnWith_graphLineDir_of_le_one (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : r ≤ 1) :
    BiLipschitzOnWith 2 1 (graphLineDir d hd) (Metric.closedBall 0 r) := by
  by_cases hr0 : 0 ≤ r
  · simpa [Real.toNNReal_one, one_add_one_eq_two] using
      (biLipschitzOnWith_graphLineDir_closedBall d hd 1).mono
        (Metric.closedBall_subset_closedBall hr)
  · rw [Metric.closedBall_eq_empty.mpr (not_le.mp hr0)]; exact biLipschitzOnWith_empty _ _ _

/-- `graphLineDir d hd` is `(2, 1)`-bi-Lipschitz on `Metric.closedBall 0 1`. -/
theorem biLipschitzOnWith_graphLineDir (d : ℕ) (hd : 1 ≤ d) :
    BiLipschitzOnWith 2 1 (graphLineDir d hd) (Metric.closedBall 0 1) :=
  biLipschitzOnWith_graphLineDir_of_le_one d hd le_rfl

/-- `graphAffineLine d hd` is `(2 * (1 + R₊), 2 + R₊)`-bi-Lipschitz on
`Metric.closedBall 0 (1 / 2) ×ˢ Metric.closedBall 0 R`. -/
theorem biLipschitzOnWith_graphAffineLine_half (d : ℕ) (hd : 1 ≤ d) (R : ℝ) :
    BiLipschitzOnWith (2 * (1 + Real.toNNReal R)) (2 + Real.toNNReal R)
      (fun p : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) ↦
        graphAffineLine d hd p.1 p.2)
      (Metric.closedBall 0 (1 / 2) ×ˢ Metric.closedBall 0 R) := by
  refine biLipschitzOnWith_iff_dist.mpr fun ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ ↦ ?_
  -- Step 1: Extract slope/offset norm bounds and direction bi-Lipschitz estimates.
  have hv₁ : ‖v₁‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp₁.1
  have hw₂ : ‖w₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp₂.2
  have hR_le : ‖w₂‖ ≤ (Real.toNNReal R : ℝ) := hw₂.trans (Real.le_coe_toNNReal R)
  have hdir_bi := (biLipschitzOnWith_iff_dist.mp
    (biLipschitzOnWith_graphLineDir_of_le_one d hd (by norm_num : (1 / 2 : ℝ) ≤ 1)))
    v₁ hp₁.1 v₂ hp₂.1
  have hP_eq : ‖(graphAffineLine d hd v₁ w₁).directionProj -
      (graphAffineLine d hd v₂ w₂).directionProj‖ =
      dist (graphLineDir d hd v₁) (graphLineDir d hd v₂) := by
    rw [graphLineDir, graphLineDir, dist_toDirectionGrassmannian, directionProj_def,
      directionProj_def, direction_graphAffineLine, direction_graphAffineLine]
  have hdist_eq : dist (graphAffineLine d hd v₁ w₁) (graphAffineLine d hd v₂ w₂) =
      dist (graphLineDir d hd v₁) (graphLineDir d hd v₂) +
        ‖(graphAffineLine d hd v₁ w₁).basePoint - (graphAffineLine d hd v₂ w₂).basePoint‖ := by
    rw [AffineGrassmannian.dist_eq, hP_eq]
  -- Step 2: Upper-bound the basepoint separation and the projection of `ι (w₁ - w₂)` onto `V(v₁)`.
  have hbase_le : ‖(graphAffineLine d hd v₁ w₁).basePoint -
      (graphAffineLine d hd v₂ w₂).basePoint‖ ≤
      dist w₁ w₂ + dist (graphLineDir d hd v₁) (graphLineDir d hd v₂) * (Real.toNNReal R : ℝ) := by
    have hnb := norm_basePoint_sub_le (L₁ := graphAffineLine d hd v₁ w₁)
      (L₂ := graphAffineLine d hd v₂ w₂)
      (point_mem_mkOfDirectionPoint _ _ _) (point_mem_mkOfDirectionPoint _ _ _)
    rw [← map_sub, (coordTailEmb d hd).norm_map, (coordTailEmb d hd).norm_map, hP_eq] at hnb
    rw [dist_eq_norm]; exact hnb.trans (by gcongr)
  have hP_proj : ‖(graphDirSubmodule d hd v₁).starProjection (coordTailEmb d hd (w₁ - w₂))‖ ≤
      (1 / 2 : ℝ) * dist w₁ w₂ := by
    have hpx : (graphDirSubmodule d hd v₁).starProjection (coordTailEmb d hd (w₁ - w₂)) =
        ⟪graphUnitVec d hd v₁, coordTailEmb d hd (w₁ - w₂)⟫_ℝ • graphUnitVec d hd v₁ := by
      simpa [graphDirSubmodule, norm_graphUnitVec] using
        Submodule.smul_starProjection_singleton ℝ (v := graphUnitVec d hd v₁)
          (coordTailEmb d hd (w₁ - w₂))
    have hinner : ⟪graphUnitVec d hd v₁, coordTailEmb d hd (w₁ - w₂)⟫_ℝ =
        (Real.sqrt (1 + ‖v₁‖ ^ 2))⁻¹ * ⟪v₁, w₁ - w₂⟫_ℝ := by
      rw [graphUnitVec, inner_smul_left, starRingEnd_apply, star_trivial, inner_add_left,
        inner_coordHeadVec_coordTailEmb, zero_add, inner_coordTailEmb]
    rw [hpx, norm_smul, norm_graphUnitVec, mul_one, Real.norm_eq_abs, hinner, abs_mul,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
    have hinv_le : (Real.sqrt (1 + ‖v₁‖ ^ 2))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖v₁‖]))
    calc (Real.sqrt (1 + ‖v₁‖ ^ 2))⁻¹ * |⟪v₁, w₁ - w₂⟫_ℝ|
      _ ≤ 1 * (‖v₁‖ * ‖w₁ - w₂‖) :=
          mul_le_mul hinv_le (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
      _ ≤ (1 / 2) * dist w₁ w₂ := by rw [one_mul, ← dist_eq_norm]; gcongr
  -- Step 3: Recover the offset bound from the orthogonal decomposition of `ι (w₁ - w₂)`.
  have hw_le : dist w₁ w₂ ≤ 2 * (1 + (Real.toNNReal R : ℝ)) *
      dist (graphAffineLine d hd v₁ w₁) (graphAffineLine d hd v₂ w₂) := by
    have hid : coordTailEmb d hd (w₁ - w₂) =
        ((graphAffineLine d hd v₁ w₁).basePoint - (graphAffineLine d hd v₂ w₂).basePoint) +
          (graphDirSubmodule d hd v₁).starProjection (coordTailEmb d hd (w₁ - w₂)) +
          ((graphAffineLine d hd v₁ w₁).directionProj -
            (graphAffineLine d hd v₂ w₂).directionProj) (coordTailEmb d hd w₂) := by
      rw [basePoint_graphAffineLine, basePoint_graphAffineLine, directionProj_def,
        directionProj_def, direction_graphAffineLine, direction_graphAffineLine,
        Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
        sub_apply, map_sub, map_sub]; abel
    have hnorm_w : dist w₁ w₂ ≤
        ‖(graphAffineLine d hd v₁ w₁).basePoint - (graphAffineLine d hd v₂ w₂).basePoint‖ +
          (1 / 2 : ℝ) * dist w₁ w₂ +
          dist (graphLineDir d hd v₁) (graphLineDir d hd v₂) * (Real.toNNReal R : ℝ) := by
      nth_rw 1 [show dist w₁ w₂ = ‖coordTailEmb d hd (w₁ - w₂)‖ by
        rw [dist_eq_norm, (coordTailEmb d hd).norm_map], hid]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by gcongr)) ?_)
      rw [← hP_eq]; refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [(coordTailEmb d hd).norm_map]; exact mul_le_mul_of_nonneg_left hR_le (norm_nonneg _)
    rw [hdist_eq]; nlinarith [NNReal.coe_nonneg (Real.toNNReal R), dist_nonneg
      (x := graphLineDir d hd v₁) (y := graphLineDir d hd v₂), norm_nonneg
      ((graphAffineLine d hd v₁ w₁).basePoint - (graphAffineLine d hd v₂ w₂).basePoint)]
  -- Step 4: Combine both coordinates into the product max-metric bi-Lipschitz bounds.
  refine ⟨?_, ?_⟩
  · push_cast; rw [Prod.dist_eq, max_le_iff]; refine ⟨?_, hw_le⟩
    rw [hdist_eq]
    have hv_le : dist v₁ v₂ ≤ 2 * dist (graphLineDir d hd v₁) (graphLineDir d hd v₂) := by
      simpa using hdir_bi.1
    nlinarith [NNReal.coe_nonneg (Real.toNNReal R), dist_nonneg
      (x := graphLineDir d hd v₁) (y := graphLineDir d hd v₂), norm_nonneg
      ((graphAffineLine d hd v₁ w₁).basePoint - (graphAffineLine d hd v₂ w₂).basePoint)]
  · push_cast; rw [hdist_eq, Prod.dist_eq]
    have h1 := le_max_left (dist v₁ v₂) (dist w₁ w₂)
    have h2 := le_max_right (dist v₁ v₂) (dist w₁ w₂)
    have hP1 : dist (graphLineDir d hd v₁) (graphLineDir d hd v₂) ≤ dist v₁ v₂ := by
      simpa using hdir_bi.2
    nlinarith [NNReal.coe_nonneg (Real.toNNReal R)]

/-- `graphAffineLine d hd` is `(2 * (1 + R₊), 2 + R₊)`-bi-Lipschitz on
`Metric.closedBall 0 (1 / 4) ×ˢ Metric.closedBall 0 R`. -/
theorem biLipschitzOnWith_graphAffineLine (d : ℕ) (hd : 1 ≤ d) (R : ℝ) :
    BiLipschitzOnWith (2 * (1 + Real.toNNReal R)) (2 + Real.toNNReal R)
      (fun p : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) ↦
        graphAffineLine d hd p.1 p.2) (Metric.closedBall 0 (1 / 4) ×ˢ Metric.closedBall 0 R) :=
  (biLipschitzOnWith_graphAffineLine_half d hd R).mono
    (Set.prod_mono (Metric.closedBall_subset_closedBall (by norm_num)) Subset.rfl)

end BiLipschitz

/-! ### 3. Transitive orthogonal frames and centered local charts -/

section CenteredChart

/-- For every unit vector `u : EuclideanSpace ℝ (Fin d)`, a linear isometry maps `e₀` to `u`. -/
theorem exists_linearIsometryEquiv_coordHeadVec (d : ℕ) (hd : 1 ≤ d) (u : EuclideanSpace ℝ (Fin d))
    (hu : ‖u‖ = 1) : ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U (coordHeadVec d hd) = u :=
  ⟨Submodule.reflection (ℝ ∙ (coordHeadVec d hd - u))ᗮ,
    Submodule.reflection_sub (by rw [norm_coordHeadVec, hu])⟩

/-- Local chart around `L₀ : AffineGrassmannian d 1` transported along `U` and translated by
`L₀.basePoint`. -/
@[expose] def centeredGraphChart (d : ℕ) (hd : 1 ≤ d) (L₀ : AffineGrassmannian d 1)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v w : EuclideanSpace ℝ (Fin (d - 1))) : AffineGrassmannian d 1 :=
  ((graphAffineLine d hd v w).mapLinearIsometryEquiv U).translate L₀.basePoint

/-- Definitional unfolding of `centeredGraphChart`. -/
theorem centeredGraphChart_def (d : ℕ) (hd : 1 ≤ d) (L₀ : AffineGrassmannian d 1)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v w : EuclideanSpace ℝ (Fin (d - 1))) :
    centeredGraphChart d hd L₀ U v w =
      ((graphAffineLine d hd v w).mapLinearIsometryEquiv U).translate L₀.basePoint := rfl

/-- Whenever `U (coordHeadVec d hd) ∈ L₀.direction`, `centeredGraphChart d hd L₀ U 0 0 = L₀`. -/
@[simp] theorem centeredGraphChart_zero (d : ℕ) (hd : 1 ≤ d) (L₀ : AffineGrassmannian d 1)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hU : U (coordHeadVec d hd) ∈ L₀.direction) : centeredGraphChart d hd L₀ U 0 0 = L₀ := by
  have hdir0 : (graphDirSubmodule d hd 0).map U.toLinearMap = L₀.direction := by
    have h0 : graphUnitVec d hd 0 = coordHeadVec d hd := by simp [graphUnitVec]
    have hle : (graphDirSubmodule d hd 0).map U.toLinearMap ≤ L₀.direction := by
      rw [graphDirSubmodule, h0, Submodule.map_span, Set.image_singleton, Submodule.span_le]
      exact Set.singleton_subset_iff.mpr hU
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [U.toLinearEquiv.finrank_map_eq _, finrank_graphDirSubmodule, L₀.finrank_direction_eq]
  refine ext_standardForm (by rw [centeredGraphChart, direction_translate,
    direction_mapLinearIsometryEquiv, direction_graphAffineLine, hdir0]) ?_
  rw [centeredGraphChart, basePoint_translate, direction_mapLinearIsometryEquiv,
    direction_graphAffineLine, hdir0, basePoint_mapLinearIsometryEquiv, basePoint_graphAffineLine,
    map_zero, map_zero, map_zero, zero_add]
  exact Submodule.starProjection_eq_self_iff.mpr L₀.basePoint_mem_orthogonal

/-- Quantitative bi-Lipschitz estimate for `centeredGraphChart d hd L₀ U` on
`Metric.closedBall 0 (1 / 2) ×ˢ Metric.closedBall 0 R`. -/
theorem biLipschitzOnWith_centeredGraphChart (d : ℕ) (hd : 1 ≤ d) (L₀ : AffineGrassmannian d 1)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    BiLipschitzOnWith ((2 * (1 + Real.toNNReal R)) * (1 + ‖L₀.basePoint‖₊))
        ((1 + ‖L₀.basePoint‖₊) * (2 + Real.toNNReal R)) (fun p ↦
          centeredGraphChart d hd L₀ U p.1 p.2)
        (Metric.closedBall 0 (1 / 2) ×ˢ Metric.closedBall 0 R) := by
  have h3 := (biLipschitzWith_translate (d := d) (k := 1) L₀.basePoint).comp
    (isometry_mapLinearIsometryEquiv (d := d) (k := 1) U).biLipschitzWith
  simpa only [mul_one, one_mul, Function.comp_def, centeredGraphChart] using
    h3.biLipschitzOnWith.comp (biLipschitzOnWith_graphAffineLine_half d hd R) (Set.mapsTo_univ _ _)

/-- Covering inclusion: if `U (coordHeadVec d hd) ∈ L₀.direction` and `0 ≤ r ≤ 1 / 4`, then
`Metric.closedBall L₀ r` lies in the `centeredGraphChart`-image of
`Metric.closedBall 0 (2 * r) ×ˢ Metric.closedBall 0 (3 * r)`. -/
theorem closedBall_subset_image_centeredGraphChart (d : ℕ) (hd : 1 ≤ d)
    (L₀ : AffineGrassmannian d 1)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hU : U (coordHeadVec d hd) ∈ L₀.direction) {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4) :
    Metric.closedBall L₀ r ⊆
      (fun p : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) ↦
        centeredGraphChart d hd L₀ U p.1 p.2) ''
        (Metric.closedBall 0 (2 * r) ×ˢ Metric.closedBall 0 (3 * r)) := by
  intro L hL; rw [Metric.mem_closedBall] at hL
  -- Step 1: Pull `L` back along `U.symm` and find a unit direction `u'` with `|u'₀| ≥ 3 / 4`.
  have hLbase_le : ‖L.basePoint - L₀.basePoint‖ ≤ r :=
    le_trans (le_add_of_nonneg_left (norm_nonneg _)) hL
  let L' := mapLinearIsometryEquiv U.symm L
  have hL₀_dir : L₀.direction = Submodule.span ℝ {U (coordHeadVec d hd)} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hU))
      (by rw [finrank_span_singleton fun h0 ↦ by have hn := congrArg norm h0; simp at hn,
        L₀.finrank_direction_eq])).symm
  have hL₀'_dir : (mapLinearIsometryEquiv U.symm L₀).direction =
      Submodule.span ℝ {coordHeadVec d hd} := by
    rw [direction_mapLinearIsometryEquiv, hL₀_dir, Submodule.map_span, Set.image_singleton]; simp
  have hP' : ‖L'.directionProj - (Submodule.span ℝ {coordHeadVec d hd}).starProjection‖ ≤ r := by
    rw [show L'.directionProj - (Submodule.span ℝ {coordHeadVec d hd}).starProjection =
      (mapLinearIsometryEquiv U.symm L).directionProj -
        (mapLinearIsometryEquiv U.symm L₀).directionProj by
      rw [directionProj_def, directionProj_def, hL₀'_dir]]
    have hle := dist_directionGrassmannian_le (mapLinearIsometryEquiv U.symm L)
      (mapLinearIsometryEquiv U.symm L₀)
    rw [TauCeti.finiteGrassmannian.dist_withGap, TauCeti.finiteGrassmannian.gapDist_eq_norm_sub,
      starProjectionMap_ofWithGap_directionGrassmannian,
      starProjectionMap_ofWithGap_directionGrassmannian, dist_mapLinearIsometryEquiv] at hle
    exact hle.trans hL
  obtain ⟨u', hu'_norm, hu'_dir⟩ := exists_unitDir_of_affineLine L'
  have hu'_fin : Module.finrank ℝ (Submodule.span ℝ {u'}) = 1 :=
    finrank_span_singleton fun h0 ↦ by have hn := congrArg norm h0; simp [hu'_norm] at hn
  have hhead_fin : Module.finrank ℝ (Submodule.span ℝ {coordHeadVec d hd}) = 1 :=
    finrank_span_singleton fun h0 ↦ by have hn := congrArg norm h0; simp at hn
  have hP'_span : ‖(Submodule.span ℝ {u'}).starProjection -
      (Submodule.span ℝ {coordHeadVec d hd}).starProjection‖ ≤ r := by
    rw [← dist_toDirectionGrassmannian hu'_fin hhead_fin,
      show toDirectionGrassmannian (Submodule.span ℝ {u'}) hu'_fin =
        toDirectionGrassmannian L'.direction L'.finrank_direction_eq from
        (toDirectionGrassmannian_eq_iff _ _).mpr hu'_dir.symm,
      dist_toDirectionGrassmannian, ← directionProj_def]
    exact hP'
  have hsqrt : Real.sqrt (1 - ⟪u', coordHeadVec d hd⟫_ℝ ^ 2) ≤ r := by
    rwa [← norm_starProjection_span_sub_eq_sqrt hu'_norm (norm_coordHeadVec d hd)]
  have hhead_sq : 1 - r ^ 2 ≤ u' ⟨0, hd⟩ ^ 2 := by
    have hinner : ⟪u', coordHeadVec d hd⟫_ℝ = u' ⟨0, hd⟩ := by
      simp [coordHeadVec, EuclideanSpace.inner_single_right]
    have hsq := (Real.sqrt_le_iff.mp hsqrt).2; rw [hinner] at hsq; linarith
  have hhead_ge : (3 / 4 : ℝ) ≤ |u' ⟨0, hd⟩| := by
    have h1 : (9 / 16 : ℝ) ≤ u' ⟨0, hd⟩ ^ 2 := by nlinarith
    rw [← sq_abs] at h1; exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp (by nlinarith)
  have hhead_ne : u' ⟨0, hd⟩ ≠ 0 := fun h0 ↦ by simp [h0] at hhead_ge; norm_num at hhead_ge
  -- Step 2: Form the slope `v` with `‖v‖ ≤ 2 * r` matching `L'.direction`.
  let v : EuclideanSpace ℝ (Fin (d - 1)) := (u' ⟨0, hd⟩)⁻¹ • coordTailProj d hd u'
  have hv_norm : ‖v‖ ≤ 2 * r := by
    have hv_sq := norm_sq_slope_of_unit hd hu'_norm
    have hden : (1 / 4 : ℝ) ≤ u' ⟨0, hd⟩ ^ 2 := by rw [← sq_abs]; nlinarith
    have hv_le_sq : ‖v‖ ^ 2 ≤ (2 * r) ^ 2 :=
      hv_sq ▸ (div_le_div₀ (sq_nonneg r) (by linarith) (by norm_num) hden).trans_eq (by ring)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hv_le_sq
  have hdir_v : L'.direction = graphDirSubmodule d hd v := by
    have hg_mem : graphUnitVec d hd v ∈ L'.direction := by
      rw [hu'_dir]; exact graphUnitVec_slope_mem_span hd hhead_ne
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg_mem)) ?_).symm
    change Module.finrank ℝ (graphDirSubmodule d hd v) = Module.finrank ℝ L'.direction
    rw [finrank_graphDirSubmodule, L'.finrank_direction_eq]
  -- Step 3: Shift `U.symm (L.basePoint - L₀.basePoint)` along `graphUnitVec d hd v` into `e₀ᗮ`.
  let y : EuclideanSpace ℝ (Fin d) := U.symm (L.basePoint - L₀.basePoint)
  let t : ℝ := -(y ⟨0, hd⟩) * Real.sqrt (1 + ‖v‖ ^ 2)
  let y' : EuclideanSpace ℝ (Fin d) := y + t • graphUnitVec d hd v
  have hy'_zero : y' ⟨0, hd⟩ = 0 := by
    have hg0 : graphUnitVec d hd v ⟨0, hd⟩ = (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ := by
      simp [graphUnitVec, coordHeadVec]
    have hsq_pos : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    simp [y', t, hg0]; field_simp [hsq_pos.ne']; ring
  let w : EuclideanSpace ℝ (Fin (d - 1)) := coordTailProj d hd y'
  have hw_emb : coordTailEmb d hd w = y' := by
    conv_rhs => rw [eq_coordHeadVec_add_coordTailEmb d hd y']; rw [hy'_zero, zero_smul, zero_add]
  have hw_norm : ‖w‖ ≤ 3 * r := by
    have hy_norm : ‖y‖ ≤ r := by dsimp [y]; rw [U.symm.norm_map]; exact hLbase_le
    have hy0_le : |y ⟨0, hd⟩| ≤ r := by
      have hsq := norm_sq_eq_head_sq_add_tail_sq d hd y
      have hy_sq : ‖y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy_norm 2
      have h1 : y ⟨0, hd⟩ ^ 2 ≤ r ^ 2 := by nlinarith [hsq, sq_nonneg ‖coordTailProj d hd y‖]
      exact (sq_le_sq₀ (abs_nonneg _) hr0).mp (by simpa [sq_abs] using h1)
    have hsqrt_le : Real.sqrt (1 + ‖v‖ ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
      have : ‖v‖ ≤ 1 := hv_norm.trans (by linarith)
      nlinarith [norm_nonneg v]
    have ht_le : |t| ≤ 2 * r := by
      rw [show |t| = |y ⟨0, hd⟩| * Real.sqrt (1 + ‖v‖ ^ 2) by
        dsimp [t]; rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]]
      exact (mul_le_mul hy0_le hsqrt_le (Real.sqrt_nonneg _) hr0).trans_eq (mul_comm _ _)
    calc ‖w‖ = ‖coordTailEmb d hd w‖ := ((coordTailEmb d hd).norm_map w).symm
      _ = ‖y + t • graphUnitVec d hd v‖ := by rw [hw_emb]
      _ ≤ ‖y‖ + ‖t • graphUnitVec d hd v‖ := norm_add_le _ _
      _ = ‖y‖ + |t| := by rw [norm_smul, norm_graphUnitVec, mul_one, Real.norm_eq_abs]
      _ ≤ 3 * r := by linarith
  -- Step 4: Verify that `centeredGraphChart d hd L₀ U v w = L` via shared direction and point.
  refine ⟨(v, w), ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hv_norm),
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hw_norm)⟩, ?_⟩
  have hdir_eq : (centeredGraphChart d hd L₀ U v w).direction = L.direction := by
    have hUdir : (graphDirSubmodule d hd v).map U.toLinearMap = L.direction := by
      rw [← hdir_v, direction_mapLinearIsometryEquiv, ← Submodule.map_comp]
      convert Submodule.map_id L.direction; ext z; simp
    rw [centeredGraphChart, direction_translate, direction_mapLinearIsometryEquiv,
      direction_graphAffineLine, hUdir]
  have hpt_mem : L₀.basePoint + U (coordTailEmb d hd w) ∈ centeredGraphChart d hd L₀ U v w := by
    rw [centeredGraphChart, mem_translate_iff, add_sub_cancel_left, mem_mapLinearIsometryEquiv_iff,
      U.symm_apply_apply]; exact point_mem_mkOfDirectionPoint _ _ _
  have hpt_mem_L : L₀.basePoint + U (coordTailEmb d hd w) ∈ L := by
    rw [show L₀.basePoint + U (coordTailEmb d hd w) = L.basePoint + t • U (graphUnitVec d hd v) by
      rw [hw_emb]; dsimp [y', y]; simp only [map_add, map_smul, U.apply_symm_apply]; abel,
      mem_iff_standardForm, add_sub_cancel_left]
    have hUg : U (graphUnitVec d hd v) ∈ L.direction := by
      have hmem : graphUnitVec d hd v ∈ L'.direction := by
        rw [hdir_v, graphDirSubmodule]; exact Submodule.subset_span (Set.mem_singleton _)
      rw [direction_mapLinearIsometryEquiv] at hmem; rcases hmem with ⟨z, hz, hzx⟩
      have hzx' := congrArg U hzx; change U (U.symm z) = U (graphUnitVec d hd v) at hzx'
      rw [U.apply_symm_apply] at hzx'; exact hzx' ▸ hz
    exact L.direction.smul_mem t hUg
  exact AffineGrassmannian.ext (AffineSubspace.ext_of_direction_eq hdir_eq ⟨_, hpt_mem, hpt_mem_L⟩)

end CenteredChart

/-! ### 4. Euclidean covering/packing and exact box dimension of `WithGap ℝ 1 d` -/

section BoxDimension

private lemma coveringNumber_finset_biUnion_le {X ι : Type*} [PseudoEMetricSpace X]
    (ε : ℝ≥0) (F : Finset ι) (S : ι → Set X) :
    Metric.coveringNumber ε (⋃ i ∈ F, S i) ≤ ∑ i ∈ F, Metric.coveringNumber ε (S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
      Metric.coveringNumber_empty, Finset.sum_empty, le_refl]
  | @insert a F ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      by_cases ha_top : Metric.coveringNumber ε (S a) = ⊤; · rw [ha_top, top_add]; exact le_top
      by_cases hF_top : Metric.coveringNumber ε (⋃ i ∈ F, S i) = ⊤
      · exact le_top.trans (le_add_of_le_right (hF_top ▸ ih))
      obtain ⟨D₁, hD₁S, _, hD₁_cov, hD₁_card⟩ := Metric.exists_set_encard_eq_coveringNumber ha_top
      obtain ⟨D₂, hD₂S, _, hD₂_cov, hD₂_card⟩ := Metric.exists_set_encard_eq_coveringNumber hF_top
      have hcov : Metric.IsCover ε (S a ∪ ⋃ i ∈ F, S i) (D₁ ∪ D₂) := by
        rw [Metric.isCover_iff_subset_iUnion_closedEBall] at hD₁_cov hD₂_cov ⊢
        rintro x (hx | hx)
        · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp (hD₁_cov hx)
          exact mem_iUnion₂.mpr ⟨d, Or.inl hd, hxd⟩
        · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp (hD₂_cov hx)
          exact mem_iUnion₂.mpr ⟨d, Or.inr hd, hxd⟩
      exact ((hcov.coveringNumber_le_encard (union_subset_union hD₁S hD₂S)).trans
        (encard_union_le D₁ D₂)).trans (by rw [hD₁_card, hD₂_card]; exact add_le_add le_rfl ih)

/-- Covering number upper bound on `Metric.closedBall x₀ R` in `ℝ^m` at scale `0 < r ≤ R`. -/
theorem coveringNumber_closedBall_euclideanSpace_le (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin m))
    {r R : ℝ≥0} (hr : 0 < r) (hrR : r ≤ R) :
    (Metric.coveringNumber r (Metric.closedBall x₀ R) : ℝ≥0∞) ≤
      ↑((2 * Real.toNNReal (Real.sqrt m) + 1) ^ m * (R / r) ^ (m : ℝ)) := by
  -- Step 1: Translate the ball to the origin and handle the degenerate `m = 0` case.
  have himg : Metric.closedBall x₀ (R : ℝ) = (· + x₀) '' Metric.closedBall 0 R := by
    ext y; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [himg, (Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm] :
    Isometry (fun y : EuclideanSpace ℝ (Fin m) ↦ y + x₀)).coveringNumber_image]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hed : Metric.ediam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) (R : ℝ)) ≤ r :=
      Metric.ediam_le fun a _ b _ ↦ by rw [Subsingleton.elim a b, edist_self]; exact zero_le
    exact (ENat.toENNReal_mono (Metric.coveringNumber_le_one_of_ediam_le hed)).trans_eq (by simp)
  · -- Step 2: Build an `(r / 2)`-external cover by an axis-aligned cubic mesh of step `2 r'`.
    have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    let r' : ℝ := (r : ℝ) / (2 * Real.sqrt m); have hr'_pos : 0 < r' := by positivity
    let n : ℕ := ⌊(R : ℝ) / r'⌋₊; let c : ℕ → ℝ := fun k ↦ -(R : ℝ) + (2 * (k : ℝ) + 1) * r'
    let g : (Fin m → ℕ) → EuclideanSpace ℝ (Fin m) := fun f ↦ WithLp.toLp 2 fun i ↦ c (f i)
    let F : Finset (Fin m → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (n + 1)
    let G : Finset (EuclideanSpace ℝ (Fin m)) := F.image g
    have hcov : Metric.IsCover (r / 2) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
        (G : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]; intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hy_coord : ∀ i : Fin m, y i ∈ Icc (-(R : ℝ)) R := fun i ↦ by
        have hsum : y i ^ 2 ≤ ∑ j : Fin m, y j ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
        rw [← EuclideanSpace.real_norm_sq_eq] at hsum
        exact abs_le.mp ((sq_le_sq₀ (abs_nonneg _) R.coe_nonneg).mp
          (by simpa [sq_abs] using hsum.trans (pow_le_pow_left₀ (norm_nonneg y) hy 2)))
      let f : Fin m → ℕ := fun i ↦ min ⌊(y i + R) / (2 * r')⌋₊ n
      have hfF : f ∈ F := Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))
      refine mem_iUnion₂.mpr ⟨g f, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hfF), ?_⟩
      have hcoord_dist : ∀ i : Fin m, dist (y i) (g f i) ^ 2 ≤ r' ^ 2 := fun i ↦ by
        have hnn : 0 ≤ (y i + R) / (2 * r') :=
          div_nonneg (by linarith [(hy_coord i).1]) (by positivity)
        have hdiff : |y i - c (f i)| ≤ r' := by
          rw [abs_le]; rcases le_total ⌊(y i + R) / (2 * r')⌋₊ n with hle | hge
          · have hf_eq : f i = ⌊(y i + R) / (2 * r')⌋₊ := min_eq_left hle
            have h1 := (le_div_iff₀ (by positivity : 0 < 2 * r')).mp (hf_eq ▸ Nat.floor_le hnn)
            have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * r')).mp
              (hf_eq ▸ Nat.lt_floor_add_one _)
            dsimp [c]; constructor <;> linarith
          · have hf_eq : f i = n := min_eq_right hge
            have hn_le : (n : ℝ) ≤ (⌊(y i + R) / (2 * r')⌋₊ : ℝ) := by exact_mod_cast hge
            have h1 := (le_div_iff₀ (by positivity : 0 < 2 * r')).mp
              (hn_le.trans (Nat.floor_le hnn))
            have h2 := (div_lt_iff₀ hr'_pos).mp (Nat.lt_floor_add_one ((R : ℝ) / r'))
            rw [hf_eq]; dsimp [c]; constructor <;> linarith [(hy_coord i).2]
        simpa [Real.dist_eq, g] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, NNReal.coe_div, NNReal.coe_ofNat]
      have hsum_le : ∑ i : Fin m, dist (y i) (g f i) ^ 2 ≤ ((r : ℝ) / 2) ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ hcoord_dist i).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r',
            div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; field_simp [hm_pos.ne'])
      exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (by positivity))
    -- Step 3: Convert the `(r / 2)`-external cover into the internal `r`-covering bound.
    have hcov_le : Metric.coveringNumber r (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R) ≤
        ((n + 1) ^ m : ℕ) := by
      have h2r : 2 * (r / 2) = r := mul_div_cancel₀ r two_ne_zero
      refine (h2r ▸ Metric.coveringNumber_two_mul_le_externalCoveringNumber (r / 2) _).trans ?_
      refine hcov.externalCoveringNumber_le_encard.trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard G]
      exact (Nat.cast_le.mpr Finset.card_image_le).trans_eq (by simp [F, Fintype.card_piFinset])
    have hbase_le : (n : ℝ) + 1 ≤
        (2 * (Real.toNNReal (Real.sqrt m) : ℝ) + 1) * ((R : ℝ) / r) := by
      have hn_le : (n : ℝ) ≤ (R : ℝ) / r' := Nat.floor_le (by positivity)
      have h1_le : (1 : ℝ) ≤ (R : ℝ) / r := (one_le_div (NNReal.coe_pos.mpr hr)).mpr hrR
      have hdiv_eq : (R : ℝ) / r' = 2 * Real.sqrt m * ((R : ℝ) / r) := by
        dsimp [r']; field_simp [(NNReal.coe_pos.mpr hr).ne', hm_pos.ne']
      rw [Real.coe_toNNReal _ hm_pos.le]; linarith
    have hbase_nn : ((n + 1 : ℕ) : ℝ≥0) ≤ (2 * Real.toNNReal (Real.sqrt m) + 1) * (R / r) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact hbase_le
    have hpow_le : (((n + 1) ^ m : ℕ) : ℝ≥0) ≤
        (2 * Real.toNNReal (Real.sqrt m) + 1) ^ m * (R / r) ^ (m : ℝ) := by
      have h1 := pow_le_pow_left₀ zero_le hbase_nn m
      push_cast at h1 ⊢; rwa [mul_pow, ← NNReal.rpow_natCast (R / r) m] at h1
    exact (ENat.toENNReal_mono hcov_le).trans
      (by rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast]; exact ENNReal.coe_le_coe.mpr hpow_le)

/-- Quantitative separated-packing lower bound on a Euclidean closed ball
`Metric.closedBall x₀ R` at scale `0 < r ≤ R`. -/
theorem exists_isSeparated_closedBall_euclideanSpace (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin m))
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin m)),
      (S : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.closedBall x₀ R ∧
      Metric.IsSeparated (Real.toNNReal r) (S : Set (EuclideanSpace ℝ (Fin m))) ∧
      (1 / (Real.sqrt (max (m : ℝ) 1)) ^ m) * (R / r) ^ m ≤ (S.card : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨{x₀}, by simp [hr.le.trans hrR], by simp [Metric.IsSeparated], by norm_num⟩
  · -- Step 1: Embed a `2r`-spaced grid inside the inscribed hypercube `[-R/√m, R/√m]^m`.
    have hR0 : 0 ≤ R := hr.le.trans hrR
    have hm_max : max (m : ℝ) 1 = m := max_eq_left (Nat.one_le_cast.mpr hm)
    have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    let s : ℝ := R / Real.sqrt m; let n : ℕ := ⌊R / (r * Real.sqrt m)⌋₊
    let c : ℕ → ℝ := fun k ↦ -s + 2 * r * (k : ℝ)
    let g : (Fin m → Fin (n + 1)) → EuclideanSpace ℝ (Fin m) :=
      fun f ↦ x₀ + WithLp.toLp 2 fun i ↦ c (f i).val
    have hg_inj : Function.Injective g := fun f₁ f₂ hEq ↦ funext fun i ↦ by
      have hi : c (f₁ i).val = c (f₂ i).val := by
        simpa [g] using congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x i - x₀ i) hEq
      have hmul : 2 * r * ((f₁ i).val : ℝ) = 2 * r * ((f₂ i).val : ℝ) := by
          dsimp [c] at hi; linarith
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ (mul_ne_zero two_ne_zero hr.ne') hmul)
    let S : Finset (EuclideanSpace ℝ (Fin m)) := Finset.univ.image g
    -- Step 2: Verify `S ⊆ closedBall x₀ R` and `r`-separation of distinct grid points.
    have hS_sub : (S : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.closedBall x₀ R := by
      intro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx; rcases hx with ⟨f, _, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hc_bd : ∀ k : ℕ, k ≤ n → |c k| ≤ s := fun k hk ↦ by
        have hk_le : (k : ℝ) ≤ R / (r * Real.sqrt m) :=
          (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
        have h2rk : 2 * r * (k : ℝ) ≤ 2 * s := (mul_le_mul_of_nonneg_left hk_le
          (by positivity)).trans_eq (by dsimp [s]; field_simp [hr.ne', hsm_pos.ne'])
        rw [abs_le]; dsimp [c]; constructor <;> linarith [show (0 : ℝ) ≤ 2 * r * k by positivity]
      have hsq : ‖WithLp.toLp 2 (fun i : Fin m ↦ c (f i).val)‖ ^ 2 ≤ R ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact (Finset.sum_le_sum fun i _ ↦ (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (hc_bd _ (Nat.le_of_lt_succ (f i).isLt)) 2)).trans_eq
          (by simp [s, div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; field_simp)
      exact (sq_le_sq₀ (norm_nonneg _) hR0).mp hsq
    have hS_sep : Metric.IsSeparated (Real.toNNReal r) (S : Set (EuclideanSpace ℝ (Fin m))) := by
      intro x₁ hx₁ x₂ hx₂ hne; rw [Finset.mem_coe, Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨f₁, _, rfl⟩; rcases hx₂ with ⟨f₂, _, rfl⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hne (congrArg g h))
      have hdiff : (1 : ℝ) ≤ |((f₁ i).val : ℝ) - ((f₂ i).val : ℝ)| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
        · have h1 : ((f₁ i).val : ℝ) + 1 ≤ ((f₂ i).val : ℝ) := by exact_mod_cast hlt
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have h1 : ((f₂ i).val : ℝ) + 1 ≤ ((f₁ i).val : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have h2r_le : 2 * r ≤ dist (g f₁) (g f₂) := by
        have hc_diff : 2 * r ≤ |c (f₁ i).val - c (f₂ i).val| := by
          rw [show c (f₁ i).val - c (f₂ i).val = 2 * r * (((f₁ i).val : ℝ) - ((f₂ i).val : ℝ)) by
            dsimp [c]; ring, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
          exact le_mul_of_one_le_right (by positivity) hdiff
        have hcoord : (2 * r) ^ 2 ≤ dist (g f₁) (g f₂) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq]
          have hgi : (2 * r) ^ 2 ≤ dist (g f₁ i) (g f₂ i) ^ 2 := by
            simpa [g, Real.dist_eq] using pow_le_pow_left₀ (by positivity) hc_diff 2
          exact hgi.trans (Finset.single_le_sum
            (fun j _ ↦ sq_nonneg (dist (g f₁ j) (g f₂ j))) (Finset.mem_univ i))
        exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hcoord
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal r hr.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (hr.trans_le (by linarith))).mpr (by linarith)
    -- Step 3: Bound `S.card = (n + 1)^m` from below by `m^(-m/2) (R / r)^m`.
    refine ⟨S, hS_sub, hS_sep, ?_⟩
    have hcard : S.card = (n + 1) ^ m := by
      dsimp [S]; rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hcard, hm_max, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hmul : (1 / Real.sqrt m) * (R / r) ≤ (n : ℝ) + 1 :=
      (by field_simp [hr.ne', hsm_pos.ne'] : (1 / Real.sqrt m) * (R / r) = R / (r * Real.sqrt m)) ▸
        (Nat.lt_floor_add_one _).le
    rw [← one_div_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmul m

/-- Closed balls in `EuclideanSpace ℝ (Fin m)` satisfy `(C, m)`-box scaling. -/
theorem hasBoxScaling_closedBall_euclideanSpace (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin m))
    {R : ℝ} (_hR : 0 ≤ R) : ∃ C : ℝ≥0, Metric.HasBoxScaling C m (Metric.closedBall x₀ R) := by
  let R₁ : ℝ≥0 := Real.toNNReal (max R 1)
  have hR₁_ge1 : (1 : ℝ≥0) ≤ R₁ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; exact le_max_right R 1
  let C : ℝ≥0 := (2 * Real.toNNReal (Real.sqrt m) + 1) ^ m * R₁ ^ (m : ℝ)
  have hsub : Metric.closedBall x₀ R ⊆ Metric.closedBall x₀ (R₁ : ℝ) :=
    Metric.closedBall_subset_closedBall
      (by rw [Real.coe_toNNReal _ (by positivity)]; exact le_max_left R 1)
  refine ⟨(2 : ℝ≥0) ^ (m : ℝ) * C, Metric.isBounded_closedBall, fun ε hε0 hε1 ↦ ?_⟩
  have hscale : (2 * Real.toNNReal (Real.sqrt m) + 1) ^ m * (R₁ / (ε / 2)) ^ (m : ℝ) =
      ((2 : ℝ≥0) ^ (m : ℝ) * C) * ε⁻¹ ^ (m : ℝ) := by
    dsimp [C]; rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, NNReal.mul_rpow, NNReal.mul_rpow]; ring
  exact (ENat.toENNReal_mono (Metric.coveringNumber_subset_le hsub)).trans
    ((coveringNumber_closedBall_euclideanSpace_le m x₀ (half_pos hε0)
      ((NNReal.half_le_self ε).trans (hε1.trans hR₁_ge1))).trans_eq
      (congrArg ENNReal.ofNNReal hscale))

/-- Exact upper box dimension `upperBoxDim (closedBall x₀ R) = m` for `0 < R`. -/
theorem upperBoxDim_closedBall_euclideanSpace (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin m))
    {R : ℝ} (hR : 0 < R) : Metric.upperBoxDim (Metric.closedBall x₀ R) = m := by
  obtain ⟨_, hC⟩ := hasBoxScaling_closedBall_euclideanSpace m x₀ hR.le
  have hle : Metric.upperBoxDim (Metric.closedBall x₀ R) ≤ m := by
    simpa using Metric.upperBoxDim_le_of_hasBoxScaling hC
  have hdimH : dimH (Metric.closedBall x₀ R) = m := by
    rw [Real.dimH_of_mem_nhds (Metric.closedBall_mem_nhds x₀ hR), finrank_euclideanSpace_fin]
  exact le_antisymm hle
    (hdimH ▸ (Metric.dimH_le_lowerBoxDim _).trans (Metric.lowerBoxDim_le_upperBoxDim _))

/-- Exact lower box dimension `lowerBoxDim (closedBall x₀ R) = m` for `0 < R`. -/
theorem lowerBoxDim_closedBall_euclideanSpace (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin m))
    {R : ℝ} (hR : 0 < R) : Metric.lowerBoxDim (Metric.closedBall x₀ R) = m := by
  have hdimH : dimH (Metric.closedBall x₀ R) = m := by
    rw [Real.dimH_of_mem_nhds (Metric.closedBall_mem_nhds x₀ hR), finrank_euclideanSpace_fin]
  exact le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans_eq
    (upperBoxDim_closedBall_euclideanSpace m x₀ hR)) (hdimH ▸ Metric.dimH_le_lowerBoxDim _)

private noncomputable def mapWithGap {k d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    TauCeti.finiteGrassmannian.WithGap ℝ k d → TauCeti.finiteGrassmannian.WithGap ℝ k d :=
  fun V ↦ TauCeti.finiteGrassmannian.toWithGap
    (TauCeti.finiteGrassmannian.mapLinearIsometryEquiv U (TauCeti.finiteGrassmannian.ofWithGap V))

private lemma isometry_mapWithGap {k d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Isometry (mapWithGap (k := k) U) :=
  Isometry.of_dist_eq fun V₁ V₂ ↦ by simp [mapWithGap, TauCeti.finiteGrassmannian.dist_withGap]

private lemma univ_withGap_one_eq_iUnion (d : ℕ) (hd : 1 ≤ d) :
    (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) = ⋃ j : Fin d,
      mapWithGap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap ⟨0, hd⟩ j)) ''
        (graphLineDir d hd '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1)))
          (Real.sqrt (d - 1))) := by
  symm; refine Set.eq_univ_iff_forall.mpr fun V ↦ ?_
  -- Step 1: Pick a unit generator `u` of `V` and a coordinate `j` with `u j ^ 2 ≥ 1 / d`.
  let L0 : AffineGrassmannian d 1 :=
    mkOfDirectionPoint (TauCeti.finiteGrassmannian.ofWithGap V).toEuclidean
      (TauCeti.finiteGrassmannian.finrank_toEuclidean _) 0
  obtain ⟨u, hu_norm, hu_dir⟩ := exists_unitDir_of_affineLine L0
  have hu_sum : ∑ j : Fin d, u j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hu_norm, one_pow]
  have hex_j : ∃ j : Fin d, (1 : ℝ) / d ≤ u j ^ 2 := by
    by_contra! hlt
    have hsum_lt : ∑ j : Fin d, u j ^ 2 < ∑ _j : Fin d, ((1 : ℝ) / d) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun j _ ↦ hlt j
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hd_pos.ne'] at hsum_lt; linarith [hu_sum]
  obtain ⟨j, hj⟩ := hex_j
  -- Step 2: Swap coordinate `0` and `j` via `U`, and bound the pulled-back slope `v`.
  let σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, hd⟩ j
  let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  let u' : EuclideanSpace ℝ (Fin d) := U.symm u
  have hu'_norm : ‖u'‖ = 1 := by simpa [u', U.symm.norm_map] using hu_norm
  have hu'_head : u' ⟨0, hd⟩ = u j := by
    dsimp [u', U]
    rw [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
    change u (σ.symm.symm ⟨0, hd⟩) = u j; simp [σ]
  have hu'_head_sq : (1 : ℝ) / d ≤ u' ⟨0, hd⟩ ^ 2 := hu'_head ▸ hj
  have hu'_ne : u' ⟨0, hd⟩ ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hu'_head_sq
    linarith [one_div_pos.mpr (Nat.cast_pos (α := ℝ).mpr hd)]
  let v : EuclideanSpace ℝ (Fin (d - 1)) := (u' ⟨0, hd⟩)⁻¹ • coordTailProj d hd u'
  have hv_mem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (Real.sqrt (d - 1)) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hv_sq := norm_sq_slope_of_unit hd hu'_norm
    have hinv : (u' ⟨0, hd⟩ ^ 2)⁻¹ ≤ (d : ℝ) := by
      rw [inv_le_comm₀ (sq_pos_of_ne_zero hu'_ne) (Nat.cast_pos.mpr hd), ← one_div]
      exact hu'_head_sq
    have hv_le : ‖v‖ ^ 2 ≤ (d : ℝ) - 1 := by
      rw [hv_sq, sub_div, div_self (pow_ne_zero 2 hu'_ne), one_div]; linarith
    exact Real.le_sqrt_of_sq_le hv_le
  -- Step 3: Show `mapWithGap U (graphLineDir d hd v) = V`.
  have hV_eq : mapWithGap U (graphLineDir d hd v) = V := by
    apply TauCeti.finiteGrassmannian.ofWithGap.injective
    apply TauCeti.finiteGrassmannian.toEuclidean_injective
    rw [mapWithGap, TauCeti.finiteGrassmannian.ofWithGap_toWithGap,
      TauCeti.finiteGrassmannian.mapLinearIsometryEquiv_apply,
      TauCeti.finiteGrassmannian.toEuclidean_mapLinearIsometry, graphLineDir,
      toEuclidean_ofWithGap_toDirectionGrassmannian]
    have hg_mem : U (graphUnitVec d hd v) ∈
        (TauCeti.finiteGrassmannian.ofWithGap V).toEuclidean := by
      have hL0 : L0.direction = (TauCeti.finiteGrassmannian.ofWithGap V).toEuclidean :=
        direction_mkOfDirectionPoint _ _ _
      have hg_span : graphUnitVec d hd v ∈ Submodule.span ℝ {u'} :=
        graphUnitVec_slope_mem_span hd hu'_ne
      rw [← hL0, hu_dir]
      rcases Submodule.mem_span_singleton.mp hg_span with ⟨c, hc⟩
      rw [← hc, map_smul, show U u' = u by simp [u']]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
    refine Submodule.eq_of_le_of_finrank_eq (by
      rw [graphDirSubmodule, Submodule.map_span, Set.image_singleton, Submodule.span_le]
      exact Set.singleton_subset_iff.mpr hg_mem) ?_
    change Module.finrank ℝ (Submodule.map (U.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)) (graphDirSubmodule d hd v)) = _
    rw [U.toLinearEquiv.finrank_map_eq _, finrank_graphDirSubmodule,
      TauCeti.finiteGrassmannian.finrank_toEuclidean]
  exact mem_iUnion.mpr ⟨j, hV_eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hv_mem)⟩

/-- `TauCeti.finiteGrassmannian.WithGap ℝ 1 d` satisfies `(C, d - 1)`-box scaling. -/
theorem hasBoxScaling_univ_withGap_one (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ≥0, Metric.HasBoxScaling C (d - 1 : ℕ)
      (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) := by
  obtain ⟨C₀, hC₀⟩ := hasBoxScaling_closedBall_euclideanSpace (d - 1) 0 (Real.sqrt_nonneg (d - 1))
  refine ⟨d * C₀, isCompact_univ.isBounded, fun ε hε0 hε1 ↦ ?_⟩
  let S : Fin d → Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d) := fun j ↦
    mapWithGap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap ⟨0, hd⟩ j)) ''
      (graphLineDir d hd '' Metric.closedBall 0 (Real.sqrt (d - 1)))
  have hcov_piece : ∀ j : Fin d, Metric.coveringNumber ε (S j) ≤ Metric.coveringNumber ε
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (Real.sqrt (d - 1))) := fun j ↦ by
    rw [show S j = _ from rfl, (isometry_mapWithGap _).coveringNumber_image]
    simpa using Metric.coveringNumber_image_le_of_lipschitzOnWith
      (biLipschitzOnWith_graphLineDir_closedBall d hd (Real.sqrt (d - 1))).lipschitzOnWith
  have huniv : (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) =
      ⋃ j ∈ Finset.univ, S j := by simpa [S] using univ_withGap_one_eq_iUnion d hd
  calc (Metric.coveringNumber ε
        (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) : ℝ≥0∞)
    _ ≤ ((∑ _j : Fin d, Metric.coveringNumber ε (Metric.closedBall
          (0 : EuclideanSpace ℝ (Fin (d - 1))) (Real.sqrt (d - 1)))) : ℕ∞) :=
        ENat.toENNReal_mono (huniv ▸ (coveringNumber_finset_biUnion_le ε Finset.univ S).trans
          (Finset.sum_le_sum fun j _ ↦ hcov_piece j))
    _ = (d : ℝ≥0∞) * (Metric.coveringNumber ε (Metric.closedBall
          (0 : EuclideanSpace ℝ (Fin (d - 1))) (Real.sqrt (d - 1))) : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp
    _ ≤ (d : ℝ≥0∞) * ↑(C₀ * ε⁻¹ ^ ((d - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hC₀.2 hε0 hε1) zero_le
    _ = ↑(d * C₀ * ε⁻¹ ^ ((d - 1 : ℕ) : ℝ)) := by
        rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]; congr 1; ring

/-- Exact upper box dimension of `WithGap ℝ 1 d` (`upperBoxDim univ = d - 1`). -/
theorem upperBoxDim_univ_withGap_one (d : ℕ) (hd : 1 ≤ d) :
    Metric.upperBoxDim (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) =
      (d - 1 : ℕ) := by
  obtain ⟨_, hC⟩ := hasBoxScaling_univ_withGap_one d hd
  have hle : Metric.upperBoxDim (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) ≤
      (d - 1 : ℕ) := by simpa using Metric.upperBoxDim_le_of_hasBoxScaling hC
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · rw [Nat.sub_self, Nat.cast_zero] at hle ⊢; exact le_antisymm hle zero_le
  · have h2 : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have hr_pos := Real.sqrt_pos.mpr (show 0 < (d : ℝ) - 1 by linarith)
    refine le_antisymm hle ?_
    rw [← upperBoxDim_closedBall_euclideanSpace (d - 1) 0 hr_pos,
      ← (biLipschitzOnWith_graphLineDir_closedBall d hd (Real.sqrt (d - 1))).upperBoxDim_image]
    exact Metric.upperBoxDim_mono (subset_univ _)

/-- Exact lower box dimension of `WithGap ℝ 1 d` (`lowerBoxDim univ = d - 1`). -/
theorem lowerBoxDim_univ_withGap_one (d : ℕ) (hd : 1 ≤ d) :
    Metric.lowerBoxDim (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) =
      (d - 1 : ℕ) := by
  have hle := (Metric.lowerBoxDim_le_upperBoxDim _).trans_eq (upperBoxDim_univ_withGap_one d hd)
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · rw [Nat.sub_self, Nat.cast_zero] at hle ⊢; exact le_antisymm hle zero_le
  · have h2 : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have hr_pos := Real.sqrt_pos.mpr (show 0 < (d : ℝ) - 1 by linarith)
    refine le_antisymm hle ?_
    rw [← lowerBoxDim_closedBall_euclideanSpace (d - 1) 0 hr_pos,
      ← (biLipschitzOnWith_graphLineDir_closedBall d hd (Real.sqrt (d - 1))).lowerBoxDim_image]
    exact Metric.lowerBoxDim_mono (subset_univ _)

end BoxDimension
end
end EuclideanGeometry
