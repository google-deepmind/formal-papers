/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.IntegralLattice.RootLatticeDecomp
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Algebra.Module.ZLattice.Dual

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Data.Int.MulPred

/-!
# The Permutohedral Lattice $A^*_d$ and Zero-Sum Hyperplane Geometry

Foundational Euclidean geometry of the zero-sum hyperplane
$H_d = \{x \in \mathbb{R}^{d+1} \mid \sum_{i=0}^d x_i = 0\}$, the root lattice
$A_d = \mathbb{Z}^{d+1} \cap H_d$, and its dual lattice, the permutohedral lattice
$A^*_d = \{x \in H_d \mid x_i - x_j \in \mathbb{Z} \text{ for all } i, j\}$, in
`EuclideanSpace ℝ (Fin (d + 1))`. Reuses the canonical `EuclideanSpace.zeroSumHyperplane`
carrier and bridges `d = 2` to `Submodule.typeATwoRootLattice`.

## Main declarations

- **Zero-sum hyperplane**: `Euclidean.zeroSumHyperplane`, `Euclidean.zeroSumHyperplane_def`,
  `Euclidean.mem_zeroSumHyperplane_iff`, `Euclidean.sum_coe_zeroSumHyperplane`,
  `Euclidean.zeroSumHyperplane_eq_orthogonal_allOnes`, `Euclidean.finrank_zeroSumHyperplane`,
  `Euclidean.zeroSumHyperplaneOrthonormalBasis`,
  `Euclidean.coe_zeroSumHyperplaneOrthonormalBasis_apply`.
- **Coordinate deletion and mean-centering projection**: `Euclidean.deleteCoord`,
  `Euclidean.deleteCoord_def`, `Euclidean.deleteCoord_apply`, `Euclidean.sum_deleteCoord`,
  `Euclidean.norm_sq_deleteCoord`, `Euclidean.meanCenterProj`, `Euclidean.meanCenterProj_def`,
  `Euclidean.coe_meanCenterProj_apply`, `Euclidean.meanCenterProj_coe`,
  `Euclidean.meanCenterProj_eq_self`, `Euclidean.meanCenterProj_idem`,
  `Euclidean.inner_sub_meanCenterProj_left`, `Euclidean.inner_meanCenterProj_sub_right`,
  `Euclidean.inner_meanCenterProj_left`, `Euclidean.meanCenterProj_eq_starProjection`,
  `Euclidean.norm_sq_meanCenterProj`, `Euclidean.norm_meanCenterProj_le`,
  `Euclidean.ker_meanCenterProj`.
- **Root lattice $A_d$**: `Euclidean.rootLatticeASimpleRoot`,
  `Euclidean.coe_rootLatticeASimpleRoot_apply`, `Euclidean.sum_smul_rootLatticeASimpleRoot`,
  `Euclidean.linearIndependent_rootLatticeASimpleRoot`, `Euclidean.rootLatticeARealBasis`,
  `Euclidean.coe_rootLatticeARealBasis_apply`, `Euclidean.rootLatticeA`,
  `Euclidean.rootLatticeA_def`, `Euclidean.instDiscreteTopologyRootLatticeA`,
  `Euclidean.instIsZLatticeRootLatticeA`, `Euclidean.rootLatticeABasis`,
  `Euclidean.coe_rootLatticeABasis_apply`, `Euclidean.mem_rootLatticeA_iff`,
  `Euclidean.rootLatticeA_two_eq_typeATwoRootLattice`.
- **Permutohedral lattice $A^*_d$**: `Euclidean.permutohedralLattice`,
  `Euclidean.permutohedralLattice_def`, `Euclidean.instDiscreteTopologyPermutohedralLattice`,
  `Euclidean.instIsZLatticePermutohedralLattice`, `Euclidean.mem_permutohedralLattice_iff`,
  `Euclidean.rootLatticeA_le_permutohedralLattice`,
  `Euclidean.exists_mem_permutohedralLattice_coords_eq`,
  `Euclidean.meanCenterProj_intCast_mem_permutohedralLattice`.
- **Shortest nonzero vectors of $A^*_d$**: `Euclidean.permutohedralLatticeShortestVec`,
  `Euclidean.permutohedralLatticeShortestVec_def`,
  `Euclidean.coe_permutohedralLatticeShortestVec_apply`,
  `Euclidean.inner_permutohedralLatticeShortestVec`,
  `Euclidean.permutohedralLatticeShortestVec_ne_zero`,
  `Euclidean.norm_permutohedralLatticeShortestVec_sq`,
  `Euclidean.norm_coe_permutohedralLatticeShortestVec_sq`,
  `Euclidean.permutohedralLatticeShortestVec_notMem_rootLatticeA`,
  `Euclidean.rootLatticeA_lt_permutohedralLattice`,
  `Euclidean.norm_sq_ge_of_mem_permutohedralLattice`,
  `Euclidean.eq_plus_minus_shortestVec_of_norm_sq_eq`.
- **Orthogonal projection along a shortest vector**: `Euclidean.projectAlongShortestVec`,
  `Euclidean.projectAlongShortestVec_def`, `Euclidean.coe_projectAlongShortestVec_apply`,
  `Euclidean.projectAlongShortestVec_shortestVec`, `Euclidean.ker_projectAlongShortestVec`,
  `Euclidean.norm_sq_projectAlongShortestVec`,
  `Euclidean.norm_projectAlongShortestVec_of_mem_orthogonal`,
  `Euclidean.projectAlongShortestVecEquiv`, `Euclidean.projectAlongShortestVecEquiv_apply`,
  `Euclidean.map_rootLatticeA_projectAlongShortestVec`,
  `Euclidean.map_permutohedralLattice_projectAlongShortestVec`.

## References

* Jan Kristian Haugland, *A generalization of the hexastix arrangement to higher dimensions*,
  arXiv:2408.07112 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Euclidean

open Finset Module Submodule
open scoped EuclideanSpace RealInnerProductSpace

/-! ### 1. Zero-sum hyperplane and explicit orthonormal basis -/

section ZeroSumHyperplane

/-- The zero-sum hyperplane $H_d = \{x \in \mathbb{R}^{d+1} \mid \sum_{i=0}^d x_i = 0\}$ inside
`EuclideanSpace ℝ (Fin (d + 1))`, identified with `EuclideanSpace.zeroSumHyperplane (d + 1)`. -/
abbrev zeroSumHyperplane (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  EuclideanSpace.zeroSumHyperplane (d + 1)

/-- Definitional carrier characterization of `Euclidean.zeroSumHyperplane`. -/
theorem zeroSumHyperplane_def (d : ℕ) :
    (zeroSumHyperplane d : Set (EuclideanSpace ℝ (Fin (d + 1)))) = {x | ∑ i, x i = 0} :=
  EuclideanSpace.zeroSumHyperplane_def (d + 1)

/-- Membership in `Euclidean.zeroSumHyperplane d`: `x` lies in `H_d` if and only if the sum of its
coordinates vanishes. -/
theorem mem_zeroSumHyperplane_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ zeroSumHyperplane d ↔ ∑ i, x i = 0 :=
  EuclideanSpace.mem_zeroSumHyperplane_iff x

/-- Every vector in `Euclidean.zeroSumHyperplane d` has coordinate sum zero. -/
@[simp]
theorem sum_coe_zeroSumHyperplane {d : ℕ} (x : zeroSumHyperplane d) :
    ∑ i, (x : EuclideanSpace ℝ (Fin (d + 1))) i = 0 :=
  mem_zeroSumHyperplane_iff.1 x.property

private def allOnes (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

@[simp]
private theorem allOnes_apply (d : ℕ) (i : Fin (d + 1)) : allOnes d i = 1 := by
  rfl

private theorem allOnes_ne_zero (d : ℕ) : allOnes d ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0) h
  simp at h0

private theorem inner_allOnes_right (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪x, allOnes d⟫ = ∑ i, x i := by
  simp [PiLp.inner_apply, allOnes]

/-- `Euclidean.zeroSumHyperplane d` is the orthogonal complement of the all-ones vector
`(1, ..., 1)` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem zeroSumHyperplane_eq_orthogonal_allOnes (d : ℕ) :
    zeroSumHyperplane d = (ℝ ∙ WithLp.toLp 2 (fun _ : Fin (d + 1) ↦ (1 : ℝ)))ᗮ := by
  ext x
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  change x ∈ zeroSumHyperplane d ↔ ⟪x, allOnes d⟫ = 0
  rw [mem_zeroSumHyperplane_iff, inner_allOnes_right]

/-- The real dimension of `Euclidean.zeroSumHyperplane d` equals `d`. -/
@[simp]
theorem finrank_zeroSumHyperplane (d : ℕ) :
    Module.finrank ℝ (zeroSumHyperplane d) = d := by
  rw [zeroSumHyperplane_eq_orthogonal_allOnes]
  exact Submodule.finrank_orthogonal_span_singleton (n := d) (allOnes_ne_zero d)

private noncomputable def helmertVec (d : ℕ) (k : Fin d) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun j : Fin (d + 1) ↦
    ((if j.val ≤ k.val then (1 : ℝ) else 0) -
      if j.val = k.val + 1 then (k : ℝ) + 1 else 0) /
      Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2))

private theorem helmertVec_apply (d : ℕ) (k : Fin d) (j : Fin (d + 1)) :
    helmertVec d k j =
      ((if j.val ≤ k.val then (1 : ℝ) else 0) -
        if j.val = k.val + 1 then (k : ℝ) + 1 else 0) /
        Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  rfl

private theorem sum_le_castSucc_eq (d : ℕ) (k : Fin d) :
    ∑ j : Fin (d + 1), (if j.val ≤ k.val then (1 : ℝ) else 0) = (k : ℝ) + 1 := by
  have hfilt : (Finset.univ.filter fun j : Fin (d + 1) ↦ j.val ≤ k.val) =
      Finset.univ.filter fun j : Fin (d + 1) ↦ j.val < k.val + 1 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [Finset.sum_boole, hfilt, Fin.card_filter_val_lt,
    Nat.min_eq_right (by omega : k.val + 1 ≤ d + 1), Nat.cast_add, Nat.cast_one]

private theorem sum_eq_succ_eq (d : ℕ) (k : Fin d) (c : ℝ) :
    ∑ j : Fin (d + 1), (if j.val = k.val + 1 then c else 0) = c := by
  let j₀ : Fin (d + 1) := ⟨k.val + 1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · simp [j₀]
  · intro j _ hj
    have hjv : j.val ≠ k.val + 1 := fun h ↦ hj (Fin.ext h)
    simp [hjv]
  · simp

private theorem helmertVec_mem_zeroSumHyperplane (d : ℕ) (k : Fin d) :
    helmertVec d k ∈ zeroSumHyperplane d := by
  rw [mem_zeroSumHyperplane_iff]
  simp only [helmertVec_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_le_castSucc_eq, sum_eq_succ_eq, sub_self, zero_div]

private theorem inner_helmertVec_self (d : ℕ) (k : Fin d) :
    ⟪helmertVec d k, helmertVec d k⟫ = 1 := by
  set s : ℝ := Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2))
  have hpos : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have hsq : s ^ 2 = ((k : ℝ) + 1) * ((k : ℝ) + 2) := Real.sq_sqrt hpos.le
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, helmertVec_apply]
  have hterm : ∀ j : Fin (d + 1),
      (((if j.val ≤ k.val then (1 : ℝ) else 0) -
        if j.val = k.val + 1 then (k : ℝ) + 1 else 0) / s) *
      (((if j.val ≤ k.val then (1 : ℝ) else 0) -
        if j.val = k.val + 1 then (k : ℝ) + 1 else 0) / s) =
      ((if j.val ≤ k.val then (1 : ℝ) else 0) +
        if j.val = k.val + 1 then ((k : ℝ) + 1) ^ 2 else 0) /
        (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    intro j
    by_cases h1 : j.val ≤ k.val
    · have h2 : j.val ≠ k.val + 1 := by omega
      simp only [ite_eq_left h1, ite_eq_right h2]
      have hring : ((1 - 0) / s) * ((1 - 0) / s) = (1 + 0) / (s ^ 2) := by ring
      rw [hring, hsq]
    · by_cases h2 : j.val = k.val + 1
      · simp only [ite_eq_right h1, ite_eq_left h2]
        have hring : ((0 - ((k : ℝ) + 1)) / s) * ((0 - ((k : ℝ) + 1)) / s) =
            (0 + ((k : ℝ) + 1) ^ 2) / (s ^ 2) := by ring
        rw [hring, hsq]
      · simp only [ite_eq_right h1, ite_eq_right h2]
        ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_le_castSucc_eq, sum_eq_succ_eq]
  have hnum : (k : ℝ) + 1 + ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) * ((k : ℝ) + 2) := by ring
  rw [hnum, div_self hpos.ne']

private theorem inner_helmertVec_of_lt (d : ℕ) {k₁ k₂ : Fin d} (hlt : k₁ < k₂) :
    ⟪helmertVec d k₁, helmertVec d k₂⟫ = 0 := by
  let c₂ : ℝ := 1 / Real.sqrt (((k₂ : ℝ) + 1) * ((k₂ : ℝ) + 2))
  have hterm : ∀ j : Fin (d + 1),
      helmertVec d k₁ j * helmertVec d k₂ j = helmertVec d k₁ j * c₂ := by
    intro j
    by_cases hle : j.val ≤ k₁.val + 1
    · have hk₂ : j.val ≤ k₂.val := by omega
      have hk₂' : j.val ≠ k₂.val + 1 := by omega
      rw [helmertVec_apply d k₂ j, ite_eq_left hk₂, ite_eq_right hk₂', sub_zero]
    · have h1 : ¬ (j.val ≤ k₁.val) := by omega
      have h2 : j.val ≠ k₁.val + 1 := by omega
      rw [helmertVec_apply d k₁ j, ite_eq_right h1, ite_eq_right h2, sub_zero, zero_div, zero_mul,
        zero_mul]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_congr rfl fun j _ ↦ (mul_comm _ _).trans (hterm j), ← Finset.sum_mul,
    mem_zeroSumHyperplane_iff.1 (helmertVec_mem_zeroSumHyperplane d k₁), zero_mul]

private theorem orthonormal_helmertVec (d : ℕ) :
    Orthonormal ℝ fun k : Fin d ↦
      (⟨helmertVec d k, helmertVec_mem_zeroSumHyperplane d k⟩ : zeroSumHyperplane d) := by
  rw [orthonormal_iff_ite]
  intro k₁ k₂
  change ⟪helmertVec d k₁, helmertVec d k₂⟫ = if k₁ = k₂ then 1 else 0
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, inner_helmertVec_of_lt d hlt]
  · rw [ite_eq_left rfl, inner_helmertVec_self]
  · rw [ite_eq_right hgt.ne', real_inner_comm, inner_helmertVec_of_lt d hgt]

/-- Explicit Helmert orthonormal basis of `Euclidean.zeroSumHyperplane d` indexed by `Fin d`. -/
noncomputable def zeroSumHyperplaneOrthonormalBasis (d : ℕ) :
    OrthonormalBasis (Fin d) ℝ (zeroSumHyperplane d) :=
  OrthonormalBasis.mk (orthonormal_helmertVec d)
    ((orthonormal_helmertVec d).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge

/-- Coordinate formula for the `k`-th vector of `Euclidean.zeroSumHyperplaneOrthonormalBasis d`. -/
@[simp]
theorem coe_zeroSumHyperplaneOrthonormalBasis_apply (d : ℕ) (k : Fin d) (j : Fin (d + 1)) :
    ((zeroSumHyperplaneOrthonormalBasis d k : zeroSumHyperplane d) :
      EuclideanSpace ℝ (Fin (d + 1))) j =
      ((if j.val ≤ k.val then (1 : ℝ) else 0) -
        if j.val = k.val + 1 then (k : ℝ) + 1 else 0) /
        Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  rw [zeroSumHyperplaneOrthonormalBasis, OrthonormalBasis.coe_mk]
  rfl

end ZeroSumHyperplane

/-! ### 2. Coordinate deletion and mean-centering orthogonal projection -/

section Projections

/-- The linear projection `S^i_{d+1} : ℝ^{d+1} → ℝ^d` deleting the `i`-th coordinate. -/
def deleteCoord (d : ℕ) (i : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun j : Fin d ↦ x (i.succAbove j)
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

/-- Definitional characterization of `Euclidean.deleteCoord`. -/
theorem deleteCoord_def (d : ℕ) (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    deleteCoord d i x = WithLp.toLp 2 fun j : Fin d ↦ x (i.succAbove j) := by
  rfl

/-- Coordinate formula for `Euclidean.deleteCoord d i x`. -/
@[simp, grind =]
theorem deleteCoord_apply (d : ℕ) (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1)))
    (j : Fin d) :
    deleteCoord d i x j = x (i.succAbove j) := by
  rfl

/-- Coordinate sum of `Euclidean.deleteCoord d i x`. -/
theorem sum_deleteCoord (d : ℕ) (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ∑ j, deleteCoord d i x j = (∑ k, x k) - x i := by
  have h := Fin.sum_univ_succAbove (fun k : Fin (d + 1) ↦ x k) i
  simp only [deleteCoord_apply]
  linarith

/-- Squared norm of `Euclidean.deleteCoord d i x`: `‖S^i_{d+1} x‖² = ‖x‖² - x_i²`. -/
theorem norm_sq_deleteCoord (d : ℕ) (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖deleteCoord d i x‖ ^ 2 = ‖x‖ ^ 2 - x i ^ 2 := by
  have h := Fin.sum_univ_succAbove (fun k : Fin (d + 1) ↦ x k ^ 2) i
  simp only [EuclideanSpace.real_norm_sq_eq, deleteCoord_apply]
  linarith

/-- The orthogonal projection `T_{d+1} : ℝ^{d+1} → H_d` along `(1, ..., 1)` onto the zero-sum
hyperplane, subtracting the coordinate mean `(∑ j, x j) / (d + 1)` from each coordinate. -/
noncomputable def meanCenterProj (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] zeroSumHyperplane d where
  toFun x := ⟨WithLp.toLp 2 fun k : Fin (d + 1) ↦ x k - (∑ j, x j) / (d + 1), by
    rw [mem_zeroSumHyperplane_iff]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring⟩
  map_add' x y := by
    ext k
    simp only [Submodule.coe_add, PiLp.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    ext k
    simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- Definitional characterization of `Euclidean.meanCenterProj`. -/
theorem meanCenterProj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1))) =
      WithLp.toLp 2 fun k : Fin (d + 1) ↦ x k - (∑ j, x j) / (d + 1) := by
  rfl

/-- Coordinate formula for `Euclidean.meanCenterProj d x`. -/
@[simp, grind =]
theorem coe_meanCenterProj_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) (k : Fin (d + 1)) :
    (meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1))) k = x k - (∑ j, x j) / (d + 1) := by
  rfl

/-- `Euclidean.meanCenterProj d` restricts to the identity on `Euclidean.zeroSumHyperplane d`. -/
@[simp]
theorem meanCenterProj_coe (d : ℕ) (x : zeroSumHyperplane d) :
    meanCenterProj d (x : EuclideanSpace ℝ (Fin (d + 1))) = x := by
  ext k
  simp

/-- `Euclidean.meanCenterProj d` fixes every vector in `Euclidean.zeroSumHyperplane d`. -/
theorem meanCenterProj_eq_self {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ zeroSumHyperplane d) :
    (meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1))) = x := by
  ext k
  rw [coe_meanCenterProj_apply, mem_zeroSumHyperplane_iff.1 hx, zero_div, sub_zero]

/-- Idempotence of `Euclidean.meanCenterProj d`. -/
theorem meanCenterProj_idem (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    meanCenterProj d (meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1))) = meanCenterProj d x :=
  meanCenterProj_coe d (meanCenterProj d x)

/-- Orthogonality of `x - meanCenterProj d x` to every vector in `Euclidean.zeroSumHyperplane d`. -/
theorem inner_sub_meanCenterProj_left (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1)))
    (y : zeroSumHyperplane d) :
    ⟪x - (meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1))),
      (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
  simp only [PiLp.inner_apply, PiLp.sub_apply, coe_meanCenterProj_apply, RCLike.inner_apply,
    conj_trivial, sub_sub_cancel, ← Finset.sum_mul, sum_coe_zeroSumHyperplane, zero_mul]

/-- Orthogonality of every vector in `Euclidean.zeroSumHyperplane d` to `x - meanCenterProj d x`. -/
theorem inner_meanCenterProj_sub_right (d : ℕ) (y : zeroSumHyperplane d)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
      x - (meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_sub_meanCenterProj_left d x y

/-- Adjointness of `Euclidean.meanCenterProj d` against vectors in
`Euclidean.zeroSumHyperplane d`: `⟪meanCenterProj d x, y⟫ = ⟪x, y⟫`. -/
theorem inner_meanCenterProj_left (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1)))
    (y : zeroSumHyperplane d) :
    ⟪meanCenterProj d x, y⟫ = ⟪x, (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  change ⟪(meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1))),
    (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = _
  have hsub := inner_sub_meanCenterProj_left d x y
  rw [inner_sub_left] at hsub
  exact (sub_eq_zero.1 hsub).symm

/-- `Euclidean.meanCenterProj d` coincides with the orthogonal projection onto
`Euclidean.zeroSumHyperplane d`. -/
theorem meanCenterProj_eq_starProjection (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1))) =
      (zeroSumHyperplane d).starProjection x :=
  (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (meanCenterProj d x).property
    fun w hw ↦ inner_sub_meanCenterProj_left d x ⟨w, hw⟩).symm

/-- Pythagorean squared-norm identity for `Euclidean.meanCenterProj d`. -/
theorem norm_sq_meanCenterProj (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖meanCenterProj d x‖ ^ 2 = ‖x‖ ^ 2 - (∑ j, x j) ^ 2 / (d + 1) := by
  change ‖(meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
    ‖x‖ ^ 2 - (∑ j, x j) ^ 2 / (d + 1)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  set S : ℝ := ∑ j, x j
  have hterm : ∀ k : Fin (d + 1),
      ((meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1))) k) ^ 2 =
        x k ^ 2 - 2 * (S / (d + 1)) * x k + (S / (d + 1)) ^ 2 := by
    intro k
    rw [coe_meanCenterProj_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  change (∑ k, x k ^ 2) - 2 * (S / (d + 1)) * S + (d + 1) * (S / (d + 1)) ^ 2 =
    (∑ k, x k ^ 2) - S ^ 2 / (d + 1)
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `Euclidean.meanCenterProj d` is a norm contraction. -/
theorem norm_meanCenterProj_le (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖meanCenterProj d x‖ ≤ ‖x‖ := by
  have hsq : ‖meanCenterProj d x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_meanCenterProj]
    linarith [show (0 : ℝ) ≤ (∑ j, x j) ^ 2 / (d + 1) by positivity]
  nlinarith [norm_nonneg (meanCenterProj d x), norm_nonneg x]

/-- The kernel of `Euclidean.meanCenterProj d` is the line spanned by `(1, ..., 1)`. -/
theorem ker_meanCenterProj (d : ℕ) :
    LinearMap.ker (meanCenterProj d) =
      Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin (d + 1) ↦ (1 : ℝ))} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨(∑ j, x j) / (d + 1), ?_⟩
    ext k
    have hk := congrArg (fun v : zeroSumHyperplane d ↦
      (v : EuclideanSpace ℝ (Fin (d + 1))) k) hx
    simp only [coe_meanCenterProj_apply, ZeroMemClass.coe_zero, PiLp.zero_apply, sub_eq_zero] at hk
    simp [hk]
  · rintro ⟨c, rfl⟩
    ext k
    simp only [coe_meanCenterProj_apply, PiLp.smul_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, ZeroMemClass.coe_zero, PiLp.zero_apply]
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

end Projections

/-! ### 3. The root lattice $A_d$ in the zero-sum hyperplane -/

section RootLatticeA

/-- The `i`-th simple root `e_i - e_{i+1}` (`i : Fin d`) inside
`Euclidean.zeroSumHyperplane d`. -/
noncomputable def rootLatticeASimpleRoot (d : ℕ) (i : Fin d) : zeroSumHyperplane d :=
  ⟨EuclideanSpace.single i.castSucc 1 - EuclideanSpace.single i.succ 1, by
    rw [mem_zeroSumHyperplane_iff]
    simp [Finset.sum_sub_distrib]⟩

/-- Coordinate formula for the `i`-th simple root `e_i - e_{i+1}` of $A_d$. -/
@[simp, grind =]
theorem coe_rootLatticeASimpleRoot_apply (d : ℕ) (i : Fin d) (j : Fin (d + 1)) :
    (rootLatticeASimpleRoot d i : EuclideanSpace ℝ (Fin (d + 1))) j =
      (if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0) := by
  simp [rootLatticeASimpleRoot, PiLp.single_apply]

private theorem sum_Iic_rootLatticeASimpleRoot (d : ℕ) (i : Fin d) (k : Fin (d + 1)) :
    ∑ j ∈ Finset.Iic k, (rootLatticeASimpleRoot d i : EuclideanSpace ℝ (Fin (d + 1))) j =
      (if i.castSucc ≤ k then 1 else 0) - if i.succ ≤ k then 1 else 0 := by
  simp [rootLatticeASimpleRoot, Finset.sum_sub_distrib]

private theorem sum_Iic_castSucc_sum_smul (d : ℕ) (c : Fin d → ℝ) (k : Fin d) :
    ∑ j ∈ Finset.Iic k.castSucc,
        (∑ i, c i • (rootLatticeASimpleRoot d i : EuclideanSpace ℝ (Fin (d + 1)))) j =
      c k := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_Iic_rootLatticeASimpleRoot, Fin.castSucc_le_castSucc_iff,
    Fin.succ_le_castSucc_iff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rcases lt_or_gt_of_ne hik with h | h
    · simp [h.le, h]
    · simp [not_le.mpr h, not_lt.mpr h.le]
  · simp

private theorem sum_Iic_last_sum_smul (d : ℕ) (c : Fin d → ℝ) :
    ∑ j ∈ Finset.Iic (Fin.last d),
        (∑ i, c i • (rootLatticeASimpleRoot d i : EuclideanSpace ℝ (Fin (d + 1)))) j = 0 := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, Fin.le_last]

/-- Partial-sum expansion of any vector `x ∈ H_d` in the simple roots `e_k - e_{k+1}`. -/
theorem sum_smul_rootLatticeASimpleRoot {d : ℕ} (x : zeroSumHyperplane d) :
    ∑ k : Fin d,
        (∑ j ∈ Finset.Iic k.castSucc, (x : EuclideanSpace ℝ (Fin (d + 1))) j) •
          rootLatticeASimpleRoot d k =
      x := by
  ext j
  have hzero : (fun j : Fin (d + 1) ↦
      (x : EuclideanSpace ℝ (Fin (d + 1))) j -
        (∑ k : Fin d,
          (∑ r ∈ Finset.Iic k.castSucc, (x : EuclideanSpace ℝ (Fin (d + 1))) r) •
            (rootLatticeASimpleRoot d k : EuclideanSpace ℝ (Fin (d + 1)))) j) = 0 := by
    refine TauCeti.eq_zero_of_forall_sum_Iic_eq_zero fun k ↦ ?_
    simp only [Finset.sum_sub_distrib]
    induction k using Fin.lastCases with
    | last =>
      rw [sum_Iic_last_sum_smul, ← Fin.top_eq_last, Finset.Iic_top, sum_coe_zeroSumHyperplane,
        sub_zero]
    | cast k =>
      rw [sum_Iic_castSucc_sum_smul, sub_self]
  have hj := congrFun hzero j
  simp only [Pi.zero_apply, sub_eq_zero, Submodule.coe_sum, SetLike.val_smul] at hj ⊢
  exact hj.symm

/-- The simple roots `e_i - e_{i+1}` (`i : Fin d`) are linearly independent over `ℝ`. -/
theorem linearIndependent_rootLatticeASimpleRoot (d : ℕ) :
    LinearIndependent ℝ (rootLatticeASimpleRoot d) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
  have hc' : ∑ i, c i • (rootLatticeASimpleRoot d i : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
    have hval := congrArg Subtype.val hc
    simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hval
  rw [← sum_Iic_castSucc_sum_smul d c k, hc']
  simp

/-- The simple roots `e_i - e_{i+1}` as an `ℝ`-basis of `Euclidean.zeroSumHyperplane d`. -/
noncomputable def rootLatticeARealBasis (d : ℕ) : Basis (Fin d) ℝ (zeroSumHyperplane d) :=
  Basis.mk (linearIndependent_rootLatticeASimpleRoot d) fun x _ ↦ by
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun k ↦ ∑ j ∈ Finset.Iic k.castSucc, (x : EuclideanSpace ℝ (Fin (d + 1))) j,
      sum_smul_rootLatticeASimpleRoot x⟩

/-- The `i`-th vector of `Euclidean.rootLatticeARealBasis d` is
`Euclidean.rootLatticeASimpleRoot d i`. -/
@[simp]
theorem coe_rootLatticeARealBasis_apply (d : ℕ) (i : Fin d) :
    rootLatticeARealBasis d i = rootLatticeASimpleRoot d i := by
  simp [rootLatticeARealBasis]

/-- The root lattice $A_d$ inside `Euclidean.zeroSumHyperplane d`, defined as the `ℤ`-span of the
simple roots `e_i - e_{i+1}` (`i : Fin d`). -/
noncomputable def rootLatticeA (d : ℕ) : Submodule ℤ (zeroSumHyperplane d) :=
  Submodule.span ℤ (Set.range (rootLatticeASimpleRoot d))

/-- Definitional unfolding of `Euclidean.rootLatticeA`. -/
theorem rootLatticeA_def (d : ℕ) :
    rootLatticeA d = Submodule.span ℤ (Set.range (rootLatticeASimpleRoot d)) := by
  rfl

private theorem rootLatticeA_eq_span_realBasis (d : ℕ) :
    rootLatticeA d = Submodule.span ℤ (Set.range (rootLatticeARealBasis d)) := by
  rw [rootLatticeA_def]
  congr 1
  ext x
  simp

/-- `Euclidean.rootLatticeA d` has the discrete topology. -/
instance instDiscreteTopologyRootLatticeA (d : ℕ) : DiscreteTopology (rootLatticeA d) := by
  rw [rootLatticeA_eq_span_realBasis]
  infer_instance

/-- `Euclidean.rootLatticeA d` is a full `ℤ`-lattice in `Euclidean.zeroSumHyperplane d`. -/
instance instIsZLatticeRootLatticeA (d : ℕ) : IsZLattice ℝ (rootLatticeA d) := by
  refine ⟨?_⟩
  rw [rootLatticeA_eq_span_realBasis]
  exact IsZLattice.span_top (K := ℝ)
    (L := Submodule.span ℤ (Set.range (rootLatticeARealBasis d)))

/-- The simple roots `e_i - e_{i+1}` as a `ℤ`-basis of `Euclidean.rootLatticeA d`. -/
noncomputable def rootLatticeABasis (d : ℕ) : Basis (Fin d) ℤ (rootLatticeA d) :=
  ((rootLatticeARealBasis d).restrictScalars ℤ).map
    (LinearEquiv.ofEq _ _ (rootLatticeA_eq_span_realBasis d).symm)

/-- The `i`-th basis vector of `Euclidean.rootLatticeABasis d` is
`Euclidean.rootLatticeASimpleRoot d i`. -/
@[simp]
theorem coe_rootLatticeABasis_apply (d : ℕ) (i : Fin d) :
    (rootLatticeABasis d i : zeroSumHyperplane d) = rootLatticeASimpleRoot d i := by
  simp [rootLatticeABasis]

/-- Membership in `Euclidean.rootLatticeA d`: `x ∈ H_d` belongs to $A_d$ if and only if every
coordinate of `x` is an integer. -/
@[simp, grind =]
theorem mem_rootLatticeA_iff {d : ℕ} {x : zeroSumHyperplane d} :
    x ∈ rootLatticeA d ↔
      ∀ i : Fin (d + 1), ∃ m : ℤ, (x : EuclideanSpace ℝ (Fin (d + 1))) i = m := by
  rw [rootLatticeA_def]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      intro i
      refine ⟨(if i = k.castSucc then 1 else 0) - if i = k.succ then 1 else 0, ?_⟩
      rw [coe_rootLatticeASimpleRoot_apply]
      split_ifs <;> simp
    | zero => exact fun _ ↦ ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      intro i
      obtain ⟨a, ha⟩ := hy i
      obtain ⟨b, hb⟩ := hz i
      exact ⟨a + b, by simp [ha, hb]⟩
    | smul c y _ hy =>
      intro i
      obtain ⟨a, ha⟩ := hy i
      exact ⟨c * a, by simp [ha]⟩
  · intro hx
    choose m hm using hx
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun k ↦ ∑ j ∈ Finset.Iic k.castSucc, m j, ?_⟩
    conv_rhs => rw [← sum_smul_rootLatticeASimpleRoot x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_sum]
    simp only [hm]

/-- At `d = 2`, `Euclidean.rootLatticeA 2` coincides identically with
`Submodule.typeATwoRootLattice`. -/
theorem rootLatticeA_two_eq_typeATwoRootLattice :
    rootLatticeA 2 = Submodule.typeATwoRootLattice := by
  ext z
  rw [mem_rootLatticeA_iff, Submodule.mem_typeATwoRootLattice_iff]

end RootLatticeA

/-! ### 4. The permutohedral lattice $A^*_d$ -/

section PermutohedralLattice

/-- The permutohedral lattice $A^*_d$ inside `Euclidean.zeroSumHyperplane d`, defined as the dual
lattice `ZLattice.dual (Euclidean.rootLatticeA d)`. -/
noncomputable def permutohedralLattice (d : ℕ) : Submodule ℤ (zeroSumHyperplane d) :=
  ZLattice.dual (rootLatticeA d)

/-- Definitional unfolding of `Euclidean.permutohedralLattice`. -/
theorem permutohedralLattice_def (d : ℕ) :
    permutohedralLattice d = ZLattice.dual (rootLatticeA d) := by
  rfl

/-- `Euclidean.permutohedralLattice d` inherits the discrete topology as the dual of a full
lattice. -/
instance instDiscreteTopologyPermutohedralLattice (d : ℕ) :
    DiscreteTopology (permutohedralLattice d) := by
  rw [permutohedralLattice_def]
  infer_instance

/-- `Euclidean.permutohedralLattice d` is a full `ℤ`-lattice in `Euclidean.zeroSumHyperplane d`. -/
instance instIsZLatticePermutohedralLattice (d : ℕ) :
    IsZLattice ℝ (permutohedralLattice d) :=
  let h : IsZLattice ℝ (ZLattice.dual (rootLatticeA d)) := inferInstance
  ⟨by rw [permutohedralLattice_def]; exact h.span_top⟩

/-- Membership in `Euclidean.permutohedralLattice d`: `x ∈ H_d` belongs to $A^*_d$ if and only if
all pairwise coordinate differences `x_i - x_j` are integers. -/
@[simp, grind =]
theorem mem_permutohedralLattice_iff {d : ℕ} {x : zeroSumHyperplane d} :
    x ∈ permutohedralLattice d ↔
      ∀ i j : Fin (d + 1), ∃ m : ℤ,
        (x : EuclideanSpace ℝ (Fin (d + 1))) i - (x : EuclideanSpace ℝ (Fin (d + 1))) j = m := by
  rw [permutohedralLattice_def, ZLattice.mem_dual]
  constructor
  · intro hx i j
    let w : zeroSumHyperplane d :=
      ⟨EuclideanSpace.single i 1 - EuclideanSpace.single j 1, by
        rw [mem_zeroSumHyperplane_iff]
        simp [Finset.sum_sub_distrib]⟩
    have hwA : w ∈ rootLatticeA d := by
      rw [mem_rootLatticeA_iff]
      intro k
      refine ⟨(if k = i then 1 else 0) - if k = j then 1 else 0, ?_⟩
      simp [w, PiLp.single_apply]
    obtain ⟨m, hm⟩ := hx w hwA
    refine ⟨m, ?_⟩
    have hinner : ⟪x, w⟫ =
        (x : EuclideanSpace ℝ (Fin (d + 1))) i - (x : EuclideanSpace ℝ (Fin (d + 1))) j := by
      change ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        EuclideanSpace.single i 1 - EuclideanSpace.single j 1⟫ = _
      rw [inner_sub_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
      simp
    exact hinner ▸ hm
  · intro h y hy
    rw [rootLatticeA_def] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, rfl⟩ := hz
      obtain ⟨m, hm⟩ := h k.castSucc k.succ
      refine ⟨m, ?_⟩
      have hinner : ⟪x, rootLatticeASimpleRoot d k⟫ =
          (x : EuclideanSpace ℝ (Fin (d + 1))) k.castSucc -
            (x : EuclideanSpace ℝ (Fin (d + 1))) k.succ := by
        change ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          EuclideanSpace.single k.castSucc 1 - EuclideanSpace.single k.succ 1⟫ = _
        rw [inner_sub_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
        simp
      exact hinner ▸ hm
    | zero => exact ⟨0, by simp⟩
    | add y₁ y₂ _ _ hy₁ hy₂ =>
      obtain ⟨a, ha⟩ := hy₁
      obtain ⟨b, hb⟩ := hy₂
      exact ⟨a + b, by rw [inner_add_right, ha, hb, Int.cast_add]⟩
    | smul c y₁ _ hy₁ =>
      obtain ⟨a, ha⟩ := hy₁
      exact ⟨c * a, by rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, ha, Int.cast_mul]⟩

/-- The root lattice $A_d$ is contained in the permutohedral lattice $A^*_d$. -/
theorem rootLatticeA_le_permutohedralLattice (d : ℕ) :
    rootLatticeA d ≤ permutohedralLattice d := by
  intro x hx
  rw [mem_permutohedralLattice_iff]
  obtain ⟨m, hm⟩ := Classical.axiomOfChoice (mem_rootLatticeA_iff.1 hx)
  exact fun i j ↦ ⟨m i - m j, by rw [hm i, hm j, Int.cast_sub]⟩

/-- Integer-shift decomposition of $A^*_d$: every `x ∈ permutohedralLattice d` has coordinates
`x_i = m_i - (∑ j, m_j) / (d + 1)` for some integer vector `m : Fin (d + 1) → ℤ`. -/
theorem exists_mem_permutohedralLattice_coords_eq {d : ℕ} {x : zeroSumHyperplane d}
    (hx : x ∈ permutohedralLattice d) :
    ∃ m : Fin (d + 1) → ℤ, ∀ i : Fin (d + 1),
      (x : EuclideanSpace ℝ (Fin (d + 1))) i =
        (m i : ℝ) - (∑ j, (m j : ℝ)) / (d + 1) := by
  choose m hm using fun i ↦ mem_permutohedralLattice_iff.1 hx i 0
  refine ⟨m, fun i ↦ ?_⟩
  have hsum_x : ∑ j, (x : EuclideanSpace ℝ (Fin (d + 1))) j = 0 := sum_coe_zeroSumHyperplane x
  have hsum_m :
      ∑ j, (m j : ℝ) = -(((d : ℝ) + 1) * (x : EuclideanSpace ℝ (Fin (d + 1))) 0) := by
    simp_rw [← hm]
    rw [Finset.sum_sub_distrib, hsum_x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [hsum_m, neg_div, mul_div_cancel_left₀ _ hd, sub_neg_eq_add]
  linarith [hm i]

/-- Every integer vector `m : Fin (d + 1) → ℤ` projects under `Euclidean.meanCenterProj d` into
`Euclidean.permutohedralLattice d`. -/
theorem meanCenterProj_intCast_mem_permutohedralLattice (d : ℕ) (m : Fin (d + 1) → ℤ) :
    meanCenterProj d (WithLp.toLp 2 fun i ↦ (m i : ℝ)) ∈ permutohedralLattice d := by
  rw [mem_permutohedralLattice_iff]
  intro i j
  refine ⟨m i - m j, ?_⟩
  simp only [coe_meanCenterProj_apply, Int.cast_sub]
  ring

private theorem exists_mem_permutohedralLattice_coords_eq_reduced {d : ℕ}
    {x : zeroSumHyperplane d} (hx : x ∈ permutohedralLattice d) :
    ∃ (m : Fin (d + 1) → ℤ) (k : ℤ), 0 ≤ k ∧ k ≤ d ∧ ∑ j, m j = k ∧
      ∀ i : Fin (d + 1),
        (x : EuclideanSpace ℝ (Fin (d + 1))) i = (m i : ℝ) - (k : ℝ) / (d + 1) := by
  obtain ⟨m, hm⟩ := exists_mem_permutohedralLattice_coords_eq hx
  let S : ℤ := ∑ j, m j
  let q : ℤ := S / ((d : ℤ) + 1)
  let k : ℤ := S % ((d : ℤ) + 1)
  have hd_pos : (0 : ℤ) < (d : ℤ) + 1 := by omega
  have hk0 : 0 ≤ k := Int.emod_nonneg S hd_pos.ne'
  have hkd : k ≤ d := by
    have := Int.emod_lt_of_pos S hd_pos
    omega
  have hdiv : ((d : ℤ) + 1) * q + k = S := Int.mul_ediv_add_emod S ((d : ℤ) + 1)
  refine ⟨fun j ↦ m j - q, k, hk0, hkd, ?_, fun i ↦ ?_⟩
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hS : ∑ j, m j = S := rfl
    omega
  · rw [hm i, ← Int.cast_sum]
    have hS : ∑ j, m j = S := rfl
    have hdivR : ((d : ℝ) + 1) * (q : ℝ) + (k : ℝ) = (S : ℝ) := by exact_mod_cast hdiv
    have hdR : (d : ℝ) + 1 ≠ 0 := by positivity
    rw [hS, Int.cast_sub, ← hdivR]
    field_simp
    ring

end PermutohedralLattice

/-! ### 5. Shortest nonzero vectors of $A^*_d$ -/

section ShortestVectors

/-- The `i`-th canonical shortest nonzero vector `v^{(i)}` (`i : Fin (d + 1)`) of
`Euclidean.permutohedralLattice d`, having coordinate `1 - 1 / (d + 1)` at index `i` and
`-1 / (d + 1)` elsewhere. -/
noncomputable def permutohedralLatticeShortestVec (d : ℕ) (i : Fin (d + 1)) :
    permutohedralLattice d :=
  ⟨meanCenterProj d (EuclideanSpace.single i 1), by
    rw [mem_permutohedralLattice_iff]
    intro a b
    refine ⟨(if a = i then 1 else 0) - if b = i then 1 else 0, ?_⟩
    simp only [coe_meanCenterProj_apply, PiLp.single_apply, Int.cast_sub, Int.cast_ite,
      Int.cast_one, Int.cast_zero]
    ring⟩

/-- Definitional unfolding of `Euclidean.permutohedralLatticeShortestVec`. -/
theorem permutohedralLatticeShortestVec_def (d : ℕ) (i : Fin (d + 1)) :
    (permutohedralLatticeShortestVec d i : zeroSumHyperplane d) =
      meanCenterProj d (EuclideanSpace.single i 1) := by
  rfl

/-- Coordinate formula for `Euclidean.permutohedralLatticeShortestVec d i`. -/
@[simp, grind =]
theorem coe_permutohedralLatticeShortestVec_apply (d : ℕ) (i j : Fin (d + 1)) :
    (permutohedralLatticeShortestVec d i : EuclideanSpace ℝ (Fin (d + 1))) j =
      (if j = i then 1 else 0) - 1 / (d + 1 : ℝ) := by
  simp [permutohedralLatticeShortestVec, PiLp.single_apply]

/-- Pairing any `x ∈ Euclidean.zeroSumHyperplane d` with `v^{(i)}` extracts its `i`-th
coordinate. -/
theorem inner_permutohedralLatticeShortestVec (d : ℕ) (i : Fin (d + 1))
    (x : zeroSumHyperplane d) :
    ⟪x, (permutohedralLatticeShortestVec d i : zeroSumHyperplane d)⟫ =
      (x : EuclideanSpace ℝ (Fin (d + 1))) i := by
  change ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
    (permutohedralLatticeShortestVec d i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
    (x : EuclideanSpace ℝ (Fin (d + 1))) i
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    coe_permutohedralLatticeShortestVec_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ j : Fin (d + 1), 1 / ((d : ℝ) + 1) * (x : EuclideanSpace ℝ (Fin (d + 1))) j =
      0 := by
    rw [← Finset.mul_sum, sum_coe_zeroSumHyperplane, mul_zero]
  rw [hsum, sub_zero]

/-- For positive `d`, each canonical shortest vector `v^{(i)}` is nonzero. -/
theorem permutohedralLatticeShortestVec_ne_zero (d : ℕ) [NeZero d] (i : Fin (d + 1)) :
    (permutohedralLatticeShortestVec d i : zeroSumHyperplane d) ≠ 0 := by
  intro h
  have hi := congrArg (fun v : zeroSumHyperplane d ↦
    (v : EuclideanSpace ℝ (Fin (d + 1))) i) h
  simp only [coe_permutohedralLatticeShortestVec_apply, ↓reduceIte, ZeroMemClass.coe_zero,
    PiLp.zero_apply] at hi
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp at hi
  linarith

/-- Squared Euclidean norm of `Euclidean.permutohedralLatticeShortestVec d i` in `ℝ^{d+1}` equals
`d / (d + 1)`. -/
theorem norm_permutohedralLatticeShortestVec_sq (d : ℕ) (i : Fin (d + 1)) :
    ‖(permutohedralLatticeShortestVec d i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      (d : ℝ) / (d + 1) := by
  have hinner := inner_permutohedralLatticeShortestVec d i
    (permutohedralLatticeShortestVec d i : zeroSumHyperplane d)
  change ⟪(permutohedralLatticeShortestVec d i : zeroSumHyperplane d),
    (permutohedralLatticeShortestVec d i : zeroSumHyperplane d)⟫ = _ at hinner
  rw [real_inner_self_eq_norm_sq, coe_permutohedralLatticeShortestVec_apply, ite_eq_left rfl]
    at hinner
  change ‖(permutohedralLatticeShortestVec d i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
    1 - 1 / ((d : ℝ) + 1) at hinner
  rw [hinner]
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Squared norm of `Euclidean.permutohedralLatticeShortestVec d i` in
`Euclidean.zeroSumHyperplane d` equals `d / (d + 1)`. -/
theorem norm_coe_permutohedralLatticeShortestVec_sq (d : ℕ) (i : Fin (d + 1)) :
    ‖(permutohedralLatticeShortestVec d i : zeroSumHyperplane d)‖ ^ 2 = (d : ℝ) / (d + 1) :=
  norm_permutohedralLatticeShortestVec_sq d i

/-- For positive `d`, the canonical shortest vector `v^{(i)}` does not lie in $A_d$. -/
theorem permutohedralLatticeShortestVec_notMem_rootLatticeA (d : ℕ) [NeZero d]
    (i : Fin (d + 1)) :
    (permutohedralLatticeShortestVec d i : zeroSumHyperplane d) ∉ rootLatticeA d := by
  rw [mem_rootLatticeA_iff]
  push Not
  refine ⟨i, fun m hm ↦ ?_⟩
  rw [coe_permutohedralLatticeShortestVec_apply, ite_eq_left rfl] at hm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlt0 : (0 : ℝ) < 1 - 1 / ((d : ℝ) + 1) := by
    rw [sub_pos, div_lt_one (by positivity : (0 : ℝ) < d + 1)]
    linarith
  have hlt1 : 1 - 1 / ((d : ℝ) + 1) < 1 := by
    linarith [show (0 : ℝ) < 1 / ((d : ℝ) + 1) by positivity]
  have hm0 : (0 : ℝ) < m := hm ▸ hlt0
  have hm1 : (m : ℝ) < 1 := hm ▸ hlt1
  have hm0Z : 0 < m := by exact_mod_cast hm0
  have hm1Z : m < 1 := by exact_mod_cast hm1
  omega

/-- For positive `d`, the root lattice $A_d$ is a proper sublattice of $A^*_d$. -/
theorem rootLatticeA_lt_permutohedralLattice (d : ℕ) [NeZero d] :
    rootLatticeA d < permutohedralLattice d :=
  lt_of_le_of_ne (rootLatticeA_le_permutohedralLattice d) fun h ↦
    permutohedralLatticeShortestVec_notMem_rootLatticeA d 0 (by
      rw [h]
      exact (permutohedralLatticeShortestVec d 0).property)

private theorem norm_sq_eq_of_coords_eq {d : ℕ} (x : zeroSumHyperplane d)
    (m : Fin (d + 1) → ℤ) (k : ℤ) (hsum : ∑ j, m j = k)
    (hm : ∀ j, (x : EuclideanSpace ℝ (Fin (d + 1))) j = (m j : ℝ) - (k : ℝ) / (d + 1)) :
    ‖x‖ ^ 2 = (k : ℝ) * ((d : ℝ) + 1 - k) / (d + 1) + ∑ j, (m j : ℝ) * (m j - 1) := by
  change ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = _
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ j : Fin (d + 1),
      ((x : EuclideanSpace ℝ (Fin (d + 1))) j) ^ 2 =
        (m j : ℝ) * (m j - 1) + (1 - 2 * ((k : ℝ) / (d + 1))) * (m j : ℝ) +
          ((k : ℝ) / (d + 1)) ^ 2 := by
    intro j
    rw [hm j]
    ring
  have hsumR : ∑ j, (m j : ℝ) = (k : ℝ) := by
    rw [← Int.cast_sum, hsum]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsumR, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem two_le_norm_sq_of_sum_eq_zero {d : ℕ} {x : zeroSumHyperplane d}
    {m : Fin (d + 1) → ℤ} (hx0 : x ≠ 0) (hsum : ∑ j, m j = 0)
    (hm : ∀ j, (x : EuclideanSpace ℝ (Fin (d + 1))) j = (m j : ℝ)) :
    (2 : ℝ) ≤ ‖x‖ ^ 2 := by
  have hne : ∃ j₀, m j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (Subtype.ext (by ext j; simp [hm j, h j]))
  obtain ⟨j₀, hj₀⟩ := hne
  have hneg_ex : ∃ j₁, m j₁ ≤ -1 := by
    rcases lt_or_gt_of_ne hj₀ with hlt | hgt
    · exact ⟨j₀, by omega⟩
    · by_contra hnonneg
      push Not at hnonneg
      have hge : ∀ j, 0 ≤ m j := fun j ↦ by
        have hlt := hnonneg j
        omega
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hge j).1 hsum j₀
        (Finset.mem_univ j₀)
      omega
  obtain ⟨j₁, hj₁⟩ := hneg_ex
  have hterm_nonneg : ∀ j : Fin (d + 1), (0 : ℝ) ≤ (m j : ℝ) * (m j - 1) := fun j ↦ by
    exact_mod_cast Int.zero_le_mul_sub_one (m j)
  have hj₁_ge : (2 : ℝ) ≤ (m j₁ : ℝ) * (m j₁ - 1) := by
    exact_mod_cast (by nlinarith : (2 : ℤ) ≤ m j₁ * (m j₁ - 1))
  have hnsq := norm_sq_eq_of_coords_eq x m 0 hsum (fun j ↦ by simp [hm j])
  simp only [Int.cast_zero, zero_mul, zero_div, zero_add] at hnsq
  rw [hnsq]
  exact hj₁_ge.trans (Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ j₁))

/-- Every nonzero vector in `Euclidean.permutohedralLattice d` has squared norm at least
`d / (d + 1)`. -/
theorem norm_sq_ge_of_mem_permutohedralLattice {d : ℕ} {x : zeroSumHyperplane d}
    (hx : x ∈ permutohedralLattice d) (hx0 : x ≠ 0) :
    (d : ℝ) / (d + 1) ≤ ‖x‖ ^ 2 := by
  obtain ⟨m, k, hk0, hkd, hsum, hm⟩ := exists_mem_permutohedralLattice_coords_eq_reduced hx
  rcases eq_or_lt_of_le hk0 with rfl | hkpos
  · have h2 : (2 : ℝ) ≤ ‖x‖ ^ 2 :=
      two_le_norm_sq_of_sum_eq_zero hx0 hsum (fun j ↦ by simpa using hm j)
    have hlt1 : (d : ℝ) / (d + 1) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < d + 1)]
      linarith
    linarith
  · have hnsq := norm_sq_eq_of_coords_eq x m k hsum hm
    have hterm_nonneg : (0 : ℝ) ≤ ∑ j, (m j : ℝ) * (m j - 1) :=
      Finset.sum_nonneg fun j _ ↦ by exact_mod_cast Int.zero_le_mul_sub_one (m j)
    have hquad_int : (d : ℤ) ≤ k * ((d : ℤ) + 1 - k) := by
      have hprod : (0 : ℤ) ≤ (k - 1) * ((d : ℤ) - k) := mul_nonneg (by omega) (by omega)
      nlinarith
    have hquad : (d : ℝ) / (d + 1) ≤ (k : ℝ) * ((d : ℝ) + 1 - k) / (d + 1) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hquad_int
    linarith

private theorem exists_unique_one_of_sum_eq_one {d : ℕ} {u : Fin (d + 1) → ℤ}
    (hu01 : ∀ j, u j = 0 ∨ u j = 1) (hsum : ∑ j, u j = 1) :
    ∃ i : Fin (d + 1), ∀ j : Fin (d + 1), u j = if j = i then 1 else 0 := by
  have hunonneg : ∀ j, 0 ≤ u j := fun j ↦ by rcases hu01 j with h | h <;> omega
  have hex : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hsum
  obtain ⟨i, hi⟩ := hex
  have hi1 : u i = 1 := by rcases hu01 i with h | h <;> omega
  refine ⟨i, fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp [hi1]
  · simp only [hji, ↓reduceIte]
    by_contra hj0
    have hj1 : u j = 1 := by rcases hu01 j with h | h <;> omega
    have hle : u i + u j ≤ ∑ r, u r := by
      have hsub : ({i, j} : Finset (Fin (d + 1))) ⊆ Finset.univ := Finset.subset_univ _
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hunonneg r
      rwa [Finset.sum_pair (Ne.symm hji)] at hsum2
    omega

/-- For positive `d`, every vector in `Euclidean.permutohedralLattice d` attaining squared norm
`d / (d + 1)` equals `±v^{(i)}` for some `i : Fin (d + 1)`. -/
theorem eq_plus_minus_shortestVec_of_norm_sq_eq {d : ℕ} [NeZero d] {x : zeroSumHyperplane d}
    (hx : x ∈ permutohedralLattice d) (hnorm : ‖x‖ ^ 2 = (d : ℝ) / (d + 1)) :
    ∃ i : Fin (d + 1),
      x = (permutohedralLatticeShortestVec d i : zeroSumHyperplane d) ∨
        x = -(permutohedralLatticeShortestVec d i : zeroSumHyperplane d) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hnorm
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hpos : (0 : ℝ) < (d : ℝ) / (d + 1) := div_pos hd_pos (by positivity)
    linarith
  obtain ⟨m, k, hk0, hkd, hsum, hm⟩ := exists_mem_permutohedralLattice_coords_eq_reduced hx
  have hkpos : 0 < k := by
    rcases eq_or_lt_of_le hk0 with rfl | hpos
    · have h2 := two_le_norm_sq_of_sum_eq_zero hx0 hsum (fun j ↦ by simpa using hm j)
      have hlt1 : (d : ℝ) / (d + 1) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < d + 1)]
        linarith
      linarith
    · exact hpos
  have hnsq := norm_sq_eq_of_coords_eq x m k hsum hm
  have hterm_nonneg : ∀ j : Fin (d + 1), (0 : ℝ) ≤ (m j : ℝ) * (m j - 1) := fun j ↦ by
    exact_mod_cast Int.zero_le_mul_sub_one (m j)
  have hsum_nonneg : (0 : ℝ) ≤ ∑ j, (m j : ℝ) * (m j - 1) :=
    Finset.sum_nonneg fun j _ ↦ hterm_nonneg j
  have hquad_int : (d : ℤ) ≤ k * ((d : ℤ) + 1 - k) := by
    have hprod : (0 : ℤ) ≤ (k - 1) * ((d : ℤ) - k) := mul_nonneg (by omega) (by omega)
    nlinarith
  have hquad : (d : ℝ) / (d + 1) ≤ (k : ℝ) * ((d : ℝ) + 1 - k) / (d + 1) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hquad_int
  have hsum_zero : ∑ j, (m j : ℝ) * (m j - 1) = 0 := by linarith
  have hquad_eq : (k : ℝ) * ((d : ℝ) + 1 - k) / (d + 1) = (d : ℝ) / (d + 1) := by linarith
  have hm01 : ∀ j, m j = 0 ∨ m j = 1 := by
    intro j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hterm_nonneg r).1 hsum_zero j
      (Finset.mem_univ j)
    have hjZ : m j * (m j - 1) = 0 := by exact_mod_cast hj
    rcases mul_eq_zero.1 hjZ with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  have hk_cases : k = 1 ∨ k = d := by
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have hmul : (k : ℝ) * ((d : ℝ) + 1 - k) = (d : ℝ) := by
      have hmul' := congrArg (· * ((d : ℝ) + 1)) hquad_eq
      field_simp at hmul' ⊢
      linarith
    have hmulZ : k * ((d : ℤ) + 1 - k) = d := by exact_mod_cast hmul
    have hfac : (k - 1) * ((d : ℤ) - k) = 0 := by nlinarith
    rcases mul_eq_zero.1 hfac with h1 | hd_eq
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 hd_eq).symm
  rcases hk_cases with rfl | rfl
  · obtain ⟨i, hi⟩ := exists_unique_one_of_sum_eq_one hm01 hsum
    refine ⟨i, Or.inl (Subtype.ext (by ext j; simp [hm j, hi j]))⟩
  · have hn01 : ∀ j, (1 - m j) = 0 ∨ (1 - m j) = 1 := fun j ↦ by
      rcases hm01 j with h | h <;> omega
    have hnsum : ∑ j, (1 - m j) = 1 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum]
      omega
    obtain ⟨i, hi⟩ := exists_unique_one_of_sum_eq_one hn01 hnsum
    refine ⟨i, Or.inr (Subtype.ext (by
      ext j
      have hij : m j = 1 - if j = i then 1 else 0 := by linarith [hi j]
      simp only [hm j, hij, NegMemClass.coe_neg, PiLp.neg_apply,
        coe_permutohedralLatticeShortestVec_apply, Int.cast_sub, Int.cast_one, Int.cast_ite,
        Int.cast_zero, Int.cast_natCast]
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      split_ifs <;> · field_simp; ring))⟩

end ShortestVectors

/-! ### 6. Orthogonal projection along a shortest vector -/

section ProjectAlongShortestVec

private noncomputable def finCastEuclidean (d : ℕ) [NeZero d] :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1 + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (Nat.sub_add_cancel (NeZero.pos d)).symm)

@[simp]
private theorem finCastEuclidean_apply (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    (j : Fin (d - 1 + 1)) :
    finCastEuclidean d x j = x (Fin.cast (Nat.sub_add_cancel (NeZero.pos d)) j) := by
  rfl

/-- Composite orthogonal projection `T_d ∘ S^i_{d+1} : H_d →ₗ[ℝ] H_{d-1}` deleting the `i`-th
coordinate and projecting along `(1, ..., 1)` onto `H_{d-1}`. -/
noncomputable def projectAlongShortestVec (d : ℕ) [NeZero d] (i : Fin (d + 1)) :
    zeroSumHyperplane d →ₗ[ℝ] zeroSumHyperplane (d - 1) :=
  (meanCenterProj (d - 1)).comp
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (Nat.sub_add_cancel (NeZero.pos d)).symm)).toLinearEquiv.toLinearMap.comp
      ((deleteCoord d i).comp (zeroSumHyperplane d).subtype))

/-- Definitional unfolding of `Euclidean.projectAlongShortestVec`. -/
theorem projectAlongShortestVec_def (d : ℕ) [NeZero d] (i : Fin (d + 1))
    (x : zeroSumHyperplane d) :
    projectAlongShortestVec d i x =
      meanCenterProj (d - 1)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finCongr (Nat.sub_add_cancel (NeZero.pos d)).symm) (deleteCoord d i x.val)) := by
  rfl

/-- Coordinate formula for `Euclidean.projectAlongShortestVec d i x`:
`(T_d ∘ S^i_{d+1})(x)_j = x_{i.succAbove j} + x_i / d`. -/
@[simp, grind =]
theorem coe_projectAlongShortestVec_apply (d : ℕ) [NeZero d] (i : Fin (d + 1))
    (x : zeroSumHyperplane d) (j : Fin (d - 1 + 1)) :
    (projectAlongShortestVec d i x : EuclideanSpace ℝ (Fin (d - 1 + 1))) j =
      (x : EuclideanSpace ℝ (Fin (d + 1)))
        (i.succAbove (Fin.cast (Nat.sub_add_cancel (NeZero.pos d)) j)) +
      (x : EuclideanSpace ℝ (Fin (d + 1))) i / d := by
  have hd : d - 1 + 1 = d := Nat.sub_add_cancel (NeZero.pos d)
  have hsum : ∑ k : Fin (d - 1 + 1), finCastEuclidean d (deleteCoord d i x.val) k =
      -(x : EuclideanSpace ℝ (Fin (d + 1))) i := by
    have heq : ∑ k : Fin (d - 1 + 1), finCastEuclidean d (deleteCoord d i x.val) k =
        ∑ r : Fin d, deleteCoord d i x.val r :=
      Fintype.sum_equiv (finCongr hd) _ _ fun k ↦ rfl
    rw [heq, sum_deleteCoord, sum_coe_zeroSumHyperplane, zero_sub]
  have hd_real : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd
  change (meanCenterProj (d - 1) (finCastEuclidean d (deleteCoord d i x.val)) :
    EuclideanSpace ℝ (Fin (d - 1 + 1))) j = _
  rw [coe_meanCenterProj_apply, finCastEuclidean_apply, deleteCoord_apply, hsum, hd_real]
  ring

/-- `Euclidean.projectAlongShortestVec d i` annihilates the `i`-th shortest vector `v^{(i)}`. -/
@[simp]
theorem projectAlongShortestVec_shortestVec (d : ℕ) [NeZero d] (i : Fin (d + 1)) :
    projectAlongShortestVec d i
      (permutohedralLatticeShortestVec d i : zeroSumHyperplane d) = 0 := by
  ext j
  simp only [coe_projectAlongShortestVec_apply, coe_permutohedralLatticeShortestVec_apply,
    Fin.succAbove_ne, ↓reduceIte, ZeroMemClass.coe_zero, PiLp.zero_apply]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem exists_succAbove_eq {n : ℕ} (i k : Fin (n + 1)) (hki : k ≠ i) :
    ∃ r : Fin n, i.succAbove r = k := by
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · exact ⟨k.castPred (Fin.ne_of_lt (Nat.lt_of_lt_of_le hlt i.le_last)),
      Fin.succAbove_castPred_of_lt i k hlt⟩
  · exact ⟨k.pred (Fin.ne_of_gt (Fin.lt_of_le_of_lt i.zero_le hgt)),
      Fin.succAbove_pred_of_lt i k hgt⟩

/-- The kernel of `Euclidean.projectAlongShortestVec d i` is the line spanned by `v^{(i)}`. -/
theorem ker_projectAlongShortestVec (d : ℕ) [NeZero d] (i : Fin (d + 1)) :
    LinearMap.ker (projectAlongShortestVec d i) =
      Submodule.span ℝ {(permutohedralLatticeShortestVec d i : zeroSumHyperplane d)} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hd : d - 1 + 1 = d := Nat.sub_add_cancel (NeZero.pos d)
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨((d : ℝ) + 1) / d * (x : EuclideanSpace ℝ (Fin (d + 1))) i, ?_⟩
    ext k
    simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul,
      coe_permutohedralLatticeShortestVec_apply]
    rcases eq_or_ne k i with rfl | hki
    · simp only [↓reduceIte]
      field_simp
      ring
    · obtain ⟨r, rfl⟩ := exists_succAbove_eq i k hki
      simp only [Fin.succAbove_ne, ↓reduceIte]
      have hj := congrArg (fun v : zeroSumHyperplane (d - 1) ↦
        (v : EuclideanSpace ℝ (Fin (d - 1 + 1))) (Fin.cast hd.symm r)) hx
      simp only [coe_projectAlongShortestVec_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
        ZeroMemClass.coe_zero, PiLp.zero_apply] at hj
      have hxk : (x : EuclideanSpace ℝ (Fin (d + 1))) (i.succAbove r) =
          -(x : EuclideanSpace ℝ (Fin (d + 1))) i / d := by
        rw [neg_div]
        linarith
      rw [hxk]
      field_simp
      ring
  · rintro ⟨c, rfl⟩
    rw [map_smul, projectAlongShortestVec_shortestVec, smul_zero]

/-- Squared-norm identity for `Euclidean.projectAlongShortestVec d i`:
`‖(T_d ∘ S^i_{d+1})(x)‖² = ‖x‖² - ((d + 1) / d) x_i²`. -/
theorem norm_sq_projectAlongShortestVec (d : ℕ) [NeZero d] (i : Fin (d + 1))
    (x : zeroSumHyperplane d) :
    ‖projectAlongShortestVec d i x‖ ^ 2 =
      ‖x‖ ^ 2 - ((d : ℝ) + 1) / d * (x : EuclideanSpace ℝ (Fin (d + 1))) i ^ 2 := by
  have hd : d - 1 + 1 = d := Nat.sub_add_cancel (NeZero.pos d)
  have hd_real : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd
  have hsum : ∑ k : Fin (d - 1 + 1), finCastEuclidean d (deleteCoord d i x.val) k =
      -(x : EuclideanSpace ℝ (Fin (d + 1))) i := by
    have heq : ∑ k : Fin (d - 1 + 1), finCastEuclidean d (deleteCoord d i x.val) k =
        ∑ r : Fin d, deleteCoord d i x.val r :=
      Fintype.sum_equiv (finCongr hd) _ _ fun k ↦ rfl
    rw [heq, sum_deleteCoord, sum_coe_zeroSumHyperplane, zero_sub]
  change ‖meanCenterProj (d - 1) (finCastEuclidean d (deleteCoord d i x.val))‖ ^ 2 = _
  rw [norm_sq_meanCenterProj, (finCastEuclidean d).norm_map, norm_sq_deleteCoord, hsum, hd_real,
    Submodule.norm_coe]
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp
  ring

/-- `Euclidean.projectAlongShortestVec d i` preserves norms on the orthogonal complement of
`v^{(i)}`. -/
theorem norm_projectAlongShortestVec_of_mem_orthogonal (d : ℕ) [NeZero d] (i : Fin (d + 1))
    {x : zeroSumHyperplane d}
    (hx : x ∈ (ℝ ∙ (permutohedralLatticeShortestVec d i : zeroSumHyperplane d))ᗮ) :
    ‖projectAlongShortestVec d i x‖ = ‖x‖ := by
  have hinner : ⟪x, (permutohedralLatticeShortestVec d i : zeroSumHyperplane d)⟫ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left).1 hx
  rw [inner_permutohedralLatticeShortestVec] at hinner
  have hsq : ‖projectAlongShortestVec d i x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_projectAlongShortestVec, hinner]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Linear isometry equivalence `(ℝ ∙ v^{(i)})ᗮ ≃ₗᵢ[ℝ] H_{d-1}` induced by
`Euclidean.projectAlongShortestVec d i`. -/
noncomputable def projectAlongShortestVecEquiv (d : ℕ) [NeZero d] (i : Fin (d + 1)) :
    (ℝ ∙ (permutohedralLatticeShortestVec d i : zeroSumHyperplane d))ᗮ ≃ₗᵢ[ℝ]
      zeroSumHyperplane (d - 1) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (projectAlongShortestVec d i).comp (Submodule.subtype _)
      norm_map' := fun x ↦ norm_projectAlongShortestVec_of_mem_orthogonal d i x.property }
    fun y ↦ by
      have hd : d - 1 + 1 = d := Nat.sub_add_cancel (NeZero.pos d)
      let tail : Fin d → ℝ := fun r ↦
        (y : EuclideanSpace ℝ (Fin (d - 1 + 1))) (Fin.cast hd.symm r)
      let xFun : Fin (d + 1) → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) i 0 tail
      let xVec : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 xFun
      have hxsum : xVec ∈ zeroSumHyperplane d := by
        rw [mem_zeroSumHyperplane_iff]
        have hsum_ins := Fin.sum_insertNth i (0 : ℝ) tail
        have heq : ∑ r : Fin d, tail r =
            ∑ j : Fin (d - 1 + 1), (y : EuclideanSpace ℝ (Fin (d - 1 + 1))) j :=
          Fintype.sum_equiv (finCongr hd.symm) _ _ fun r ↦ rfl
        change ∑ k : Fin (d + 1), xFun k = 0
        rw [hsum_ins, heq, sum_coe_zeroSumHyperplane, add_zero]
      let x : zeroSumHyperplane d := ⟨xVec, hxsum⟩
      have hx_orth :
          x ∈ (ℝ ∙ (permutohedralLatticeShortestVec d i : zeroSumHyperplane d))ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
          inner_permutohedralLatticeShortestVec]
        exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i 0 tail
      refine ⟨⟨x, hx_orth⟩, ?_⟩
      ext j
      change (projectAlongShortestVec d i x : EuclideanSpace ℝ (Fin (d - 1 + 1))) j =
        (y : EuclideanSpace ℝ (Fin (d - 1 + 1))) j
      rw [coe_projectAlongShortestVec_apply]
      have hxi : (x : EuclideanSpace ℝ (Fin (d + 1))) i = 0 :=
        Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i 0 tail
      have hxsucc : (x : EuclideanSpace ℝ (Fin (d + 1))) (i.succAbove (Fin.cast hd j)) =
          (y : EuclideanSpace ℝ (Fin (d - 1 + 1))) j := by
        change xFun (i.succAbove (Fin.cast hd j)) = _
        dsimp only [xFun]
        rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
        simp [tail]
      rw [hxi, hxsucc, zero_div, add_zero]

/-- Action of `Euclidean.projectAlongShortestVecEquiv d i` on `(ℝ ∙ v^{(i)})ᗮ`. -/
@[simp]
theorem projectAlongShortestVecEquiv_apply (d : ℕ) [NeZero d] (i : Fin (d + 1))
    (x : (ℝ ∙ (permutohedralLatticeShortestVec d i : zeroSumHyperplane d))ᗮ) :
    projectAlongShortestVecEquiv d i x = projectAlongShortestVec d i x := by
  rfl

private theorem map_permutohedralLattice_projectAlongShortestVec_le (d : ℕ) [NeZero d]
    (i : Fin (d + 1)) :
    Submodule.map ((projectAlongShortestVec d i).restrictScalars ℤ) (permutohedralLattice d) ≤
      permutohedralLattice (d - 1) := by
  rintro y ⟨x, hx, rfl⟩
  change x ∈ permutohedralLattice d at hx
  rw [mem_permutohedralLattice_iff] at hx ⊢
  intro j₁ j₂
  have hd : d - 1 + 1 = d := Nat.sub_add_cancel (NeZero.pos d)
  obtain ⟨m, hm⟩ := hx (i.succAbove (Fin.cast hd j₁)) (i.succAbove (Fin.cast hd j₂))
  refine ⟨m, ?_⟩
  simp only [LinearMap.restrictScalars_apply, coe_projectAlongShortestVec_apply]
  linarith

private theorem permutohedralLattice_le_map_rootLatticeA_projectAlongShortestVec (d : ℕ)
    [NeZero d] (i : Fin (d + 1)) :
    permutohedralLattice (d - 1) ≤
      Submodule.map ((projectAlongShortestVec d i).restrictScalars ℤ) (rootLatticeA d) := by
  intro y hy
  have hd : d - 1 + 1 = d := Nat.sub_add_cancel (NeZero.pos d)
  have hd_real : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd
  obtain ⟨m, hm⟩ := exists_mem_permutohedralLattice_coords_eq hy
  let m' : Fin d → ℤ := fun r ↦ m (Fin.cast hd.symm r)
  let S : ℤ := ∑ r : Fin d, m' r
  let n : Fin (d + 1) → ℤ := Fin.insertNth (α := fun _ ↦ ℤ) i (-S) m'
  let xVec : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 fun k ↦ (n k : ℝ)
  have hxsum : xVec ∈ zeroSumHyperplane d := by
    rw [mem_zeroSumHyperplane_iff]
    let tailR : Fin d → ℝ := fun r ↦ (m' r : ℝ)
    have hsum_ins := Fin.sum_insertNth i (-S : ℝ) tailR
    have hcast : (fun k : Fin (d + 1) ↦ (n k : ℝ)) =
        Fin.insertNth (α := fun _ ↦ ℝ) i (-S : ℝ) tailR := by
      ext k
      rcases eq_or_ne k i with rfl | hki
      · simp [n]
      · obtain ⟨r, rfl⟩ := exists_succAbove_eq i k hki
        simp [n, tailR]
    change ∑ k : Fin (d + 1), (n k : ℝ) = 0
    rw [hcast, hsum_ins, ← Int.cast_sum]
    simp [S]
  let x : zeroSumHyperplane d := ⟨xVec, hxsum⟩
  have hxA : x ∈ rootLatticeA d := (mem_rootLatticeA_iff).2 fun k ↦ ⟨n k, rfl⟩
  refine ⟨x, hxA, ?_⟩
  ext j
  simp only [LinearMap.restrictScalars_apply, coe_projectAlongShortestVec_apply]
  have hxi : (x : EuclideanSpace ℝ (Fin (d + 1))) i = (-S : ℝ) := by
    change (n i : ℝ) = (-S : ℝ)
    simp [n]
  have hxsucc : (x : EuclideanSpace ℝ (Fin (d + 1))) (i.succAbove (Fin.cast hd j)) = (m j : ℝ) := by
    change (n (i.succAbove (Fin.cast hd j)) : ℝ) = (m j : ℝ)
    simp [n, m']
  have hS : (S : ℝ) = ∑ k : Fin (d - 1 + 1), (m k : ℝ) := by
    rw [Int.cast_sum]
    exact Fintype.sum_equiv (finCongr hd.symm) _ _ fun r ↦ rfl
  rw [hxsucc, hxi, hS, hm j, hd_real]
  ring

/-- The composite projection `T_d ∘ S^i_{d+1}` maps the root lattice $A_d$ surjectively onto the
permutohedral lattice $A^*_{d-1}$. -/
theorem map_rootLatticeA_projectAlongShortestVec (d : ℕ) [NeZero d] (i : Fin (d + 1)) :
    Submodule.map ((projectAlongShortestVec d i).restrictScalars ℤ) (rootLatticeA d) =
      permutohedralLattice (d - 1) :=
  le_antisymm
    ((Submodule.map_mono (rootLatticeA_le_permutohedralLattice d)).trans
      (map_permutohedralLattice_projectAlongShortestVec_le d i))
    (permutohedralLattice_le_map_rootLatticeA_projectAlongShortestVec d i)

/-- The composite projection `T_d ∘ S^i_{d+1}` maps the permutohedral lattice $A^*_d$ surjectively
onto $A^*_{d-1}$. -/
theorem map_permutohedralLattice_projectAlongShortestVec (d : ℕ) [NeZero d] (i : Fin (d + 1)) :
    Submodule.map ((projectAlongShortestVec d i).restrictScalars ℤ) (permutohedralLattice d) =
      permutohedralLattice (d - 1) :=
  le_antisymm
    (map_permutohedralLattice_projectAlongShortestVec_le d i)
    ((permutohedralLattice_le_map_rootLatticeA_projectAlongShortestVec d i).trans
      (Submodule.map_mono (rootLatticeA_le_permutohedralLattice d)))

end ProjectAlongShortestVec

end Euclidean
