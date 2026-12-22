/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Weighted Orthogonal Projections and Subspace Coercivity

This module develops positive-semidefinite weighted seminorms on real inner product spaces,
weighted sums of orthogonal projections, Rayleigh-quotient subspace coercivity, and
positive-eigenspace duality inequalities, all proved under standard Lean axioms.

## Main declarations

* `ContinuousLinearMap.weightedNormSq`, `ContinuousLinearMap.weightedNorm`: quadratic form
  `⟪x, W x⟫_ℝ` and weighted seminorm `√⟪x, W x⟫_ℝ` associated with `W : H →L[ℝ] H`.
* `ContinuousLinearMap.sq_inner_apply_le_weightedNormSq_mul`,
  `ContinuousLinearMap.apply_eq_zero_iff_weightedNormSq_eq_zero`,
  `ContinuousLinearMap.weightedNorm_eq_zero_iff`: PSD Cauchy--Schwarz and kernel characterization.
* `ContinuousLinearMap.weightedProjSum`, `ContinuousLinearMap.isSymmetric_weightedProjSum`,
  `ContinuousLinearMap.weightedNormSq_weightedProjSum_eq`,
  `ContinuousLinearMap.weightedProjSum_apply_eq_zero_iff`,
  `ContinuousLinearMap.weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup`,
  `ContinuousLinearMap.ker_weightedProjSum_eq_orthogonal_iSup`,
  `ContinuousLinearMap.range_weightedProjSum_eq_iSup`: weighted sums of orthogonal projections and
  their kernel and range characterizations.
* `ContinuousLinearMap.subspaceMinEigenvalue`,
  `ContinuousLinearMap.exists_mem_sphere_inner_eq_subspaceMinEigenvalue`,
  `ContinuousLinearMap.subspaceMinEigenvalue_mul_norm_sq_le`,
  `ContinuousLinearMap.subspaceMinEigenvalue_pos_of_pos_on_ne_zero`,
  `ContinuousLinearMap.subspaceMinEigenvalue_weightedProjSum_pos`: Rayleigh-quotient coercivity.
* `ContinuousLinearMap.weightedNormSq_eq_starProjection`,
  `ContinuousLinearMap.norm_starProjection_sq_le_div_weightedNormSq`,
  `ContinuousLinearMap.abs_inner_le_div_sqrt_mul_weightedNorm`,
  `ContinuousLinearMap.weightedNormSq_weightedProjSum_eq_starProjection`,
  `ContinuousLinearMap.norm_starProjection_iSup_sq_le_div_weightedNormSq`,
  `ContinuousLinearMap.abs_inner_le_div_sqrt_subspaceMinEigenvalue_mul_weightedNorm`,
  `ContinuousLinearMap.exists_weightedProjSum_subspaceMinEigenvalue_pos`: positive-eigenspace
  duality inequalities and `ℝ²` non-vacuity witness.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer, Cham, 2017, DOI: `10.1007/978-3-319-48311-5`.
* Andrzej Cegielski, *Iterative Methods for Fixed Point Problems in Hilbert Spaces*,
  Springer-Verlag, Berlin, 2012, DOI: `10.1007/978-3-642-30901-4`.
* Xuyang Wu, Sindri Magnusson, Mikael Johansson, *Distributed Safe Resource Allocation using
  Barrier Functions*, arXiv:2207.06009 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

section WeightedSeminorm

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic form `x ↦ ⟪x, W x⟫_ℝ` associated with a continuous linear operator `W` on a real
inner product space. -/
@[expose]
def weightedNormSq (W : H →L[ℝ] H) (x : H) : ℝ :=
  ⟪x, W x⟫_ℝ

theorem weightedNormSq_def (W : H →L[ℝ] H) (x : H) : weightedNormSq W x = ⟪x, W x⟫_ℝ :=
  rfl

/-- The weighted seminorm `x ↦ √⟪x, W x⟫_ℝ` associated with a continuous linear operator `W` on a
real inner product space. -/
@[expose]
def weightedNorm (W : H →L[ℝ] H) (x : H) : ℝ :=
  Real.sqrt (weightedNormSq W x)

theorem weightedNorm_def (W : H →L[ℝ] H) (x : H) :
    weightedNorm W x = Real.sqrt (weightedNormSq W x) :=
  rfl

/-- The weighted seminorm is always nonnegative. -/
theorem weightedNorm_nonneg (W : H →L[ℝ] H) (x : H) : 0 ≤ weightedNorm W x :=
  Real.sqrt_nonneg _

/-- Squaring `weightedNorm W x` recovers `weightedNormSq W x` when the quadratic form is
nonnegative at `x`. -/
theorem sq_weightedNorm {W : H →L[ℝ] H} {x : H} (hx : 0 ≤ weightedNormSq W x) :
    weightedNorm W x ^ 2 = weightedNormSq W x :=
  Real.sq_sqrt hx

/-- The weighted quadratic form vanishes at `0`. -/
@[simp, grind =]
theorem weightedNormSq_zero (W : H →L[ℝ] H) : weightedNormSq W 0 = 0 := by
  simp [weightedNormSq_def]

/-- The weighted seminorm vanishes at `0`. -/
@[simp, grind =]
theorem weightedNorm_zero (W : H →L[ℝ] H) : weightedNorm W 0 = 0 := by
  simp [weightedNorm_def]

/-- Scalar homogeneity of degree `2` for the weighted quadratic form. -/
theorem weightedNormSq_smul (W : H →L[ℝ] H) (c : ℝ) (x : H) :
    weightedNormSq W (c • x) = c ^ 2 * weightedNormSq W x := by
  simp only [weightedNormSq_def, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- Absolute homogeneity of the weighted seminorm. -/
theorem weightedNorm_smul (W : H →L[ℝ] H) (c : ℝ) (x : H) :
    weightedNorm W (c • x) = |c| * weightedNorm W x := by
  rw [weightedNorm_def, weightedNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← weightedNorm_def]

/-- Cauchy--Schwarz inequality for the bilinear form `(x, y) ↦ ⟪x, W y⟫_ℝ` of a symmetric positive
semidefinite operator `W`. -/
theorem sq_inner_apply_le_weightedNormSq_mul {W : H →L[ℝ] H} (hSymm : W.IsSymmetric)
    (hPSD : ∀ u, 0 ≤ ⟪u, W u⟫_ℝ) (x y : H) :
    ⟪x, W y⟫_ℝ ^ 2 ≤ weightedNormSq W x * weightedNormSq W y := by
  have hquad : ∀ t : ℝ,
      0 ≤ ⟪y, W y⟫_ℝ * t ^ 2 + 2 * ⟪x, W y⟫_ℝ * t + ⟪x, W x⟫_ℝ := by
    intro t
    have hnonneg := hPSD (x + t • y)
    have hxy : ⟪y, W x⟫_ℝ = ⟪x, W y⟫_ℝ := by
      rw [real_inner_comm, hSymm.apply_clm x y]
    have hexp : ⟪x + t • y, W (x + t • y)⟫_ℝ =
        ⟪y, W y⟫_ℝ * t ^ 2 + 2 * ⟪x, W y⟫_ℝ * t + ⟪x, W x⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hxy]
      ring
    linarith
  simp only [weightedNormSq_def]
  by_cases hy : ⟪y, W y⟫_ℝ = 0
  · have hb : ⟪x, W y⟫_ℝ = 0 := by
      by_contra hne
      have hval := hquad (-(⟪x, W x⟫_ℝ + 1) / (2 * ⟪x, W y⟫_ℝ))
      rw [hy, zero_mul, zero_add] at hval
      have h2ne : 2 * ⟪x, W y⟫_ℝ ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcancel :
          2 * ⟪x, W y⟫_ℝ * (-(⟪x, W x⟫_ℝ + 1) / (2 * ⟪x, W y⟫_ℝ)) = -(⟪x, W x⟫_ℝ + 1) :=
        mul_div_cancel₀ _ h2ne
      linarith
    rw [hb, hy]
    norm_num
  · have hy_pos : 0 < ⟪y, W y⟫_ℝ := lt_of_le_of_ne (hPSD y) (Ne.symm hy)
    have hval := hquad (-⟪x, W y⟫_ℝ / ⟪y, W y⟫_ℝ)
    have hsimp :
        ⟪y, W y⟫_ℝ * (-⟪x, W y⟫_ℝ / ⟪y, W y⟫_ℝ) ^ 2 +
            2 * ⟪x, W y⟫_ℝ * (-⟪x, W y⟫_ℝ / ⟪y, W y⟫_ℝ) + ⟪x, W x⟫_ℝ =
          (⟪x, W x⟫_ℝ * ⟪y, W y⟫_ℝ - ⟪x, W y⟫_ℝ ^ 2) / ⟪y, W y⟫_ℝ := by
      field_simp [hy]
      ring
    rw [hsimp, div_nonneg_iff] at hval
    rcases hval with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

end WeightedSeminorm

section WeightedSeminormNormed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a symmetric positive semidefinite operator `W` on a real inner product space, `W x = 0`
if and only if `weightedNormSq W x = 0`. -/
theorem apply_eq_zero_iff_weightedNormSq_eq_zero {W : H →L[ℝ] H} (hSymm : W.IsSymmetric)
    (hPSD : ∀ u, 0 ≤ ⟪u, W u⟫_ℝ) {x : H} :
    W x = 0 ↔ weightedNormSq W x = 0 := by
  constructor
  · intro hx
    simp [weightedNormSq_def, hx]
  · intro hx
    have hcs := sq_inner_apply_le_weightedNormSq_mul hSymm hPSD x (W x)
    rw [hx, zero_mul] at hcs
    have hinner : ⟪x, W (W x)⟫_ℝ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    rw [← hSymm.apply_clm x (W x)] at hinner
    exact inner_self_eq_zero.mp hinner

/-- For a symmetric positive semidefinite operator `W` on a real inner product space,
`weightedNorm W x = 0` if and only if `W x = 0`. -/
theorem weightedNorm_eq_zero_iff {W : H →L[ℝ] H} (hSymm : W.IsSymmetric)
    (hPSD : ∀ u, 0 ≤ ⟪u, W u⟫_ℝ) {x : H} :
    weightedNorm W x = 0 ↔ W x = 0 := by
  rw [weightedNorm_def, Real.sqrt_eq_zero (show 0 ≤ weightedNormSq W x from hPSD x),
    ← apply_eq_zero_iff_weightedNormSq_eq_zero hSymm hPSD]

end WeightedSeminormNormed

section WeightedProjSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [Fintype ι]

/-- The weighted sum `∑ i, w i • P_{S i}` of orthogonal projections onto a finite family of
subspaces `S i`. -/
@[expose]
def weightedProjSum (w : ι → ℝ) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] : H →L[ℝ] H :=
  ∑ i : ι, w i • (S i).starProjection

theorem weightedProjSum_def (w : ι → ℝ) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] :
    weightedProjSum w S = ∑ i : ι, w i • (S i).starProjection :=
  rfl

@[simp, grind =]
theorem weightedProjSum_apply (w : ι → ℝ) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] (x : H) :
    weightedProjSum w S x = ∑ i : ι, w i • (S i).starProjection x := by
  simp [weightedProjSum_def]

/-- Any real-weighted sum of orthogonal projections is symmetric. -/
theorem isSymmetric_weightedProjSum (w : ι → ℝ) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] :
    (weightedProjSum w S).IsSymmetric := by
  intro u v
  simp only [coe_coe, weightedProjSum_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.inner_starProjection_left_eq_right]

/-- The quadratic form of `weightedProjSum w S` decomposes as the weighted sum of squared norms of
the orthogonal projections. -/
theorem weightedNormSq_weightedProjSum_eq (w : ι → ℝ) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] (x : H) :
    weightedNormSq (weightedProjSum w S) x = ∑ i : ι, w i * ‖(S i).starProjection x‖ ^ 2 := by
  simp only [weightedNormSq_def, weightedProjSum_apply, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj : ⟪x, (S i).starProjection x⟫_ℝ = ‖(S i).starProjection x‖ ^ 2 := by
    have hsub : ⟪x - (S i).starProjection x, (S i).starProjection x⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero x _ ((S i).starProjection_apply_mem x)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at hsub
    exact hsub
  rw [hproj]

/-- A nonnegatively weighted sum of orthogonal projections has a nonnegative quadratic form. -/
theorem weightedNormSq_weightedProjSum_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection] (x : H) :
    0 ≤ weightedNormSq (weightedProjSum w S) x := by
  rw [weightedNormSq_weightedProjSum_eq]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- For strictly positive weights, `weightedProjSum w S x = 0` if and only if every individual
orthogonal projection `(S i).starProjection x` vanishes. -/
theorem weightedProjSum_apply_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection] {x : H} :
    weightedProjSum w S x = 0 ↔ ∀ i, (S i).starProjection x = 0 := by
  have hPSD : ∀ u, 0 ≤ ⟪u, weightedProjSum w S u⟫_ℝ :=
    weightedNormSq_weightedProjSum_nonneg (fun i ↦ (hw i).le) S
  rw [apply_eq_zero_iff_weightedNormSq_eq_zero (isSymmetric_weightedProjSum w S) hPSD,
    weightedNormSq_weightedProjSum_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    have hsq : ‖(S i).starProjection x‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hi).resolve_left (hw i).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h i _
    simp [h i]

/-- For strictly positive weights, `weightedProjSum w S x = 0` if and only if `x` is orthogonal
to the supremum `⨆ i, S i`. -/
theorem weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection] {x : H} :
    weightedProjSum w S x = 0 ↔ x ∈ (⨆ i, S i)ᗮ := by
  rw [weightedProjSum_apply_eq_zero_iff hw, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  exact forall_congr' fun i ↦ Submodule.starProjection_apply_eq_zero_iff (S i)

/-- For strictly positive weights, the kernel of `weightedProjSum w S` equals `(⨆ i, S i)ᗮ`. -/
theorem ker_weightedProjSum_eq_orthogonal_iSup {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection] :
    LinearMap.ker (weightedProjSum w S).toLinearMap = (⨆ i, S i)ᗮ := by
  ext x
  exact weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup hw S

/-- On a finite-dimensional real inner product space, the range of a positively weighted sum of
orthogonal projections equals `⨆ i, S i`. -/
theorem range_weightedProjSum_eq_iSup [FiniteDimensional ℝ H] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection] :
    LinearMap.range (weightedProjSum w S).toLinearMap = ⨆ i, S i := by
  have hsymm : (weightedProjSum w S).toLinearMap.IsSymmetric := isSymmetric_weightedProjSum w S
  have hker := ker_weightedProjSum_eq_orthogonal_iSup hw S
  calc LinearMap.range (weightedProjSum w S).toLinearMap
      = LinearMap.range (weightedProjSum w S).toLinearMap.adjoint := by
        rw [hsymm.adjoint_eq]
    _ = (LinearMap.ker (weightedProjSum w S).toLinearMap)ᗮ :=
        (LinearMap.orthogonal_ker (weightedProjSum w S).toLinearMap).symm
    _ = (⨆ i, S i)ᗮᗮ := by rw [hker]
    _ = ⨆ i, S i := Submodule.orthogonal_orthogonal (⨆ i, S i)

end WeightedProjSum

section SubspaceCoercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The infimum of the Rayleigh quotient `u ↦ ⟪u, W u⟫_ℝ` over unit vectors in a subspace `K`. -/
@[expose]
def subspaceMinEigenvalue (W : H →L[ℝ] H) (K : Submodule ℝ H) : ℝ :=
  sInf ((fun u : H ↦ ⟪u, W u⟫_ℝ) '' ((K : Set H) ∩ Metric.sphere 0 1))

theorem subspaceMinEigenvalue_def (W : H →L[ℝ] H) (K : Submodule ℝ H) :
    subspaceMinEigenvalue W K =
      sInf ((fun u : H ↦ ⟪u, W u⟫_ℝ) '' ((K : Set H) ∩ Metric.sphere 0 1)) :=
  rfl

/-- The intersection of a subspace `K` with the unit sphere is nonempty if and only if `K` is
nontrivial. -/
theorem nonempty_coe_inter_sphere_iff_nontrivial (K : Submodule ℝ H) :
    ((K : Set H) ∩ Metric.sphere (0 : H) 1).Nonempty ↔ Nontrivial K := by
  constructor
  · rintro ⟨u, huK, huS⟩
    rw [Metric.mem_sphere, dist_zero_right] at huS
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at huS
    exact ⟨⟨⟨u, huK⟩, 0, fun h ↦ hu0 (congrArg Subtype.val h)⟩⟩
  · intro hN
    obtain ⟨⟨v, hvK⟩, hv0⟩ := exists_ne (0 : K)
    have hv' : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    refine ⟨‖v‖⁻¹ • v, K.smul_mem ‖v‖⁻¹ hvK, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]

/-- In a finite-dimensional real inner product space, the unit sphere of any subspace `K` is
compact. -/
theorem isCompact_coe_inter_sphere [FiniteDimensional ℝ H] (K : Submodule ℝ H) :
    IsCompact ((K : Set H) ∩ Metric.sphere (0 : H) 1) :=
  (isCompact_sphere (0 : H) 1).inter_left K.isClosed_of_finiteDimensional

/-- In a finite-dimensional real inner product space, the infimum `subspaceMinEigenvalue W K` is
attained at a unit vector in any nontrivial subspace `K`. -/
theorem exists_mem_sphere_inner_eq_subspaceMinEigenvalue [FiniteDimensional ℝ H]
    (W : H →L[ℝ] H) (K : Submodule ℝ H) [Nontrivial K] :
    ∃ u ∈ K, ‖u‖ = 1 ∧ ⟪u, W u⟫_ℝ = subspaceMinEigenvalue W K := by
  have hcomp : IsCompact ((K : Set H) ∩ Metric.sphere (0 : H) 1) :=
    isCompact_coe_inter_sphere K
  have hne : ((K : Set H) ∩ Metric.sphere (0 : H) 1).Nonempty :=
    (nonempty_coe_inter_sphere_iff_nontrivial K).mpr inferInstance
  have hcont : Continuous (fun u : H ↦ ⟪u, W u⟫_ℝ) := continuous_id.inner W.continuous
  have hmem :
      subspaceMinEigenvalue W K ∈
        (fun u : H ↦ ⟪u, W u⟫_ℝ) '' ((K : Set H) ∩ Metric.sphere 0 1) :=
    (hcomp.image hcont).sInf_mem (hne.image _)
  rcases hmem with ⟨u, ⟨huK, huS⟩, hu_eq⟩
  rw [Metric.mem_sphere, dist_zero_right] at huS
  exact ⟨u, huK, huS, hu_eq⟩

/-- Subspace coercivity inequality: every vector `u ∈ K` satisfies
`subspaceMinEigenvalue W K * ‖u‖ ^ 2 ≤ ⟪u, W u⟫_ℝ`. -/
theorem subspaceMinEigenvalue_mul_norm_sq_le [FiniteDimensional ℝ H] (W : H →L[ℝ] H)
    (K : Submodule ℝ H) {u : H} (hu : u ∈ K) :
    subspaceMinEigenvalue W K * ‖u‖ ^ 2 ≤ ⟪u, W u⟫_ℝ := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hcomp : IsCompact ((K : Set H) ∩ Metric.sphere (0 : H) 1) :=
      isCompact_coe_inter_sphere K
    have hcont : Continuous (fun v : H ↦ ⟪v, W v⟫_ℝ) := continuous_id.inner W.continuous
    have hbdd :
        BddBelow ((fun v : H ↦ ⟪v, W v⟫_ℝ) '' ((K : Set H) ∩ Metric.sphere 0 1)) :=
      (hcomp.image hcont).bddBelow
    set v : H := ‖u‖⁻¹ • u
    have hvK : v ∈ K := K.smul_mem ‖u‖⁻¹ hu
    have hvS : v ∈ Metric.sphere (0 : H) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm_pos.ne']
    have hle : subspaceMinEigenvalue W K ≤ ⟪v, W v⟫_ℝ :=
      csInf_le hbdd ⟨v, ⟨hvK, hvS⟩, rfl⟩
    have hv_quad : ⟪v, W v⟫_ℝ = (‖u‖⁻¹) ^ 2 * ⟪u, W u⟫_ℝ :=
      weightedNormSq_smul W ‖u‖⁻¹ u
    rw [hv_quad] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u‖)
    have hcancel : (‖u‖⁻¹) ^ 2 * ⟪u, W u⟫_ℝ * ‖u‖ ^ 2 = ⟪u, W u⟫_ℝ := by
      field_simp [hnorm_pos.ne']
    linarith

/-- If `⟪u, W u⟫_ℝ > 0` for every nonzero `u ∈ K` in a nontrivial subspace `K` of a
finite-dimensional real inner product space, then `0 < subspaceMinEigenvalue W K`. -/
theorem subspaceMinEigenvalue_pos_of_pos_on_ne_zero [FiniteDimensional ℝ H] (W : H →L[ℝ] H)
    (K : Submodule ℝ H) [Nontrivial K] (hpos : ∀ u ∈ K, u ≠ 0 → 0 < ⟪u, W u⟫_ℝ) :
    0 < subspaceMinEigenvalue W K := by
  obtain ⟨u, huK, hu_norm, hu_eq⟩ := exists_mem_sphere_inner_eq_subspaceMinEigenvalue W K
  rw [← hu_eq]
  exact hpos u huK (fun h ↦ by simp [h] at hu_norm)

/-- On a finite-dimensional real inner product space, a positively weighted sum of orthogonal
projections has strictly positive minimum Rayleigh quotient on `⨆ i, S i` whenever `⨆ i, S i`
is nontrivial. -/
theorem subspaceMinEigenvalue_weightedProjSum_pos [FiniteDimensional ℝ H] {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] [Nontrivial ↥(⨆ i, S i)] :
    0 < subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i) := by
  refine subspaceMinEigenvalue_pos_of_pos_on_ne_zero (weightedProjSum w S) (⨆ i, S i)
    fun u hu hu0 ↦ ?_
  have hnonneg : 0 ≤ ⟪u, weightedProjSum w S u⟫_ℝ :=
    weightedNormSq_weightedProjSum_nonneg (fun i ↦ (hw i).le) S u
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hPSD : ∀ v, 0 ≤ ⟪v, weightedProjSum w S v⟫_ℝ :=
    weightedNormSq_weightedProjSum_nonneg (fun i ↦ (hw i).le) S
  have hWu : weightedProjSum w S u = 0 :=
    (apply_eq_zero_iff_weightedNormSq_eq_zero (isSymmetric_weightedProjSum w S) hPSD).mpr
      hzero.symm
  have hu_orth : u ∈ (⨆ i, S i)ᗮ :=
    (weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup hw S).mp hWu
  exact hu0 (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hu hu_orth))

end SubspaceCoercivity

section DualityInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If a symmetric operator `W` vanishes on `Kᗮ`, then its quadratic form depends only on the
orthogonal projection onto `K`. -/
theorem weightedNormSq_eq_starProjection {W : H →L[ℝ] H} {K : Submodule ℝ H}
    [K.HasOrthogonalProjection] (hSymm : W.IsSymmetric) (hKer : ∀ u ∈ Kᗮ, W u = 0) (g : H) :
    weightedNormSq W g = weightedNormSq W (K.starProjection g) := by
  set p : H := K.starProjection g
  set q : H := g - p
  have hWq : W q = 0 := hKer q (K.sub_starProjection_mem_orthogonal g)
  have hg : g = p + q := (add_sub_cancel p g).symm
  have hWg : W g = W p := by
    rw [hg, map_add, hWq, add_zero]
  have hqWp : ⟪q, W p⟫_ℝ = 0 := by
    rw [← hSymm.apply_clm q p, hWq, inner_zero_left]
  simp only [weightedNormSq_def]
  conv_lhs => rw [hWg, hg]
  rw [inner_add_left, hqWp, add_zero]

/-- Elementary squared-norm bound on `K.starProjection g` in terms of `weightedNormSq W g` and a
subspace coercivity constant `lam > 0`. -/
theorem norm_starProjection_sq_le_div_weightedNormSq {W : H →L[ℝ] H} {K : Submodule ℝ H}
    [K.HasOrthogonalProjection] (hSymm : W.IsSymmetric) (hKer : ∀ u ∈ Kᗮ, W u = 0)
    {lam : ℝ} (hlam : 0 < lam) (hCoerc : ∀ v ∈ K, lam * ‖v‖ ^ 2 ≤ ⟪v, W v⟫_ℝ) (g : H) :
    ‖K.starProjection g‖ ^ 2 ≤ weightedNormSq W g / lam := by
  rw [le_div_iff₀ hlam, mul_comm, weightedNormSq_eq_starProjection hSymm hKer g]
  exact hCoerc (K.starProjection g) (K.starProjection_apply_mem g)

/-- Positive-eigenspace duality inequality: for every `u ∈ K`,
`|⟪g, u⟫_ℝ| ≤ (‖u‖ / √lam) * weightedNorm W g`. -/
theorem abs_inner_le_div_sqrt_mul_weightedNorm {W : H →L[ℝ] H} {K : Submodule ℝ H}
    [K.HasOrthogonalProjection] (hSymm : W.IsSymmetric) (hKer : ∀ u ∈ Kᗮ, W u = 0)
    {lam : ℝ} (hlam : 0 < lam) (hCoerc : ∀ v ∈ K, lam * ‖v‖ ^ 2 ≤ ⟪v, W v⟫_ℝ) (g : H)
    {u : H} (hu : u ∈ K) :
    |⟪g, u⟫_ℝ| ≤ (‖u‖ / Real.sqrt lam) * weightedNorm W g := by
  have hinner : ⟪g, u⟫_ℝ = ⟪K.starProjection g, u⟫_ℝ := by
    have hsub : ⟪g - K.starProjection g, u⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero g u hu
    rw [inner_sub_left] at hsub
    linarith
  have hsq : ‖K.starProjection g‖ ^ 2 ≤ weightedNormSq W g / lam :=
    norm_starProjection_sq_le_div_weightedNormSq hSymm hKer hlam hCoerc g
  have hw_nonneg : 0 ≤ weightedNormSq W g := by
    rw [weightedNormSq_eq_starProjection hSymm hKer g]
    exact le_trans (mul_nonneg hlam.le (sq_nonneg _))
      (hCoerc (K.starProjection g) (K.starProjection_apply_mem g))
  have hproj_le : ‖K.starProjection g‖ ≤ weightedNorm W g / Real.sqrt lam := by
    calc ‖K.starProjection g‖
        = Real.sqrt (‖K.starProjection g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (weightedNormSq W g / lam) := Real.sqrt_le_sqrt hsq
      _ = weightedNorm W g / Real.sqrt lam := by
          rw [Real.sqrt_div hw_nonneg, weightedNorm_def]
  calc |⟪g, u⟫_ℝ|
      = |⟪K.starProjection g, u⟫_ℝ| := by rw [hinner]
    _ ≤ ‖K.starProjection g‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ (weightedNorm W g / Real.sqrt lam) * ‖u‖ :=
        mul_le_mul_of_nonneg_right hproj_le (norm_nonneg u)
    _ = (‖u‖ / Real.sqrt lam) * weightedNorm W g := by ring

/-- Specialization of `weightedNormSq_eq_starProjection` to a positively weighted sum of
orthogonal projections on `K = ⨆ i, S i`. -/
theorem weightedNormSq_weightedProjSum_eq_starProjection {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection]
    [(⨆ i, S i).HasOrthogonalProjection] (g : H) :
    weightedNormSq (weightedProjSum w S) g =
      weightedNormSq (weightedProjSum w S) ((⨆ i, S i).starProjection g) :=
  weightedNormSq_eq_starProjection (isSymmetric_weightedProjSum w S)
    (fun _ hu ↦ (weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup hw S).mpr hu) g

/-- Specialization of `norm_starProjection_sq_le_div_weightedNormSq` to `weightedProjSum w S` on
`⨆ i, S i` with `lam = subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i)`. -/
theorem norm_starProjection_iSup_sq_le_div_weightedNormSq [FiniteDimensional ℝ H] {ι : Type*}
    [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] [Nontrivial ↥(⨆ i, S i)] (g : H) :
    ‖(⨆ i, S i).starProjection g‖ ^ 2 ≤
      weightedNormSq (weightedProjSum w S) g /
        subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i) :=
  norm_starProjection_sq_le_div_weightedNormSq (isSymmetric_weightedProjSum w S)
    (fun _ hu ↦ (weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup hw S).mpr hu)
    (subspaceMinEigenvalue_weightedProjSum_pos hw S)
    (fun _ hv ↦ subspaceMinEigenvalue_mul_norm_sq_le (weightedProjSum w S) (⨆ i, S i) hv) g

/-- Specialization of `abs_inner_le_div_sqrt_mul_weightedNorm` to `weightedProjSum w S` on
`⨆ i, S i` with `lam = subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i)`. -/
theorem abs_inner_le_div_sqrt_subspaceMinEigenvalue_mul_weightedNorm [FiniteDimensional ℝ H]
    {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] [Nontrivial ↥(⨆ i, S i)] (g : H) {u : H}
    (hu : u ∈ ⨆ i, S i) :
    |⟪g, u⟫_ℝ| ≤
      (‖u‖ / Real.sqrt (subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i))) *
        weightedNorm (weightedProjSum w S) g :=
  abs_inner_le_div_sqrt_mul_weightedNorm (isSymmetric_weightedProjSum w S)
    (fun _ hu' ↦ (weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup hw S).mpr hu')
    (subspaceMinEigenvalue_weightedProjSum_pos hw S)
    (fun _ hv ↦ subspaceMinEigenvalue_mul_norm_sq_le (weightedProjSum w S) (⨆ i, S i) hv) g hu

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the positively weighted sum of coordinate
projections has a nontrivial supremum subspace and strictly positive minimum Rayleigh quotient. -/
theorem exists_weightedProjSum_subspaceMinEigenvalue_pos :
    ∃ (w : Fin 2 → ℝ) (S : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i, 0 < w i) ∧ Nontrivial ↥(⨆ i, S i) ∧
        0 < subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i) := by
  let S : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)}
  have hnt : Nontrivial ↥(⨆ i, S i) := by
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ ⨆ i, S i :=
      le_iSup S 0 (Submodule.subset_span (Set.mem_singleton _))
    have hne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
      intro h
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      simp at h0
    refine ⟨⟨⟨EuclideanSpace.single 0 1, hmem⟩, 0, ?_⟩⟩
    intro h
    exact hne (congrArg Subtype.val h)
  refine ⟨fun _ ↦ 1, S, fun _ ↦ one_pos, hnt,
    subspaceMinEigenvalue_weightedProjSum_pos (fun _ ↦ one_pos) S⟩

end DualityInequalities

end ContinuousLinearMap
