/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Lindblad
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Convex.Extreme

import PaperLib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Geometry and Extreme Points of the Quantum Density-Matrix Set

Convex geometry, compactness, spectral decomposition, and extreme-point characterization of the set
`Matrix.HermFrobenius.densityStateSet ι` of complex finite-dimensional density matrices inside the
real Hermitian Frobenius Hilbert space `Matrix.HermFrobenius ι`, together with a canonical
orthonormal-basis bridge to `QuantumInformation.IsDensityOperator` on finite-dimensional complex
inner product spaces and concrete `Fin 2` qubit witnesses.

## Main declarations

- State set & geometry: `Matrix.HermFrobenius.densityStateSet`, `densityStateSet_def`,
  `mem_densityStateSet_iff`, `posSemidef_of_mem_densityStateSet`,
  `trace_eq_one_of_mem_densityStateSet`, `mem_hermPsdCone_of_mem_densityStateSet`,
  `norm_sq_eq_purity`, `norm_le_one_of_mem_densityStateSet`, `densityStateSet_subset_closedBall`,
  `nonempty_of_mem_densityStateSet`, `nonempty_densityStateSet_iff`, `nonempty_densityStateSet`,
  `convex_densityStateSet`, `isClosed_densityStateSet`, `isCompact_densityStateSet`.
- Pure states & norm/purity extremality: `toMatrix_outerSelf_eq_pureStateDensity`,
  `outerSelf_eq_ofIsHermitian_pureStateDensity`, `trace_outerSelf`, `purity_outerSelf`,
  `norm_outerSelf`, `outerSelf_mem_densityStateSet_iff`, `continuous_outerSelf`,
  `purity_eq_one_iff_eq_outerSelf`, `norm_eq_one_iff_eq_outerSelf`.
- Spectral decomposition & extreme points: `eq_sum_eigenvalues_smul_outerSelf`,
  `eigenvalues_nonneg_and_sum_eq_one_of_mem_densityStateSet`,
  `mem_convexHull_outerSelf_of_mem_densityStateSet`,
  `convexHull_outerSelf_sphere_eq_densityStateSet`, `extremePoints_densityStateSet`,
  `extremePoints_densityStateSet_eq_inter_sphere`, `isCompact_extremePoints_densityStateSet`,
  `convexHull_extremePoints_densityStateSet`.
- Hilbert-space `OrthonormalBasis` bridge: `toLinearMap`, `toLinearMap_def`, `toLinearMap_apply`,
  `inner_basis_toLinearMap`, `toLinearMap_injective`, `isSymmetric_toLinearMap`,
  `conj_toLinearMap_eq_toEuclideanLin`, `conj_eq_toEuclideanLin_matrixOf`, `toLinearMap_outerSelf`,
  `toLinearMap_outerSelf_repr`, `ofIsSymmetric`, `ofIsSymmetric_def`, `toMatrix_ofIsSymmetric`,
  `toMatrix_ofIsSymmetric_apply`, `toLinearMap_ofIsSymmetric`, `ofIsSymmetric_toLinearMap`,
  `ofIsSymmetric_rankOne`, `toContinuousLinearMap`, `toContinuousLinearMap_def`,
  `toContinuousLinearMap_apply`, `coe_toContinuousLinearMap`, `toContinuousLinearMap_injective`,
  `toContinuousLinearMap_outerSelf_repr`, `isDensityMatrix_matrixOf_iff_isDensityOperator`,
  `isDensityOperator_toLinearMap_iff`, `ofIsSymmetric_mem_densityStateSet_iff`,
  `isDensityOperator_iff_exists_mem_densityStateSet`, `isDensityOperator_toContinuousLinearMap_iff`,
  `image_toLinearMap_densityStateSet`, `image_toContinuousLinearMap_densityStateSet`,
  `convex_setOf_isDensityOperator`, `extremePoints_setOf_isDensityOperator`,
  `convexHull_extremePoints_setOf_isDensityOperator`, `convex_setOf_isDensityOperatorCLM`,
  `isCompact_setOf_isDensityOperatorCLM`, `isClosed_setOf_isDensityOperatorCLM`,
  `extremePoints_setOf_isDensityOperatorCLM`, `isCompact_extremePoints_setOf_isDensityOperatorCLM`,
  `convexHull_extremePoints_setOf_isDensityOperatorCLM`.
- Concrete `Fin 2` witnesses: `isHermitian_two_inv_smul_one_fin_two`,
  `maximallyMixed_mem_densityStateSet_fin_two`, `maximallyMixed_not_mem_extremePoints_fin_two`,
  `outerSelf_single_mem_extremePoints_fin_two`, `outerSelf_single_zero_ne_one_fin_two`,
  `qubit_extreme_and_mixed_witness_fin_two`.

## References

* Christopher Langrenez, Stephan De Bièvre, David R. M. Arvidsson-Shukur, *Convex roofs
  witnessing Kirkwood-Dirac nonpositivity*, arXiv:2407.04558 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix.HermFrobenius

/-! ### 1. The Density-Matrix State Set and Elementary Geometry -/

section DensityStateSet

/-- The set of complex density matrices embedded in `Matrix.HermFrobenius ι`: positive
semidefinite Hermitian matrices of trace `1`. -/
@[expose] def densityStateSet (ι : Type*) [Fintype ι] : Set (HermFrobenius ι) :=
  {X | X.toMatrix.IsDensityMatrix}

/-- Definitional expansion of `Matrix.HermFrobenius.densityStateSet`. -/
lemma densityStateSet_def (ι : Type*) [Fintype ι] :
    densityStateSet ι = {X | X.toMatrix.IsDensityMatrix} := rfl

section

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `Matrix.HermFrobenius.densityStateSet`. -/
@[simp, grind =]
lemma mem_densityStateSet_iff {X : HermFrobenius ι} :
    X ∈ densityStateSet ι ↔ X.toMatrix.IsDensityMatrix := Iff.rfl

/-- Every element of `densityStateSet ι` has a positive semidefinite underlying matrix. -/
lemma posSemidef_of_mem_densityStateSet {X : HermFrobenius ι} (hX : X ∈ densityStateSet ι) :
    X.toMatrix.PosSemidef := hX.posSemidef

/-- Every element of `densityStateSet ι` has unit trace. -/
lemma trace_eq_one_of_mem_densityStateSet {X : HermFrobenius ι} (hX : X ∈ densityStateSet ι) :
    X.toMatrix.trace = 1 := hX.trace

/-- Every element of `densityStateSet ι` lies in the Hermitian PSD proper cone. -/
lemma mem_hermPsdCone_of_mem_densityStateSet {X : HermFrobenius ι} (hX : X ∈ densityStateSet ι) :
    X ∈ ProperCone.hermPsdCone ι := hX.posSemidef

/-- The squared Frobenius norm of `X : HermFrobenius ι` equals its matrix purity `Tr (X^2)`. -/
theorem norm_sq_eq_purity (X : HermFrobenius ι) : ‖X‖ ^ 2 = X.toMatrix.purity := by
  rw [norm_sq_eq_re_trace_sq, Matrix.purity_def, RCLike.re_to_complex]

/-- Every density state `X ∈ densityStateSet ι` has Frobenius norm at most `1`. -/
theorem norm_le_one_of_mem_densityStateSet {X : HermFrobenius ι} (hX : X ∈ densityStateSet ι) :
    ‖X‖ ≤ 1 := by
  refine (sq_le_sq₀ (norm_nonneg X) zero_le_one).mp ?_
  rw [norm_sq_eq_purity, one_pow]
  exact hX.purity_le_one

/-- Existence of a density state forces the index type `ι` to be nonempty. -/
theorem nonempty_of_mem_densityStateSet {X : HermFrobenius ι} (hX : X ∈ densityStateSet ι) :
    Nonempty ι := hX.nonempty

end

/-- `densityStateSet ι` is contained in the closed unit Frobenius ball centered at `0`. -/
theorem densityStateSet_subset_closedBall (ι : Type*) [Fintype ι] :
    densityStateSet ι ⊆ Metric.closedBall (0 : HermFrobenius ι) 1 := fun _ hX ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_one_of_mem_densityStateSet hX

/-- `densityStateSet ι` is nonempty if and only if `ι` is nonempty. -/
theorem nonempty_densityStateSet_iff (ι : Type*) [Fintype ι] :
    (densityStateSet ι).Nonempty ↔ Nonempty ι := by
  classical
  refine ⟨fun ⟨_, hX⟩ ↦ hX.nonempty, fun ⟨i₀⟩ ↦ ⟨outerSelf (EuclideanSpace.single i₀ (1 : ℂ)), ?_⟩⟩
  rw [mem_densityStateSet_iff, toMatrix_outerSelf]
  have hp : Matrix.vecMulVec (EuclideanSpace.single i₀ (1 : ℂ)).ofLp
      (star (EuclideanSpace.single i₀ (1 : ℂ)).ofLp) =
      Matrix.pureStateDensity (EuclideanSpace.single i₀ (1 : ℂ)) := by ext i j; rfl
  rw [hp]
  exact Matrix.isDensityMatrix_pureStateDensity (by simp)

/-- On any nonempty finite index type `ι`, `densityStateSet ι` is nonempty. -/
theorem nonempty_densityStateSet (ι : Type*) [Fintype ι] [Nonempty ι] :
    (densityStateSet ι).Nonempty := (nonempty_densityStateSet_iff ι).mpr inferInstance

/-- `densityStateSet ι` is a convex subset of `Matrix.HermFrobenius ι`. -/
theorem convex_densityStateSet (ι : Type*) [Fintype ι] : Convex ℝ (densityStateSet ι) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_densityStateSet_iff] at hX hY ⊢
  rw [map_add, map_smul, map_smul]
  exact Matrix.convex_setOf_isDensityMatrix hX hY ha hb hab

/-- `densityStateSet ι` is closed in `Matrix.HermFrobenius ι`. -/
theorem isClosed_densityStateSet (ι : Type*) [Fintype ι] : IsClosed (densityStateSet ι) := by
  have heq : densityStateSet ι =
      (ProperCone.hermPsdCone ι : Set (HermFrobenius ι)) ∩ {X | X.toMatrix.trace = 1} := by
    ext X
    rw [mem_densityStateSet_iff, Matrix.isDensityMatrix_iff, Set.mem_inter_iff,
      SetLike.mem_coe, ProperCone.mem_hermPsdCone_iff, Set.mem_ofPred_eq]
  rw [heq]
  have htr : Continuous fun X : HermFrobenius ι ↦ X.toMatrix.trace :=
    (Matrix.traceLinearMap ι ℂ ℂ).continuous_of_finiteDimensional.comp continuous_toMatrix
  exact (ProperCone.hermPsdCone ι).isClosed.inter (isClosed_eq htr continuous_const)

/-- `densityStateSet ι` is compact in `Matrix.HermFrobenius ι`. -/
theorem isCompact_densityStateSet (ι : Type*) [Fintype ι] : IsCompact (densityStateSet ι) :=
  (isCompact_closedBall (0 : HermFrobenius ι) 1).of_isClosed_subset
    (isClosed_densityStateSet ι) (densityStateSet_subset_closedBall ι)

end DensityStateSet

/-! ### 2. Rank-One Pure States and Norm / Purity Extremality -/

section PureStatesAndNorm

variable {ι : Type*}

/-- The underlying matrix of `outerSelf ψ` is `Matrix.pureStateDensity ψ`. -/
theorem toMatrix_outerSelf_eq_pureStateDensity (ψ : EuclideanSpace ℂ ι) :
    (outerSelf ψ).toMatrix = Matrix.pureStateDensity ψ := by ext i j; rfl

/-- `outerSelf ψ` equals `ofIsHermitian (Matrix.pureStateDensity ψ) ...`. -/
theorem outerSelf_eq_ofIsHermitian_pureStateDensity (ψ : EuclideanSpace ℂ ι) :
    outerSelf ψ =
      ofIsHermitian (Matrix.pureStateDensity ψ) (Matrix.pureStateDensity_isHermitian ψ) := by
  ext i j; rfl

/-- `outerSelf : EuclideanSpace ℂ ι → HermFrobenius ι` is continuous. -/
theorem continuous_outerSelf (ι : Type*) [Fintype ι] : Continuous (outerSelf (n := ι)) := by
  let e := LinearEquiv.ofInjective (toMatrix (n := ι)) toMatrix_injective
  have : FiniteDimensional ℝ (LinearMap.range (toMatrix (n := ι))) := e.finiteDimensional
  have hcoord : ∀ k : ι, Continuous fun ψ : EuclideanSpace ℂ ι ↦ ψ.ofLp k := fun k ↦
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℂ)
  have hsub : Continuous fun ψ : EuclideanSpace ℂ ι ↦
      (⟨(outerSelf ψ).toMatrix, ⟨outerSelf ψ, rfl⟩⟩ : LinearMap.range (toMatrix (n := ι))) :=
    Continuous.subtype_mk
      (continuous_pi fun i ↦ continuous_pi fun j ↦ (hcoord i).mul (hcoord j).star) _
  have heq : (fun ψ : EuclideanSpace ℂ ι ↦
      e.symm ⟨(outerSelf ψ).toMatrix, ⟨outerSelf ψ, rfl⟩⟩) = outerSelf :=
    funext fun ψ ↦ e.symm_apply_apply (outerSelf ψ)
  exact heq ▸ e.symm.toLinearMap.continuous_of_finiteDimensional.comp hsub

variable [Fintype ι]

/-- The trace of `(outerSelf ψ).toMatrix` is `(‖ψ‖ ^ 2 : ℝ)` coerced to `ℂ`. -/
theorem trace_outerSelf (ψ : EuclideanSpace ℂ ι) :
    (outerSelf ψ).toMatrix.trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [toMatrix_outerSelf_eq_pureStateDensity]
  simpa using Matrix.trace_pureStateDensity (𝕜 := ℂ) ψ

/-- The purity of `(outerSelf ψ).toMatrix` equals `‖ψ‖ ^ 4`. -/
theorem purity_outerSelf (ψ : EuclideanSpace ℂ ι) :
    (outerSelf ψ).toMatrix.purity = ‖ψ‖ ^ 4 := by
  rw [toMatrix_outerSelf_eq_pureStateDensity, Matrix.purity_pureStateDensity]

/-- The Frobenius norm of `outerSelf ψ` equals `‖ψ‖ ^ 2`. -/
@[simp, grind =]
theorem norm_outerSelf (ψ : EuclideanSpace ℂ ι) : ‖outerSelf ψ‖ = ‖ψ‖ ^ 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
  rw [norm_sq_eq_purity, purity_outerSelf]
  ring

/-- A rank-one outer product `outerSelf ψ` lies in `densityStateSet ι` iff `‖ψ‖ = 1`. -/
theorem outerSelf_mem_densityStateSet_iff (ψ : EuclideanSpace ℂ ι) :
    outerSelf ψ ∈ densityStateSet ι ↔ ‖ψ‖ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htr := trace_eq_one_of_mem_densityStateSet h
    rw [trace_outerSelf] at htr
    have hsq : ‖ψ‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using htr)
    exact (sq_eq_sq₀ (norm_nonneg ψ) zero_le_one).mp (by simpa using hsq)
  · rw [mem_densityStateSet_iff, toMatrix_outerSelf_eq_pureStateDensity]
    exact Matrix.isDensityMatrix_pureStateDensity h

private lemma spectral_one_of_purity_one [DecidableEq ι] {X : HermFrobenius ι}
    (hX : X ∈ densityStateSet ι) (hp : X.toMatrix.purity = 1) :
    ∃ k₀ : ι, X.isHermitian_toMatrix.eigenvalues k₀ = 1 ∧
      ∀ k : ι, k ≠ k₀ → X.isHermitian_toMatrix.eigenvalues k = 0 := by
  set hXh := X.isHermitian_toMatrix
  set w := hXh.eigenvalues
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ hX.posSemidef.eigenvalues_nonneg k
  have hw_sum : ∑ k, w k = 1 := by
    have htr := hXh.trace_eq_sum_eigenvalues
    rw [hX.trace] at htr
    simpa [Complex.ofReal_re] using (congrArg Complex.re htr).symm
  have hw_sq : ∑ k, w k ^ 2 = 1 := by
    have hp' := hXh.purity_eq_sum_sq_eigenvalues
    rw [hp] at hp'
    exact hp'.symm
  have hw_le : ∀ k, w k ≤ 1 := fun k ↦
    hw_sum ▸ Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_univ k)
  have hdiff_sum : ∑ k, w k * (1 - w k) = 0 := by
    have h1 : ∀ k, w k * (1 - w k) = w k - w k ^ 2 := fun k ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, hw_sum, hw_sq, sub_self]
  have hdiff_nn : ∀ k ∈ Finset.univ, 0 ≤ w k * (1 - w k) := fun k _ ↦
    mul_nonneg (hw_nn k) (sub_nonneg.mpr (hw_le k))
  have h01 : ∀ k, w k = 0 ∨ w k = 1 := fun k ↦ by
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_sum k
        (Finset.mem_univ k)) with hk | hk
    · exact Or.inl hk
    · exact Or.inr (sub_eq_zero.mp hk).symm
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, w k₀ ≠ 0 := by
    by_contra! hall
    simp [hall] at hw_sum
  have hk₀_one : w k₀ = 1 := (h01 k₀).resolve_left hk₀
  refine ⟨k₀, hk₀_one, fun k hne ↦ ?_⟩
  have hpair : w k₀ + w k ≤ ∑ j, w j := by
    rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ k₀)]
    gcongr
    exact Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
  linarith [hw_nn k]

/-- For `X ∈ densityStateSet ι`, purity `1` holds if and only if `X` is a pure state
`outerSelf ψ` with `‖ψ‖ = 1`. -/
theorem purity_eq_one_iff_eq_outerSelf {X : HermFrobenius ι} (hX : X ∈ densityStateSet ι) :
    X.toMatrix.purity = 1 ↔ ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ X = outerSelf ψ := by
  classical
  refine ⟨fun hp ↦ ?_, fun ⟨ψ, hψ, hEq⟩ ↦ by rw [hEq, purity_outerSelf, hψ, one_pow]⟩
  obtain ⟨k₀, hk₀, hzero⟩ := spectral_one_of_purity_one hX hp
  set hXh := X.isHermitian_toMatrix
  refine ⟨hXh.eigenvectorBasis k₀, hXh.eigenvectorBasis.norm_eq_one k₀, ?_⟩
  ext i j
  rw [hXh.apply_eq_sum_eigenvalues i j, toMatrix_outerSelf, Matrix.vecMulVec_apply,
    Finset.sum_eq_single k₀]
  · simp [hk₀]
  · intro k _ hne; simp [hzero k hne]
  · intro hk; exact False.elim (hk (Finset.mem_univ k₀))

/-- For `X ∈ densityStateSet ι`, Frobenius norm `1` holds if and only if `X` is a pure state
`outerSelf ψ` with `‖ψ‖ = 1`. -/
theorem norm_eq_one_iff_eq_outerSelf {X : HermFrobenius ι} (hX : X ∈ densityStateSet ι) :
    ‖X‖ = 1 ↔ ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ X = outerSelf ψ := by
  rw [← purity_eq_one_iff_eq_outerSelf hX, ← norm_sq_eq_purity]
  exact ⟨fun h ↦ by rw [h, one_pow],
    fun h ↦ (sq_eq_sq₀ (norm_nonneg X) zero_le_one).mp (by simpa using h)⟩

end PureStatesAndNorm

/-! ### 3. Spectral Convex Decomposition and Extreme Points -/

section SpectralConvexAndExtreme

section

variable {ι : Type*} [Fintype ι]

/-- Spectral outer-product decomposition in `Matrix.HermFrobenius ι`: every Hermitian matrix
equals the real linear combination of `outerSelf (hXh.eigenvectorBasis k)` weighted by its real
eigenvalues `hXh.eigenvalues k`. -/
theorem eq_sum_eigenvalues_smul_outerSelf [DecidableEq ι] (X : HermFrobenius ι) :
    X = ∑ k : ι,
      X.isHermitian_toMatrix.eigenvalues k •
        outerSelf (X.isHermitian_toMatrix.eigenvectorBasis k) := by
  set hXh := X.isHermitian_toMatrix
  ext i j
  rw [hXh.apply_eq_sum_eigenvalues i j, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Matrix.smul_apply, toMatrix_outerSelf, Matrix.vecMulVec_apply,
    Complex.real_smul, hXh.eigenvectorUnitary_apply, hXh.eigenvectorUnitary_apply]
  simp only [mul_assoc]
  rfl

/-- For `X ∈ densityStateSet ι`, its eigenvalues are nonnegative and sum to `1`. -/
theorem eigenvalues_nonneg_and_sum_eq_one_of_mem_densityStateSet [DecidableEq ι]
    {X : HermFrobenius ι} (hX : X ∈ densityStateSet ι) :
    (∀ k : ι, 0 ≤ X.isHermitian_toMatrix.eigenvalues k) ∧
      ∑ k : ι, X.isHermitian_toMatrix.eigenvalues k = 1 := by
  refine ⟨fun k ↦ hX.posSemidef.eigenvalues_nonneg k, ?_⟩
  have htr := X.isHermitian_toMatrix.trace_eq_sum_eigenvalues
  rw [hX.trace] at htr
  simpa [Complex.ofReal_re] using (congrArg Complex.re htr).symm

/-- Spectral convex decomposition: every `X ∈ densityStateSet ι` lies in the convex hull of the
rank-one pure states `outerSelf '' Metric.sphere (0 : EuclideanSpace ℂ ι) 1`. -/
theorem mem_convexHull_outerSelf_of_mem_densityStateSet {X : HermFrobenius ι}
    (hX : X ∈ densityStateSet ι) :
    X ∈ convexHull ℝ (outerSelf '' Metric.sphere (0 : EuclideanSpace ℂ ι) 1) := by
  classical
  obtain ⟨hw_nn, hw_sum⟩ := eigenvalues_nonneg_and_sum_eq_one_of_mem_densityStateSet hX
  have hcm : Finset.univ.centerMass X.isHermitian_toMatrix.eigenvalues
      (fun k ↦ outerSelf (X.isHermitian_toMatrix.eigenvectorBasis k)) = X := by
    rw [Finset.centerMass, hw_sum, inv_one, one_smul, ← eq_sum_eigenvalues_smul_outerSelf X]
  rw [← hcm]
  refine Finset.centerMass_mem_convexHull Finset.univ (fun k _ ↦ hw_nn k) (by rw [hw_sum]; norm_num)
    fun k _ ↦ ⟨X.isHermitian_toMatrix.eigenvectorBasis k, ?_, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right]
  exact X.isHermitian_toMatrix.eigenvectorBasis.norm_eq_one k

end

/-- `densityStateSet ι` equals the convex hull of the rank-one pure states
`outerSelf '' Metric.sphere (0 : EuclideanSpace ℂ ι) 1`. -/
theorem convexHull_outerSelf_sphere_eq_densityStateSet (ι : Type*) [Fintype ι] :
    convexHull ℝ (outerSelf '' Metric.sphere (0 : EuclideanSpace ℂ ι) 1) = densityStateSet ι := by
  refine subset_antisymm (convexHull_min ?_ (convex_densityStateSet ι))
    (fun _ hX ↦ mem_convexHull_outerSelf_of_mem_densityStateSet hX)
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right] at hψ
  exact (outerSelf_mem_densityStateSet_iff ψ).mpr hψ

/-- **Extreme points of the density-matrix set**: `(densityStateSet ι).extremePoints ℝ` coincides
exactly with the rank-one pure states `outerSelf '' Metric.sphere (0 : EuclideanSpace ℂ ι) 1`. -/
theorem extremePoints_densityStateSet (ι : Type*) [Fintype ι] :
    (densityStateSet ι).extremePoints ℝ =
      outerSelf '' Metric.sphere (0 : EuclideanSpace ℂ ι) 1 := by
  classical
  refine subset_antisymm ?_ ?_
  · intro X hX
    obtain ⟨hw_nn, hw_sum⟩ := eigenvalues_nonneg_and_sum_eq_one_of_mem_densityStateSet hX.1
    set hXh := X.isHermitian_toMatrix
    set w := hXh.eigenvalues
    set z : ι → HermFrobenius ι := fun k ↦ outerSelf (hXh.eigenvectorBasis k)
    set t : Finset ι := Finset.univ.filter fun k ↦ w k ≠ 0
    have hw_pos : ∀ k ∈ t, 0 < w k := fun k hk ↦ (hw_nn k).lt_of_ne' (Finset.mem_filter.mp hk).2
    have hsum_t : ∑ k ∈ t, w k = 1 := by rwa [Finset.sum_filter_ne_zero]
    obtain ⟨k₀, hk₀⟩ : t.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hsum_t
    have hcm : t.centerMass w z = X := by
      rw [Finset.centerMass, hsum_t, inv_one, one_smul]
      calc ∑ k ∈ t, w k • z k
          = ∑ k : ι, w k • z k := Finset.sum_filter_of_ne fun k _ hnz hwk ↦ hnz (by simp [hwk])
        _ = X := (eq_sum_eigenvalues_smul_outerSelf X).symm
    have hz_sub : convexHull ℝ (z '' (t : Set ι)) ⊆ densityStateSet ι := by
      refine convexHull_min ?_ (convex_densityStateSet ι)
      rintro _ ⟨k, -, rfl⟩
      exact (outerSelf_mem_densityStateSet_iff _).mpr (hXh.eigenvectorBasis.norm_eq_one k)
    have hzk₀ : z k₀ ∈ ({X} : Set (HermFrobenius ι)) :=
      (isExtreme_singleton.mpr hX).mem_of_centerMass_mem (fun k _ ↦ hw_nn k) hz_sub
        (hcm.symm ▸ Set.mem_singleton X) hk₀ (hw_pos k₀ hk₀)
    refine ⟨hXh.eigenvectorBasis k₀, ?_, Set.mem_singleton_iff.mp hzk₀⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact hXh.eigenvectorBasis.norm_eq_one k₀
  · rintro _ ⟨ψ, hψ, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hψ
    have hmem : outerSelf ψ ∈ densityStateSet ι := (outerSelf_mem_densityStateSet_iff ψ).mpr hψ
    have hsph : outerSelf ψ ∈ Metric.sphere (0 : HermFrobenius ι) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_outerSelf, hψ, one_pow]
    have hball : outerSelf ψ ∈ (Metric.closedBall (0 : HermFrobenius ι) 1).extremePoints ℝ :=
      StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : HermFrobenius ι) 1 hsph
    exact inter_extremePoints_subset_extremePoints_of_subset
      (densityStateSet_subset_closedBall ι) ⟨hmem, hball⟩

/-- The extreme points of `densityStateSet ι` coincide with the intersection of `densityStateSet ι`
and the unit Frobenius sphere `Metric.sphere (0 : HermFrobenius ι) 1`. -/
theorem extremePoints_densityStateSet_eq_inter_sphere (ι : Type*) [Fintype ι] :
    (densityStateSet ι).extremePoints ℝ =
      densityStateSet ι ∩ Metric.sphere (0 : HermFrobenius ι) 1 := by
  ext X
  rw [extremePoints_densityStateSet]
  refine ⟨?_, fun ⟨hX, hsph⟩ ↦ ?_⟩
  · rintro ⟨ψ, hψ, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hψ
    refine ⟨(outerSelf_mem_densityStateSet_iff ψ).mpr hψ, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_outerSelf, hψ, one_pow]
  · rw [Metric.mem_sphere, dist_zero_right] at hsph
    obtain ⟨ψ, hψ, rfl⟩ := (norm_eq_one_iff_eq_outerSelf hX).mp hsph
    exact ⟨ψ, by simpa [Metric.mem_sphere, dist_zero_right] using hψ, rfl⟩

/-- The set of extreme points `(densityStateSet ι).extremePoints ℝ` is compact. -/
theorem isCompact_extremePoints_densityStateSet (ι : Type*) [Fintype ι] :
    IsCompact ((densityStateSet ι).extremePoints ℝ) := by
  rw [extremePoints_densityStateSet]
  exact (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).image (continuous_outerSelf ι)

/-- Minkowski–Carathéodory recovery for `densityStateSet ι`: the convex hull of its extreme
points equals `densityStateSet ι` without taking topological closure. -/
theorem convexHull_extremePoints_densityStateSet (ι : Type*) [Fintype ι] :
    convexHull ℝ ((densityStateSet ι).extremePoints ℝ) = densityStateSet ι :=
  Convex.convexHull_extremePoints (isCompact_densityStateSet ι) (convex_densityStateSet ι)

end SpectralConvexAndExtreme

/-! ### 4. Hilbert-Space Orthonormal-Basis Bridge for `QuantumInformation.IsDensityOperator` -/

section HilbertBridge

section WithBasis

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Real-linear embedding of `HermFrobenius ι` into `H →ₗ[ℂ] H` induced by an orthonormal basis
`b : OrthonormalBasis ι ℂ H`. -/
@[expose] def toLinearMap (b : OrthonormalBasis ι ℂ H) : HermFrobenius ι →ₗ[ℝ] (H →ₗ[ℂ] H) where
  toFun X :=
    { toFun := fun x ↦ b.repr.symm (WithLp.toLp 2 (X.toMatrix *ᵥ (b.repr x).ofLp))
      map_add' := fun x y ↦ by simp [map_add, Matrix.mulVec_add]
      map_smul' := fun c x ↦ by simp [map_smul, Matrix.mulVec_smul] }
  map_add' X Y := by ext x; simp [Matrix.add_mulVec]
  map_smul' r X := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
    have hsm : (r • X).toMatrix *ᵥ (b.repr x).ofLp = r • (X.toMatrix *ᵥ (b.repr x).ofLp) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Pi.smul_apply, map_smul,
        Matrix.smul_apply, Complex.real_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    have hlp : WithLp.toLp 2 (r • (X.toMatrix *ᵥ (b.repr x).ofLp)) =
        (r : ℂ) • WithLp.toLp 2 (X.toMatrix *ᵥ (b.repr x).ofLp) := by
      ext i; simp [Complex.real_smul]
    rw [hsm, hlp, map_smul, Complex.coe_smul]
    rfl

/-- Definitional evaluation of `toLinearMap b X` at `x : H`. -/
lemma toLinearMap_def (b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) (x : H) :
    toLinearMap b X x = b.repr.symm (WithLp.toLp 2 (X.toMatrix *ᵥ (b.repr x).ofLp)) := rfl

/-- Pointwise evaluation of `toLinearMap b X`. -/
@[simp, grind =]
lemma toLinearMap_apply (b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) (x : H) :
    toLinearMap b X x = b.repr.symm (WithLp.toLp 2 (X.toMatrix *ᵥ (b.repr x).ofLp)) := rfl

/-- Matrix-element evaluation `⟪b i, toLinearMap b X (b j)⟫_ℂ = X.toMatrix i j`. -/
theorem inner_basis_toLinearMap (b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) (i j : ι) :
    ⟪b i, toLinearMap b X (b j)⟫_ℂ = X.toMatrix i j := by
  classical
  rw [← b.repr_apply_apply, toLinearMap_apply, b.repr.apply_symm_apply, WithLp.ofLp_toLp,
    b.repr_self, PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]

/-- `toLinearMap b : HermFrobenius ι →ₗ[ℝ] (H →ₗ[ℂ] H)` is injective. -/
theorem toLinearMap_injective (b : OrthonormalBasis ι ℂ H) :
    Function.Injective (toLinearMap b) := by
  intro X Y hXY; ext i j
  rw [← inner_basis_toLinearMap b X i j, ← inner_basis_toLinearMap b Y i j, hXY]

/-- Every operator `toLinearMap b X` is symmetric on `H`. -/
theorem isSymmetric_toLinearMap (b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) :
    (toLinearMap b X).IsSymmetric := by
  intro x y
  rw [← b.sum_inner_mul_inner x (toLinearMap b X y),
    ← b.sum_inner_mul_inner (toLinearMap b X x) y]
  have hleft : ∀ i, ⟪x, b i⟫_ℂ * ⟪b i, toLinearMap b X y⟫_ℂ =
      ∑ j, ⟪x, b i⟫_ℂ * X.toMatrix i j * ⟪b j, y⟫_ℂ := fun i ↦ by
    have hxy : toLinearMap b X y = ∑ j, ⟪b j, y⟫_ℂ • toLinearMap b X (b j) := by
      conv_lhs => rw [← b.sum_repr' y, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (toLinearMap b X).map_smul _ _
    rw [hxy, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_basis_toLinearMap]; ring
  have hright : ∀ j, ⟪toLinearMap b X x, b j⟫_ℂ * ⟪b j, y⟫_ℂ =
      ∑ i, ⟪x, b i⟫_ℂ * X.toMatrix i j * ⟪b j, y⟫_ℂ := fun j ↦ by
    have hxx : toLinearMap b X x = ∑ i, ⟪b i, x⟫_ℂ • toLinearMap b X (b i) := by
      conv_lhs => rw [← b.sum_repr' x, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (toLinearMap b X).map_smul _ _
    rw [hxx, sum_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_conj_symm, ← inner_conj_symm (toLinearMap b X (b i)) (b j),
      inner_basis_toLinearMap, ← RCLike.star_def]
    have hHerm : star (X.toMatrix j i) = X.toMatrix i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun X.conjTranspose_toMatrix i) j
    rw [hHerm]
  simp_rw [hleft, hright]
  exact Finset.sum_comm

/-- Conjugation by `b.repr` identifies `toLinearMap b X` with `X.toMatrix.toEuclideanLin`. -/
theorem conj_toLinearMap_eq_toEuclideanLin [DecidableEq ι] (b : OrthonormalBasis ι ℂ H)
    (X : HermFrobenius ι) :
    b.repr.toLinearEquiv.conj (toLinearMap b X) = X.toMatrix.toEuclideanLin := by
  ext v i
  change (b.repr (toLinearMap b X (b.repr.symm v))).ofLp i = _
  rw [toLinearMap_apply, b.repr.apply_symm_apply, b.repr.apply_symm_apply]
  simp [Matrix.toLpLin_apply]

/-- Conjugation by `b.repr` identifies `ρ` with the Euclidean map of its basis matrix
`(Matrix.of fun i j ↦ ⟪b i, ρ (b j)⟫_ℂ)`. -/
theorem conj_eq_toEuclideanLin_matrixOf [DecidableEq ι] (b : OrthonormalBasis ι ℂ H)
    (ρ : H →ₗ[ℂ] H) :
    b.repr.toLinearEquiv.conj ρ = (Matrix.of fun i j ↦ ⟪b i, ρ (b j)⟫_ℂ).toEuclideanLin := by
  apply (EuclideanSpace.basisFun ι ℂ).toBasis.ext; intro j; apply PiLp.ext; intro i
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change (b.repr (ρ (b.repr.symm (EuclideanSpace.single j (1 : ℂ))))).ofLp i =
    ((Matrix.of fun i j ↦ ⟪b i, ρ (b j)⟫_ℂ).toEuclideanLin (EuclideanSpace.single j (1 : ℂ))).ofLp i
  rw [b.repr_symm_single, b.repr_apply_apply]; simp [Matrix.toLpLin_apply]

/-- `toLinearMap b` maps `outerSelf v` to the rank-one projector of `b.repr.symm v`. -/
theorem toLinearMap_outerSelf (b : OrthonormalBasis ι ℂ H) (v : EuclideanSpace ℂ ι) :
    toLinearMap b (outerSelf v) =
      (InnerProductSpace.rankOne ℂ (b.repr.symm v) (b.repr.symm v) : H →ₗ[ℂ] H) := by
  apply b.toBasis.ext; intro j; apply ext_inner_left ℂ; intro w
  rw [← b.sum_inner_mul_inner w, ← b.sum_inner_mul_inner w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.coe_toBasis, inner_basis_toLinearMap, toMatrix_outerSelf, Matrix.vecMulVec_apply]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right,
    Pi.star_apply]
  have hcoord : ∀ k, v.ofLp k = ⟪b k, b.repr.symm v⟫_ℂ := fun k ↦ by
    rw [← b.repr_apply_apply, b.repr.apply_symm_apply]
  have hj : star (v.ofLp j) = ⟪b.repr.symm v, b j⟫_ℂ := by
    rw [RCLike.star_def, hcoord j, inner_conj_symm]
  rw [hcoord i, hj]; ring

/-- `toLinearMap b` maps `outerSelf (b.repr ψ)` to `InnerProductSpace.rankOne ℂ ψ ψ`. -/
theorem toLinearMap_outerSelf_repr (b : OrthonormalBasis ι ℂ H) (ψ : H) :
    toLinearMap b (outerSelf (b.repr ψ)) = (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) := by
  rw [toLinearMap_outerSelf, b.repr.symm_apply_apply]

/-- Bundles a symmetric operator `ρ : H →ₗ[ℂ] H` as an element of `Matrix.HermFrobenius ι`
via its matrix representation in an orthonormal basis `b : OrthonormalBasis ι ℂ H`. -/
@[expose] def ofIsSymmetric (b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) (hρ : ρ.IsSymmetric) :
    HermFrobenius ι :=
  ofIsHermitian (Matrix.of fun i j ↦ ⟪b i, ρ (b j)⟫_ℂ) <| by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [RCLike.star_def, inner_conj_symm, hρ (b i) (b j)]

/-- Definitional expansion of `Matrix.HermFrobenius.ofIsSymmetric`. -/
lemma ofIsSymmetric_def (b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) (hρ : ρ.IsSymmetric) :
    ofIsSymmetric b ρ hρ =
      ofIsHermitian (Matrix.of fun i j ↦ ⟪b i, ρ (b j)⟫_ℂ) (by
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
        rw [RCLike.star_def, inner_conj_symm, hρ (b i) (b j)]) := rfl

/-- Underlying matrix of `ofIsSymmetric b ρ hρ`. -/
@[simp, grind =]
lemma toMatrix_ofIsSymmetric (b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) (hρ : ρ.IsSymmetric) :
    (ofIsSymmetric b ρ hρ).toMatrix = Matrix.of fun i j ↦ ⟪b i, ρ (b j)⟫_ℂ := rfl

/-- Entrywise evaluation of `(ofIsSymmetric b ρ hρ).toMatrix`. -/
@[simp, grind =]
lemma toMatrix_ofIsSymmetric_apply (b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H)
    (hρ : ρ.IsSymmetric) (i j : ι) :
    (ofIsSymmetric b ρ hρ).toMatrix i j = ⟪b i, ρ (b j)⟫_ℂ := rfl

/-- Left inverse: `toLinearMap b (ofIsSymmetric b ρ hρ) = ρ`. -/
@[simp, grind =]
theorem toLinearMap_ofIsSymmetric (b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H)
    (hρ : ρ.IsSymmetric) :
    toLinearMap b (ofIsSymmetric b ρ hρ) = ρ := by
  apply b.toBasis.ext; intro j; apply ext_inner_left ℂ; intro w
  rw [← b.sum_inner_mul_inner w, ← b.sum_inner_mul_inner w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.coe_toBasis, inner_basis_toLinearMap, toMatrix_ofIsSymmetric_apply]

/-- Right inverse: `ofIsSymmetric b (toLinearMap b X) ... = X`. -/
@[simp, grind =]
theorem ofIsSymmetric_toLinearMap (b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) :
    ofIsSymmetric b (toLinearMap b X) (isSymmetric_toLinearMap b X) = X := by
  ext i j; rw [toMatrix_ofIsSymmetric_apply, inner_basis_toLinearMap]

/-- `ofIsSymmetric b` sends `InnerProductSpace.rankOne ℂ ψ ψ` to `outerSelf (b.repr ψ)`. -/
theorem ofIsSymmetric_rankOne (b : OrthonormalBasis ι ℂ H) (ψ : H) :
    ofIsSymmetric b (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)
      ((InnerProductSpace.isPositive_rankOne_self ψ).isSymmetric) =
      outerSelf (b.repr ψ) := by
  ext i j
  rw [toMatrix_ofIsSymmetric_apply, toMatrix_outerSelf, Matrix.vecMulVec_apply]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right,
    Pi.star_apply, RCLike.star_def, b.repr_apply_apply, inner_conj_symm]
  ring

/-- Matrix-basis bridge: `Matrix.of (fun i j ↦ ⟪b i, ρ (b j)⟫_ℂ)` is a density matrix if and only
if `ρ : H →ₗ[ℂ] H` is a `QuantumInformation.IsDensityOperator`. -/
theorem isDensityMatrix_matrixOf_iff_isDensityOperator (b : OrthonormalBasis ι ℂ H)
    (ρ : H →ₗ[ℂ] H) :
    Matrix.IsDensityMatrix (Matrix.of fun i j ↦ ⟪b i, ρ (b j)⟫_ℂ) ↔
      QuantumInformation.IsDensityOperator ρ := by
  classical
  have hM : QuantumInformation.IsDensityMatrix (Matrix.of fun i j ↦ ⟪b i, ρ (b j)⟫_ℂ) ↔
      Matrix.IsDensityMatrix (Matrix.of fun i j ↦ ⟪b i, ρ (b j)⟫_ℂ) := by
    rw [QuantumInformation.isDensityMatrix_iff, Matrix.isDensityMatrix_iff]
  rw [← hM, QuantumInformation.isDensityMatrix_iff_isDensityOperator_toEuclideanLin,
    ← conj_eq_toEuclideanLin_matrixOf b ρ, QuantumInformation.isDensityOperator_iff,
    QuantumInformation.isDensityOperator_iff, LinearMap.trace_conj', LinearEquiv.conj_apply,
    ← LinearIsometryEquiv.toLinearEquiv_symm, LinearMap.comp_assoc,
    LinearMap.isPositive_linearIsometryEquiv_conj_iff]

/-- `toLinearMap b X` is a `QuantumInformation.IsDensityOperator` iff `X ∈ densityStateSet ι`. -/
theorem isDensityOperator_toLinearMap_iff (b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) :
    QuantumInformation.IsDensityOperator (toLinearMap b X) ↔ X ∈ densityStateSet ι := by
  rw [← isDensityMatrix_matrixOf_iff_isDensityOperator b (toLinearMap b X), mem_densityStateSet_iff]
  have hmat : (Matrix.of fun i j ↦ ⟪b i, toLinearMap b X (b j)⟫_ℂ) = X.toMatrix := by
    ext i j; exact inner_basis_toLinearMap b X i j
  rw [hmat]

/-- For symmetric `ρ : H →ₗ[ℂ] H`, `ρ` is a density operator iff
`ofIsSymmetric b ρ hρ ∈ densityStateSet ι`. -/
theorem ofIsSymmetric_mem_densityStateSet_iff (b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ.IsSymmetric) :
    ofIsSymmetric b ρ hρ ∈ densityStateSet ι ↔ QuantumInformation.IsDensityOperator ρ := by
  rw [← isDensityOperator_toLinearMap_iff b, toLinearMap_ofIsSymmetric]

/-- Existence transport: `ρ : H →ₗ[ℂ] H` is a `QuantumInformation.IsDensityOperator` iff it is
the image under `toLinearMap b` of some `X ∈ densityStateSet ι`. -/
theorem isDensityOperator_iff_exists_mem_densityStateSet (b : OrthonormalBasis ι ℂ H)
    (ρ : H →ₗ[ℂ] H) :
    QuantumInformation.IsDensityOperator ρ ↔ ∃ X ∈ densityStateSet ι, toLinearMap b X = ρ := by
  refine ⟨fun hρ ↦ ?_, fun ⟨X, hX, hEq⟩ ↦ hEq ▸ (isDensityOperator_toLinearMap_iff b X).mpr hX⟩
  exact ⟨ofIsSymmetric b ρ hρ.isPositive.isSymmetric,
    (ofIsSymmetric_mem_densityStateSet_iff b hρ.isPositive.isSymmetric).mpr hρ,
    toLinearMap_ofIsSymmetric b ρ _⟩

/-- The image of `densityStateSet ι` under `toLinearMap b` equals
`{ρ : H →ₗ[ℂ] H | QuantumInformation.IsDensityOperator ρ}`. -/
theorem image_toLinearMap_densityStateSet (b : OrthonormalBasis ι ℂ H) :
    toLinearMap b '' densityStateSet ι =
      {ρ : H →ₗ[ℂ] H | QuantumInformation.IsDensityOperator ρ} := by
  ext ρ; exact (isDensityOperator_iff_exists_mem_densityStateSet b ρ).symm

end WithBasis

section ContinuousBridge

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Continuous-operator embedding `HermFrobenius ι →ₗ[ℝ] (H →L[ℂ] H)` induced by an orthonormal
basis `b : OrthonormalBasis ι ℂ H`. -/
@[expose] def toContinuousLinearMap (b : OrthonormalBasis ι ℂ H) :
    HermFrobenius ι →ₗ[ℝ] (H →L[ℂ] H) :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := H) (F' := H)).toLinearMap.restrictScalars ℝ ∘ₗ
    toLinearMap b

/-- Definitional expansion of `Matrix.HermFrobenius.toContinuousLinearMap`. -/
lemma toContinuousLinearMap_def (b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) :
    toContinuousLinearMap b X = (toLinearMap b X).toContinuousLinearMap := rfl

/-- Pointwise evaluation of `Matrix.HermFrobenius.toContinuousLinearMap`. -/
@[simp, grind =]
lemma toContinuousLinearMap_apply (b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) (x : H) :
    toContinuousLinearMap b X x = toLinearMap b X x := rfl

/-- Coercion of `toContinuousLinearMap b X` back to `H →ₗ[ℂ] H` equals `toLinearMap b X`. -/
@[simp]
lemma coe_toContinuousLinearMap (b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) :
    (toContinuousLinearMap b X : H →ₗ[ℂ] H) = toLinearMap b X := rfl

/-- `toContinuousLinearMap b : HermFrobenius ι →ₗ[ℝ] (H →L[ℂ] H)` is injective. -/
theorem toContinuousLinearMap_injective (b : OrthonormalBasis ι ℂ H) :
    Function.Injective (toContinuousLinearMap b) := fun _ _ hXY ↦
  toLinearMap_injective b (congrArg ContinuousLinearMap.toLinearMap hXY)

/-- `toContinuousLinearMap b` maps `outerSelf (b.repr ψ)` to `InnerProductSpace.rankOne ℂ ψ ψ`. -/
theorem toContinuousLinearMap_outerSelf_repr (b : OrthonormalBasis ι ℂ H) (ψ : H) :
    toContinuousLinearMap b (outerSelf (b.repr ψ)) = InnerProductSpace.rankOne ℂ ψ ψ := by
  apply ContinuousLinearMap.coe_injective; simpa using toLinearMap_outerSelf_repr b ψ

/-- `(toContinuousLinearMap b X : H →ₗ[ℂ] H)` is a `QuantumInformation.IsDensityOperator` iff
`X ∈ densityStateSet ι`. -/
theorem isDensityOperator_toContinuousLinearMap_iff (b : OrthonormalBasis ι ℂ H)
    (X : HermFrobenius ι) :
    QuantumInformation.IsDensityOperator (toContinuousLinearMap b X : H →ₗ[ℂ] H) ↔
      X ∈ densityStateSet ι :=
  isDensityOperator_toLinearMap_iff b X

/-- The image of `densityStateSet ι` under `toContinuousLinearMap b` equals the set of continuous
density operators on `H`. -/
theorem image_toContinuousLinearMap_densityStateSet (b : OrthonormalBasis ι ℂ H) :
    toContinuousLinearMap b '' densityStateSet ι =
      {T : H →L[ℂ] H | QuantumInformation.IsDensityOperator (T : H →ₗ[ℂ] H)} := by
  ext T
  refine ⟨fun ⟨X, hX, hEq⟩ ↦ hEq ▸ (isDensityOperator_toContinuousLinearMap_iff b X).mpr hX, ?_⟩
  intro hT
  have hTd : QuantumInformation.IsDensityOperator (T : H →ₗ[ℂ] H) := hT
  refine ⟨ofIsSymmetric b (T : H →ₗ[ℂ] H) hTd.isPositive.isSymmetric,
    (ofIsSymmetric_mem_densityStateSet_iff b hTd.isPositive.isSymmetric).mpr hTd, ?_⟩
  exact ContinuousLinearMap.coe_injective
    (toLinearMap_ofIsSymmetric b (T : H →ₗ[ℂ] H) hTd.isPositive.isSymmetric)

end ContinuousBridge

section OperatorConvexCompactExtreme

private lemma image_extremePoints_toLinearMap {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H) :
    toLinearMap b '' (densityStateSet ι).extremePoints ℝ =
      ({ρ : H →ₗ[ℂ] H | QuantumInformation.IsDensityOperator ρ}).extremePoints ℝ := by
  rw [(toLinearMap b).image_extremePoints (toLinearMap_injective b),
    image_toLinearMap_densityStateSet b]

private lemma image_extremePoints_toContinuousLinearMap {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (b : OrthonormalBasis ι ℂ H) :
    toContinuousLinearMap b '' (densityStateSet ι).extremePoints ℝ =
      ({T : H →L[ℂ] H |
        QuantumInformation.IsDensityOperator (T : H →ₗ[ℂ] H)}).extremePoints ℝ := by
  rw [(toContinuousLinearMap b).image_extremePoints (toContinuousLinearMap_injective b),
    image_toContinuousLinearMap_densityStateSet b]

/-- The set of `QuantumInformation.IsDensityOperator` maps in `H →ₗ[ℂ] H` is convex over `ℝ`. -/
theorem convex_setOf_isDensityOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    Convex ℝ {ρ : H →ₗ[ℂ] H | QuantumInformation.IsDensityOperator ρ} := by
  intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, QuantumInformation.isDensityOperator_iff] at h₁ h₂ ⊢
  refine ⟨(h₁.1.smul_of_nonneg (RCLike.ofReal_nonneg.mpr ha)).add
    (h₂.1.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hb)), ?_⟩
  rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul, h₁.2, h₂.2,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

/-- **Extreme points of Hilbert-space density operators**: on any finite-dimensional complex inner
product space `H`, the extreme points of `{ρ : H →ₗ[ℂ] H | QuantumInformation.IsDensityOperator ρ}`
coincide with the rank-one pure-state projectors `InnerProductSpace.rankOne ℂ ψ ψ` for unit
vectors `‖ψ‖ = 1`. -/
theorem extremePoints_setOf_isDensityOperator (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    ({ρ : H →ₗ[ℂ] H | QuantumInformation.IsDensityOperator ρ}).extremePoints ℝ =
      (fun ψ : H ↦ (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)) '' Metric.sphere (0 : H) 1 := by
  let b := stdOrthonormalBasis ℂ H
  rw [← image_extremePoints_toLinearMap b, extremePoints_densityStateSet]
  ext ρ
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨b.repr.symm v, by simpa [Metric.mem_sphere, dist_zero_right] using hv,
      (toLinearMap_outerSelf b v).symm⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨outerSelf (b.repr ψ), ⟨b.repr ψ,
      by simpa [Metric.mem_sphere, dist_zero_right] using hψ, rfl⟩,
      toLinearMap_outerSelf_repr b ψ⟩

/-- Minkowski–Carathéodory recovery for Hilbert-space density operators in `H →ₗ[ℂ] H`: every
density operator is a finite convex combination of rank-one pure-state projectors. -/
theorem convexHull_extremePoints_setOf_isDensityOperator (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    convexHull ℝ (({ρ : H →ₗ[ℂ] H | QuantumInformation.IsDensityOperator ρ}).extremePoints ℝ) =
      {ρ : H →ₗ[ℂ] H | QuantumInformation.IsDensityOperator ρ} := by
  let b := stdOrthonormalBasis ℂ H
  rw [← image_extremePoints_toLinearMap b, ← LinearMap.image_convexHull,
    convexHull_extremePoints_densityStateSet, image_toLinearMap_densityStateSet]

/-- The set of continuous density operators `{T : H →L[ℂ] H | IsDensityOperator (T : H →ₗ[ℂ] H)}`
is convex over `ℝ`. -/
theorem convex_setOf_isDensityOperatorCLM (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    Convex ℝ {T : H →L[ℂ] H | QuantumInformation.IsDensityOperator (T : H →ₗ[ℂ] H)} := by
  let b := stdOrthonormalBasis ℂ H
  rw [← image_toContinuousLinearMap_densityStateSet b]
  exact (convex_densityStateSet _).linear_image (toContinuousLinearMap b)

/-- The set of continuous density operators `{T : H →L[ℂ] H | IsDensityOperator (T : H →ₗ[ℂ] H)}`
is compact in the operator-norm topology on `H →L[ℂ] H`. -/
theorem isCompact_setOf_isDensityOperatorCLM (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    IsCompact {T : H →L[ℂ] H | QuantumInformation.IsDensityOperator (T : H →ₗ[ℂ] H)} := by
  let b := stdOrthonormalBasis ℂ H
  rw [← image_toContinuousLinearMap_densityStateSet b]
  exact (isCompact_densityStateSet _).image
    (toContinuousLinearMap b).continuous_of_finiteDimensional

/-- The set of continuous density operators `{T : H →L[ℂ] H | IsDensityOperator (T : H →ₗ[ℂ] H)}`
is closed in `H →L[ℂ] H`. -/
theorem isClosed_setOf_isDensityOperatorCLM (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    IsClosed {T : H →L[ℂ] H | QuantumInformation.IsDensityOperator (T : H →ₗ[ℂ] H)} :=
  (isCompact_setOf_isDensityOperatorCLM H).isClosed

/-- Extreme points of continuous density operators in `H →L[ℂ] H`: precisely the rank-one
projectors `InnerProductSpace.rankOne ℂ ψ ψ` with `‖ψ‖ = 1`. -/
theorem extremePoints_setOf_isDensityOperatorCLM (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    ({T : H →L[ℂ] H | QuantumInformation.IsDensityOperator (T : H →ₗ[ℂ] H)}).extremePoints ℝ =
      (fun ψ : H ↦ InnerProductSpace.rankOne ℂ ψ ψ) '' Metric.sphere (0 : H) 1 := by
  let b := stdOrthonormalBasis ℂ H
  rw [← image_extremePoints_toContinuousLinearMap b, extremePoints_densityStateSet]
  ext T
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨b.repr.symm v, by simpa [Metric.mem_sphere, dist_zero_right] using hv,
      ContinuousLinearMap.coe_injective (toLinearMap_outerSelf b v).symm⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨outerSelf (b.repr ψ), ⟨b.repr ψ,
      by simpa [Metric.mem_sphere, dist_zero_right] using hψ, rfl⟩,
      toContinuousLinearMap_outerSelf_repr b ψ⟩

/-- The set of extreme points of continuous density operators in `H →L[ℂ] H` is compact. -/
theorem isCompact_extremePoints_setOf_isDensityOperatorCLM (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    IsCompact
      (({T : H →L[ℂ] H |
        QuantumInformation.IsDensityOperator (T : H →ₗ[ℂ] H)}).extremePoints ℝ) := by
  let b := stdOrthonormalBasis ℂ H
  rw [← image_extremePoints_toContinuousLinearMap b]
  exact (isCompact_extremePoints_densityStateSet _).image
    (toContinuousLinearMap b).continuous_of_finiteDimensional

/-- Minkowski–Carathéodory recovery for continuous density operators in `H →L[ℂ] H`. -/
theorem convexHull_extremePoints_setOf_isDensityOperatorCLM (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    convexHull ℝ
        (({T : H →L[ℂ] H |
          QuantumInformation.IsDensityOperator (T : H →ₗ[ℂ] H)}).extremePoints ℝ) =
      {T : H →L[ℂ] H | QuantumInformation.IsDensityOperator (T : H →ₗ[ℂ] H)} := by
  let b := stdOrthonormalBasis ℂ H
  rw [← image_extremePoints_toContinuousLinearMap b, ← LinearMap.image_convexHull,
    convexHull_extremePoints_densityStateSet, image_toContinuousLinearMap_densityStateSet]

end OperatorConvexCompactExtreme

end HilbertBridge

/-! ### 5. Concrete Qubit (`Fin 2`) Witnesses -/

section QubitWitnesses

/-- On `Fin 2`, the maximally mixed matrix `(2⁻¹ : ℝ) • 1` is Hermitian. -/
lemma isHermitian_two_inv_smul_one_fin_two :
    ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
  simp

/-- On `Fin 2`, the maximally mixed state `2⁻¹ • 1` belongs to `densityStateSet (Fin 2)`. -/
theorem maximallyMixed_mem_densityStateSet_fin_two :
    ofIsHermitian ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      isHermitian_two_inv_smul_one_fin_two ∈ densityStateSet (Fin 2) := by
  rw [mem_densityStateSet_iff, toMatrix_ofIsHermitian]
  simpa using Matrix.isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2)

/-- On `Fin 2`, the maximally mixed state `2⁻¹ • 1` is not an extreme point of
`densityStateSet (Fin 2)`. -/
theorem maximallyMixed_not_mem_extremePoints_fin_two :
    ofIsHermitian ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      isHermitian_two_inv_smul_one_fin_two ∉ (densityStateSet (Fin 2)).extremePoints ℝ := by
  intro hext
  rw [extremePoints_densityStateSet_eq_inter_sphere] at hext
  have hnorm : ‖ofIsHermitian ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      isHermitian_two_inv_smul_one_fin_two‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hext.2
  have hpurity : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).purity = 1 := by
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
    rw [norm_sq_eq_purity, toMatrix_ofIsHermitian, one_pow] at hsq
    exact hsq
  have hval : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).purity = 2⁻¹ := by simp
  linarith

/-- On `Fin 2`, each computational basis state `outerSelf (EuclideanSpace.single i 1)` is an
extreme point of `densityStateSet (Fin 2)`. -/
theorem outerSelf_single_mem_extremePoints_fin_two (i : Fin 2) :
    outerSelf (EuclideanSpace.single i (1 : ℂ)) ∈ (densityStateSet (Fin 2)).extremePoints ℝ := by
  rw [extremePoints_densityStateSet]
  exact ⟨EuclideanSpace.single i (1 : ℂ), by simp, rfl⟩

/-- The two qubit computational-basis extreme points `outerSelf (EuclideanSpace.single 0 1)` and
`outerSelf (EuclideanSpace.single 1 1)` are distinct. -/
theorem outerSelf_single_zero_ne_one_fin_two :
    outerSelf (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) ≠
      outerSelf (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
  intro h
  have h00 := congrArg (fun X : HermFrobenius (Fin 2) ↦ X.toMatrix 0 0) h
  simp [toMatrix_outerSelf, Matrix.vecMulVec_apply] at h00

/-- Combined `Fin 2` qubit witness: the maximally mixed state `ρMix = 2⁻¹ • I₂` lies in
`densityStateSet (Fin 2)` as the midpoint of the two distinct pure extreme points
`outerSelf (EuclideanSpace.single 0 1)` and `outerSelf (EuclideanSpace.single 1 1)` and is not
extreme, while on `EuclideanSpace ℂ (Fin 2)` the rank-one projector of `EuclideanSpace.single 0 1`
is an extreme point of `{ρ | QuantumInformation.IsDensityOperator ρ}`. -/
theorem qubit_extreme_and_mixed_witness_fin_two :
    let ρMix := ofIsHermitian ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      isHermitian_two_inv_smul_one_fin_two
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    ρMix ∈ densityStateSet (Fin 2) ∧
      ρMix ∉ (densityStateSet (Fin 2)).extremePoints ℝ ∧
      ρMix = (2⁻¹ : ℝ) • outerSelf e₀ + (2⁻¹ : ℝ) • outerSelf e₁ ∧
      outerSelf e₀ ∈ (densityStateSet (Fin 2)).extremePoints ℝ ∧
      outerSelf e₁ ∈ (densityStateSet (Fin 2)).extremePoints ℝ ∧
      outerSelf e₀ ≠ outerSelf e₁ ∧
      (InnerProductSpace.rankOne ℂ e₀ e₀ :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ∈
        ({ρ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) |
          QuantumInformation.IsDensityOperator ρ}).extremePoints ℝ := by
  refine ⟨maximallyMixed_mem_densityStateSet_fin_two,
    maximallyMixed_not_mem_extremePoints_fin_two, ?_,
    outerSelf_single_mem_extremePoints_fin_two 0,
    outerSelf_single_mem_extremePoints_fin_two 1,
    outerSelf_single_zero_ne_one_fin_two, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMatrix_ofIsHermitian, toMatrix_outerSelf, Matrix.vecMulVec_apply, Complex.real_smul]
  · rw [extremePoints_setOf_isDensityOperator]
    exact ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℂ), by simp, rfl⟩

end QubitWitnesses

end Matrix.HermFrobenius
