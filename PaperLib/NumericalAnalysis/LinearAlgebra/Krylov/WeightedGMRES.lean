module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Weighted GMRES, Nested Residual Bases, and Block Upper-Triangular Change of Basis

Develops $M$-weighted inner products $\langle u, v \rangle_M = \langle u, M v \rangle$,
$M$-orthonormal columns $W^* M W = I$, $M$-weighted GMRES iterates `Matrix.weightedGmresIterate`,
the Krylov breakdown index `Matrix.krylovBreakdownIdx`, nested $M$-orthonormal residual bases and
Pythagorean formulas, and the block upper-triangular change-of-basis characterization (with the
Greenbaum--Pták--Strakoš realization theorem in `PrescribedGMRES`).

## Main declarations

- `Matrix.weightedInner`, `Matrix.weightedInner_self_eq_energyNorm_sq`,
  `Matrix.weightedInner_eq_inner_conjTranspose_mul_self`, `Matrix.energyNorm_one`,
  `Matrix.energyNorm_conjTranspose_mul_self`, `Matrix.IsWeightedOrthonormalCols`,
  `Matrix.isWeightedOrthonormalCols_iff_weightedInner`.
- `Matrix.weightedGmresIterate`, `Matrix.weightedGmresIterate_sub_mem_krylovSubspace`,
  `Matrix.isLeast_energyNorm_sub_weightedGmresIterate`,
  `Matrix.energyNorm_sub_weightedGmresIterate_eq_norm_sub_gmresIterate_conj`,
  `Matrix.isWeightedOrthogonal_residual_weightedGmresIterate`,
  `Matrix.energyNorm_sub_weightedGmresIterate_antitone`,
  `Matrix.weightedGmresIterate_eq_of_finrank_le`.
- `Matrix.krylovBreakdownIdx`, `Matrix.notMem_map_krylovSubspace_of_lt`,
  `Matrix.IsNestedResidualBasis`, `Matrix.exists_isNestedResidualBasis_weightedOrthonormal`,
  `Matrix.exists_isNestedResidualBasis_weightedOrthonormal_nonneg`,
  `Matrix.eq_smul_of_isNestedResidualBasis_weightedOrthonormal`,
  `Matrix.weightedGmresIterate_residual_eq_sub_sum`,
  `Matrix.sq_energyNorm_sub_weightedGmresIterate_eq_sum`,
  `Matrix.sq_energyNorm_sub_weightedGmresIterate_sub_succ`.
- `Matrix.IsBlockUpperTriangular`, `Matrix.isNestedResidualBasis_iff_exists_isBlockUpperTriangular`.
- `Matrix.exists_weightedGmresIterate_fin_two`, `Matrix.exists_isBlockUpperTriangular_fin_two`.

## References

* Pierre Matalon, Nicole Spillane, *Any nonincreasing convergence curves are simultaneously
  possible for GMRES and weighted GMRES, as well as for left and right preconditioned GMRES*,
  arXiv:2506.17193 (2025) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Matrix

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

/-! ### 1. Weighted inner product, `energyNorm` bridges, and `M`-orthonormal columns -/

section WeightedInner
variable {I J K 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma inv_toEuclideanLin_eq {A : Matrix I I 𝕜} (hA : IsUnit A)
    (v : EuclideanSpace 𝕜 I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hd := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul A hd, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hd, toLpLin_one, LinearMap.id_apply]⟩

private lemma injective_toEuclideanLin {A : Matrix I I 𝕜} (hA : IsUnit A) :
    Function.Injective A.toEuclideanLin := fun x y h ↦ by
  have h' := congr_arg A⁻¹.toEuclideanLin h
  rwa [(inv_toEuclideanLin_eq hA x).1, (inv_toEuclideanLin_eq hA y).1] at h'

private lemma isUnit_toEuclideanLin_map {A : Matrix I I 𝕜} (hA : IsUnit A) :
    IsUnit (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) := by
  have hd := A.isUnit_iff_isUnit_det.mp hA
  refine ⟨⟨A.toEuclideanLin, A⁻¹.toEuclideanLin, ?_, ?_⟩, rfl⟩ <;>
    · simp only [Module.End.mul_eq_comp, toEuclideanLin, ← toLpLin_mul_same,
        mul_nonsing_inv A hd, nonsing_inv_mul A hd, toLpLin_one]; rfl

private lemma toEuclideanLin_conj_intertwine {P A : Matrix I I 𝕜} (hP : IsUnit P) :
    P.toEuclideanLin ∘ₗ A.toEuclideanLin =
      (P * A * P⁻¹).toEuclideanLin ∘ₗ P.toEuclideanLin := by
  ext v; have hid : P * A * P⁻¹ * P = P * A := by
    rw [Matrix.mul_assoc, nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP), Matrix.mul_one]
  simp only [toEuclideanLin, ← toLpLin_mul_same, hid]

private lemma isUnit_cfcSqrt {M : Matrix I I 𝕜} (hM : M.PosDef) : IsUnit (CFC.sqrt M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hM.posSemidef.det_sqrt,
    RCLike.sqrt_of_nonneg hM.posSemidef.det_nonneg]
  exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (RCLike.pos_iff.mp hM.det_pos).1).ne'

omit [Fintype I] [DecidableEq I] in
private lemma toEuclideanLin_single_eq_toLp [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜}
    (j : J) :
    A.toEuclideanLin (EuclideanSpace.single j 1) = WithLp.toLp 2 (fun r ↦ A r j) := by
  apply WithLp.ofLp_injective 2; ext r; simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.single]

/-- The $M$-weighted inner product $\langle u, v \rangle_M = \langle u, M v \rangle$. -/
def weightedInner (M : Matrix I I 𝕜) (u v : EuclideanSpace 𝕜 I) : 𝕜 := ⟪u, M.toEuclideanLin v⟫_𝕜

/-- Definitional expansion of `Matrix.weightedInner`. -/
theorem weightedInner_def (M : Matrix I I 𝕜) (u v : EuclideanSpace 𝕜 I) :
    M.weightedInner u v = ⟪u, M.toEuclideanLin v⟫_𝕜 := by rfl

/-- When $M = I$, `Matrix.weightedInner` reduces to the standard Euclidean inner product. -/
@[simp, grind =] theorem weightedInner_one (u v : EuclideanSpace 𝕜 I) :
    (1 : Matrix I I 𝕜).weightedInner u v = ⟪u, v⟫_𝕜 := by simp [weightedInner_def]

/-- The zero matrix induces the identically zero weighted inner product. -/
@[simp, grind =] theorem weightedInner_zero_left (u v : EuclideanSpace 𝕜 I) :
    (0 : Matrix I I 𝕜).weightedInner u v = 0 := by simp [weightedInner_def]

/-- Right-linearity vanishing of `Matrix.weightedInner` at `0`. -/
@[simp, grind =] theorem weightedInner_zero_right (M : Matrix I I 𝕜)
    (u : EuclideanSpace 𝕜 I) : M.weightedInner u 0 = 0 := by simp [weightedInner_def]

/-- Left-linearity vanishing of `Matrix.weightedInner` at `0`. -/
@[simp, grind =] theorem weightedInner_zero_vec (M : Matrix I I 𝕜)
    (v : EuclideanSpace 𝕜 I) : M.weightedInner 0 v = 0 := by simp [weightedInner_def]

/-- Left additivity of `Matrix.weightedInner`. -/
theorem weightedInner_add_left (M : Matrix I I 𝕜) (u₁ u₂ v : EuclideanSpace 𝕜 I) :
    M.weightedInner (u₁ + u₂) v = M.weightedInner u₁ v + M.weightedInner u₂ v := by
  simp [weightedInner_def, inner_add_left]

/-- Right additivity of `Matrix.weightedInner`. -/
theorem weightedInner_add_right (M : Matrix I I 𝕜) (u v₁ v₂ : EuclideanSpace 𝕜 I) :
    M.weightedInner u (v₁ + v₂) = M.weightedInner u v₁ + M.weightedInner u v₂ := by
  simp [weightedInner_def, map_add, inner_add_right]

/-- Left conjugate-homogeneity of `Matrix.weightedInner`. -/
theorem weightedInner_smul_left (M : Matrix I I 𝕜) (c : 𝕜) (u v : EuclideanSpace 𝕜 I) :
    M.weightedInner (c • u) v = star c * M.weightedInner u v := by
  simp [weightedInner_def, inner_smul_left]

/-- Right homogeneity of `Matrix.weightedInner`. -/
theorem weightedInner_smul_right (M : Matrix I I 𝕜) (c : 𝕜) (u v : EuclideanSpace 𝕜 I) :
    M.weightedInner u (c • v) = c * M.weightedInner u v := by
  simp [weightedInner_def, map_smul, inner_smul_right]

/-- Conjugate symmetry of `Matrix.weightedInner` when $M$ is Hermitian. -/
theorem weightedInner_conj_symm {M : Matrix I I 𝕜} (hM : M.IsHermitian)
    (u v : EuclideanSpace 𝕜 I) : star (M.weightedInner u v) = M.weightedInner v u := by
  rw [weightedInner_def, weightedInner_def, RCLike.star_def, inner_conj_symm,
    ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]

/-- Under a Gram factorization $M = P^* P$, $\langle u, v \rangle_M = \langle P u, P v \rangle$. -/
theorem weightedInner_eq_inner_conjTranspose_mul_self [Fintype K]
    {P : Matrix K I 𝕜} {M : Matrix I I 𝕜} (hM : M = Pᴴ * P) (u v : EuclideanSpace 𝕜 I) :
    M.weightedInner u v = ⟪P.toEuclideanLin u, P.toEuclideanLin v⟫_𝕜 := by
  classical
  rw [weightedInner_def, hM, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

/-- When $M \ge 0$, $\langle v, v \rangle_M = \|v\|_M^2$. -/
theorem weightedInner_self_eq_energyNorm_sq {M : Matrix I I 𝕜} (hM : M.PosSemidef)
    (v : EuclideanSpace 𝕜 I) : M.weightedInner v v = ((M.energyNorm v ^ 2 : ℝ) : 𝕜) := by
  have hS : (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self M hM.nonneg]
  have h1 := weightedInner_eq_inner_conjTranspose_mul_self hS.symm v v
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h1
  rw [h1, show ‖(CFC.sqrt M).toEuclideanLin v‖ ^ 2 = M.energyNorm v ^ 2 by
    rw [energyNorm_def, ← weightedInner_def, show RCLike.re (M.weightedInner v v) =
      ‖(CFC.sqrt M).toEuclideanLin v‖ ^ 2 by rw [h1, RCLike.ofReal_re],
      Real.sq_sqrt (sq_nonneg _)]]

/-- When $M = I$, `Matrix.energyNorm` coincides with the standard Euclidean norm. -/
@[simp, grind =] theorem energyNorm_one (v : EuclideanSpace 𝕜 I) :
    (1 : Matrix I I 𝕜).energyNorm v = ‖v‖ := by
  rw [energyNorm_def, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
    Real.sqrt_sq (norm_nonneg _)]

/-- Under a Gram factorization $M = P^* P$, $\|v\|_M = \|P v\|_2$. -/
theorem energyNorm_conjTranspose_mul_self [Fintype K]
    {P : Matrix K I 𝕜} {M : Matrix I I 𝕜} (hM : M = Pᴴ * P) (v : EuclideanSpace 𝕜 I) :
    M.energyNorm v = ‖P.toEuclideanLin v‖ := by
  have h1 := weightedInner_eq_inner_conjTranspose_mul_self hM v v
  rw [weightedInner_def, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h1
  have hre := congr_arg RCLike.re h1
  rw [RCLike.ofReal_re] at hre; rw [energyNorm_def, hre, Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq I] in
/-- A matrix $W \in M_{I \times J}(\mathbb{K})$ has $M$-orthonormal columns if $W^* M W = I_J$. -/
def IsWeightedOrthonormalCols [DecidableEq J]
    (M : Matrix I I 𝕜) (W : Matrix I J 𝕜) : Prop := Wᴴ * M * W = 1

omit [DecidableEq I] in
/-- Definitional expansion of `Matrix.IsWeightedOrthonormalCols`. -/
theorem isWeightedOrthonormalCols_def [DecidableEq J]
    (M : Matrix I I 𝕜) (W : Matrix I J 𝕜) :
    IsWeightedOrthonormalCols M W ↔ Wᴴ * M * W = 1 := by rfl

omit [DecidableEq I] in
/-- Characterization of `Matrix.IsWeightedOrthonormalCols`. -/
@[simp, grind =] theorem isWeightedOrthonormalCols_iff [DecidableEq J]
    (M : Matrix I I 𝕜) (W : Matrix I J 𝕜) :
    IsWeightedOrthonormalCols M W ↔ Wᴴ * M * W = 1 := by rfl

/-- When $M = I$, $M$-orthonormality of columns is $W^* W = I_J$. -/
theorem isWeightedOrthonormalCols_one_iff [DecidableEq J] (W : Matrix I J 𝕜) :
    IsWeightedOrthonormalCols (1 : Matrix I I 𝕜) W ↔ Wᴴ * W = 1 := by simp

/-- For a square matrix $W$, $I$-orthonormal columns are equivalent to $W \in U(I, \mathbb{K})$. -/
theorem isWeightedOrthonormalCols_one_square_iff_mem_unitaryGroup (W : Matrix I I 𝕜) :
    IsWeightedOrthonormalCols (1 : Matrix I I 𝕜) W ↔ W ∈ unitaryGroup I 𝕜 := by
  rw [isWeightedOrthonormalCols_one_iff, mem_unitaryGroup_iff']; rfl

/-- Evaluation of `M.weightedInner` on columns $W e_i$ and $W e_j$ recovers $(W^* M W)_{i j}$. -/
theorem weightedInner_toEuclideanLin_single [Fintype J] [DecidableEq J]
    (M : Matrix I I 𝕜) (W : Matrix I J 𝕜) (i j : J) :
    M.weightedInner (W.toEuclideanLin (EuclideanSpace.single i 1))
        (W.toEuclideanLin (EuclideanSpace.single j 1)) = (Wᴴ * M * W) i j := by
  rw [weightedInner_def, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc]
  rw [toLpLin_apply, EuclideanSpace.inner_single_left]
  simp [mulVec, dotProduct, EuclideanSpace.single]

private lemma weightedInner_col_eq (M : Matrix I I 𝕜) (W : Matrix I J 𝕜) (i j : J) :
    M.weightedInner (WithLp.toLp 2 fun r ↦ W r i) (WithLp.toLp 2 fun r ↦ W r j) =
      (Wᴴ * M * W) i j := by
  rw [weightedInner_def, PiLp.inner_apply, Matrix.mul_apply]
  simp only [WithLp.ofLp_toLp, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
    RCLike.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [RCLike.star_def]; ring

/-- `IsWeightedOrthonormalCols M W` holds iff the columns of $W$ are $M$-orthonormal. -/
theorem isWeightedOrthonormalCols_iff_weightedInner [DecidableEq J]
    (M : Matrix I I 𝕜) (W : Matrix I J 𝕜) :
    IsWeightedOrthonormalCols M W ↔
      ∀ i j : J, M.weightedInner (WithLp.toLp 2 fun r ↦ W r i)
        (WithLp.toLp 2 fun r ↦ W r j) = if i = j then 1 else 0 := by
  rw [isWeightedOrthonormalCols_def]; refine ⟨fun h i j ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · rw [weightedInner_col_eq, h, Matrix.one_apply]
  · rw [← weightedInner_col_eq, h i j, Matrix.one_apply]

end WeightedInner

/-! ### 2. Weighted GMRES iterates, optimality, and Galerkin orthogonality -/

section WeightedGMRES
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma map_krylovSubspace_conj_aux {P A : Matrix I I 𝕜} (hP : IsUnit P)
    (r₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    (Module.End.krylovSubspace A.toEuclideanLin r₀ k).map P.toEuclideanLin =
      Module.End.krylovSubspace (P * A * P⁻¹).toEuclideanLin (P.toEuclideanLin r₀) k := by
  have hpow (j : ℕ) : P.toEuclideanLin ((A.toEuclideanLin ^ j) r₀) =
      ((P * A * P⁻¹).toEuclideanLin ^ j) (P.toEuclideanLin r₀) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_apply, LinearMap.comp_apply, ← ih]
      exact DFunLike.congr_fun (toEuclideanLin_conj_intertwine (A := A) hP) _
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hy⟩ ↦ ⟨j, hj, (hpow j).symm.trans hy⟩,
    fun ⟨j, hj, hy⟩ ↦ ⟨_, ⟨j, hj, rfl⟩, (hpow j).trans hy⟩⟩

private lemma mem_krylovSubspace_conj_iff {P A : Matrix I I 𝕜} (hP : IsUnit P)
    (b x₀ x : EuclideanSpace 𝕜 I) (k : ℕ) :
    x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k ↔
      P.toEuclideanLin x - P.toEuclideanLin x₀ ∈
        Module.End.krylovSubspace (P * A * P⁻¹).toEuclideanLin
          (P.toEuclideanLin b - (P * A * P⁻¹).toEuclideanLin (P.toEuclideanLin x₀)) k := by
  have hPA := (DFunLike.congr_fun (toEuclideanLin_conj_intertwine (A := A) hP) x₀).symm
  simp only [LinearMap.comp_apply] at hPA
  rw [hPA, ← map_sub, ← map_sub, ← map_krylovSubspace_conj_aux hP, Submodule.mem_map]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨u, hu, heq⟩ ↦ injective_toEuclideanLin hP heq ▸ hu⟩

private lemma energyNorm_sub_eq_norm_sub_conj {P M A : Matrix I I 𝕜} (hP : IsUnit P)
    (hM : Pᴴ * P = M) (b x : EuclideanSpace 𝕜 I) :
    M.energyNorm (b - A.toEuclideanLin x) =
      ‖P.toEuclideanLin b - (P * A * P⁻¹).toEuclideanLin (P.toEuclideanLin x)‖ := by
  have hPA := (DFunLike.congr_fun (toEuclideanLin_conj_intertwine (A := A) hP) x).symm
  simp only [LinearMap.comp_apply] at hPA
  rw [energyNorm_conjTranspose_mul_self hM.symm, map_sub, hPA]

private lemma set_energyNorm_sub_eq_conj {P M A : Matrix I I 𝕜} (hP : IsUnit P)
    (hM : Pᴴ * P = M) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    {t : ℝ | ∃ x : EuclideanSpace 𝕜 I,
        x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k ∧
          t = M.energyNorm (b - A.toEuclideanLin x)} =
      {t : ℝ | ∃ y : EuclideanSpace 𝕜 I,
        y - P.toEuclideanLin x₀ ∈ Module.End.krylovSubspace (P * A * P⁻¹).toEuclideanLin
          (P.toEuclideanLin b - (P * A * P⁻¹).toEuclideanLin (P.toEuclideanLin x₀)) k ∧
          t = ‖P.toEuclideanLin b - (P * A * P⁻¹).toEuclideanLin y‖} := by
  ext t; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, (mem_krylovSubspace_conj_iff hP b x₀ x k).mp hx,
      energyNorm_sub_eq_norm_sub_conj hP hM b x⟩
  · rintro ⟨y, hy, rfl⟩; refine ⟨P⁻¹.toEuclideanLin y, ?_, ?_⟩
    · rw [mem_krylovSubspace_conj_iff hP, (inv_toEuclideanLin_eq hP y).2]; exact hy
    · rw [energyNorm_sub_eq_norm_sub_conj hP hM, (inv_toEuclideanLin_eq hP y).2]

/-- The $k$-th $M$-weighted GMRES iterate $x_k \in x_0 + \mathcal{K}_k(A, b - A x_0)$ minimizing
$\|b - A x\|_M$, computed via preconditioned Euclidean GMRES with $S = M^{1/2}$. -/
noncomputable def weightedGmresIterate (M A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I)
    (k : ℕ) : EuclideanSpace 𝕜 I :=
  let S := CFC.sqrt M
  x₀ + S⁻¹.toEuclideanLin
    (((S * A * S⁻¹).gmresIterate (S.toEuclideanLin b) (S.toEuclideanLin x₀) k) -
      S.toEuclideanLin x₀)

/-- Definitional expansion of `Matrix.weightedGmresIterate`. -/
theorem weightedGmresIterate_def (M A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    M.weightedGmresIterate A b x₀ k = x₀ + (CFC.sqrt M)⁻¹.toEuclideanLin
      (((CFC.sqrt M * A * (CFC.sqrt M)⁻¹).gmresIterate
        ((CFC.sqrt M).toEuclideanLin b) ((CFC.sqrt M).toEuclideanLin x₀) k) -
        (CFC.sqrt M).toEuclideanLin x₀) := by rfl

/-- The `0`-th weighted GMRES iterate equals the initial guess `x₀`. -/
@[simp, grind =] theorem weightedGmresIterate_zero (M A : Matrix I I 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) : M.weightedGmresIterate A b x₀ 0 = x₀ := by
  simp [weightedGmresIterate_def]

/-- When $M = I$, `Matrix.weightedGmresIterate` coincides with standard `Matrix.gmresIterate`. -/
@[simp, grind =] theorem weightedGmresIterate_one (A : Matrix I I 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    (1 : Matrix I I 𝕜).weightedGmresIterate A b x₀ k = A.gmresIterate b x₀ k := by
  simp [weightedGmresIterate_def]

private lemma cfcSqrt_toEuclideanLin_weightedGmres {M A : Matrix I I 𝕜} (hM : M.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    (CFC.sqrt M).toEuclideanLin (M.weightedGmresIterate A b x₀ k) =
      (CFC.sqrt M * A * (CFC.sqrt M)⁻¹).gmresIterate
        ((CFC.sqrt M).toEuclideanLin b) ((CFC.sqrt M).toEuclideanLin x₀) k := by
  rw [weightedGmresIterate_def, map_add, (inv_toEuclideanLin_eq (isUnit_cfcSqrt hM) _).2,
    add_sub_cancel]

/-- When $M > 0$ and $A$ is invertible, `M.weightedGmresIterate A b x₀ k` lies in
$x_0 + \mathcal{K}_k(A, b - A x_0)$. -/
theorem weightedGmresIterate_sub_mem_krylovSubspace {M A : Matrix I I 𝕜} (hM : M.PosDef)
    (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    M.weightedGmresIterate A b x₀ k - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k := by
  have hS := isUnit_cfcSqrt hM
  rw [mem_krylovSubspace_conj_iff hS, cfcSqrt_toEuclideanLin_weightedGmres hM]
  exact gmresIterate_sub_mem_krylovSubspace
    ((hS.mul hA).mul (Matrix.isUnit_nonsing_inv_iff.mpr hS)) _ _ k

/-- Optimality of weighted GMRES: `M.weightedGmresIterate A b x₀ k` minimizes $\|b - A x\|_M$ over
$x \in x_0 + \mathcal{K}_k(A, b - A x_0)$. -/
theorem isLeast_energyNorm_sub_weightedGmresIterate {M A : Matrix I I 𝕜} (hM : M.PosDef)
    (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    IsLeast {t : ℝ | ∃ x : EuclideanSpace 𝕜 I,
        x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k ∧
          t = M.energyNorm (b - A.toEuclideanLin x)}
      (M.energyNorm (b - A.toEuclideanLin (M.weightedGmresIterate A b x₀ k))) := by
  intro r₀; set S := CFC.sqrt M; have hS := isUnit_cfcSqrt hM
  have hS_gram : Sᴴ * S = M := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
  rw [set_energyNorm_sub_eq_conj hS hS_gram, energyNorm_sub_eq_norm_sub_conj hS hS_gram,
    cfcSqrt_toEuclideanLin_weightedGmres hM]
  exact isLeast_norm_sub_gmresIterate ((hS.mul hA).mul (Matrix.isUnit_nonsing_inv_iff.mpr hS))
    (S.toEuclideanLin b) (S.toEuclideanLin x₀) k

/-- For any invertible $P$ with $P^* P = M$, the $M$-weighted GMRES residual norm equals the
standard Euclidean GMRES residual norm for `(P * A * P⁻¹, P b, P x₀)`. -/
theorem energyNorm_sub_weightedGmresIterate_eq_norm_sub_gmresIterate_conj {P M A : Matrix I I 𝕜}
    (hP : IsUnit P) (hM : Pᴴ * P = M) (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    M.energyNorm (b - A.toEuclideanLin (M.weightedGmresIterate A b x₀ k)) =
      ‖P.toEuclideanLin b - (P * A * P⁻¹).toEuclideanLin
        ((P * A * P⁻¹).gmresIterate (P.toEuclideanLin b) (P.toEuclideanLin x₀) k)‖ := by
  have hM_pd : M.PosDef :=
    hM ▸ PosDef.conjTranspose_mul_self P (mulVec_injective_iff_isUnit.mpr hP)
  have hL1 := isLeast_energyNorm_sub_weightedGmresIterate hM_pd hA b x₀ k
  have hL2 := isLeast_norm_sub_gmresIterate
    ((hP.mul hA).mul (Matrix.isUnit_nonsing_inv_iff.mpr hP))
    (P.toEuclideanLin b) (P.toEuclideanLin x₀) k
  dsimp only at hL1 hL2; rw [set_energyNorm_sub_eq_conj hP hM] at hL1; exact hL1.unique hL2

/-- Galerkin orthogonality of weighted GMRES residuals: for every $y \in A \mathcal{K}_k(A, r_0)$,
$\langle y, b - A x_k \rangle_M = 0$. -/
theorem isWeightedOrthogonal_residual_weightedGmresIterate {M A : Matrix I I 𝕜} (hM : M.PosDef)
    (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) {y : EuclideanSpace 𝕜 I}
    (hy : y ∈ (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k).map
      A.toEuclideanLin) :
    M.weightedInner y (b - A.toEuclideanLin (M.weightedGmresIterate A b x₀ k)) = 0 := by
  set S := CFC.sqrt M; have hS := isUnit_cfcSqrt hM
  have hSA : IsUnit (S * A * S⁻¹) := (hS.mul hA).mul (Matrix.isUnit_nonsing_inv_iff.mpr hS)
  have hS_gram : Sᴴ * S = M := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
  have hSy : S.toEuclideanLin y ∈ (Module.End.krylovSubspace (S * A * S⁻¹).toEuclideanLin
      (S.toEuclideanLin b - (S * A * S⁻¹).toEuclideanLin (S.toEuclideanLin x₀)) k).map
      (S * A * S⁻¹).toEuclideanLin := by
    rcases Submodule.mem_map.mp hy with ⟨u, hu, rfl⟩
    have hinter := DFunLike.congr_fun (toEuclideanLin_conj_intertwine (A := A) hS) u
    simp only [LinearMap.comp_apply] at hinter
    refine Submodule.mem_map.mpr ⟨S.toEuclideanLin u, ?_, hinter.symm⟩
    simpa using (mem_krylovSubspace_conj_iff hS b x₀ (x₀ + u) k).mp (by simpa using hu)
  let r₀S := S.toEuclideanLin b - (S * A * S⁻¹).toEuclideanLin (S.toEuclideanLin x₀)
  let W := (Module.End.krylovSubspace (S * A * S⁻¹).toEuclideanLin r₀S k).map
    (S * A * S⁻¹).toEuclideanLin
  have hres : S.toEuclideanLin (b - A.toEuclideanLin (M.weightedGmresIterate A b x₀ k)) =
      r₀S - W.starProjection r₀S := by
    have hinter := DFunLike.congr_fun (toEuclideanLin_conj_intertwine (A := A) hS)
      (M.weightedGmresIterate A b x₀ k)
    simp only [LinearMap.comp_apply, cfcSqrt_toEuclideanLin_weightedGmres hM] at hinter
    rw [map_sub, hinter, gmresIterate_def, map_add, (inv_toEuclideanLin_eq hSA _).2]
    simp only [r₀S, W]; abel
  rw [weightedInner_eq_inner_conjTranspose_mul_self hS_gram.symm, hres,
    ← star_eq_zero (R := 𝕜), RCLike.star_def, inner_conj_symm,
    Submodule.starProjection_inner_eq_zero r₀S _ hSy]

/-- Monotonicity of weighted GMRES residual norms: $k_1 \le k_2 \implies \|r_{k_2}\|_M \le
\|r_{k_1}\|_M$. -/
theorem energyNorm_sub_weightedGmresIterate_antitone {M A : Matrix I I 𝕜} (hM : M.PosDef)
    (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    M.energyNorm (b - A.toEuclideanLin (M.weightedGmresIterate A b x₀ k₂)) ≤
      M.energyNorm (b - A.toEuclideanLin (M.weightedGmresIterate A b x₀ k₁)) :=
  (isLeast_energyNorm_sub_weightedGmresIterate hM hA b x₀ k₂).2
    ⟨M.weightedGmresIterate A b x₀ k₁, Module.End.krylovSubspace_mono _ _ hk
      (weightedGmresIterate_sub_mem_krylovSubspace hM hA b x₀ k₁), rfl⟩

/-- Finite termination of weighted GMRES for $k \ge \dim_{\mathbb{K}} K_A(b - A x_0)$. -/
theorem weightedGmresIterate_eq_of_finrank_le {M A : Matrix I I 𝕜} (hM : M.PosDef)
    (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : Module.finrank 𝕜
      (Module.End.krylovSubmodule A.toEuclideanLin (b - A.toEuclideanLin x₀)) ≤ k) :
    M.weightedGmresIterate A b x₀ k = A⁻¹.toEuclideanLin b := by
  let r₀ := b - A.toEuclideanLin x₀
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    Module.End.exists_apply_eq_self_mem_krylovSubspace_finrank (isUnit_toEuclideanLin_map hA) r₀
  have hle := (isLeast_energyNorm_sub_weightedGmresIterate hM hA b x₀ k).2 ⟨x₀ + u,
    by simpa using Module.End.krylovSubspace_mono A.toEuclideanLin r₀ hk hu_mem, rfl⟩
  rw [show b - A.toEuclideanLin (x₀ + u) = 0 by
      rw [map_add, show A.toEuclideanLin u = b - A.toEuclideanLin x₀ from hu_eq]; abel,
    energyNorm_zero_right] at hle
  have hrk : b - A.toEuclideanLin (M.weightedGmresIterate A b x₀ k) = 0 :=
    (energyNorm_eq_zero_iff hM).mp (le_antisymm hle (energyNorm_nonneg _ _))
  calc M.weightedGmresIterate A b x₀ k
      = A⁻¹.toEuclideanLin (A.toEuclideanLin (M.weightedGmresIterate A b x₀ k)) :=
        (inv_toEuclideanLin_eq hA _).1.symm
    _ = A⁻¹.toEuclideanLin b := by rw [(sub_eq_zero.mp hrk).symm]

/-- Vanishing of the weighted GMRES residual for $k \ge \dim_{\mathbb{K}} K_A(b - A x_0)$. -/
theorem sub_toEuclideanLin_weightedGmresIterate_eq_zero_of_finrank_le {M A : Matrix I I 𝕜}
    (hM : M.PosDef) (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : Module.finrank 𝕜
      (Module.End.krylovSubmodule A.toEuclideanLin (b - A.toEuclideanLin x₀)) ≤ k) :
    b - A.toEuclideanLin (M.weightedGmresIterate A b x₀ k) = 0 := by
  rw [weightedGmresIterate_eq_of_finrank_le hM hA b x₀ hk, (inv_toEuclideanLin_eq hA b).2, sub_self]

/-- Finite termination of weighted GMRES in at most $|I|$ steps. -/
theorem sub_toEuclideanLin_weightedGmresIterate_eq_zero_of_card_le {M A : Matrix I I 𝕜}
    (hM : M.PosDef) (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : Fintype.card I ≤ k) : b - A.toEuclideanLin (M.weightedGmresIterate A b x₀ k) = 0 :=
  sub_toEuclideanLin_weightedGmresIterate_eq_zero_of_finrank_le hM hA b x₀
    ((Submodule.finrank_le _).trans ((finrank_euclideanSpace (𝕜 := 𝕜) (ι := I)).le.trans hk))

end WeightedGMRES

/-! ### 3. Krylov breakdown index, nested residual bases, and Pythagorean formulas -/

section NestedResidualBasis
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- The Krylov breakdown index $m(A, b) = \dim_{\mathbb{K}} K_A(b)$. -/
noncomputable def krylovBreakdownIdx (A : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) : ℕ :=
  Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin b)

/-- Definitional expansion of `Matrix.krylovBreakdownIdx`. -/
theorem krylovBreakdownIdx_def (A : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) :
    A.krylovBreakdownIdx b =
      Module.finrank 𝕜 (Module.End.krylovSubmodule A.toEuclideanLin b) := by rfl

/-- The Krylov breakdown index never exceeds the ambient dimension $|I|$. -/
theorem krylovBreakdownIdx_le_card (A : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) :
    A.krylovBreakdownIdx b ≤ Fintype.card I :=
  (Submodule.finrank_le _).trans (finrank_euclideanSpace (𝕜 := 𝕜) (ι := I)).le

/-- The Krylov breakdown index vanishes if and only if $b = 0$. -/
@[simp, grind =] theorem krylovBreakdownIdx_eq_zero_iff (A : Matrix I I 𝕜)
    (b : EuclideanSpace 𝕜 I) : A.krylovBreakdownIdx b = 0 ↔ b = 0 := by
  rw [krylovBreakdownIdx_def, Submodule.finrank_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hb := Module.End.mem_krylovSubmodule_self A.toEuclideanLin b
  rwa [h, Submodule.mem_bot] at hb

omit [Fintype I] [DecidableEq I] in
private lemma krylovSubspace_eq_span_fin (f : Module.End 𝕜 (EuclideanSpace 𝕜 I))
    (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    f.krylovSubspace b k = Submodule.span 𝕜 (Set.range fun j : Fin k ↦ (f ^ (j : ℕ)) b) := by
  rw [Module.End.krylovSubspace_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j.val, j.isLt, hx⟩⟩

private lemma linearIndependent_pow_apply_fin_breakdown (A : Matrix I I 𝕜)
    (b : EuclideanSpace 𝕜 I) :
    LinearIndependent 𝕜
      (fun j : Fin (A.krylovBreakdownIdx b) ↦ (A.toEuclideanLin ^ (j : ℕ)) b) := by
  refine linearIndependent_iff_card_le_finrank_span.mpr ?_
  change Fintype.card (Fin (A.krylovBreakdownIdx b)) ≤ Module.finrank 𝕜
    (Submodule.span 𝕜 (Set.range fun j : Fin (A.krylovBreakdownIdx b) ↦
      (A.toEuclideanLin ^ (j : ℕ)) b))
  rw [← krylovSubspace_eq_span_fin, krylovBreakdownIdx_def,
    Module.End.krylovSubspace_finrank_eq_krylovSubmodule, Fintype.card_fin]

/-- For every $k \le m(A, b)$, $\dim_{\mathbb{K}} \mathcal{K}_k(A, b) = k$. -/
theorem krylovSubspace_finrank_eq_of_le (A : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : k ≤ A.krylovBreakdownIdx b) :
    Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin b k) = k := by
  rw [krylovSubspace_eq_span_fin]
  have hli := (linearIndependent_pow_apply_fin_breakdown A b).comp (Fin.castLE hk)
    (Fin.castLE_injective hk)
  change Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range
    ((fun j : Fin (A.krylovBreakdownIdx b) ↦ (A.toEuclideanLin ^ (j : ℕ)) b) ∘
      Fin.castLE hk))) = k
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- For every $k \ge m(A, b)$, $\mathcal{K}_k(A, b) = K_A(b)$. -/
theorem krylovSubspace_eq_krylovSubmodule_of_le (A : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I)
    {k : ℕ} (hk : A.krylovBreakdownIdx b ≤ k) :
    Module.End.krylovSubspace A.toEuclideanLin b k =
      Module.End.krylovSubmodule A.toEuclideanLin b :=
  le_antisymm (by rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, -, rfl⟩
                  exact Module.End.pow_apply_mem_krylovSubmodule _ b j)
    (by rw [← Module.End.krylovSubspace_finrank_eq_krylovSubmodule]
        exact Module.End.krylovSubspace_mono _ _ hk)

/-- Before breakdown ($k < m(A, b)$), $b \notin A \mathcal{K}_k(A, b)$. -/
theorem notMem_map_krylovSubspace_of_lt (A : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : k < A.krylovBreakdownIdx b) :
    b ∉ (Module.End.krylovSubspace A.toEuclideanLin b k).map A.toEuclideanLin := by
  rintro ⟨x, hx, hAx⟩; rcases eq_or_ne k 0 with rfl | hk0
  · rw [Module.End.krylovSubspace_zero] at hx; have hx0 : x = 0 := by simpa using hx
    rw [hx0, map_zero] at hAx; have := (krylovBreakdownIdx_eq_zero_iff A b).mpr hAx.symm; omega
  · obtain ⟨p, hp_deg, hp_eq⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hx
    let q : 𝕜[X] := 1 - X * p
    have hq0 : q ≠ 0 := fun h ↦ by
      have h0 := congr_arg (fun f : 𝕜[X] ↦ f.eval 0) h; simp [q] at h0
    have hq_natDeg : q.natDegree ≤ k := by
      refine natDegree_le_of_degree_le ((degree_sub_le 1 (X * p)).trans
        (max_le (degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le k)))
          ((degree_mul_le _ _).trans ((add_le_add degree_X_le le_rfl).trans ?_))))
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (mt degree_eq_bot.mp hp0)
        have hdk : d < k := WithBot.coe_lt_coe.mp (hd ▸ Polynomial.mem_degreeLT.mp hp_deg)
        rw [← hd]; exact WithBot.coe_le_coe.mpr (by omega : 1 + d ≤ k)
    let q' : 𝕜[X] := q * C q.leadingCoeff⁻¹
    have hq'_eval : aeval A.toEuclideanLin q' b = 0 := by
      have hq_eval : aeval A.toEuclideanLin q b = 0 := by
        rw [show aeval A.toEuclideanLin q b = b - A.toEuclideanLin (aeval A.toEuclideanLin p b) by
          simp [q, map_sub, map_one, map_mul, aeval_X, Module.End.mul_eq_comp],
          hp_eq, hAx, sub_self]
      simp [q', map_mul, Algebra.algebraMap_eq_smul_one, hq_eval]
    have hle : A.krylovBreakdownIdx b ≤ q'.natDegree := by
      rw [krylovBreakdownIdx_def, Module.End.krylovSubmodule_eq_span_fin_of_aeval_eq_zero
        (Polynomial.monic_mul_leadingCoeff_inv hq0) hq'_eval]
      refine (finrank_span_le_card _).trans ?_
      simpa using Finset.card_image_le
        (f := fun j : Fin q'.natDegree ↦ (A.toEuclideanLin ^ (j : ℕ)) b) (s := Finset.univ)
    have hdeg' : q'.natDegree = q.natDegree :=
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hq0))
    omega

/-- A family $w : \mathrm{Fin}\,k \to \ell^2(I, \mathbb{K})$ is a **nested residual basis** of
$(A, b)$ if it is linearly independent and its first $i$ vectors span $A \mathcal{K}_i(A, b)$
for every $i \le k$. -/
def IsNestedResidualBasis (A : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) {k : ℕ}
    (w : Fin k → EuclideanSpace 𝕜 I) : Prop :=
  LinearIndependent 𝕜 w ∧
    ∀ i : ℕ, (hi : i ≤ k) →
      Submodule.span 𝕜 (Set.range fun j : Fin i ↦ w (Fin.castLE hi j)) =
        (Module.End.krylovSubspace A.toEuclideanLin b i).map A.toEuclideanLin

/-- Definitional expansion of `Matrix.IsNestedResidualBasis`. -/
theorem isNestedResidualBasis_def (A : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) {k : ℕ}
    (w : Fin k → EuclideanSpace 𝕜 I) :
    A.IsNestedResidualBasis b w ↔ LinearIndependent 𝕜 w ∧
      ∀ i : ℕ, (hi : i ≤ k) →
        Submodule.span 𝕜 (Set.range fun j : Fin i ↦ w (Fin.castLE hi j)) =
          (Module.End.krylovSubspace A.toEuclideanLin b i).map A.toEuclideanLin := by rfl

omit [Fintype I] [DecidableEq I] in
private lemma span_gramSchmidtNormed_castLE {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {k : ℕ} (u : Fin k → E) {i : ℕ} (hi : i ≤ k) :
    Submodule.span 𝕜 (Set.range fun j : Fin i ↦
      InnerProductSpace.gramSchmidtNormed 𝕜 u (Fin.castLE hi j)) =
      Submodule.span 𝕜 (Set.range fun j : Fin i ↦ u (Fin.castLE hi j)) := by
  have himg (f : Fin k → E) :
      Set.range (fun j : Fin i ↦ f (Fin.castLE hi j)) = f '' {j : Fin k | (j : ℕ) < i} := by
    ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.castLE hi j, j.isLt, hj⟩,
      fun ⟨j, hj, hy⟩ ↦ ⟨⟨j.val, hj⟩, by simpa using hy⟩⟩
  rw [himg, himg, InnerProductSpace.span_gramSchmidtNormed]
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [show {j : Fin i | (j : ℕ) < i} = Set.univ from Set.eq_univ_of_forall fun j ↦ j.isLt,
      Set.image_univ, Set.image_univ, InnerProductSpace.span_gramSchmidt]
  · rw [show {j : Fin k | (j : ℕ) < i} = Set.Iio ⟨i, hlt⟩ from rfl,
      InnerProductSpace.span_gramSchmidt_Iio]

/-- Existence of an $M$-orthonormal nested residual basis of length $m(A, b)$. -/
theorem exists_isNestedResidualBasis_weightedOrthonormal {M A : Matrix I I 𝕜} (hM : M.PosDef)
    (hA : IsUnit A) (b : EuclideanSpace 𝕜 I) :
    ∃ w : Fin (A.krylovBreakdownIdx b) → EuclideanSpace 𝕜 I,
      A.IsNestedResidualBasis b w ∧
        ∀ i j : Fin (A.krylovBreakdownIdx b),
          M.weightedInner (w i) (w j) = if i = j then 1 else 0 := by
  let S := CFC.sqrt M; have hS := isUnit_cfcSqrt hM
  have hS_gram : Sᴴ * S = M := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
  let u : Fin (A.krylovBreakdownIdx b) → EuclideanSpace 𝕜 I := fun j ↦
    S.toEuclideanLin (A.toEuclideanLin ((A.toEuclideanLin ^ (j : ℕ)) b))
  have hli_u : LinearIndependent 𝕜 u :=
    ((linearIndependent_pow_apply_fin_breakdown A b).map' A.toEuclideanLin
      (LinearMap.ker_eq_bot.mpr (injective_toEuclideanLin hA))).map' S.toEuclideanLin
        (LinearMap.ker_eq_bot.mpr (injective_toEuclideanLin hS))
  let v := InnerProductSpace.gramSchmidtNormed 𝕜 u
  have hv_ortho : Orthonormal 𝕜 v := InnerProductSpace.gramSchmidtNormed_orthonormal hli_u
  refine ⟨fun j ↦ S⁻¹.toEuclideanLin (v j),
      ⟨hv_ortho.linearIndependent.map' S⁻¹.toEuclideanLin
        (LinearMap.ker_eq_bot.mpr (injective_toEuclideanLin
          (Matrix.isUnit_nonsing_inv_iff.mpr hS))), fun i hi ↦ ?_⟩, fun i j ↦ ?_⟩
  · have hmap_w : Submodule.span 𝕜 (Set.range fun j : Fin i ↦
          S⁻¹.toEuclideanLin (v (Fin.castLE hi j))) =
        (Submodule.span 𝕜 (Set.range fun j : Fin i ↦ v (Fin.castLE hi j))).map
          S⁻¹.toEuclideanLin := by rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [hmap_w, span_gramSchmidtNormed_castLE u hi, Submodule.map_span]
    have hcomp : S⁻¹.toEuclideanLin '' Set.range (fun j : Fin i ↦ u (Fin.castLE hi j)) =
        Set.range (fun j : Fin i ↦ A.toEuclideanLin ((A.toEuclideanLin ^ (j : ℕ)) b)) := by
      ext y; simp only [Set.mem_image, Set.mem_range]; constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, ((inv_toEuclideanLin_eq hS _).1).symm⟩
      · rintro ⟨j, rfl⟩; exact ⟨u (Fin.castLE hi j), ⟨j, rfl⟩, (inv_toEuclideanLin_eq hS _).1⟩
    rw [hcomp, krylovSubspace_eq_span_fin, Submodule.map_span, ← Set.range_comp]; rfl
  · rw [weightedInner_eq_inner_conjTranspose_mul_self hS_gram.symm,
      (inv_toEuclideanLin_eq hS (v i)).2, (inv_toEuclideanLin_eq hS (v j)).2]
    exact orthonormal_iff_ite.mp hv_ortho i j

/-- Phase-adjusted existence of an $M$-orthonormal nested residual basis $w$ with
$\langle w_j, b \rangle_M \in [0, \infty)$. -/
theorem exists_isNestedResidualBasis_weightedOrthonormal_nonneg {M A : Matrix I I 𝕜}
    (hM : M.PosDef) (hA : IsUnit A) (b : EuclideanSpace 𝕜 I) :
    ∃ w : Fin (A.krylovBreakdownIdx b) → EuclideanSpace 𝕜 I,
      A.IsNestedResidualBasis b w ∧
        (∀ i j : Fin (A.krylovBreakdownIdx b),
          M.weightedInner (w i) (w j) = if i = j then 1 else 0) ∧
        ∀ j : Fin (A.krylovBreakdownIdx b),
          0 ≤ RCLike.re (M.weightedInner (w j) b) ∧
            RCLike.im (M.weightedInner (w j) b) = 0 := by
  obtain ⟨w₀, hw₀_b, hw₀_o⟩ := exists_isNestedResidualBasis_weightedOrthonormal hM hA b
  let c : Fin (A.krylovBreakdownIdx b) → 𝕜 := fun j ↦
    if M.weightedInner (w₀ j) b = 0 then 1
    else M.weightedInner (w₀ j) b / (‖M.weightedInner (w₀ j) b‖ : 𝕜)
  have hc_unit (j) : ‖c j‖ = 1 ∧ star (c j) * c j = 1 := by
    by_cases h : M.weightedInner (w₀ j) b = 0
    · simp [c, h]
    · have hp : 0 < ‖M.weightedInner (w₀ j) b‖ := norm_pos_iff.mpr h
      have hn : ‖c j‖ = 1 := by
        rw [show c j = M.weightedInner (w₀ j) b / (‖M.weightedInner (w₀ j) b‖ : 𝕜) by
          simp [c, h], norm_div, RCLike.norm_ofReal, abs_of_pos hp, div_self hp.ne']
      exact ⟨hn, by rw [RCLike.star_def, RCLike.conj_mul, hn]; simp⟩
  let w : Fin (A.krylovBreakdownIdx b) → EuclideanSpace 𝕜 I := fun j ↦ c j • w₀ j
  have hc_ne (j) : c j ≠ 0 := norm_ne_zero_iff.mp (by rw [(hc_unit j).1]; exact one_ne_zero)
  refine ⟨w, ⟨hw₀_b.1.units_smul (fun j ↦ Units.mk0 (c j) (hc_ne j)), fun i hi ↦ ?_⟩,
      fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [← hw₀_b.2 i hi]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      simpa [w, hc_ne _] using Submodule.smul_mem _ (c (Fin.castLE hi j))⁻¹
        (Submodule.subset_span (R := 𝕜) ⟨j, rfl⟩ :
          w (Fin.castLE hi j) ∈
            Submodule.span 𝕜 (Set.range fun l : Fin i ↦ w (Fin.castLE hi l)))
  · rw [weightedInner_smul_left, weightedInner_smul_right, hw₀_o i j]
    by_cases hij : i = j
    · subst hij; simpa [← mul_assoc] using (hc_unit i).2
    · simp [hij]
  · rw [weightedInner_smul_left]; by_cases h : M.weightedInner (w₀ j) b = 0
    · simp [c, h]
    · set α := M.weightedInner (w₀ j) b; have hp : 0 < ‖α‖ := norm_pos_iff.mpr h
      have hval : star (c j) * α = (‖α‖ : 𝕜) := by
        rw [show c j = α / (‖α‖ : 𝕜) by simp [c, h, α], RCLike.star_def, map_div₀,
          RCLike.conj_ofReal, div_mul_eq_mul_div, RCLike.conj_mul, sq]
        exact mul_div_cancel_right₀ _ ((RCLike.ofReal_ne_zero (K := 𝕜)).mpr hp.ne')
      rw [hval, RCLike.ofReal_re, RCLike.ofReal_im]; exact ⟨hp.le, rfl⟩

private lemma weightedInner_proj_eval {M : Matrix I I 𝕜} {m r : ℕ} (hr : r ≤ m)
    {w : Fin m → EuclideanSpace 𝕜 I}
    (ho : ∀ i j : Fin m, M.weightedInner (w i) (w j) = if i = j then 1 else 0)
    (b : EuclideanSpace 𝕜 I) (i : Fin r) :
    M.weightedInner (w (Fin.castLE hr i))
        (∑ j : Fin r, M.weightedInner (w (Fin.castLE hr j)) b • w (Fin.castLE hr j)) =
      M.weightedInner (w (Fin.castLE hr i)) b := by
  simp only [weightedInner_def, map_sum, map_smul, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single i]
  · simp [← weightedInner_def, ho]
  · intro j _ hji; simp [← weightedInner_def, ho _ _, (Fin.castLE_injective hr).ne hji.symm]
  · exact fun hi' ↦ absurd (Finset.mem_univ i) hi'

private lemma weightedInner_sum_eq_self_of_mem_span {M : Matrix I I 𝕜}
    {k : ℕ} {w : Fin k → EuclideanSpace 𝕜 I}
    (hw : ∀ i j : Fin k, M.weightedInner (w i) (w j) = if i = j then 1 else 0)
    {v : EuclideanSpace 𝕜 I} (hv : v ∈ Submodule.span 𝕜 (Set.range w)) :
    ∑ i : Fin k, M.weightedInner (w i) v • w i = v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun 𝕜 |>.mp hv
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show M.weightedInner (w i) (∑ j : Fin k, c j • w j) = c i by
    simp only [weightedInner_def, map_sum, map_smul, inner_sum, inner_smul_right]
    simp_rw [← weightedInner_def, hw]; simp]

/-- Uniqueness of $M$-orthonormal nested residual bases up to unit-modulus scalars. -/
theorem eq_smul_of_isNestedResidualBasis_weightedOrthonormal {M A : Matrix I I 𝕜} (hM : M.PosDef)
    {b : EuclideanSpace 𝕜 I} {m : ℕ} {w₁ w₂ : Fin m → EuclideanSpace 𝕜 I}
    (hw₁ : A.IsNestedResidualBasis b w₁) (hw₂ : A.IsNestedResidualBasis b w₂)
    (ho₁ : ∀ i j : Fin m, M.weightedInner (w₁ i) (w₁ j) = if i = j then 1 else 0)
    (ho₂ : ∀ i j : Fin m, M.weightedInner (w₂ i) (w₂ j) = if i = j then 1 else 0)
    (j : Fin m) : ∃ c : 𝕜, ‖c‖ = 1 ∧ w₂ j = c • w₁ j := by
  have hj1 : j.val + 1 ≤ m := j.isLt
  have hw₂_mem : w₂ j ∈ Submodule.span 𝕜
      (Set.range fun l : Fin (j.val + 1) ↦ w₁ (Fin.castLE hj1 l)) := by
    rw [hw₁.2 (j.val + 1) hj1, ← hw₂.2 (j.val + 1) hj1]
    exact Submodule.subset_span ⟨⟨j.val, Nat.lt_succ_self _⟩, rfl⟩
  have hexp := weightedInner_sum_eq_self_of_mem_span (fun a b : Fin (j.val + 1) ↦ by
    simpa [Fin.ext_iff] using ho₁ (Fin.castLE hj1 a) (Fin.castLE hj1 b)) hw₂_mem
  have horth_lt (l : Fin j.val) : M.weightedInner (w₁ (Fin.castLE j.isLt.le l)) (w₂ j) = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun 𝕜 |>.mp (show
      w₁ (Fin.castLE j.isLt.le l) ∈
        Submodule.span 𝕜 (Set.range fun r : Fin j.val ↦ w₂ (Fin.castLE j.isLt.le r)) from by
      rw [hw₂.2 j.val j.isLt.le, ← hw₁.2 j.val j.isLt.le]; exact Submodule.subset_span ⟨l, rfl⟩)
    rw [← hc]; simp only [weightedInner_def, sum_inner, inner_smul_left]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [← weightedInner_def, ho₂ _ j,
      ite_eq_right (fun h ↦ r.isLt.ne (congr_arg Fin.val h) : Fin.castLE j.isLt.le r ≠ j),
      mul_zero]
  have hsum_single : ∑ l : Fin (j.val + 1),
      M.weightedInner (w₁ (Fin.castLE hj1 l)) (w₂ j) • w₁ (Fin.castLE hj1 l) =
      M.weightedInner (w₁ j) (w₂ j) • w₁ j := by
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun l _ ↦ by
      simpa using congr_arg (· • w₁ (Fin.castLE j.isLt.le l)) (horth_lt l)), zero_add]; rfl
  rw [hsum_single] at hexp; refine ⟨M.weightedInner (w₁ j) (w₂ j), ?_, hexp.symm⟩
  have hnorm_one (u : EuclideanSpace 𝕜 I) (hu : M.weightedInner u u = 1) :
      M.energyNorm u = 1 := by
    have hre := congr_arg RCLike.re (hu ▸ weightedInner_self_eq_energyNorm_sq hM.posSemidef u)
    rw [RCLike.one_re, RCLike.ofReal_re] at hre; nlinarith [M.energyNorm_nonneg u]
  have hsmul :
      M.energyNorm (w₂ j) = ‖M.weightedInner (w₁ j) (w₂ j)‖ * M.energyNorm (w₁ j) := by
    conv_lhs => rw [← hexp]; rw [energyNorm_smul hM]
  rw [hnorm_one (w₁ j) (by simpa using ho₁ j j), hnorm_one (w₂ j) (by simpa using ho₂ j j),
    mul_one] at hsmul; exact hsmul.symm

/-- Exact residual projection formula for weighted GMRES with $x_0 = 0$:
$b - A x_k = b - \sum_{j < \min(k, m)} \langle w_j, b \rangle_M w_j$. -/
theorem weightedGmresIterate_residual_eq_sub_sum {M A : Matrix I I 𝕜} (hM : M.PosDef)
    (hA : IsUnit A) {b : EuclideanSpace 𝕜 I}
    {w : Fin (A.krylovBreakdownIdx b) → EuclideanSpace 𝕜 I}
    (hw : A.IsNestedResidualBasis b w)
    (ho : ∀ i j : Fin (A.krylovBreakdownIdx b),
      M.weightedInner (w i) (w j) = if i = j then 1 else 0) (k : ℕ) :
    b - A.toEuclideanLin (M.weightedGmresIterate A b 0 k) =
      b - ∑ j : Fin (min k (A.krylovBreakdownIdx b)),
        M.weightedInner (w (Fin.castLE (min_le_right _ _) j)) b •
          w (Fin.castLE (min_le_right _ _) j) := by
  let m := A.krylovBreakdownIdx b; let r := min k m; have hr : r ≤ m := min_le_right k m
  let y := ∑ j : Fin r, M.weightedInner (w (Fin.castLE hr j)) b • w (Fin.castLE hr j)
  have hk_sub : Module.End.krylovSubspace A.toEuclideanLin b k =
      Module.End.krylovSubspace A.toEuclideanLin b r := by
    rcases le_total k m with hkm | hmk
    · simp [r, min_eq_left hkm]
    · simp only [r, min_eq_right hmk]
      rw [krylovSubspace_eq_krylovSubmodule_of_le A b hmk,
        krylovSubspace_eq_krylovSubmodule_of_le A b le_rfl]
  let U := (Module.End.krylovSubspace A.toEuclideanLin b k).map A.toEuclideanLin
  have hU_span : U = Submodule.span 𝕜 (Set.range fun j : Fin r ↦ w (Fin.castLE hr j)) := by
    change (Module.End.krylovSubspace A.toEuclideanLin b k).map A.toEuclideanLin = _
    rw [hk_sub, hw.2 r hr]
  have hdiff_mem : A.toEuclideanLin (M.weightedGmresIterate A b 0 k) - y ∈ U := by
    refine Submodule.sub_mem _ (Submodule.mem_map_of_mem
      (by simpa using weightedGmresIterate_sub_mem_krylovSubspace hM hA b 0 k)) ?_
    rw [hU_span]
    exact Submodule.sum_mem _
      fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hy_orth : ∀ u ∈ U, M.weightedInner u (b - y) = 0 := by
    intro u hu; rw [hU_span] at hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun 𝕜 |>.mp hu
    simp only [weightedInner_def, sum_inner, inner_smul_left]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show ⟪w (Fin.castLE hr i), M.toEuclideanLin (b - y)⟫_𝕜 = 0 by
      rw [map_sub, inner_sub_right, ← weightedInner_def, ← weightedInner_def,
        weightedInner_proj_eval hr ho b i, sub_self], mul_zero]
  have hdiff_self : M.weightedInner (A.toEuclideanLin (M.weightedGmresIterate A b 0 k) - y)
      (A.toEuclideanLin (M.weightedGmresIterate A b 0 k) - y) = 0 := by
    have h1 := hy_orth _ hdiff_mem
    have h2 := isWeightedOrthogonal_residual_weightedGmresIterate hM hA b 0 k
      (by simpa [U] using hdiff_mem)
    rw [show A.toEuclideanLin (M.weightedGmresIterate A b 0 k) - y =
      (b - y) - (b - A.toEuclideanLin (M.weightedGmresIterate A b 0 k)) by abel] at h1 h2 ⊢
    rw [weightedInner_def, map_sub, inner_sub_right, ← weightedInner_def, ← weightedInner_def,
      h1, h2, sub_zero]
  have hzero : A.toEuclideanLin (M.weightedGmresIterate A b 0 k) - y = 0 := by
    refine (energyNorm_eq_zero_iff hM).mp ?_
    have hre := congr_arg RCLike.re (hdiff_self ▸
      weightedInner_self_eq_energyNorm_sq hM.posSemidef _)
    rw [RCLike.zero_re, RCLike.ofReal_re] at hre; exact sq_eq_zero_iff.mp hre.symm
  rw [sub_eq_zero.mp hzero]

private lemma energyNorm_sub_sum_sq_eq {M : Matrix I I 𝕜} (hM : M.PosDef)
    {m : ℕ} {w : Fin m → EuclideanSpace 𝕜 I}
    (ho : ∀ i j : Fin m, M.weightedInner (w i) (w j) = if i = j then 1 else 0)
    (b : EuclideanSpace 𝕜 I) (r : ℕ) (hr : r ≤ m) :
    M.energyNorm (b - ∑ j : Fin r,
        M.weightedInner (w (Fin.castLE hr j)) b • w (Fin.castLE hr j)) ^ 2 +
      ∑ j : Fin r, ‖M.weightedInner (w (Fin.castLE hr j)) b‖ ^ 2 = M.energyNorm b ^ 2 := by
  let y := ∑ j : Fin r, M.weightedInner (w (Fin.castLE hr j)) b • w (Fin.castLE hr j)
  have hS_gram : (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
  have horth :
      ⟪(CFC.sqrt M).toEuclideanLin (b - y), (CFC.sqrt M).toEuclideanLin y⟫_𝕜 = 0 := by
    rw [← weightedInner_eq_inner_conjTranspose_mul_self hS_gram.symm,
      ← star_eq_zero (R := 𝕜), weightedInner_conj_symm hM.isHermitian]
    rw [show M.weightedInner y (b - y) = ∑ j : Fin r,
        star (M.weightedInner (w (Fin.castLE hr j)) b) *
          M.weightedInner (w (Fin.castLE hr j)) (b - y) by
      dsimp only [y]; simp only [weightedInner_def, sum_inner, inner_smul_left]; rfl]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show M.weightedInner (w (Fin.castLE hr j)) (b - y) = 0 by
      rw [weightedInner_def, map_sub, inner_sub_right, ← weightedInner_def,
        ← weightedInner_def, weightedInner_proj_eval hr ho b j, sub_self], mul_zero]
  have hy_norm : M.energyNorm y ^ 2 =
      ∑ j : Fin r, ‖M.weightedInner (w (Fin.castLE hr j)) b‖ ^ 2 := by
    have h1 := weightedInner_self_eq_energyNorm_sq hM.posSemidef y
    have h2 : M.weightedInner y y =
        ((∑ j : Fin r, ‖M.weightedInner (w (Fin.castLE hr j)) b‖ ^ 2 : ℝ) : 𝕜) := by
      rw [show M.weightedInner y y = ∑ i : Fin r,
          star (M.weightedInner (w (Fin.castLE hr i)) b) *
            M.weightedInner (w (Fin.castLE hr i)) y by
        dsimp only [y]; simp only [weightedInner_def, sum_inner, inner_smul_left]; rfl]
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show y = ∑ j : Fin r, M.weightedInner (w (Fin.castLE hr j)) b •
        w (Fin.castLE hr j) from rfl, weightedInner_proj_eval hr ho b i, mul_comm,
        RCLike.star_def, RCLike.mul_conj]
    simpa only [RCLike.ofReal_re] using congr_arg RCLike.re (h1.symm.trans h2)
  have hpyth : ‖(CFC.sqrt M).toEuclideanLin b‖ ^ 2 =
      ‖(CFC.sqrt M).toEuclideanLin (b - y)‖ ^ 2 + ‖(CFC.sqrt M).toEuclideanLin y‖ ^ 2 := by
    rw [show (CFC.sqrt M).toEuclideanLin b =
        (CFC.sqrt M).toEuclideanLin (b - y) + (CFC.sqrt M).toEuclideanLin y by
      rw [← map_add]; congr 1; abel,
      sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  simp only [← energyNorm_conjTranspose_mul_self hS_gram.symm] at hpyth; linarith

/-- Pythagorean tail-sum formula for squared weighted GMRES residual norms:
$\|b - A x_k\|_M^2 = \sum_{j = \min(k, m)}^{m - 1} |\langle w_j, b \rangle_M|^2$. -/
theorem sq_energyNorm_sub_weightedGmresIterate_eq_sum {M A : Matrix I I 𝕜} (hM : M.PosDef)
    (hA : IsUnit A) {b : EuclideanSpace 𝕜 I}
    {w : Fin (A.krylovBreakdownIdx b) → EuclideanSpace 𝕜 I}
    (hw : A.IsNestedResidualBasis b w)
    (ho : ∀ i j : Fin (A.krylovBreakdownIdx b),
      M.weightedInner (w i) (w j) = if i = j then 1 else 0) (k : ℕ) :
    M.energyNorm (b - A.toEuclideanLin (M.weightedGmresIterate A b 0 k)) ^ 2 =
      ∑ j : Fin (A.krylovBreakdownIdx b),
        if k ≤ (j : ℕ) then ‖M.weightedInner (w j) b‖ ^ 2 else 0 := by
  let m := A.krylovBreakdownIdx b
  have hm_zero : b - ∑ j : Fin m,
      M.weightedInner (w (Fin.castLE le_rfl j)) b • w (Fin.castLE le_rfl j) = 0 := by
    have h1 := weightedGmresIterate_residual_eq_sub_sum hM hA hw ho m
    have h2 : b - A.toEuclideanLin (M.weightedGmresIterate A b 0 m) = 0 :=
      sub_toEuclideanLin_weightedGmresIterate_eq_zero_of_finrank_le hM hA b 0
        (le_of_eq (by rw [map_zero, sub_zero]; rfl))
    rw [h2] at h1; convert h1.symm <;> simp [m]
  have hb_sq : M.energyNorm b ^ 2 = ∑ j : Fin m, ‖M.weightedInner (w j) b‖ ^ 2 := by
    have hpyth := energyNorm_sub_sum_sq_eq hM ho b m le_rfl
    rw [hm_zero, energyNorm_zero_right, zero_pow two_ne_zero, zero_add] at hpyth
    simpa [m] using hpyth.symm
  have hk_pyth := energyNorm_sub_sum_sq_eq hM ho b (min k m) (min_le_right k m)
  rw [← weightedGmresIterate_residual_eq_sub_sum hM hA hw ho k, hb_sq] at hk_pyth
  have hsum_split : ∑ j : Fin m, ‖M.weightedInner (w j) b‖ ^ 2 =
      ∑ j : Fin (min k m), ‖M.weightedInner (w (Fin.castLE (min_le_right k m) j)) b‖ ^ 2 +
        ∑ j : Fin m, if k ≤ (j : ℕ) then ‖M.weightedInner (w j) b‖ ^ 2 else 0 := by
    have hpart (j : Fin m) : ‖M.weightedInner (w j) b‖ ^ 2 =
        (if (j : ℕ) < min k m then ‖M.weightedInner (w j) b‖ ^ 2 else 0) +
          (if k ≤ (j : ℕ) then ‖M.weightedInner (w j) b‖ ^ 2 else 0) := by
      rcases lt_or_ge (j : ℕ) k with hjk | hkj
      · simp [lt_min hjk j.isLt, not_le.mpr hjk]
      · simp [not_lt.mpr ((min_le_left k m).trans hkj), hkj]
    rw [Finset.sum_congr rfl (fun j _ ↦ hpart j), Finset.sum_add_distrib]
    congr 1; rw [← Finset.sum_filter]
    exact (Finset.sum_bij (fun j _ ↦ Fin.castLE (min_le_right k m) j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  linarith

/-- Stepwise weighted GMRES residual drop:
$\|r_j\|_M^2 - \|r_{j+1}\|_M^2 = |\langle w_j, b \rangle_M|^2$ for $j < m(A, b)$ and vanishes
for $j \ge m(A, b)$. -/
theorem sq_energyNorm_sub_weightedGmresIterate_sub_succ {M A : Matrix I I 𝕜} (hM : M.PosDef)
    (hA : IsUnit A) {b : EuclideanSpace 𝕜 I}
    {w : Fin (A.krylovBreakdownIdx b) → EuclideanSpace 𝕜 I}
    (hw : A.IsNestedResidualBasis b w)
    (ho : ∀ i j : Fin (A.krylovBreakdownIdx b),
      M.weightedInner (w i) (w j) = if i = j then 1 else 0) (j : ℕ) :
    M.energyNorm (b - A.toEuclideanLin (M.weightedGmresIterate A b 0 j)) ^ 2 -
        M.energyNorm (b - A.toEuclideanLin (M.weightedGmresIterate A b 0 (j + 1))) ^ 2 =
      if hj : j < A.krylovBreakdownIdx b then ‖M.weightedInner (w ⟨j, hj⟩) b‖ ^ 2
      else 0 := by
  rw [sq_energyNorm_sub_weightedGmresIterate_eq_sum hM hA hw ho j,
    sq_energyNorm_sub_weightedGmresIterate_eq_sum hM hA hw ho (j + 1), ← Finset.sum_sub_distrib]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hij
      rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
      · simp [not_le.mpr hlt, not_le.mpr (hlt.trans (Nat.lt_succ_self j))]
      · simp [Nat.le_of_lt hgt, hgt]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hij : (i : ℕ) < j := lt_of_lt_of_le i.isLt (not_lt.mp hj)
    simp [not_le.mpr hij, not_le.mpr (hij.trans (Nat.lt_succ_self j))]

end NestedResidualBasis

/-! ### 4. Block upper-triangular change-of-basis characterization -/

section BlockUpperTriangular
variable {𝕜 : Type*}

/-- A square matrix $T \in M_{n \times n}(\mathbb{K})$ is **$m$-block upper triangular** if its
first $m$ columns vanish strictly below the diagonal ($T_{i j} = 0$ for $j < m$ and $j < i$). -/
def IsBlockUpperTriangular {n : ℕ} [Zero 𝕜] (m : ℕ) (T : Matrix (Fin n) (Fin n) 𝕜) :
    Prop := ∀ i j : Fin n, j.val < m → j.val < i.val → T i j = 0

/-- Definitional expansion of `Matrix.IsBlockUpperTriangular`. -/
theorem isBlockUpperTriangular_def {n : ℕ} [Zero 𝕜] (m : ℕ)
    (T : Matrix (Fin n) (Fin n) 𝕜) :
    IsBlockUpperTriangular m T ↔
      ∀ i j : Fin n, j.val < m → j.val < i.val → T i j = 0 := by rfl

/-- Characterization of `Matrix.IsBlockUpperTriangular`. -/
@[simp, grind =] theorem isBlockUpperTriangular_iff {n : ℕ} [Zero 𝕜] (m : ℕ)
    (T : Matrix (Fin n) (Fin n) 𝕜) :
    IsBlockUpperTriangular m T ↔ ∀ i j : Fin n, j.val < m → j.val < i.val → T i j = 0 := by rfl

/-- The identity matrix is $m$-block upper triangular for every $m$. -/
theorem isBlockUpperTriangular_one {n : ℕ} [Zero 𝕜] [One 𝕜] (m : ℕ) :
    IsBlockUpperTriangular m (1 : Matrix (Fin n) (Fin n) 𝕜) :=
  fun _ _ _ hij ↦ Matrix.one_apply_ne (Fin.ne_of_lt hij).symm

/-- Every upper-triangular matrix is $m$-block upper triangular for every $m$. -/
theorem isBlockUpperTriangular_of_isUpperTriangular {n : ℕ} [Zero 𝕜] (m : ℕ)
    {T : Matrix (Fin n) (Fin n) 𝕜} (hT : T.IsUpperTriangular) :
    IsBlockUpperTriangular m T := fun _ _ _ hij ↦ hT hij

/-- Change-of-basis characterization of nested residual bases: if the first $m$ columns of
invertible $W$ form a nested residual basis of $(A, b)$, then the first $m$ columns of invertible
$W'$ form one iff $W' = W T$ for an invertible $m$-block upper-triangular matrix $T$. -/
theorem isNestedResidualBasis_iff_exists_isBlockUpperTriangular [RCLike 𝕜] {n m : ℕ}
    (hm : m ≤ n) {A : Matrix (Fin n) (Fin n) 𝕜} {b : EuclideanSpace 𝕜 (Fin n)}
    {W W' : Matrix (Fin n) (Fin n) 𝕜} (hW : IsUnit W) (hW' : IsUnit W')
    (hw : A.IsNestedResidualBasis b
      (fun j : Fin m ↦ WithLp.toLp 2 (fun r ↦ W r (Fin.castLE hm j)))) :
    A.IsNestedResidualBasis b
        (fun j : Fin m ↦ WithLp.toLp 2 (fun r ↦ W' r (Fin.castLE hm j))) ↔
      ∃ T : Matrix (Fin n) (Fin n) 𝕜,
        IsUnit T ∧ IsBlockUpperTriangular m T ∧ W' = W * T := by
  let colW : Fin n → EuclideanSpace 𝕜 (Fin n) := fun j ↦ WithLp.toLp 2 (fun r ↦ W r j)
  let colW' : Fin n → EuclideanSpace 𝕜 (Fin n) := fun j ↦ WithLp.toLp 2 (fun r ↦ W' r j)
  have hcolW (j) : colW j = W.toEuclideanLin (EuclideanSpace.single j 1) :=
    (toEuclideanLin_single_eq_toLp j).symm
  have hcolW' (j) : colW' j = W'.toEuclideanLin (EuclideanSpace.single j 1) :=
    (toEuclideanLin_single_eq_toLp j).symm
  have hli_W : LinearIndependent 𝕜 colW := by
    convert (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis.linearIndependent.map' W.toEuclideanLin
      (LinearMap.ker_eq_bot.mpr (injective_toEuclideanLin hW))
    ext j; simp [hcolW]
  have hli_W' : LinearIndependent 𝕜 colW' := by
    convert (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis.linearIndependent.map' W'.toEuclideanLin
      (LinearMap.ker_eq_bot.mpr (injective_toEuclideanLin hW'))
    ext j; simp [hcolW']
  constructor
  · intro hw'; let T := W⁻¹ * W'
    have hWT : W' = W * T := by
      dsimp only [T]; rw [← Matrix.mul_assoc,
        mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hW), Matrix.one_mul]
    refine ⟨T, (Matrix.isUnit_nonsing_inv_iff.mpr hW).mul hW', fun i j hjm hij ↦ ?_, hWT⟩
    have hj1 : j.val + 1 ≤ m := hjm
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun 𝕜 |>.mp (show
      colW' j ∈ Submodule.span 𝕜
        (Set.range fun l : Fin (j.val + 1) ↦ colW (Fin.castLE (hj1.trans hm) l)) from by
      have hw_j : colW' j ∈ Submodule.span 𝕜 (Set.range fun l : Fin (j.val + 1) ↦
          WithLp.toLp 2 (fun r ↦ W' r (Fin.castLE hm (Fin.castLE hj1 l)))) :=
        Submodule.subset_span ⟨⟨j.val, Nat.lt_succ_self _⟩, rfl⟩
      rwa [hw'.2 (j.val + 1) hj1, ← hw.2 (j.val + 1) hj1] at hw_j)
    have hcol_T : colW' j = W.toEuclideanLin (WithLp.toLp 2 (fun r ↦ T r j)) := by
      rw [hcolW', hWT, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply,
        ← toEuclideanLin, toEuclideanLin_single_eq_toLp]
    rw [← hc, show ∑ l : Fin (j.val + 1), c l • colW (Fin.castLE (hj1.trans hm) l) =
      W.toEuclideanLin (∑ l : Fin (j.val + 1), c l • EuclideanSpace.single
        (Fin.castLE (hj1.trans hm) l) 1) by simp only [map_sum, map_smul, ← hcolW]] at hcol_T
    have hi_eval := congr_arg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ v i)
      (injective_toEuclideanLin hW hcol_T)
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single] at hi_eval
    rw [← hi_eval]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : Fin.castLE (hj1.trans hm) l ≠ i := fun h ↦ by
      rw [Fin.ext_iff] at h; simp at h; omega
    simp [hne.symm]
  · rintro ⟨T, -, hT, hWT⟩
    refine ⟨hli_W'.comp (Fin.castLE hm) (Fin.castLE_injective hm), fun i hi ↦ ?_⟩
    rw [← hw.2 i hi]
    have hle : Submodule.span 𝕜 (Set.range fun j : Fin i ↦
          colW' (Fin.castLE (hi.trans hm) j)) ≤
        Submodule.span 𝕜 (Set.range fun j : Fin i ↦ colW (Fin.castLE (hi.trans hm) j)) := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; dsimp only
      have hcol_T : colW' (Fin.castLE (hi.trans hm) j) =
          ∑ r : Fin n, T r (Fin.castLE (hi.trans hm) j) • colW r := by
        rw [hcolW', hWT, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
        change W.toEuclideanLin (T.toEuclideanLin
          (EuclideanSpace.single (Fin.castLE (hi.trans hm) j) 1)) = _
        have hvec : WithLp.toLp 2 (fun r ↦ T r (Fin.castLE (hi.trans hm) j)) =
            ∑ r : Fin n, T r (Fin.castLE (hi.trans hm) j) • EuclideanSpace.single r 1 := by
          apply WithLp.ofLp_injective 2; ext k; simp [EuclideanSpace.single, Pi.single_apply]
        rw [toEuclideanLin_single_eq_toLp, hvec, map_sum]; simp only [map_smul, ← hcolW]
      rw [hcol_T]; refine Submodule.sum_mem _ fun r _ ↦ ?_
      by_cases hri : (r : ℕ) < i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨r.val, hri⟩, rfl⟩)
      · rw [hT r _ (lt_of_lt_of_le j.isLt hi) (lt_of_lt_of_le j.isLt (not_lt.mp hri)), zero_smul]
        exact Submodule.zero_mem _
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hli₁ := hli_W'.comp (Fin.castLE (hi.trans hm)) (Fin.castLE_injective _)
    have hli₂ := hli_W.comp (Fin.castLE (hi.trans hm)) (Fin.castLE_injective _)
    rw [show (fun j : Fin i ↦ (fun j ↦ WithLp.toLp 2 fun r ↦ W' r (Fin.castLE hm j))
        (Fin.castLE hi j)) = colW' ∘ Fin.castLE (hi.trans hm) from rfl,
      show (fun j : Fin i ↦ (fun j ↦ WithLp.toLp 2 fun r ↦ W r (Fin.castLE hm j))
        (Fin.castLE hi j)) = colW ∘ Fin.castLE (hi.trans hm) from rfl,
      finrank_span_eq_card hli₁, finrank_span_eq_card hli₂]

end BlockUpperTriangular

/-! ### 5. Concrete `Fin 2` non-vacuity and separation witnesses -/

section FinTwoWitness

/-- Concrete `[Nontrivial]` witness on `Matrix (Fin 2) (Fin 2) ℝ`: for $M = \mathrm{diag}(1, 4)$,
$A = \mathrm{diag}(1, 2)$, $b = (1, 1)$, step-`1` $M$-weighted GMRES strictly improves the $M$-norm
residual over unweighted GMRES and step `2` reaches $A^{-1} b$. -/
theorem exists_weightedGmresIterate_fin_two :
    ∃ (M A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      M.PosDef ∧ M ≠ 1 ∧ IsUnit A ∧
        M.weightedGmresIterate A b 0 1 ≠ A.gmresIterate b 0 1 ∧
        M.energyNorm (b - A.toEuclideanLin (M.weightedGmresIterate A b 0 1)) <
          M.energyNorm (b - A.toEuclideanLin (A.gmresIterate b 0 1)) ∧
        M.weightedGmresIterate A b 0 2 = A⁻¹.toEuclideanLin b := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hM : M.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_ne : M ≠ 1 := fun h ↦ by have h11 := congr_fun (congr_fun h 1) 1; simp [M] at h11
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    norm_num [Fin.prod_univ_two]
  have hres_vec (c : ℝ) :
      b - A.toEuclideanLin (c • b) = WithLp.toLp 2 ![1 - c, 1 - 2 * c] := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [A, b, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]; ring
  have hM_le : M.energyNorm (b - A.toEuclideanLin (M.weightedGmresIterate A b 0 1)) ≤
      Real.sqrt (4 / 17) := by
    refine ((isLeast_energyNorm_sub_weightedGmresIterate hM hA b 0 1).2 ⟨(9 / 17 : ℝ) • b, by
        simp only [map_zero, sub_zero, Module.End.krylovSubspace_one]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton b)),
      rfl⟩).trans_eq ?_
    rw [energyNorm_def, RCLike.re_to_real]; congr 1; rw [hres_vec, PiLp.inner_apply]
    simp [M, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hgm_mem := gmresIterate_sub_mem_krylovSubspace hA b 0 1
  simp only [map_zero, sub_zero, Module.End.krylovSubspace_one,
    Submodule.mem_span_singleton] at hgm_mem
  obtain ⟨c, hc⟩ := hgm_mem; have hgm_eq : A.gmresIterate b 0 1 = c • b := hc.symm
  have hc_val : c = 3 / 5 := by
    have hL := (isLeast_norm_sub_gmresIterate hA b 0 1).2 ⟨(3 / 5 : ℝ) • b, by
      simp only [map_zero, sub_zero, Module.End.krylovSubspace_one, Submodule.mem_span_singleton]
      exact ⟨3 / 5, rfl⟩, rfl⟩
    rw [hgm_eq] at hL
    have hsq : ‖b - A.toEuclideanLin (c • b)‖ ^ 2 ≤
        ‖b - A.toEuclideanLin ((3 / 5 : ℝ) • b)‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hL)
    simp only [hres_vec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    norm_num at hsq; nlinarith [sq_nonneg (5 * c - 3)]
  have hgm_M :
      M.energyNorm (b - A.toEuclideanLin (A.gmresIterate b 0 1)) = Real.sqrt (8 / 25) := by
    rw [hgm_eq, hc_val, energyNorm_def, RCLike.re_to_real]; congr 1; rw [hres_vec, PiLp.inner_apply]
    simp [M, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hlt : M.energyNorm (b - A.toEuclideanLin (M.weightedGmresIterate A b 0 1)) <
      M.energyNorm (b - A.toEuclideanLin (A.gmresIterate b 0 1)) :=
    lt_of_le_of_lt hM_le (by rw [hgm_M]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  exact ⟨M, A, b, hM, hM_ne, hA, fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt, hlt,
    weightedGmresIterate_eq_of_finrank_le hM hA b 0 ((Submodule.finrank_le _).trans (by simp))⟩

/-- Concrete `[Nontrivial]` non-vacuity and separation witness for `Matrix.IsBlockUpperTriangular`
on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_isBlockUpperTriangular_fin_two :
    ∃ T₁ T₂ : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit T₁ ∧ IsBlockUpperTriangular 2 T₁ ∧
      IsUnit T₂ ∧ ¬ IsBlockUpperTriangular 2 T₂ := by
  let T₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let T₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  refine ⟨T₁, T₂, by rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [T₁],
    fun i j _ hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [T₁],
    by rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [T₂],
    fun h ↦ by have h10 := h 1 0 (by norm_num) (by norm_num); simp [T₂] at h10⟩

end FinTwoWitness

end Matrix
