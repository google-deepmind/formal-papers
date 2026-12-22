module

public import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.PreimageNormalCone
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Normal Cones and Linear Subdifferential Calculus on the Real Stiefel Manifold

Submersion characterization, Fréchet and limiting normal cones, normal regularity, and
subdifferential distance bounds for linear optimization over the real Stiefel manifold
`Matrix.stiefelMatrixSet m n` inside `namespace Matrix`.

## Main declarations

* Exact normal cones and normal regularity on `Matrix.stiefelMatrixSet m n`:
  `Matrix.innerFrechetNormalCone_stiefelMatrixSet`,
  `Matrix.innerLimitingNormalCone_stiefelMatrixSet`,
  `Matrix.isNormallyRegularAt_stiefelMatrixSet`,
  `Matrix.mem_frechetNormalCone_stiefelMatrixSet_iff`,
  `Matrix.mem_limitingNormalCone_stiefelMatrixSet_iff`,
  `Matrix.limitingNormalCone_stiefelMatrixSet_eq_empty_of_notMem`.
* Linear optimization over `Matrix.stiefelMatrixSet m n`:
  `Matrix.mem_limitingSubdiff_linear_add_stiefel_iff`,
  `Matrix.mem_innerLimitingSubdiff_linear_add_stiefel_iff`,
  `Matrix.stiefelTangentProj_eq_sub_half_mul_stiefelCanonicalGrad`,
  `Matrix.infDist_zero_limitingSubdiff_linear_add_stiefel_eq_norm_starProjection`,
  `Matrix.infDist_zero_limitingSubdiff_linear_add_stiefel`,
  `Matrix.infDist_zero_limitingSubdiff_linear_add_stiefel_eq_norm_mul_canonicalGrad`,
  `Matrix.one_half_norm_stiefelCanonicalGrad_le_infDist_linear_add_stiefel`,
  `Matrix.infDist_linear_add_stiefel_le_norm_stiefelCanonicalGrad`,
  `Matrix.zero_mem_limitingSubdiff_linear_add_stiefel_iff`.
* Concrete positive and negative witnesses on `Matrix (Fin 2) (Fin 1) ℝ`:
  `Matrix.stiefelNormalCone_witness_fin2_fin1`,
  `Matrix.stiefelNormalCone_empty_witness_fin2_fin1`.

## References

* Peng Wang, Huikang Liu, Anthony Man-Cho So, *Linear Convergence of a Proximal Alternating
  Minimization Method with Extrapolation for $\ell_1$-Norm Principal Component Analysis*,
  arXiv:2107.07107 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Matrix

/-! ### 1. Frobenius Euclidean bridge and submersion preimage characterization -/

section Submersion

private noncomputable def matrixFrobEquiv (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n) where
  toLinearEquiv :=
    { toFun := fun A ↦ (EuclideanSpace.equiv (m × n) ℝ).symm (fun p ↦ A p.1 p.2)
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' A := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    change (∑ p : m × n, ‖A p.1 p.2‖ ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ)
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦ ?_
    exact (Real.rpow_natCast ‖A i j‖ 2).symm

private lemma matrixFrobEquiv_inner {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    ⟪matrixFrobEquiv m n A, matrixFrobEquiv m n B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦ ?_
  simp [matrixFrobEquiv, mul_comm]

private lemma matrixFrobEquiv_inner_symm {m n : Type*} [Fintype m] [Fintype n]
    (x y : EuclideanSpace ℝ (m × n)) :
    ⟪(matrixFrobEquiv m n).symm x, (matrixFrobEquiv m n).symm y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp

private noncomputable def dualPullbackEquiv {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    (F →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E →L[ℝ] ℝ) where
  toLinearEquiv :=
    { toFun := fun η ↦ η.comp (e : E →L[ℝ] F)
      invFun := fun ξ ↦ ξ.comp (e.symm : F →L[ℝ] E)
      left_inv := fun η ↦ ContinuousLinearMap.ext fun y ↦ by simp
      right_inv := fun ξ ↦ ContinuousLinearMap.ext fun x ↦ by simp
      map_add' := fun η₁ η₂ ↦ ContinuousLinearMap.ext fun x ↦ by simp
      map_smul' := fun c η ↦ ContinuousLinearMap.ext fun x ↦ by simp }
  norm_map' η := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg η) fun x ↦ ?_
      change |η (e x)| ≤ ‖η‖ * ‖x‖
      rw [← e.norm_map x]
      simpa [Real.norm_eq_abs] using η.le_opNorm (e x)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      change |η y| ≤ ‖η.comp (e : E →L[ℝ] F)‖ * ‖y‖
      have hy : η y = (η.comp (e : E →L[ℝ] F)) (e.symm y) := by simp
      rw [hy, ← e.symm.norm_map y]
      simpa [Real.norm_eq_abs] using (η.comp (e : E →L[ℝ] F)).le_opNorm (e.symm y)

private lemma real_frobenius_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma real_frobenius_inner_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪Aᵀ, Bᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, transpose_apply]
  exact Finset.sum_comm

private def symmSubmodule (n : Type*) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {S : Matrix n n ℝ | S.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := isSymm_zero
  smul_mem' c A hA := by
    change (c • A).IsSymm
    rw [IsSymm, transpose_smul, hA.eq]

private lemma mem_symmSubmodule_iff {n : Type*} {S : Matrix n n ℝ} :
    S ∈ symmSubmodule n ↔ S.IsSymm := Iff.rfl

private noncomputable def symmEuclSubmodule (n : Type*) [Fintype n] :
    Submodule ℝ (EuclideanSpace ℝ (n × n)) :=
  (symmSubmodule n).map (matrixFrobEquiv n n).toLinearMap

private lemma mem_symmEuclSubmodule_iff {n : Type*} [Fintype n]
    {v : EuclideanSpace ℝ (n × n)} :
    v ∈ symmEuclSubmodule n ↔ ((matrixFrobEquiv n n).symm v).IsSymm := by
  rw [symmEuclSubmodule, Submodule.mem_map]
  constructor
  · rintro ⟨S, hS, hSv⟩
    have hSv' : matrixFrobEquiv n n S = v := hSv
    rw [← hSv', LinearIsometryEquiv.symm_apply_apply]
    exact hS
  · intro hv
    exact ⟨(matrixFrobEquiv n n).symm v, hv, (matrixFrobEquiv n n).apply_symm_apply v⟩

private noncomputable def symmSubmoduleEquiv (n : Type*) [Fintype n] :
    symmSubmodule n ≃ₗᵢ[ℝ] symmEuclSubmodule n where
  toLinearEquiv :=
    { toFun := fun S ↦ ⟨matrixFrobEquiv n n S.val, mem_symmEuclSubmodule_iff.mpr (by
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact S.property)⟩
      invFun := fun v ↦ ⟨(matrixFrobEquiv n n).symm v.val, mem_symmEuclSubmodule_iff.mp v.property⟩
      left_inv := fun S ↦ Subtype.ext (by simp)
      right_inv := fun v ↦ Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (matrixFrobEquiv n n) _ _)
      map_smul' := fun c S ↦ Subtype.ext (map_smul (matrixFrobEquiv n n) c S.val) }
  norm_map' S := (matrixFrobEquiv n n).norm_map S.val

private noncomputable def euclGramBilin (m n : Type*) [Fintype m] [Fintype n] :
    EuclideanSpace ℝ (m × n) →L[ℝ] EuclideanSpace ℝ (m × n) →L[ℝ] EuclideanSpace ℝ (n × n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun y ↦
            matrixFrobEquiv n n (((matrixFrobEquiv m n).symm x)ᵀ * ((matrixFrobEquiv m n).symm y))
          map_add' := fun y₁ y₂ ↦ by simp [map_add, Matrix.mul_add]
          map_smul' := fun c y ↦ by simp [map_smul, Matrix.mul_smul] }
      map_add' := fun x₁ x₂ ↦ by
        ext y p
        simp [map_add, transpose_add, Matrix.add_mul]
      map_smul' := fun c x ↦ by
        ext y p
        simp [map_smul, transpose_smul, Matrix.smul_mul] }

private noncomputable def euclSymmetrizeCLM (n : Type*) [Fintype n] :
    EuclideanSpace ℝ (n × n) →L[ℝ] symmEuclSubmodule n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        ⟨matrixFrobEquiv n n
          ((1 / 2 : ℝ) • ((matrixFrobEquiv n n).symm v + ((matrixFrobEquiv n n).symm v)ᵀ)),
          mem_symmEuclSubmodule_iff.mpr (by
            rw [LinearIsometryEquiv.symm_apply_apply, IsSymm, transpose_smul, transpose_add,
              transpose_transpose, add_comm])⟩
      map_add' := fun u v ↦ Subtype.ext (by
        apply (matrixFrobEquiv n n).symm.injective
        rw [Submodule.coe_add, map_add]
        simp only [map_add, LinearIsometryEquiv.symm_apply_apply, transpose_add, smul_add]
        abel)
      map_smul' := fun c v ↦ Subtype.ext (by
        change matrixFrobEquiv n n ((1 / 2 : ℝ) • ((matrixFrobEquiv n n).symm (c • v) +
            ((matrixFrobEquiv n n).symm (c • v))ᵀ)) =
          (RingHom.id ℝ) c • matrixFrobEquiv n n ((1 / 2 : ℝ) • ((matrixFrobEquiv n n).symm v +
            ((matrixFrobEquiv n n).symm v)ᵀ))
        simp only [RingHom.id_apply, map_add, map_smul, transpose_smul, smul_add]
        simp_rw [smul_comm (1 / 2 : ℝ) c]) }

private lemma euclSymmetrizeCLM_of_isSymm {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) :
    (euclSymmetrizeCLM n (matrixFrobEquiv n n S) : EuclideanSpace ℝ (n × n)) =
      matrixFrobEquiv n n S := by
  apply (matrixFrobEquiv n n).symm.injective
  change (1 / 2 : ℝ) • (S + Sᵀ) = S
  rw [hS.eq]
  ext i j
  change (1 / 2 : ℝ) * (S i j + S i j) = S i j
  ring

private noncomputable def euclSubmersion (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ (m × n)) : symmEuclSubmodule n :=
  symmSubmoduleEquiv n
    ⟨((matrixFrobEquiv m n).symm x)ᵀ * ((matrixFrobEquiv m n).symm x) - 1, by
      rw [mem_symmSubmodule_iff, IsSymm, transpose_sub, transpose_one, transpose_mul,
        transpose_transpose]⟩

private lemma euclSubmersion_eq_comp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    euclSubmersion m n =
      fun x ↦ euclSymmetrizeCLM n (euclGramBilin m n x x - matrixFrobEquiv n n 1) := by
  ext x p
  let M : Matrix n n ℝ :=
    ((matrixFrobEquiv m n).symm x)ᵀ * ((matrixFrobEquiv m n).symm x) - 1
  have hsym : M.IsSymm := by
    rw [IsSymm, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
  have h1 : (euclGramBilin m n x x - matrixFrobEquiv n n 1) = matrixFrobEquiv n n M := by
    change matrixFrobEquiv n n (((matrixFrobEquiv m n).symm x)ᵀ * ((matrixFrobEquiv m n).symm x)) -
        matrixFrobEquiv n n 1 = matrixFrobEquiv n n M
    rw [← map_sub]
  have h2 := euclSymmetrizeCLM_of_isSymm hsym
  change (matrixFrobEquiv n n M) p =
    ((euclSymmetrizeCLM n (euclGramBilin m n x x - matrixFrobEquiv n n 1) :
      symmEuclSubmodule n) : EuclideanSpace ℝ (n × n)) p
  rw [h1, h2]

private lemma euclSubmersion_preimage_singleton_zero (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq n] :
    euclSubmersion m n ⁻¹' ({(0 : symmEuclSubmodule n)} : Set (symmEuclSubmodule n)) =
      matrixFrobEquiv m n '' stiefelMatrixSet m n := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · intro hx
    have hval : ((euclSubmersion m n x : symmEuclSubmodule n) :
        EuclideanSpace ℝ (n × n)) = 0 := congrArg Subtype.val hx
    have hM0 : ((matrixFrobEquiv m n).symm x)ᵀ * ((matrixFrobEquiv m n).symm x) - 1 = 0 := by
      apply (matrixFrobEquiv n n).injective
      change ((euclSubmersion m n x : symmEuclSubmodule n) : EuclideanSpace ℝ (n × n)) =
        matrixFrobEquiv n n 0
      rw [hval, map_zero]
    have hQ : (matrixFrobEquiv m n).symm x ∈ stiefelMatrixSet m n := by
      rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, ← sub_eq_zero]
      exact hM0
    exact ⟨(matrixFrobEquiv m n).symm x, hQ, by simp⟩
  · rintro ⟨Q, hQ, rfl⟩
    have hQtQ : Qᵀ * Q - 1 = 0 :=
      sub_eq_zero.mpr (isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hQ))
    apply Subtype.ext
    change matrixFrobEquiv n n (((matrixFrobEquiv m n).symm (matrixFrobEquiv m n Q))ᵀ *
      ((matrixFrobEquiv m n).symm (matrixFrobEquiv m n Q)) - 1) = 0
    rw [LinearIsometryEquiv.symm_apply_apply, hQtQ, map_zero]

private lemma contDiff_euclSubmersion {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    ContDiff ℝ ⊤ (euclSubmersion m n) := by
  rw [euclSubmersion_eq_comp]
  have hbilin : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (m × n) ↦ euclGramBilin m n x x) :=
    (euclGramBilin m n).contDiff.clm_apply contDiff_id
  exact (euclSymmetrizeCLM n).contDiff.comp (hbilin.sub contDiff_const)

private noncomputable def euclSubmersionFDeriv {m n : Type*} [Fintype m] [Fintype n]
    (Q : Matrix m n ℝ) : EuclideanSpace ℝ (m × n) →L[ℝ] symmEuclSubmodule n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        let H := (matrixFrobEquiv m n).symm v
        ⟨matrixFrobEquiv n n (Hᵀ * Q + Qᵀ * H), mem_symmEuclSubmodule_iff.mpr (by
          rw [LinearIsometryEquiv.symm_apply_apply, IsSymm, transpose_add, transpose_mul,
            transpose_mul, transpose_transpose, transpose_transpose, add_comm])⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (by
        apply (matrixFrobEquiv n n).symm.injective
        rw [Submodule.coe_add, map_add]
        simp only [map_add, LinearIsometryEquiv.symm_apply_apply, transpose_add, Matrix.add_mul,
          Matrix.mul_add]
        abel)
      map_smul' := fun c v ↦ Subtype.ext (by
        apply (matrixFrobEquiv n n).symm.injective
        rw [RingHom.id_apply, Submodule.coe_smul, map_smul]
        simp only [map_smul, LinearIsometryEquiv.symm_apply_apply, transpose_smul, Matrix.smul_mul,
          Matrix.mul_smul]
        rw [← smul_add]) }

private lemma hasFDerivAt_euclSubmersion {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) :
    HasFDerivAt (euclSubmersion m n) (euclSubmersionFDeriv Q) (matrixFrobEquiv m n Q) := by
  rw [euclSubmersion_eq_comp]
  have hgram : HasFDerivAt
      (fun x : EuclideanSpace ℝ (m × n) ↦ euclGramBilin m n x x - matrixFrobEquiv n n 1)
      ((euclGramBilin m n (matrixFrobEquiv m n Q)).comp (ContinuousLinearMap.id ℝ _) +
        (euclGramBilin m n).flip (matrixFrobEquiv m n Q)) (matrixFrobEquiv m n Q) := by
    simpa [ContinuousLinearMap.comp_id] using
      (((euclGramBilin m n).hasFDerivAt (x := matrixFrobEquiv m n Q)).clm_apply
        (hasFDerivAt_id _)).sub_const (matrixFrobEquiv n n 1)
  have hcomp := (euclSymmetrizeCLM n).hasFDerivAt.comp (matrixFrobEquiv m n Q) hgram
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_)
  let H : Matrix m n ℝ := (matrixFrobEquiv m n).symm v
  have hsym : (Hᵀ * Q + Qᵀ * H).IsSymm := by
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, add_comm]
  have hsum : euclGramBilin m n (matrixFrobEquiv m n Q) v +
      (euclGramBilin m n).flip (matrixFrobEquiv m n Q) v =
      matrixFrobEquiv n n (Hᵀ * Q + Qᵀ * H) := by
    change matrixFrobEquiv n n
        (((matrixFrobEquiv m n).symm (matrixFrobEquiv m n Q))ᵀ * H) +
      matrixFrobEquiv n n
        (Hᵀ * ((matrixFrobEquiv m n).symm (matrixFrobEquiv m n Q))) =
      matrixFrobEquiv n n (Hᵀ * Q + Qᵀ * H)
    rw [LinearIsometryEquiv.symm_apply_apply, ← map_add, add_comm (Qᵀ * H)]
  change ((euclSymmetrizeCLM n (euclGramBilin m n (matrixFrobEquiv m n Q) v +
      (euclGramBilin m n).flip (matrixFrobEquiv m n Q) v) : symmEuclSubmodule n) :
      EuclideanSpace ℝ (n × n)) = matrixFrobEquiv n n (Hᵀ * Q + Qᵀ * H)
  rw [hsum, euclSymmetrizeCLM_of_isSymm hsym]

private lemma fderiv_euclSubmersion_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) :
    fderiv ℝ (euclSubmersion m n) (matrixFrobEquiv m n Q) = euclSubmersionFDeriv Q :=
  (hasFDerivAt_euclSubmersion Q).fderiv

private lemma surjective_fderiv_euclSubmersion {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q ∈ stiefelMatrixSet m n) :
    Function.Surjective (fderiv ℝ (euclSubmersion m n) (matrixFrobEquiv m n Q)) := by
  rw [fderiv_euclSubmersion_eq Q]
  have hQtQ : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hQ)
  intro S
  let S₀ : Matrix n n ℝ := (matrixFrobEquiv n n).symm S.val
  have hS : S₀ᵀ = S₀ := (mem_symmEuclSubmodule_iff.mp S.property).eq
  refine ⟨matrixFrobEquiv m n ((1 / 2 : ℝ) • (Q * S₀)), Subtype.ext ?_⟩
  change matrixFrobEquiv n n
      (((matrixFrobEquiv m n).symm (matrixFrobEquiv m n ((1 / 2 : ℝ) • (Q * S₀))))ᵀ * Q +
        Qᵀ * ((matrixFrobEquiv m n).symm (matrixFrobEquiv m n ((1 / 2 : ℝ) • (Q * S₀))))) =
    S.val
  rw [LinearIsometryEquiv.symm_apply_apply, transpose_smul, transpose_mul, hS, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQtQ, Matrix.mul_one,
    Matrix.one_mul, ← smul_add]
  have hhalf : (1 / 2 : ℝ) • (S₀ + S₀) = S₀ := by
    ext i j
    change (1 / 2 : ℝ) * (S₀ i j + S₀ i j) = S₀ i j
    ring
  rw [hhalf]
  exact (matrixFrobEquiv n n).apply_symm_apply S.val

private lemma adjoint_fderiv_euclSubmersion_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n ℝ) (S : symmEuclSubmodule n) :
    ContinuousLinearMap.adjoint (fderiv ℝ (euclSubmersion m n) (matrixFrobEquiv m n Q)) S =
      matrixFrobEquiv m n ((2 : ℝ) • (Q * (matrixFrobEquiv n n).symm S.val)) := by
  let S₀ : Matrix n n ℝ := (matrixFrobEquiv n n).symm S.val
  have hS : S₀ᵀ = S₀ := (mem_symmEuclSubmodule_iff.mp S.property).eq
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, fderiv_euclSubmersion_eq Q]
  let H : Matrix m n ℝ := (matrixFrobEquiv m n).symm v
  have hS_eq : (S : EuclideanSpace ℝ (n × n)) = matrixFrobEquiv n n S₀ :=
    ((matrixFrobEquiv n n).apply_symm_apply S.val).symm
  change ⟪(S : EuclideanSpace ℝ (n × n)), matrixFrobEquiv n n (Hᵀ * Q + Qᵀ * H)⟫_ℝ =
    ⟪matrixFrobEquiv m n ((2 : ℝ) • (Q * S₀)), v⟫_ℝ
  rw [hS_eq, matrixFrobEquiv_inner, ← (matrixFrobEquiv m n).apply_symm_apply v,
    matrixFrobEquiv_inner]
  change ⟪S₀, Hᵀ * Q + Qᵀ * H⟫_ℝ = ⟪(2 : ℝ) • (Q * S₀), H⟫_ℝ
  have h1 : ⟪S₀, Hᵀ * Q⟫_ℝ = ⟪S₀, Qᵀ * H⟫_ℝ := by
    calc ⟪S₀, Hᵀ * Q⟫_ℝ
        = ⟪S₀ᵀ, (Hᵀ * Q)ᵀ⟫_ℝ := (real_frobenius_inner_transpose _ _).symm
      _ = ⟪S₀, Qᵀ * H⟫_ℝ := by rw [hS, transpose_mul, transpose_transpose]
  have h2 : ⟪S₀, Qᵀ * H⟫_ℝ = ⟪Q * S₀, H⟫_ℝ := by
    rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul, hS,
      Matrix.mul_assoc]
  rw [inner_add_right, h1, h2, frobenius_inner_smul_left, RCLike.conj_to_real]
  ring

private lemma innerFrechetNormalCone_eucl_stiefel {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q ∈ stiefelMatrixSet m n) :
    VariationalAnalysis.innerFrechetNormalCone (matrixFrobEquiv m n '' stiefelMatrixSet m n)
        (matrixFrobEquiv m n Q) =
      matrixFrobEquiv m n '' (stiefelNormalSubspace Q : Set (Matrix m n ℝ)) := by
  rw [← euclSubmersion_preimage_singleton_zero m n]
  have hΦ : ContDiffAt ℝ 1 (euclSubmersion m n) (matrixFrobEquiv m n Q) :=
    ((contDiff_euclSubmersion (m := m) (n := n)).of_le le_top).contDiffAt
  rw [VariationalAnalysis.innerFrechetNormalCone_preimage_eq_of_contDiffAt_surjective hΦ
    (surjective_fderiv_euclSubmersion hQ)]
  have hQ0 : euclSubmersion m n (matrixFrobEquiv m n Q) = 0 := by
    have hmem : matrixFrobEquiv m n Q ∈
        euclSubmersion m n ⁻¹' ({(0 : symmEuclSubmodule n)} : Set (symmEuclSubmodule n)) := by
      rw [euclSubmersion_preimage_singleton_zero]
      exact ⟨Q, hQ, rfl⟩
    simpa using hmem
  rw [hQ0, VariationalAnalysis.innerFrechetNormalCone_singleton_self]
  ext w
  simp only [Set.mem_image, Set.mem_univ, true_and, SetLike.mem_coe,
    mem_stiefelNormalSubspace_iff, adjoint_fderiv_euclSubmersion_apply]
  constructor
  · rintro ⟨S, rfl⟩
    let S₀ : Matrix n n ℝ := (matrixFrobEquiv n n).symm S.val
    refine ⟨(2 : ℝ) • (Q * S₀),
      ⟨(2 : ℝ) • S₀, ?_, (Matrix.mul_smul Q 2 S₀).symm⟩, rfl⟩
    rw [IsSymm, transpose_smul, (mem_symmEuclSubmodule_iff.mp S.property).eq]
  · rintro ⟨N, ⟨S, hS, rfl⟩, rfl⟩
    let S₀ : symmEuclSubmodule n := ⟨matrixFrobEquiv n n ((1 / 2 : ℝ) • S),
      mem_symmEuclSubmodule_iff.mpr (by
        rw [LinearIsometryEquiv.symm_apply_apply, IsSymm, transpose_smul, hS.eq])⟩
    refine ⟨S₀, congrArg (matrixFrobEquiv m n) ?_⟩
    change (2 : ℝ) • (Q * (matrixFrobEquiv n n).symm (matrixFrobEquiv n n ((1 / 2 : ℝ) • S))) =
      Q * S
    rw [LinearIsometryEquiv.symm_apply_apply, ← Matrix.mul_smul, smul_smul]
    norm_num

private lemma innerLimitingNormalCone_eucl_stiefel {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q ∈ stiefelMatrixSet m n) :
    VariationalAnalysis.innerLimitingNormalCone (matrixFrobEquiv m n '' stiefelMatrixSet m n)
        (matrixFrobEquiv m n Q) =
      matrixFrobEquiv m n '' (stiefelNormalSubspace Q : Set (Matrix m n ℝ)) := by
  rw [← euclSubmersion_preimage_singleton_zero m n]
  have hΦ : ContDiffAt ℝ 1 (euclSubmersion m n) (matrixFrobEquiv m n Q) :=
    ((contDiff_euclSubmersion (m := m) (n := n)).of_le le_top).contDiffAt
  have hQ0 : euclSubmersion m n (matrixFrobEquiv m n Q) = 0 := by
    have hmem : matrixFrobEquiv m n Q ∈
        euclSubmersion m n ⁻¹' ({(0 : symmEuclSubmodule n)} : Set (symmEuclSubmodule n)) := by
      rw [euclSubmersion_preimage_singleton_zero]
      exact ⟨Q, hQ, rfl⟩
    simpa using hmem
  have hclosed : ∃ W ∈ nhds (euclSubmersion m n (matrixFrobEquiv m n Q)),
      IsClosed (({(0 : symmEuclSubmodule n)} : Set (symmEuclSubmodule n)) ∩ W) :=
    ⟨Set.univ, Filter.univ_mem, by simp⟩
  rw [VariationalAnalysis.innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective hΦ
    (by simp [hQ0]) hclosed (surjective_fderiv_euclSubmersion hQ)]
  rw [hQ0, VariationalAnalysis.innerLimitingNormalCone_singleton_self]
  ext w
  simp only [Set.mem_image, Set.mem_univ, true_and, SetLike.mem_coe,
    mem_stiefelNormalSubspace_iff, adjoint_fderiv_euclSubmersion_apply]
  constructor
  · rintro ⟨S, rfl⟩
    let S₀ : Matrix n n ℝ := (matrixFrobEquiv n n).symm S.val
    refine ⟨(2 : ℝ) • (Q * S₀),
      ⟨(2 : ℝ) • S₀, ?_, (Matrix.mul_smul Q 2 S₀).symm⟩, rfl⟩
    rw [IsSymm, transpose_smul, (mem_symmEuclSubmodule_iff.mp S.property).eq]
  · rintro ⟨N, ⟨S, hS, rfl⟩, rfl⟩
    let S₀ : symmEuclSubmodule n := ⟨matrixFrobEquiv n n ((1 / 2 : ℝ) • S),
      mem_symmEuclSubmodule_iff.mpr (by
        rw [LinearIsometryEquiv.symm_apply_apply, IsSymm, transpose_smul, hS.eq])⟩
    refine ⟨S₀, congrArg (matrixFrobEquiv m n) ?_⟩
    change (2 : ℝ) • (Q * (matrixFrobEquiv n n).symm (matrixFrobEquiv n n ((1 / 2 : ℝ) • S))) =
      Q * S
    rw [LinearIsometryEquiv.symm_apply_apply, ← Matrix.mul_smul, smul_smul]
    norm_num

private lemma mem_innerFrechetNormalCone_matrix_iff_eucl {m n : Type*} [Fintype m] [Fintype n]
    {S : Set (Matrix m n ℝ)} {Q N : Matrix m n ℝ} :
    N ∈ VariationalAnalysis.innerFrechetNormalCone S Q ↔
      matrixFrobEquiv m n N ∈
        VariationalAnalysis.innerFrechetNormalCone (matrixFrobEquiv m n '' S)
          (matrixFrobEquiv m n Q) := by
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos,
    VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
  constructor
  · rintro ⟨hQ, h⟩
    refine ⟨⟨Q, hQ, rfl⟩, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩ hnorm
    rw [← map_sub, (matrixFrobEquiv m n).norm_map] at hnorm ⊢
    rw [matrixFrobEquiv_inner]
    exact hball Y hY hnorm
  · rintro ⟨⟨Q', hQ', hQQ'⟩, h⟩
    have hQ : Q ∈ S := by
      have heq : Q' = Q := (matrixFrobEquiv m n).injective hQQ'
      exact heq ▸ hQ'
    refine ⟨hQ, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun Y hY hnorm ↦ ?_⟩
    have hmem := hball (matrixFrobEquiv m n Y) ⟨Y, hY, rfl⟩
      (by simpa [← map_sub, (matrixFrobEquiv m n).norm_map] using hnorm)
    simpa [← map_sub, (matrixFrobEquiv m n).norm_map, matrixFrobEquiv_inner] using hmem

private lemma mem_innerLimitingNormalCone_matrix_iff_eucl {m n : Type*} [Fintype m] [Fintype n]
    {S : Set (Matrix m n ℝ)} {Q N : Matrix m n ℝ} :
    N ∈ VariationalAnalysis.innerLimitingNormalCone S Q ↔
      matrixFrobEquiv m n N ∈
        VariationalAnalysis.innerLimitingNormalCone (matrixFrobEquiv m n '' S)
          (matrixFrobEquiv m n Q) := by
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq,
    VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
  constructor
  · rintro ⟨u, w, huS, hu, hw, hmem⟩
    exact ⟨fun k ↦ matrixFrobEquiv m n (u k), fun k ↦ matrixFrobEquiv m n (w k),
      fun k ↦ ⟨u k, huS k, rfl⟩, (matrixFrobEquiv m n).continuous.tendsto Q |>.comp hu,
      (matrixFrobEquiv m n).continuous.tendsto N |>.comp hw,
      fun k ↦ mem_innerFrechetNormalCone_matrix_iff_eucl.mp (hmem k)⟩
  · rintro ⟨u, w, huS, hu, hw, hmem⟩
    have hu' := ((matrixFrobEquiv m n).symm.continuous.tendsto (matrixFrobEquiv m n Q)).comp hu
    rw [LinearIsometryEquiv.symm_apply_apply] at hu'
    have hw' := ((matrixFrobEquiv m n).symm.continuous.tendsto (matrixFrobEquiv m n N)).comp hw
    rw [LinearIsometryEquiv.symm_apply_apply] at hw'
    refine ⟨fun k ↦ (matrixFrobEquiv m n).symm (u k), fun k ↦ (matrixFrobEquiv m n).symm (w k),
      fun k ↦ ?_, hu', hw', fun k ↦ ?_⟩
    · rcases huS k with ⟨Y, hY, hYu⟩
      simpa [← hYu] using hY
    · rw [mem_innerFrechetNormalCone_matrix_iff_eucl, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply]
      exact hmem k

private lemma frechetNormalCone_eucl_eq_toDual_innerFrechetNormalCone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (S : Set H) (x : H) :
    VariationalAnalysis.frechetNormalCone S x =
      InnerProductSpace.toDual ℝ H '' VariationalAnalysis.innerFrechetNormalCone S x := by
  ext ξ
  simp only [Set.mem_image, VariationalAnalysis.mem_innerFrechetNormalCone_iff]
  constructor
  · intro hξ
    refine ⟨(InnerProductSpace.toDual ℝ H).symm ξ, ?_,
      (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ⟩
    have heq : innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
      change InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ
      exact (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ
    rwa [heq]
  · rintro ⟨v, hv, rfl⟩
    exact hv

private lemma limitingNormalCone_eucl_eq_toDual_innerLimitingNormalCone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (S : Set H) (x : H) :
    VariationalAnalysis.limitingNormalCone S x =
      InnerProductSpace.toDual ℝ H '' VariationalAnalysis.innerLimitingNormalCone S x := by
  ext ξ
  simp only [Set.mem_image, VariationalAnalysis.mem_innerLimitingNormalCone_iff]
  constructor
  · intro hξ
    refine ⟨(InnerProductSpace.toDual ℝ H).symm ξ, ?_,
      (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ⟩
    have heq : innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
      change InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ
      exact (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ
    rwa [heq]
  · rintro ⟨v, hv, rfl⟩
    exact hv

private lemma preimage_eucl_image_eq {m n : Type*} [Fintype m] [Fintype n]
    (S : Set (Matrix m n ℝ)) :
    ((matrixFrobEquiv m n).toContinuousLinearEquiv) ⁻¹' (matrixFrobEquiv m n '' S) = S := by
  ext Q
  simp

end Submersion

/-! ### 2. Exact normal cones and normal regularity of `stiefelMatrixSet` -/

section NormalCones

/-- For `Q ∈ stiefelMatrixSet m n`, the primal Fréchet normal cone
`VariationalAnalysis.innerFrechetNormalCone (stiefelMatrixSet m n) Q` equals the Stiefel normal
subspace `(stiefelNormalSubspace Q : Set (Matrix m n ℝ))`. -/
theorem innerFrechetNormalCone_stiefelMatrixSet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q ∈ stiefelMatrixSet m n) :
    VariationalAnalysis.innerFrechetNormalCone (stiefelMatrixSet m n) Q =
      (stiefelNormalSubspace Q : Set (Matrix m n ℝ)) := by
  ext N
  rw [mem_innerFrechetNormalCone_matrix_iff_eucl, innerFrechetNormalCone_eucl_stiefel hQ,
    (matrixFrobEquiv m n).injective.mem_set_image]

/-- For `Q ∈ stiefelMatrixSet m n`, the primal limiting normal cone
`VariationalAnalysis.innerLimitingNormalCone (stiefelMatrixSet m n) Q` equals the Stiefel normal
subspace `(stiefelNormalSubspace Q : Set (Matrix m n ℝ))`. -/
theorem innerLimitingNormalCone_stiefelMatrixSet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q ∈ stiefelMatrixSet m n) :
    VariationalAnalysis.innerLimitingNormalCone (stiefelMatrixSet m n) Q =
      (stiefelNormalSubspace Q : Set (Matrix m n ℝ)) := by
  ext N
  rw [mem_innerLimitingNormalCone_matrix_iff_eucl, innerLimitingNormalCone_eucl_stiefel hQ,
    (matrixFrobEquiv m n).injective.mem_set_image]

/-- The Stiefel manifold `Matrix.stiefelMatrixSet m n` is normally regular at every
`Q ∈ stiefelMatrixSet m n`. -/
theorem isNormallyRegularAt_stiefelMatrixSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Q : Matrix m n ℝ} (hQ : Q ∈ stiefelMatrixSet m n) :
    VariationalAnalysis.IsNormallyRegularAt (stiefelMatrixSet m n) Q := by
  rw [VariationalAnalysis.isNormallyRegularAt_iff]
  refine ⟨hQ, ?_⟩
  ext ξ
  let e := (matrixFrobEquiv m n).toContinuousLinearEquiv
  have hpre : e ⁻¹' (matrixFrobEquiv m n '' stiefelMatrixSet m n) = stiefelMatrixSet m n :=
    preimage_eucl_image_eq (stiefelMatrixSet m n)
  conv_lhs => rw [← hpre]
  conv_rhs => rw [← hpre]
  rw [VariationalAnalysis.mem_limitingNormalCone_preimage_iff e,
    VariationalAnalysis.mem_frechetNormalCone_preimage_iff e]
  change _ ∈ VariationalAnalysis.limitingNormalCone (matrixFrobEquiv m n '' stiefelMatrixSet m n)
      (matrixFrobEquiv m n Q) ↔
    _ ∈ VariationalAnalysis.frechetNormalCone (matrixFrobEquiv m n '' stiefelMatrixSet m n)
      (matrixFrobEquiv m n Q)
  rw [limitingNormalCone_eucl_eq_toDual_innerLimitingNormalCone,
    frechetNormalCone_eucl_eq_toDual_innerFrechetNormalCone,
    innerLimitingNormalCone_eucl_stiefel hQ,
    innerFrechetNormalCone_eucl_stiefel hQ]

/-- Dual-space membership characterization of the Fréchet normal cone to
`Matrix.stiefelMatrixSet m n` at `Q ∈ stiefelMatrixSet m n`:
`ξ ∈ frechetNormalCone (stiefelMatrixSet m n) Q` iff `∃ S, S.IsSymm ∧ ∀ H, ξ H = ⟪Q * S, H⟫_ℝ`.
-/
theorem mem_frechetNormalCone_stiefelMatrixSet_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q ∈ stiefelMatrixSet m n) {ξ} :
    ξ ∈ VariationalAnalysis.frechetNormalCone (stiefelMatrixSet m n) Q ↔
      ∃ S : Matrix n n ℝ, S.IsSymm ∧ ∀ H : Matrix m n ℝ, ξ H = ⟪Q * S, H⟫_ℝ := by
  let e := (matrixFrobEquiv m n).toContinuousLinearEquiv
  have hpre : e ⁻¹' (matrixFrobEquiv m n '' stiefelMatrixSet m n) = stiefelMatrixSet m n :=
    preimage_eucl_image_eq (stiefelMatrixSet m n)
  conv_lhs => rw [← hpre]
  rw [VariationalAnalysis.mem_frechetNormalCone_preimage_iff e]
  change ξ.comp e.symm.toContinuousLinearMap ∈
      VariationalAnalysis.frechetNormalCone (matrixFrobEquiv m n '' stiefelMatrixSet m n)
        (matrixFrobEquiv m n Q) ↔ _
  rw [frechetNormalCone_eucl_eq_toDual_innerFrechetNormalCone,
    innerFrechetNormalCone_eucl_stiefel hQ, Set.mem_image]
  constructor
  · rintro ⟨w, ⟨N, hN, rfl⟩, hw⟩
    rcases mem_stiefelNormalSubspace_iff.mp hN with ⟨S, hS, rfl⟩
    refine ⟨S, hS, fun H ↦ ?_⟩
    have happ := DFunLike.congr_fun hw (matrixFrobEquiv m n H)
    change ⟪matrixFrobEquiv m n (Q * S), matrixFrobEquiv m n H⟫_ℝ = ξ H at happ
    rw [matrixFrobEquiv_inner] at happ
    exact happ.symm
  · rintro ⟨S, hS, hξ⟩
    refine ⟨matrixFrobEquiv m n (Q * S), ⟨Q * S, mul_mem_stiefelNormalSubspace_of_isSymm Q hS, rfl⟩,
      ContinuousLinearMap.ext fun v ↦ ?_⟩
    change ⟪matrixFrobEquiv m n (Q * S), v⟫_ℝ = ξ ((matrixFrobEquiv m n).symm v)
    rw [← (matrixFrobEquiv m n).apply_symm_apply v, matrixFrobEquiv_inner,
      LinearIsometryEquiv.symm_apply_apply]
    exact (hξ ((matrixFrobEquiv m n).symm v)).symm

/-- Dual-space membership characterization of the limiting normal cone to
`Matrix.stiefelMatrixSet m n` at `Q ∈ stiefelMatrixSet m n`:
`ξ ∈ limitingNormalCone (stiefelMatrixSet m n) Q` iff `∃ S, S.IsSymm ∧ ∀ H, ξ H = ⟪Q * S, H⟫_ℝ`.
-/
theorem mem_limitingNormalCone_stiefelMatrixSet_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q ∈ stiefelMatrixSet m n) {ξ} :
    ξ ∈ VariationalAnalysis.limitingNormalCone (stiefelMatrixSet m n) Q ↔
      ∃ S : Matrix n n ℝ, S.IsSymm ∧ ∀ H : Matrix m n ℝ, ξ H = ⟪Q * S, H⟫_ℝ := by
  have hreg := (isNormallyRegularAt_stiefelMatrixSet hQ).2
  rw [hreg, mem_frechetNormalCone_stiefelMatrixSet_iff hQ]

/-- Outside `Matrix.stiefelMatrixSet m n`, the limiting normal cone is empty. -/
theorem limitingNormalCone_stiefelMatrixSet_eq_empty_of_notMem {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q ∉ stiefelMatrixSet m n) :
    VariationalAnalysis.limitingNormalCone (stiefelMatrixSet m n) Q = ∅ :=
  Set.eq_empty_of_forall_notMem fun ξ hξ ↦
    hQ (VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone
      (isClosed_stiefelMatrixSet m n) ⟨ξ, hξ⟩)

end NormalCones

/-! ### 3. Linear optimization over the Stiefel manifold and subdifferential distance bounds -/

section LinearSubdiff

private noncomputable def frobDualCLM {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :=
  dualPullbackEquiv (matrixFrobEquiv m n)
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (m × n)) (matrixFrobEquiv m n A))

@[simp]
private lemma frobDualCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (A H : Matrix m n ℝ) : frobDualCLM A H = ⟪A, H⟫_ℝ := by
  change ⟪matrixFrobEquiv m n A, matrixFrobEquiv m n H⟫_ℝ = ⟪A, H⟫_ℝ
  exact matrixFrobEquiv_inner A H

/-- Exact limiting subdifferential of
`Z ↦ (⟪A, Z⟫_ℝ : EReal) + charIndicator (stiefelMatrixSet m n) Z` at `Q`:
`ξ ∈ limitingSubdiff g Q` iff `Q ∈ stiefelMatrixSet m n` and `∀ H, ξ H = ⟪A + N, H⟫_ℝ` for
some `N ∈ stiefelNormalSubspace Q`. -/
theorem mem_limitingSubdiff_linear_add_stiefel_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A Q : Matrix m n ℝ} {ξ} :
    ξ ∈ VariationalAnalysis.limitingSubdiff
        (fun Z : Matrix m n ℝ ↦
          (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (stiefelMatrixSet m n) Z) Q ↔
      Q ∈ stiefelMatrixSet m n ∧ ∃ N ∈ stiefelNormalSubspace Q,
        ∀ H : Matrix m n ℝ, ξ H = ⟪A + N, H⟫_ℝ := by
  have hfun' : (fun Z : Matrix m n ℝ ↦
      (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (stiefelMatrixSet m n) Z) =
      fun Z : Matrix m n ℝ ↦
        VariationalAnalysis.charIndicator (stiefelMatrixSet m n) Z + (frobDualCLM A Z : EReal) := by
    ext Z
    rw [add_comm, frobDualCLM_apply]
  rw [hfun', VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (frobDualCLM A).contDiff.contDiffAt,
    (frobDualCLM A).fderiv,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed
      (isClosed_stiefelMatrixSet m n)]
  by_cases hQ : Q ∈ stiefelMatrixSet m n
  · rw [mem_limitingNormalCone_stiefelMatrixSet_iff hQ]
    simp only [hQ, true_and]
    constructor
    · rintro ⟨S, hS, hsub⟩
      refine ⟨Q * S, mul_mem_stiefelNormalSubspace_of_isSymm Q hS, fun H ↦ ?_⟩
      have hsubH := hsub H
      simp only [sub_apply, frobDualCLM_apply] at hsubH
      rw [inner_add_left, ← hsubH]
      ring
    · rintro ⟨N, hN, hξ⟩
      rcases mem_stiefelNormalSubspace_iff.mp hN with ⟨S, hS, rfl⟩
      refine ⟨S, hS, fun H ↦ ?_⟩
      simp only [sub_apply, frobDualCLM_apply]
      rw [hξ H, inner_add_left]
      ring
  · simp only [hQ, false_and, iff_false]
    rw [limitingNormalCone_stiefelMatrixSet_eq_empty_of_notMem hQ]
    exact Set.notMem_empty _

private lemma mem_innerFrechetSubdiff_matrix_iff_eucl {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → EReal} {Q V : Matrix m n ℝ} :
    V ∈ VariationalAnalysis.innerFrechetSubdiff f Q ↔
      matrixFrobEquiv m n V ∈
        VariationalAnalysis.innerFrechetSubdiff (fun x ↦ f ((matrixFrobEquiv m n).symm x))
          (matrixFrobEquiv m n Q) := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  simp only [LinearIsometryEquiv.symm_apply_apply]
  constructor
  · rintro ⟨hb, ht, h⟩
    refine ⟨hb, ht, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hy' : ‖(matrixFrobEquiv m n).symm y - Q‖ < δ := by
      have heq : (matrixFrobEquiv m n).symm y - Q =
          (matrixFrobEquiv m n).symm (y - matrixFrobEquiv m n Q) := by
        simp [map_sub]
      rw [heq, (matrixFrobEquiv m n).symm.norm_map]
      exact hy
    have h1 := hball ((matrixFrobEquiv m n).symm y) hy'
    have hnorm : ‖y - matrixFrobEquiv m n Q‖ = ‖(matrixFrobEquiv m n).symm y - Q‖ := by
      have heq : (matrixFrobEquiv m n).symm y - Q =
          (matrixFrobEquiv m n).symm (y - matrixFrobEquiv m n Q) := by
        simp [map_sub]
      rw [heq, (matrixFrobEquiv m n).symm.norm_map]
    have hin : ⟪matrixFrobEquiv m n V, y - matrixFrobEquiv m n Q⟫_ℝ =
        ⟪V, (matrixFrobEquiv m n).symm y - Q⟫_ℝ := by
      rw [← matrixFrobEquiv_inner, map_sub, LinearIsometryEquiv.apply_symm_apply]
    rwa [hnorm, hin]
  · rintro ⟨hb, ht, h⟩
    refine ⟨hb, ht, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun Y hY ↦ ?_⟩
    have hY' : ‖matrixFrobEquiv m n Y - matrixFrobEquiv m n Q‖ < δ := by
      rw [← map_sub, (matrixFrobEquiv m n).norm_map]
      exact hY
    have h1 := hball (matrixFrobEquiv m n Y) hY'
    have hnorm : ‖matrixFrobEquiv m n Y - matrixFrobEquiv m n Q‖ = ‖Y - Q‖ := by
      rw [← map_sub, (matrixFrobEquiv m n).norm_map]
    have hin : ⟪matrixFrobEquiv m n V, matrixFrobEquiv m n Y - matrixFrobEquiv m n Q⟫_ℝ =
        ⟪V, Y - Q⟫_ℝ := by
      rw [← map_sub, matrixFrobEquiv_inner]
    simpa [hnorm, hin] using h1

private lemma mem_innerLimitingSubdiff_matrix_iff_eucl {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → EReal} {Q V : Matrix m n ℝ} :
    V ∈ VariationalAnalysis.innerLimitingSubdiff f Q ↔
      matrixFrobEquiv m n V ∈
        VariationalAnalysis.innerLimitingSubdiff (fun x ↦ f ((matrixFrobEquiv m n).symm x))
          (matrixFrobEquiv m n Q) := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  simp only [LinearIsometryEquiv.symm_apply_apply]
  constructor
  · rintro ⟨hb, ht, u, d, hmem, hu, hval, hd⟩
    exact ⟨hb, ht, fun k ↦ matrixFrobEquiv m n (u k), fun k ↦ matrixFrobEquiv m n (d k),
      fun k ↦ mem_innerFrechetSubdiff_matrix_iff_eucl.mp (hmem k),
      (matrixFrobEquiv m n).continuous.tendsto Q |>.comp hu,
      by simpa using hval,
      (matrixFrobEquiv m n).continuous.tendsto V |>.comp hd⟩
  · rintro ⟨hb, ht, u, d, hmem, hu, hval, hd⟩
    have hu' := ((matrixFrobEquiv m n).symm.continuous.tendsto (matrixFrobEquiv m n Q)).comp hu
    rw [LinearIsometryEquiv.symm_apply_apply] at hu'
    have hd' := ((matrixFrobEquiv m n).symm.continuous.tendsto (matrixFrobEquiv m n V)).comp hd
    rw [LinearIsometryEquiv.symm_apply_apply] at hd'
    refine ⟨hb, ht, fun k ↦ (matrixFrobEquiv m n).symm (u k),
      fun k ↦ (matrixFrobEquiv m n).symm (d k), fun k ↦ ?_, hu', hval, hd'⟩
    rw [mem_innerFrechetSubdiff_matrix_iff_eucl, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
    exact hmem k

/-- Primal (Riesz-identified) limiting subdifferential of
`Z ↦ (⟪A, Z⟫_ℝ : EReal) + charIndicator (stiefelMatrixSet m n) Z` at `Q`:
`V ∈ innerLimitingSubdiff g Q` iff `Q ∈ stiefelMatrixSet m n` and `V = A + Q * S` for some
symmetric matrix `S : Matrix n n ℝ`. -/
theorem mem_innerLimitingSubdiff_linear_add_stiefel_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A Q V : Matrix m n ℝ} :
    V ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun Z : Matrix m n ℝ ↦
          (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (stiefelMatrixSet m n) Z) Q ↔
      Q ∈ stiefelMatrixSet m n ∧ ∃ S : Matrix n n ℝ, S.IsSymm ∧ V = A + Q * S := by
  rw [mem_innerLimitingSubdiff_matrix_iff_eucl]
  let a : EuclideanSpace ℝ (m × n) := matrixFrobEquiv m n A
  let q : EuclideanSpace ℝ (m × n) := matrixFrobEquiv m n Q
  let v : EuclideanSpace ℝ (m × n) := matrixFrobEquiv m n V
  let S_eucl : Set (EuclideanSpace ℝ (m × n)) := matrixFrobEquiv m n '' stiefelMatrixSet m n
  have hfun : (fun x : EuclideanSpace ℝ (m × n) ↦
      (⟪A, (matrixFrobEquiv m n).symm x⟫_ℝ : EReal) +
        VariationalAnalysis.charIndicator (stiefelMatrixSet m n)
          ((matrixFrobEquiv m n).symm x)) =
      fun x : EuclideanSpace ℝ (m × n) ↦
        VariationalAnalysis.charIndicator S_eucl x + (⟪a, x⟫_ℝ : EReal) := by
    ext x
    rw [add_comm]
    congr 1
    · by_cases hx : (matrixFrobEquiv m n).symm x ∈ stiefelMatrixSet m n
      · have hx' : x ∈ S_eucl := ⟨(matrixFrobEquiv m n).symm x, hx, by simp⟩
        rw [VariationalAnalysis.charIndicator_of_mem hx,
          VariationalAnalysis.charIndicator_of_mem hx']
      · have hx' : x ∉ S_eucl := by
          rintro ⟨Z, hZ, rfl⟩
          exact hx (by simpa using hZ)
        rw [VariationalAnalysis.charIndicator_of_notMem hx,
          VariationalAnalysis.charIndicator_of_notMem hx']
    · congr 1
      dsimp only [a]
      rw [← (matrixFrobEquiv m n).apply_symm_apply x, matrixFrobEquiv_inner,
        LinearIsometryEquiv.apply_symm_apply]
  have hlin_cd : ContDiffAt ℝ 1 (fun x : EuclideanSpace ℝ (m × n) ↦ ⟪a, x⟫_ℝ) q :=
    (innerSL ℝ a).contDiff.contDiffAt
  have hlin_fderiv : fderiv ℝ (fun x : EuclideanSpace ℝ (m × n) ↦ ⟪a, x⟫_ℝ) q = innerSL ℝ a :=
    (innerSL ℝ a).fderiv
  have hS_closed : IsClosed S_eucl := by
    have heq : S_eucl = (matrixFrobEquiv m n).symm ⁻¹' stiefelMatrixSet m n := by
      ext x
      simp only [S_eucl, Set.mem_image, Set.mem_preimage]
      exact ⟨by rintro ⟨Z, hZ, rfl⟩; simpa using hZ,
        fun hx ↦ ⟨(matrixFrobEquiv m n).symm x, hx, by simp⟩⟩
    rw [heq]
    exact (isClosed_stiefelMatrixSet m n).preimage (matrixFrobEquiv m n).symm.continuous
  rw [hfun, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hlin_cd,
    hlin_fderiv,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed
      hS_closed,
    ← map_sub, ← VariationalAnalysis.mem_innerLimitingNormalCone_iff]
  by_cases hQ : Q ∈ stiefelMatrixSet m n
  · rw [show q = matrixFrobEquiv m n Q from rfl,
      show S_eucl = matrixFrobEquiv m n '' stiefelMatrixSet m n from rfl,
      innerLimitingNormalCone_eucl_stiefel hQ]
    simp only [hQ, true_and, Set.mem_image, SetLike.mem_coe, mem_stiefelNormalSubspace_iff]
    constructor
    · rintro ⟨N, ⟨S, hS, rfl⟩, hN⟩
      have hsub : V - A = Q * S := (matrixFrobEquiv m n).injective (by
        change v - a = matrixFrobEquiv m n (Q * S)
        exact hN.symm)
      exact ⟨S, hS, eq_add_of_sub_eq' hsub⟩
    · rintro ⟨S, hS, rfl⟩
      refine ⟨Q * S, ⟨S, hS, rfl⟩, ?_⟩
      change matrixFrobEquiv m n (Q * S) = matrixFrobEquiv m n (A + Q * S) - matrixFrobEquiv m n A
      rw [map_add]
      abel
  · have hq_not : q ∉ S_eucl := by
      rintro ⟨Z, hZ, hZq⟩
      exact hQ ((matrixFrobEquiv m n).injective hZq ▸ hZ)
    simp only [hQ, false_and, iff_false]
    intro hmem
    have hmem' : innerSL ℝ (v - a) ∈ VariationalAnalysis.limitingNormalCone S_eucl q := hmem
    exact hq_not (VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone hS_closed
      ⟨_, hmem'⟩)

/-- Algebraic factorization of `Matrix.stiefelTangentProj` in terms of `Matrix.stiefelCanonicalGrad`
at any `Q ∈ stiefelMatrixSet m n`:
`stiefelTangentProj Q A = ((1 : Matrix m m ℝ) - (1 / 2 : ℝ) • (Q * Qᵀ)) * stiefelCanonicalGrad Q A`.
-/
theorem stiefelTangentProj_eq_sub_half_mul_stiefelCanonicalGrad {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {Q : Matrix m n ℝ}
    (hQ : Q ∈ stiefelMatrixSet m n) (A : Matrix m n ℝ) :
    stiefelTangentProj Q A =
      ((1 : Matrix m m ℝ) - (1 / 2 : ℝ) • (Q * Qᵀ)) * stiefelCanonicalGrad Q A := by
  have hQtQ : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hQ)
  rw [stiefelTangentProj_eq_sub_symm, stiefelCanonicalGrad_def, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_assoc Q Qᵀ, Matrix.mul_assoc Q Qᵀ,
    Matrix.mul_assoc Q Aᵀ Q, ← Matrix.mul_assoc Qᵀ Q (Aᵀ * Q), hQtQ, Matrix.one_mul, smul_sub,
    Matrix.mul_smul, Matrix.mul_add, smul_add]
  ext i j
  change A i j - ((1 / 2 : ℝ) * (Q * (Qᵀ * A)) i j + (1 / 2 : ℝ) * (Q * (Aᵀ * Q)) i j) =
    A i j - (Q * (Aᵀ * Q)) i j - ((1 / 2 : ℝ) * (Q * (Qᵀ * A)) i j -
      (1 / 2 : ℝ) * (Q * (Aᵀ * Q)) i j)
  ring

/-- Distance from `0` to
`limitingSubdiff (fun Z ↦ (⟪A, Z⟫_ℝ : EReal) + charIndicator (stiefelMatrixSet m n) Z) Q` at
`Q ∈ stiefelMatrixSet m n`, without `[DecidableEq m]`, equals the Frobenius norm of the orthogonal
projection `(stiefelTangentSubspace Q).starProjection A`. -/
theorem infDist_zero_limitingSubdiff_linear_add_stiefel_eq_norm_starProjection {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {A Q : Matrix m n ℝ}
    (hQ : Q ∈ stiefelMatrixSet m n) :
    Metric.infDist 0
        (VariationalAnalysis.limitingSubdiff
          (fun Z : Matrix m n ℝ ↦
            (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (stiefelMatrixSet m n) Z) Q) =
      ‖(stiefelTangentSubspace Q).starProjection A‖ := by
  let S : Set (Matrix m n ℝ) := {M | ∃ N ∈ stiefelNormalSubspace Q, M = A + N}
  have himg : VariationalAnalysis.limitingSubdiff
      (fun Z : Matrix m n ℝ ↦
        (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (stiefelMatrixSet m n) Z) Q =
      (frobDualCLM (m := m) (n := n)) '' S := by
    ext ξ
    rw [mem_limitingSubdiff_linear_add_stiefel_iff]
    simp only [hQ, true_and, Set.mem_image, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨N, hN, hξ⟩
      refine ⟨A + N, ⟨N, hN, rfl⟩, ContinuousLinearMap.ext fun H ↦ ?_⟩
      rw [frobDualCLM_apply, hξ H]
    · rintro ⟨M, ⟨N, hN, rfl⟩, rfl⟩
      exact ⟨N, hN, fun H ↦ frobDualCLM_apply (A + N) H⟩
  rw [himg]
  have hcomp_img : (frobDualCLM (m := m) (n := n)) '' S =
      dualPullbackEquiv (matrixFrobEquiv m n) ''
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (m × n)) '' (matrixFrobEquiv m n '' S)) := by
    ext ξ
    simp only [Set.mem_image]
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact ⟨_, ⟨_, ⟨M, hM, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨M, hM, rfl⟩, rfl⟩, rfl⟩
      exact ⟨M, hM, rfl⟩
  rw [hcomp_img]
  have h0_pull : (0 : _) = dualPullbackEquiv (matrixFrobEquiv m n) 0 := (map_zero _).symm
  rw [h0_pull, Metric.infDist_image (dualPullbackEquiv (matrixFrobEquiv m n)).isometry,
    VariationalAnalysis.infDist_zero_image_toDual]
  have h0_eucl : (0 : EuclideanSpace ℝ (m × n)) = matrixFrobEquiv m n 0 := by simp
  rw [h0_eucl, Metric.infDist_image (matrixFrobEquiv m n).isometry]
  set P_T : Matrix m n ℝ := (stiefelTangentSubspace Q).starProjection A
  have hP_T_mem : P_T ∈ stiefelTangentSubspace Q := Submodule.starProjection_apply_mem _ A
  have hres_mem : A - P_T ∈ stiefelNormalSubspace Q := by
    rw [← orthogonal_stiefelTangentSubspace_eq_stiefelNormalSubspace hQ]
    exact Submodule.sub_starProjection_mem_orthogonal A
  have hP_T_S : P_T ∈ S :=
    ⟨-(A - P_T), (stiefelNormalSubspace Q).neg_mem hres_mem, by abel⟩
  have hS_ne : S.Nonempty := ⟨P_T, hP_T_S⟩
  refine le_antisymm ?_ ?_
  · exact (Metric.infDist_le_dist_of_mem hP_T_S).trans_eq (dist_zero_left P_T)
  · rw [Metric.le_infDist hS_ne]
    rintro M ⟨N, hN, rfl⟩
    rw [dist_zero_left]
    have hsplit : A + N = P_T + ((A - P_T) + N) := by abel
    have hsum_norm : (A - P_T) + N ∈ stiefelNormalSubspace Q :=
      (stiefelNormalSubspace Q).add_mem hres_mem hN
    have horth : ⟪P_T, (A - P_T) + N⟫_ℝ = 0 :=
      inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace hP_T_mem hsum_norm
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖(A - P_T) + N‖]

/-- Distance from `0` to
`limitingSubdiff (fun Z ↦ (⟪A, Z⟫_ℝ : EReal) + charIndicator (stiefelMatrixSet m n) Z) Q` at
`Q ∈ stiefelMatrixSet m n` equals `‖stiefelTangentProj Q A‖`. -/
theorem infDist_zero_limitingSubdiff_linear_add_stiefel {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A Q : Matrix m n ℝ} (hQ : Q ∈ stiefelMatrixSet m n) :
    Metric.infDist 0
        (VariationalAnalysis.limitingSubdiff
          (fun Z : Matrix m n ℝ ↦
            (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (stiefelMatrixSet m n) Z) Q) =
      ‖stiefelTangentProj Q A‖ := by
  rw [infDist_zero_limitingSubdiff_linear_add_stiefel_eq_norm_starProjection hQ,
    starProjection_stiefelTangentSubspace_apply hQ A]

/-- Distance from `0` to
`limitingSubdiff (fun Z ↦ (⟪A, Z⟫_ℝ : EReal) + charIndicator (stiefelMatrixSet m n) Z) Q` at
`Q ∈ stiefelMatrixSet m n` in canonical-gradient form:
`Metric.infDist 0 (limitingSubdiff g Q) = ‖(1 - (1 / 2) • (Q * Qᵀ)) * stiefelCanonicalGrad Q A‖`.
-/
theorem infDist_zero_limitingSubdiff_linear_add_stiefel_eq_norm_mul_canonicalGrad {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A Q : Matrix m n ℝ}
    (hQ : Q ∈ stiefelMatrixSet m n) :
    Metric.infDist 0
        (VariationalAnalysis.limitingSubdiff
          (fun Z : Matrix m n ℝ ↦
            (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (stiefelMatrixSet m n) Z) Q) =
      ‖((1 : Matrix m m ℝ) - (1 / 2 : ℝ) • (Q * Qᵀ)) * stiefelCanonicalGrad Q A‖ := by
  rw [infDist_zero_limitingSubdiff_linear_add_stiefel hQ,
    stiefelTangentProj_eq_sub_half_mul_stiefelCanonicalGrad hQ A]

/-- Lower bound on the subdifferential distance in terms of the canonical Stiefel gradient:
`(1 / 2 : ℝ) * ‖stiefelCanonicalGrad Q A‖ ≤ Metric.infDist 0 (limitingSubdiff g Q)`. -/
theorem one_half_norm_stiefelCanonicalGrad_le_infDist_linear_add_stiefel {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A Q : Matrix m n ℝ} (hQ : Q ∈ stiefelMatrixSet m n) :
    (1 / 2 : ℝ) * ‖stiefelCanonicalGrad Q A‖ ≤
      Metric.infDist 0
        (VariationalAnalysis.limitingSubdiff
          (fun Z : Matrix m n ℝ ↦
            (⟪A, Z⟫_ℝ : EReal) +
              VariationalAnalysis.charIndicator (stiefelMatrixSet m n) Z) Q) := by
  classical
  rw [infDist_zero_limitingSubdiff_linear_add_stiefel (A := A) hQ]
  linarith [norm_stiefelCanonicalGrad_le_two_mul_norm_stiefelTangentProj hQ A]

/-- Upper bound on the subdifferential distance in terms of the canonical Stiefel gradient:
`Metric.infDist 0 (limitingSubdiff g Q) ≤ ‖stiefelCanonicalGrad Q A‖`. -/
theorem infDist_linear_add_stiefel_le_norm_stiefelCanonicalGrad {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A Q : Matrix m n ℝ} (hQ : Q ∈ stiefelMatrixSet m n) :
    Metric.infDist 0
        (VariationalAnalysis.limitingSubdiff
          (fun Z : Matrix m n ℝ ↦
            (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (stiefelMatrixSet m n) Z) Q) ≤
      ‖stiefelCanonicalGrad Q A‖ := by
  classical
  rw [infDist_zero_limitingSubdiff_linear_add_stiefel (A := A) hQ]
  exact norm_stiefelTangentProj_le_norm_stiefelCanonicalGrad hQ A

/-- Stationarity equivalence for linear optimization over `Matrix.stiefelMatrixSet m n`:
`0 ∈ limitingSubdiff g Q` iff `Q ∈ stiefelMatrixSet m n` and `stiefelCanonicalGrad Q A = 0`. -/
theorem zero_mem_limitingSubdiff_linear_add_stiefel_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A Q : Matrix m n ℝ} :
    0 ∈ VariationalAnalysis.limitingSubdiff
        (fun Z : Matrix m n ℝ ↦
          (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (stiefelMatrixSet m n) Z) Q ↔
      Q ∈ stiefelMatrixSet m n ∧ stiefelCanonicalGrad Q A = 0 := by
  rw [mem_limitingSubdiff_linear_add_stiefel_iff]
  constructor
  · rintro ⟨hQ, N, hN, h0⟩
    have hAN : A + N = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      have h0' := h0 (A + N)
      simpa using h0'.symm
    have hA_mem : A ∈ stiefelNormalSubspace Q := by
      have hneg : A = -N := eq_neg_of_add_eq_zero_left hAN
      rw [hneg]
      exact (stiefelNormalSubspace Q).neg_mem hN
    exact ⟨hQ, (stiefelCanonicalGrad_eq_zero_iff_mem_stiefelNormalSubspace hQ A).mpr hA_mem⟩
  · rintro ⟨hQ, hgrad⟩
    have hA_mem : A ∈ stiefelNormalSubspace Q :=
      (stiefelCanonicalGrad_eq_zero_iff_mem_stiefelNormalSubspace hQ A).mp hgrad
    refine ⟨hQ, -A, (stiefelNormalSubspace Q).neg_mem hA_mem, fun H ↦ ?_⟩
    simp

end LinearSubdiff

/-! ### 4. Concrete domain witnesses on `Fin 2 × Fin 1` -/

section Witnesses

/-- Positive Stiefel normal-cone, normal-regularity, and subdifferential-distance witness on
`Matrix (Fin 2) (Fin 1) ℝ` at `Q = !![1; 0]`. -/
theorem stiefelNormalCone_witness_fin2_fin1 :
    let Q : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 0]
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![(0 : ℝ); 1]
    Q ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧
      VariationalAnalysis.IsNormallyRegularAt (stiefelMatrixSet (Fin 2) (Fin 1)) Q ∧
      Q ∈ VariationalAnalysis.innerLimitingNormalCone (stiefelMatrixSet (Fin 2) (Fin 1)) Q ∧
      A ∉ VariationalAnalysis.innerLimitingNormalCone (stiefelMatrixSet (Fin 2) (Fin 1)) Q ∧
      Metric.infDist 0
        (VariationalAnalysis.limitingSubdiff
          (fun Z : Matrix (Fin 2) (Fin 1) ℝ ↦
            (⟪A, Z⟫_ℝ : EReal) +
              VariationalAnalysis.charIndicator (stiefelMatrixSet (Fin 2) (Fin 1)) Z) Q) = 1 ∧
      0 ∉ VariationalAnalysis.limitingSubdiff
        (fun Z : Matrix (Fin 2) (Fin 1) ℝ ↦
          (⟪A, Z⟫_ℝ : EReal) +
            VariationalAnalysis.charIndicator (stiefelMatrixSet (Fin 2) (Fin 1)) Z) Q ∧
      0 ∈ VariationalAnalysis.limitingSubdiff
        (fun Z : Matrix (Fin 2) (Fin 1) ℝ ↦
          (⟪Q, Z⟫_ℝ : EReal) +
            VariationalAnalysis.charIndicator (stiefelMatrixSet (Fin 2) (Fin 1)) Z) Q := by
  intro Q A
  have hQ : Q ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ_normal : Q ∈ stiefelNormalSubspace Q := by
    simpa only [Matrix.mul_one] using mul_mem_stiefelNormalSubspace_of_isSymm Q isSymm_one
  have hA_not_normal : A ∉ stiefelNormalSubspace Q := by
    rintro ⟨S, _, hAS⟩
    have h10 := congr_fun (congr_fun hAS 1) 0
    simp [Q, A, Matrix.mul_apply] at h10
  have hgrad_A : stiefelCanonicalGrad Q A = A := by
    have hAtQ : Aᵀ * Q = 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp [Q, A, Matrix.mul_apply, Fin.sum_univ_two]
    rw [stiefelCanonicalGrad_def, Matrix.mul_assoc, hAtQ, Matrix.mul_zero, sub_zero]
  have hgrad_Q : stiefelCanonicalGrad Q Q = 0 :=
    (stiefelCanonicalGrad_eq_zero_iff_mem_stiefelNormalSubspace hQ Q).mpr hQ_normal
  have hA_tan : A ∈ stiefelTangentSubspace Q := by
    rw [mem_stiefelTangentSubspace_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Q, A, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_norm : ‖A‖ = 1 := by
    have hA_sq : ‖A‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, real_frobenius_inner_eq_trace]
      have hAtA : Aᵀ * A = 1 := by
        ext i j
        fin_cases i; fin_cases j
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hAtA]
    nlinarith [norm_nonneg A]
  refine ⟨hQ, isNormallyRegularAt_stiefelMatrixSet hQ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [innerLimitingNormalCone_stiefelMatrixSet hQ]
    exact hQ_normal
  · rw [innerLimitingNormalCone_stiefelMatrixSet hQ]
    exact hA_not_normal
  · rw [infDist_zero_limitingSubdiff_linear_add_stiefel hQ,
      stiefelTangentProj_eq_self_of_mem hA_tan, hA_norm]
  · rw [zero_mem_limitingSubdiff_linear_add_stiefel_iff, hgrad_A]
    rintro ⟨_, hA0⟩
    have h10 := congr_fun (congr_fun hA0 1) 0
    simp [A] at h10
  · rw [zero_mem_limitingSubdiff_linear_add_stiefel_iff]
    exact ⟨hQ, hgrad_Q⟩

/-- Negative witness outside `Matrix.stiefelMatrixSet (Fin 2) (Fin 1)`: for `Q = 0`,
both `limitingNormalCone (stiefelMatrixSet (Fin 2) (Fin 1)) Q` and
`innerLimitingNormalCone (stiefelMatrixSet (Fin 2) (Fin 1)) Q` are empty. -/
theorem stiefelNormalCone_empty_witness_fin2_fin1 :
    let Q : Matrix (Fin 2) (Fin 1) ℝ := 0
    Q ∉ stiefelMatrixSet (Fin 2) (Fin 1) ∧
      VariationalAnalysis.limitingNormalCone (stiefelMatrixSet (Fin 2) (Fin 1)) Q = ∅ ∧
      VariationalAnalysis.innerLimitingNormalCone (stiefelMatrixSet (Fin 2) (Fin 1)) Q = ∅ := by
  intro Q
  have hnot : Q ∉ stiefelMatrixSet (Fin 2) (Fin 1) := by
    intro hmem
    have h00 :=
      congr_fun (congr_fun (isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hmem)) 0) 0
    simp [Q] at h00
  have hemp := limitingNormalCone_stiefelMatrixSet_eq_empty_of_notMem hnot
  refine ⟨hnot, hemp, Set.eq_empty_of_forall_notMem fun N hN ↦ ?_⟩
  rw [mem_innerLimitingNormalCone_matrix_iff_eucl,
    VariationalAnalysis.mem_innerLimitingNormalCone_iff] at hN
  rcases hN with ⟨u, η, hmem, hu, hη⟩
  rcases (hmem 0).1 with ⟨Z, hZ, hZu⟩
  have hu0 : (matrixFrobEquiv (Fin 2) (Fin 1)).symm (u 0) ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    simpa [← hZu] using hZ
  have hcl := isClosed_stiefelMatrixSet (Fin 2) (Fin 1)
  have hlim := ((matrixFrobEquiv (Fin 2) (Fin 1)).symm.continuous.tendsto
    (matrixFrobEquiv (Fin 2) (Fin 1) Q)).comp hu
  rw [LinearIsometryEquiv.symm_apply_apply] at hlim
  have hmem_k : ∀ k, (matrixFrobEquiv (Fin 2) (Fin 1)).symm (u k) ∈
      stiefelMatrixSet (Fin 2) (Fin 1) := fun k ↦ by
    rcases (hmem k).1 with ⟨Z', hZ', hZu'⟩
    simpa [← hZu'] using hZ'
  exact hnot (hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem_k))

end Witnesses

end Matrix
