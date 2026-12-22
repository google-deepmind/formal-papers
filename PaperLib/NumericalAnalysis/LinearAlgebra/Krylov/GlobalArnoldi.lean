module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester

/-!
# Global Arnoldi Decompositions and Modified Gram–Schmidt for Matrix Operators

Paper-independent foundations for Global Arnoldi methods (Jbilou–Messaoudi–Sadok 1999) on
matrix linear operators `L : Module.End 𝕜 (Matrix I J 𝕜)` equipped with the Frobenius inner product
`⟪A, B⟫_𝕜 = (Aᴴ * B).trace` and Frobenius norm `‖A‖`:

1. **Frobenius vectorization isometry and Kronecker representation**:
   `Matrix.vecEuclideanEquiv` (`Matrix I J 𝕜 ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (J × I)`), columnwise
   Frobenius inner-product identities (`Matrix.frobenius_inner_eq_sum_cols`,
   `Matrix.frobenius_real_inner_eq_sum_cols_dotProduct`), and the matrix representation
   `Matrix.kroneckerRep` with `IsUnit` equivalence and specializations to
   `mulLeftLinearMap` (`1 ⊗ₖ A`) and `Matrix.sylvesterAddLinearMap` (`kroneckerSum B A`).
2. **Frobenius-orthonormal matrix families and Global Arnoldi decompositions**:
   `Matrix.IsFrobeniusOrthonormal`, Pythagorean norm identities, horizontal block stacking
   `Matrix.blockHorizontal` and vector column stacking `Matrix.colStack`, square and rectangular
   Global Arnoldi decompositions (`Matrix.IsGlobalArnoldiDecomp`, `Matrix.IsGlobalRectArnoldi`),
   the Kronecker Block-Arnoldi identity for left multiplication, and the exact isomorphism bridge
   to `Matrix.IsArnoldiDecomp` and `Matrix.IsRectArnoldi` of `Matrix.kroneckerRep L`.
3. **Constructive Modified Gram–Schmidt (MGS) and projection preservation**:
   elementary MGS step `Matrix.mgsStep`, sweep `Matrix.mgsSweep`, coefficients `Matrix.mgsCoeff`,
   inductive MGS Arnoldi sequence `Matrix.arnoldiMGSSeq` / `Matrix.arnoldiMGSHess` /
   `Matrix.globalMGSStep`, variational `starProjection` identification, isometry invariance between
   Frobenius matrix MGS and vectorized Euclidean MGS, and Global Arnoldi construction by induction
   on the step index.

## Main declarations

- `Matrix.vecEuclideanEquiv`, `Matrix.frobenius_inner_eq_sum_cols`,
  `Matrix.frobenius_real_inner_eq_sum_cols_dotProduct`, `Matrix.kroneckerRep`,
  `Matrix.vec_apply_eq_kroneckerRep_mulVec`, `Matrix.vecEuclideanEquiv_apply`,
  `Matrix.vecEuclideanEquiv_ringInverse_apply`, `Matrix.isUnit_kroneckerRep_iff`,
  `Matrix.kroneckerRep_mulLeftLinearMap`, `Matrix.kroneckerRep_sylvesterAddLinearMap`,
  `Matrix.isUnit_mulLeftLinearMap`.
- `Matrix.IsFrobeniusOrthonormal`, `Matrix.IsFrobeniusOrthonormal.norm_sq_sum_smul`,
  `Matrix.IsFrobeniusOrthonormal.norm_sum_smul`, `Matrix.blockHorizontal`, `Matrix.colStack`,
  `Matrix.colStack_conjTranspose_mul_colStack`, `Matrix.isUnitaryCols_colStack_iff`,
  `Matrix.IsGlobalArnoldiDecomp`, `Matrix.IsGlobalRectArnoldi`,
  `Matrix.IsGlobalArnoldiDecomp.mul_blockHorizontal`,
  `Matrix.IsGlobalRectArnoldi.mul_blockHorizontal`,
  `Matrix.isGlobalArnoldiDecomp_iff_isArnoldiDecomp_kroneckerRep`,
  `Matrix.isGlobalRectArnoldi_iff_isRectArnoldi_kroneckerRep`.
- `Matrix.mgsStep`, `Matrix.mgsSweep`, `Matrix.mgsCoeff`, `Matrix.arnoldiMGSSeq`,
  `Matrix.arnoldiMGSHess`, `Matrix.sub_mgsSweep_mem_span`,
  `Matrix.mgsSweep_inner_eq_zero_of_mem_span`, `Matrix.mgsSweep_eq_sub_starProjection`,
  `Matrix.arnoldiMGSSeq_orthonormal`, `Matrix.arnoldiMGSSeq_orthonormal_and_span`,
  `Matrix.map_arnoldiMGSSeq_and_hess`,
  `Matrix.globalMGSStep`, `Matrix.sub_globalMGSStep_mem_krylovSubspace`,
  `Matrix.globalMGSStep_inner_eq_zero_of_mem_krylovSubspace`,
  `Matrix.vecEuclideanEquiv_globalMGSStep_eq_sub_starProjection`,
  `Matrix.vecEuclideanEquiv_arnoldiMGSSeq`, `Matrix.arnoldiMGSHess_kroneckerRep`,
  `Matrix.isFrobeniusOrthonormal_arnoldiMGSSeq`,
  `Matrix.isGlobalArnoldiDecomp_arnoldiMGSSeq`, `Matrix.isGlobalRectArnoldi_arnoldiMGSSeq`.

## References

* Tom Werner, *An inexact Matrix-Newton method for solving NEPv*, arXiv:2311.09670 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix Kronecker

namespace Matrix

/-! ### 1. Frobenius Inner Product, Vectorization Isometry, and Kronecker Representation -/

section FrobeniusVectorization

/-- Column-stacking linear isometry equivalence `Matrix I J 𝕜 ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (J × I)`
under the Frobenius norm and inner product, sending `A` to `WithLp.toLp 2 A.vec`. -/
noncomputable def vecEuclideanEquiv (𝕜 I J : Type*) [RCLike 𝕜] [Fintype I] [Fintype J] :
    Matrix I J 𝕜 ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (J × I) where
  toLinearEquiv :=
    ({ toFun := fun A ↦ WithLp.toLp 2 A.vec
       invFun := fun v ↦ (vecLinearEquiv (m := I) (n := J) 𝕜).symm v.ofLp
       map_add' := fun A B ↦ WithLp.ofLp_injective 2 (vec_add A B)
       map_smul' := fun c A ↦ WithLp.ofLp_injective 2 (vec_smul c A)
       left_inv := fun A ↦ vecLinearEquiv_symm_vec 𝕜 A
       right_inv := fun v ↦ WithLp.ofLp_injective 2 (vec_vecLinearEquiv_symm 𝕜 v.ofLp) } :
      Matrix I J 𝕜 ≃ₗ[𝕜] EuclideanSpace 𝕜 (J × I))
  norm_map' A := by
    change ‖WithLp.toLp 2 A.vec‖ = ‖A‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ‖WithLp.toLp 2 A.vec‖ ^ 2 = ∑ i : I, ∑ j : J, ‖A i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    have h2 : ‖A‖ ^ 2 = ∑ i : I, ∑ j : J, ‖A i j‖ ^ 2 := by
      have hre := congr_arg RCLike.re (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) A)
      rw [← RCLike.ofReal_pow, RCLike.ofReal_re, frobenius_inner_eq_sum_conj_mul, map_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [h1, h2]

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [Fintype J]

/-- Columnwise Frobenius inner product formula:
`⟪A, B⟫_𝕜 = ∑ j : J, ⟪WithLp.toLp 2 fun i ↦ A i j, WithLp.toLp 2 fun i ↦ B i j⟫_𝕜`. -/
theorem frobenius_inner_eq_sum_cols (A B : Matrix I J 𝕜) :
    ⟪A, B⟫_𝕜 = ∑ j : J, ⟪WithLp.toLp 2 fun i ↦ A i j, WithLp.toLp 2 fun i ↦ B i j⟫_𝕜 := by
  rw [frobenius_inner_eq_sum_conj_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply']

/-- Real columnwise dot-product formula for the Frobenius inner product, from
`Matrix.frobenius_real_inner_eq_sum_mul`. -/
theorem frobenius_real_inner_eq_sum_cols_dotProduct (A B : Matrix I J ℝ) :
    ⟪A, B⟫_ℝ = ∑ j : J, (fun i ↦ A i j) ⬝ᵥ (fun i ↦ B i j) := by
  rw [frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  rfl

/-- Right-scalar-multiplication linearity of the Frobenius inner product. -/
theorem frobenius_inner_smul_right (r : 𝕜) (A B : Matrix I J 𝕜) :
    ⟪A, r • B⟫_𝕜 = r * ⟪A, B⟫_𝕜 := by
  rw [← inner_conj_symm, frobenius_inner_smul_left, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, inner_conj_symm]

/-- Definitional expansion of `Matrix.vecEuclideanEquiv` on `A : Matrix I J 𝕜`. -/
theorem vecEuclideanEquiv_def (A : Matrix I J 𝕜) :
    vecEuclideanEquiv 𝕜 I J A = WithLp.toLp 2 A.vec := by rfl

/-- Underlying coordinate evaluation of `Matrix.vecEuclideanEquiv`. -/
@[simp, grind =] theorem vecEuclideanEquiv_entry (A : Matrix I J 𝕜) (p : J × I) :
    (vecEuclideanEquiv 𝕜 I J A) p = A p.2 p.1 := by rfl

/-- Inverse evaluation of `Matrix.vecEuclideanEquiv`. -/
@[simp, grind =] theorem vecEuclideanEquiv_symm_apply (v : EuclideanSpace 𝕜 (J × I))
    (i : I) (j : J) : (vecEuclideanEquiv 𝕜 I J).symm v i j = v (j, i) :=
  vecLinearEquiv_symm_apply 𝕜 v.ofLp i j

/-- Applying `(vecEuclideanEquiv 𝕜 I J).symm` to `WithLp.toLp 2 A.vec` recovers `A`. -/
@[simp, grind =] theorem vecEuclideanEquiv_symm_toLp_vec (A : Matrix I J 𝕜) :
    (vecEuclideanEquiv 𝕜 I J).symm (WithLp.toLp 2 A.vec) = A :=
  vecLinearEquiv_symm_vec 𝕜 A

/-- `Matrix.vecEuclideanEquiv` preserves the Frobenius inner product. -/
theorem inner_vecEuclideanEquiv (A B : Matrix I J 𝕜) :
    ⟪vecEuclideanEquiv 𝕜 I J A, vecEuclideanEquiv 𝕜 I J B⟫_𝕜 = ⟪A, B⟫_𝕜 := by
  rw [vecEuclideanEquiv_def, vecEuclideanEquiv_def, PiLp.inner_apply, Fintype.sum_prod_type,
    Finset.sum_comm, frobenius_inner_eq_sum_conj_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply']
  rfl

/-- `Matrix.vecEuclideanEquiv` preserves the Frobenius norm. -/
theorem norm_vecEuclideanEquiv (A : Matrix I J 𝕜) :
    ‖vecEuclideanEquiv 𝕜 I J A‖ = ‖A‖ :=
  (vecEuclideanEquiv 𝕜 I J).norm_map A

end FrobeniusVectorization

section KroneckerRepLeftUnit

/-- If `A : Matrix I I R` is a unit, then `mulLeftLinearMap J R A` is a unit. -/
theorem isUnit_mulLeftLinearMap {R I J : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
    {A : Matrix I I R} (hA : IsUnit A) : IsUnit (mulLeftLinearMap J R A) := by
  rcases hA with ⟨u, rfl⟩
  refine ⟨⟨mulLeftLinearMap J R (u : Matrix I I R),
    mulLeftLinearMap J R (↑u⁻¹ : Matrix I I R), ?_, ?_⟩, rfl⟩ <;>
  · apply LinearMap.ext; intro E
    simp [Module.End.mul_eq_comp, ← Matrix.mul_assoc]

end KroneckerRepLeftUnit

section KroneckerRepAlg

variable {R I J : Type*} [CommSemiring R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The unique `(J × I) × (J × I)` matrix representing `(vecLinearEquiv R) ∘ L ∘
(vecLinearEquiv R).symm` for `L : Module.End R (Matrix I J R)`. -/
def kroneckerRep (L : Module.End R (Matrix I J R)) : Matrix (J × I) (J × I) R :=
  LinearMap.toMatrix' ((vecLinearEquiv (m := I) (n := J) R).conj L)

/-- Definitional expansion of `Matrix.kroneckerRep`. -/
theorem kroneckerRep_def (L : Module.End R (Matrix I J R)) :
    kroneckerRep L = LinearMap.toMatrix' ((vecLinearEquiv (m := I) (n := J) R).conj L) := by rfl

/-- Entrywise formula for `Matrix.kroneckerRep L`. -/
@[simp, grind =] theorem kroneckerRep_apply (L : Module.End R (Matrix I J R)) (p q : J × I) :
    kroneckerRep L p q = L (single q.2 q.1 1) p.2 p.1 := by
  rw [kroneckerRep_def, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply_apply]
  have hsingle : (vecLinearEquiv (m := I) (n := J) R).symm (Pi.single q (1 : R)) =
      single q.2 q.1 (1 : R) := by
    ext i j
    rw [vecLinearEquiv_symm_apply, Pi.single_apply, single]
    simp only [Matrix.of_apply]
    by_cases hji : (j, i) = q
    · have hij : q.2 = i ∧ q.1 = j :=
        ⟨(congrArg Prod.snd hji).symm, (congrArg Prod.fst hji).symm⟩
      simp [hji, hij]
    · have hij : ¬ (q.2 = i ∧ q.1 = j) := fun h ↦ hji (Prod.ext h.2.symm h.1.symm)
      simp [hji, hij]
  rw [hsingle, vecLinearEquiv_apply]
  rfl

/-- Matrix-vector action of `Matrix.kroneckerRep L` equals `(vecLinearEquiv R).conj L`. -/
theorem kroneckerRep_mulVec (L : Module.End R (Matrix I J R)) (v : J × I → R) :
    (kroneckerRep L) *ᵥ v = ((vecLinearEquiv (m := I) (n := J) R).conj L) v := by
  rw [kroneckerRep_def, LinearMap.toMatrix'_mulVec]

/-- Column-stacking vectorization intertwines `L` with `(kroneckerRep L).mulVec`:
`(L E).vec = (kroneckerRep L) *ᵥ E.vec`. -/
theorem vec_apply_eq_kroneckerRep_mulVec (L : Module.End R (Matrix I J R)) (E : Matrix I J R) :
    (L E).vec = (kroneckerRep L) *ᵥ E.vec := by
  rw [kroneckerRep_mulVec, LinearEquiv.conj_apply_apply, vecLinearEquiv_apply,
    vecLinearEquiv_symm_vec]

/-- Uniqueness of `Matrix.kroneckerRep L`: any matrix `M` satisfying
`∀ E, (L E).vec = M *ᵥ E.vec` equals `kroneckerRep L`. -/
theorem eq_kroneckerRep_of_vec_eq_mulVec {L : Module.End R (Matrix I J R)}
    {M : Matrix (J × I) (J × I) R} (hM : ∀ E : Matrix I J R, (L E).vec = M *ᵥ E.vec) :
    M = kroneckerRep L := by
  rw [kroneckerRep_def, ← toMatrix'_mulVecLin M]
  congr 1
  apply LinearMap.ext; intro v
  rw [LinearEquiv.conj_apply_apply, vecLinearEquiv_apply,
    hM ((vecLinearEquiv (m := I) (n := J) R).symm v), vec_vecLinearEquiv_symm, mulVecLin_apply]

/-- `Matrix.kroneckerRep` maps the identity endomorphism to `1`. -/
@[simp, grind =] theorem kroneckerRep_one :
    kroneckerRep (1 : Module.End R (Matrix I J R)) = 1 :=
  (eq_kroneckerRep_of_vec_eq_mulVec fun E ↦ by simp).symm

/-- `Matrix.kroneckerRep` preserves composition (multiplication) of endomorphisms. -/
@[simp, grind =] theorem kroneckerRep_mul (L₁ L₂ : Module.End R (Matrix I J R)) :
    kroneckerRep (L₁ * L₂) = kroneckerRep L₁ * kroneckerRep L₂ := by
  refine (eq_kroneckerRep_of_vec_eq_mulVec fun E ↦ ?_).symm
  rw [← mulVec_mulVec, ← vec_apply_eq_kroneckerRep_mulVec, ← vec_apply_eq_kroneckerRep_mulVec]
  rfl

/-- `Matrix.kroneckerRep L` is invertible (`IsUnit`) if and only if `L` is invertible. -/
@[simp, grind =] theorem isUnit_kroneckerRep_iff (L : Module.End R (Matrix I J R)) :
    IsUnit (kroneckerRep L) ↔ IsUnit L := by
  let he : Module.End R (Matrix I J R) ≃* Matrix (J × I) (J × I) R :=
    { toFun := kroneckerRep
      invFun := fun M ↦ (vecLinearEquiv (m := I) (n := J) R).symm.conj M.mulVecLin
      left_inv := fun L' ↦ by
        apply LinearMap.ext; intro E
        rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, mulVecLin_apply,
          vecLinearEquiv_apply, ← vec_apply_eq_kroneckerRep_mulVec, vecLinearEquiv_symm_vec]
      right_inv := fun M ↦ by
        symm
        apply eq_kroneckerRep_of_vec_eq_mulVec; intro E
        have h1 : ((vecLinearEquiv (m := I) (n := J) R).symm.conj M.mulVecLin) E =
            (vecLinearEquiv (m := I) (n := J) R).symm (M *ᵥ E.vec) := by
          rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, mulVecLin_apply,
            vecLinearEquiv_apply]
        rw [h1, vec_vecLinearEquiv_symm]
      map_mul' := kroneckerRep_mul }
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨Units.map he.symm.toMonoidHom u, ?_⟩
    change he.symm (u : Matrix (J × I) (J × I) R) = L
    rw [hu]; exact he.symm_apply_apply L
  · rintro ⟨u, hu⟩
    refine ⟨Units.map he.toMonoidHom u, ?_⟩
    change he (u : Module.End R (Matrix I J R)) = kroneckerRep L
    rw [hu]; rfl

/-- `Matrix.kroneckerRep` of left multiplication `mulLeftLinearMap J R A` is `1 ⊗ₖ A`. -/
@[simp, grind =] theorem kroneckerRep_mulLeftLinearMap (A : Matrix I I R) :
    kroneckerRep (mulLeftLinearMap J R A) = (1 : Matrix J J R) ⊗ₖ A := by
  symm
  refine eq_kroneckerRep_of_vec_eq_mulVec fun E ↦ ?_
  rw [mulLeftLinearMap_apply, kronecker_mulVec_vec, transpose_one, Matrix.mul_one]

/-- `Matrix.kroneckerRep` of `Matrix.sylvesterAddLinearMap A B` is `kroneckerSum B A`. -/
@[simp, grind =] theorem kroneckerRep_sylvesterAddLinearMap (A : Matrix I I R) (B : Matrix J J R) :
    kroneckerRep (sylvesterAddLinearMap A B) = kroneckerSum B A := by
  symm
  exact eq_kroneckerRep_of_vec_eq_mulVec fun E ↦ vec_sylvesterAddLinearMap A B E

end KroneckerRepAlg

section KroneckerRepEuclidean

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- `Matrix.vecEuclideanEquiv` intertwines `L : Module.End 𝕜 (Matrix I J 𝕜)` with
`(kroneckerRep L).toEuclideanLin`. -/
theorem vecEuclideanEquiv_apply (L : Module.End 𝕜 (Matrix I J 𝕜)) (E : Matrix I J 𝕜) :
    vecEuclideanEquiv 𝕜 I J (L E) =
      (kroneckerRep L).toEuclideanLin (vecEuclideanEquiv 𝕜 I J E) := by
  apply WithLp.ofLp_injective 2
  rw [vecEuclideanEquiv_def, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp]
  exact vec_apply_eq_kroneckerRep_mulVec L E

/-- When `IsUnit L`, `vecEuclideanEquiv` intertwines `Ring.inverse L` with
`(kroneckerRep L)⁻¹.toEuclideanLin`. -/
theorem vecEuclideanEquiv_ringInverse_apply {L : Module.End 𝕜 (Matrix I J 𝕜)} (hL : IsUnit L)
    (E : Matrix I J 𝕜) :
    vecEuclideanEquiv 𝕜 I J (Ring.inverse L E) =
      (kroneckerRep L)⁻¹.toEuclideanLin (vecEuclideanEquiv 𝕜 I J E) := by
  have hM : IsUnit (kroneckerRep L) := (isUnit_kroneckerRep_iff L).mpr hL
  have hdet : IsUnit (kroneckerRep L).det := (isUnit_iff_isUnit_det _).mp hM
  have hEq : (kroneckerRep L).toEuclideanLin (vecEuclideanEquiv 𝕜 I J (Ring.inverse L E)) =
      vecEuclideanEquiv 𝕜 I J E := by
    rw [← vecEuclideanEquiv_apply]
    have hmul : (L * Ring.inverse L) E = E := by rw [Ring.mul_inverse_cancel L hL]; rfl
    rw [show L (Ring.inverse L E) = (L * Ring.inverse L) E from rfl, hmul]
  calc
    vecEuclideanEquiv 𝕜 I J (Ring.inverse L E)
      = ((kroneckerRep L)⁻¹ * (kroneckerRep L)).toEuclideanLin
          (vecEuclideanEquiv 𝕜 I J (Ring.inverse L E)) := by
          rw [nonsing_inv_mul _ hdet, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    _ = (kroneckerRep L)⁻¹.toEuclideanLin
          ((kroneckerRep L).toEuclideanLin (vecEuclideanEquiv 𝕜 I J (Ring.inverse L E))) := by
          simp [toEuclideanLin, toLpLin_mul_same]
    _ = (kroneckerRep L)⁻¹.toEuclideanLin (vecEuclideanEquiv 𝕜 I J E) := by rw [hEq]

end KroneckerRepEuclidean

/-! ### 2. Frobenius-Orthonormal Families, Block Stacking, and Global Arnoldi Decompositions -/

section GlobalArnoldiDefs

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [Fintype J]

/-- A finite family `V : Fin k → Matrix I J 𝕜` is *Frobenius-orthonormal* if
`⟪V i, V j⟫_𝕜 = if i = j then 1 else 0` for all `i, j : Fin k`. -/
def IsFrobeniusOrthonormal {k : ℕ} (V : Fin k → Matrix I J 𝕜) : Prop :=
  ∀ i j : Fin k, ⟪V i, V j⟫_𝕜 = if i = j then 1 else 0

/-- Definitional expansion of `Matrix.IsFrobeniusOrthonormal`. -/
theorem isFrobeniusOrthonormal_def {k : ℕ} (V : Fin k → Matrix I J 𝕜) :
    IsFrobeniusOrthonormal V ↔ ∀ i j : Fin k, ⟪V i, V j⟫_𝕜 = if i = j then 1 else 0 := by rfl

/-- Simplification characterization of `Matrix.IsFrobeniusOrthonormal`. -/
@[simp, grind =] theorem isFrobeniusOrthonormal_iff {k : ℕ} {V : Fin k → Matrix I J 𝕜} :
    IsFrobeniusOrthonormal V ↔ ∀ i j : Fin k, ⟪V i, V j⟫_𝕜 = if i = j then 1 else 0 := by rfl

/-- Each matrix in a Frobenius-orthonormal family has unit Frobenius norm. -/
theorem IsFrobeniusOrthonormal.norm_eq_one {k : ℕ} {V : Fin k → Matrix I J 𝕜}
    (hV : IsFrobeniusOrthonormal V) (i : Fin k) : ‖V i‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  have hre := congr_arg RCLike.re (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (V i))
  rw [hV i i] at hre
  simp only [↓reduceIte, RCLike.one_re] at hre
  simpa using hre.symm

/-- Frobenius inner product of `V i` against `∑ j, c j • V j` extracts `c i`. -/
theorem IsFrobeniusOrthonormal.inner_sum_smul {k : ℕ} {V : Fin k → Matrix I J 𝕜}
    (hV : IsFrobeniusOrthonormal V) (c : Fin k → 𝕜) (i : Fin k) :
    ⟪V i, ∑ j : Fin k, c j • V j⟫_𝕜 = c i := by
  rw [inner_sum]
  calc
    ∑ j : Fin k, ⟪V i, c j • V j⟫_𝕜
      = ∑ j : Fin k, (if i = j then c j else 0) := Finset.sum_congr rfl fun j _ ↦ by
          rw [frobenius_inner_smul_right, hV i j]; split_ifs <;> simp
    _ = c i := by simp

/-- A Frobenius-orthonormal family is linearly independent over `𝕜`. -/
theorem IsFrobeniusOrthonormal.linearIndependent {k : ℕ} {V : Fin k → Matrix I J 𝕜}
    (hV : IsFrobeniusOrthonormal V) : LinearIndependent 𝕜 V := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hi := congr_arg (fun M ↦ ⟪V i, M⟫_𝕜) hg
  rw [hV.inner_sum_smul, inner_zero_right] at hi; exact hi

/-- Pythagorean squared Frobenius norm for linear combinations of a Frobenius-orthonormal family:
`‖∑ i, c i • V i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2`. -/
theorem IsFrobeniusOrthonormal.norm_sq_sum_smul {k : ℕ} {V : Fin k → Matrix I J 𝕜}
    (hV : IsFrobeniusOrthonormal V) (c : Fin k → 𝕜) :
    ‖∑ i : Fin k, c i • V i‖ ^ 2 = ∑ i : Fin k, ‖c i‖ ^ 2 := by
  let S := ∑ i : Fin k, c i • V i
  have hinner : ⟪S, S⟫_𝕜 = ∑ i : Fin k, ((‖c i‖ : 𝕜) ^ 2) := by
    change ⟪∑ i : Fin k, c i • V i, S⟫_𝕜 = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frobenius_inner_smul_left, hV.inner_sum_smul, RCLike.conj_mul]
  have hre := congr_arg RCLike.re (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) S)
  rw [hinner, ← RCLike.ofReal_pow, RCLike.ofReal_re, map_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Frobenius-isometric coefficient norm identity: `‖∑ i, c i • V i‖ = ‖WithLp.toLp 2 c‖`. -/
theorem IsFrobeniusOrthonormal.norm_sum_smul {k : ℕ} {V : Fin k → Matrix I J 𝕜}
    (hV : IsFrobeniusOrthonormal V) (c : Fin k → 𝕜) :
    ‖∑ i : Fin k, c i • V i‖ = ‖WithLp.toLp 2 c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hV.norm_sq_sum_smul, EuclideanSpace.norm_sq_eq]

/-- Prefix restriction preserves `Matrix.IsFrobeniusOrthonormal`. -/
theorem IsFrobeniusOrthonormal.prefix {j k : ℕ} (hjk : j ≤ k) {V : Fin k → Matrix I J 𝕜}
    (hV : IsFrobeniusOrthonormal V) :
    IsFrobeniusOrthonormal (fun i : Fin j ↦ V (Fin.castLE hjk i)) := fun r s ↦ by
  simpa [Fin.castLE_inj] using hV (Fin.castLE hjk r) (Fin.castLE hjk s)

end GlobalArnoldiDefs

section BlockHorizontalAndColStack

variable {R I J : Type*}

/-- Horizontal block matrix `[V 0, …, V (k - 1)] : Matrix I (Fin k × J) R` obtained by
concatenating a family `V : Fin k → Matrix I J R` side by side. -/
def blockHorizontal {k : ℕ} (V : Fin k → Matrix I J R) : Matrix I (Fin k × J) R :=
  Matrix.of fun i pj ↦ V pj.1 i pj.2

/-- Definitional expansion of `Matrix.blockHorizontal`. -/
theorem blockHorizontal_def {k : ℕ} (V : Fin k → Matrix I J R) :
    blockHorizontal V = Matrix.of fun i pj ↦ V pj.1 i pj.2 := by rfl

/-- Entrywise evaluation of `Matrix.blockHorizontal`. -/
@[simp, grind =] theorem blockHorizontal_apply {k : ℕ} (V : Fin k → Matrix I J R)
    (i : I) (pj : Fin k × J) : blockHorizontal V i pj = V pj.1 i pj.2 := by rfl

/-- Column-vector stack `colStack V : Matrix (J × I) (Fin k) R` whose `r`-th column is
`(V r).vec`. -/
def colStack {k : ℕ} (V : Fin k → Matrix I J R) : Matrix (J × I) (Fin k) R :=
  Matrix.of fun p r ↦ V r p.2 p.1

/-- Definitional expansion of `Matrix.colStack`. -/
theorem colStack_def {k : ℕ} (V : Fin k → Matrix I J R) :
    colStack V = Matrix.of fun p r ↦ V r p.2 p.1 := by rfl

/-- Entrywise evaluation of `Matrix.colStack`. -/
@[simp, grind =] theorem colStack_apply {k : ℕ} (V : Fin k → Matrix I J R)
    (p : J × I) (r : Fin k) : colStack V p r = V r p.2 p.1 := by rfl

/-- Leading `k` columns of `colStack V` for `V : Fin (k + 1) → Matrix I J R`. -/
@[simp, grind =] theorem firstCols_colStack {k : ℕ} (V : Fin (k + 1) → Matrix I J R) :
    (colStack V).firstCols = colStack (fun j : Fin k ↦ V j.castSucc) := by
  ext ⟨j, i⟩ r; simp [firstCols_apply]

/-- Left multiplication on `Matrix.blockHorizontal` acts blockwise on each `V r`. -/
theorem mul_blockHorizontal_left [Fintype I] [NonUnitalNonAssocSemiring R] {k : ℕ}
    (A : Matrix I I R) (V : Fin k → Matrix I J R) :
    A * blockHorizontal V = blockHorizontal (fun r ↦ A * V r) := by
  ext i ⟨r, j⟩; simp [Matrix.mul_apply]

/-- Right multiplication of `Matrix.blockHorizontal V` by `M ⊗ₖ 1` forms block linear
combinations `∑ r, M r s • V r`. -/
theorem blockHorizontal_mul_kronecker_one [Fintype J] [DecidableEq J] [CommSemiring R]
    {k l : ℕ} (V : Fin k → Matrix I J R) (M : Matrix (Fin k) (Fin l) R) :
    blockHorizontal V * (M ⊗ₖ (1 : Matrix J J R)) =
      blockHorizontal (fun s ↦ ∑ r : Fin k, M r s • V r) := by
  ext i ⟨s, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockHorizontal_apply, kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Right multiplication of `Matrix.colStack V` by `M` forms linear combinations
`∑ r, M r s • V r`. -/
theorem colStack_mul [CommSemiring R] {k l : ℕ} (V : Fin k → Matrix I J R)
    (M : Matrix (Fin k) (Fin l) R) :
    colStack V * M = colStack (fun s ↦ ∑ r : Fin k, M r s • V r) := by
  ext ⟨j, i⟩ s
  simp only [Matrix.mul_apply, colStack_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Matrix-vector multiplication by `Matrix.colStack V` gives the vectorized linear combination
`∑ r, c r • V r`. -/
theorem colStack_mulVec [CommSemiring R] {k : ℕ} (V : Fin k → Matrix I J R) (c : Fin k → R) :
    colStack V *ᵥ c = (∑ r : Fin k, c r • V r).vec := by
  ext ⟨j, i⟩
  change ∑ r : Fin k, V r i j * c r = (∑ r : Fin k, c r • V r) i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Left-multiplying `Matrix.colStack V` by `Matrix.kroneckerRep L` applies `L` to each `V r`. -/
theorem kroneckerRep_mul_colStack [CommSemiring R] [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (L : Module.End R (Matrix I J R)) {k : ℕ} (V : Fin k → Matrix I J R) :
    kroneckerRep L * colStack V = colStack (fun r ↦ L (V r)) := by
  ext p r
  have hcol := congr_fun (vec_apply_eq_kroneckerRep_mulVec L (V r)) p
  simpa [Matrix.mul_apply, mulVec, dotProduct] using hcol.symm

end BlockHorizontalAndColStack

section GlobalArnoldiBridge

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [Fintype J]

/-- Entry `(r, s)` of `(colStack V)ᴴ * (colStack V)` equals the Frobenius inner product
`⟪V r, V s⟫_𝕜`. -/
theorem colStack_conjTranspose_mul_colStack_apply {k : ℕ} (V : Fin k → Matrix I J 𝕜)
    (r s : Fin k) : ((colStack V)ᴴ * colStack V) r s = ⟪V r, V s⟫_𝕜 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, frobenius_inner_eq_sum_conj_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.star_def]

/-- `(colStack V)ᴴ * colStack V = 1` if and only if `IsFrobeniusOrthonormal V`. -/
theorem colStack_conjTranspose_mul_colStack {k : ℕ} (V : Fin k → Matrix I J 𝕜) :
    (colStack V)ᴴ * colStack V = 1 ↔ IsFrobeniusOrthonormal V := by
  constructor
  · intro h r s
    have hrs := congr_fun (congr_fun h r) s
    rw [colStack_conjTranspose_mul_colStack_apply, Matrix.one_apply] at hrs
    exact hrs
  · intro h
    ext r s
    rw [colStack_conjTranspose_mul_colStack_apply, h r s, Matrix.one_apply]

/-- `colStack V` has unitary columns (`IsUnitaryCols`) iff `IsFrobeniusOrthonormal V`. -/
@[grind =] theorem isUnitaryCols_colStack_iff {k : ℕ} (V : Fin k → Matrix I J 𝕜) :
    (colStack V).IsUnitaryCols ↔ IsFrobeniusOrthonormal V :=
  (isUnitaryCols_iff).trans (colStack_conjTranspose_mul_colStack V)

/-- `((colStack V)ᴴ).toEuclideanLin (vecEuclideanEquiv 𝕜 I J W)` has `i`-th entry `⟪V i, W⟫_𝕜`. -/
theorem colStack_conjTranspose_toEuclideanLin_vecEuclideanEquiv [DecidableEq I] [DecidableEq J]
    {k : ℕ} (V : Fin k → Matrix I J 𝕜) (W : Matrix I J 𝕜) :
    ((colStack V)ᴴ.toEuclideanLin (vecEuclideanEquiv 𝕜 I J W)) =
      WithLp.toLp 2 fun i : Fin k ↦ ⟪V i, W⟫_𝕜 := by
  apply WithLp.ofLp_injective 2; ext i
  change ∑ p : J × I, star (V i p.2 p.1) * W p.2 p.1 = ⟪V i, W⟫_𝕜
  rw [Fintype.sum_prod_type, Finset.sum_comm, frobenius_inner_eq_sum_conj_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [RCLike.star_def]

/-- A `k`-step **Global Arnoldi decomposition** for `L : Module.End 𝕜 (Matrix I J 𝕜)`:
`V` is Frobenius-orthonormal, `V_next` is Frobenius-orthogonal to each `V i` with norm `0` or `1`,
`H` is upper Hessenberg, and
`L (V j) = ∑ i, H i j • V i + (if j + 1 = k then h_sub • V_next else 0)`. -/
def IsGlobalArnoldiDecomp (L : Module.End 𝕜 (Matrix I J 𝕜)) {k : ℕ}
    (V : Fin k → Matrix I J 𝕜) (H : Matrix (Fin k) (Fin k) 𝕜) (h_sub : 𝕜)
    (V_next : Matrix I J 𝕜) : Prop :=
  IsFrobeniusOrthonormal V ∧
    (∀ i : Fin k, ⟪V i, V_next⟫_𝕜 = 0) ∧
    (‖V_next‖ = 0 ∨ ‖V_next‖ = 1) ∧
    H.IsUpperHessenberg ∧
    ∀ j : Fin k,
      L (V j) = (∑ i : Fin k, H i j • V i) +
        if (j : ℕ) + 1 = k then h_sub • V_next else 0

/-- Definitional expansion of `Matrix.IsGlobalArnoldiDecomp`. -/
theorem isGlobalArnoldiDecomp_def (L : Module.End 𝕜 (Matrix I J 𝕜)) {k : ℕ}
    (V : Fin k → Matrix I J 𝕜) (H : Matrix (Fin k) (Fin k) 𝕜) (h_sub : 𝕜)
    (V_next : Matrix I J 𝕜) :
    IsGlobalArnoldiDecomp L V H h_sub V_next ↔
      IsFrobeniusOrthonormal V ∧
        (∀ i : Fin k, ⟪V i, V_next⟫_𝕜 = 0) ∧
        (‖V_next‖ = 0 ∨ ‖V_next‖ = 1) ∧
        H.IsUpperHessenberg ∧
        ∀ j : Fin k,
          L (V j) = (∑ i : Fin k, H i j • V i) +
            if (j : ℕ) + 1 = k then h_sub • V_next else 0 := by rfl

/-- Simplification characterization of `Matrix.IsGlobalArnoldiDecomp`. -/
@[simp, grind =] theorem isGlobalArnoldiDecomp_iff {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin k → Matrix I J 𝕜} {H : Matrix (Fin k) (Fin k) 𝕜} {h_sub : 𝕜}
    {V_next : Matrix I J 𝕜} :
    IsGlobalArnoldiDecomp L V H h_sub V_next ↔
      IsFrobeniusOrthonormal V ∧
        (∀ i : Fin k, ⟪V i, V_next⟫_𝕜 = 0) ∧
        (‖V_next‖ = 0 ∨ ‖V_next‖ = 1) ∧
        H.IsUpperHessenberg ∧
        ∀ j : Fin k,
          L (V j) = (∑ i : Fin k, H i j • V i) +
            if (j : ℕ) + 1 = k then h_sub • V_next else 0 := by rfl

/-- A rectangular `k`-step **Global Arnoldi decomposition**: `V : Fin (k + 1) → Matrix I J 𝕜` is
Frobenius-orthonormal, `H : Matrix (Fin (k + 1)) (Fin k) 𝕜` is rectangular upper Hessenberg, and
`L (V j.castSucc) = ∑ i : Fin (k + 1), H i j • V i` for every `j : Fin k`. -/
def IsGlobalRectArnoldi (L : Module.End 𝕜 (Matrix I J 𝕜)) {k : ℕ}
    (V : Fin (k + 1) → Matrix I J 𝕜) (H : Matrix (Fin (k + 1)) (Fin k) 𝕜) : Prop :=
  IsFrobeniusOrthonormal V ∧
    H.IsRectUpperHessenberg ∧
    ∀ j : Fin k, L (V j.castSucc) = ∑ i : Fin (k + 1), H i j • V i

/-- Definitional expansion of `Matrix.IsGlobalRectArnoldi`. -/
theorem isGlobalRectArnoldi_def (L : Module.End 𝕜 (Matrix I J 𝕜)) {k : ℕ}
    (V : Fin (k + 1) → Matrix I J 𝕜) (H : Matrix (Fin (k + 1)) (Fin k) 𝕜) :
    IsGlobalRectArnoldi L V H ↔
      IsFrobeniusOrthonormal V ∧
        H.IsRectUpperHessenberg ∧
        ∀ j : Fin k, L (V j.castSucc) = ∑ i : Fin (k + 1), H i j • V i := by rfl

/-- Simplification characterization of `Matrix.IsGlobalRectArnoldi`. -/
@[simp, grind =] theorem isGlobalRectArnoldi_iff {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin (k + 1) → Matrix I J 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜} :
    IsGlobalRectArnoldi L V H ↔
      IsFrobeniusOrthonormal V ∧
        H.IsRectUpperHessenberg ∧
        ∀ j : Fin k, L (V j.castSucc) = ∑ i : Fin (k + 1), H i j • V i := by rfl

/-- Galerkin Hessenberg entry extraction for `Matrix.IsGlobalArnoldiDecomp`:
`H i j = ⟪V i, L (V j)⟫_𝕜`. -/
theorem IsGlobalArnoldiDecomp.entry_eq_inner {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin k → Matrix I J 𝕜} {H : Matrix (Fin k) (Fin k) 𝕜} {h_sub : 𝕜}
    {V_next : Matrix I J 𝕜} (h : IsGlobalArnoldiDecomp L V H h_sub V_next) (i j : Fin k) :
    H i j = ⟪V i, L (V j)⟫_𝕜 := by
  rcases h with ⟨hV, hnext, -, -, hL⟩
  rw [hL j, inner_add_right, hV.inner_sum_smul (fun r ↦ H r j) i]
  split_ifs
  · rw [frobenius_inner_smul_right, hnext i, mul_zero, add_zero]
  · rw [inner_zero_right, add_zero]

/-- Galerkin Hessenberg entry extraction for `Matrix.IsGlobalRectArnoldi`:
`H i j = ⟪V i, L (V j.castSucc)⟫_𝕜`. -/
theorem IsGlobalRectArnoldi.entry_eq_inner {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin (k + 1) → Matrix I J 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : IsGlobalRectArnoldi L V H) (i : Fin (k + 1)) (j : Fin k) :
    H i j = ⟪V i, L (V j.castSucc)⟫_𝕜 := by
  rw [h.2.2 j, h.1.inner_sum_smul (fun r ↦ H r j) i]

/-- **Kronecker Block-Arnoldi identity** for left multiplication `L = mulLeftLinearMap J 𝕜 A`:
`A * 𝒱_k = 𝒱_k (H ⊗ₖ 1) + blockHorizontal (if j + 1 = k then h_sub • V_next else 0)`. -/
theorem IsGlobalArnoldiDecomp.mul_blockHorizontal [DecidableEq J] {A : Matrix I I 𝕜} {k : ℕ}
    {V : Fin k → Matrix I J 𝕜} {H : Matrix (Fin k) (Fin k) 𝕜} {h_sub : 𝕜}
    {V_next : Matrix I J 𝕜}
    (h : IsGlobalArnoldiDecomp (mulLeftLinearMap J 𝕜 A) V H h_sub V_next) :
    A * blockHorizontal V =
      blockHorizontal V * (H ⊗ₖ (1 : Matrix J J 𝕜)) +
        blockHorizontal (fun j : Fin k ↦ if (j : ℕ) + 1 = k then h_sub • V_next else 0) := by
  rw [mul_blockHorizontal_left, blockHorizontal_mul_kronecker_one]
  ext i ⟨j, c⟩
  simp only [Matrix.add_apply, blockHorizontal_apply]
  have hj := congr_fun (congr_fun (h.2.2.2.2 j) i) c
  simpa [mulLeftLinearMap_apply] using hj

/-- Kronecker remainder form of the Block-Arnoldi identity:
`A * 𝒱_k = 𝒱_k (H ⊗ₖ 1) + [V_next] * (h_sub e_{k-1}ᵀ ⊗ₖ 1)`. -/
theorem IsGlobalArnoldiDecomp.mul_blockHorizontal_kronecker [DecidableEq J] {A : Matrix I I 𝕜}
    {k : ℕ} {V : Fin k → Matrix I J 𝕜} {H : Matrix (Fin k) (Fin k) 𝕜} {h_sub : 𝕜}
    {V_next : Matrix I J 𝕜}
    (h : IsGlobalArnoldiDecomp (mulLeftLinearMap J 𝕜 A) V H h_sub V_next) :
    A * blockHorizontal V =
      blockHorizontal V * (H ⊗ₖ (1 : Matrix J J 𝕜)) +
        blockHorizontal (fun _ : Fin 1 ↦ V_next) *
          ((Matrix.of fun (_ : Fin 1) (j : Fin k) ↦
            if (j : ℕ) + 1 = k then h_sub else 0) ⊗ₖ (1 : Matrix J J 𝕜)) := by
  rw [h.mul_blockHorizontal]
  congr 1
  rw [blockHorizontal_mul_kronecker_one]
  ext i ⟨j, c⟩
  simp only [blockHorizontal_apply, Fin.sum_univ_one, Matrix.of_apply]
  split_ifs <;> simp

/-- **Rectangular Kronecker Block-Arnoldi identity** for left multiplication
`L = mulLeftLinearMap J 𝕜 A`:
`A * blockHorizontal (fun j ↦ V j.castSucc) = blockHorizontal V * (H ⊗ₖ 1)`. -/
theorem IsGlobalRectArnoldi.mul_blockHorizontal [DecidableEq J] {A : Matrix I I 𝕜} {k : ℕ}
    {V : Fin (k + 1) → Matrix I J 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : IsGlobalRectArnoldi (mulLeftLinearMap J 𝕜 A) V H) :
    A * blockHorizontal (fun j : Fin k ↦ V j.castSucc) =
      blockHorizontal V * (H ⊗ₖ (1 : Matrix J J 𝕜)) := by
  rw [mul_blockHorizontal_left, blockHorizontal_mul_kronecker_one]
  ext i ⟨j, c⟩
  simp only [blockHorizontal_apply]
  have hj := congr_fun (congr_fun (h.2.2 j) i) c
  simpa [mulLeftLinearMap_apply] using hj

/-- Forward bridge from `Matrix.IsGlobalRectArnoldi` to `Matrix.IsGlobalArnoldiDecomp`. -/
theorem IsGlobalRectArnoldi.isGlobalArnoldiDecomp {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin (k + 1) → Matrix I J 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : IsGlobalRectArnoldi L V H) :
    IsGlobalArnoldiDecomp L (fun j : Fin k ↦ V j.castSucc) H.topSquare
      (if hk : 0 < k then H (Fin.last k) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ else 0)
      (V (Fin.last k)) := by
  rcases h with ⟨hV, hH, hL⟩
  refine ⟨hV.prefix (Nat.le_succ k), fun i ↦ ?_, Or.inr (hV.norm_eq_one (Fin.last k)),
    hH.topSquare_isUpperHessenberg, fun j ↦ ?_⟩
  · simpa [Fin.ne_of_lt i.castSucc_lt_last] using hV i.castSucc (Fin.last k)
  · rw [hL j, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [topSquare_apply]
    · by_cases hj : (j : ℕ) + 1 = k
      · have hk : 0 < k := by omega
        have hj_eq : j = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        simp only [hj, hk, ↓reduceDIte, ↓reduceIte, ← hj_eq]
      · have hzero : H (Fin.last k) j = 0 :=
          isRectUpperHessenberg_iff.mp hH (Fin.last k) j (by simp; omega)
        simp only [hj, ↓reduceIte, hzero, zero_smul]

/-- **Isomorphism bridge (square)**: `L` admits a Global Arnoldi decomposition
`(V, H, h_sub, V_next)` iff `kroneckerRep L` admits the vectorized Arnoldi decomposition
`(colStack V, H, h_sub, vecEuclideanEquiv 𝕜 I J V_next)`. -/
theorem isGlobalArnoldiDecomp_iff_isArnoldiDecomp_kroneckerRep [DecidableEq I] [DecidableEq J]
    (L : Module.End 𝕜 (Matrix I J 𝕜)) {k : ℕ} (V : Fin k → Matrix I J 𝕜)
    (H : Matrix (Fin k) (Fin k) 𝕜) (h_sub : 𝕜) (V_next : Matrix I J 𝕜) :
    IsGlobalArnoldiDecomp L V H h_sub V_next ↔
      (kroneckerRep L).IsArnoldiDecomp (colStack V) H h_sub (vecEuclideanEquiv 𝕜 I J V_next) := by
  rw [isGlobalArnoldiDecomp_iff, isArnoldiDecomp_iff, ← colStack_conjTranspose_mul_colStack V,
    colStack_conjTranspose_toEuclideanLin_vecEuclideanEquiv, norm_vecEuclideanEquiv]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  · constructor
    · intro h; apply WithLp.ofLp_injective 2; ext i; exact h i
    · intro h i; simpa using congr_fun (congr_arg WithLp.ofLp h) i
  · rw [kroneckerRep_mul_colStack, colStack_mul]
    constructor
    · intro hL; ext ⟨c, r⟩ j
      have hj := congr_fun (congr_fun (hL j) r) c
      simp only [Matrix.add_apply, colStack_apply, Matrix.of_apply, vecEuclideanEquiv_entry]
      split_ifs with hjk
      · simpa [hjk, mul_comm] using hj
      · simpa [hjk] using hj
    · intro hM j; ext r c
      have hrc := congr_fun (congr_fun hM (c, r)) j
      simp only [Matrix.add_apply, colStack_apply, Matrix.of_apply, vecEuclideanEquiv_entry] at hrc
      split_ifs at hrc with hjk
      · simpa [hjk, mul_comm] using hrc
      · simpa [hjk] using hrc

/-- **Isomorphism bridge (rectangular)**: `L` admits a rectangular Global Arnoldi decomposition
`(V, H)` iff `kroneckerRep L` admits the vectorized rectangular Arnoldi decomposition
`(colStack V, H)`. -/
theorem isGlobalRectArnoldi_iff_isRectArnoldi_kroneckerRep [DecidableEq I] [DecidableEq J]
    (L : Module.End 𝕜 (Matrix I J 𝕜)) {k : ℕ} (V : Fin (k + 1) → Matrix I J 𝕜)
    (H : Matrix (Fin (k + 1)) (Fin k) 𝕜) :
    IsGlobalRectArnoldi L V H ↔ (kroneckerRep L).IsRectArnoldi (colStack V) H := by
  rw [isGlobalRectArnoldi_iff, isRectArnoldi_iff, isUnitaryCols_colStack_iff]
  refine and_congr_right fun _ ↦ and_congr Iff.rfl ?_
  rw [firstCols_colStack, kroneckerRep_mul_colStack, colStack_mul]
  constructor
  · intro hL; ext ⟨c, r⟩ j
    have hj := congr_fun (congr_fun (hL j) r) c
    simpa [colStack_apply] using hj
  · intro hM j; ext r c
    have hrc := congr_fun (congr_fun hM (c, r)) j
    simpa [colStack_apply] using hrc

end GlobalArnoldiBridge

/-! ### 3. Constructive Modified Gram–Schmidt (MGS) and Projection Preservation -/

section ModifiedGramSchmidt

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- One elementary Modified Gram–Schmidt (MGS) projection step removing the component along `u`
from `w`: `mgsStep 𝕜 u w = w - ⟪u, w⟫_𝕜 • u`. -/
def mgsStep (u w : E) : E := w - ⟪u, w⟫_𝕜 • u

/-- Definitional expansion of `Matrix.mgsStep`. -/
theorem mgsStep_def (u w : E) : mgsStep 𝕜 u w = w - ⟪u, w⟫_𝕜 • u := by rfl

/-- Iterated MGS orthogonalization sweep of `w` against `u 0, …, u (m - 1)`. -/
def mgsSweep (u : ℕ → E) (w : E) : ℕ → E
  | 0 => w
  | m + 1 => mgsStep 𝕜 (u m) (mgsSweep u w m)

/-- Definitional expansion of `Matrix.mgsSweep` at `0`. -/
@[simp, grind =] theorem mgsSweep_zero (u : ℕ → E) (w : E) : mgsSweep 𝕜 u w 0 = w := by rfl

/-- Definitional recurrence of `Matrix.mgsSweep` at `m + 1`. -/
@[simp, grind =] theorem mgsSweep_succ (u : ℕ → E) (w : E) (m : ℕ) :
    mgsSweep 𝕜 u w (m + 1) = mgsStep 𝕜 (u m) (mgsSweep 𝕜 u w m) := by rfl

/-- The `i`-th MGS orthogonalization coefficient `⟪u i, mgsSweep 𝕜 u w i⟫_𝕜`. -/
def mgsCoeff (u : ℕ → E) (w : E) (i : ℕ) : 𝕜 := ⟪u i, mgsSweep 𝕜 u w i⟫_𝕜

/-- Definitional expansion of `Matrix.mgsCoeff`. -/
theorem mgsCoeff_def (u : ℕ → E) (w : E) (i : ℕ) :
    mgsCoeff 𝕜 u w i = ⟪u i, mgsSweep 𝕜 u w i⟫_𝕜 := by rfl

/-- Exact telescoping expansion of `Matrix.mgsSweep`:
`mgsSweep 𝕜 u w m = w - ∑ i ∈ Finset.range m, mgsCoeff 𝕜 u w i • u i` (unconditionally for any
sequence `u`). -/
theorem mgsSweep_eq_sub_sum (u : ℕ → E) (w : E) (m : ℕ) :
    mgsSweep 𝕜 u w m = w - ∑ i ∈ Finset.range m, mgsCoeff 𝕜 u w i • u i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mgsSweep_succ, mgsStep_def, ← mgsCoeff_def, ih, Finset.sum_range_succ]
    abel

private def mgsSweepFin : (s : ℕ) → (Fin s → E) → E → E
  | 0, _, w => w
  | s + 1, u, w => mgsStep 𝕜 (u (Fin.last s)) (mgsSweepFin s (fun i ↦ u i.castSucc) w)

private lemma mgsSweepFin_eq_mgsSweep (u : ℕ → E) (w : E) :
    ∀ s : ℕ, mgsSweepFin 𝕜 s (fun i ↦ u i.val) w = mgsSweep 𝕜 u w s
  | 0 => rfl
  | s + 1 => by
    rw [mgsSweepFin, mgsSweep_succ]; congr 1
    simpa only [Fin.val_castSucc] using mgsSweepFin_eq_mgsSweep u w s

private noncomputable def arnoldiMGSPrefix (f : E → E) (r₀ : E) : (k : ℕ) → Fin (k + 1) → E
  | 0 => fun _ ↦ if ‖r₀‖ = 0 then 0 else ((‖r₀‖ : 𝕜)⁻¹) • r₀
  | k + 1 =>
    let prev := arnoldiMGSPrefix f r₀ k
    let w := mgsSweepFin 𝕜 (k + 1) prev (f (prev (Fin.last k)))
    Fin.snoc prev (if ‖w‖ = 0 then 0 else ((‖w‖ : 𝕜)⁻¹) • w)

private lemma arnoldiMGSPrefix_succ (f : E → E) (r₀ : E) (k : ℕ) :
    arnoldiMGSPrefix 𝕜 f r₀ (k + 1) =
      let prev := arnoldiMGSPrefix 𝕜 f r₀ k
      let w := mgsSweepFin 𝕜 (k + 1) prev (f (prev (Fin.last k)))
      Fin.snoc prev (if ‖w‖ = 0 then 0 else ((‖w‖ : 𝕜)⁻¹) • w) := by rfl

private lemma arnoldiMGSPrefix_castLE (f : E → E) (r₀ : E) :
    ∀ {j k : ℕ} (hjk : j ≤ k) (i : Fin (j + 1)),
      arnoldiMGSPrefix 𝕜 f r₀ k (Fin.castLE (Nat.succ_le_succ hjk) i) =
        arnoldiMGSPrefix 𝕜 f r₀ j i
  | j, 0, hjk, _ => by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk; rfl
  | j, k + 1, hjk, i => by
    rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
    · rw [arnoldiMGSPrefix_succ]
      rw [show Fin.castLE (Nat.succ_le_succ hjk) i =
        (Fin.castLE (Nat.succ_le_succ (Nat.lt_succ_iff.mp hlt)) i).castSucc from rfl]
      rw [Fin.snoc_castSucc]
      exact arnoldiMGSPrefix_castLE f r₀ (Nat.lt_succ_iff.mp hlt) i
    · rfl

/-- Constructive Modified Gram–Schmidt Arnoldi basis sequence `arnoldiMGSSeq 𝕜 f r₀ : ℕ → E`
generated by `f : E → E` starting from `r₀ : E` (normalizing `0` to `0`). -/
noncomputable def arnoldiMGSSeq (f : E → E) (r₀ : E) (k : ℕ) : E :=
  arnoldiMGSPrefix 𝕜 f r₀ k (Fin.last k)

private lemma arnoldiMGSPrefix_eq_seq (f : E → E) (r₀ : E) (k : ℕ) (i : Fin (k + 1)) :
    arnoldiMGSPrefix 𝕜 f r₀ k i = arnoldiMGSSeq 𝕜 f r₀ i.val := by
  have hi : i = Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)) (Fin.last i.val) := by
    ext; simp
  conv_lhs => rw [hi]
  exact arnoldiMGSPrefix_castLE 𝕜 f r₀ (Nat.le_of_lt_succ i.isLt) (Fin.last i.val)

/-- Definitional expansion of `Matrix.arnoldiMGSSeq` at `0`. -/
theorem arnoldiMGSSeq_zero (f : E → E) (r₀ : E) :
    arnoldiMGSSeq 𝕜 f r₀ 0 = if ‖r₀‖ = 0 then 0 else ((‖r₀‖ : 𝕜)⁻¹) • r₀ := by rfl

/-- Definitional recurrence of `Matrix.arnoldiMGSSeq` at `j + 1`. -/
theorem arnoldiMGSSeq_succ (f : E → E) (r₀ : E) (j : ℕ) :
    arnoldiMGSSeq 𝕜 f r₀ (j + 1) =
      let w := mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 f r₀) (f (arnoldiMGSSeq 𝕜 f r₀ j)) (j + 1)
      if ‖w‖ = 0 then 0 else ((‖w‖ : 𝕜)⁻¹) • w := by
  rw [arnoldiMGSSeq, arnoldiMGSPrefix_succ]; dsimp only; rw [Fin.snoc_last]
  have hprev : arnoldiMGSPrefix 𝕜 f r₀ j = fun i : Fin (j + 1) ↦ arnoldiMGSSeq 𝕜 f r₀ i.val :=
    funext (arnoldiMGSPrefix_eq_seq 𝕜 f r₀ j)
  have hlast : arnoldiMGSPrefix 𝕜 f r₀ j (Fin.last j) = arnoldiMGSSeq 𝕜 f r₀ j := rfl
  rw [hlast, hprev, mgsSweepFin_eq_mgsSweep]

/-- Entry `(i, j)` of the upper-Hessenberg matrix generated by the constructive MGS Arnoldi
process `Matrix.arnoldiMGSSeq`. -/
noncomputable def arnoldiMGSHess (f : E → E) (r₀ : E) (i j : ℕ) : 𝕜 :=
  if i ≤ j then mgsCoeff 𝕜 (arnoldiMGSSeq 𝕜 f r₀) (f (arnoldiMGSSeq 𝕜 f r₀ j)) i
  else if i = j + 1 then
    ((‖mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 f r₀) (f (arnoldiMGSSeq 𝕜 f r₀ j)) (j + 1)‖ : ℝ) : 𝕜)
  else 0

/-- Definitional expansion of `Matrix.arnoldiMGSHess`. -/
theorem arnoldiMGSHess_def (f : E → E) (r₀ : E) (i j : ℕ) :
    arnoldiMGSHess 𝕜 f r₀ i j =
      if i ≤ j then mgsCoeff 𝕜 (arnoldiMGSSeq 𝕜 f r₀) (f (arnoldiMGSSeq 𝕜 f r₀ j)) i
      else if i = j + 1 then
        ((‖mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 f r₀) (f (arnoldiMGSSeq 𝕜 f r₀ j)) (j + 1)‖ : ℝ) : 𝕜)
      else 0 := by rfl

/-- Exact MGS Arnoldi column recurrence: unconditionally for every `j : ℕ`,
`f (u j) = (∑ i ∈ Finset.range (j + 1), h i j • u i) + h (j + 1) j • u (j + 1)`. -/
theorem apply_arnoldiMGSSeq_eq_sum (f : E → E) (r₀ : E) (j : ℕ) :
    f (arnoldiMGSSeq 𝕜 f r₀ j) =
      (∑ i ∈ Finset.range (j + 1), arnoldiMGSHess 𝕜 f r₀ i j • arnoldiMGSSeq 𝕜 f r₀ i) +
        arnoldiMGSHess 𝕜 f r₀ (j + 1) j • arnoldiMGSSeq 𝕜 f r₀ (j + 1) := by
  set u := arnoldiMGSSeq 𝕜 f r₀
  set w := mgsSweep 𝕜 u (f (u j)) (j + 1)
  have hsum : ∑ i ∈ Finset.range (j + 1), arnoldiMGSHess 𝕜 f r₀ i j • u i =
      ∑ i ∈ Finset.range (j + 1), mgsCoeff 𝕜 u (f (u j)) i • u i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [arnoldiMGSHess_def, hij, ↓reduceIte]; rfl
  have hlast : arnoldiMGSHess 𝕜 f r₀ (j + 1) j • u (j + 1) = w := by
    simp only [arnoldiMGSHess_def, Nat.not_succ_le_self, ↓reduceIte]
    dsimp only [u]; rw [arnoldiMGSSeq_succ]; dsimp only
    change ((‖w‖ : ℝ) : 𝕜) • (if ‖w‖ = 0 then (0 : E) else ((‖w‖ : 𝕜)⁻¹) • w) = w
    by_cases hw : ‖w‖ = 0
    · simp only [hw, ↓reduceIte, RCLike.ofReal_zero, zero_smul, (norm_eq_zero.mp hw).symm]
    · have hwK : (‖w‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hw
      simp only [hw, ↓reduceIte, smul_smul, mul_inv_cancel₀ hwK, one_smul]
  have hw_eq : w = f (u j) - ∑ i ∈ Finset.range (j + 1), mgsCoeff 𝕜 u (f (u j)) i • u i :=
    mgsSweep_eq_sub_sum 𝕜 u (f (u j)) (j + 1)
  rw [hsum, hlast, hw_eq]; abel

/-- Every norm of `Matrix.arnoldiMGSSeq 𝕜 f r₀ j` is either `0` or `1`. -/
theorem norm_arnoldiMGSSeq_eq_zero_or_one (f : E → E) (r₀ : E) (j : ℕ) :
    ‖arnoldiMGSSeq 𝕜 f r₀ j‖ = 0 ∨ ‖arnoldiMGSSeq 𝕜 f r₀ j‖ = 1 := by
  have hnorm_ite : ∀ v : E,
      ‖if ‖v‖ = 0 then (0 : E) else ((‖v‖ : 𝕜)⁻¹) • v‖ = 0 ∨
        ‖if ‖v‖ = 0 then (0 : E) else ((‖v‖ : 𝕜)⁻¹) • v‖ = 1 := fun v ↦ by
    split_ifs with h0
    · exact Or.inl (by simp)
    · exact Or.inr (by rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)), inv_mul_cancel₀ h0])
  cases j with
  | zero => rw [arnoldiMGSSeq_zero]; exact hnorm_ite r₀
  | succ j => rw [arnoldiMGSSeq_succ]; exact hnorm_ite _

end ModifiedGramSchmidt

section
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
/-- If `arnoldiMGSSeq 𝕜 f r₀ j ≠ 0`, then `‖arnoldiMGSSeq 𝕜 f r₀ j‖ = 1`. -/
theorem norm_arnoldiMGSSeq_eq_one {f : E → E} {r₀ : E} {j : ℕ} (hj : arnoldiMGSSeq 𝕜 f r₀ j ≠ 0) :
    ‖arnoldiMGSSeq 𝕜 f r₀ j‖ = 1 :=
  (norm_arnoldiMGSSeq_eq_zero_or_one 𝕜 f r₀ j).resolve_left (mt norm_eq_zero.mp hj)
end

section ModifiedGramSchmidtCont

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

section MGSOrthogonal

private lemma inner_mgsSweep_eq_zero_of_lt {u : ℕ → E} {n : ℕ}
    (hnorm : ∀ i < n, ‖u i‖ = 1) (horth : ∀ i j, i < j → j < n → ⟪u i, u j⟫_𝕜 = 0)
    (w : E) : ∀ s ≤ n, ∀ i < s, ⟪u i, mgsSweep 𝕜 u w s⟫_𝕜 = 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | s + 1, hs, i, hi => by
    have ih := inner_mgsSweep_eq_zero_of_lt hnorm horth w s (Nat.le_of_succ_le hs)
    rw [mgsSweep_succ, mgsStep_def, inner_sub_right, inner_smul_right]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hui_us : ⟪u i, u s⟫_𝕜 = 0 := horth i s hlt hs
      rw [ih i hlt, hui_us, mul_zero, sub_zero]
    · subst heq
      have hus : ⟪u i, u i⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm i hs]; simp
      rw [hus, mul_one, sub_self]

private lemma mgsCoeff_eq_inner_of_orthonormal {u : ℕ → E} {n : ℕ}
    (horth : ∀ i j, i < j → j < n → ⟪u i, u j⟫_𝕜 = 0) (w : E) {i : ℕ} (hi : i < n) :
    mgsCoeff 𝕜 u w i = ⟪u i, w⟫_𝕜 := by
  rw [mgsCoeff_def, mgsSweep_eq_sub_sum, inner_sub_right, inner_sum]
  have hzero : ∑ r ∈ Finset.range i, ⟪u i, mgsCoeff 𝕜 u w r • u r⟫_𝕜 = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hri : r < i := Finset.mem_range.mp hr
    have hconj : ⟪u i, u r⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, horth r i hri hi, map_zero]
    rw [inner_smul_right, hconj, mul_zero]
  rw [hzero, sub_zero]

/-- Inductive orthonormality and Hessenberg Galerkin entry formula for `Matrix.arnoldiMGSSeq`
on any function `f : E → E` in an inner product space. -/
theorem arnoldiMGSSeq_orthonormal (f : E → E) (r₀ : E) :
    ∀ ℓ : ℕ, (∀ i < ℓ, arnoldiMGSSeq 𝕜 f r₀ i ≠ 0) →
      (∀ i j, i < ℓ → j < ℓ → ⟪arnoldiMGSSeq 𝕜 f r₀ i, arnoldiMGSSeq 𝕜 f r₀ j⟫_𝕜 =
        if i = j then 1 else 0) ∧
      (∀ i j, i ≤ j → j < ℓ →
        arnoldiMGSHess 𝕜 f r₀ i j = ⟪arnoldiMGSSeq 𝕜 f r₀ i, f (arnoldiMGSSeq 𝕜 f r₀ j)⟫_𝕜)
  | 0, _ => ⟨fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | ℓ + 1, hne => by
    have hne_prev : ∀ i < ℓ, arnoldiMGSSeq 𝕜 f r₀ i ≠ 0 :=
      fun i hi ↦ hne i (Nat.lt_succ_of_lt hi)
    obtain ⟨horth_prev, _⟩ := arnoldiMGSSeq_orthonormal f r₀ ℓ hne_prev
    have hnorm_prev : ∀ i < ℓ, ‖arnoldiMGSSeq 𝕜 f r₀ i‖ = 1 :=
      fun i hi ↦ norm_arnoldiMGSSeq_eq_one (hne_prev i hi)
    have hstrict_prev : ∀ i j, i < j → j < ℓ →
        ⟪arnoldiMGSSeq 𝕜 f r₀ i, arnoldiMGSSeq 𝕜 f r₀ j⟫_𝕜 = 0 := fun i j hij hj ↦ by
      rw [horth_prev i j (hij.trans hj) hj]; simp [hij.ne]
    have hlast_orth : ∀ i < ℓ, ⟪arnoldiMGSSeq 𝕜 f r₀ i, arnoldiMGSSeq 𝕜 f r₀ ℓ⟫_𝕜 = 0 := by
      intro i hi
      cases ℓ with
      | zero => exact absurd hi (Nat.not_lt_zero _)
      | succ ℓ' =>
        have hne_last := hne (ℓ' + 1) (Nat.lt_succ_self _)
        rw [arnoldiMGSSeq_succ] at hne_last ⊢
        dsimp only at hne_last ⊢
        have hw0 :
            ‖mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 f r₀) (f (arnoldiMGSSeq 𝕜 f r₀ ℓ')) (ℓ' + 1)‖ ≠ 0 :=
          fun hz ↦ hne_last (by simp only [hz, ↓reduceIte])
        simp only [hw0, ↓reduceIte]
        rw [inner_smul_right,
          inner_mgsSweep_eq_zero_of_lt 𝕜 hnorm_prev hstrict_prev _ (ℓ' + 1) le_rfl i hi, mul_zero]
    have horth : ∀ i j, i < ℓ + 1 → j < ℓ + 1 →
        ⟪arnoldiMGSSeq 𝕜 f r₀ i, arnoldiMGSSeq 𝕜 f r₀ j⟫_𝕜 = if i = j then 1 else 0 := by
      intro i j hi hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact horth_prev i j hi' hj'
      · simp [hi'.ne, hlast_orth i hi']
      · rw [← inner_conj_symm, hlast_orth j hj']; simp [hj'.ne.symm]
      · simp [inner_self_eq_norm_sq_to_K, norm_arnoldiMGSSeq_eq_one (hne _ hi)]
    have hstrict : ∀ i j, i < j → j < ℓ + 1 →
        ⟪arnoldiMGSSeq 𝕜 f r₀ i, arnoldiMGSSeq 𝕜 f r₀ j⟫_𝕜 = 0 := fun i j hij hj ↦ by
      rw [horth i j (hij.trans hj) hj]; simp [hij.ne]
    refine ⟨horth, fun i j hij hj ↦ ?_⟩
    simp only [arnoldiMGSHess_def, hij, ↓reduceIte]
    exact mgsCoeff_eq_inner_of_orthonormal 𝕜 hstrict _ (hij.trans_lt hj)

private lemma span_arnoldiMGSSeq_subset_krylov (f : Module.End 𝕜 E) (r₀ : E) :
    ∀ m : ℕ, Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio m) ≤ f.krylovSubspace r₀ m
  | 0 => by simp
  | m + 1 => by
    have ih := span_arnoldiMGSSeq_subset_krylov f r₀ m
    rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjm
    · exact f.krylovSubspace_mono r₀ (Nat.le_succ m) (ih (Submodule.subset_span ⟨j, hlt, rfl⟩))
    · subst hjm
      cases j with
      | zero =>
        rw [arnoldiMGSSeq_zero, Module.End.krylovSubspace_one]
        split_ifs
        · exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton r₀))
      | succ m' =>
        rw [arnoldiMGSSeq_succ]; dsimp only
        have hm1 : Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio (m' + 1)) ≤
            f.krylovSubspace r₀ (m' + 1) := ih
        have hmem_m' : arnoldiMGSSeq 𝕜 f r₀ m' ∈ f.krylovSubspace r₀ (m' + 1) :=
          hm1 (Submodule.subset_span ⟨m', Nat.lt_succ_self m', rfl⟩)
        have hf_mem : f (arnoldiMGSSeq 𝕜 f r₀ m') ∈ f.krylovSubspace r₀ (m' + 2) := by
          rw [Module.End.krylovSubspace_def] at hmem_m' ⊢
          have hcomap : Submodule.span 𝕜 ((fun r ↦ (f ^ r) r₀) '' Set.Iio (m' + 1)) ≤
              (Submodule.span 𝕜 ((fun r ↦ (f ^ r) r₀) '' Set.Iio (m' + 2))).comap f := by
            rw [Submodule.span_le]; rintro _ ⟨r, hr, rfl⟩
            change f ((f ^ r) r₀) ∈
              Submodule.span 𝕜 ((fun r ↦ (f ^ r) r₀) '' Set.Iio (m' + 2))
            rw [← mul_apply_eq_comp, ← pow_succ']
            exact Submodule.subset_span ⟨r + 1, Nat.succ_lt_succ hr, rfl⟩
          exact hcomap hmem_m'
        have hw_mem : mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 f r₀)
            (f (arnoldiMGSSeq 𝕜 f r₀ m')) (m' + 1) ∈ f.krylovSubspace r₀ (m' + 2) := by
          rw [mgsSweep_eq_sub_sum]
          refine Submodule.sub_mem _ hf_mem (Submodule.sum_mem _ fun i hi ↦ ?_)
          exact Submodule.smul_mem _ _ (f.krylovSubspace_mono r₀ (Nat.le_succ _)
            (hm1 (Submodule.subset_span ⟨i, Finset.mem_range.mp hi, rfl⟩)))
        split_ifs
        · exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ hw_mem

/-- **MGS Arnoldi inductive orthogonality and Krylov-span theorem** in any inner product space:
if `arnoldiMGSSeq 𝕜 f r₀ i ≠ 0` for every `i < ℓ`, then `(arnoldiMGSSeq 𝕜 f r₀)` is orthonormal on
`i < ℓ`, every Hessenberg entry `i ≤ j < ℓ` equals `⟪u i, f (u j)⟫_𝕜`, and for all `m ≤ ℓ`,
`span {u 0, …, u (m - 1)} = f.krylovSubspace r₀ m`. -/
theorem arnoldiMGSSeq_orthonormal_and_span (f : Module.End 𝕜 E) (r₀ : E) :
    ∀ ℓ : ℕ, (∀ i < ℓ, arnoldiMGSSeq 𝕜 f r₀ i ≠ 0) →
      (∀ i j, i < ℓ → j < ℓ → ⟪arnoldiMGSSeq 𝕜 f r₀ i, arnoldiMGSSeq 𝕜 f r₀ j⟫_𝕜 =
        if i = j then 1 else 0) ∧
      (∀ i j, i ≤ j → j < ℓ →
        arnoldiMGSHess 𝕜 f r₀ i j = ⟪arnoldiMGSSeq 𝕜 f r₀ i, f (arnoldiMGSSeq 𝕜 f r₀ j)⟫_𝕜) ∧
      (∀ m ≤ ℓ, Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio m) = f.krylovSubspace r₀ m)
  | 0, _ => ⟨fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun m hm ↦ by simp [Nat.eq_zero_of_le_zero hm]⟩
  | ℓ + 1, hne => by
    have hne_prev : ∀ i < ℓ, arnoldiMGSSeq 𝕜 f r₀ i ≠ 0 :=
      fun i hi ↦ hne i (Nat.lt_succ_of_lt hi)
    obtain ⟨_, _, hspan_prev⟩ := arnoldiMGSSeq_orthonormal_and_span f r₀ ℓ hne_prev
    obtain ⟨horth, hhess⟩ := arnoldiMGSSeq_orthonormal 𝕜 (f : E → E) r₀ (ℓ + 1) hne
    refine ⟨horth, hhess, fun m hm ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact hspan_prev m (Nat.lt_succ_iff.mp hlt)
    · refine le_antisymm (span_arnoldiMGSSeq_subset_krylov 𝕜 f r₀ (ℓ + 1)) ?_
      cases ℓ with
      | zero =>
        rw [Module.End.krylovSubspace_one, Submodule.span_singleton_le_iff_mem]
        have hne0 : arnoldiMGSSeq 𝕜 f r₀ 0 ≠ 0 := hne 0 Nat.zero_lt_one
        have hr0 : ‖r₀‖ ≠ 0 := fun hz ↦ hne0 (by simp [arnoldiMGSSeq_zero, hz])
        have hr0K : (‖r₀‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr0
        have heq : r₀ = (‖r₀‖ : 𝕜) • arnoldiMGSSeq 𝕜 f r₀ 0 := by
          simp [arnoldiMGSSeq_zero, hr0, smul_smul, hr0K]
        have h0 : arnoldiMGSSeq 𝕜 f r₀ 0 ∈ Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio 1) :=
          Submodule.subset_span ⟨0, Nat.zero_lt_one, rfl⟩
        have h1 := Submodule.smul_mem _ (‖r₀‖ : 𝕜) h0
        rwa [← heq] at h1
      | succ ℓ' =>
        have hprev := hspan_prev (ℓ' + 1) le_rfl
        rw [Module.End.krylovSubspace_def, Submodule.span_le]
        rintro _ ⟨r, hr, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrlt | rfl
        · exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ _)))
            (hprev ▸ f.pow_apply_mem_krylovSubspace r₀ hrlt)
        · have hmem_pow : (f ^ ℓ') r₀ ∈
              Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio (ℓ' + 1)) :=
            hprev ▸ f.pow_apply_mem_krylovSubspace r₀ (Nat.lt_succ_self ℓ')
          have hexp : f ((f ^ ℓ') r₀) = (f ^ (ℓ' + 1)) r₀ := by rw [pow_succ', mul_apply_eq_comp]
          change (f ^ (ℓ' + 1)) r₀ ∈ Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio (ℓ' + 2))
          rw [← hexp]
          have hmap : (Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio (ℓ' + 1))).map f ≤
              Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio (ℓ' + 2)) := by
            rw [Submodule.map_span, Submodule.span_le]
            rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
            rw [apply_arnoldiMGSSeq_eq_sum 𝕜 (f : E → E) r₀ j]
            have hjle : j ≤ ℓ' := Nat.lt_succ_iff.mp hj
            refine Submodule.add_mem _ (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
              (Submodule.subset_span ⟨i, (Finset.mem_range.mp hi).trans_le
                (Nat.le_succ_of_le (Nat.succ_le_succ hjle)), rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩))
          exact hmap (Submodule.mem_map_of_mem hmem_pow)

/-- For any sequence `u : ℕ → E`, `w - mgsSweep 𝕜 u w m` lies in `span {u 0, …, u (m - 1)}`. -/
theorem sub_mgsSweep_mem_span (u : ℕ → E) (w : E) (m : ℕ) :
    w - mgsSweep 𝕜 u w m ∈ Submodule.span 𝕜 (u '' Set.Iio m) := by
  rw [mgsSweep_eq_sub_sum, sub_sub_cancel]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, Finset.mem_range.mp hi, rfl⟩)

/-- When `arnoldiMGSSeq 𝕜 f r₀` is nonvanishing on `< ℓ`, `mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 f r₀) w m`
is orthogonal to `span {u 0, …, u (m - 1)}` for all `m ≤ ℓ`. -/
theorem mgsSweep_inner_eq_zero_of_mem_span {f : E → E} {r₀ : E} {ℓ : ℕ}
    (hne : ∀ i < ℓ, arnoldiMGSSeq 𝕜 f r₀ i ≠ 0) (w : E) {m : ℕ} (hm : m ≤ ℓ)
    {z : E} (hz : z ∈ Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio m)) :
    ⟪mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 f r₀) w m, z⟫_𝕜 = 0 := by
  set u := arnoldiMGSSeq 𝕜 f r₀
  obtain ⟨horth, -⟩ := arnoldiMGSSeq_orthonormal 𝕜 f r₀ ℓ hne
  have hnorm : ∀ i < m, ‖u i‖ = 1 := fun i hi ↦ norm_arnoldiMGSSeq_eq_one (hne i (hi.trans_le hm))
  have hstrict : ∀ i j, i < j → j < m → ⟪u i, u j⟫_𝕜 = 0 := fun i j hij hj ↦ by
    rw [horth i j ((hij.trans hj).trans_le hm) (hj.trans_le hm)]; simp [hij.ne]
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
    rw [inner_add_right, ha, hb, add_zero]) (fun c a _ ha ↦ by
    rw [inner_smul_right, ha, mul_zero]) hz
  rintro _ ⟨i, hi, rfl⟩
  rw [← inner_conj_symm, inner_mgsSweep_eq_zero_of_lt 𝕜 hnorm hstrict w m le_rfl i hi, map_zero]

/-- **Variational projection form of `Matrix.mgsSweep`**: when `arnoldiMGSSeq 𝕜 f r₀` is
nonvanishing on `< ℓ`, for every `m ≤ ℓ` and `w : E`, `mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 f r₀) w m`
equals the orthogonal complement
`w - (Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio m)).starProjection w`. -/
theorem mgsSweep_eq_sub_starProjection {f : E → E} {r₀ : E} {ℓ : ℕ}
    (hne : ∀ i < ℓ, arnoldiMGSSeq 𝕜 f r₀ i ≠ 0) (w : E) {m : ℕ} (hm : m ≤ ℓ)
    [(Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio m)).HasOrthogonalProjection] :
    mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 f r₀) w m =
      w - (Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio m)).starProjection w := by
  set S := Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 f r₀ '' Set.Iio m)
  have hproj : S.starProjection w = w - mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 f r₀) w m :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (sub_mgsSweep_mem_span 𝕜 _ w m)
      fun z hz ↦ by rw [sub_sub_cancel]; exact mgsSweep_inner_eq_zero_of_mem_span 𝕜 hne w hm hz
  rw [hproj, sub_sub_cancel]

private lemma map_mgsSweep_raw {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (Φ : E → F) (hsub : ∀ x y, Φ (x - y) = Φ x - Φ y)
    (hsmul : ∀ (c : 𝕜) (x : E), Φ (c • x) = c • Φ x) (hinner : ∀ x y, ⟪Φ x, Φ y⟫_𝕜 = ⟪x, y⟫_𝕜)
    {u₁ : ℕ → E} {u₂ : ℕ → F} {w₁ : E} {w₂ : F} (hw : Φ w₁ = w₂) :
    ∀ s : ℕ, (∀ i < s, Φ (u₁ i) = u₂ i) → Φ (mgsSweep 𝕜 u₁ w₁ s) = mgsSweep 𝕜 u₂ w₂ s
  | 0, _ => hw
  | s + 1, hu => by
    rw [mgsSweep_succ, mgsSweep_succ, mgsStep_def, mgsStep_def, hsub, hsmul,
      map_mgsSweep_raw Φ hsub hsmul hinner hw s fun i hi ↦ hu i (Nat.lt_succ_of_lt hi),
      ← hu s (Nat.lt_succ_self s), ← hinner (u₁ s) (mgsSweep 𝕜 u₁ w₁ s),
      ← map_mgsSweep_raw Φ hsub hsmul hinner hw s fun i hi ↦ hu i (Nat.lt_succ_of_lt hi)]

private lemma map_mgsCoeff_raw {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (Φ : E → F) (hsub : ∀ x y, Φ (x - y) = Φ x - Φ y)
    (hsmul : ∀ (c : 𝕜) (x : E), Φ (c • x) = c • Φ x) (hinner : ∀ x y, ⟪Φ x, Φ y⟫_𝕜 = ⟪x, y⟫_𝕜)
    {u₁ : ℕ → E} {u₂ : ℕ → F} {w₁ : E} {w₂ : F} (hw : Φ w₁ = w₂)
    {i s : ℕ} (hi : i < s) (hu : ∀ r < s, Φ (u₁ r) = u₂ r) :
    mgsCoeff 𝕜 u₁ w₁ i = mgsCoeff 𝕜 u₂ w₂ i := by
  rw [mgsCoeff_def, mgsCoeff_def, ← hu i hi,
    ← map_mgsSweep_raw 𝕜 Φ hsub hsmul hinner hw i fun r hr ↦ hu r (hr.trans hi), hinner]

private lemma map_arnoldiMGSSeq_and_hess_raw {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (Φ : E → F) (hzero : Φ 0 = 0)
    (hsub : ∀ x y, Φ (x - y) = Φ x - Φ y) (hsmul : ∀ (c : 𝕜) (x : E), Φ (c • x) = c • Φ x)
    (hinner : ∀ x y, ⟪Φ x, Φ y⟫_𝕜 = ⟪x, y⟫_𝕜) (hnorm : ∀ x, ‖Φ x‖ = ‖x‖)
    {f₁ : E → E} {f₂ : F → F} (hinter : ∀ x : E, Φ (f₁ x) = f₂ (Φ x)) (r₀ : E) :
    (∀ j : ℕ, Φ (arnoldiMGSSeq 𝕜 f₁ r₀ j) = arnoldiMGSSeq 𝕜 f₂ (Φ r₀) j) ∧
      (∀ i j : ℕ, arnoldiMGSHess 𝕜 f₁ r₀ i j = arnoldiMGSHess 𝕜 f₂ (Φ r₀) i j) := by
  have hseq : ∀ j : ℕ, Φ (arnoldiMGSSeq 𝕜 f₁ r₀ j) = arnoldiMGSSeq 𝕜 f₂ (Φ r₀) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero =>
        rw [arnoldiMGSSeq_zero, arnoldiMGSSeq_zero, hnorm]
        split_ifs
        · exact hzero
        · exact hsmul _ _
      | succ j' =>
        rw [arnoldiMGSSeq_succ, arnoldiMGSSeq_succ]; dsimp only
        have hf : Φ (f₁ (arnoldiMGSSeq 𝕜 f₁ r₀ j')) = f₂ (arnoldiMGSSeq 𝕜 f₂ (Φ r₀) j') := by
          rw [← ih j' (Nat.lt_succ_self j'), hinter]
        have hw := map_mgsSweep_raw 𝕜 Φ hsub hsmul hinner hf (j' + 1) fun r hr ↦ ih r hr
        rw [← hw, hnorm]
        split_ifs
        · exact hzero
        · exact hsmul _ _
  refine ⟨hseq, fun i j ↦ ?_⟩
  have hf : Φ (f₁ (arnoldiMGSSeq 𝕜 f₁ r₀ j)) = f₂ (arnoldiMGSSeq 𝕜 f₂ (Φ r₀) j) := by
    rw [← hseq j, hinter]
  rw [arnoldiMGSHess_def, arnoldiMGSHess_def]
  split_ifs with hij hi1
  · exact map_mgsCoeff_raw 𝕜 Φ hsub hsmul hinner hf (Nat.lt_succ_of_le hij) fun r _ ↦ hseq r
  · rw [← map_mgsSweep_raw 𝕜 Φ hsub hsmul hinner hf (j + 1) fun r _ ↦ hseq r, hnorm]
  · rfl

/-- **Isometry invariance of MGS Arnoldi**: any linear isometry `Φ : E →ₗᵢ[𝕜] F` intertwining
`f₁ : E → E` and `f₂ : F → F` (`∀ x, Φ (f₁ x) = f₂ (Φ x)`) carries `arnoldiMGSSeq 𝕜 f₁ r₀` to
`arnoldiMGSSeq 𝕜 f₂ (Φ r₀)` and preserves all Hessenberg entries `arnoldiMGSHess`. -/
theorem map_arnoldiMGSSeq_and_hess {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (Φ : E →ₗᵢ[𝕜] F) {f₁ : E → E} {f₂ : F → F} (hinter : ∀ x : E, Φ (f₁ x) = f₂ (Φ x))
    (r₀ : E) :
    (∀ j : ℕ, Φ (arnoldiMGSSeq 𝕜 f₁ r₀ j) = arnoldiMGSSeq 𝕜 f₂ (Φ r₀) j) ∧
      (∀ i j : ℕ, arnoldiMGSHess 𝕜 f₁ r₀ i j = arnoldiMGSHess 𝕜 f₂ (Φ r₀) i j) :=
  map_arnoldiMGSSeq_and_hess_raw 𝕜 Φ (map_zero Φ) Φ.map_sub Φ.map_smul Φ.inner_map_map
    Φ.norm_map hinter r₀

end MGSOrthogonal

end ModifiedGramSchmidtCont

section MatrixMGS

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [Fintype J]

private lemma frobenius_smul_eq (c : 𝕜) (A : Matrix I J 𝕜) :
    @HSMul.hSMul 𝕜 (Matrix I J 𝕜) (Matrix I J 𝕜)
      (@instHSMul 𝕜 (Matrix I J 𝕜)
        (InnerProductSpace.toNormedSpace (𝕜 := 𝕜) (E := Matrix I J 𝕜)).toSMul) c A = c • A := by
  refine ext_inner_right 𝕜 fun B ↦ ?_
  rw [frobenius_inner_smul_left]

/-- The unnormalized Global MGS orthogonal residual increment at step `j`:
`globalMGSStep L R₀ j = mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 L R₀) (L (arnoldiMGSSeq 𝕜 L R₀ j)) (j + 1)`.
-/
noncomputable def globalMGSStep (L : Module.End 𝕜 (Matrix I J 𝕜)) (R₀ : Matrix I J 𝕜)
    (j : ℕ) : Matrix I J 𝕜 :=
  mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 L R₀) (L (arnoldiMGSSeq 𝕜 L R₀ j)) (j + 1)

/-- Definitional expansion of `Matrix.globalMGSStep`. -/
theorem globalMGSStep_def (L : Module.End 𝕜 (Matrix I J 𝕜)) (R₀ : Matrix I J 𝕜) (j : ℕ) :
    globalMGSStep L R₀ j =
      mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 L R₀) (L (arnoldiMGSSeq 𝕜 L R₀ j)) (j + 1) := by rfl

private lemma map_arnoldiMGS_vecEquiv [DecidableEq I] [DecidableEq J]
    (L : Module.End 𝕜 (Matrix I J 𝕜)) (R₀ : Matrix I J 𝕜) :
    (∀ j : ℕ, vecEuclideanEquiv 𝕜 I J (arnoldiMGSSeq 𝕜 L R₀ j) =
      arnoldiMGSSeq 𝕜 (kroneckerRep L).toEuclideanLin (vecEuclideanEquiv 𝕜 I J R₀) j) ∧
      (∀ i j : ℕ, arnoldiMGSHess 𝕜 L R₀ i j = arnoldiMGSHess 𝕜
        (kroneckerRep L).toEuclideanLin (vecEuclideanEquiv 𝕜 I J R₀) i j) :=
  map_arnoldiMGSSeq_and_hess_raw 𝕜 (vecEuclideanEquiv 𝕜 I J)
    (map_zero _) (vecEuclideanEquiv 𝕜 I J).map_sub
    (fun c A ↦ by rw [frobenius_smul_eq, (vecEuclideanEquiv 𝕜 I J).map_smul])
    inner_vecEuclideanEquiv norm_vecEuclideanEquiv (vecEuclideanEquiv_apply L) R₀

/-- **Equivalence of Global MGS and vectorized Euclidean MGS** (`v_i = vec(V_i)`):
`vecEuclideanEquiv 𝕜 I J (arnoldiMGSSeq 𝕜 L R₀ j)` equals the MGS Arnoldi iterate of
`(kroneckerRep L).toEuclideanLin` starting from `vecEuclideanEquiv 𝕜 I J R₀`. -/
theorem vecEuclideanEquiv_arnoldiMGSSeq [DecidableEq I] [DecidableEq J]
    (L : Module.End 𝕜 (Matrix I J 𝕜)) (R₀ : Matrix I J 𝕜) (j : ℕ) :
    vecEuclideanEquiv 𝕜 I J (arnoldiMGSSeq 𝕜 L R₀ j) =
      arnoldiMGSSeq 𝕜 (kroneckerRep L).toEuclideanLin (vecEuclideanEquiv 𝕜 I J R₀) j :=
  (map_arnoldiMGS_vecEquiv L R₀).1 j

/-- **Equality of Global MGS and vectorized MGS Hessenberg entries**:
`arnoldiMGSHess 𝕜 (kroneckerRep L).toEuclideanLin (vecEuclideanEquiv 𝕜 I J R₀) i j`
equals `arnoldiMGSHess 𝕜 L R₀ i j`. -/
theorem arnoldiMGSHess_kroneckerRep [DecidableEq I] [DecidableEq J]
    (L : Module.End 𝕜 (Matrix I J 𝕜)) (R₀ : Matrix I J 𝕜) (i j : ℕ) :
    arnoldiMGSHess 𝕜 (kroneckerRep L).toEuclideanLin (vecEuclideanEquiv 𝕜 I J R₀) i j =
      arnoldiMGSHess 𝕜 L R₀ i j :=
  ((map_arnoldiMGS_vecEquiv L R₀).2 i j).symm

private lemma mem_krylovSubspace_kroneckerRep_iff [DecidableEq I] [DecidableEq J]
    (L : Module.End 𝕜 (Matrix I J 𝕜)) (R₀ Y : Matrix I J 𝕜) (m : ℕ) :
    vecEuclideanEquiv 𝕜 I J Y ∈
        Module.End.krylovSubspace ((kroneckerRep L).toEuclideanLin :
          Module.End 𝕜 (EuclideanSpace 𝕜 (J × I))) (vecEuclideanEquiv 𝕜 I J R₀) m ↔
      Y ∈ L.krylovSubspace R₀ m := by
  let Φ := vecEuclideanEquiv 𝕜 I J
  let K_f : Module.End 𝕜 (EuclideanSpace 𝕜 (J × I)) := (kroneckerRep L).toEuclideanLin
  have hpow : ∀ r : ℕ, (K_f ^ r) (Φ R₀) = Φ ((L ^ r) R₀) := by
    intro r; induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
      exact (vecEuclideanEquiv_apply L ((L ^ r) R₀)).symm
  have hmap : (L.krylovSubspace R₀ m).map Φ.toLinearMap = K_f.krylovSubspace (Φ R₀) m := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, Module.End.krylovSubspace_def]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_Iio, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, hpow r⟩
    · rintro ⟨r, hr, rfl⟩; exact ⟨(L ^ r) R₀, ⟨r, hr, rfl⟩, (hpow r).symm⟩
  rw [← hmap, show Φ.toLinearMap = (Φ.toLinearEquiv : Matrix I J 𝕜 →ₗ[𝕜] _) from rfl,
    Submodule.mem_map_equiv]
  simp [Φ]

private lemma vecEuclideanEquiv_mgsSweep_eq [DecidableEq I] [DecidableEq J]
    {L : Module.End 𝕜 (Matrix I J 𝕜)} {R₀ : Matrix I J 𝕜} {ℓ : ℕ}
    (hne : ∀ i < ℓ, arnoldiMGSSeq 𝕜 L R₀ i ≠ 0) {j : ℕ} (hj : j < ℓ) :
    let Φ := vecEuclideanEquiv 𝕜 I J
    let K_f : Module.End 𝕜 (EuclideanSpace 𝕜 (J × I)) := (kroneckerRep L).toEuclideanLin
    (∀ i < ℓ, arnoldiMGSSeq 𝕜 K_f (Φ R₀) i ≠ 0) ∧
      Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 K_f (Φ R₀) '' Set.Iio (j + 1)) =
        K_f.krylovSubspace (Φ R₀) (j + 1) ∧
      Φ (globalMGSStep L R₀ j) =
        mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 K_f (Φ R₀)) (Φ (L (arnoldiMGSSeq 𝕜 L R₀ j))) (j + 1) := by
  intro Φ K_f
  have hne_vec : ∀ i < ℓ, arnoldiMGSSeq 𝕜 K_f (Φ R₀) i ≠ 0 := fun i hi ↦ by
    rw [← vecEuclideanEquiv_arnoldiMGSSeq L R₀ i]
    exact mt (fun hz ↦ Φ.injective (hz.trans (map_zero Φ).symm)) (hne i hi)
  have hspan := (arnoldiMGSSeq_orthonormal_and_span 𝕜 K_f (Φ R₀) ℓ hne_vec).2.2 (j + 1) hj
  have hw := map_mgsSweep_raw 𝕜 Φ Φ.map_sub
    (fun c A ↦ by rw [frobenius_smul_eq, Φ.map_smul]) inner_vecEuclideanEquiv
    (w₁ := L (arnoldiMGSSeq 𝕜 L R₀ j)) (w₂ := Φ (L (arnoldiMGSSeq 𝕜 L R₀ j))) rfl (j + 1)
    fun i _ ↦ vecEuclideanEquiv_arnoldiMGSSeq L R₀ i
  exact ⟨hne_vec, hspan, hw⟩

/-- Residual difference `L (V j) - globalMGSStep L R₀ j` belongs to `L.krylovSubspace R₀ (j + 1)`
whenever the first `ℓ` basis iterates are nonzero (`j < ℓ`). -/
theorem sub_globalMGSStep_mem_krylovSubspace {L : Module.End 𝕜 (Matrix I J 𝕜)}
    {R₀ : Matrix I J 𝕜} {ℓ : ℕ} (hne : ∀ i < ℓ, arnoldiMGSSeq 𝕜 L R₀ i ≠ 0)
    {j : ℕ} (hj : j < ℓ) :
    L (arnoldiMGSSeq 𝕜 L R₀ j) - globalMGSStep L R₀ j ∈ L.krylovSubspace R₀ (j + 1) := by
  classical
  obtain ⟨_, hspan, hw⟩ := vecEuclideanEquiv_mgsSweep_eq hne hj
  have hmem : vecEuclideanEquiv 𝕜 I J (L (arnoldiMGSSeq 𝕜 L R₀ j) - globalMGSStep L R₀ j) ∈
      Module.End.krylovSubspace ((kroneckerRep L).toEuclideanLin :
        Module.End 𝕜 (EuclideanSpace 𝕜 (J × I))) (vecEuclideanEquiv 𝕜 I J R₀) (j + 1) := by
    rw [(vecEuclideanEquiv 𝕜 I J).map_sub, hw, ← hspan]
    exact sub_mgsSweep_mem_span 𝕜 _ _ (j + 1)
  exact (mem_krylovSubspace_kroneckerRep_iff L R₀ _ (j + 1)).mp hmem

/-- Orthogonality of `Matrix.globalMGSStep L R₀ j` against `L.krylovSubspace R₀ (j + 1)` when
the first `ℓ` basis iterates are nonzero (`j < ℓ`). -/
theorem globalMGSStep_inner_eq_zero_of_mem_krylovSubspace {L : Module.End 𝕜 (Matrix I J 𝕜)}
    {R₀ : Matrix I J 𝕜} {ℓ : ℕ} (hne : ∀ i < ℓ, arnoldiMGSSeq 𝕜 L R₀ i ≠ 0)
    {j : ℕ} (hj : j < ℓ) {Y : Matrix I J 𝕜} (hY : Y ∈ L.krylovSubspace R₀ (j + 1)) :
    ⟪Y, globalMGSStep L R₀ j⟫_𝕜 = 0 := by
  classical
  obtain ⟨hne_vec, hspan, hw⟩ := vecEuclideanEquiv_mgsSweep_eq hne hj
  have hY_span : vecEuclideanEquiv 𝕜 I J Y ∈
      Submodule.span 𝕜 (arnoldiMGSSeq 𝕜 ((kroneckerRep L).toEuclideanLin :
        Module.End 𝕜 (EuclideanSpace 𝕜 (J × I)))
          (vecEuclideanEquiv 𝕜 I J R₀) '' Set.Iio (j + 1)) := by
    rw [hspan]; exact (mem_krylovSubspace_kroneckerRep_iff L R₀ Y (j + 1)).mpr hY
  rw [← inner_conj_symm, ← inner_vecEuclideanEquiv, hw,
    mgsSweep_inner_eq_zero_of_mem_span 𝕜 hne_vec _ hj hY_span, map_zero]

/-- Variational projection form of `Matrix.globalMGSStep` under `Matrix.vecEuclideanEquiv`:
when the first `ℓ` basis iterates are nonzero, `vecEuclideanEquiv 𝕜 I J (globalMGSStep L R₀ j)`
equals `v - ((kroneckerRep L).toEuclideanLin.krylovSubspace (vec R₀) (j + 1)).starProjection v`
for `v = vecEuclideanEquiv 𝕜 I J (L (arnoldiMGSSeq 𝕜 L R₀ j))`. -/
theorem vecEuclideanEquiv_globalMGSStep_eq_sub_starProjection [DecidableEq I] [DecidableEq J]
    {L : Module.End 𝕜 (Matrix I J 𝕜)} {R₀ : Matrix I J 𝕜} {ℓ : ℕ}
    (hne : ∀ i < ℓ, arnoldiMGSSeq 𝕜 L R₀ i ≠ 0) {j : ℕ} (hj : j < ℓ) :
    let Φ := vecEuclideanEquiv 𝕜 I J
    let K_f : Module.End 𝕜 (EuclideanSpace 𝕜 (J × I)) := (kroneckerRep L).toEuclideanLin
    Φ (globalMGSStep L R₀ j) =
      Φ (L (arnoldiMGSSeq 𝕜 L R₀ j)) -
        (Module.End.krylovSubspace K_f (Φ R₀) (j + 1)).starProjection
          (Φ (L (arnoldiMGSSeq 𝕜 L R₀ j))) := by
  intro Φ K_f
  obtain ⟨hne_vec, hspan, hw⟩ := vecEuclideanEquiv_mgsSweep_eq hne hj
  have hmgs := mgsSweep_eq_sub_starProjection 𝕜 hne_vec (Φ (L (arnoldiMGSSeq 𝕜 L R₀ j))) hj
  change mgsSweep 𝕜 (arnoldiMGSSeq 𝕜 K_f (Φ R₀)) (Φ (L (arnoldiMGSSeq 𝕜 L R₀ j))) (j + 1) = _
    at hmgs
  dsimp only [K_f] at hspan hmgs
  rw [hw, hmgs, hspan]

/-- Characterization of non-breakdown up to step `k` in terms of `R₀ ≠ 0` and nonzero MGS
increments `globalMGSStep L R₀ j ≠ 0` (`j + 1 < k`). -/
theorem arnoldiMGSSeq_lt_ne_zero_iff (L : Module.End 𝕜 (Matrix I J 𝕜)) (R₀ : Matrix I J 𝕜)
    (k : ℕ) :
    (∀ i < k, arnoldiMGSSeq 𝕜 L R₀ i ≠ 0) ↔
      (0 < k → R₀ ≠ 0 ∧ ∀ j, j + 1 < k → globalMGSStep L R₀ j ≠ 0) := by
  have hnorm_smul : ∀ {A : Matrix I J 𝕜} (hA : A ≠ 0),
      @HSMul.hSMul 𝕜 (Matrix I J 𝕜) (Matrix I J 𝕜)
        (@instHSMul 𝕜 (Matrix I J 𝕜)
          (InnerProductSpace.toNormedSpace (𝕜 := 𝕜) (E := Matrix I J 𝕜)).toSMul)
        (‖A‖ : 𝕜)⁻¹ A ≠ 0 := fun {A} hA hz ↦
    let hinv : (‖A‖ : 𝕜)⁻¹ ≠ 0 := inv_ne_zero (RCLike.ofReal_ne_zero.mpr (mt norm_eq_zero.mp hA))
    hA ((smul_eq_zero_iff_right hinv).mp ((frobenius_smul_eq _ _).symm.trans hz))
  constructor
  · intro h hk
    refine ⟨fun hr0 ↦ h 0 hk (by simp [arnoldiMGSSeq_zero, hr0]), fun j hj hw ↦ ?_⟩
    apply h (j + 1) hj; rw [arnoldiMGSSeq_succ]
    change (if ‖globalMGSStep L R₀ j‖ = 0 then (0 : Matrix I J 𝕜) else _) = 0
    simp only [hw, norm_zero, ↓reduceIte]
  · intro h i hi
    obtain ⟨hr0, hstep⟩ := h (Nat.zero_lt_of_lt hi)
    cases i with
    | zero =>
      rw [arnoldiMGSSeq_zero]; simp only [mt norm_eq_zero.mp hr0, ↓reduceIte]
      exact hnorm_smul hr0
    | succ j =>
      rw [arnoldiMGSSeq_succ]
      change (if ‖globalMGSStep L R₀ j‖ = 0 then (0 : Matrix I J 𝕜) else _) ≠ 0
      simp only [mt norm_eq_zero.mp (hstep j hi), ↓reduceIte]
      exact hnorm_smul (hstep j hi)

/-- Constructive MGS produces a Frobenius-orthonormal matrix family whenever the first `k` basis
iterates are nonzero. -/
theorem isFrobeniusOrthonormal_arnoldiMGSSeq {L : Module.End 𝕜 (Matrix I J 𝕜)}
    {R₀ : Matrix I J 𝕜} {k : ℕ} (hne : ∀ i < k, arnoldiMGSSeq 𝕜 L R₀ i ≠ 0) :
    IsFrobeniusOrthonormal (fun i : Fin k ↦ arnoldiMGSSeq 𝕜 L R₀ i) := by
  have horth := (arnoldiMGSSeq_orthonormal 𝕜 (L : Matrix I J 𝕜 → Matrix I J 𝕜) R₀ k hne).1
  intro i j; rw [horth i.val j.val i.isLt j.isLt]; simp [Fin.ext_iff]

private lemma sum_fin_arnoldiMGSHess_eq_range {L : Module.End 𝕜 (Matrix I J 𝕜)}
    {R₀ : Matrix I J 𝕜} {m : ℕ} (j : ℕ) (hjm : j + 1 ≤ m) :
    ∑ r : Fin m, arnoldiMGSHess 𝕜 L R₀ r.val j • arnoldiMGSSeq 𝕜 L R₀ r.val =
      if j + 1 < m then
        (∑ r ∈ Finset.range (j + 1), arnoldiMGSHess 𝕜 L R₀ r j • arnoldiMGSSeq 𝕜 L R₀ r) +
          arnoldiMGSHess 𝕜 L R₀ (j + 1) j • arnoldiMGSSeq 𝕜 L R₀ (j + 1)
      else ∑ r ∈ Finset.range (j + 1), arnoldiMGSHess 𝕜 L R₀ r j • arnoldiMGSSeq 𝕜 L R₀ r := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ arnoldiMGSHess 𝕜 L R₀ r j • arnoldiMGSSeq 𝕜 L R₀ r) m]
  split_ifs with hlt
  · rw [← Finset.sum_range_succ _ (j + 1)]
    refine (Finset.sum_subset (Finset.range_mono hlt) fun r hr1 hr2 ↦ ?_).symm
    simp only [Finset.mem_range, not_lt] at hr1 hr2
    simp [arnoldiMGSHess_def, show ¬ r ≤ j by omega, show r ≠ j + 1 by omega]
  · rw [show m = j + 1 by omega]

/-- Constructive MGS produces a square `k`-step `Matrix.IsGlobalArnoldiDecomp` whenever the first
`k` basis iterates are nonzero (allowing happy breakdown `V_next = 0`, `h_sub = 0` at step `k`). -/
theorem isGlobalArnoldiDecomp_arnoldiMGSSeq {L : Module.End 𝕜 (Matrix I J 𝕜)}
    {R₀ : Matrix I J 𝕜} {k : ℕ} (hne : ∀ i < k, arnoldiMGSSeq 𝕜 L R₀ i ≠ 0) :
    IsGlobalArnoldiDecomp L (fun i : Fin k ↦ arnoldiMGSSeq 𝕜 L R₀ i)
      (Matrix.of fun i j : Fin k ↦ arnoldiMGSHess 𝕜 L R₀ i j)
      (if 0 < k then arnoldiMGSHess 𝕜 L R₀ k (k - 1) else 0)
      (arnoldiMGSSeq 𝕜 L R₀ k) := by
  have horth_prev := (arnoldiMGSSeq_orthonormal 𝕜 (L : Matrix I J 𝕜 → Matrix I J 𝕜) R₀ k hne).1
  have hnorm_prev : ∀ i < k, ‖arnoldiMGSSeq 𝕜 L R₀ i‖ = 1 :=
    fun i hi ↦ norm_arnoldiMGSSeq_eq_one (hne i hi)
  have hstrict_prev : ∀ i j, i < j → j < k →
      ⟪arnoldiMGSSeq 𝕜 L R₀ i, arnoldiMGSSeq 𝕜 L R₀ j⟫_𝕜 = 0 := fun i j hij hj ↦ by
    rw [horth_prev i j (hij.trans hj) hj]; simp [hij.ne]
  refine ⟨isFrobeniusOrthonormal_arnoldiMGSSeq hne, fun i ↦ ?_,
    norm_arnoldiMGSSeq_eq_zero_or_one 𝕜 L R₀ k, ?_, fun j ↦ ?_⟩
  · cases k with
    | zero => exact Fin.elim0 i
    | succ k' =>
      rw [arnoldiMGSSeq_succ]; dsimp only
      split_ifs
      · exact inner_zero_right _
      · rw [frobenius_smul_eq, frobenius_inner_smul_right,
          inner_mgsSweep_eq_zero_of_lt 𝕜 hnorm_prev hstrict_prev _ (k' + 1) le_rfl i.val i.isLt,
          mul_zero]
  · rw [isUpperHessenberg_fin_iff]; intro i j hij
    rw [Matrix.of_apply, arnoldiMGSHess_def]
    simp only [show ¬ (i : ℕ) ≤ (j : ℕ) by omega,
      show (i : ℕ) ≠ (j : ℕ) + 1 by omega, ↓reduceIte]
  · have hcol := apply_arnoldiMGSSeq_eq_sum 𝕜 (L : Matrix I J 𝕜 → Matrix I J 𝕜) R₀ j.val
    simp_rw [frobenius_smul_eq] at hcol
    rw [hcol]; simp only [Matrix.of_apply]
    rw [sum_fin_arnoldiMGSHess_eq_range j.val j.isLt]
    rcases Nat.lt_or_eq_of_le (show (j : ℕ) + 1 ≤ k from j.isLt) with hlt | heq
    · simp only [hlt, hlt.ne, ↓reduceIte, add_zero]
    · simp only [heq, show 0 < k by omega, show k - 1 = j.val by omega, lt_irrefl, ↓reduceIte]

/-- Constructive MGS produces a rectangular `k`-step `Matrix.IsGlobalRectArnoldi` whenever the
first `k + 1` basis iterates are nonzero. -/
theorem isGlobalRectArnoldi_arnoldiMGSSeq {L : Module.End 𝕜 (Matrix I J 𝕜)}
    {R₀ : Matrix I J 𝕜} {k : ℕ} (hne : ∀ i < k + 1, arnoldiMGSSeq 𝕜 L R₀ i ≠ 0) :
    IsGlobalRectArnoldi L (fun i : Fin (k + 1) ↦ arnoldiMGSSeq 𝕜 L R₀ i)
      (Matrix.of fun i j ↦ arnoldiMGSHess 𝕜 L R₀ i j) := by
  refine ⟨isFrobeniusOrthonormal_arnoldiMGSSeq hne, ?_, fun j ↦ ?_⟩
  · rw [isRectUpperHessenberg_iff]; intro i j hij
    rw [Matrix.of_apply, arnoldiMGSHess_def]
    simp only [show ¬ (i : ℕ) ≤ (j : ℕ) by omega,
      show (i : ℕ) ≠ (j : ℕ) + 1 by omega, ↓reduceIte]
  · have hcol := apply_arnoldiMGSSeq_eq_sum 𝕜 (L : Matrix I J 𝕜 → Matrix I J 𝕜) R₀ j.val
    simp_rw [frobenius_smul_eq] at hcol
    dsimp only; rw [Fin.val_castSucc, hcol]; simp only [Matrix.of_apply]
    rw [sum_fin_arnoldiMGSHess_eq_range j.val (Nat.le_succ_of_le j.isLt)]
    simp only [Nat.succ_lt_succ j.isLt, ↓reduceIte]

end MatrixMGS

end Matrix
