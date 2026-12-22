module

public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Smallest Nonzero Singular Value and Orthogonal Least-Squares Decomposition

This module develops two foundational finite-dimensional and Hilbert-space operator tools built
directly on `TauCeti`'s singular-value and Moore--Penrose infrastructure:

1. **Smallest nonzero singular value (`ContinuousLinearMap.smallestNonzeroSingularValue`)**: for a
   continuous linear operator `A : E →L[𝕜] F` between finite-dimensional inner product spaces over
   `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), defined via `A.toLinearMap.singularValues` as `0` when
   `Module.finrank 𝕜 (LinearMap.range A.toLinearMap) = 0` and as
   `A.toLinearMap.singularValues (r - 1)` when `r` is the positive rank of `A`. We establish
   nonnegativity, exact positivity/vanishing criteria, the operator-norm upper bound, homogeneity,
   adjoint and unitary/orthogonal invariance, coercivity on `(LinearMap.ker A.toLinearMap)ᗮ` and on
   kernel-orthogonal residuals `x - (LinearMap.ker A.toLinearMap).starProjection x`, attainment on
   the unit sphere of `(LinearMap.ker A.toLinearMap)ᗮ`, and the variational `sInf` formula.
2. **Orthogonal least-squares decomposition (`ContinuousLinearMap.IsLeastSquaresSol`)**: for any
   continuous linear operator `A : E →L[𝕜] F` between inner product spaces and target `y : F`,
   we characterize least-squares minimizers via residual orthogonality, the normal equations
   `A.adjoint (A xStar - y) = 0`, and orthogonal range projection
   `A xStar = (LinearMap.range A.toLinearMap).starProjection y`; prove the Pythagorean residual
   splitting `‖A x - y‖ ^ 2 = ‖A (x - xStar)‖ ^ 2 + ‖A xStar - y‖ ^ 2` and induced objective-order
   equivalence; and prove that in finite dimension `A.toLinearMap.moorePenroseInverse y` is the
   unique minimum-norm least-squares solution.
3. **Nontrivial `EuclideanSpace ℝ (Fin 2)` witness**: an explicit rank-one diagonal operator
   `(x, y) ↦ (2 * x, 0)` on `EuclideanSpace ℝ (Fin 2)` with `smallestNonzeroSingularValue = 2`,
   attainment on `(ker A)ᗮ`, a minimum-norm least-squares solution agreeing with
   `moorePenroseInverse`, explicit Pythagorean residual splitting, and a non-solution negative
   witness.

## Main declarations

* `ContinuousLinearMap.smallestNonzeroSingularValue`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_def`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_nonneg`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_zero`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_eq_zero_iff`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_le_opNorm`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_smul`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_adjoint`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_linearIsometryEquiv_comp`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_comp_linearIsometryEquiv`.
* `ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_sub_kerProj_le`,
  `ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq`,
  `ContinuousLinearMap.smallestNonzeroSingularValue_eq_sInf`.
* `ContinuousLinearMap.IsLeastSquaresSol`, `ContinuousLinearMap.isLeastSquaresSol_iff`,
  `ContinuousLinearMap.isLeastSquaresSol_iff_sq`,
  `ContinuousLinearMap.isLeastSquaresSol_iff_inner_apply_eq_zero`,
  `ContinuousLinearMap.isLeastSquaresSol_iff_normal_eq`,
  `ContinuousLinearMap.isLeastSquaresSol_iff_apply_eq_starProjection`,
  `ContinuousLinearMap.norm_apply_sub_sq_eq_add_of_isLeastSquaresSol`,
  `ContinuousLinearMap.norm_apply_sub_le_iff_of_isLeastSquaresSol`,
  `ContinuousLinearMap.apply_eq_of_isLeastSquaresSol`.
* `ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse`,
  `ContinuousLinearMap.moorePenroseInverse_mem_ker_orthogonal`,
  `ContinuousLinearMap.norm_sq_eq_norm_moorePenroseInverse_sq_add_of_isLeastSquaresSol`,
  `ContinuousLinearMap.norm_moorePenroseInverse_le_of_isLeastSquaresSol`,
  `ContinuousLinearMap.eq_moorePenroseInverse_of_isLeastSquaresSol_of_norm_le`,
  `ContinuousLinearMap.eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal`,
  `ContinuousLinearMap.existsUnique_minNorm_isLeastSquaresSol`.
* `ContinuousLinearMap.exists_smallestNonzeroSingularValue_leastSquares_finTwo_witness`.
-/

@[expose] public section

open Module InnerProductSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### Smallest nonzero singular value -/

section SmallestSingularValue

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem finrank_range_toLinearMap_eq_zero_iff (A : E →L[𝕜] F) :
    Module.finrank 𝕜 (LinearMap.range A.toLinearMap) = 0 ↔ A = 0 := by
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  exact ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h x, fun h ↦ by simp [h]⟩

variable [FiniteDimensional 𝕜 F]

/-- The **smallest nonzero singular value** of a continuous linear map `A : E →L[𝕜] F` between
finite-dimensional inner product spaces over `𝕜 ∈ {ℝ, ℂ}`. When `A = 0` (rank `0`), it is defined
to be `0`; otherwise, with `r = Module.finrank 𝕜 (LinearMap.range A.toLinearMap) > 0`, it is
`A.toLinearMap.singularValues (r - 1)`. -/
noncomputable def smallestNonzeroSingularValue (A : E →L[𝕜] F) : ℝ :=
  if Module.finrank 𝕜 (LinearMap.range A.toLinearMap) = 0 then 0
  else A.toLinearMap.singularValues (Module.finrank 𝕜 (LinearMap.range A.toLinearMap) - 1)

/-- Unfolding identity for `smallestNonzeroSingularValue`. -/
theorem smallestNonzeroSingularValue_def (A : E →L[𝕜] F) :
    A.smallestNonzeroSingularValue =
      if Module.finrank 𝕜 (LinearMap.range A.toLinearMap) = 0 then 0
      else A.toLinearMap.singularValues (Module.finrank 𝕜 (LinearMap.range A.toLinearMap) - 1) :=
  rfl

/-- The smallest nonzero singular value is always nonnegative. -/
theorem smallestNonzeroSingularValue_nonneg (A : E →L[𝕜] F) :
    0 ≤ A.smallestNonzeroSingularValue := by
  rw [smallestNonzeroSingularValue_def]
  split_ifs
  · exact le_rfl
  · exact A.toLinearMap.singularValues_nonneg _

/-- The smallest nonzero singular value of the zero operator is `0`. -/
@[simp]
theorem smallestNonzeroSingularValue_zero :
    (0 : E →L[𝕜] F).smallestNonzeroSingularValue = 0 := by
  rw [smallestNonzeroSingularValue_def]
  exact ite_eq_left ((finrank_range_toLinearMap_eq_zero_iff 0).mpr rfl)

/-- The smallest nonzero singular value is strictly positive if and only if the operator is
nonzero. -/
theorem smallestNonzeroSingularValue_pos_iff (A : E →L[𝕜] F) :
    0 < A.smallestNonzeroSingularValue ↔ A ≠ 0 := by
  rw [smallestNonzeroSingularValue_def, ne_eq, ← finrank_range_toLinearMap_eq_zero_iff]
  split_ifs with hr
  · simp [hr]
  · rw [LinearMap.singularValues_pos_iff_lt_finrank_range]
    constructor
    · intro _; exact hr
    · intro _; omega

/-- The smallest nonzero singular value vanishes if and only if the operator is zero. -/
@[simp]
theorem smallestNonzeroSingularValue_eq_zero_iff (A : E →L[𝕜] F) :
    A.smallestNonzeroSingularValue = 0 ↔ A = 0 := by
  constructor
  · intro h
    by_contra hA
    exact (lt_irrefl 0) (h ▸ (smallestNonzeroSingularValue_pos_iff A).mpr hA)
  · rintro rfl
    exact smallestNonzeroSingularValue_zero

/-- The smallest nonzero singular value is bounded above by the operator norm. -/
theorem smallestNonzeroSingularValue_le_opNorm (A : E →L[𝕜] F) :
    A.smallestNonzeroSingularValue ≤ ‖A‖ := by
  rw [smallestNonzeroSingularValue_def]
  split_ifs
  · exact norm_nonneg A
  · exact A.toLinearMap.singularValues_le_of_norm_apply_le (norm_nonneg A) (fun x ↦ A.le_opNorm x) _

/-- Scaling an operator by `c : 𝕜` scales its smallest nonzero singular value by `‖c‖`. -/
@[simp]
theorem smallestNonzeroSingularValue_smul (c : 𝕜) (A : E →L[𝕜] F) :
    (c • A).smallestNonzeroSingularValue = ‖c‖ * A.smallestNonzeroSingularValue := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hrange : LinearMap.range (c • A).toLinearMap = LinearMap.range A.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, FunLike.coe_smul, Pi.smul_apply, coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c • x, by rw [map_smul]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨c⁻¹ • x, by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  rw [smallestNonzeroSingularValue_def, smallestNonzeroSingularValue_def, hrange]
  split_ifs with hr
  · simp
  · change (c • A.toLinearMap).singularValues _ = _
    rw [LinearMap.singularValues_smul, smul_apply, smul_eq_mul]

/-- The adjoint of a finite-dimensional operator has the same smallest nonzero singular value. -/
@[simp]
theorem smallestNonzeroSingularValue_adjoint [CompleteSpace E] [CompleteSpace F] (A : E →L[𝕜] F) :
    A.adjoint.smallestNonzeroSingularValue = A.smallestNonzeroSingularValue := by
  have hadj : A.adjoint.toLinearMap = LinearMap.adjoint A.toLinearMap := by
    ext x
    refine ext_inner_right 𝕜 fun y ↦ ?_
    simpa [LinearMap.adjoint_inner_left] using (ContinuousLinearMap.adjoint_inner_left A y x)
  rw [smallestNonzeroSingularValue_def, smallestNonzeroSingularValue_def, hadj,
    LinearMap.finrank_range_adjoint, LinearMap.singularValues_adjoint]

private theorem ker_eq_spanIndices_rightSingularBasis (A : E →L[𝕜] F) :
    LinearMap.ker A.toLinearMap =
      A.toLinearMap.rightSingularBasis.spanIndices
        {i | Module.finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ (i : ℕ)} := by
  set T := A.toLinearMap
  set v := T.rightSingularBasis
  set r := Module.finrank 𝕜 (LinearMap.range T)
  ext x
  rw [LinearMap.mem_ker, v.mem_spanIndices_iff]
  constructor
  · intro hx i hi
    have hlt : (i : ℕ) < r := not_le.mp hi
    have hσ : T.singularValues i ≠ 0 :=
      (T.singularValues_pos_iff_lt_finrank_range.mpr hlt).ne'
    have hinner := T.inner_apply_rightSingularBasis i x
    rw [hx, inner_zero_right] at hinner
    have hsq : ((T.singularValues i ^ 2 : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 hσ
    rw [v.repr_apply_apply]
    exact (mul_eq_zero.mp hinner.symm).resolve_left hsq
  · intro h
    rw [← v.sum_repr x, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul]
    by_cases hi : r ≤ (i : ℕ)
    · have hzero : T (v i) = 0 :=
        T.apply_rightSingularBasis_eq_zero_iff.mpr
          (T.singularValues_eq_zero_iff_le_finrank_range.mpr hi)
      rw [hzero, smul_zero]
    · rw [h i hi, zero_smul]

private theorem orthogonal_ker_eq_spanIndices_rightSingularBasis (A : E →L[𝕜] F) :
    (LinearMap.ker A.toLinearMap)ᗮ =
      A.toLinearMap.rightSingularBasis.spanIndices
        {i | (i : ℕ) < Module.finrank 𝕜 (LinearMap.range A.toLinearMap)} := by
  rw [ker_eq_spanIndices_rightSingularBasis, OrthonormalBasis.orthogonal_spanIndices]
  congr 1
  ext i
  simp

/-- Coercivity on the orthogonal complement of the kernel: every vector
`x ∈ (LinearMap.ker A.toLinearMap)ᗮ` satisfies `A.smallestNonzeroSingularValue * ‖x‖ ≤ ‖A x‖`. -/
theorem smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal {A : E →L[𝕜] F} {x : E}
    (hx : x ∈ (LinearMap.ker A.toLinearMap)ᗮ) :
    A.smallestNonzeroSingularValue * ‖x‖ ≤ ‖A x‖ := by
  rw [smallestNonzeroSingularValue_def]
  split_ifs with hr
  · simp
  · rw [orthogonal_ker_eq_spanIndices_rightSingularBasis] at hx
    have hset : {i : Fin (Module.finrank 𝕜 E) |
        (i : ℕ) < Module.finrank 𝕜 (LinearMap.range A.toLinearMap)} =
        {i : Fin (Module.finrank 𝕜 E) |
          (i : ℕ) ≤ Module.finrank 𝕜 (LinearMap.range A.toLinearMap) - 1} := by
      ext i
      simp only [Set.mem_ofPred_eq]
      omega
    rw [hset] at hx
    exact A.toLinearMap.singularValues_mul_norm_le_norm_apply hx

/-- Kernel-residual coercivity: for every `x : E`, the norm of `A x` controls the distance from `x`
to `LinearMap.ker A.toLinearMap` via the smallest nonzero singular value. -/
theorem smallestNonzeroSingularValue_mul_norm_sub_kerProj_le (A : E →L[𝕜] F) (x : E) :
    A.smallestNonzeroSingularValue * ‖x - (LinearMap.ker A.toLinearMap).starProjection x‖ ≤
      ‖A x‖ := by
  have hmem : x - (LinearMap.ker A.toLinearMap).starProjection x ∈
      (LinearMap.ker A.toLinearMap)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have hker : A ((LinearMap.ker A.toLinearMap).starProjection x) = 0 :=
    LinearMap.mem_ker.mp ((LinearMap.ker A.toLinearMap).starProjection_apply_mem x)
  have hA : A (x - (LinearMap.ker A.toLinearMap).starProjection x) = A x := by
    rw [map_sub, hker, sub_zero]
  simpa only [hA] using smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hmem

/-- Attainment of the smallest nonzero singular value: every nonzero operator `A : E →L[𝕜] F`
attains `‖A v‖ = A.smallestNonzeroSingularValue` at a unit vector
`v ∈ (LinearMap.ker A.toLinearMap)ᗮ`. -/
theorem exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq {A : E →L[𝕜] F} (hA : A ≠ 0) :
    ∃ v ∈ (LinearMap.ker A.toLinearMap)ᗮ, ‖v‖ = 1 ∧ ‖A v‖ = A.smallestNonzeroSingularValue := by
  set r := Module.finrank 𝕜 (LinearMap.range A.toLinearMap)
  have hr : r ≠ 0 := mt (finrank_range_toLinearMap_eq_zero_iff A).mp hA
  have hle : r ≤ Module.finrank 𝕜 E := A.toLinearMap.finrank_range_le
  let i₀ : Fin (Module.finrank 𝕜 E) := ⟨r - 1, by omega⟩
  refine ⟨A.toLinearMap.rightSingularBasis i₀, ?_, ?_, ?_⟩
  · rw [orthogonal_ker_eq_spanIndices_rightSingularBasis]
    refine A.toLinearMap.rightSingularBasis.mem_spanIndices_of_mem ?_
    change (i₀ : ℕ) < r
    simp only [i₀]
    omega
  · exact A.toLinearMap.rightSingularBasis.norm_eq_one i₀
  · rw [smallestNonzeroSingularValue_def, ite_eq_right hr]
    exact A.toLinearMap.norm_apply_rightSingularBasis i₀

/-- Variational characterization of the smallest nonzero singular value: for every nonzero
operator `A : E →L[𝕜] F`, `A.smallestNonzeroSingularValue` is the infimum of `‖A x‖` over unit
vectors `x ∈ (LinearMap.ker A.toLinearMap)ᗮ`. -/
theorem smallestNonzeroSingularValue_eq_sInf {A : E →L[𝕜] F} (hA : A ≠ 0) :
    A.smallestNonzeroSingularValue =
      sInf {‖A x‖ | (x : E) (_ : x ∈ (LinearMap.ker A.toLinearMap)ᗮ ∧ ‖x‖ = 1)} := by
  obtain ⟨v, hv_mem, hv_norm, hv_eq⟩ := exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hA
  have hmem : A.smallestNonzeroSingularValue ∈
      {‖A x‖ | (x : E) (_ : x ∈ (LinearMap.ker A.toLinearMap)ᗮ ∧ ‖x‖ = 1)} :=
    ⟨v, ⟨hv_mem, hv_norm⟩, hv_eq⟩
  have hlb : ∀ y ∈ {‖A x‖ | (x : E) (_ : x ∈ (LinearMap.ker A.toLinearMap)ᗮ ∧ ‖x‖ = 1)},
      A.smallestNonzeroSingularValue ≤ y := by
    rintro _ ⟨x, ⟨hx_mem, hx_norm⟩, rfl⟩
    simpa [hx_norm] using smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hx_mem
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

section IsometricInvariance

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- Post-composition with a linear isometric equivalence preserves the smallest nonzero singular
value. -/
@[simp]
theorem smallestNonzeroSingularValue_linearIsometryEquiv_comp (U : F ≃ₗᵢ[𝕜] G) (A : E →L[𝕜] F) :
    ((U : F →L[𝕜] G).comp A).smallestNonzeroSingularValue = A.smallestNonzeroSingularValue := by
  have hto : ((U : F →L[𝕜] G).comp A).toLinearMap = (U : F →ₗ[𝕜] G) ∘ₗ A.toLinearMap := rfl
  have hrank : Module.finrank 𝕜 (LinearMap.range ((U : F →L[𝕜] G).comp A).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range A.toLinearMap) := by
    rw [hto, LinearMap.range_comp]
    exact U.toLinearEquiv.finrank_map_eq _
  rw [smallestNonzeroSingularValue_def, smallestNonzeroSingularValue_def, hrank]
  split_ifs
  · rfl
  · rw [hto, LinearMap.singularValues_linearIsometryEquiv_comp]

/-- Pre-composition with a linear isometric equivalence preserves the smallest nonzero singular
value. -/
@[simp]
theorem smallestNonzeroSingularValue_comp_linearIsometryEquiv (A : E →L[𝕜] F) (V : G ≃ₗᵢ[𝕜] E) :
    (A.comp (V : G →L[𝕜] E)).smallestNonzeroSingularValue = A.smallestNonzeroSingularValue := by
  have hto : (A.comp (V : G →L[𝕜] E)).toLinearMap = A.toLinearMap ∘ₗ (V : G →ₗ[𝕜] E) := rfl
  have hrange : LinearMap.range (A.comp (V : G →L[𝕜] E)).toLinearMap =
      LinearMap.range A.toLinearMap := by
    rw [hto]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr V.surjective)
  rw [smallestNonzeroSingularValue_def, smallestNonzeroSingularValue_def, hrange]
  split_ifs
  · rfl
  · rw [hto, LinearMap.singularValues_comp_linearIsometryEquiv]

end IsometricInvariance

end SmallestSingularValue

/-! ### Orthogonal least-squares decomposition -/

section LeastSquares

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- `IsLeastSquaresSol A y xStar` means that `xStar : E` minimizes the residual norm `‖A x - y‖`
over all `x : E`. -/
def IsLeastSquaresSol (A : E →L[𝕜] F) (y : F) (xStar : E) : Prop :=
  ∀ x : E, ‖A xStar - y‖ ≤ ‖A x - y‖

/-- Definitional characterization of `IsLeastSquaresSol`. -/
theorem isLeastSquaresSol_iff {A : E →L[𝕜] F} {y : F} {xStar : E} :
    IsLeastSquaresSol A y xStar ↔ ∀ x : E, ‖A xStar - y‖ ≤ ‖A x - y‖ :=
  Iff.rfl

/-- Squared-norm characterization of `IsLeastSquaresSol`. -/
theorem isLeastSquaresSol_iff_sq {A : E →L[𝕜] F} {y : F} {xStar : E} :
    IsLeastSquaresSol A y xStar ↔ ∀ x : E, ‖A xStar - y‖ ^ 2 ≤ ‖A x - y‖ ^ 2 := by
  refine forall_congr' fun x ↦ ?_
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- Residual-orthogonality characterization of least-squares solutions: `xStar` minimizes
`‖A x - y‖` if and only if the residual `A xStar - y` is orthogonal to the range of `A`. -/
theorem isLeastSquaresSol_iff_inner_apply_eq_zero {A : E →L[𝕜] F} {y : F} {xStar : E} :
    IsLeastSquaresSol A y xStar ↔ ∀ u : E, ⟪A u, A xStar - y⟫_𝕜 = 0 := by
  constructor
  · intro h
    have hre : ∀ u : E, RCLike.re ⟪A u, A xStar - y⟫_𝕜 = 0 := by
      intro u
      set a : ℝ := RCLike.re ⟪A u, A xStar - y⟫_𝕜
      set d : ℝ := ‖A u‖ ^ 2 + 1
      have hd : 0 < d := by positivity
      set t : ℝ := -a / d
      have hsq := (isLeastSquaresSol_iff_sq.mp h) (xStar + (t : 𝕜) • u)
      have hdecomp : A (xStar + (t : 𝕜) • u) - y = (t : 𝕜) • A u + (A xStar - y) := by
        rw [map_add, map_smul]
        abel
      rw [hdecomp, norm_add_sq (𝕜 := 𝕜), norm_smul, RCLike.norm_ofReal,
        inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul] at hsq
      have hquad : 0 ≤ t ^ 2 * ‖A u‖ ^ 2 + 2 * t * a := by
        have hsq' : ‖A xStar - y‖ ^ 2 ≤
            t ^ 2 * ‖A u‖ ^ 2 + 2 * (t * a) + ‖A xStar - y‖ ^ 2 := by
          simpa only [mul_pow, sq_abs] using hsq
        linarith
      have hneg : t ^ 2 * ‖A u‖ ^ 2 + 2 * t * a = -(a ^ 2 * (‖A u‖ ^ 2 + 2) / d ^ 2) := by
        simp only [t, d]
        field_simp [hd.ne']
        ring
      have hpos_coeff : 0 < (‖A u‖ ^ 2 + 2) / d ^ 2 := by positivity
      have ha_sq : a ^ 2 ≤ 0 := by
        have hmul : a ^ 2 * ((‖A u‖ ^ 2 + 2) / d ^ 2) ≤ 0 := by
          rw [hneg] at hquad
          linarith [mul_div_assoc (a ^ 2) (‖A u‖ ^ 2 + 2) (d ^ 2)]
        exact nonpos_of_mul_nonpos_left hmul hpos_coeff
      exact sq_eq_zero_iff.mp (le_antisymm ha_sq (sq_nonneg a))
    intro u
    have h0 := hre (⟪A u, A xStar - y⟫_𝕜 • u)
    rw [map_smul, inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro horth
    rw [isLeastSquaresSol_iff_sq]
    intro x
    have hdecomp : A x - y = A (x - xStar) + (A xStar - y) := by
      rw [map_sub]
      abel
    rw [hdecomp, norm_add_sq (𝕜 := 𝕜), horth (x - xStar), map_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖A (x - xStar)‖]

/-- **Pythagorean residual splitting**: for any least-squares solution `xStar` of `A x ≈ y` and
any `x : E`, `‖A x - y‖ ^ 2 = ‖A (x - xStar)‖ ^ 2 + ‖A xStar - y‖ ^ 2`. -/
theorem norm_apply_sub_sq_eq_add_of_isLeastSquaresSol {A : E →L[𝕜] F} {y : F} {xStar : E}
    (h : IsLeastSquaresSol A y xStar) (x : E) :
    ‖A x - y‖ ^ 2 = ‖A (x - xStar)‖ ^ 2 + ‖A xStar - y‖ ^ 2 := by
  have horth : ⟪A (x - xStar), A xStar - y⟫_𝕜 = 0 :=
    isLeastSquaresSol_iff_inner_apply_eq_zero.mp h (x - xStar)
  have hdecomp : A x - y = A (x - xStar) + (A xStar - y) := by
    rw [map_sub]
    abel
  rw [hdecomp, norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- Objective-order equivalence induced by any least-squares solution `xStar`: comparing residual
norms `‖A x₁ - y‖ ≤ ‖A x₂ - y‖` is equivalent to comparing `‖A (x₁ - xStar)‖ ≤ ‖A (x₂ - xStar)‖`. -/
theorem norm_apply_sub_le_iff_of_isLeastSquaresSol {A : E →L[𝕜] F} {y : F} {xStar : E}
    (h : IsLeastSquaresSol A y xStar) (x₁ x₂ : E) :
    ‖A x₁ - y‖ ≤ ‖A x₂ - y‖ ↔ ‖A (x₁ - xStar)‖ ≤ ‖A (x₂ - xStar)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_apply_sub_sq_eq_add_of_isLeastSquaresSol h x₁,
    norm_apply_sub_sq_eq_add_of_isLeastSquaresSol h x₂]
  simp

/-- Any two least-squares solutions of `A x ≈ y` have the same image under `A`, so their
difference lies in `LinearMap.ker A.toLinearMap`. -/
theorem apply_eq_of_isLeastSquaresSol {A : E →L[𝕜] F} {y : F} {x₁ x₂ : E}
    (h₁ : IsLeastSquaresSol A y x₁) (h₂ : IsLeastSquaresSol A y x₂) :
    A x₁ = A x₂ := by
  have hsq := norm_apply_sub_sq_eq_add_of_isLeastSquaresSol h₂ x₁
  have hle : ‖A x₁ - y‖ ^ 2 ≤ ‖A x₂ - y‖ ^ 2 := isLeastSquaresSol_iff_sq.mp h₁ x₂
  have hzero : ‖A (x₁ - x₂)‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have hsub : A (x₁ - x₂) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  rwa [map_sub, sub_eq_zero] at hsub

/-- Normal-equation characterization of least-squares solutions on complete Hilbert spaces:
`xStar` minimizes `‖A x - y‖` if and only if `A.adjoint (A xStar - y) = 0`. -/
theorem isLeastSquaresSol_iff_normal_eq [CompleteSpace E] [CompleteSpace F]
    {A : E →L[𝕜] F} {y : F} {xStar : E} :
    IsLeastSquaresSol A y xStar ↔ A.adjoint (A xStar - y) = 0 := by
  rw [isLeastSquaresSol_iff_inner_apply_eq_zero]
  constructor
  · intro h
    refine ext_inner_left 𝕜 fun u ↦ ?_
    rw [adjoint_inner_right, h u, inner_zero_right]
  · intro h u
    rw [← adjoint_inner_right, h, inner_zero_right]

/-- Orthogonal-projection characterization of least-squares solutions when `range A` admits an
orthogonal projection: `xStar` minimizes `‖A x - y‖` if and only if `A xStar` equals the
orthogonal projection of `y` onto `LinearMap.range A.toLinearMap`. -/
theorem isLeastSquaresSol_iff_apply_eq_starProjection {A : E →L[𝕜] F}
    [(LinearMap.range A.toLinearMap).HasOrthogonalProjection] {y : F} {xStar : E} :
    IsLeastSquaresSol A y xStar ↔ A xStar = (LinearMap.range A.toLinearMap).starProjection y := by
  rw [isLeastSquaresSol_iff_inner_apply_eq_zero]
  constructor
  · intro h
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (LinearMap.mem_range_self A.toLinearMap xStar) ?_).symm
    rintro _ ⟨u, rfl⟩
    have hu : ⟪A u, y - A xStar⟫_𝕜 = 0 := by
      rw [← neg_sub (A xStar) y, inner_neg_right, h u, neg_zero]
    rw [← inner_conj_symm]
    change (starRingEnd 𝕜) ⟪A u, y - A xStar⟫_𝕜 = 0
    rw [hu, map_zero]
  · intro h u
    have hmem : y - (LinearMap.range A.toLinearMap).starProjection y ∈
        (LinearMap.range A.toLinearMap)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal y
    have h0 : ⟪A u, y - A xStar⟫_𝕜 = 0 := by
      rw [h]
      exact (Submodule.mem_orthogonal _ _).mp hmem (A u) (LinearMap.mem_range_self A.toLinearMap u)
    rw [← neg_sub y (A xStar), inner_neg_right, h0, neg_zero]

end LeastSquares

/-! ### Moore--Penrose minimum-norm least-squares solution -/

section MoorePenroseLeastSquares

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The Moore--Penrose pseudoinverse produces a least-squares solution `A⁺ y` for every right-hand
side `y : F`. -/
theorem isLeastSquaresSol_moorePenroseInverse (A : E →L[𝕜] F) (y : F) :
    IsLeastSquaresSol A y (A.toLinearMap.moorePenroseInverse y) := by
  rw [isLeastSquaresSol_iff_inner_apply_eq_zero]
  intro u
  have hMP := A.toLinearMap.isMoorePenroseInverse_moorePenroseInverse
  rw [inner_sub_right]
  have heq : ⟪A u, A (A.toLinearMap.moorePenroseInverse y)⟫_𝕜 = ⟪A u, y⟫_𝕜 := by
    calc
      ⟪A u, A (A.toLinearMap.moorePenroseInverse y)⟫_𝕜
          = ⟪(A.toLinearMap ∘ₗ A.toLinearMap.moorePenroseInverse) (A u), y⟫_𝕜 :=
            (hMP.isSymmetric_comp (A u) y).symm
      _ = ⟪A u, y⟫_𝕜 := by
            rw [LinearMap.comp_apply]
            exact congrArg (fun z ↦ ⟪z, y⟫_𝕜) (hMP.apply_apply_apply u)
  rw [heq, sub_self]

/-- The Moore--Penrose least-squares solution `A⁺ y` lies in `(LinearMap.ker A.toLinearMap)ᗮ`. -/
theorem moorePenroseInverse_mem_ker_orthogonal (A : E →L[𝕜] F) (y : F) :
    A.toLinearMap.moorePenroseInverse y ∈ (LinearMap.ker A.toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hMP := A.toLinearMap.isMoorePenroseInverse_moorePenroseInverse
  have hu0 : A.toLinearMap u = 0 := LinearMap.mem_ker.mp hu
  calc
    ⟪u, A.toLinearMap.moorePenroseInverse y⟫_𝕜
        = ⟪u, (A.toLinearMap.moorePenroseInverse ∘ₗ A.toLinearMap)
            (A.toLinearMap.moorePenroseInverse y)⟫_𝕜 := by
          rw [LinearMap.comp_apply, hMP.apply_apply_apply' y]
    _ = ⟪(A.toLinearMap.moorePenroseInverse ∘ₗ A.toLinearMap) u,
          A.toLinearMap.moorePenroseInverse y⟫_𝕜 :=
          (hMP.isSymmetric_comp' u _).symm
    _ = 0 := by
          rw [LinearMap.comp_apply, hu0, map_zero, inner_zero_left]

/-- Pythagorean decomposition of any least-squares solution around the Moore--Penrose solution
`xStar = A⁺ y`: `‖x‖ ^ 2 = ‖A⁺ y‖ ^ 2 + ‖x - A⁺ y‖ ^ 2`. -/
theorem norm_sq_eq_norm_moorePenroseInverse_sq_add_of_isLeastSquaresSol {A : E →L[𝕜] F} {y : F}
    {x : E} (hx : IsLeastSquaresSol A y x) :
    ‖x‖ ^ 2 = ‖A.toLinearMap.moorePenroseInverse y‖ ^ 2 +
      ‖x - A.toLinearMap.moorePenroseInverse y‖ ^ 2 := by
  set xStar := A.toLinearMap.moorePenroseInverse y
  have hker : x - xStar ∈ LinearMap.ker A.toLinearMap := by
    rw [LinearMap.mem_ker]
    change A (x - xStar) = 0
    rw [map_sub, sub_eq_zero]
    exact apply_eq_of_isLeastSquaresSol hx (isLeastSquaresSol_moorePenroseInverse A y)
  have horth : ⟪xStar, x - xStar⟫_𝕜 = 0 := by
    have h0 := (Submodule.mem_orthogonal _ _).mp (moorePenroseInverse_mem_ker_orthogonal A y)
      (x - xStar) hker
    rw [← inner_conj_symm, h0, map_zero]
  have hdecomp : x = xStar + (x - xStar) := by abel
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- Minimum-norm property of the Moore--Penrose least-squares solution: every least-squares
solution `x` satisfies `‖A⁺ y‖ ≤ ‖x‖`. -/
theorem norm_moorePenroseInverse_le_of_isLeastSquaresSol {A : E →L[𝕜] F} {y : F} {x : E}
    (hx : IsLeastSquaresSol A y x) :
    ‖A.toLinearMap.moorePenroseInverse y‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_norm_moorePenroseInverse_sq_add_of_isLeastSquaresSol hx]
  linarith [sq_nonneg ‖x - A.toLinearMap.moorePenroseInverse y‖]

/-- Uniqueness of the minimum-norm least-squares solution: any least-squares solution with norm at
most `‖A⁺ y‖` equals `A⁺ y`. -/
theorem eq_moorePenroseInverse_of_isLeastSquaresSol_of_norm_le {A : E →L[𝕜] F} {y : F} {x : E}
    (hx : IsLeastSquaresSol A y x) (hnorm : ‖x‖ ≤ ‖A.toLinearMap.moorePenroseInverse y‖) :
    x = A.toLinearMap.moorePenroseInverse y := by
  have hsq := norm_sq_eq_norm_moorePenroseInverse_sq_add_of_isLeastSquaresSol hx
  have hle : ‖x‖ ^ 2 ≤ ‖A.toLinearMap.moorePenroseInverse y‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
  have hzero : ‖x - A.toLinearMap.moorePenroseInverse y‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Uniqueness of the least-squares solution in `(LinearMap.ker A.toLinearMap)ᗮ`: any least-squares
solution orthogonal to `ker A` equals `A⁺ y`. -/
theorem eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal {A : E →L[𝕜] F} {y : F}
    {x : E} (hx : IsLeastSquaresSol A y x) (horth : x ∈ (LinearMap.ker A.toLinearMap)ᗮ) :
    x = A.toLinearMap.moorePenroseInverse y := by
  set xStar := A.toLinearMap.moorePenroseInverse y
  have hker : x - xStar ∈ LinearMap.ker A.toLinearMap := by
    rw [LinearMap.mem_ker]
    change A (x - xStar) = 0
    rw [map_sub, sub_eq_zero]
    exact apply_eq_of_isLeastSquaresSol hx (isLeastSquaresSol_moorePenroseInverse A y)
  have hsub_orth : x - xStar ∈ (LinearMap.ker A.toLinearMap)ᗮ :=
    Submodule.sub_mem _ horth (moorePenroseInverse_mem_ker_orthogonal A y)
  have hzero : ⟪x - xStar, x - xStar⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal _ _).mp hsub_orth (x - xStar) hker
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Existence and uniqueness of the minimum-norm least-squares solution in finite dimension,
realized canonically by `A.toLinearMap.moorePenroseInverse y`. -/
theorem existsUnique_minNorm_isLeastSquaresSol (A : E →L[𝕜] F) (y : F) :
    ∃! xStar : E, IsLeastSquaresSol A y xStar ∧ ∀ x : E, IsLeastSquaresSol A y x → ‖xStar‖ ≤ ‖x‖ :=
  ⟨A.toLinearMap.moorePenroseInverse y,
    ⟨isLeastSquaresSol_moorePenroseInverse A y,
      fun _ hx ↦ norm_moorePenroseInverse_le_of_isLeastSquaresSol hx⟩,
    fun _ ⟨hx, hmin⟩ ↦ eq_moorePenroseInverse_of_isLeastSquaresSol_of_norm_le hx
      (hmin _ (isLeastSquaresSol_moorePenroseInverse A y))⟩

end MoorePenroseLeastSquares

/-! ### Nontriviality and sharpness witness -/

section Witness

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness for `smallestNonzeroSingularValue` and
`IsLeastSquaresSol`: the rank-one diagonal operator `(x₀, x₁) ↦ (2 * x₀, 0)` has
`smallestNonzeroSingularValue = 2` (attained at `e₀ ∈ (ker A)ᗮ`), admits `xStar = (1 / 2) • e₀` as
its unique minimum-norm least-squares solution for `y = e₀ + e₁` (agreeing with
`moorePenroseInverse`), satisfies explicit Pythagorean splitting at `x = e₀ + e₁`, and witnesses
that `0` is not a least-squares solution. -/
theorem exists_smallestNonzeroSingularValue_leastSquares_finTwo_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (y xStar x : EuclideanSpace ℝ (Fin 2)),
      A ≠ 0 ∧
      A.smallestNonzeroSingularValue = 2 ∧
      IsLeastSquaresSol A y xStar ∧
      xStar = A.toLinearMap.moorePenroseInverse y ∧
      ‖A x - y‖ ^ 2 = ‖A (x - xStar)‖ ^ 2 + ‖A xStar - y‖ ^ 2 ∧
      ‖A (x - xStar)‖ ^ 2 = 1 ∧
      ‖A xStar - y‖ ^ 2 = 1 ∧
      ¬ IsLeastSquaresSol A y 0 := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let d : Fin 2 → ℝ := ![2, 0]
  let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := D.toContinuousLinearMap
  have hA0 : A (e 0) = (2 : ℝ) • e 0 := by
    simp [A, D, d]
  have hA1 : A (e 1) = 0 := by
    simp [A, D, d]
  have hA_ne : A ≠ 0 := by
    intro h0
    have he0 : (2 : ℝ) • e 0 = 0 := by simpa [h0] using hA0.symm
    have hnorm := congrArg norm he0
    simp [norm_smul, e.norm_eq_one 0] at hnorm
  have hanti : Antitone fun k : Fin 2 ↦ ‖d (Equiv.refl (Fin 2) k)‖ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  have hσ0 : A.toLinearMap.singularValues 0 = 2 := by
    have h := Matrix.singularValues_toLin_diagonal e d (Equiv.refl (Fin 2)) hanti 0
    simpa [A, D, d] using h
  have hσ1 : A.toLinearMap.singularValues 1 = 0 := by
    have h := Matrix.singularValues_toLin_diagonal e d (Equiv.refl (Fin 2)) hanti 1
    simpa [A, D, d] using h
  have hrank : Module.finrank ℝ (LinearMap.range A.toLinearMap) = 1 := by
    have hgt : 0 < Module.finrank ℝ (LinearMap.range A.toLinearMap) :=
      A.toLinearMap.singularValues_pos_iff_lt_finrank_range.mp (by rw [hσ0]; norm_num)
    have hle : Module.finrank ℝ (LinearMap.range A.toLinearMap) ≤ 1 :=
      A.toLinearMap.singularValues_eq_zero_iff_le_finrank_range.mp hσ1
    omega
  have hsv : A.smallestNonzeroSingularValue = 2 := by
    rw [smallestNonzeroSingularValue_def, hrank]
    simpa using hσ0
  let y : EuclideanSpace ℝ (Fin 2) := e 0 + e 1
  let xStar : EuclideanSpace ℝ (Fin 2) := ((1 / 2 : ℝ) • e 0)
  let x : EuclideanSpace ℝ (Fin 2) := e 0 + e 1
  have hAxStar : A xStar = e 0 := by
    simp [xStar, map_smul, hA0, smul_smul]
  have hres : A xStar - y = -e 1 := by
    simp [hAxStar, y]
  have hsol : IsLeastSquaresSol A y xStar := by
    rw [isLeastSquaresSol_iff_inner_apply_eq_zero]
    intro u
    rw [← e.sum_repr' u, map_sum, Fin.sum_univ_two]
    simp [map_smul, hA0, hA1, hres, inner_smul_left, e.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
  have horth : xStar ∈ (LinearMap.ker A.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have huA : A u = 0 := LinearMap.mem_ker.mp hu
    have hrepr0 : e.repr u 0 = 0 := by
      have hdecomp : A u = e.repr u 0 • ((2 : ℝ) • e 0) := by
        conv_lhs => rw [← e.sum_repr u]
        rw [map_sum, Fin.sum_univ_two]
        simp [map_smul, hA0, hA1]
      rw [huA] at hdecomp
      have hnorm := congrArg norm hdecomp.symm
      simpa [norm_smul, e.norm_eq_one 0] using hnorm
    rw [← e.sum_repr u, Fin.sum_univ_two, hrepr0, zero_smul, zero_add]
    simp [xStar, inner_smul_left, inner_smul_right,
      e.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]
  have hmp : xStar = A.toLinearMap.moorePenroseInverse y :=
    eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal hsol horth
  have hdiff : A (x - xStar) = e 0 := by
    rw [map_sub, hAxStar]
    simp [x, map_add, hA0, hA1, two_smul]
  have hnorm_diff : ‖A (x - xStar)‖ ^ 2 = 1 := by
    rw [hdiff, e.norm_eq_one 0, one_pow]
  have hnorm_res : ‖A xStar - y‖ ^ 2 = 1 := by
    rw [hres, norm_neg, e.norm_eq_one 1, one_pow]
  have hpyth : ‖A x - y‖ ^ 2 = ‖A (x - xStar)‖ ^ 2 + ‖A xStar - y‖ ^ 2 :=
    norm_apply_sub_sq_eq_add_of_isLeastSquaresSol hsol x
  have hnot : ¬ IsLeastSquaresSol A y 0 := by
    intro h0
    have hle := isLeastSquaresSol_iff_sq.mp h0 xStar
    have h0norm : ‖A 0 - y‖ ^ 2 = 2 := by
      rw [map_zero, zero_sub, norm_neg, norm_add_sq (𝕜 := ℝ)]
      simp [e.norm_eq_one 0, e.norm_eq_one 1,
        e.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
      norm_num
    linarith
  exact ⟨A, y, xStar, x, hA_ne, hsv, hsol, hmp, hpyth, hnorm_diff, hnorm_res, hnot⟩

end Witness

end ContinuousLinearMap
