module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Linear System Preconditioning, No-Fill ILU(0), and Two-Grid AMG Correction

Algebraic, spectral, Euclidean-residual, and energy-projection foundations for preconditioned
linear systems $A x = b$:

1. **Left, right, and symmetric (split) preconditioning**: exact solution equivalences, Euclidean
   residual distortion bounds and two-sided conditioning sandwiches for left preconditioning
   $M^{-1} A x = M^{-1} b$ (with a concrete scaling separation witness), exact Euclidean residual
   invariance for right preconditioning $(A M^{-1}) y = b$ with $x = M^{-1} y$, similarity,
   unconditional characteristic polynomial / trace / determinant equality, spectrum invariance,
   order-$k$ Krylov subspace intertwining, and Hermitian/symmetric/positive-definite preservation
   for split preconditioning $L^{-1} A L^{-*} (L^* x) = L^{-1} b$.
2. **Incomplete LU factorization with zero fill-in (`Matrix.IsNoFillILU`)**: triangular structure,
   zero-entry preservation, nonzero-entry exactness, defect $A - L U$ characterization,
   determinant and unit criteria via diagonal pivots $\prod_i U_{ii}$, zero-diagonal singularity,
   and concrete `Fin 2` / `Fin 3` witnesses (including nonzero fill-in defect).
3. **Two-grid Algebraic Multigrid (AMG) Galerkin / Petrov–Galerkin correction**: coarse operator
   `Matrix.amgCoarseMatrix`, coarse-grid correction `Matrix.amgCoarseCorrection`, and error
   propagation operator `Matrix.amgErrorPropagation`, establishing Hermitian and positive-definite
   inheritance, coarse-space annihilation, projection idempotence, Petrov–Galerkin residual
   orthogonality, Galerkin $A$-orthogonal energy Pythagorean identity and contraction, and a
   nontrivial `Fin 2` → `Fin 1` witness.
4. **Stationary splitting preconditioning bridge**: residual-preconditioning identity
   `splittingStep M N b x = x + M⁻¹ *ᵥ (b - A *ᵥ x)` specializing to Jacobi, Gauss–Seidel, and
   SOR, together with an invertible zero-diagonal `2 × 2` counterexample where Jacobi,
   Gauss–Seidel, and SOR preconditioners are all singular.

## Main declarations

- `Matrix.leftPrecond_mulVec_eq_iff`, `Matrix.rightPrecond_mulVec_eq_iff`,
  `Matrix.rightPrecond_mulVec_mul_eq_iff`, `Matrix.leftPrecond_conj_eq_rightPrecond`,
  `Matrix.charpoly_leftPrecond_eq_rightPrecond`, `Matrix.trace_leftPrecond_eq_rightPrecond`,
  `Matrix.det_leftPrecond_eq_rightPrecond`, `Matrix.spectrum_leftPrecond_eq_rightPrecond`,
  `Matrix.map_krylovSubspace_rightPrecond_mulVecLin`.
- `Matrix.leftPrecond_toEuclideanLin_eq_iff`, `Matrix.rightPrecond_toEuclideanLin_eq_iff`,
  `Matrix.rightPrecond_toEuclideanLin_mul_eq_iff`, `Matrix.linearResidual_leftPrecond`,
  `Matrix.norm_linearResidual_leftPrecond_le`, `Matrix.norm_linearResidual_leftPrecond_sandwich`,
  `Matrix.exists_norm_linearResidual_leftPrecond_ne`, `Matrix.linearResidual_rightPrecond`,
  `Matrix.norm_linearResidual_rightPrecond`,
  `Matrix.map_krylovSubspace_rightPrecond_toEuclideanLin`.
- `Matrix.isHermitian_symmPrecond`, `Matrix.isSymm_symmPrecond`, `Matrix.posDef_symmPrecond`,
  `Matrix.symmPrecond_mulVec_eq_iff`, `Matrix.symmPrecond_transpose_mulVec_eq_iff`,
  `Matrix.symmPrecond_toEuclideanLin_eq_iff`, `Matrix.linearResidual_symmPrecond`,
  `Matrix.norm_linearResidual_symmPrecond_le`.
- `Matrix.IsNoFillILU`, `Matrix.IsNoFillILU.sub_mul_apply_eq_zero`,
  `Matrix.IsNoFillILU.sub_mul_eq_zero_iff`, `Matrix.IsNoFillILU.det_mul`,
  `Matrix.IsNoFillILU.isUnit_mul_iff`, `Matrix.IsNoFillILU.det_mul_eq_zero_of_diag_eq_zero`,
  `Matrix.exists_isNoFillILU_and_not_fin_two`, `Matrix.exists_isNoFillILU_zero_diag_fin_two`,
  `Matrix.exists_isNoFillILU_ne_mul_fin_three`.
- `Matrix.amgCoarseMatrix`, `Matrix.amgCoarseCorrection`, `Matrix.amgErrorPropagation`,
  `Matrix.isHermitian_amgCoarseMatrix`, `Matrix.posDef_amgCoarseMatrix`,
  `Matrix.amgErrorPropagation_mul_prolongation`, `Matrix.amgErrorPropagation_mul_self`,
  `Matrix.restriction_mul_mul_amgErrorPropagation`,
  `Matrix.amgErrorPropagation_energy_pythagorean`,
  `Matrix.amgErrorPropagation_energy_le`, `Matrix.exists_amgTwoGrid_nontrivial_fin_two`.
- `Matrix.splittingStep_eq_add_inv_mulVec_sub`, `Matrix.splittingStep_jacobi`,
  `Matrix.splittingStep_gaussSeidel`, `Matrix.splittingStep_sor`,
  `Matrix.exists_isUnit_zero_diag_not_isUnit_splitting_preconditioners`.
-/

public section

namespace Matrix

/-! ### Left, right, and spectral/Krylov preconditioning over commutative rings -/

section AlgebraicPreconditioning
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

private lemma map_krylovSpan_of_intertwine {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {ψ : M →ₗ[R] N} {f : Module.End R M} {g : Module.End R N}
    (hψ : ψ ∘ₗ f = g ∘ₗ ψ) (v : M) (k : ℕ) :
    (Submodule.span R ((fun j : ℕ ↦ (f ^ j) v) '' Set.Iio k)).map ψ =
      Submodule.span R ((fun j : ℕ ↦ (g ^ j) (ψ v)) '' Set.Iio k) := by
  have hpow : ∀ j : ℕ, ψ ((f ^ j) v) = (g ^ j) (ψ v) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      simpa only [LinearMap.comp_apply, ih] using LinearMap.congr_fun hψ ((f ^ j) v)
  rw [Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hy⟩ ↦ ⟨j, hj, (hpow j).symm.trans hy⟩,
    fun ⟨j, hj, hy⟩ ↦ ⟨(f ^ j) v, ⟨j, hj, rfl⟩, (hpow j).trans hy⟩⟩

/-- **Left-preconditioned algebraic solution equivalence**: if `M` is a unit, then
`(M⁻¹ * A) *ᵥ x = M⁻¹ *ᵥ b` if and only if `A *ᵥ x = b`. -/
theorem leftPrecond_mulVec_eq_iff {A M : Matrix I I R} (hM : IsUnit M) (b x : I → R) :
    (M⁻¹ * A) *ᵥ x = M⁻¹ *ᵥ b ↔ A *ᵥ x = b := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← mulVec_mulVec, h]⟩
  have hmul := congr_arg (M *ᵥ ·) h
  rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv M hdet, Matrix.one_mul,
    mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec] at hmul

/-- **Right-preconditioned algebraic solution identity**: `(A * M⁻¹) *ᵥ y = b` if and only if
`A *ᵥ (M⁻¹ *ᵥ y) = b`. -/
theorem rightPrecond_mulVec_eq_iff (A M : Matrix I I R) (b y : I → R) :
    (A * M⁻¹) *ᵥ y = b ↔ A *ᵥ (M⁻¹ *ᵥ y) = b := by rw [mulVec_mulVec]

/-- **Right-preconditioned change-of-variables equivalence**: if `M` is a unit, then
`(A * M⁻¹) *ᵥ (M *ᵥ x) = b` if and only if `A *ᵥ x = b`. -/
theorem rightPrecond_mulVec_mul_eq_iff {A M : Matrix I I R} (hM : IsUnit M) (b x : I → R) :
    (A * M⁻¹) *ᵥ (M *ᵥ x) = b ↔ A *ᵥ x = b := by
  rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM),
    Matrix.mul_one]

/-- **Similarity of left and right preconditioning**: if `M` is a unit, then
`M * (M⁻¹ * A) * M⁻¹ = A * M⁻¹`. -/
theorem leftPrecond_conj_eq_rightPrecond {A M : Matrix I I R} (hM : IsUnit M) :
    M * (M⁻¹ * A) * M⁻¹ = A * M⁻¹ := by
  rw [← Matrix.mul_assoc, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mul]

/-- **Characteristic polynomial equality**: left and right preconditioned operators always share
the same characteristic polynomial `(M⁻¹ * A).charpoly = (A * M⁻¹).charpoly`. -/
theorem charpoly_leftPrecond_eq_rightPrecond (A M : Matrix I I R) :
    (M⁻¹ * A).charpoly = (A * M⁻¹).charpoly := charpoly_mul_comm M⁻¹ A

/-- **Trace equality**: `(M⁻¹ * A).trace = (A * M⁻¹).trace`. -/
theorem trace_leftPrecond_eq_rightPrecond (A M : Matrix I I R) :
    (M⁻¹ * A).trace = (A * M⁻¹).trace := trace_mul_comm M⁻¹ A

/-- **Determinant equality**: `(M⁻¹ * A).det = (A * M⁻¹).det`. -/
theorem det_leftPrecond_eq_rightPrecond (A M : Matrix I I R) :
    (M⁻¹ * A).det = (A * M⁻¹).det := by rw [det_mul, det_mul, mul_comm]

/-- **Spectrum invariance of left vs. right preconditioning**: when `M` is a unit, the operators
`M⁻¹ * A` and `A * M⁻¹` have the same spectrum over `R`. -/
theorem spectrum_leftPrecond_eq_rightPrecond {A M : Matrix I I R} (hM : IsUnit M) :
    spectrum R (M⁻¹ * A) = spectrum R (A * M⁻¹) := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  let e : Matrix I I R ≃ₐ[R] Matrix I I R :=
    { toFun := fun X ↦ M * X * M⁻¹
      invFun := fun X ↦ M⁻¹ * X * M
      left_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]
        rw [nonsing_inv_mul M hdet, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul M hdet,
          Matrix.one_mul]
      right_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]
        rw [mul_nonsing_inv M hdet, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv M hdet,
          Matrix.one_mul]
      map_mul' := fun X Y ↦ by
        rw [show M * (X * Y) * M⁻¹ = M * X * (M⁻¹ * M) * Y * M⁻¹ by
          rw [nonsing_inv_mul M hdet, Matrix.mul_one, Matrix.mul_assoc M X Y]]
        simp only [Matrix.mul_assoc]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul] }
  have hspec := AlgEquiv.spectrum_eq e (M⁻¹ * A)
  rw [show e (M⁻¹ * A) = A * M⁻¹ from leftPrecond_conj_eq_rightPrecond hM] at hspec
  exact hspec.symm

/-- **Order-$k$ Krylov subspace intertwining (algebraic form)**: mapping the right-preconditioned
Krylov subspace $\mathcal{K}_k(A M^{-1}, b) = \mathrm{span}_R \{(A M^{-1})^j b \mid j < k\}$ by
$M^{-1}$ yields the left-preconditioned Krylov subspace $\mathcal{K}_k(M^{-1} A, M^{-1} b)$. -/
theorem map_krylovSubspace_rightPrecond_mulVecLin (A M : Matrix I I R) (b : I → R) (k : ℕ) :
    (Submodule.span R ((fun j : ℕ ↦ ((A * M⁻¹).mulVecLin ^ j) b) '' Set.Iio k)).map
        M⁻¹.mulVecLin =
      Submodule.span R ((fun j : ℕ ↦ ((M⁻¹ * A).mulVecLin ^ j) (M⁻¹ *ᵥ b)) '' Set.Iio k) := by
  refine map_krylovSpan_of_intertwine ?_ b k
  ext v i; simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc]

end AlgebraicPreconditioning

/-! ### Euclidean residuals, conditioning bounds, and Krylov intertwining -/

section EuclideanPreconditioning
open scoped Matrix.Norms.L2Operator
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma toEuclideanLin_mul_apply (X Y : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [mulVec_mulVec])

private lemma inv_toEuclideanLin_cancel {M : Matrix I I 𝕜} (hM : IsUnit M)
    (v : EuclideanSpace 𝕜 I) : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)]
  exact WithLp.ofLp_injective 2 (one_mulVec v.ofLp)

private lemma toEuclideanLin_inv_cancel {M : Matrix I I 𝕜} (hM : IsUnit M)
    (v : EuclideanSpace 𝕜 I) : M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)]
  exact WithLp.ofLp_injective 2 (one_mulVec v.ofLp)

private lemma norm_toEuclideanLin_le_opNorm_mul (X : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    ‖X.toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖ := X.l2_opNorm_mulVec v

/-- **Euclidean left-preconditioned solution equivalence**: if `M` is a unit, then
`(M⁻¹ * A).toEuclideanLin x = M⁻¹.toEuclideanLin b ↔ A.toEuclideanLin x = b`. -/
theorem leftPrecond_toEuclideanLin_eq_iff {A M : Matrix I I 𝕜} (hM : IsUnit M)
    (b x : EuclideanSpace 𝕜 I) :
    (M⁻¹ * A).toEuclideanLin x = M⁻¹.toEuclideanLin b ↔ A.toEuclideanLin x = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [toEuclideanLin_mul_apply, h]⟩
  rw [toEuclideanLin_mul_apply] at h
  simpa [toEuclideanLin_inv_cancel hM] using congr_arg M.toEuclideanLin h

/-- **Euclidean right-preconditioned solution identity**:
`(A * M⁻¹).toEuclideanLin y = b ↔ A.toEuclideanLin (M⁻¹.toEuclideanLin y) = b`. -/
theorem rightPrecond_toEuclideanLin_eq_iff (A M : Matrix I I 𝕜) (b y : EuclideanSpace 𝕜 I) :
    (A * M⁻¹).toEuclideanLin y = b ↔ A.toEuclideanLin (M⁻¹.toEuclideanLin y) = b := by
  rw [toEuclideanLin_mul_apply]

/-- **Euclidean right-preconditioned change-of-variables equivalence**: if `M` is a unit, then
`(A * M⁻¹).toEuclideanLin (M.toEuclideanLin x) = b ↔ A.toEuclideanLin x = b`. -/
theorem rightPrecond_toEuclideanLin_mul_eq_iff {A M : Matrix I I 𝕜} (hM : IsUnit M)
    (b x : EuclideanSpace 𝕜 I) :
    (A * M⁻¹).toEuclideanLin (M.toEuclideanLin x) = b ↔ A.toEuclideanLin x = b := by
  rw [toEuclideanLin_mul_apply, inv_toEuclideanLin_cancel hM]

/-- **Left-preconditioned residual distortion identity**: the left-preconditioned residual equals
`M⁻¹` applied to the true residual `A.linearResidual b x`. -/
theorem linearResidual_leftPrecond (A M : Matrix I I 𝕜) (b x : EuclideanSpace 𝕜 I) :
    (M⁻¹ * A).linearResidual (M⁻¹.toEuclideanLin b) x =
      M⁻¹.toEuclideanLin (A.linearResidual b x) := by
  rw [linearResidual_def, linearResidual_def, map_sub, toEuclideanLin_mul_apply]

/-- **Upper residual distortion bound for left preconditioning**:
`‖(M⁻¹ * A).linearResidual (M⁻¹.toEuclideanLin b) x‖ ≤ ‖M⁻¹‖ * ‖A.linearResidual b x‖`. -/
theorem norm_linearResidual_leftPrecond_le (A M : Matrix I I 𝕜) (b x : EuclideanSpace 𝕜 I) :
    ‖(M⁻¹ * A).linearResidual (M⁻¹.toEuclideanLin b) x‖ ≤ ‖M⁻¹‖ * ‖A.linearResidual b x‖ := by
  rw [linearResidual_leftPrecond]; exact norm_toEuclideanLin_le_opNorm_mul M⁻¹ _

/-- **Two-sided residual distortion sandwich for left preconditioning**: when `IsUnit M` and
`0 < ‖M‖`, the left-preconditioned residual norm is sandwiched between `‖M‖⁻¹ * ‖r‖` and
`‖M⁻¹‖ * ‖r‖`. -/
theorem norm_linearResidual_leftPrecond_sandwich {A M : Matrix I I 𝕜} (hM : IsUnit M)
    (hM_pos : 0 < ‖M‖) (b x : EuclideanSpace 𝕜 I) :
    ‖M‖⁻¹ * ‖A.linearResidual b x‖ ≤ ‖(M⁻¹ * A).linearResidual (M⁻¹.toEuclideanLin b) x‖ ∧
      ‖(M⁻¹ * A).linearResidual (M⁻¹.toEuclideanLin b) x‖ ≤ ‖M⁻¹‖ * ‖A.linearResidual b x‖ := by
  refine ⟨?_, norm_linearResidual_leftPrecond_le A M b x⟩
  have hupper : ‖A.linearResidual b x‖ ≤
      ‖M‖ * ‖(M⁻¹ * A).linearResidual (M⁻¹.toEuclideanLin b) x‖ := by
    rw [linearResidual_leftPrecond]
    conv_lhs => rw [← toEuclideanLin_inv_cancel hM (A.linearResidual b x)]
    exact norm_toEuclideanLin_le_opNorm_mul M _
  rwa [inv_mul_eq_div, div_le_iff₀' hM_pos]

/-- **Concrete separation witness for left-preconditioned residual distortion**: for every real
scaling factor `c > 0` with `c ≠ 1`, the scalar preconditioner `M = (c : 𝕜) • 1` on `Fin 2` is
invertible and strictly changes the Euclidean residual norm. -/
theorem exists_norm_linearResidual_leftPrecond_ne {c : ℝ} (hc_pos : 0 < c) (hc_ne : c ≠ 1) :
    let M : Matrix (Fin 2) (Fin 2) 𝕜 := ((c : ℝ) : 𝕜) • 1
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    IsUnit M ∧ ∃ b x : EuclideanSpace 𝕜 (Fin 2),
      ‖(M⁻¹ * A).linearResidual (M⁻¹.toEuclideanLin b) x‖ ≠ ‖A.linearResidual b x‖ := by
  dsimp only; set M : Matrix (Fin 2) (Fin 2) 𝕜 := ((c : ℝ) : 𝕜) • 1
  have hM_mul : M * (((c⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) = 1 := by
    simp only [M, smul_mul_smul_comm, Matrix.one_mul, ← RCLike.ofReal_mul,
      mul_inv_cancel₀ hc_pos.ne', RCLike.ofReal_one, one_smul]
  let b : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨isUnit_iff_exists_inv.mpr ⟨((c⁻¹ : ℝ) : 𝕜) • 1, hM_mul⟩, b, 0, ?_⟩
  rw [linearResidual_leftPrecond, linearResidual_zero_right, Matrix.inv_eq_right_inv hM_mul]
  have hact : (((c⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).toEuclideanLin b =
      ((c⁻¹ : ℝ) : 𝕜) • b := WithLp.ofLp_injective 2 (by ext i; simp)
  rw [hact, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hc_pos),
    show ‖b‖ = 1 by simp [b], mul_one]
  intro hEq
  have hmul := congr_arg (c * ·) hEq
  rw [mul_inv_cancel₀ hc_pos.ne', mul_one] at hmul
  exact hc_ne hmul.symm

/-- **Exact Euclidean residual invariance under right preconditioning**:
`(A * M⁻¹).linearResidual b y = A.linearResidual b (M⁻¹.toEuclideanLin y)`. -/
theorem linearResidual_rightPrecond (A M : Matrix I I 𝕜) (b y : EuclideanSpace 𝕜 I) :
    (A * M⁻¹).linearResidual b y = A.linearResidual b (M⁻¹.toEuclideanLin y) := by
  rw [linearResidual_def, linearResidual_def, toEuclideanLin_mul_apply]

/-- **Exact Euclidean residual norm invariance under right preconditioning**:
`‖(A * M⁻¹).linearResidual b y‖ = ‖A.linearResidual b (M⁻¹.toEuclideanLin y)‖`. -/
theorem norm_linearResidual_rightPrecond (A M : Matrix I I 𝕜) (b y : EuclideanSpace 𝕜 I) :
    ‖(A * M⁻¹).linearResidual b y‖ = ‖A.linearResidual b (M⁻¹.toEuclideanLin y)‖ := by
  rw [linearResidual_rightPrecond]

/-- **Order-$k$ Krylov subspace intertwining (Euclidean form)**: mapping the right-preconditioned
Euclidean Krylov subspace $\mathcal{K}_k(A M^{-1}, b) =
\mathrm{span}_{\mathbb{k}} \{(A M^{-1})^j b \mid j < k\}$ by $M^{-1}$ yields the
left-preconditioned Euclidean Krylov subspace $\mathcal{K}_k(M^{-1} A, M^{-1} b)$. -/
theorem map_krylovSubspace_rightPrecond_toEuclideanLin (A M : Matrix I I 𝕜)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    (Submodule.span 𝕜 ((fun j : ℕ ↦ ((A * M⁻¹).toEuclideanLin ^ j) b) '' Set.Iio k)).map
        M⁻¹.toEuclideanLin =
      Submodule.span 𝕜
        ((fun j : ℕ ↦ ((M⁻¹ * A).toEuclideanLin ^ j) (M⁻¹.toEuclideanLin b)) '' Set.Iio k) := by
  refine map_krylovSpan_of_intertwine ?_ b k
  ext v; simp only [LinearMap.comp_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]

end EuclideanPreconditioning

/-! ### Symmetric (split) preconditioning -/

section SymmetricPreconditioning

section CommRing
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- **Symmetry preservation under split preconditioning**: if `A` is symmetric, then
`L⁻¹ * A * (L⁻¹)ᵀ` is symmetric. -/
theorem isSymm_symmPrecond {A : Matrix I I R} (hA : A.IsSymm) (L : Matrix I I R) :
    (L⁻¹ * A * (L⁻¹)ᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- **Algebraic solution equivalence for transpose split preconditioning**: if `L` is a unit, then
`(L⁻¹ * A * (L⁻¹)ᵀ) *ᵥ (Lᵀ *ᵥ x) = L⁻¹ *ᵥ b ↔ A *ᵥ x = b`. -/
theorem symmPrecond_transpose_mulVec_eq_iff {A L : Matrix I I R} (hL : IsUnit L) (b x : I → R) :
    (L⁻¹ * A * (L⁻¹)ᵀ) *ᵥ (Lᵀ *ᵥ x) = L⁻¹ *ᵥ b ↔ A *ᵥ x = b := by
  have hcancel : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL), transpose_one]
  rw [mulVec_mulVec, Matrix.mul_assoc (L⁻¹ * A) (L⁻¹)ᵀ Lᵀ, hcancel, Matrix.mul_one]
  exact leftPrecond_mulVec_eq_iff hL b x

end CommRing

section StarCommRing
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [StarRing R]

/-- **Hermitian preservation under split preconditioning**: if `A` is Hermitian, then
`L⁻¹ * A * (L⁻¹)ᴴ` is Hermitian. -/
theorem isHermitian_symmPrecond {A : Matrix I I R} (hA : A.IsHermitian) (L : Matrix I I R) :
    (L⁻¹ * A * (L⁻¹)ᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose L⁻¹ hA

/-- **Algebraic solution equivalence for Hermitian split preconditioning**: if `L` is a unit, then
`(L⁻¹ * A * (L⁻¹)ᴴ) *ᵥ (Lᴴ *ᵥ x) = L⁻¹ *ᵥ b ↔ A *ᵥ x = b`. -/
theorem symmPrecond_mulVec_eq_iff {A L : Matrix I I R} (hL : IsUnit L) (b x : I → R) :
    (L⁻¹ * A * (L⁻¹)ᴴ) *ᵥ (Lᴴ *ᵥ x) = L⁻¹ *ᵥ b ↔ A *ᵥ x = b := by
  have hcancel : (L⁻¹)ᴴ * Lᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL), conjTranspose_one]
  rw [mulVec_mulVec, Matrix.mul_assoc (L⁻¹ * A) (L⁻¹)ᴴ Lᴴ, hcancel, Matrix.mul_one]
  exact leftPrecond_mulVec_eq_iff hL b x

end StarCommRing

section EuclideanSplit
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **Positive-definiteness preservation under split preconditioning**: if `A` is positive definite
and `L` is a unit, then `L⁻¹ * A * (L⁻¹)ᴴ` is positive definite. -/
theorem posDef_symmPrecond {A L : Matrix I I 𝕜} (hA : A.PosDef) (hL : IsUnit L) :
    (L⁻¹ * A * (L⁻¹)ᴴ).PosDef :=
  hA.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr
    (Matrix.isUnit_nonsing_inv_iff.mpr hL))

/-- **Euclidean solution equivalence for split preconditioning**: if `L` is a unit, then
`(L⁻¹ * A * (L⁻¹)ᴴ).toEuclideanLin (Lᴴ.toEuclideanLin x) = L⁻¹.toEuclideanLin b ↔
A.toEuclideanLin x = b`. -/
theorem symmPrecond_toEuclideanLin_eq_iff {A L : Matrix I I 𝕜} (hL : IsUnit L)
    (b x : EuclideanSpace 𝕜 I) :
    (L⁻¹ * A * (L⁻¹)ᴴ).toEuclideanLin (Lᴴ.toEuclideanLin x) = L⁻¹.toEuclideanLin b ↔
      A.toEuclideanLin x = b := by
  have hcancel : (L⁻¹)ᴴ * Lᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL), conjTranspose_one]
  rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc (L⁻¹ * A) (L⁻¹)ᴴ Lᴴ, hcancel, Matrix.mul_one]
  exact leftPrecond_toEuclideanLin_eq_iff hL b x

/-- **Residual distortion identity for split preconditioning**: if `L` is a unit, the residual of
the split-preconditioned system at `Lᴴ.toEuclideanLin x` equals `L⁻¹` applied to the true residual
`A.linearResidual b x`. -/
theorem linearResidual_symmPrecond {A L : Matrix I I 𝕜} (hL : IsUnit L)
    (b x : EuclideanSpace 𝕜 I) :
    (L⁻¹ * A * (L⁻¹)ᴴ).linearResidual (L⁻¹.toEuclideanLin b) (Lᴴ.toEuclideanLin x) =
      L⁻¹.toEuclideanLin (A.linearResidual b x) := by
  have hcancel : (L⁻¹)ᴴ * Lᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL), conjTranspose_one]
  rw [linearResidual_def, ← toEuclideanLin_mul_apply, Matrix.mul_assoc (L⁻¹ * A) (L⁻¹)ᴴ Lᴴ,
    hcancel, Matrix.mul_one, ← linearResidual_def, linearResidual_leftPrecond]

/-- **Upper residual distortion bound for split preconditioning**: if `L` is a unit, then
`‖(L⁻¹ * A * (L⁻¹)ᴴ).linearResidual (L⁻¹.toEuclideanLin b) (Lᴴ.toEuclideanLin x)‖ ≤
‖L⁻¹‖ * ‖A.linearResidual b x‖`. -/
theorem norm_linearResidual_symmPrecond_le {A L : Matrix I I 𝕜} (hL : IsUnit L)
    (b x : EuclideanSpace 𝕜 I) :
    ‖(L⁻¹ * A * (L⁻¹)ᴴ).linearResidual (L⁻¹.toEuclideanLin b) (Lᴴ.toEuclideanLin x)‖ ≤
      ‖L⁻¹‖ * ‖A.linearResidual b x‖ := by
  rw [linearResidual_symmPrecond hL]; exact norm_toEuclideanLin_le_opNorm_mul L⁻¹ _

end EuclideanSplit
end SymmetricPreconditioning

/-! ### Incomplete LU factorization with zero fill-in (`ILU(0)`) -/

section NoFillILU
variable {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R]

/-- A pair `(L, U)` is a zero-fill-in incomplete LU (`ILU(0)`) factorization of `A` if `L` is unit
lower triangular, `U` is upper triangular, `L` vanishes at strictly lower zero positions (`j < i`)
and `U` vanishes at upper-triangular zero positions (`i ≤ j`) of `A`, and `L * U` agrees with `A` on
every nonzero entry of `A`. -/
def IsNoFillILU (A L U : Matrix I I R) : Prop :=
  L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ (∀ i, L i i = 1) ∧
    (∀ i j, j < i → A i j = 0 → L i j = 0) ∧
    (∀ i j, i ≤ j → A i j = 0 → U i j = 0) ∧
    (∀ i j, A i j ≠ 0 → (L * U) i j = A i j)

/-- Definitional unfolding of `Matrix.IsNoFillILU`. -/
theorem isNoFillILU_def (A L U : Matrix I I R) :
    A.IsNoFillILU L U ↔
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ (∀ i, L i i = 1) ∧
        (∀ i j, j < i → A i j = 0 → L i j = 0) ∧
        (∀ i j, i ≤ j → A i j = 0 → U i j = 0) ∧
        (∀ i j, A i j ≠ 0 → (L * U) i j = A i j) := by rfl

/-- Simplification characterization of `Matrix.IsNoFillILU`. -/
@[simp, grind =] theorem isNoFillILU_iff {A L U : Matrix I I R} :
    A.IsNoFillILU L U ↔
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ (∀ i, L i i = 1) ∧
        (∀ i j, j < i → A i j = 0 → L i j = 0) ∧
        (∀ i j, i ≤ j → A i j = 0 → U i j = 0) ∧
        (∀ i j, A i j ≠ 0 → (L * U) i j = A i j) := by rfl

/-- The `ILU(0)` defect matrix `A - L * U` vanishes on every nonzero entry of `A`. -/
theorem IsNoFillILU.sub_mul_apply_eq_zero {A L U : Matrix I I R} (h : A.IsNoFillILU L U)
    {i j : I} (hij : A i j ≠ 0) : (A - L * U) i j = 0 := by simp [h.2.2.2.2.2 i j hij]

/-- Exactness criterion for `ILU(0)`: `A = L * U` if and only if no fill-in occurs outside the
sparsity pattern of `A`. -/
theorem IsNoFillILU.eq_mul_iff {A L U : Matrix I I R} (h : A.IsNoFillILU L U) :
    A = L * U ↔ ∀ i j, A i j = 0 → (L * U) i j = 0 := by
  refine ⟨fun hEq i j h0 ↦ by rw [← hEq, h0], fun hfill ↦ ?_⟩
  ext i j; by_cases hij : A i j = 0
  · rw [hij, hfill i j hij]
  · exact (h.2.2.2.2.2 i j hij).symm

/-- Defect vanishing criterion for `ILU(0)`: `A - L * U = 0` iff `(L * U) i j = 0` on every zero
entry of `A`. -/
theorem IsNoFillILU.sub_mul_eq_zero_iff {A L U : Matrix I I R} (h : A.IsNoFillILU L U) :
    A - L * U = 0 ↔ ∀ i j, A i j = 0 → (L * U) i j = 0 := by rw [sub_eq_zero, h.eq_mul_iff]

/-- **Determinant formula for `ILU(0)`**: since `L` is unit lower triangular and `U` is upper
triangular, `(L * U).det = ∏ i, U i i`. -/
theorem IsNoFillILU.det_mul {A L U : Matrix I I R} (h : A.IsNoFillILU L U) :
    (L * U).det = ∏ i : I, U i i := by
  rw [Matrix.det_mul, det_of_isLowerTriangular L h.1, det_of_isUpperTriangular h.2.1,
    Finset.prod_eq_one fun i _ ↦ h.2.2.1 i, one_mul]

/-- **Invertibility criterion for `ILU(0)`**: `L * U` is a unit if and only if every diagonal
pivot `U i i` is a unit. -/
theorem IsNoFillILU.isUnit_mul_iff {A L U : Matrix I I R} (h : A.IsNoFillILU L U) :
    IsUnit (L * U) ↔ ∀ i : I, IsUnit (U i i) := by
  rw [(L * U).isUnit_iff_isUnit_det, h.det_mul, IsUnit.prod_iff]; simp

/-- If a diagonal entry `A i i = 0`, then the corresponding `ILU(0)` pivot `U i i` vanishes. -/
theorem IsNoFillILU.diag_eq_zero_of_diag_eq_zero {A L U : Matrix I I R} (h : A.IsNoFillILU L U)
    {i : I} (hi : A i i = 0) : U i i = 0 := h.2.2.2.2.1 i i le_rfl hi

/-- If any diagonal entry of `A` vanishes, then the `ILU(0)` preconditioner `L * U` has
determinant zero. -/
theorem IsNoFillILU.det_mul_eq_zero_of_diag_eq_zero {A L U : Matrix I I R} (h : A.IsNoFillILU L U)
    (hdiag : ∃ i : I, A i i = 0) : (L * U).det = 0 := by
  rcases hdiag with ⟨i, hi⟩; rw [h.det_mul]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (h.diag_eq_zero_of_diag_eq_zero hi)

/-- **Concrete `Fin 2` positive and negative witnesses for `Matrix.IsNoFillILU`**: over any
nontrivial commutative ring, the upper unitriangular matrix admits an `ILU(0)` factorization while
the zero-diagonal swap matrix admits none (because `U 0 0 = 0` forces `(L * U) 1 0 = 0 ≠ 1`). -/
theorem exists_isNoFillILU_and_not_fin_two [Nontrivial R] :
    (∃ A L U : Matrix (Fin 2) (Fin 2) R, A.IsNoFillILU L U ∧ IsUnit (L * U)) ∧
      ∃ A : Matrix (Fin 2) (Fin 2) R, IsUnit A ∧ ∀ L U : Matrix (Fin 2) (Fin 2) R,
        ¬ A.IsNoFillILU L U := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
    refine ⟨A, 1, A, ⟨fun i j hij ↦ by change i < j at hij; simp [hij.ne],
      fun i j hji ↦ by change j < i at hji; simp [A, not_le_of_gt hji],
      fun i ↦ by simp, fun i j hji _ ↦ by simp [hji.ne'], fun _ _ _ h0 ↦ h0,
      fun i j _ ↦ by rw [Matrix.one_mul]⟩, ?_⟩
    rw [Matrix.one_mul, A.isUnit_iff_isUnit_det, det_of_isUpperTriangular
      (fun i j hji ↦ by change j < i at hji; simp [A, not_le_of_gt hji])]
    simp [A]
  · let B : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = j then 0 else 1
    refine ⟨B, isUnit_iff_exists_inv.mpr ⟨B, ?_⟩, fun L U hILU ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · have hU00 : U 0 0 = 0 := hILU.diag_eq_zero_of_diag_eq_zero (by simp [B])
      have hU10 : U 1 0 = 0 := hILU.2.1 (by decide : (0 : Fin 2) < 1)
      have hLU10 : (L * U) 1 0 = B 1 0 := hILU.2.2.2.2.2 1 0 (by simp [B])
      simp [Matrix.mul_apply, Fin.sum_univ_two, hU00, hU10, B] at hLU10

/-- **Active zero-diagonal `ILU(0)` witness on `Fin 2`**: `diag(0, 1)` admits an `ILU(0)`
factorization `(1, diag(0, 1))` with a vanishing diagonal entry and singular product `L * U`,
certifying non-vacuity of `IsNoFillILU.diag_eq_zero_of_diag_eq_zero` and
`IsNoFillILU.det_mul_eq_zero_of_diag_eq_zero`. -/
theorem exists_isNoFillILU_zero_diag_fin_two [Nontrivial R] :
    ∃ A L U : Matrix (Fin 2) (Fin 2) R,
      A.IsNoFillILU L U ∧ (∃ i : Fin 2, A i i = 0) ∧ (L * U).det = 0 ∧ A ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  have hILU : A.IsNoFillILU 1 A := by
    refine ⟨fun i j hij ↦ by change i < j at hij; simp [hij.ne],
      fun i j hji ↦ by change j < i at hji; fin_cases i <;> fin_cases j <;> simp_all [A],
      fun i ↦ by simp, fun i j hji _ ↦ by simp [hji.ne'], fun _ _ _ h0 ↦ h0,
      fun _ _ _ ↦ by rw [Matrix.one_mul]⟩
  have hdiag : ∃ i : Fin 2, A i i = 0 := ⟨0, by simp [A]⟩
  refine ⟨A, 1, A, hILU, hdiag, hILU.det_mul_eq_zero_of_diag_eq_zero hdiag, fun h0 ↦ ?_⟩
  have h11 := congr_fun (congr_fun h0 1) 1
  simp [A] at h11

/-- **Concrete `Fin 3` witness with genuine nonzero fill-in defect**: over `ℤ`, there exist
`A, L, U` satisfying `A.IsNoFillILU L U` with `IsUnit (L * U)` yet `A - L * U ≠ 0`. -/
theorem exists_isNoFillILU_ne_mul_fin_three :
    ∃ A L U : Matrix (Fin 3) (Fin 3) ℤ,
      A.IsNoFillILU L U ∧ IsUnit (L * U) ∧ A - L * U ≠ 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
    if i = j then (if i = 0 then 1 else 2) else if i = 0 ∨ j = 0 then 1 else 0
  let L : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
    if i = j then 1 else if j = 0 then 1 else 0
  let U : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 then 1 else 0
  have hILU : A.IsNoFillILU L U := by
    refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> simp [L], ?_, ?_, ?_⟩
    · intro i j hij; change i < j at hij; fin_cases i <;> fin_cases j <;> simp_all [L]
    · intro i j hji; change j < i at hji; fin_cases i <;> fin_cases j <;> simp_all [U]
    · intro i j hji h0; fin_cases i <;> fin_cases j <;> simp_all [A, L]
    · intro i j hij h0; fin_cases i <;> fin_cases j <;> simp_all [A, U]
    · intro i j hne
      fin_cases i <;> fin_cases j <;> simp_all [A, L, U, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨A, L, U, hILU, hILU.isUnit_mul_iff.mpr fun i ↦ by fin_cases i <;> simp [U], fun h0 ↦ ?_⟩
  have h12 := congr_fun (congr_fun h0 1) 2
  simp [A, L, U, Matrix.mul_apply, Fin.sum_univ_three] at h12

end NoFillILU

/-! ### Two-grid Algebraic Multigrid (AMG) Galerkin / Petrov–Galerkin correction -/

section AMGCoarseMatrix
variable {I J R : Type*} [Fintype I] [Semiring R]

/-- The Petrov–Galerkin two-grid AMG coarse-grid operator `A_c = R_op * A * P`. -/
def amgCoarseMatrix (R_op : Matrix J I R) (A : Matrix I I R) (P : Matrix I J R) : Matrix J J R :=
  R_op * A * P

/-- Definitional expansion of `Matrix.amgCoarseMatrix`. -/
theorem amgCoarseMatrix_def (R_op : Matrix J I R) (A : Matrix I I R) (P : Matrix I J R) :
    amgCoarseMatrix R_op A P = R_op * A * P := by rfl

/-- The coarse-grid operator vanishes when the restriction operator is `0`. -/
@[simp, grind =] theorem amgCoarseMatrix_zero_left (A : Matrix I I R) (P : Matrix I J R) :
    amgCoarseMatrix (0 : Matrix J I R) A P = 0 := by simp [amgCoarseMatrix_def]

/-- The coarse-grid operator vanishes when the fine-grid matrix is `0`. -/
@[simp, grind =] theorem amgCoarseMatrix_zero_mid (R_op : Matrix J I R) (P : Matrix I J R) :
    amgCoarseMatrix R_op (0 : Matrix I I R) P = 0 := by simp [amgCoarseMatrix_def]

/-- The coarse-grid operator vanishes when the prolongation operator is `0`. -/
@[simp, grind =] theorem amgCoarseMatrix_zero_right (R_op : Matrix J I R) (A : Matrix I I R) :
    amgCoarseMatrix R_op A (0 : Matrix I J R) = 0 := by simp [amgCoarseMatrix_def]

/-- For fine-grid operator `1`, the coarse-grid operator equals `R_op * P`. -/
@[simp, grind =] theorem amgCoarseMatrix_one_mid [DecidableEq I] (R_op : Matrix J I R)
    (P : Matrix I J R) : amgCoarseMatrix R_op (1 : Matrix I I R) P = R_op * P := by
  simp [amgCoarseMatrix_def]

/-- With identity restriction and prolongation on `I`, the coarse-grid operator recovers `A`. -/
@[simp, grind =] theorem amgCoarseMatrix_one_left_right [DecidableEq I] (A : Matrix I I R) :
    amgCoarseMatrix (1 : Matrix I I R) A 1 = A := by simp [amgCoarseMatrix_def]
end AMGCoarseMatrix

section AMGHermitianAndPosDef
variable {I J R : Type*} [Fintype I]

/-- **Galerkin Hermitian preservation**: if `A` is Hermitian, then the Galerkin coarse matrix
`amgCoarseMatrix Pᴴ A P = Pᴴ * A * P` is Hermitian. -/
theorem isHermitian_amgCoarseMatrix [Semiring R] [StarRing R] {A : Matrix I I R}
    (hA : A.IsHermitian) (P : Matrix I J R) : (amgCoarseMatrix Pᴴ A P).IsHermitian := by
  rw [amgCoarseMatrix_def]; exact isHermitian_conjTranspose_mul_mul P hA

/-- **Galerkin positive-definiteness preservation**: if `A` is positive definite and `P.mulVec` is
injective (full column rank), then the Galerkin coarse matrix `amgCoarseMatrix Pᴴ A P` is positive
definite. -/
theorem posDef_amgCoarseMatrix [Fintype J] [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix I I R} (hA : A.PosDef) {P : Matrix I J R} (hP : Function.Injective P.mulVec) :
    (amgCoarseMatrix Pᴴ A P).PosDef := by
  rw [amgCoarseMatrix_def]; exact hA.conjTranspose_mul_mul_same hP
end AMGHermitianAndPosDef

section AMGCorrectionAndProjection
variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq J] [CommRing R]

/-- The two-grid AMG coarse-grid correction operator
`C = P * (amgCoarseMatrix R_op A P)⁻¹ * R_op`. -/
noncomputable def amgCoarseCorrection (R_op : Matrix J I R) (A : Matrix I I R)
    (P : Matrix I J R) : Matrix I I R := P * (amgCoarseMatrix R_op A P)⁻¹ * R_op

/-- Definitional expansion of `Matrix.amgCoarseCorrection`. -/
theorem amgCoarseCorrection_def (R_op : Matrix J I R) (A : Matrix I I R) (P : Matrix I J R) :
    amgCoarseCorrection R_op A P = P * (amgCoarseMatrix R_op A P)⁻¹ * R_op := by rfl

/-- The coarse-grid correction operator vanishes when the restriction operator is `0`. -/
@[simp, grind =] theorem amgCoarseCorrection_zero_left (A : Matrix I I R) (P : Matrix I J R) :
    amgCoarseCorrection (0 : Matrix J I R) A P = 0 := by simp [amgCoarseCorrection_def]

/-- The coarse-grid correction operator vanishes when the prolongation operator is `0`. -/
@[simp, grind =] theorem amgCoarseCorrection_zero_right (R_op : Matrix J I R) (A : Matrix I I R) :
    amgCoarseCorrection R_op A (0 : Matrix I J R) = 0 := by simp [amgCoarseCorrection_def]

variable [DecidableEq I]

/-- The two-grid AMG coarse-grid error propagation operator
`E_c = 1 - amgCoarseCorrection R_op A P * A`. -/
noncomputable def amgErrorPropagation (R_op : Matrix J I R) (A : Matrix I I R)
    (P : Matrix I J R) : Matrix I I R := 1 - amgCoarseCorrection R_op A P * A

/-- Definitional expansion of `Matrix.amgErrorPropagation`. -/
theorem amgErrorPropagation_def (R_op : Matrix J I R) (A : Matrix I I R) (P : Matrix I J R) :
    amgErrorPropagation R_op A P = 1 - amgCoarseCorrection R_op A P * A := by rfl

/-- When the restriction operator is `0`, `amgErrorPropagation` reduces to `1`. -/
@[simp, grind =] theorem amgErrorPropagation_zero_left (A : Matrix I I R) (P : Matrix I J R) :
    amgErrorPropagation (0 : Matrix J I R) A P = 1 := by simp [amgErrorPropagation_def]

/-- When the fine-grid operator is `0`, `amgErrorPropagation` reduces to `1`. -/
@[simp, grind =] theorem amgErrorPropagation_zero_mid (R_op : Matrix J I R) (P : Matrix I J R) :
    amgErrorPropagation R_op (0 : Matrix I I R) P = 1 := by simp [amgErrorPropagation_def]

/-- When the prolongation operator is `0`, `amgErrorPropagation` reduces to `1`. -/
@[simp, grind =] theorem amgErrorPropagation_zero_right (R_op : Matrix J I R) (A : Matrix I I R) :
    amgErrorPropagation R_op A (0 : Matrix I J R) = 1 := by simp [amgErrorPropagation_def]

/-- **Coarse-space annihilation**: whenever `amgCoarseMatrix R_op A P` is invertible, the
coarse-grid error propagation operator annihilates the range of `P`. -/
theorem amgErrorPropagation_mul_prolongation {R_op : Matrix J I R} {A : Matrix I I R}
    {P : Matrix I J R} (hAc : IsUnit (amgCoarseMatrix R_op A P)) :
    amgErrorPropagation R_op A P * P = 0 := by
  have hdet := (amgCoarseMatrix R_op A P).isUnit_iff_isUnit_det.mp hAc
  rw [amgErrorPropagation_def, Matrix.sub_mul, Matrix.one_mul, amgCoarseCorrection_def]
  have hprod : P * (amgCoarseMatrix R_op A P)⁻¹ * R_op * A * P = P := by
    calc P * (amgCoarseMatrix R_op A P)⁻¹ * R_op * A * P
      _ = P * ((amgCoarseMatrix R_op A P)⁻¹ * (R_op * A * P)) := by simp only [Matrix.mul_assoc]
      _ = P * ((amgCoarseMatrix R_op A P)⁻¹ * amgCoarseMatrix R_op A P) := by
            rw [amgCoarseMatrix_def]
      _ = P * (1 : Matrix J J R) := by rw [nonsing_inv_mul _ hdet]
      _ = P := Matrix.mul_one P
  rw [hprod, sub_self]

/-- **Projection idempotence**: whenever `amgCoarseMatrix R_op A P` is invertible,
`amgErrorPropagation R_op A P` is an idempotent projection. -/
theorem amgErrorPropagation_mul_self {R_op : Matrix J I R} {A : Matrix I I R} {P : Matrix I J R}
    (hAc : IsUnit (amgCoarseMatrix R_op A P)) :
    amgErrorPropagation R_op A P * amgErrorPropagation R_op A P =
      amgErrorPropagation R_op A P := by
  have hEP : amgErrorPropagation R_op A P * P = 0 := amgErrorPropagation_mul_prolongation hAc
  nth_rw 2 [amgErrorPropagation_def]
  rw [amgCoarseCorrection_def, Matrix.mul_sub, Matrix.mul_one,
    show amgErrorPropagation R_op A P * (P * (amgCoarseMatrix R_op A P)⁻¹ * R_op * A) =
      (amgErrorPropagation R_op A P * P) * ((amgCoarseMatrix R_op A P)⁻¹ * R_op * A) by
      simp only [Matrix.mul_assoc], hEP, Matrix.zero_mul, sub_zero]

/-- **Petrov–Galerkin residual orthogonality**: whenever `amgCoarseMatrix R_op A P` is invertible,
the coarse-grid restricted residual of every post-correction error vanishes:
`R_op * A * amgErrorPropagation R_op A P = 0`. -/
theorem restriction_mul_mul_amgErrorPropagation {R_op : Matrix J I R} {A : Matrix I I R}
    {P : Matrix I J R} (hAc : IsUnit (amgCoarseMatrix R_op A P)) :
    R_op * A * amgErrorPropagation R_op A P = 0 := by
  have hdet := (amgCoarseMatrix R_op A P).isUnit_iff_isUnit_det.mp hAc
  rw [amgErrorPropagation_def, Matrix.mul_sub, Matrix.mul_one, amgCoarseCorrection_def]
  have hprod : R_op * A * (P * (amgCoarseMatrix R_op A P)⁻¹ * R_op * A) = R_op * A := by
    calc R_op * A * (P * (amgCoarseMatrix R_op A P)⁻¹ * R_op * A)
      _ = ((R_op * A * P) * (amgCoarseMatrix R_op A P)⁻¹) * (R_op * A) := by
            simp only [Matrix.mul_assoc]
      _ = (amgCoarseMatrix R_op A P * (amgCoarseMatrix R_op A P)⁻¹) * (R_op * A) := by
            rw [amgCoarseMatrix_def]
      _ = (1 : Matrix J J R) * (R_op * A) := by rw [mul_nonsing_inv _ hdet]
      _ = R_op * A := Matrix.one_mul _
  rw [hprod, sub_self]

end AMGCorrectionAndProjection

section AMGEnergy
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- **Galerkin `A`-orthogonal energy Pythagorean identity**: for Hermitian `A` with invertible
Galerkin coarse matrix `Pᴴ * A * P`, the fine-grid energy `eᴴ A e` splits orthogonally into the
propagated-error energy `(E_c e)ᴴ A (E_c e)` plus the coarse-correction energy
`((C A) e)ᴴ A ((C A) e)`. -/
theorem amgErrorPropagation_energy_pythagorean {R : Type*} [CommRing R] [StarRing R]
    {A : Matrix I I R} (hA : A.IsHermitian) {P : Matrix I J R}
    (hAc : IsUnit (amgCoarseMatrix Pᴴ A P)) (e : I → R) :
    let E := amgErrorPropagation Pᴴ A P
    let Q := amgCoarseCorrection Pᴴ A P * A
    star e ⬝ᵥ (A *ᵥ e) = star (E *ᵥ e) ⬝ᵥ (A *ᵥ (E *ᵥ e)) +
      star (Q *ᵥ e) ⬝ᵥ (A *ᵥ (Q *ᵥ e)) := by
  dsimp only
  set E := amgErrorPropagation Pᴴ A P
  set Q := amgCoarseCorrection Pᴴ A P * A
  have heq : e = E *ᵥ e + Q *ᵥ e := by
    rw [← add_mulVec, show E + Q = 1 by simp [E, Q, amgErrorPropagation_def], one_mulVec]
  have horth1 : star (Q *ᵥ e) ⬝ᵥ (A *ᵥ (E *ᵥ e)) = 0 := by
    let u : J → R := (amgCoarseMatrix Pᴴ A P)⁻¹ *ᵥ (Pᴴ *ᵥ (A *ᵥ e))
    have hQe : Q *ᵥ e = P *ᵥ u := by
      simp only [Q, u, amgCoarseCorrection_def, mulVec_mulVec, Matrix.mul_assoc]
    rw [hQe, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec,
      restriction_mul_mul_amgErrorPropagation hAc, zero_mulVec, dotProduct_zero]
  have horth2 : star (E *ᵥ e) ⬝ᵥ (A *ᵥ (Q *ᵥ e)) = 0 := by
    rw [← hA.star_dotProduct_mulVec_comm (Q *ᵥ e) (E *ᵥ e), horth1, star_zero]
  conv_lhs => rw [heq]
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2,
    add_zero, zero_add]

/-- **Galerkin `A`-energy contraction (ordered star-field form)**: when `A` is positive definite
and `P.mulVec` is injective, the Galerkin coarse-grid error propagation operator does not increase
the `A`-energy quadratic form `eᴴ A e`. -/
theorem amgErrorPropagation_energy_le {K : Type*} [Field K] [PartialOrder K] [StarRing K]
    [IsOrderedAddMonoid K] {A : Matrix I I K} (hA : A.PosDef) {P : Matrix I J K}
    (hP : Function.Injective P.mulVec) (e : I → K) :
    star (amgErrorPropagation Pᴴ A P *ᵥ e) ⬝ᵥ (A *ᵥ (amgErrorPropagation Pᴴ A P *ᵥ e)) ≤
      star e ⬝ᵥ (A *ᵥ e) := by
  have hAc : IsUnit (amgCoarseMatrix Pᴴ A P) := (posDef_amgCoarseMatrix hA hP).isUnit
  rw [amgErrorPropagation_energy_pythagorean hA.isHermitian hAc e]
  exact le_add_of_nonneg_right (hA.posSemidef.dotProduct_mulVec_nonneg _)

open scoped ComplexOrder in
/-- **Galerkin `A`-energy contraction (real-part form over `RCLike`)**: when `A` is positive
definite and `P.mulVec` is injective over `𝕜` (`ℝ` or `ℂ`),
`RCLike.re ((E_c e)ᴴ A (E_c e)) ≤ RCLike.re (eᴴ A e)`. -/
theorem amgErrorPropagation_energy_re_le {𝕜 : Type*} [RCLike 𝕜] {A : Matrix I I 𝕜}
    (hA : A.PosDef) {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec) (e : I → 𝕜) :
    RCLike.re (star (amgErrorPropagation Pᴴ A P *ᵥ e) ⬝ᵥ
        (A *ᵥ (amgErrorPropagation Pᴴ A P *ᵥ e))) ≤
      RCLike.re (star e ⬝ᵥ (A *ᵥ e)) :=
  (RCLike.le_iff_re_im.mp (amgErrorPropagation_energy_le hA hP e)).1

/-- **Nontrivial two-grid AMG witness on `Fin 2` → `Fin 1`**: over `ℝ`, constant prolongation
`P = (1, 1)ᵀ` with `A = 1` produces a positive-definite `1 × 1` Galerkin coarse matrix, an
idempotent nontrivial error propagator `E ≠ 0` annihilating `P`, and strict energy contraction on
the coarse mode `e = (1, 1)`. -/
theorem exists_amgTwoGrid_nontrivial_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ Function.Injective P.mulVec ∧
        (amgCoarseMatrix Pᴴ A P).PosDef ∧
        amgErrorPropagation Pᴴ A P * P = 0 ∧
        amgErrorPropagation Pᴴ A P * amgErrorPropagation Pᴴ A P = amgErrorPropagation Pᴴ A P ∧
        amgErrorPropagation Pᴴ A P ≠ 0 ∧
        ∃ e : Fin 2 → ℝ,
          star (amgErrorPropagation Pᴴ A P *ᵥ e) ⬝ᵥ (A *ᵥ (amgErrorPropagation Pᴴ A P *ᵥ e)) <
            star e ⬝ᵥ (A *ᵥ e) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hA : A.PosDef := PosDef.of_dotProduct_mulVec_pos isHermitian_one fun x hx ↦ by
    rw [one_mulVec, dotProduct, Fin.sum_univ_two]; simp only [star_trivial]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1)]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (x 0)]
  have hP : Function.Injective P.mulVec := fun u v huv ↦ by
    ext j; fin_cases j; simpa [P, mulVec, dotProduct] using congr_fun huv 0
  have hAc_pd : (amgCoarseMatrix Pᴴ A P).PosDef := posDef_amgCoarseMatrix hA hP
  have hAc : IsUnit (amgCoarseMatrix Pᴴ A P) := hAc_pd.isUnit
  have hAc_eq : amgCoarseMatrix Pᴴ A P = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [amgCoarseMatrix_def, A, P, Matrix.mul_apply]
  have hAc_inv : (amgCoarseMatrix Pᴴ A P)⁻¹ = Matrix.of fun _ _ ↦ (2⁻¹ : ℝ) :=
    Matrix.inv_eq_right_inv <| by
      rw [hAc_eq]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hE_ne : amgErrorPropagation Pᴴ A P ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp only [amgErrorPropagation_def, amgCoarseCorrection_def, hAc_inv, A, P, Matrix.mul_one,
      Matrix.sub_apply, Matrix.one_apply_eq, Matrix.zero_apply, Matrix.mul_apply,
      conjTranspose_apply, Matrix.of_apply, star_one, Fin.sum_univ_one] at h00
    norm_num at h00
  refine ⟨A, P, hA, hP, hAc_pd, amgErrorPropagation_mul_prolongation hAc,
    amgErrorPropagation_mul_self hAc, hE_ne, ![1, 1], ?_⟩
  have hEPv : amgErrorPropagation Pᴴ A P *ᵥ ![1, 1] = 0 := by
    have hPv : (![1, 1] : Fin 2 → ℝ) = P *ᵥ ![1] := by
      ext i; fin_cases i <;> simp [P, mulVec, dotProduct]
    rw [hPv, mulVec_mulVec, amgErrorPropagation_mul_prolongation hAc, zero_mulVec]
  rw [hEPv, mulVec_zero, dotProduct_zero]
  exact hA.dotProduct_mulVec_pos (by intro h0; simpa using congr_fun h0 0)

end AMGEnergy

/-! ### Stationary splitting preconditioning bridge (`Splitting.lean`) -/

section SplittingPreconditioningBridge

section CommRing
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- **Residual-preconditioning form of stationary splittings**: for any nonsingular matrix
splitting `A = M - N`, one stationary iteration step equals `x + M⁻¹ *ᵥ (b - A *ᵥ x)`. -/
theorem splittingStep_eq_add_inv_mulVec_sub {A M N : Matrix I I R}
    (hsplit : A.IsMatrixSplitting M N) (b x : I → R) :
    splittingStep M N b x = x + M⁻¹ *ᵥ (b - A *ᵥ x) := by
  have hMx : M⁻¹ *ᵥ (M *ᵥ x) = x := by
    rw [mulVec_mulVec, nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hsplit.isUnit), one_mulVec]
  rw [splittingStep_def, hsplit.eq_sub, sub_mulVec, mulVec_sub, mulVec_sub, hMx, mulVec_add]
  ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

end CommRing

section FieldSchemes
variable {I K : Type*} [LinearOrder I] [Fintype I] [Field K]

/-- **Jacobi residual-preconditioning step**: when every diagonal entry of `A` is nonzero, the
Jacobi splitting step equals `x + A.diagPart⁻¹ *ᵥ (b - A *ᵥ x)`. -/
theorem splittingStep_jacobi {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) (b x : I → K) :
    splittingStep A.diagPart (A.diagPart - A) b x = x + A.diagPart⁻¹ *ᵥ (b - A *ᵥ x) :=
  splittingStep_eq_add_inv_mulVec_sub (isMatrixSplitting_jacobi hdiag) b x

/-- **Gauss–Seidel residual-preconditioning step**: when every diagonal entry of `A` is nonzero,
the forward Gauss–Seidel step equals `x + (D - L)⁻¹ *ᵥ (b - A *ᵥ x)`. -/
theorem splittingStep_gaussSeidel {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) (b x : I → K) :
    splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x =
      x + (A.diagPart - A.strictLowerNegPart)⁻¹ *ᵥ (b - A *ᵥ x) :=
  splittingStep_eq_add_inv_mulVec_sub (isMatrixSplitting_gaussSeidel hdiag) b x

/-- **SOR residual-preconditioning step**: when every diagonal entry of `A` is nonzero and `ω ≠ 0`,
the SOR splitting step equals `x + (A.sorM ω)⁻¹ *ᵥ (b - A *ᵥ x)`. -/
theorem splittingStep_sor {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) {ω : K} (hω : ω ≠ 0)
    (b x : I → K) :
    splittingStep (A.sorM ω) (A.sorN ω) b x = x + (A.sorM ω)⁻¹ *ᵥ (b - A *ᵥ x) :=
  splittingStep_eq_add_inv_mulVec_sub (isMatrixSplitting_sor hdiag hω) b x

/-- **Zero-diagonal singularity counterexample**: over any field `K`, the invertible `2 × 2` swap
matrix `A = of (fun i j ↦ if i = j then 0 else 1)` has zero diagonal and singular Jacobi,
Gauss–Seidel, and SOR preconditioners for every `ω : K`. -/
theorem exists_isUnit_zero_diag_not_isUnit_splitting_preconditioners :
    ∃ A : Matrix (Fin 2) (Fin 2) K,
      IsUnit A ∧ (∀ i : Fin 2, A i i = 0) ∧
        ¬ IsUnit A.diagPart ∧
        ¬ IsUnit (A.diagPart - A.strictLowerNegPart) ∧
        ∀ ω : K, ¬ IsUnit (A.sorM ω) := by
  let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hdiag0 : ∀ i : Fin 2, A i i = 0 := fun i ↦ by simp [A]
  have hA_unit : IsUnit A := isUnit_iff_exists_inv.mpr ⟨A, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hsor_not : ∀ ω : K, ¬ IsUnit (A.sorM ω) := fun ω hunit ↦ by
    have hdet_unit : IsUnit (A.sorM ω).det := (A.sorM ω).isUnit_iff_isUnit_det.mp hunit
    have hlow : (A.sorM ω).IsLowerTriangular := fun i j hij ↦ by
      change i < j at hij; simp [sorM_def, hij.ne, not_lt_of_gt hij]
    have hdet0 : (A.sorM ω).det = 0 := by
      rw [det_of_isLowerTriangular (A.sorM ω) hlow]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (by simp [sorM_def, hdiag0 0])
    rw [hdet0] at hdet_unit; exact not_isUnit_zero hdet_unit
  refine ⟨A, hA_unit, hdiag0, ?_, ?_, hsor_not⟩
  · rw [isUnit_diagPart_iff]; push Not; exact ⟨0, hdiag0 0⟩
  · simpa [sorM_one] using hsor_not 1

end FieldSchemes
end SplittingPreconditioningBridge

end Matrix
