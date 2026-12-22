module

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Basic
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Connected
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Continuity

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Canonical Rectangular Matrix Polar Factors and Hermitian Matrix Sign Functions

This module defines the canonical polar factor `PaperLib.Matrix.polarFactor` of a rectangular
matrix $A \in M_{m \times n}(\mathbb{K})$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
(`[RCLike 𝕜]`) by transporting `LinearMap.polarFactor` across `Matrix.toEuclideanLin`, and
establishes its uniqueness characterization, algebraic and involutive laws, partial-isometry
projections, spectral and Frobenius norm identities, invertible specialization to
`Units.polarUnitary`, compact SVD formula, and equivalence on Hermitian matrices with the
continuous functional calculus matrix sign function `cfc Real.sign B`.

## Main definitions

* `PaperLib.Matrix.polarFactor`: canonical polar factor of a rectangular matrix
  $A \in M_{m \times n}(\mathbb{K})$.
* `PaperLib.Matrix.instNonUnitalContinuousFunctionalCalculusMatrix`: non-unital real continuous
  functional calculus on `Matrix m m 𝕜` without `[DecidableEq m]`.

## Main results

* `PaperLib.Matrix.polarFactor_def`, `PaperLib.Matrix.toEuclideanLin_polarFactor`,
  `PaperLib.Matrix.toEuclideanLin_sqrt_conjTranspose_mul_self`,
  `PaperLib.Matrix.toEuclideanLin_sqrt_mul_conjTranspose_self`,
  `PaperLib.Matrix.eq_polarFactor_iff`, `PaperLib.Matrix.eq_polarFactor`: bridge between matrix
  continuous-functional-calculus square roots and `LinearMap.operatorAbs`, and modulus-plus-kernel
  uniqueness characterization.
* `PaperLib.Matrix.polarFactor_zero`, `PaperLib.Matrix.polarFactor_one`,
  `PaperLib.Matrix.polarFactor_conjTranspose`, `PaperLib.Matrix.polarFactor_transpose`,
  `PaperLib.Matrix.polarFactor_neg`, `PaperLib.Matrix.polarFactor_smul_of_pos`,
  `PaperLib.Matrix.polarFactor_real_smul_of_pos`: algebraic equivariance and positive scaling laws.
* `PaperLib.Matrix.polarFactor_mul_sqrt_conjTranspose_mul_self`,
  `PaperLib.Matrix.sqrt_mul_conjTranspose_self_mul_polarFactor`,
  `PaperLib.Matrix.conjTranspose_polarFactor_mul_self_eq_sqrt`,
  `PaperLib.Matrix.mul_conjTranspose_polarFactor_eq_sqrt`,
  `PaperLib.Matrix.polarFactor_mul_sqrt_transpose_mul_self`,
  `PaperLib.Matrix.sqrt_mul_transpose_self_mul_polarFactor`,
  `PaperLib.Matrix.transpose_polarFactor_mul_self_eq_sqrt`,
  `PaperLib.Matrix.mul_transpose_polarFactor_eq_sqrt`: right and left polar decompositions and
  modulus recovery identities without requiring `[DecidableEq m]`, together with real transpose
  specializations.
* `PaperLib.Matrix.polarFactor_mul_conjTranspose_mul_polarFactor`,
  `PaperLib.Matrix.polarFactor_polarFactor`, `PaperLib.Matrix.rank_polarFactor`,
  `PaperLib.Matrix.isHermitian_conjTranspose_polarFactor_mul_self`,
  `PaperLib.Matrix.conjTranspose_polarFactor_mul_self_mul_self`,
  `PaperLib.Matrix.toEuclideanLin_conjTranspose_polarFactor_mul_self`,
  `PaperLib.Matrix.toEuclideanLin_polarFactor_mul_conjTranspose_self`: partial-isometry triple
  product, idempotence of `PaperLib.Matrix.polarFactor`, rank preservation, and initial and final
  orthogonal projections.
* `PaperLib.Matrix.l2_opNorm_polarFactor_le_one`, `PaperLib.Matrix.l2_opNorm_polarFactor_eq_one`,
  `PaperLib.Matrix.frobenius_norm_polarFactor_sq`: Euclidean operator norm and squared Frobenius
  norm identities.
* `PaperLib.Matrix.conjTranspose_polarFactor_mul_self_of_isUnit`,
  `PaperLib.Matrix.polarFactor_mul_conjTranspose_self_of_isUnit`,
  `PaperLib.Matrix.polarFactor_mem_unitaryGroup_of_isUnit`,
  `PaperLib.Matrix.polarFactor_coe_generalLinearGroup`: unitary characterization on nonsingular
  square matrices and compatibility with `Units.polarUnitary`.
* `PaperLib.Matrix.polarFactor_eq_of_svd`,
  `PaperLib.Matrix.polarFactor_eq_mul_conjTranspose_of_svd_pos`,
  `PaperLib.Matrix.polarFactor_eq_of_real_svd`,
  `PaperLib.Matrix.polarFactor_eq_mul_transpose_of_real_svd_pos`,
  `PaperLib.Matrix.CompactSVD.IsCompactSVD.polarFactor_eq`: decomposition-independent compact SVD
  formulas.
* `PaperLib.Matrix.IsHermitian.polarFactor_eq_cfc_sign`,
  `PaperLib.Matrix.IsSymm.polarFactor_eq_cfc_sign`, `PaperLib.Matrix.polarFactor_diagonal_ofReal`,
  `PaperLib.Matrix.polarFactor_diagonal_real`,
  `PaperLib.Matrix.IsHermitian.isHermitian_polarFactor`,
  `PaperLib.Matrix.IsSymm.isSymm_polarFactor`, `PaperLib.Matrix.IsHermitian.commute_polarFactor`,
  `PaperLib.Matrix.IsHermitian.polarFactor_pow_three`,
  `PaperLib.Matrix.IsHermitian.sqrt_conjTranspose_mul_self_eq_cfc_abs`,
  `PaperLib.Matrix.IsHermitian.sqrt_sq_eq_cfc_abs`,
  `PaperLib.Matrix.IsHermitian.polarFactor_mul_cfc_abs`,
  `PaperLib.Matrix.IsHermitian.cfc_abs_mul_polarFactor`,
  `PaperLib.Matrix.IsHermitian.polarFactor_mul_self_eq_cfc_abs`,
  `PaperLib.Matrix.IsHermitian.mul_polarFactor_eq_cfc_abs`,
  `PaperLib.Matrix.IsHermitian.polarFactor_sq_eq_cfc_indicator`,
  `PaperLib.Matrix.IsHermitian.toEuclideanLin_polarFactor_sq`,
  `PaperLib.Matrix.IsHermitian.polarFactor_sq_of_isUnit`: equivalence of the Hermitian polar factor
  with `cfc Real.sign`, diagonal formulas, modulus identities, and spectral range-projection square.
* `PaperLib.Matrix.polarFactor_diag_two_neg_three_fin_two`,
  `PaperLib.Matrix.polarFactor_diag_two_zero_fin_two`,
  `PaperLib.Matrix.rank_diag_two_zero_fin_two`: explicit `Fin 2` indefinite and rank-deficient
  witnesses.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  DOI `10.1137/1.9780898717778`.
* N. J. Higham, *Computing the Polar Decomposition—with Applications*, SIAM J. Sci. Statist.
  Comput. 7 (1986), no. 4, 1160–1174, DOI `10.1137/0907079`.
* C. Kenney and A. J. Laub, *On Scaling Newton's Method for Polar Decomposition and the Matrix
  Sign Function*, SIAM J. Matrix Anal. Appl. 13 (1992), no. 3, 688–706,
  DOI `10.1137/0613044`.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997,
  DOI `10.1137/1.9781611971446`.
* Stephen Becker, *Singular value soft-thresholding via the polar decomposition*,
  arXiv:2607.22484 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Canonical Rectangular Polar Factor and Operator Modulus Bridge -/

section Definition

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The canonical polar factor $\mathrm{polar}(A) \in M_{m \times n}(\mathbb{K})$ of a rectangular
matrix $A$, defined as the matrix in the standard Euclidean bases of the canonical operator polar
factor `A.toEuclideanLin.polarFactor`. -/
noncomputable def polarFactor (A : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  toEuclideanLin.symm A.toEuclideanLin.polarFactor

/-- Definitional expansion of `PaperLib.Matrix.polarFactor` via `Matrix.toEuclideanLin`. -/
theorem polarFactor_def (A : Matrix m n 𝕜) :
    polarFactor A = toEuclideanLin.symm A.toEuclideanLin.polarFactor := by
  rfl

/-- The Euclidean linear map induced by `polarFactor A` is `A.toEuclideanLin.polarFactor`. -/
@[simp, grind =]
theorem toEuclideanLin_polarFactor (A : Matrix m n 𝕜) :
    (polarFactor A).toEuclideanLin = A.toEuclideanLin.polarFactor := by
  rw [polarFactor_def]
  exact toEuclideanLin.apply_symm_apply _

/-- The Euclidean linear map of the positive semidefinite matrix square root `(Aᴴ * A)^{1/2}`
coincides with the finite-dimensional operator modulus `A.toEuclideanLin.operatorAbs`. -/
theorem toEuclideanLin_sqrt_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    (CFC.sqrt (Aᴴ * A)).toEuclideanLin = A.toEuclideanLin.operatorAbs := by
  classical
  have hpos : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
    _root_.Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  refine (_root_.Matrix.isPositive_toEuclideanLin_iff.mpr hpos).eq_operatorAbs ?_
  rw [toEuclideanLin, ← toLpLin_mul_same,
    CFC.sqrt_mul_sqrt_self (Aᴴ * A) (posSemidef_conjTranspose_mul_self A).nonneg,
    toLpLin_mul_same]
  change Aᴴ.toEuclideanLin ∘ₗ A.toEuclideanLin = A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin
  rw [toEuclideanLin_conjTranspose_eq_adjoint]

/-- The Euclidean linear map of the left Gram square root `(A * Aᴴ)^{1/2}` coincides with the
operator modulus `A.toEuclideanLin.adjoint.operatorAbs` of the adjoint. -/
theorem toEuclideanLin_sqrt_mul_conjTranspose_self [DecidableEq m] (A : Matrix m n 𝕜) :
    (CFC.sqrt (A * Aᴴ)).toEuclideanLin = A.toEuclideanLin.adjoint.operatorAbs := by
  simpa only [conjTranspose_conjTranspose, toEuclideanLin_conjTranspose_eq_adjoint] using
    toEuclideanLin_sqrt_conjTranspose_mul_self Aᴴ

/-- Matrix uniqueness characterization of `PaperLib.Matrix.polarFactor`: a matrix `P` equals
`polarFactor A` if and only if `P * CFC.sqrt (Aᴴ * A) = A` and `P *ᵥ x = 0` whenever
`A *ᵥ x = 0`. -/
theorem eq_polarFactor_iff {A P : Matrix m n 𝕜} :
    P = polarFactor A ↔
      P * CFC.sqrt (Aᴴ * A) = A ∧ ∀ x : n → 𝕜, A *ᵥ x = 0 → P *ᵥ x = 0 := by
  rw [← toEuclideanLin.injective.eq_iff, toEuclideanLin_polarFactor,
    A.toEuclideanLin.eq_polarFactor_iff, ← toEuclideanLin_sqrt_conjTranspose_mul_self]
  have hmul :
      P.toEuclideanLin ∘ₗ (CFC.sqrt (Aᴴ * A)).toEuclideanLin = A.toEuclideanLin ↔
        P * CFC.sqrt (Aᴴ * A) = A := by
    rw [← toEuclideanLin.injective.eq_iff]
    change P.toEuclideanLin ∘ₗ (CFC.sqrt (Aᴴ * A)).toEuclideanLin = A.toEuclideanLin ↔
      (P * CFC.sqrt (Aᴴ * A)).toEuclideanLin = A.toEuclideanLin
    rw [toEuclideanLin, toLpLin_mul_same]
  rw [hmul]
  refine and_congr_right' ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx' : WithLp.toLp 2 x ∈ LinearMap.ker A.toEuclideanLin := by
      rw [LinearMap.mem_ker, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, hx, WithLp.toLp_zero]
    have hPx := congrArg WithLp.ofLp (h (WithLp.toLp 2 x) hx')
    simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hPx
  · rw [LinearMap.mem_ker] at hx
    have hx' : A *ᵥ x.ofLp = 0 := by
      simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_zero] using congrArg WithLp.ofLp hx
    rw [toEuclideanLin, toLpLin_apply, h x.ofLp hx', WithLp.toLp_zero]

/-- If `P * CFC.sqrt (Aᴴ * A) = A` and `P` vanishes on the nullspace of `A`, then
`P = polarFactor A`. -/
theorem eq_polarFactor {A P : Matrix m n 𝕜} (hP : P * CFC.sqrt (Aᴴ * A) = A)
    (hker : ∀ x : n → 𝕜, A *ᵥ x = 0 → P *ᵥ x = 0) :
    P = polarFactor A :=
  eq_polarFactor_iff.mpr ⟨hP, hker⟩

end Definition

/-! ### 2. Algebraic, Involutive, Partial-Isometry, Norm, and Invertible Properties -/

section BasicProperties

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The canonical polar factor of the zero matrix is zero. -/
@[simp, grind =]
theorem polarFactor_zero : polarFactor (0 : Matrix m n 𝕜) = 0 := by
  rw [polarFactor_def, map_zero, LinearMap.polarFactor_zero, map_zero]

/-- The canonical polar factor of the square identity matrix is the identity matrix. -/
@[simp, grind =]
theorem polarFactor_one : polarFactor (1 : Matrix n n 𝕜) = 1 := by
  symm
  refine eq_polarFactor ?_ fun _ hx ↦ hx
  rw [conjTranspose_one, _root_.Matrix.mul_one, CFC.sqrt_one, _root_.Matrix.mul_one]

/-- Right polar decomposition `polarFactor A * (Aᴴ * A)^{1/2} = A`. -/
@[simp]
theorem polarFactor_mul_sqrt_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    polarFactor A * CFC.sqrt (Aᴴ * A) = A :=
  (eq_polarFactor_iff.mp rfl).1

/-- The canonical polar factor commutes with conjugate transposition:
`polarFactor Aᴴ = (polarFactor A)ᴴ`. -/
@[simp, grind =]
theorem polarFactor_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) :
    polarFactor Aᴴ = (polarFactor A)ᴴ := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_polarFactor, toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.polarFactor_adjoint,
    toEuclideanLin_polarFactor]

/-- Over `ℝ`, the canonical polar factor commutes with matrix transposition:
`polarFactor Aᵀ = (polarFactor A)ᵀ`. -/
@[simp, grind =]
theorem polarFactor_transpose [DecidableEq m] (A : Matrix m n ℝ) :
    polarFactor Aᵀ = (polarFactor A)ᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using polarFactor_conjTranspose A

/-- The canonical polar factor is odd: `polarFactor (-A) = -polarFactor A`. -/
@[simp, grind =]
theorem polarFactor_neg (A : Matrix m n 𝕜) : polarFactor (-A) = -polarFactor A := by
  have hkerA : ∀ x : n → 𝕜, A *ᵥ x = 0 → polarFactor A *ᵥ x = 0 :=
    (eq_polarFactor_iff.mp rfl).2
  symm
  refine eq_polarFactor ?_ fun x hx ↦ ?_
  · have hneg : (-A)ᴴ * (-A) = Aᴴ * A := by
      rw [_root_.Matrix.conjTranspose_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg, neg_neg]
    rw [hneg, _root_.Matrix.neg_mul, polarFactor_mul_sqrt_conjTranspose_mul_self]
  · rw [neg_mulVec, neg_eq_zero] at hx ⊢
    exact hkerA x hx

/-- Scaling a matrix by a strictly positive real scalar `c > 0` (embedded in `𝕜`) leaves its
canonical polar factor unchanged. -/
theorem polarFactor_smul_of_pos {c : ℝ} (hc : 0 < c) (A : Matrix m n 𝕜) :
    polarFactor ((c : 𝕜) • A) = polarFactor A := by
  have hc_ne : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc.ne'
  have hkerA : ∀ x : n → 𝕜, A *ᵥ x = 0 → polarFactor A *ᵥ x = 0 :=
    (eq_polarFactor_iff.mp rfl).2
  have hgram : ((c : 𝕜) • A)ᴴ * ((c : 𝕜) • A) = (c * c) • (Aᴴ * A) := by
    rw [conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, _root_.Matrix.smul_mul,
      _root_.Matrix.mul_smul, smul_smul, ← RCLike.ofReal_mul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hsqrt :
      CFC.sqrt (((c : 𝕜) • A)ᴴ * ((c : 𝕜) • A)) = (c : 𝕜) • CFC.sqrt (Aᴴ * A) := by
    rw [hgram, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    refine CFC.sqrt_unique ?_ (smul_nonneg hc.le (CFC.sqrt_nonneg (Aᴴ * A)))
    rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul,
      CFC.sqrt_mul_sqrt_self (Aᴴ * A) (posSemidef_conjTranspose_mul_self A).nonneg]
  symm
  refine eq_polarFactor ?_ fun x hx ↦ ?_
  · rw [hsqrt, _root_.Matrix.mul_smul, polarFactor_mul_sqrt_conjTranspose_mul_self]
  · rw [_root_.Matrix.smul_mulVec, smul_eq_zero] at hx
    exact hkerA x (hx.resolve_left hc_ne)

/-- Scaling a matrix by a strictly positive real scalar `c > 0` via the `ℝ`-module action leaves
its canonical polar factor unchanged. -/
theorem polarFactor_real_smul_of_pos {c : ℝ} (hc : 0 < c) (A : Matrix m n 𝕜) :
    polarFactor (c • A) = polarFactor A := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), polarFactor_smul_of_pos hc]

/-- Non-unital real continuous functional calculus on `Matrix m m 𝕜` without `[DecidableEq m]`;
because `NonUnitalContinuousFunctionalCalculus` is `Prop`-valued and none of its data parameters on
`Matrix m m 𝕜` depend on `[DecidableEq m]`, this is definitionally compatible with the unital
instance whenever `[DecidableEq m]` is present. -/
scoped instance instNonUnitalContinuousFunctionalCalculusMatrix :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m 𝕜) IsSelfAdjoint := by
  classical
  infer_instance

/-- Left polar decomposition `(A * Aᴴ)^{1/2} * polarFactor A = A`. -/
@[simp]
theorem sqrt_mul_conjTranspose_self_mul_polarFactor (A : Matrix m n 𝕜) :
    CFC.sqrt (A * Aᴴ) * polarFactor A = A := by
  classical
  apply toEuclideanLin.injective
  change (CFC.sqrt (A * Aᴴ) * polarFactor A).toEuclideanLin = A.toEuclideanLin
  rw [toEuclideanLin, toLpLin_mul_same]
  change (CFC.sqrt (A * Aᴴ)).toEuclideanLin ∘ₗ (polarFactor A).toEuclideanLin = A.toEuclideanLin
  rw [toEuclideanLin_sqrt_mul_conjTranspose_self, toEuclideanLin_polarFactor,
    LinearMap.operatorAbs_adjoint_comp_polarFactor]

/-- Right modulus recovery `(polarFactor A)ᴴ * A = (Aᴴ * A)^{1/2}`. -/
theorem conjTranspose_polarFactor_mul_self_eq_sqrt (A : Matrix m n 𝕜) :
    (polarFactor A)ᴴ * A = CFC.sqrt (Aᴴ * A) := by
  classical
  apply toEuclideanLin.injective
  rw [toEuclideanLin_sqrt_conjTranspose_mul_self]
  change ((polarFactor A)ᴴ * A).toEuclideanLin = A.toEuclideanLin.operatorAbs
  rw [toEuclideanLin, toLpLin_mul_same]
  change (polarFactor A)ᴴ.toEuclideanLin ∘ₗ A.toEuclideanLin = A.toEuclideanLin.operatorAbs
  rw [toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_polarFactor,
    LinearMap.adjoint_polarFactor_comp]

/-- Left modulus recovery `A * (polarFactor A)ᴴ = (A * Aᴴ)^{1/2}`. -/
theorem mul_conjTranspose_polarFactor_eq_sqrt (A : Matrix m n 𝕜) :
    A * (polarFactor A)ᴴ = CFC.sqrt (A * Aᴴ) := by
  classical
  apply toEuclideanLin.injective
  rw [toEuclideanLin_sqrt_mul_conjTranspose_self]
  change (A * (polarFactor A)ᴴ).toEuclideanLin = A.toEuclideanLin.adjoint.operatorAbs
  rw [toEuclideanLin, toLpLin_mul_same]
  change A.toEuclideanLin ∘ₗ (polarFactor A)ᴴ.toEuclideanLin = A.toEuclideanLin.adjoint.operatorAbs
  rw [toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_polarFactor,
    ← LinearMap.operatorAbs_adjoint]

/-- Over `ℝ`, right polar decomposition `polarFactor A * (Aᵀ * A)^{1/2} = A`. -/
theorem polarFactor_mul_sqrt_transpose_mul_self (A : Matrix m n ℝ) :
    polarFactor A * CFC.sqrt (Aᵀ * A) = A := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    polarFactor_mul_sqrt_conjTranspose_mul_self A

/-- Over `ℝ`, left polar decomposition `(A * Aᵀ)^{1/2} * polarFactor A = A`. -/
theorem sqrt_mul_transpose_self_mul_polarFactor (A : Matrix m n ℝ) :
    CFC.sqrt (A * Aᵀ) * polarFactor A = A := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    sqrt_mul_conjTranspose_self_mul_polarFactor A

/-- Over `ℝ`, right modulus recovery `(polarFactor A)ᵀ * A = (Aᵀ * A)^{1/2}`. -/
theorem transpose_polarFactor_mul_self_eq_sqrt (A : Matrix m n ℝ) :
    (polarFactor A)ᵀ * A = CFC.sqrt (Aᵀ * A) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_polarFactor_mul_self_eq_sqrt A

/-- Over `ℝ`, left modulus recovery `A * (polarFactor A)ᵀ = (A * Aᵀ)^{1/2}`. -/
theorem mul_transpose_polarFactor_eq_sqrt (A : Matrix m n ℝ) :
    A * (polarFactor A)ᵀ = CFC.sqrt (A * Aᵀ) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    mul_conjTranspose_polarFactor_eq_sqrt A

/-- Partial-isometry triple-product identity
`polarFactor A * (polarFactor A)ᴴ * polarFactor A = polarFactor A`. -/
@[simp]
theorem polarFactor_mul_conjTranspose_mul_polarFactor (A : Matrix m n 𝕜) :
    polarFactor A * (polarFactor A)ᴴ * polarFactor A = polarFactor A := by
  classical
  apply toEuclideanLin.injective
  change ((polarFactor A * (polarFactor A)ᴴ) * polarFactor A).toEuclideanLin =
    (polarFactor A).toEuclideanLin
  rw [toEuclideanLin, toLpLin_mul_same, toLpLin_mul_same]
  change ((polarFactor A).toEuclideanLin ∘ₗ (polarFactor A)ᴴ.toEuclideanLin) ∘ₗ
    (polarFactor A).toEuclideanLin = (polarFactor A).toEuclideanLin
  rw [toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_polarFactor, LinearMap.comp_assoc]
  exact A.toEuclideanLin.isPartialIsometry_polarFactor.comp_adjoint_comp

/-- The initial projection `(polarFactor A)ᴴ * polarFactor A` is Hermitian. -/
theorem isHermitian_conjTranspose_polarFactor_mul_self (A : Matrix m n 𝕜) :
    ((polarFactor A)ᴴ * polarFactor A).IsHermitian :=
  isHermitian_conjTranspose_mul_self (polarFactor A)

/-- The initial projection `(polarFactor A)ᴴ * polarFactor A` is idempotent. -/
theorem conjTranspose_polarFactor_mul_self_mul_self (A : Matrix m n 𝕜) :
    ((polarFactor A)ᴴ * polarFactor A) * ((polarFactor A)ᴴ * polarFactor A) =
      (polarFactor A)ᴴ * polarFactor A := by
  calc
    ((polarFactor A)ᴴ * polarFactor A) * ((polarFactor A)ᴴ * polarFactor A)
        = (polarFactor A)ᴴ * (polarFactor A * (polarFactor A)ᴴ * polarFactor A) := by
          simp only [_root_.Matrix.mul_assoc]
    _ = (polarFactor A)ᴴ * polarFactor A := by
          rw [polarFactor_mul_conjTranspose_mul_polarFactor]

/-- Applying `PaperLib.Matrix.polarFactor` twice is idempotent:
`polarFactor (polarFactor A) = polarFactor A`. -/
@[simp]
theorem polarFactor_polarFactor (A : Matrix m n 𝕜) :
    polarFactor (polarFactor A) = polarFactor A := by
  have hsqrt :
      CFC.sqrt ((polarFactor A)ᴴ * polarFactor A) = (polarFactor A)ᴴ * polarFactor A :=
    CFC.sqrt_unique (conjTranspose_polarFactor_mul_self_mul_self A)
      (posSemidef_conjTranspose_mul_self (polarFactor A)).nonneg
  symm
  refine eq_polarFactor ?_ fun _ hx ↦ hx
  rw [hsqrt, ← _root_.Matrix.mul_assoc, polarFactor_mul_conjTranspose_mul_polarFactor]

/-- The canonical polar factor has the same matrix rank as the original matrix. -/
@[simp]
theorem rank_polarFactor (A : Matrix m n 𝕜) : (polarFactor A).rank = A.rank := by
  rw [rank_eq_finrank_range_toEuclideanLin, rank_eq_finrank_range_toEuclideanLin,
    toEuclideanLin_polarFactor, LinearMap.range_polarFactor]

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {U V : Submodule 𝕜 E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h
  rfl

/-- The Euclidean operator of the initial projection `(polarFactor A)ᴴ * polarFactor A` is the
orthogonal projection onto `(ker A.toEuclideanLin)ᗮ`. -/
theorem toEuclideanLin_conjTranspose_polarFactor_mul_self (A : Matrix m n 𝕜) :
    ((polarFactor A)ᴴ * polarFactor A).toEuclideanLin =
      ((LinearMap.ker A.toEuclideanLin)ᗮ.starProjection :
        EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) := by
  classical
  let u : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m :=
    A.toEuclideanLin.polarFactor.toContinuousLinearMap
  have hu : u.IsPartialIsometry :=
    LinearMap.isPartialIsometry_toContinuousLinearMap_iff.mpr
      A.toEuclideanLin.isPartialIsometry_polarFactor
  have hker : LinearMap.ker (u : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) =
      LinearMap.ker A.toEuclideanLin :=
    A.toEuclideanLin.ker_polarFactor
  have hproj :
      (ContinuousLinearMap.adjoint u ∘L u).toLinearMap =
        ((LinearMap.ker A.toEuclideanLin)ᗮ.starProjection :
          EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) := by
    rw [hu.adjoint_comp_self_eq_starProjection]
    exact congrArg ContinuousLinearMap.toLinearMap
      (starProjection_congr (congrArg Submodule.orthogonal hker))
  change ((polarFactor A)ᴴ * polarFactor A).toEuclideanLin = _
  rw [toEuclideanLin, toLpLin_mul_same]
  change (polarFactor A)ᴴ.toEuclideanLin ∘ₗ (polarFactor A).toEuclideanLin = _
  rw [toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_polarFactor]
  simpa only [u, ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_toContinuousLinearMap,
    LinearMap.adjoint_eq_toCLM_adjoint] using hproj

/-- The Euclidean operator of the final projection `polarFactor A * (polarFactor A)ᴴ` is the
orthogonal projection onto `LinearMap.range A.toEuclideanLin`. -/
theorem toEuclideanLin_polarFactor_mul_conjTranspose_self [DecidableEq m] (A : Matrix m n 𝕜) :
    (polarFactor A * (polarFactor A)ᴴ).toEuclideanLin =
      ((LinearMap.range A.toEuclideanLin).starProjection :
        EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) := by
  have h := toEuclideanLin_conjTranspose_polarFactor_mul_self Aᴴ
  rw [polarFactor_conjTranspose, conjTranspose_conjTranspose] at h
  have hsub : (LinearMap.ker (Aᴴ).toEuclideanLin)ᗮ = LinearMap.range A.toEuclideanLin := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.orthogonal_ker,
      LinearMap.adjoint_adjoint]
  exact h.trans (congrArg ContinuousLinearMap.toLinearMap (starProjection_congr hsub))

open scoped _root_.Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of `polarFactor A` is at most `1`. -/
theorem l2_opNorm_polarFactor_le_one (A : Matrix m n 𝕜) : ‖polarFactor A‖ ≤ 1 := by
  rw [l2_opNorm_def, LinearEquiv.trans_apply, toEuclideanLin_polarFactor]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, LinearMap.coe_toContinuousLinearMap']
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ :=
    (LinearMap.ker A.toEuclideanLin).exists_add_mem_mem_orthogonal x
  rw [map_add, A.toEuclideanLin.polarFactor_apply_of_mem_ker hx₀, zero_add,
    A.toEuclideanLin.norm_polarFactor_apply hx₁, add_comm]
  exact ((LinearMap.ker A.toEuclideanLin)ᗮ.mem_iff_forall_mem_orthogonal_norm_le_norm_add.mp hx₁)
    x₀ (Submodule.le_orthogonal_orthogonal _ hx₀)

open scoped _root_.Matrix.Norms.L2Operator in
/-- For any nonzero matrix `A ≠ 0`, the Euclidean operator norm of `polarFactor A` equals `1`. -/
theorem l2_opNorm_polarFactor_eq_one {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    ‖polarFactor A‖ = 1 := by
  refine le_antisymm (l2_opNorm_polarFactor_le_one A) ?_
  have hL : A.toEuclideanLin ≠ 0 := toEuclideanLin.map_ne_zero_iff.mpr hA
  obtain ⟨y, hy⟩ : ∃ y, A.toEuclideanLin y ≠ 0 := by
    by_contra! h
    exact hL (LinearMap.ext h)
  let v := A.toEuclideanLin.operatorAbs y
  have hv_mem : v ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [← A.toEuclideanLin.range_operatorAbs]
    exact ⟨y, rfl⟩
  have hv_norm : ‖v‖ ≠ 0 := by
    rw [LinearMap.norm_operatorAbs_apply]
    exact norm_ne_zero_iff.mpr hy
  let u : EuclideanSpace 𝕜 n := (‖v‖ : 𝕜)⁻¹ • v
  have hu_mem : u ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := Submodule.smul_mem _ _ hv_mem
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hv_norm]
  rw [l2_opNorm_def, LinearEquiv.trans_apply, toEuclideanLin_polarFactor]
  have hbound := A.toEuclideanLin.polarFactor.toContinuousLinearMap.le_opNorm u
  rw [LinearMap.coe_toContinuousLinearMap', A.toEuclideanLin.norm_polarFactor_apply hu_mem,
    hu_norm, mul_one] at hbound
  exact hbound

open scoped _root_.Matrix.Norms.Frobenius in
/-- The squared Frobenius norm of `polarFactor A` equals the rank of `A`. -/
theorem frobenius_norm_polarFactor_sq (A : Matrix m n 𝕜) :
    ‖polarFactor A‖ ^ 2 = (A.rank : ℝ) := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner 𝕜 (Matrix m n 𝕜),
    frobenius_inner_eq_trace_conjTranspose_mul]
  let P := (polarFactor A)ᴴ * polarFactor A
  have hIdem : IsIdempotentElem P.toEuclideanLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp]
    change P.toEuclideanLin ∘ₗ P.toEuclideanLin = P.toEuclideanLin
    rw [toEuclideanLin, ← toLpLin_mul_same]
    exact congrArg (toLpLin 2 2) (conjTranspose_polarFactor_mul_self_mul_self A)
  have htr_mat : P.trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) P.toEuclideanLin := by
    rw [toEuclideanLin_eq_toLin_orthonormal, _root_.Matrix.trace_toLin_eq]
  have htr_proj :
      LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) P.toEuclideanLin =
        (Module.finrank 𝕜 (LinearMap.range P.toEuclideanLin) : 𝕜) :=
    (LinearMap.IsIdempotentElem.isProj_range P.toEuclideanLin hIdem).trace
  have hrange :
      LinearMap.range P.toEuclideanLin = (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [show P = (polarFactor A)ᴴ * polarFactor A from rfl,
      toEuclideanLin_conjTranspose_polarFactor_mul_self, Submodule.range_starProjection]
  have hdim : Module.finrank 𝕜 (LinearMap.ker A.toEuclideanLin)ᗮ = A.rank := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker A.toEuclideanLin)
    have h2 := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
    rw [rank_eq_finrank_range_toEuclideanLin]
    omega
  change RCLike.re P.trace = (A.rank : ℝ)
  rw [htr_mat, htr_proj, hrange, hdim, RCLike.natCast_re]

/-- For a nonsingular square matrix `A`, `(polarFactor A)ᴴ * polarFactor A = 1`. -/
theorem conjTranspose_polarFactor_mul_self_of_isUnit {A : Matrix n n 𝕜} (hA : IsUnit A) :
    (polarFactor A)ᴴ * polarFactor A = 1 := by
  obtain ⟨u, hu⟩ := hA.map (toLpLinAlgEquiv (R := 𝕜) (n := n) 2).toMonoidHom
  have hu' : (u : Module.End 𝕜 (EuclideanSpace 𝕜 n)) = A.toEuclideanLin := hu
  have hker : LinearMap.ker A.toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, ← hu'] at hx
    have hux :=
      congrArg ((u⁻¹ : (Module.End 𝕜 (EuclideanSpace 𝕜 n))ˣ) :
        Module.End 𝕜 (EuclideanSpace 𝕜 n)) hx
    simpa only [map_zero, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] using hux
  apply toEuclideanLin.injective
  rw [toEuclideanLin_conjTranspose_polarFactor_mul_self]
  have htop : (LinearMap.ker A.toEuclideanLin)ᗮ = ⊤ := by
    rw [hker, Submodule.bot_orthogonal_eq_top]
  rw [congrArg ContinuousLinearMap.toLinearMap (starProjection_congr htop),
    Submodule.starProjection_top, ContinuousLinearMap.coe_id]
  exact (toLpLin_one 2).symm

/-- For a nonsingular square matrix `A`, `polarFactor A * (polarFactor A)ᴴ = 1`. -/
theorem polarFactor_mul_conjTranspose_self_of_isUnit {A : Matrix n n 𝕜} (hA : IsUnit A) :
    polarFactor A * (polarFactor A)ᴴ = 1 := by
  have hA' : IsUnit Aᴴ := by
    rw [← star_eq_conjTranspose]
    exact hA.star
  simpa only [polarFactor_conjTranspose, conjTranspose_conjTranspose] using
    conjTranspose_polarFactor_mul_self_of_isUnit hA'

/-- The canonical polar factor of a nonsingular square matrix belongs to `unitaryGroup n 𝕜`. -/
theorem polarFactor_mem_unitaryGroup_of_isUnit {A : Matrix n n 𝕜} (hA : IsUnit A) :
    polarFactor A ∈ unitaryGroup n 𝕜 := by
  rw [mem_unitaryGroup_iff']
  simpa only [star_eq_conjTranspose] using conjTranspose_polarFactor_mul_self_of_isUnit hA

/-- For any invertible matrix `g : GL n 𝕜`, the canonical matrix polar factor
`polarFactor (g : Matrix n n 𝕜)` coincides with `Units.polarUnitary g`. -/
theorem polarFactor_coe_generalLinearGroup (g : GL n 𝕜) :
    polarFactor (g : Matrix n n 𝕜) =
      ((Units.polarUnitary g : unitaryGroup n 𝕜) : Matrix n n 𝕜) := by
  let v : unitaryGroup n 𝕜 :=
    ⟨polarFactor (g : Matrix n n 𝕜), polarFactor_mem_unitaryGroup_of_isUnit g.isUnit⟩
  have hmul :
      CFC.sqrt ((g : Matrix n n 𝕜) * star (g : Matrix n n 𝕜)) * (v : Matrix n n 𝕜) =
        (g : Matrix n n 𝕜) := by
    simpa only [v, star_eq_conjTranspose] using
      sqrt_mul_conjTranspose_self_mul_polarFactor (g : Matrix n n 𝕜)
  have heq : Units.polarUnitary g = v :=
    Units.polarUnitary_eq_of_mul_eq g (CFC.sqrt_nonneg _) hmul
  exact (congrArg Subtype.val heq).symm

end BasicProperties

/-! ### 3. Compact Orthonormal SVD Representation of the Polar Factor -/

section SVDRepresentation

variable {𝕜 m n r : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype r]
  [DecidableEq n] [DecidableEq r]

/-- **Decomposition-independent compact SVD formula for `PaperLib.Matrix.polarFactor`**: if
`A = U * diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ` with `Uᴴ * U = 1`, `Vᴴ * V = 1`, and `0 ≤ σ k`,
then `polarFactor A = U * diagonal (fun k ↦ if 0 < σ k then 1 else 0) * Vᴴ`. -/
theorem polarFactor_eq_of_svd {A : Matrix m n 𝕜} {U : Matrix m r 𝕜} {V : Matrix n r 𝕜}
    {σ : r → ℝ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 ≤ σ k)
    (hA : A = U * diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ) :
    polarFactor A = U * diagonal (fun k ↦ if 0 < σ k then (1 : 𝕜) else 0) * Vᴴ := by
  let Dσ : Matrix r r 𝕜 := diagonal (fun k ↦ (σ k : 𝕜))
  let Dχ : Matrix r r 𝕜 := diagonal (fun k ↦ if 0 < σ k then (1 : 𝕜) else 0)
  have hDσ_conj : Dσᴴ = Dσ := by
    dsimp only [Dσ]
    rw [diagonal_conjTranspose]
    congr 1
    funext k
    exact RCLike.conj_ofReal (σ k)
  have hDσ_pos : Dσ.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro k
    exact_mod_cast hσ k
  have hgram : Aᴴ * A = (V * Dσ * Vᴴ) * (V * Dσ * Vᴴ) := by
    rw [hA, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDσ_conj]
    calc
      V * (Dσ * Uᴴ) * (U * Dσ * Vᴴ)
          = V * Dσ * (Uᴴ * U) * Dσ * Vᴴ := by simp only [_root_.Matrix.mul_assoc]
      _ = V * Dσ * (Vᴴ * V) * Dσ * Vᴴ := by rw [hU, hV]
      _ = (V * Dσ * Vᴴ) * (V * Dσ * Vᴴ) := by simp only [_root_.Matrix.mul_assoc]
  have hsqrt : CFC.sqrt (Aᴴ * A) = V * Dσ * Vᴴ := by
    rw [hgram]
    exact CFC.sqrt_unique rfl (hDσ_pos.mul_mul_conjTranspose_same V).nonneg
  have hχ_mul : Dχ * Dσ = Dσ := by
    ext i j
    simp only [Dχ, Dσ, diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      split_ifs with hpos
      · exact one_mul _
      · have hzero : σ i = 0 := le_antisymm (not_lt.mp hpos) (hσ i)
        simp [hzero]
    · simp [diagonal_apply_ne _ hij]
  symm
  refine eq_polarFactor ?_ fun x hx ↦ ?_
  · rw [hsqrt]
    calc
      (U * Dχ * Vᴴ) * (V * Dσ * Vᴴ)
          = U * Dχ * (Vᴴ * V) * Dσ * Vᴴ := by simp only [_root_.Matrix.mul_assoc]
      _ = U * (Dχ * Dσ) * Vᴴ := by simp only [hV, _root_.Matrix.mul_one, _root_.Matrix.mul_assoc]
      _ = A := by rw [hχ_mul, ← hA]
  · have hUx : Dσ *ᵥ (Vᴴ *ᵥ x) = 0 := by
      have hmul := congrArg (Uᴴ *ᵥ ·) hx
      rw [hA, mulVec_zero, mulVec_mulVec, ← _root_.Matrix.mul_assoc Uᴴ,
        ← _root_.Matrix.mul_assoc Uᴴ, hU, _root_.Matrix.one_mul, ← mulVec_mulVec] at hmul
      exact hmul
    have hχx : Dχ *ᵥ (Vᴴ *ᵥ x) = 0 := by
      ext k
      have hk := congrFun hUx k
      simp only [Dσ, Dχ, mulVec_diagonal, Pi.zero_apply] at hk ⊢
      split_ifs with hpos
      · have hne : (σ k : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hpos.ne'
        rw [one_mul]
        exact (mul_eq_zero.mp hk).resolve_left hne
      · exact zero_mul _
    change (U * Dχ * Vᴴ) *ᵥ x = 0
    rw [_root_.Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hχx, mulVec_zero]

/-- When all singular values in a compact orthonormal SVD are strictly positive (`0 < σ k`), the
canonical polar factor reduces to `U * Vᴴ`. -/
theorem polarFactor_eq_mul_conjTranspose_of_svd_pos {A : Matrix m n 𝕜} {U : Matrix m r 𝕜}
    {V : Matrix n r 𝕜} {σ : r → ℝ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hσ : ∀ k, 0 < σ k) (hA : A = U * diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ) :
    polarFactor A = U * Vᴴ := by
  rw [polarFactor_eq_of_svd hU hV (fun k ↦ (hσ k).le) hA]
  have hdiag : (diagonal fun k : r ↦ if 0 < σ k then (1 : 𝕜) else 0) = 1 := by
    rw [← diagonal_one]
    congr 1
    funext k
    exact ite_eq_left (hσ k)
  rw [hdiag, _root_.Matrix.mul_one]

/-- Real compact SVD formula for `PaperLib.Matrix.polarFactor`: if `A = U * diagonal σ * Vᵀ` with
`Uᵀ * U = 1`, `Vᵀ * V = 1`, and `0 ≤ σ k`, then
`polarFactor A = U * diagonal (fun k ↦ if 0 < σ k then 1 else 0) * Vᵀ`. -/
theorem polarFactor_eq_of_real_svd {A : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    {σ : r → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 ≤ σ k)
    (hA : A = U * diagonal σ * Vᵀ) :
    polarFactor A = U * diagonal (fun k ↦ if 0 < σ k then (1 : ℝ) else 0) * Vᵀ := by
  have hU' : Uᴴ * U = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hU
  have hV' : Vᴴ * V = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hV
  have hA' : A = U * diagonal (fun k ↦ (σ k : ℝ)) * Vᴴ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    polarFactor_eq_of_svd hU' hV' hσ hA'

/-- Real compact SVD formula for `PaperLib.Matrix.polarFactor` with strictly positive singular
values: if `A = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, and `0 < σ k`, then
`polarFactor A = U * Vᵀ`. -/
theorem polarFactor_eq_mul_transpose_of_real_svd_pos {A : Matrix m n ℝ} {U : Matrix m r ℝ}
    {V : Matrix n r ℝ} {σ : r → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ k, 0 < σ k) (hA : A = U * diagonal σ * Vᵀ) :
    polarFactor A = U * Vᵀ := by
  have hU' : Uᴴ * U = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hU
  have hV' : Vᴴ * V = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hV
  have hA' : A = U * diagonal (fun k ↦ (σ k : ℝ)) * Vᴴ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    polarFactor_eq_mul_conjTranspose_of_svd_pos hU' hV' hσ hA'

/-- Expresses `polarFactor A` from any bundled `Matrix.CompactSVD` satisfying
`D.IsCompactSVD A`. -/
theorem CompactSVD.IsCompactSVD.polarFactor_eq {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) :
    polarFactor A = D.U * diagonal (fun k ↦ if 0 < D.s k then (1 : ℝ) else 0) * D.Vᵀ := by
  rcases (D.isCompactSVD_iff A).mp h with ⟨hU, hV, hs, hA⟩
  exact polarFactor_eq_of_real_svd hU hV hs (hA.trans D.eval_def)

end SVDRepresentation

/-! ### 4. Equivalence of the Hermitian Polar Factor and the Matrix Sign Function -/

section HermitianSign

private lemma real_sign_mul_abs (t : ℝ) : Real.sign t * |t| = t := by
  obtain hn | rfl | hp := lt_trichotomy t 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn, neg_one_mul, neg_neg]
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

private lemma inv_abs_mul_self_eq_real_sign (t : ℝ) : |t|⁻¹ * t = Real.sign t := by
  obtain hn | rfl | hp := lt_trichotomy t 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]
    have hne : t ≠ 0 := hn.ne
    field_simp
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, inv_mul_cancel₀ hp.ne']

private lemma real_sign_pow_three (t : ℝ) : Real.sign t ^ 3 = Real.sign t := by
  rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num

private lemma real_sign_sq (t : ℝ) : Real.sign t ^ 2 = ({0}ᶜ : Set ℝ).indicator 1 t := by
  by_cases ht : t = 0
  · subst ht
    simp
  · have hmem : t ∈ ({0}ᶜ : Set ℝ) := ht
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    rcases Real.sign_apply_eq_of_ne_zero t ht with h | h <;> rw [h] <;> norm_num

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a Hermitian matrix `B`, the positive semidefinite square root `(Bᴴ * B)^{1/2}` equals
`cfc abs B` in the real continuous functional calculus of `B`. -/
theorem IsHermitian.sqrt_conjTranspose_mul_self_eq_cfc_abs {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) :
    CFC.sqrt (Bᴴ * B) = cfc (abs : ℝ → ℝ) B := by
  have habs := CFC.abs_eq_cfc_norm B hB.isSelfAdjoint
  simpa only [CFC.abs, star_eq_conjTranspose, Real.norm_eq_abs] using habs

/-- For a Hermitian matrix `B`, `(B ^ 2)^{1/2} = cfc abs B`. -/
theorem IsHermitian.sqrt_sq_eq_cfc_abs {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    CFC.sqrt (B ^ 2) = cfc (abs : ℝ → ℝ) B := by
  have hsq : B ^ 2 = Bᴴ * B := by rw [sq, hB.eq]
  rw [hsq, IsHermitian.sqrt_conjTranspose_mul_self_eq_cfc_abs hB]

/-- **Equivalence of the Hermitian polar factor and the matrix sign function**: for every Hermitian
matrix `B`, `polarFactor B = cfc Real.sign B`. -/
theorem IsHermitian.polarFactor_eq_cfc_sign {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    polarFactor B = cfc Real.sign B := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ B) :=
    B.finite_real_spectrum.continuousOn f
  have hmul_abs : cfc Real.sign B * cfc (abs : ℝ → ℝ) B = B := by
    rw [← _root_.cfc_mul Real.sign (abs : ℝ → ℝ) B (hcont _) (hcont _),
      cfc_congr (fun t _ ↦ real_sign_mul_abs t), cfc_id' ℝ B hB.isSelfAdjoint]
  have hinv_mul : cfc (fun t : ℝ ↦ |t|⁻¹) B * B = cfc Real.sign B := by
    rw [hB.cfc_mul, cfc_congr (fun t _ ↦ inv_abs_mul_self_eq_real_sign t)]
  symm
  refine eq_polarFactor ?_ fun x hx ↦ ?_
  · rw [IsHermitian.sqrt_conjTranspose_mul_self_eq_cfc_abs hB, hmul_abs]
  · rw [← hinv_mul, ← mulVec_mulVec, hx, mulVec_zero]

/-- For a real symmetric matrix `B`, `polarFactor B = cfc Real.sign B`. -/
theorem IsSymm.polarFactor_eq_cfc_sign {B : Matrix n n ℝ} (hB : B.IsSymm) :
    polarFactor B = cfc Real.sign B := by
  have hB' : B.IsHermitian := by
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact IsHermitian.polarFactor_eq_cfc_sign hB'

/-- The canonical polar factor of a real-diagonal matrix over `𝕜` applies `Real.sign` entrywise
along the diagonal. -/
@[simp]
theorem polarFactor_diagonal_ofReal (d : n → ℝ) :
    polarFactor (diagonal (fun i ↦ (d i : 𝕜))) =
      diagonal (fun i ↦ (Real.sign (d i) : 𝕜)) := by
  let D : Matrix n n 𝕜 := diagonal (fun i ↦ (d i : 𝕜))
  let Dabs : Matrix n n 𝕜 := diagonal (fun i ↦ ((|d i| : ℝ) : 𝕜))
  have hD_herm : D.IsHermitian := by
    dsimp only [IsHermitian, D]
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    exact RCLike.conj_ofReal (d i)
  have hDabs_pos : Dabs.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    exact_mod_cast abs_nonneg (d i)
  have hsqrt : CFC.sqrt (Dᴴ * D) = Dabs := by
    refine CFC.sqrt_unique ?_ hDabs_pos.nonneg
    rw [hD_herm.eq]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Dabs, D, diagonal_mul_diagonal, diagonal_apply_eq]
      have hsq_abs : |d i| * |d i| = d i * d i := by simp only [← sq, sq_abs]
      exact_mod_cast hsq_abs
    · simp only [Dabs, D, diagonal_mul_diagonal, diagonal_apply_ne _ hij]
  symm
  refine eq_polarFactor ?_ fun x hx ↦ ?_
  · rw [hsqrt]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Dabs, diagonal_mul_diagonal, diagonal_apply_eq]
      exact_mod_cast real_sign_mul_abs (d i)
    · simp only [Dabs, diagonal_mul_diagonal, diagonal_apply_ne _ hij]
  · ext i
    have hi : (D *ᵥ x) i = 0 := congrFun hx i
    simp only [D, mulVec_diagonal] at hi
    simp only [mulVec_diagonal, Pi.zero_apply]
    by_cases hdi : d i = 0
    · simp [hdi]
    · have hne : (d i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hdi
      rw [(mul_eq_zero.mp hi).resolve_left hne, mul_zero]

/-- The canonical polar factor of a real diagonal matrix `diagonal d` is
`diagonal (fun i ↦ Real.sign (d i))`. -/
@[simp, grind =]
theorem polarFactor_diagonal_real (d : n → ℝ) :
    polarFactor (diagonal d) = diagonal (fun i ↦ Real.sign (d i)) :=
  polarFactor_diagonal_ofReal (𝕜 := ℝ) d

/-- The canonical polar factor of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.isHermitian_polarFactor {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    (polarFactor B).IsHermitian := by
  rw [IsHermitian, ← polarFactor_conjTranspose, hB.eq]

/-- The canonical polar factor of a real symmetric matrix is symmetric. -/
theorem IsSymm.isSymm_polarFactor {B : Matrix n n ℝ} (hB : B.IsSymm) :
    (polarFactor B).IsSymm := by
  rw [IsSymm, ← polarFactor_transpose, hB.eq]

/-- A Hermitian matrix commutes with its canonical polar factor. -/
theorem IsHermitian.commute_polarFactor {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    Commute (polarFactor B) B := by
  rw [IsHermitian.polarFactor_eq_cfc_sign hB, Commute, SemiconjBy, hB.cfc_mul, hB.mul_cfc]
  exact cfc_congr fun t _ ↦ mul_comm _ _

/-- The canonical polar factor of a Hermitian matrix is tripotent:
`polarFactor B ^ 3 = polarFactor B`. -/
theorem IsHermitian.polarFactor_pow_three {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    polarFactor B ^ 3 = polarFactor B := by
  rw [IsHermitian.polarFactor_eq_cfc_sign hB,
    ← cfc_pow Real.sign 3 B (B.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun t _ ↦ real_sign_pow_three t

/-- Right polar decomposition of a Hermitian matrix via `cfc abs B`:
`polarFactor B * cfc abs B = B`. -/
theorem IsHermitian.polarFactor_mul_cfc_abs {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    polarFactor B * cfc (abs : ℝ → ℝ) B = B := by
  rw [← IsHermitian.sqrt_conjTranspose_mul_self_eq_cfc_abs hB,
    polarFactor_mul_sqrt_conjTranspose_mul_self]

/-- Left polar decomposition of a Hermitian matrix via `cfc abs B`:
`cfc abs B * polarFactor B = B`. -/
theorem IsHermitian.cfc_abs_mul_polarFactor {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    cfc (abs : ℝ → ℝ) B * polarFactor B = B := by
  have hBB : B * Bᴴ = Bᴴ * B := by rw [hB.eq]
  rw [← IsHermitian.sqrt_conjTranspose_mul_self_eq_cfc_abs hB, ← hBB,
    sqrt_mul_conjTranspose_self_mul_polarFactor]

/-- Multiplying a Hermitian matrix on the left by its canonical polar factor yields `cfc abs B`. -/
theorem IsHermitian.polarFactor_mul_self_eq_cfc_abs {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    polarFactor B * B = cfc (abs : ℝ → ℝ) B := by
  rw [← (IsHermitian.isHermitian_polarFactor hB).eq, conjTranspose_polarFactor_mul_self_eq_sqrt,
    IsHermitian.sqrt_conjTranspose_mul_self_eq_cfc_abs hB]

/-- Multiplying a Hermitian matrix on the right by its canonical polar factor yields `cfc abs B`. -/
theorem IsHermitian.mul_polarFactor_eq_cfc_abs {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    B * polarFactor B = cfc (abs : ℝ → ℝ) B := by
  rw [← (IsHermitian.commute_polarFactor hB).eq, IsHermitian.polarFactor_mul_self_eq_cfc_abs hB]

/-- For a Hermitian matrix `B`, `polarFactor B ^ 2` equals the spectral support indicator
`cfc (({0}ᶜ : Set ℝ).indicator 1) B`. -/
theorem IsHermitian.polarFactor_sq_eq_cfc_indicator {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    polarFactor B ^ 2 = cfc (({0}ᶜ : Set ℝ).indicator 1) B := by
  rw [IsHermitian.polarFactor_eq_cfc_sign hB,
    ← cfc_pow Real.sign 2 B (B.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun t _ ↦ real_sign_sq t

/-- For a Hermitian matrix `B`, the Euclidean operator of `polarFactor B ^ 2` is the orthogonal
projection onto `LinearMap.range B.toEuclideanLin`. -/
theorem IsHermitian.toEuclideanLin_polarFactor_sq {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    (polarFactor B ^ 2).toEuclideanLin =
      ((LinearMap.range B.toEuclideanLin).starProjection :
        EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) := by
  rw [sq]
  nth_rw 2 [← (IsHermitian.isHermitian_polarFactor hB).eq]
  exact toEuclideanLin_polarFactor_mul_conjTranspose_self B

/-- A nonsingular Hermitian matrix has involutive polar factor: `polarFactor B ^ 2 = 1`. -/
theorem IsHermitian.polarFactor_sq_of_isUnit {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    (hunit : IsUnit B) :
    polarFactor B ^ 2 = 1 := by
  rw [sq]
  nth_rw 1 [← (IsHermitian.isHermitian_polarFactor hB).eq]
  exact conjTranspose_polarFactor_mul_self_of_isUnit hunit

end HermitianSign

/-! ### 5. Separation and Boundary Witnesses on `Fin 2` -/

section Witnesses

/-- On `2 × 2` real matrices, the indefinite symmetric matrix `diagonal ![2, -3]` has canonical
polar factor `diagonal ![1, -1]`. -/
theorem polarFactor_diag_two_neg_three_fin_two :
    polarFactor (diagonal ![2, (-3 : ℝ)]) = diagonal ![1, (-1 : ℝ)] := by
  rw [polarFactor_diagonal_real]
  congr 1
  ext i
  fin_cases i
  · simp [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
  · simp [Real.sign_of_neg (by norm_num : (-3 : ℝ) < 0)]

/-- The `2 × 2` singular matrix `diagonal ![2, 0]` has rank `1`. -/
theorem rank_diag_two_zero_fin_two :
    (diagonal ![2, (0 : ℝ)]).rank = 1 := by
  open scoped _root_.Matrix.Norms.Frobenius in
  have hpf : polarFactor (diagonal ![2, (0 : ℝ)]) = diagonal ![1, (0 : ℝ)] := by
    rw [polarFactor_diagonal_real]
    congr 1
    ext i
    fin_cases i <;> simp [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
  open scoped _root_.Matrix.Norms.Frobenius in
  have hsq : ‖polarFactor (diagonal ![2, (0 : ℝ)])‖ ^ 2 = 1 := by
    rw [hpf, @InnerProductSpace.norm_sq_eq_re_inner ℝ (Matrix (Fin 2) (Fin 2) ℝ),
      frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  open scoped _root_.Matrix.Norms.Frobenius in
  have hrk := (frobenius_norm_polarFactor_sq (diagonal ![2, (0 : ℝ)])).symm.trans hsq
  exact_mod_cast hrk

/-- On `2 × 2` real matrices, the rank-`1` singular matrix `A = diagonal ![2, 0]` satisfies
`polarFactor A = diagonal ![1, 0]`, `‖polarFactor A‖_F ^ 2 = A.rank`, and
`(polarFactor A)ᵀ * polarFactor A ≠ 1`, witnessing sharpness of nonsingularity for unitarity of
`PaperLib.Matrix.polarFactor`. -/
theorem polarFactor_diag_two_zero_fin_two :
    polarFactor (diagonal ![2, (0 : ℝ)]) = diagonal ![1, (0 : ℝ)] ∧
      (open scoped _root_.Matrix.Norms.Frobenius in
        ‖polarFactor (diagonal ![2, (0 : ℝ)])‖ ^ 2 =
          ((diagonal ![2, (0 : ℝ)]).rank : ℝ)) ∧
      (polarFactor (diagonal ![2, (0 : ℝ)]))ᵀ *
        polarFactor (diagonal ![2, (0 : ℝ)]) ≠ 1 := by
  have hpf : polarFactor (diagonal ![2, (0 : ℝ)]) = diagonal ![1, (0 : ℝ)] := by
    rw [polarFactor_diagonal_real]
    congr 1
    ext i
    fin_cases i <;> simp [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨hpf, frobenius_norm_polarFactor_sq (diagonal ![2, (0 : ℝ)]), ?_⟩
  rw [hpf, diagonal_transpose, diagonal_mul_diagonal]
  intro hcontra
  have h11 := congrFun (congrFun hcontra 1) 1
  simp at h11

end Witnesses

end PaperLib.Matrix
