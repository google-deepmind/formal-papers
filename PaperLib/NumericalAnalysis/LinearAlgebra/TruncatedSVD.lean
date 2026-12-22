module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.TensorProduct
import TauCeti.Topology.Instances.Matrix

/-!
# Tolerance-Truncated Singular Value Decomposition, Kronecker Factorization, and Block Decoupling

Intrinsic, basis-free theory of tolerance-truncated singular value decomposition (TSVD)
regularization over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) via the Hermitian continuous functional calculus
of the source Gram matrix `Aᴴ * A`:

1. **Intrinsic TSVD operators and positive singular-value set** (`Matrix.truncSvdProj`,
   `Matrix.truncSvdTol`, `Matrix.truncSvdPinv`, `Matrix.posSingularValueSet`): right-singular
   spectral projector, tolerance-truncated operator `A * A.truncSvdProj tol`, regularized
   pseudoinverse, and positive singular-value set characterized via `spectrum ℝ (Aᴴ * A)`.
2. **Moore–Penrose optimality, spectral-norm bounds, and boundary regimes**: all four Penrose
   equations, `A.truncSvdPinv tol = (A.truncSvdTol tol).pinv`, unique minimum-norm least-squares
   optimality, stability bound `‖A.truncSvdPinv tol‖ ≤ tol⁻¹` (`0 < tol`), tail error bound
   `‖A - A.truncSvdTol tol‖ ≤ max tol 0`, and no-truncation / complete-truncation regimes.
3. **Decomposition-independent SVD agreement and rank-`k` bridge**: exact agreement with any
   compact orthonormal SVD `A = U * diagonal σ * Vᴴ` (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `0 ≤ σ`),
   diagonal specialization, unitary invariance of `posSingularValueSet`, and equality with
   `Matrix.truncatedSVD A k` across any strict spectral gap.
4. **Kronecker identity-lift factorization and two-block tolerance decoupling**: commutation with
   `1 ⊗ₖ D`, vectorized action `((1 ⊗ₖ D).truncSvdPinv tol) *ᵥ F.vec = (D.truncSvdPinv tol * F).vec`
   and `Matrix.vecLinearEquiv` recovery, and block-diagonal decoupling of `fromBlocks A 0 0 B`.
5. **Concrete `Fin 2` witnesses and two-block tolerance separation**: explicit evaluations on
   `diagonal ![2, 1]`, equal-tolerance collapse, and strict separation of independent two-block
   tolerances from coupled single-tolerance TSVD.
-/

@[expose] public section

open Unitary
open scoped Matrix Kronecker ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Intrinsic TSVD operators and positive singular-value set -/

section Defs

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The intrinsic right-singular spectral projector `A.truncSvdProj tol : Matrix n n 𝕜` onto the
eigenspaces of `Aᴴ * A` with eigenvalues `s > 0` satisfying `(max tol 0) ^ 2 ≤ s`. -/
noncomputable def truncSvdProj (A : Matrix m n 𝕜) (tol : ℝ) : Matrix n n 𝕜 :=
  cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 ≤ s then (1 : ℝ) else 0) (Aᴴ * A)

/-- Definitional formula for `Matrix.truncSvdProj`. -/
theorem truncSvdProj_def (A : Matrix m n 𝕜) (tol : ℝ) :
    A.truncSvdProj tol =
      cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 ≤ s then (1 : ℝ) else 0) (Aᴴ * A) := rfl

/-- The intrinsic tolerance-truncated SVD approximation `A.truncSvdTol tol = A * A.truncSvdProj tol`
retaining all singular components of `A` with singular value `σ > 0` and `tol ≤ σ`. -/
noncomputable def truncSvdTol (A : Matrix m n 𝕜) (tol : ℝ) : Matrix m n 𝕜 :=
  A * A.truncSvdProj tol

/-- Definitional formula for `Matrix.truncSvdTol`. -/
theorem truncSvdTol_def (A : Matrix m n 𝕜) (tol : ℝ) :
    A.truncSvdTol tol = A * A.truncSvdProj tol := rfl

/-- The intrinsic tolerance-truncated SVD pseudoinverse `A.truncSvdPinv tol : Matrix n m 𝕜`,
inverting all singular values `σ > 0` with `tol ≤ σ` via the Gram functional calculus. -/
noncomputable def truncSvdPinv (A : Matrix m n 𝕜) (tol : ℝ) : Matrix n m 𝕜 :=
  cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 ≤ s then s⁻¹ else 0) (Aᴴ * A) * Aᴴ

/-- Definitional formula for `Matrix.truncSvdPinv`. -/
theorem truncSvdPinv_def (A : Matrix m n 𝕜) (tol : ℝ) :
    A.truncSvdPinv tol =
      cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 ≤ s then s⁻¹ else 0) (Aᴴ * A) * Aᴴ := rfl

/-- The set of strictly positive singular values of `A : Matrix m n 𝕜`. -/
def posSingularValueSet (A : Matrix m n 𝕜) : Set ℝ :=
  {s : ℝ | 0 < s ∧ ∃ i : ℕ, (toEuclideanLin A).singularValues i = s}

/-- Definitional formula for `Matrix.posSingularValueSet`. -/
theorem posSingularValueSet_def (A : Matrix m n 𝕜) :
    A.posSingularValueSet = {s : ℝ | 0 < s ∧ ∃ i : ℕ, (toEuclideanLin A).singularValues i = s} :=
  rfl

/-- Membership characterization for `Matrix.posSingularValueSet`. -/
@[simp, grind =]
theorem mem_posSingularValueSet_iff {A : Matrix m n 𝕜} {s : ℝ} :
    s ∈ A.posSingularValueSet ↔ 0 < s ∧ ∃ i : ℕ, (toEuclideanLin A).singularValues i = s :=
  Iff.rfl

private lemma cfc_zero_of_map_zero {f : ℝ → ℝ} (hf : f 0 = 0) :
    cfc f (0 : Matrix n n 𝕜) = 0 := by
  have h0 : (0 : Matrix n n 𝕜).IsHermitian := isHermitian_zero
  rw [h0.cfc_eq, IsHermitian.cfc]
  have heig : ∀ j : n, f (h0.eigenvalues j) = 0 := fun j ↦ by
    have : Nontrivial (Matrix n n 𝕜) := ⟨0, 1, fun h ↦ by simpa using congr_fun₂ h j j⟩
    have hzero : h0.eigenvalues j = 0 := by
      simpa [spectrum.zero_eq] using h0.eigenvalues_mem_spectrum_real j
    rw [hzero, hf]
  have hdiag : diagonal (RCLike.ofReal ∘ f ∘ h0.eigenvalues) = (0 : Matrix n n 𝕜) := by
    ext i j; simp [diagonal, heig]
  rw [hdiag, map_zero]

/-- The TSVD spectral projector of the zero matrix is `0` for every tolerance `tol : ℝ`. -/
@[simp, grind =]
theorem truncSvdProj_zero (tol : ℝ) : (0 : Matrix m n 𝕜).truncSvdProj tol = 0 := by
  rw [truncSvdProj_def, conjTranspose_zero, Matrix.zero_mul]
  exact cfc_zero_of_map_zero (by simp)

/-- The tolerance-truncated SVD approximation of the zero matrix is `0`. -/
@[simp, grind =]
theorem truncSvdTol_zero (tol : ℝ) : (0 : Matrix m n 𝕜).truncSvdTol tol = 0 := by
  rw [truncSvdTol_def, Matrix.zero_mul]

/-- The tolerance-truncated SVD pseudoinverse of the zero matrix is `0`. -/
@[simp, grind =]
theorem truncSvdPinv_zero (tol : ℝ) : (0 : Matrix m n 𝕜).truncSvdPinv tol = 0 := by
  rw [truncSvdPinv_def, conjTranspose_zero, Matrix.mul_zero]

/-- The zero matrix has empty positive singular-value set. -/
@[simp, grind =]
theorem posSingularValueSet_zero : (0 : Matrix m n 𝕜).posSingularValueSet = ∅ := by
  ext s
  simp only [posSingularValueSet_def, Set.mem_ofPred_eq, map_zero, LinearMap.singularValues_zero,
    FunLike.coe_zero, Pi.zero_apply, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hs, _, h0⟩
  exact hs.ne h0

private lemma mem_spectrum_real_iff_exists_mulVec_eq_smul (M : Matrix n n 𝕜) (μ : ℝ) :
    μ ∈ spectrum ℝ M ↔ ∃ x : n → 𝕜, x ≠ 0 ∧ M *ᵥ x = (μ : 𝕜) • x := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := 𝕜),
    ← mulVec_injective_iff_isUnit]
  have hinj : Function.Injective (((μ : 𝕜) • (1 : Matrix n n 𝕜) - M).mulVec) ↔
      ∀ x : n → 𝕜, ((μ : 𝕜) • (1 : Matrix n n 𝕜) - M) *ᵥ x = 0 → x = 0 := by
    rw [← coe_mulVecLin, injective_iff_map_eq_zero]
  rw [hinj]; push Not
  refine exists_congr fun x ↦ ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]; exact and_comm

/-- **Intrinsic spectral characterization of positive singular values.** For `0 < s`, `s` belongs
to `A.posSingularValueSet` if and only if `s ^ 2 ∈ spectrum ℝ (Aᴴ * A)`. -/
theorem mem_posSingularValueSet_iff_sq_mem_spectrum (A : Matrix m n 𝕜) {s : ℝ} (hs : 0 < s) :
    s ∈ A.posSingularValueSet ↔ s ^ 2 ∈ spectrum ℝ (Aᴴ * A) := by
  classical
  have hfin : {i : ℕ | (toEuclideanLin A).singularValues i = s}.Finite :=
    ((toEuclideanLin A).singularValues.support.finite_toSet).subset fun i hi ↦
      Finsupp.mem_support_iff.mpr (Set.mem_ofPred_eq.mp hi ▸ hs.ne')
  have hgram : LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A =
      toEuclideanLin (Aᴴ * A) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]; exact (toLpLin_mul_same 2 Aᴴ A).symm
  rw [mem_posSingularValueSet_iff, and_iff_right hs, mem_spectrum_real_iff_exists_mulVec_eq_smul]
  have hne_iff : (∃ i : ℕ, (toEuclideanLin A).singularValues i = s) ↔
      0 < {i : ℕ | (toEuclideanLin A).singularValues i = s}.ncard := by
    rw [Set.ncard_pos hfin]; rfl
  rw [hne_iff, LinearMap.ncard_ofPred_singularValues_eq _ hs, hgram,
    Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨⟨x, hx⟩, hx0⟩
    exact ⟨x.ofLp, fun h0 ↦ hx0 (Subtype.ext (by ext j; exact congr_fun h0 j)),
      congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp hx)⟩
  · rintro ⟨x, hx0, hmul⟩
    exact ⟨⟨WithLp.toLp 2 x, Module.End.mem_eigenspace_iff.mpr ((WithLp.ofLp_injective 2) hmul)⟩,
      fun h0 ↦ hx0 (congrArg (fun v : Module.End.eigenspace (toEuclideanLin (Aᴴ * A))
        ((s ^ 2 : ℝ) : 𝕜) ↦ v.val.ofLp) h0)⟩

end Defs

/-! ### 2. Moore–Penrose optimality, spectral-norm bounds, and boundary regimes -/

section CoreProperties

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private lemma cond_sq_iff {tol σ : ℝ} (hσ : 0 ≤ σ) :
    (0 < σ ^ 2 ∧ (max tol 0) ^ 2 ≤ σ ^ 2) ↔ (0 < σ ∧ tol ≤ σ) :=
  and_congr ⟨fun h ↦ lt_of_le_of_ne hσ fun h0 ↦ by simp [← h0] at h, sq_pos_of_pos⟩ <| by
    rw [sq_le_sq₀ (le_max_right tol 0) hσ, max_le_iff, and_iff_left hσ]

private lemma sqrt_mem_posSingularValueSet_of_mem_spectrum (A : Matrix m n 𝕜) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (Aᴴ * A)) (hpos : 0 < μ) :
    Real.sqrt μ ∈ A.posSingularValueSet :=
  (mem_posSingularValueSet_iff_sq_mem_spectrum A (Real.sqrt_pos.mpr hpos)).mpr
    ((Real.sq_sqrt hpos.le).symm ▸ hμ)

/-- The TSVD right-singular projector `A.truncSvdProj tol` is Hermitian. -/
theorem isHermitian_truncSvdProj (A : Matrix m n 𝕜) (tol : ℝ) :
    (A.truncSvdProj tol).IsHermitian :=
  IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc

/-- The TSVD right-singular projector `A.truncSvdProj tol` is idempotent. -/
@[simp, grind =]
theorem truncSvdProj_mul_self (A : Matrix m n 𝕜) (tol : ℝ) :
    A.truncSvdProj tol * A.truncSvdProj tol = A.truncSvdProj tol := by
  rw [truncSvdProj_def, ← cfc_mul _ _ (Aᴴ * A)
    ((Aᴴ * A).finite_real_spectrum.continuousOn _)
    ((Aᴴ * A).finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun s _ ↦ by split_ifs <;> ring

/-- Left multiplication of `A` by `A.truncSvdPinv tol` yields `A.truncSvdProj tol`. -/
@[simp]
theorem truncSvdPinv_mul_self (A : Matrix m n 𝕜) (tol : ℝ) :
    A.truncSvdPinv tol * A = A.truncSvdProj tol := by
  rw [truncSvdPinv_def, truncSvdProj_def, Matrix.mul_assoc,
    (isHermitian_conjTranspose_mul_self A).cfc_mul]
  refine cfc_congr fun s _ ↦ ?_
  split_ifs with h
  · exact inv_mul_cancel₀ h.1.ne'
  · simp

/-- `A.truncSvdPinv tol * A.truncSvdTol tol` equals `A.truncSvdProj tol`. -/
@[simp]
theorem truncSvdPinv_mul_truncSvdTol (A : Matrix m n 𝕜) (tol : ℝ) :
    A.truncSvdPinv tol * A.truncSvdTol tol = A.truncSvdProj tol := by
  rw [truncSvdTol_def, ← Matrix.mul_assoc, truncSvdPinv_mul_self, truncSvdProj_mul_self]

private lemma truncSvdProj_mul_truncSvdPinv (A : Matrix m n 𝕜) (tol : ℝ) :
    A.truncSvdProj tol * A.truncSvdPinv tol = A.truncSvdPinv tol := by
  rw [truncSvdProj_def, truncSvdPinv_def, ← Matrix.mul_assoc,
    ← cfc_mul _ _ (Aᴴ * A) ((Aᴴ * A).finite_real_spectrum.continuousOn _)
      ((Aᴴ * A).finite_real_spectrum.continuousOn _)]
  congr 1; exact cfc_congr fun s _ ↦ by split_ifs <;> simp

/-- **All four Moore–Penrose equations for TSVD.** For every `A : Matrix m n 𝕜` and `tol : ℝ`,
`A.truncSvdPinv tol` is the Moore–Penrose inverse of `A.truncSvdTol tol`. -/
theorem isMoorePenroseInverse_truncSvdTol_truncSvdPinv (A : Matrix m n 𝕜) (tol : ℝ) :
    (A.truncSvdTol tol).IsMoorePenroseInverse (A.truncSvdPinv tol) := by
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, truncSvdPinv_mul_truncSvdTol, truncSvdTol_def, Matrix.mul_assoc,
      truncSvdProj_mul_self]
  · rw [truncSvdPinv_mul_truncSvdTol, truncSvdProj_mul_truncSvdPinv]
  · rw [truncSvdTol_def, Matrix.mul_assoc, truncSvdProj_mul_truncSvdPinv, truncSvdPinv_def,
      ← Matrix.mul_assoc]
    exact isHermitian_mul_mul_conjTranspose A (IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc)
  · rw [truncSvdPinv_mul_truncSvdTol]; exact isHermitian_truncSvdProj A tol

/-- **Intrinsic Moore–Penrose identification.** `A.truncSvdPinv tol = (A.truncSvdTol tol).pinv`. -/
theorem truncSvdPinv_eq_pinv_truncSvdTol (A : Matrix m n 𝕜) (tol : ℝ) :
    A.truncSvdPinv tol = (A.truncSvdTol tol).pinv :=
  (isMoorePenroseInverse_truncSvdTol_truncSvdPinv A tol).eq_pinv

/-- `(A.truncSvdPinv tol).toEuclideanLin b` is a Euclidean least-squares minimizer for
`(A.truncSvdTol tol, b)`. -/
theorem isLeastSquaresSol_truncSvdPinv [DecidableEq m] (A : Matrix m n 𝕜) (tol : ℝ)
    (b : EuclideanSpace 𝕜 m) :
    (A.truncSvdTol tol).IsLeastSquaresSol b ((A.truncSvdPinv tol).toEuclideanLin b) := by
  rw [truncSvdPinv_eq_pinv_truncSvdTol]; exact isLeastSquaresSol_pinv (A.truncSvdTol tol) b

/-- **Unique minimum-norm least-squares characterization of TSVD.** For every `A : Matrix m n 𝕜`,
`tol : ℝ`, and `b : EuclideanSpace 𝕜 m`, `A.truncSvdTol tol` has a unique minimum-norm
least-squares minimizer. -/
theorem existsUnique_isLeastSquaresSol_truncSvdTol (A : Matrix m n 𝕜) (tol : ℝ)
    (b : EuclideanSpace 𝕜 m) :
    ∃! x : EuclideanSpace 𝕜 n,
      (A.truncSvdTol tol).IsLeastSquaresSol b x ∧
        ∀ y : EuclideanSpace 𝕜 n, (A.truncSvdTol tol).IsLeastSquaresSol b y → ‖x‖ ≤ ‖y‖ :=
  existsUnique_isLeastSquaresSol_norm_eq (A.truncSvdTol tol) b

private lemma truncSvdPinv_mul_conjTranspose (A : Matrix m n 𝕜) (tol : ℝ) :
    A.truncSvdPinv tol * (A.truncSvdPinv tol)ᴴ =
      cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 ≤ s then s⁻¹ else 0) (Aᴴ * A) := by
  let Q := cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 ≤ s then s⁻¹ else 0) (Aᴴ * A)
  have hQh : Q.IsHermitian := IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc
  have hQmul : Q * (Aᴴ * A) * Q = Q := by
    dsimp [Q]
    rw [(isHermitian_conjTranspose_mul_self A).cfc_mul,
      ← cfc_mul _ _ (Aᴴ * A) ((Aᴴ * A).finite_real_spectrum.continuousOn _)
        ((Aᴴ * A).finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun s _ ↦ ?_
    split_ifs with h
    · rw [inv_mul_cancel₀ h.1.ne', one_mul]
    · simp
  rw [truncSvdPinv_def, conjTranspose_mul, conjTranspose_conjTranspose]
  change (Q * Aᴴ) * (A * Qᴴ) = Q
  rw [hQh.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A Q, ← Matrix.mul_assoc, hQmul]

open scoped Matrix.Norms.L2Operator in
/-- **Spectral-norm stability bound for TSVD regularization.** For `0 < tol`,
`‖A.truncSvdPinv tol‖ ≤ tol⁻¹`. -/
theorem l2_opNorm_truncSvdPinv_le [DecidableEq m] (A : Matrix m n 𝕜) {tol : ℝ} (htol : 0 < tol) :
    ‖A.truncSvdPinv tol‖ ≤ tol⁻¹ := by
  have hB : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  have hsq : ‖A.truncSvdPinv tol‖ ^ 2 = ‖A.truncSvdPinv tol * (A.truncSvdPinv tol)ᴴ‖ := by
    simpa only [l2_opNorm_conjTranspose, conjTranspose_conjTranspose, sq] using
      (l2_opNorm_conjTranspose_mul_self (A.truncSvdPinv tol)ᴴ).symm
  have hbound : ‖A.truncSvdPinv tol * (A.truncSvdPinv tol)ᴴ‖ ≤ tol⁻¹ ^ 2 := by
    rw [truncSvdPinv_mul_conjTranspose, hB.cfc_eq, IsHermitian.cfc, conjStarAlgAut_apply,
      ← coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun j ↦ ?_
    simp only [Function.comp_apply, RCLike.norm_ofReal]
    split_ifs with h
    · rw [abs_of_nonneg (inv_nonneg.mpr h.1.le), inv_pow]
      rw [max_eq_left htol.le] at h
      exact inv_anti₀ (sq_pos_of_pos htol) h.2
    · rw [abs_zero]; exact sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr htol.le)).mp (hsq.trans_le hbound)

/-- **Vector-norm stability bound for TSVD regularization.** For `0 < tol` and
`b : EuclideanSpace 𝕜 m`, `‖(A.truncSvdPinv tol).toEuclideanLin b‖ ≤ tol⁻¹ * ‖b‖`. -/
theorem norm_truncSvdPinv_toEuclideanLin_le_inv_mul [DecidableEq m] (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) {tol : ℝ} (htol : 0 < tol) :
    ‖(A.truncSvdPinv tol).toEuclideanLin b‖ ≤ tol⁻¹ * ‖b‖ := by
  open scoped Matrix.Norms.L2Operator in
  exact ((A.truncSvdPinv tol).l2_opNorm_mulVec b).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_truncSvdPinv_le A htol) (norm_nonneg b))

private lemma gram_sub_truncSvdTol (A : Matrix m n 𝕜) (tol : ℝ) :
    (A - A.truncSvdTol tol)ᴴ * (A - A.truncSvdTol tol) =
      cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 ≤ s then (0 : ℝ) else s) (Aᴴ * A) := by
  have hB : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  have h1P : (1 - A.truncSvdProj tol) =
      cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 ≤ s then (0 : ℝ) else 1) (Aᴴ * A) := by
    rw [truncSvdProj_def, ← cfc_one ℝ (Aᴴ * A) hB.isSelfAdjoint,
      ← cfc_sub _ _ (Aᴴ * A) ((Aᴴ * A).finite_real_spectrum.continuousOn _)
        ((Aᴴ * A).finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun s _ ↦ by split_ifs <;> norm_num
  have hdiff : A - A.truncSvdTol tol = A * (1 - A.truncSvdProj tol) := by
    rw [truncSvdTol_def, Matrix.mul_sub, Matrix.mul_one]
  rw [hdiff, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
    (isHermitian_truncSvdProj A tol).eq, h1P, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A, hB.mul_cfc,
    ← cfc_mul _ _ (Aᴴ * A) ((Aᴴ * A).finite_real_spectrum.continuousOn _)
      ((Aᴴ * A).finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun s _ ↦ by split_ifs <;> ring

open scoped Matrix.Norms.L2Operator in
/-- **Spectral truncation error bound.** For every `A : Matrix m n 𝕜` and `tol : ℝ`,
`‖A - A.truncSvdTol tol‖ ≤ max tol 0`. -/
theorem l2_opNorm_sub_truncSvdTol_le (A : Matrix m n 𝕜) (tol : ℝ) :
    ‖A - A.truncSvdTol tol‖ ≤ max tol 0 := by
  have hBp : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  have hB : (Aᴴ * A).IsHermitian := hBp.isHermitian
  have hbound : ‖(A - A.truncSvdTol tol)ᴴ * (A - A.truncSvdTol tol)‖ ≤ (max tol 0) ^ 2 := by
    rw [gram_sub_truncSvdTol, hB.cfc_eq, IsHermitian.cfc, conjStarAlgAut_apply, ← coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun j ↦ ?_
    have hμ : 0 ≤ hB.eigenvalues j := hBp.eigenvalues_nonneg j
    simp only [Function.comp_apply, RCLike.norm_ofReal]
    split_ifs with h
    · rw [abs_zero]; exact sq_nonneg _
    · rw [abs_of_nonneg hμ]
      rcases hμ.eq_or_lt with h0 | hpos
      · rw [← h0]; exact sq_nonneg _
      · push Not at h; exact (h hpos).le
  exact (sq_le_sq₀ (norm_nonneg _) (le_max_right tol 0)).mp
    ((by rw [sq, l2_opNorm_conjTranspose_mul_self] : ‖A - A.truncSvdTol tol‖ ^ 2 = _).trans_le
      hbound)

/-- **No-truncation boundary regime for `truncSvdTol`.** If every `s ∈ A.posSingularValueSet`
satisfies `tol ≤ s`, then `A.truncSvdTol tol = A`. -/
theorem truncSvdTol_eq_self_of_forall_ge {A : Matrix m n 𝕜} {tol : ℝ}
    (h : ∀ s ∈ A.posSingularValueSet, tol ≤ s) :
    A.truncSvdTol tol = A := by
  have hBp : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  have hgram : (A - A.truncSvdTol tol)ᴴ * (A - A.truncSvdTol tol) = 0 := by
    rw [gram_sub_truncSvdTol, ← cfc_zero ℝ (Aᴴ * A)]
    refine cfc_congr fun μ hμ ↦ ?_
    obtain ⟨j, rfl⟩ := hBp.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hμ
    rcases (hBp.eigenvalues_nonneg j).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hge := h _ (sqrt_mem_posSingularValueSet_of_mem_spectrum A hμ hpos)
      have hcond : 0 < hBp.isHermitian.eigenvalues j ∧
          (max tol 0) ^ 2 ≤ hBp.isHermitian.eigenvalues j := by
        rw [← Real.sq_sqrt hpos.le]
        exact (cond_sq_iff (Real.sqrt_nonneg _)).mpr ⟨Real.sqrt_pos.mpr hpos, hge⟩
      simp [hcond]
  exact (sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hgram)).symm

/-- **No-truncation boundary regime for `truncSvdPinv`.** If every `s ∈ A.posSingularValueSet`
satisfies `tol ≤ s`, then `A.truncSvdPinv tol = A.pinv`. -/
theorem truncSvdPinv_eq_pinv_of_forall_ge {A : Matrix m n 𝕜} {tol : ℝ}
    (h : ∀ s ∈ A.posSingularValueSet, tol ≤ s) :
    A.truncSvdPinv tol = A.pinv := by
  rw [truncSvdPinv_eq_pinv_truncSvdTol, truncSvdTol_eq_self_of_forall_ge h]

/-- For every nonpositive tolerance `tol ≤ 0`, `A.truncSvdTol tol = A`. -/
theorem truncSvdTol_eq_self_of_nonpos (A : Matrix m n 𝕜) {tol : ℝ} (htol : tol ≤ 0) :
    A.truncSvdTol tol = A :=
  truncSvdTol_eq_self_of_forall_ge fun _ hs ↦ htol.trans hs.1.le

/-- For every nonpositive tolerance `tol ≤ 0`, `A.truncSvdPinv tol = A.pinv`. -/
theorem truncSvdPinv_eq_pinv_of_nonpos (A : Matrix m n 𝕜) {tol : ℝ} (htol : tol ≤ 0) :
    A.truncSvdPinv tol = A.pinv :=
  truncSvdPinv_eq_pinv_of_forall_ge fun _ hs ↦ htol.trans hs.1.le

/-- **Complete-truncation boundary regime for `truncSvdProj`.** If every `s ∈ A.posSingularValueSet`
satisfies `s < tol`, then `A.truncSvdProj tol = 0`. -/
theorem truncSvdProj_eq_zero_of_forall_lt {A : Matrix m n 𝕜} {tol : ℝ}
    (h : ∀ s ∈ A.posSingularValueSet, s < tol) :
    A.truncSvdProj tol = 0 := by
  have hBp : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  rw [truncSvdProj_def, ← cfc_zero ℝ (Aᴴ * A)]
  refine cfc_congr fun μ hμ ↦ ?_
  obtain ⟨j, rfl⟩ := hBp.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hμ
  rcases (hBp.eigenvalues_nonneg j).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hlt := h _ (sqrt_mem_posSingularValueSet_of_mem_spectrum A hμ hpos)
    have hnot : ¬ (0 < hBp.isHermitian.eigenvalues j ∧
        (max tol 0) ^ 2 ≤ hBp.isHermitian.eigenvalues j) := by
      rw [← Real.sq_sqrt hpos.le, cond_sq_iff (Real.sqrt_nonneg _)]
      exact fun hc ↦ not_le_of_gt hlt hc.2
    simp [hnot]

/-- **Complete-truncation boundary regime for `truncSvdTol`.** If every `s ∈ A.posSingularValueSet`
satisfies `s < tol`, then `A.truncSvdTol tol = 0`. -/
theorem truncSvdTol_eq_zero_of_forall_lt {A : Matrix m n 𝕜} {tol : ℝ}
    (h : ∀ s ∈ A.posSingularValueSet, s < tol) :
    A.truncSvdTol tol = 0 := by
  rw [truncSvdTol_def, truncSvdProj_eq_zero_of_forall_lt h, Matrix.mul_zero]

/-- **Complete-truncation boundary regime for `truncSvdPinv`.** If every `s ∈ A.posSingularValueSet`
satisfies `s < tol`, then `A.truncSvdPinv tol = 0`. -/
theorem truncSvdPinv_eq_zero_of_forall_lt {A : Matrix m n 𝕜} {tol : ℝ}
    (h : ∀ s ∈ A.posSingularValueSet, s < tol) :
    A.truncSvdPinv tol = 0 := by
  rw [truncSvdPinv_eq_pinv_truncSvdTol, truncSvdTol_eq_zero_of_forall_lt h, pinv_zero]

end CoreProperties

/-! ### 3. Decomposition-independent SVD agreement and rank-`k` bridge -/

section SVDAgreement

private lemma gram_eq_of_svd {𝕜 m n r : Type*} [RCLike 𝕜] [Fintype m] [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {σ : r → ℝ}
    (hA : A = U * diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ) (hU : Uᴴ * U = 1) :
    Aᴴ * A = V * diagonal (fun k ↦ ((σ k ^ 2 : ℝ) : 𝕜)) * Vᴴ := by
  let D : Matrix r r 𝕜 := diagonal (fun k ↦ (σ k : 𝕜))
  have hDsq : D * D = diagonal (fun k ↦ ((σ k ^ 2 : ℝ) : 𝕜)) := by
    rw [diagonal_mul_diagonal]; congr 1; funext k; push_cast; rw [sq]
  rw [show A = U * D * Vᴴ from hA, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, (isHermitian_diagonal_ofReal σ).eq]
  change V * (D * Uᴴ) * (U * D * Vᴴ) = _
  calc V * (D * Uᴴ) * (U * D * Vᴴ) = V * D * (Uᴴ * U) * D * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (D * D) * Vᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = V * diagonal (fun k ↦ ((σ k ^ 2 : ℝ) : 𝕜)) * Vᴴ := by rw [hDsq]

variable {𝕜 m n r : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private lemma cfc_diagonal_ofReal [Fintype r] [DecidableEq r] (d : r → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun k : r ↦ (d k : 𝕜))) = diagonal (fun k : r ↦ (f (d k) : 𝕜)) := by
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun r 𝕜).toBasis.ext fun k ↦ ?_)
  have heig : toEuclideanLin (diagonal (fun j : r ↦ (d j : 𝕜)))
      (EuclideanSpace.basisFun r 𝕜 k) = (d k : 𝕜) • EuclideanSpace.basisFun r 𝕜 k := by
    ext j
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [(isHermitian_diagonal_ofReal d).toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

private lemma cfc_conj_isometry [Fintype r] [DecidableEq r]
    {V : Matrix n r 𝕜} {D : Matrix r r 𝕜} (hV : Vᴴ * V = 1) (hD : D.IsHermitian)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (V * D * Vᴴ) = V * cfc f D * Vᴴ := by
  have hM : (V * D * Vᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose V hD
  have hV_inter : (V * D * Vᴴ) * V = V * D := by
    rw [Matrix.mul_assoc V D Vᴴ, Matrix.mul_assoc V (D * Vᴴ) V, Matrix.mul_assoc D Vᴴ V, hV,
      Matrix.mul_one]
  have hcomp_inter : (V * D * Vᴴ) * (1 - V * Vᴴ) = (1 - V * Vᴴ) * (0 : Matrix n n 𝕜) := by
    rw [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (V * D * Vᴴ) V Vᴴ,
      hV_inter, sub_self]
  have h1 : cfc f (V * D * Vᴴ) * V = V * cfc f D := hM.cfc_mul_eq_mul_cfc hD hV_inter f
  have h2 : cfc f (V * D * Vᴴ) * (1 - V * Vᴴ) = 0 := by
    rw [hM.cfc_mul_eq_mul_cfc isHermitian_zero hcomp_inter f, cfc_zero_of_map_zero hf0,
      Matrix.mul_zero]
  calc cfc f (V * D * Vᴴ)
      = cfc f (V * D * Vᴴ) * (V * Vᴴ) + cfc f (V * D * Vᴴ) * (1 - V * Vᴴ) := by
          rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    _ = V * cfc f D * Vᴴ := by rw [h2, add_zero, ← Matrix.mul_assoc, h1]

/-- **Decomposition-independent SVD formula for `Matrix.truncSvdProj`.** Given any compact
orthonormal SVD `A = U * diagonal σ * Vᴴ` (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `0 ≤ σ`),
`A.truncSvdProj tol` projects orthogonally onto right singular directions with
`0 < σ k ∧ tol ≤ σ k`. -/
theorem truncSvdProj_eq_of_svd [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {σ : r → ℝ}
    (hA : A = U * diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 ≤ σ k) (tol : ℝ) :
    A.truncSvdProj tol =
      V * diagonal (fun k ↦ if 0 < σ k ∧ tol ≤ σ k then (1 : 𝕜) else 0) * Vᴴ := by
  rw [truncSvdProj_def, gram_eq_of_svd hA hU,
    cfc_conj_isometry hV (isHermitian_diagonal_ofReal (fun k ↦ σ k ^ 2)) (by simp),
    cfc_diagonal_ofReal]
  have hdiag : diagonal (fun k : r ↦
      ((if 0 < σ k ^ 2 ∧ (max tol 0) ^ 2 ≤ σ k ^ 2 then (1 : ℝ) else 0 : ℝ) : 𝕜)) =
      diagonal (fun k ↦ if 0 < σ k ∧ tol ≤ σ k then (1 : 𝕜) else 0) := by
    congr 1; funext k; simp only [cond_sq_iff (hσ k)]; split_ifs <;> simp
  rw [hdiag]

/-- **Decomposition-independent SVD formula for `Matrix.truncSvdTol`.** Given any compact
orthonormal SVD `A = U * diagonal σ * Vᴴ` (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `0 ≤ σ`),
`A.truncSvdTol tol` retains precisely the singular values with `0 < σ k ∧ tol ≤ σ k`. -/
theorem truncSvdTol_eq_of_svd [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {σ : r → ℝ}
    (hA : A = U * diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 ≤ σ k) (tol : ℝ) :
    A.truncSvdTol tol =
      U * diagonal (fun k ↦ if 0 < σ k ∧ tol ≤ σ k then (σ k : 𝕜) else 0) * Vᴴ := by
  let D : Matrix r r 𝕜 := diagonal (fun k ↦ (σ k : 𝕜))
  let P : Matrix r r 𝕜 := diagonal (fun k ↦ if 0 < σ k ∧ tol ≤ σ k then (1 : 𝕜) else 0)
  have hdiag : D * P = diagonal (fun k ↦ if 0 < σ k ∧ tol ≤ σ k then (σ k : 𝕜) else 0) := by
    rw [diagonal_mul_diagonal]; congr 1; funext k; split_ifs <;> simp
  rw [truncSvdTol_def, truncSvdProj_eq_of_svd hA hU hV hσ tol, hA]
  change U * D * Vᴴ * (V * P * Vᴴ) = _
  calc U * D * Vᴴ * (V * P * Vᴴ) = U * (D * ((Vᴴ * V) * P)) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun k ↦ if 0 < σ k ∧ tol ≤ σ k then (σ k : 𝕜) else 0) * Vᴴ := by
          rw [hV, Matrix.one_mul, hdiag]

/-- **Decomposition-independent SVD formula for `Matrix.truncSvdPinv`.** Given any compact
orthonormal SVD `A = U * diagonal σ * Vᴴ` (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `0 ≤ σ`),
`A.truncSvdPinv tol` inverts precisely the singular values with `0 < σ k ∧ tol ≤ σ k`. -/
theorem truncSvdPinv_eq_of_svd [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {σ : r → ℝ}
    (hA : A = U * diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 ≤ σ k) (tol : ℝ) :
    A.truncSvdPinv tol =
      V * diagonal (fun k ↦ if 0 < σ k ∧ tol ≤ σ k then ((σ k)⁻¹ : 𝕜) else 0) * Uᴴ := by
  let D : Matrix r r 𝕜 := diagonal (fun k ↦ (σ k : 𝕜))
  let Q : Matrix r r 𝕜 := diagonal (fun k : r ↦
    ((if 0 < σ k ^ 2 ∧ (max tol 0) ^ 2 ≤ σ k ^ 2 then (σ k ^ 2)⁻¹ else 0 : ℝ) : 𝕜))
  have hdiag : Q * D = diagonal (fun k ↦ if 0 < σ k ∧ tol ≤ σ k then ((σ k)⁻¹ : 𝕜) else 0) := by
    rw [diagonal_mul_diagonal]; congr 1; funext k
    simp only [cond_sq_iff (hσ k)]
    split_ifs with h
    · have hne : (σ k : 𝕜) ≠ 0 := by exact_mod_cast h.1.ne'
      push_cast; field_simp [hne]
    · simp
  rw [truncSvdPinv_def, gram_eq_of_svd hA hU,
    cfc_conj_isometry hV (isHermitian_diagonal_ofReal (fun k ↦ σ k ^ 2)) (by simp),
    cfc_diagonal_ofReal, hA, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (isHermitian_diagonal_ofReal σ).eq]
  change V * Q * Vᴴ * (V * (D * Uᴴ)) = _
  calc V * Q * Vᴴ * (V * (D * Uᴴ)) = V * (Q * ((Vᴴ * V) * D)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = V * diagonal (fun k ↦ if 0 < σ k ∧ tol ≤ σ k then ((σ k)⁻¹ : 𝕜) else 0) * Uᴴ := by
          rw [hV, Matrix.one_mul, hdiag]

/-- **Decomposition-independent characterization of `Matrix.posSingularValueSet`.** Given any
compact orthonormal SVD `A = U * diagonal σ * Vᴴ` (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `0 ≤ σ`),
`A.posSingularValueSet = {s | 0 < s ∧ ∃ k, σ k = s}`. -/
theorem posSingularValueSet_eq_of_svd [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {σ : r → ℝ}
    (hA : A = U * diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ k, 0 ≤ σ k) :
    A.posSingularValueSet = {s : ℝ | 0 < s ∧ ∃ k : r, σ k = s} := by
  let D2 : Matrix r r 𝕜 := diagonal (fun k ↦ ((σ k ^ 2 : ℝ) : 𝕜))
  ext s
  by_cases hs : 0 < s
  · rw [mem_posSingularValueSet_iff_sq_mem_spectrum A hs,
      mem_spectrum_real_iff_exists_mulVec_eq_smul, gram_eq_of_svd hA hU]
    simp only [Set.mem_ofPred_eq, hs, true_and]
    change (∃ x, x ≠ 0 ∧ (V * D2 * Vᴴ) *ᵥ x = ((s ^ 2 : ℝ) : 𝕜) • x) ↔ _
    constructor
    · rintro ⟨x, hx0, hmul⟩
      let y : r → 𝕜 := Vᴴ *ᵥ x
      have hy0 : y ≠ 0 := fun hy ↦ by
        have hzero : (V * D2 * Vᴴ) *ᵥ x = 0 := by
          rw [← mulVec_mulVec, ← mulVec_mulVec, show Vᴴ *ᵥ x = 0 from hy, mulVec_zero, mulVec_zero]
        rw [hzero] at hmul
        have hs2 : ((s ^ 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (sq_pos_of_pos hs).ne'
        exact hx0 ((smul_eq_zero.mp hmul.symm).resolve_left hs2)
      obtain ⟨k, hk⟩ : ∃ k : r, y k ≠ 0 := Function.ne_iff.mp hy0
      have hdy : D2 *ᵥ y = ((s ^ 2 : ℝ) : 𝕜) • y := by
        calc D2 *ᵥ y = ((Vᴴ * V) * D2 * Vᴴ) *ᵥ x := by
              simp only [y, hV, Matrix.one_mul, ← mulVec_mulVec]
          _ = Vᴴ *ᵥ ((V * D2 * Vᴴ) *ᵥ x) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = ((s ^ 2 : ℝ) : 𝕜) • y := by rw [hmul, mulVec_smul]
      have hcoord := congr_fun hdy k
      simp only [D2, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
      exact ⟨k, (sq_eq_sq₀ (hσ k) hs.le).mp (RCLike.ofReal_injective (mul_right_cancel₀ hk hcoord))⟩
    · rintro ⟨k, rfl⟩
      let e : r → 𝕜 := Pi.single k 1
      refine ⟨V *ᵥ e, fun hVe ↦ ?_, ?_⟩
      · have he0 : e = 0 := by
          rw [← one_mulVec e, ← hV, ← mulVec_mulVec, hVe, mulVec_zero]
        simpa [e] using congr_fun he0 k
      · have hDe : D2 *ᵥ e = ((σ k ^ 2 : ℝ) : 𝕜) • e := by
          ext j
          simp only [D2, e, mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
            mul_ite, mul_one, mul_zero]
          by_cases hjk : j = k <;> simp [hjk]
        calc (V * D2 * Vᴴ) *ᵥ (V *ᵥ e) = (V * D2 * (Vᴴ * V)) *ᵥ e := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = V *ᵥ (D2 *ᵥ e) := by rw [hV, Matrix.mul_one, ← mulVec_mulVec]
          _ = ((σ k ^ 2 : ℝ) : 𝕜) • (V *ᵥ e) := by rw [hDe, mulVec_smul]
  · simp [posSingularValueSet_def, hs]

/-- Diagonal specialization of `Matrix.truncSvdTol` for nonnegative real diagonal matrices. -/
theorem truncSvdTol_diagonal_ofReal {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (tol : ℝ) :
    (diagonal (fun i ↦ (d i : 𝕜))).truncSvdTol tol =
      diagonal (fun i ↦ if 0 < d i ∧ tol ≤ d i then (d i : 𝕜) else 0) := by
  simpa using truncSvdTol_eq_of_svd (A := diagonal (fun i ↦ (d i : 𝕜))) (U := 1) (V := 1)
    (by simp) (by simp) (by simp) hd tol

/-- Diagonal specialization of `Matrix.truncSvdPinv` for nonnegative real diagonal matrices. -/
theorem truncSvdPinv_diagonal_ofReal {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (tol : ℝ) :
    (diagonal (fun i ↦ (d i : 𝕜))).truncSvdPinv tol =
      diagonal (fun i ↦ if 0 < d i ∧ tol ≤ d i then ((d i)⁻¹ : 𝕜) else 0) := by
  simpa using truncSvdPinv_eq_of_svd (A := diagonal (fun i ↦ (d i : 𝕜))) (U := 1) (V := 1)
    (by simp) (by simp) (by simp) hd tol

/-- Diagonal specialization of `Matrix.posSingularValueSet` for nonnegative real diagonal
matrices. -/
theorem posSingularValueSet_diagonal_ofReal {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagonal (fun i ↦ (d i : 𝕜))).posSingularValueSet = {s : ℝ | 0 < s ∧ ∃ i : n, d i = s} :=
  posSingularValueSet_eq_of_svd (A := diagonal (fun i ↦ (d i : 𝕜))) (U := 1) (V := 1)
    (by simp) (by simp) (by simp) hd

/-- Left multiplication by a unitary matrix preserves `Matrix.posSingularValueSet`. -/
theorem posSingularValueSet_unitary_mul [DecidableEq m] (A : Matrix m n 𝕜)
    (U : unitaryGroup m 𝕜) :
    ((U : Matrix m m 𝕜) * A).posSingularValueSet = A.posSingularValueSet := by
  rw [posSingularValueSet_def, posSingularValueSet_def, singularValues_toEuclideanLin_unitary_mul]

/-- Right multiplication by a unitary matrix preserves `Matrix.posSingularValueSet`. -/
theorem posSingularValueSet_mul_unitary (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    (A * (V : Matrix n n 𝕜)).posSingularValueSet = A.posSingularValueSet := by
  rw [posSingularValueSet_def, posSingularValueSet_def, singularValues_toEuclideanLin_mul_unitary]

/-- **Spectral-gap bridge to `Matrix.truncatedSVD`.** Whenever every index `i < k` satisfies
`tol ≤ (toEuclideanLin A).singularValues i` and `(toEuclideanLin A).singularValues k < tol`,
`A.truncSvdTol tol = A.truncatedSVD k`. -/
theorem truncSvdTol_eq_truncatedSVD (A : Matrix m n 𝕜) {tol : ℝ} {k : ℕ}
    (hlo : ∀ i : ℕ, i < k → tol ≤ (toEuclideanLin A).singularValues i)
    (hhi : (toEuclideanLin A).singularValues k < tol) :
    A.truncSvdTol tol = A.truncatedSVD k := by
  classical
  let L := toEuclideanLin A
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k}
  have htol_pos : 0 < tol := lt_of_le_of_lt (L.singularValues_nonneg k) hhi
  have hB : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  have hgram : toEuclideanLin (Aᴴ * A) = LinearMap.adjoint L ∘ₗ L := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]; exact toLpLin_mul_same 2 Aᴴ A
  have hproj : toEuclideanLin (A.truncSvdProj tol) = (V.starProjection : _ →ₗ[𝕜] _) := by
    refine v.toBasis.ext fun i ↦ ?_
    have heig : toEuclideanLin (Aᴴ * A) (v i) = ((L.singularValues i ^ 2 : ℝ) : 𝕜) • v i := by
      rw [hgram]; exact L.adjoint_comp_self_rightSingularBasis i
    simp only [OrthonormalBasis.coe_toBasis]
    rw [truncSvdProj_def, hB.toEuclideanLin_cfc_apply_of_apply_eq_smul _ heig]
    simp only [cond_sq_iff (L.singularValues_nonneg i), ContinuousLinearMap.coe_coe]
    by_cases hi : (i : ℕ) < k
    · have hge : tol ≤ L.singularValues i := hlo i hi
      have hcond : 0 < L.singularValues i ∧ tol ≤ L.singularValues i :=
        ⟨lt_of_lt_of_le htol_pos hge, hge⟩
      have hmem : v i ∈ V := v.mem_spanIndices_of_mem (s := {j | (j : ℕ) < k}) hi
      simp [hcond, Submodule.starProjection_eq_self_iff.mpr hmem]
    · have hnot : ¬ (0 < L.singularValues i ∧ tol ≤ L.singularValues i) :=
        fun h ↦ not_le_of_gt (lt_of_le_of_lt (L.singularValues_antitone (not_lt.mp hi)) hhi) h.2
      have horth : v i ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi
      simp [hnot, (Submodule.starProjection_apply_eq_zero_iff V).mpr horth]
  refine toEuclideanLin.injective ?_
  have hmul : toEuclideanLin (A * A.truncSvdProj tol) =
      toEuclideanLin A ∘ₗ toEuclideanLin (A.truncSvdProj tol) :=
    toLpLin_mul_same 2 A (A.truncSvdProj tol)
  rw [truncSvdTol_def, hmul, hproj, truncatedSVD_def, toEuclideanLin.apply_symm_apply]

/-- **Positive-rank spectral-gap bridge.** If
`(toEuclideanLin A).singularValues (k + 1) < tol ≤ (toEuclideanLin A).singularValues k`, then
`A.truncSvdTol tol = A.truncatedSVD (k + 1)`. -/
theorem truncSvdTol_eq_truncatedSVD_succ (A : Matrix m n 𝕜) {tol : ℝ} {k : ℕ}
    (hlo : tol ≤ (toEuclideanLin A).singularValues k)
    (hhi : (toEuclideanLin A).singularValues (k + 1) < tol) :
    A.truncSvdTol tol = A.truncatedSVD (k + 1) :=
  truncSvdTol_eq_truncatedSVD A
    (fun _ hi ↦ hlo.trans ((toEuclideanLin A).singularValues_antitone (Nat.lt_succ_iff.mp hi))) hhi

end SVDAgreement

/-! ### 4. Kronecker identity-lift factorization and two-block tolerance decoupling -/

section KroneckerLift

private lemma gram_one_kronecker {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype p]
    [DecidableEq p] (D : Matrix m n 𝕜) :
    ((1 : Matrix p p 𝕜) ⊗ₖ D)ᴴ * ((1 : Matrix p p 𝕜) ⊗ₖ D) = (1 : Matrix p p 𝕜) ⊗ₖ (Dᴴ * D) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

private lemma cfc_one_kronecker {𝕜 n p : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (f : ℝ → ℝ) {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    cfc f ((1 : Matrix p p 𝕜) ⊗ₖ A) = (1 : Matrix p p 𝕜) ⊗ₖ cfc f A := by
  have h := (oneKroneckerStarAlgHom ℝ (α := 𝕜) (m := p) n).map_cfc f A
    (A.finite_real_spectrum.continuousOn f)
    (continuous_oneKroneckerStarAlgHom (R := ℝ) (α := 𝕜) (m := p) (n := n))
    hA.isSelfAdjoint (hA.isSelfAdjoint.map _)
  simpa [oneKroneckerStarAlgHom_apply] using h.symm

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p]

/-- **Kronecker left-identity lift of `Matrix.truncSvdProj`.** -/
theorem truncSvdProj_one_kronecker (D : Matrix m n 𝕜) (tol : ℝ) :
    ((1 : Matrix p p 𝕜) ⊗ₖ D).truncSvdProj tol = (1 : Matrix p p 𝕜) ⊗ₖ D.truncSvdProj tol := by
  rw [truncSvdProj_def, truncSvdProj_def, gram_one_kronecker,
    cfc_one_kronecker _ (isHermitian_conjTranspose_mul_self D)]

/-- **Kronecker left-identity lift of `Matrix.truncSvdTol`.** -/
theorem truncSvdTol_one_kronecker (D : Matrix m n 𝕜) (tol : ℝ) :
    ((1 : Matrix p p 𝕜) ⊗ₖ D).truncSvdTol tol = (1 : Matrix p p 𝕜) ⊗ₖ D.truncSvdTol tol := by
  rw [truncSvdTol_def, truncSvdTol_def, truncSvdProj_one_kronecker, ← mul_kronecker_mul,
    Matrix.one_mul]

/-- **Kronecker left-identity lift of `Matrix.truncSvdPinv`.** -/
theorem truncSvdPinv_one_kronecker (D : Matrix m n 𝕜) (tol : ℝ) :
    ((1 : Matrix p p 𝕜) ⊗ₖ D).truncSvdPinv tol = (1 : Matrix p p 𝕜) ⊗ₖ D.truncSvdPinv tol := by
  rw [truncSvdPinv_def, truncSvdPinv_def, gram_one_kronecker,
    cfc_one_kronecker _ (isHermitian_conjTranspose_mul_self D),
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

/-- **Vectorized Kronecker TSVD pseudoinverse action.**
`((1 : Matrix p p 𝕜) ⊗ₖ D).truncSvdPinv tol *ᵥ F.vec = (D.truncSvdPinv tol * F).vec`. -/
theorem truncSvdPinv_one_kronecker_mulVec_vec (D : Matrix m n 𝕜) (tol : ℝ) (F : Matrix m p 𝕜) :
    ((1 : Matrix p p 𝕜) ⊗ₖ D).truncSvdPinv tol *ᵥ F.vec = (D.truncSvdPinv tol * F).vec := by
  rw [truncSvdPinv_one_kronecker, kronecker_mulVec_vec, transpose_one, Matrix.mul_one]

/-- Unvectorized `Matrix.vecLinearEquiv` form of the Kronecker identity-lift TSVD solver. -/
theorem vecLinearEquiv_symm_truncSvdPinv_one_kronecker_mulVec (D : Matrix m n 𝕜) (tol : ℝ)
    (F : Matrix m p 𝕜) :
    (vecLinearEquiv 𝕜).symm
        (((1 : Matrix p p 𝕜) ⊗ₖ D).truncSvdPinv tol *ᵥ vecLinearEquiv 𝕜 F) =
      D.truncSvdPinv tol * F := by
  rw [vecLinearEquiv_apply, truncSvdPinv_one_kronecker_mulVec_vec, vecLinearEquiv_symm_vec]

private lemma spectrum_real_one_kronecker [Nonempty p] (M : Matrix n n 𝕜) :
    spectrum ℝ ((1 : Matrix p p 𝕜) ⊗ₖ M) = spectrum ℝ M := by
  ext μ
  rw [mem_spectrum_real_iff_exists_mulVec_eq_smul, mem_spectrum_real_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨v, hv0, hmul⟩
    obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.mp hv0
    refine ⟨fun j ↦ v (i₀, j), fun h0 ↦ hij (congr_fun h0 j₀), funext fun j ↦ ?_⟩
    have hcoord := congr_fun hmul (i₀, j); rw [one_kronecker_mulVec_apply] at hcoord; exact hcoord
  · rintro ⟨x, hx0, hmul⟩
    obtain ⟨i₀⟩ := ‹Nonempty p›
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx0
    let v : p × n → 𝕜 := fun ij ↦ if ij.1 = i₀ then x ij.2 else 0
    refine ⟨v, fun h0 ↦ hj₀ (by simpa [v] using congr_fun h0 (i₀, j₀)), funext fun ⟨i, j⟩ ↦ ?_⟩
    rw [one_kronecker_mulVec_apply]
    by_cases hi : i = i₀
    · subst hi; simpa [v, mulVec, dotProduct] using congr_fun hmul j
    · simp [v, hi]

/-- **Positive singular-value invariance under left Kronecker identity lift.** For nonempty `p`,
`((1 : Matrix p p 𝕜) ⊗ₖ D).posSingularValueSet = D.posSingularValueSet`. -/
theorem posSingularValueSet_one_kronecker [Nonempty p] (D : Matrix m n 𝕜) :
    ((1 : Matrix p p 𝕜) ⊗ₖ D).posSingularValueSet = D.posSingularValueSet := by
  ext s
  by_cases hs : 0 < s
  · rw [mem_posSingularValueSet_iff_sq_mem_spectrum _ hs,
      mem_posSingularValueSet_iff_sq_mem_spectrum _ hs, gram_one_kronecker,
      spectrum_real_one_kronecker]
  · simp [posSingularValueSet_def, hs]

omit [DecidableEq n] in
/-- **Moore–Penrose pseudoinverse of a Kronecker identity lift.**
`((1 : Matrix p p 𝕜) ⊗ₖ D).pinv = 1 ⊗ₖ D.pinv`. -/
theorem pinv_one_kronecker (D : Matrix m n 𝕜) :
    ((1 : Matrix p p 𝕜) ⊗ₖ D).pinv = (1 : Matrix p p 𝕜) ⊗ₖ D.pinv := by
  classical
  rw [← truncSvdPinv_eq_pinv_of_nonpos ((1 : Matrix p p 𝕜) ⊗ₖ D) le_rfl,
    truncSvdPinv_one_kronecker, truncSvdPinv_eq_pinv_of_nonpos D le_rfl]

end KroneckerLift

section BlockDiagonal

variable {𝕜 m₁ m₂ n₁ n₂ : Type*} [RCLike 𝕜] [Fintype m₁] [Fintype m₂]

private lemma gram_fromBlocks_zero (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    (fromBlocks A 0 0 B)ᴴ * fromBlocks A 0 0 B = fromBlocks (Aᴴ * A) 0 0 (Bᴴ * B) := by
  rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero, fromBlocks_multiply]; simp

variable [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- **Two-block decoupling of `Matrix.truncSvdProj`.** -/
theorem truncSvdProj_fromBlocks_zero (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) (tol : ℝ) :
    (fromBlocks A 0 0 B).truncSvdProj tol =
      fromBlocks (A.truncSvdProj tol) 0 0 (B.truncSvdProj tol) := by
  rw [truncSvdProj_def, truncSvdProj_def, truncSvdProj_def, gram_fromBlocks_zero,
    cfc_fromBlocks_zero₁₂_zero₂₁ (isHermitian_conjTranspose_mul_self A)
      (isHermitian_conjTranspose_mul_self B)]

/-- **Two-block decoupling of `Matrix.truncSvdTol`.** -/
theorem truncSvdTol_fromBlocks_zero (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) (tol : ℝ) :
    (fromBlocks A 0 0 B).truncSvdTol tol =
      fromBlocks (A.truncSvdTol tol) 0 0 (B.truncSvdTol tol) := by
  rw [truncSvdTol_def, truncSvdTol_def, truncSvdTol_def, truncSvdProj_fromBlocks_zero,
    fromBlocks_multiply]; simp

/-- **Two-block decoupling of `Matrix.truncSvdPinv`.** -/
theorem truncSvdPinv_fromBlocks_zero (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) (tol : ℝ) :
    (fromBlocks A 0 0 B).truncSvdPinv tol =
      fromBlocks (A.truncSvdPinv tol) 0 0 (B.truncSvdPinv tol) := by
  rw [truncSvdPinv_def, truncSvdPinv_def, truncSvdPinv_def, gram_fromBlocks_zero,
    cfc_fromBlocks_zero₁₂_zero₂₁ (isHermitian_conjTranspose_mul_self A)
      (isHermitian_conjTranspose_mul_self B),
    fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero, fromBlocks_multiply]; simp

/-- **Block-diagonal union of positive singular values.** -/
theorem posSingularValueSet_fromBlocks_zero (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    (fromBlocks A 0 0 B).posSingularValueSet =
      A.posSingularValueSet ∪ B.posSingularValueSet := by
  ext s
  by_cases hs : 0 < s
  · rw [Set.mem_union, mem_posSingularValueSet_iff_sq_mem_spectrum _ hs,
      mem_posSingularValueSet_iff_sq_mem_spectrum _ hs,
      mem_posSingularValueSet_iff_sq_mem_spectrum _ hs, gram_fromBlocks_zero,
      mem_spectrum_real_iff_exists_mulVec_eq_smul, mem_spectrum_real_iff_exists_mulVec_eq_smul,
      mem_spectrum_real_iff_exists_mulVec_eq_smul]
    constructor
    · rintro ⟨x, hx0, hmul⟩
      obtain ⟨(i | j), hij⟩ := Function.ne_iff.mp hx0
      · refine Or.inl ⟨x ∘ Sum.inl, fun h0 ↦ hij (congr_fun h0 i), funext fun k ↦ ?_⟩
        simpa [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks] using
          congr_fun hmul (Sum.inl k)
      · refine Or.inr ⟨x ∘ Sum.inr, fun h0 ↦ hij (congr_fun h0 j), funext fun k ↦ ?_⟩
        simpa [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks] using
          congr_fun hmul (Sum.inr k)
    · rintro (⟨x, hx0, hmul⟩ | ⟨y, hy0, hmul⟩)
      · refine ⟨Sum.elim x 0, fun h0 ↦ hx0 (funext fun i ↦ congr_fun h0 (Sum.inl i)), ?_⟩
        ext (i | j)
        · simpa [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks] using congr_fun hmul i
        · simp [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks]
      · refine ⟨Sum.elim 0 y, fun h0 ↦ hy0 (funext fun j ↦ congr_fun h0 (Sum.inr j)), ?_⟩
        ext (i | j)
        · simp [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks]
        · simpa [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks] using congr_fun hmul j
  · simp [posSingularValueSet_def, hs]

/-- **Coupled two-block TSVD action on stacked right-hand sides.** -/
theorem truncSvdPinv_fromBlocks_zero_mulVec_elim (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜)
    (tol : ℝ) (b₁ : m₁ → 𝕜) (b₂ : m₂ → 𝕜) :
    (fromBlocks A 0 0 B).truncSvdPinv tol *ᵥ Sum.elim b₁ b₂ =
      Sum.elim (A.truncSvdPinv tol *ᵥ b₁) (B.truncSvdPinv tol *ᵥ b₂) := by
  rw [truncSvdPinv_fromBlocks_zero]
  ext (i | j) <;> simp [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks]

/-- **Equal-tolerance collapse for two-block TSVD regularization.** -/
theorem fromBlocks_truncSvdPinv_eq_of_eq_tol (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜)
    {tol₁ tol₂ : ℝ} (h : tol₁ = tol₂) :
    fromBlocks (A.truncSvdPinv tol₁) 0 0 (B.truncSvdPinv tol₂) =
      (fromBlocks A 0 0 B).truncSvdPinv tol₁ := by
  rw [h, truncSvdPinv_fromBlocks_zero]

end BlockDiagonal

/-! ### 5. Concrete `Fin 2` witnesses and two-block tolerance separation -/

section Witnesses

private lemma nonneg_two_one_fin_two : ∀ i : Fin 2, 0 ≤ (![(2 : ℝ), 1] i) := fun i ↦ by
  fin_cases i <;> norm_num

private lemma truncSvdTol_diag_two_one_eq (tol : ℝ) :
    (diagonal ![(2 : ℝ), 1]).truncSvdTol tol =
      diagonal (fun i : Fin 2 ↦
        if 0 < ![(2 : ℝ), 1] i ∧ tol ≤ ![(2 : ℝ), 1] i then ![(2 : ℝ), 1] i else 0) := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    truncSvdTol_diagonal_ofReal (𝕜 := ℝ) nonneg_two_one_fin_two tol

private lemma truncSvdPinv_diag_two_one_eq (tol : ℝ) :
    (diagonal ![(2 : ℝ), 1]).truncSvdPinv tol =
      diagonal (fun i : Fin 2 ↦
        if 0 < ![(2 : ℝ), 1] i ∧ tol ≤ ![(2 : ℝ), 1] i then (![(2 : ℝ), 1] i)⁻¹ else 0) := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    truncSvdPinv_diagonal_ofReal (𝕜 := ℝ) nonneg_two_one_fin_two tol

/-- Concrete `Fin 2` witness: `(diagonal ![2, 1]).posSingularValueSet = {1, 2}`. -/
theorem posSingularValueSet_diag_two_one_fin_two :
    (diagonal ![(2 : ℝ), 1]).posSingularValueSet = {1, 2} := by
  have h : (diagonal ![(2 : ℝ), 1]).posSingularValueSet =
      {s : ℝ | 0 < s ∧ ∃ i : Fin 2, ![(2 : ℝ), 1] i = s} := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      posSingularValueSet_diagonal_ofReal (𝕜 := ℝ) nonneg_two_one_fin_two
  ext s; rw [h]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨fun ⟨_, h'⟩ ↦ by rcases h' with rfl | rfl <;> simp,
    fun h' ↦ by rcases h' with rfl | rfl <;> norm_num⟩

/-- Low-tolerance witness on `Fin 2`:
`(diagonal ![2, 1]).truncSvdTol (1 / 2) = diagonal ![2, 1]`. -/
theorem truncSvdTol_diag_two_one_fin_two_low :
    (diagonal ![(2 : ℝ), 1]).truncSvdTol (1 / 2) = diagonal ![(2 : ℝ), 1] := by
  rw [truncSvdTol_diag_two_one_eq]; congr 1; funext i; fin_cases i <;> norm_num

/-- Low-tolerance witness on `Fin 2`:
`(diagonal ![2, 1]).truncSvdPinv (1 / 2) = diagonal ![2⁻¹, 1]`. -/
theorem truncSvdPinv_diag_two_one_fin_two_low :
    (diagonal ![(2 : ℝ), 1]).truncSvdPinv (1 / 2) = diagonal ![(2 : ℝ)⁻¹, 1] := by
  rw [truncSvdPinv_diag_two_one_eq]; congr 1; funext i; fin_cases i <;> norm_num

/-- Mid-tolerance witness on `Fin 2`:
`(diagonal ![2, 1]).truncSvdTol (3 / 2) = diagonal ![2, 0]`. -/
theorem truncSvdTol_diag_two_one_fin_two_mid :
    (diagonal ![(2 : ℝ), 1]).truncSvdTol (3 / 2) = diagonal ![(2 : ℝ), 0] := by
  rw [truncSvdTol_diag_two_one_eq]; congr 1; funext i; fin_cases i <;> norm_num

/-- Mid-tolerance witness on `Fin 2`:
`(diagonal ![2, 1]).truncSvdPinv (3 / 2) = diagonal ![2⁻¹, 0]`. -/
theorem truncSvdPinv_diag_two_one_fin_two_mid :
    (diagonal ![(2 : ℝ), 1]).truncSvdPinv (3 / 2) = diagonal ![(2 : ℝ)⁻¹, 0] := by
  rw [truncSvdPinv_diag_two_one_eq]; congr 1; funext i; fin_cases i <;> norm_num

/-- High-tolerance witness on `Fin 2`: `(diagonal ![2, 1]).truncSvdTol 3 = 0`. -/
theorem truncSvdTol_diag_two_one_fin_two_high :
    (diagonal ![(2 : ℝ), 1]).truncSvdTol 3 = 0 := by
  refine truncSvdTol_eq_zero_of_forall_lt fun s hs ↦ ?_
  rw [posSingularValueSet_diag_two_one_fin_two] at hs
  rcases hs with rfl | rfl <;> norm_num

/-- High-tolerance witness on `Fin 2`: `(diagonal ![2, 1]).truncSvdPinv 3 = 0`. -/
theorem truncSvdPinv_diag_two_one_fin_two_high :
    (diagonal ![(2 : ℝ), 1]).truncSvdPinv 3 = 0 := by
  refine truncSvdPinv_eq_zero_of_forall_lt fun s hs ↦ ?_
  rw [posSingularValueSet_diag_two_one_fin_two] at hs
  rcases hs with rfl | rfl <;> norm_num

/-- **Strict separation of independent two-block tolerances from coupled single-tolerance TSVD.**
With `A = diagonal ![2, 1]` on `Fin 2` over `ℝ` and distinct tolerances `tol₁ = 3 / 2` and
`tol₂ = 1 / 2`, `fromBlocks (A.truncSvdPinv tol₁) 0 0 (A.truncSvdPinv tol₂)` differs from
`(fromBlocks A 0 0 A).truncSvdPinv tol` for every single coupled tolerance `tol : ℝ`. -/
theorem exists_two_block_truncSvdPinv_ne_coupled_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (tol₁ tol₂ : ℝ),
      ∀ tol : ℝ,
        fromBlocks (A.truncSvdPinv tol₁) 0 0 (B.truncSvdPinv tol₂) ≠
          (fromBlocks A 0 0 B).truncSvdPinv tol := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 1]
  refine ⟨A, A, 3 / 2, 1 / 2, fun tol h ↦ ?_⟩
  rw [truncSvdPinv_fromBlocks_zero] at h
  have h1 := congr_fun₂ h (Sum.inl 1) (Sum.inl 1)
  have h2 := congr_fun₂ h (Sum.inr 1) (Sum.inr 1)
  simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₂] at h1 h2
  have heq : A.truncSvdPinv (3 / 2) 1 1 = A.truncSvdPinv (1 / 2) 1 1 := h1.trans h2.symm
  dsimp only [A] at heq
  rw [truncSvdPinv_diag_two_one_fin_two_mid, truncSvdPinv_diag_two_one_fin_two_low] at heq
  simp at heq

end Witnesses

end Matrix
