module

public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import PaperLib.LinearAlgebra.Matrix.SpectralPart
public import Mathlib.Algebra.Field.Subfield.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Pencil Inertia, Minimum-Rank PSD Correction, and Unnormalized `K`-Orthogonalization

Inertia calculus for Hermitian matrices, restricted real symmetric matrix pencils `(A, D)` on
full-column-rank subspaces `Z`, minimum-rank positive-semidefinite (PSD) corrections and spectral
thresholds, radical-free `K`-orthogonalization preserving arbitrary subfields of `ℝ`, exact
low-rank spectral factorization, and Euclidean operator-norm Gram perturbation bounds.

## Main declarations

- **Negative inertia calculus**: `Matrix.isHermitian_transpose_mul_mul`,
  `Matrix.isHermitian_mul_mul_transpose`, `Matrix.IsHermitian.negInertia_congr_eq`,
  `Matrix.IsHermitian.negInertia_eq_card_eigenvaluesInc`,
  `Matrix.IsHermitian.negInertia_eq_zero_iff_posSemidef`, `Matrix.PosSemidef.negInertia_eq_zero`,
  `Matrix.IsHermitian.negInertia_conjTranspose_mul_mul`,
  `Matrix.IsHermitian.negInertia_transpose_mul_mul`,
  `Matrix.IsHermitian.negInertia_mul_mul_transpose`,
  `Matrix.IsHermitian.negInertia_le_of_sub_posSemidef`,
  `Matrix.IsHermitian.negInertia_le_rank_of_add_posSemidef`.
- **Restricted symmetric matrix pencils, minimum-rank PSD correction, and thresholds**:
  `Matrix.PosDef.posDef_cfcSqrt`, `Matrix.pencilNormalized`, `Matrix.pencilNormalized_def`,
  `Matrix.isHermitian_pencilNormalized`, `Matrix.eigenvaluesInc_pencilNormalized_mul_of_isUnit_det`,
  `Matrix.negInertia_pencil_add_smul_eq_card_lt`, `Matrix.IsHermitian.rank_posPart`,
  `Matrix.pencilCorrection`, `Matrix.pencilCorrection_def`, `Matrix.pencil_min_rank_psd_correction`,
  `Matrix.pencilThreshold`, `Matrix.pencilThreshold_def`, `Matrix.pencilThreshold_nonneg`,
  `Matrix.card_eigenvalues_lt_neg_le_iff_pencilThreshold_le`,
  `Matrix.pencilThreshold_le_of_smul_add_posSemidef`.
- **Unnormalized `K`-orthogonalization, low-rank factorization, and Gram perturbation**:
  `Matrix.dotProduct_mulVec_eq_zero_of_generalized_eigenvector`, `Matrix.kOrthogPrefixMatrix`,
  `Matrix.kOrthogPrefixMatrix_apply`, `Matrix.unnormalizedKOrthog`,
  `Matrix.unnormalizedKOrthog_def`, `Matrix.unnormalizedKOrthog_zero`,
  `Matrix.unnormalizedKOrthog_mem_subfield`, `Matrix.unnormalizedKOrthog_ne_zero`,
  `Matrix.dotProduct_mulVec_unnormalizedKOrthog_pos`,
  `Matrix.dotProduct_mulVec_unnormalizedKOrthog_eq_zero_of_ne`,
  `Matrix.unnormalizedKOrthog_mem_ker_sub_smul`, `Matrix.exists_pencilCorrection_low_rank_factor`,
  `Matrix.l2_opNorm_gram_sub_le`, `Matrix.abs_dotProduct_gram_sub_mulVec_le`.
- **Non-vacuity and sharpness witnesses (`Fin 2`)**:
  `Matrix.pencilInertia_finTwo_witness`, `Matrix.pencilInertia_rank_lower_bound_sharp_finTwo`.
-/

@[expose] public section

open scoped ComplexOrder Finset InnerProductSpace Matrix MatrixOrder Polynomial

namespace Matrix

/-! ### 1. Negative Inertia: Ascending Counts, Congruence, Loewner, and PSD Rank Bound -/

section NegInertia

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- `Bᵀ * A * B` is Hermitian whenever `A` is Hermitian over a `TrivialStar` ring. -/
theorem isHermitian_transpose_mul_mul {R m n : Type*} [NonUnitalSemiring R] [StarRing R]
    [TrivialStar R] [Fintype m] {A : Matrix m m R} (B : Matrix m n R) (hA : A.IsHermitian) :
    (Bᵀ * A * B).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul B hA

/-- `B * A * Bᵀ` is Hermitian whenever `A` is Hermitian over a `TrivialStar` ring. -/
theorem isHermitian_mul_mul_transpose {R m n : Type*} [NonUnitalSemiring R] [StarRing R]
    [TrivialStar R] [Fintype m] {A : Matrix m m R} (B : Matrix n m R) (hA : A.IsHermitian) :
    (B * A * Bᵀ).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_mul_conjTranspose B hA

/-- `IsHermitian.negInertia` depends only on the matrix, not on the proof of Hermiticity. -/
theorem IsHermitian.negInertia_congr_eq {A B : Matrix ι ι 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.negInertia = hB.negInertia := by
  subst h; rfl

/-- `negInertia` equals the number of strictly negative entries in `eigenvaluesInc`. -/
theorem IsHermitian.negInertia_eq_card_eigenvaluesInc [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) :
    hA.negInertia = #{i : Fin (Fintype.card ι) | hA.eigenvaluesInc i < 0} := by
  rw [hA.negInertia_def, hA.card_eigenvalues_eq_card_eigenvaluesInc (fun x ↦ x < 0)]

/-- A Hermitian matrix has zero negative inertia if and only if it is positive semidefinite. -/
@[simp, grind =]
theorem IsHermitian.negInertia_eq_zero_iff_posSemidef {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    hA.negInertia = 0 ↔ A.PosSemidef := by
  classical
  rw [hA.negInertia_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    hA.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  simp only [Finset.mem_univ, forall_true_left, not_lt, Pi.zero_apply]

/-- Every positive semidefinite matrix has zero negative inertia. -/
theorem PosSemidef.negInertia_eq_zero {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    hA.isHermitian.negInertia = 0 :=
  hA.isHermitian.negInertia_eq_zero_iff_posSemidef.mpr hA

/-- **Sylvester's law of inertia (`Cᴴ * A * C`)**: invertible right `*`-congruence preserves
`negInertia`. -/
theorem IsHermitian.negInertia_conjTranspose_mul_mul [DecidableEq ι] {A C : Matrix ι ι 𝕜}
    (hC : IsUnit C.det) (hA : A.IsHermitian) :
    (isHermitian_conjTranspose_mul_mul C hA).negInertia = hA.negInertia := by
  have hCH : IsUnit Cᴴ.det := by rw [det_conjTranspose]; exact hC.star
  rw [IsHermitian.negInertia_congr_eq (by rw [conjTranspose_conjTranspose])
    (isHermitian_conjTranspose_mul_mul C hA) (isHermitian_mul_mul_conjTranspose Cᴴ hA)]
  exact hA.negInertia_congr hCH

/-- **Sylvester's law of inertia (`Cᵀ * A * C`)**: real congruence preserves `negInertia`. -/
theorem IsHermitian.negInertia_transpose_mul_mul [DecidableEq ι] {A C : Matrix ι ι ℝ}
    (hC : IsUnit C.det) (hA : A.IsHermitian) :
    (isHermitian_transpose_mul_mul C hA).negInertia = hA.negInertia :=
  (IsHermitian.negInertia_congr_eq (by rw [conjTranspose_eq_transpose_of_trivial])
    _ (isHermitian_conjTranspose_mul_mul C hA)).trans (hA.negInertia_conjTranspose_mul_mul hC)

/-- **Sylvester's law of inertia (`C * A * Cᵀ`)**: left real congruence preserves `negInertia`. -/
theorem IsHermitian.negInertia_mul_mul_transpose [DecidableEq ι] {A C : Matrix ι ι ℝ}
    (hC : IsUnit C.det) (hA : A.IsHermitian) :
    (isHermitian_mul_mul_transpose C hA).negInertia = hA.negInertia :=
  (IsHermitian.negInertia_congr_eq (by rw [conjTranspose_eq_transpose_of_trivial])
    _ (isHermitian_mul_mul_conjTranspose C hA)).trans (hA.negInertia_congr hC)

/-- **Loewner antitonicity**: `(B - A).PosSemidef → hB.negInertia ≤ hA.negInertia`. -/
theorem IsHermitian.negInertia_le_of_sub_posSemidef {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef) :
    hB.negInertia ≤ hA.negInertia := by
  have hadd := hA.negInertia_add_le_of_negInertia_eq_zero hBA.isHermitian hBA.negInertia_eq_zero
  rwa [IsHermitian.negInertia_congr_eq (add_sub_cancel A B) (hA.add hBA.isHermitian) hB] at hadd

/-- **PSD completion rank lower bound**: if `P.PosSemidef` and `(M + P).PosSemidef`, then
`hM.negInertia ≤ P.rank`. -/
theorem IsHermitian.negInertia_le_rank_of_add_posSemidef {M P : Matrix ι ι 𝕜}
    (hM : M.IsHermitian) (hP : P.PosSemidef) (hMP : (M + P).PosSemidef) :
    hM.negInertia ≤ P.rank := by
  have hsub := hMP.isHermitian.negInertia_add_le hP.isHermitian.neg
  rw [IsHermitian.negInertia_congr_eq (add_neg_cancel_right M P)
      (hMP.isHermitian.add hP.isHermitian.neg) hM,
    hMP.negInertia_eq_zero, zero_add, hP.isHermitian.negInertia_neg] at hsub
  have hrk := hP.isHermitian.posInertia_add_negInertia_eq_rank
  rw [hP.negInertia_eq_zero, add_zero] at hrk; exact hsub.trans_eq hrk

end NegInertia

/-! ### 2. Generalized Symmetric Matrix Pencils, Minimum-Rank PSD Correction, and Thresholds -/

section PencilHelpers

variable {V S : Type*} [Fintype V] [Fintype S]

private lemma posDef_transpose_mul_mul_of_injective {D : Matrix V V ℝ} (hD : D.PosDef)
    {Z : Matrix V S ℝ} (hZ : Function.Injective Z.mulVec) : (Zᵀ * D * Z).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same hZ

private lemma sqrt_isHermitian
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix S S ℝ) IsSelfAdjoint]
    (M : Matrix S S ℝ) : (CFC.sqrt M).IsHermitian :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian

private lemma sqrt_transpose_eq_self
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix S S ℝ) IsSelfAdjoint]
    (M : Matrix S S ℝ) : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (sqrt_isHermitian M).eq

private lemma inv_sqrt_transpose_eq_self [DecidableEq S] (M : Matrix S S ℝ) :
    ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (sqrt_isHermitian M).inv.eq

/-- For positive-definite `K`, `CFC.sqrt K` is positive definite, symmetric, and invertible. -/
theorem PosDef.posDef_cfcSqrt [DecidableEq S] {K : Matrix S S ℝ} (hK : K.PosDef) :
    (CFC.sqrt K).PosDef ∧ IsUnit (CFC.sqrt K).det := by
  have hunit : IsUnit (CFC.sqrt K) := hK.isStrictlyPositive.isUnit_cfcSqrt K
  exact ⟨posDef_iff_posSemidef_and_mulVec_injective.mpr
    ⟨Matrix.LE.le.posSemidef (CFC.sqrt_nonneg K), mulVec_injective_of_isUnit hunit⟩,
    (isUnit_iff_isUnit_det _).mp hunit⟩

private lemma inv_sqrt_mul_self_mul_inv_sqrt [DecidableEq S] {K : Matrix S S ℝ} (hK : K.PosDef) :
    (CFC.sqrt K)⁻¹ * K * (CFC.sqrt K)⁻¹ = 1 := by
  have hdet := hK.posDef_cfcSqrt.2
  calc (CFC.sqrt K)⁻¹ * K * (CFC.sqrt K)⁻¹
      = (CFC.sqrt K)⁻¹ * (CFC.sqrt K * CFC.sqrt K) * (CFC.sqrt K)⁻¹ := by
        rw [CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg]
    _ = ((CFC.sqrt K)⁻¹ * CFC.sqrt K) * (CFC.sqrt K * (CFC.sqrt K)⁻¹) := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hdet, mul_nonsing_inv _ hdet, Matrix.mul_one]

private lemma sqrt_mul_inv_sqrt_conj [DecidableEq S] {K : Matrix S S ℝ} (hK : K.PosDef)
    (M : Matrix S S ℝ) : CFC.sqrt K * ((CFC.sqrt K)⁻¹ * M * (CFC.sqrt K)⁻¹) * CFC.sqrt K = M := by
  have hdet := hK.posDef_cfcSqrt.2
  rw [show CFC.sqrt K * ((CFC.sqrt K)⁻¹ * M * (CFC.sqrt K)⁻¹) * CFC.sqrt K =
      (CFC.sqrt K * (CFC.sqrt K)⁻¹) * M * ((CFC.sqrt K)⁻¹ * CFC.sqrt K) by
    simp only [Matrix.mul_assoc], mul_nonsing_inv _ hdet, nonsing_inv_mul _ hdet,
    Matrix.one_mul, Matrix.mul_one]

/-- Normalized restricted matrix `(CFC.sqrt (Zᵀ * D * Z))⁻¹ * (Zᵀ * A * Z) *
(CFC.sqrt (Zᵀ * D * Z))⁻¹` of a real matrix pencil `(A, D)` on `Z`. -/
noncomputable def pencilNormalized [DecidableEq S] (A D : Matrix V V ℝ)
    (Z : Matrix V S ℝ) : Matrix S S ℝ :=
  (CFC.sqrt (Zᵀ * D * Z))⁻¹ * (Zᵀ * A * Z) * (CFC.sqrt (Zᵀ * D * Z))⁻¹

/-- Definitional unfolding of `pencilNormalized`. -/
theorem pencilNormalized_def [DecidableEq S] (A D : Matrix V V ℝ) (Z : Matrix V S ℝ) :
    pencilNormalized A D Z =
      (CFC.sqrt (Zᵀ * D * Z))⁻¹ * (Zᵀ * A * Z) * (CFC.sqrt (Zᵀ * D * Z))⁻¹ := rfl

/-- `pencilNormalized A D Z` is symmetric (`IsHermitian`) whenever `A` is symmetric. -/
theorem isHermitian_pencilNormalized [DecidableEq S] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (D : Matrix V V ℝ) (Z : Matrix V S ℝ) : (pencilNormalized A D Z).IsHermitian := by
  rw [pencilNormalized_def]
  simpa only [inv_sqrt_transpose_eq_self (Zᵀ * D * Z)] using
    isHermitian_transpose_mul_mul (CFC.sqrt (Zᵀ * D * Z))⁻¹ (isHermitian_transpose_mul_mul Z hA)

private lemma inv_sqrt_pencil_add_smul [DecidableEq S] {A D : Matrix V V ℝ} (hD : D.PosDef)
    {Z : Matrix V S ℝ} (hZ : Function.Injective Z.mulVec) (t : ℝ) :
    let K := Zᵀ * D * Z
    ((CFC.sqrt K)⁻¹)ᵀ * (Zᵀ * (A + t • D) * Z) * (CFC.sqrt K)⁻¹ =
      pencilNormalized A D Z + t • 1 := by
  intro K; have hK : K.PosDef := posDef_transpose_mul_mul_of_injective hD hZ
  rw [inv_sqrt_transpose_eq_self, show Zᵀ * (A + t • D) * Z = Zᵀ * A * Z + t • K by
    simp only [K, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul],
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    inv_sqrt_mul_self_mul_inv_sqrt hK]; rfl

/-- Right-multiplying `Z` by invertible `C` preserves `eigenvaluesInc` of `pencilNormalized`. -/
theorem eigenvaluesInc_pencilNormalized_mul_of_isUnit_det [DecidableEq S] {A D : Matrix V V ℝ}
    (hA : A.IsHermitian) (hD : D.PosDef) {Z : Matrix V S ℝ} (hZ : Function.Injective Z.mulVec)
    {C : Matrix S S ℝ} (hC : IsUnit C.det) :
    (isHermitian_pencilNormalized hA D (Z * C)).eigenvaluesInc =
      (isHermitian_pencilNormalized hA D Z).eigenvaluesInc := by
  have hZC : Function.Injective (Z * C).mulVec := fun x y hxy ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hxy
    exact mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det C).mpr hC) (hZ hxy)
  let K := Zᵀ * D * Z; let KC := (Z * C)ᵀ * D * (Z * C)
  have hK : K.PosDef := posDef_transpose_mul_mul_of_injective hD hZ
  have hKC : KC.PosDef := posDef_transpose_mul_mul_of_injective hD hZC
  have hSK_det : IsUnit (CFC.sqrt K).det := hK.posDef_cfcSqrt.2
  let W : Matrix S S ℝ := CFC.sqrt K * C * (CFC.sqrt KC)⁻¹
  have hSK_sq : CFC.sqrt K * CFC.sqrt K = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hWHW : Wᴴ * W = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial, show Wᵀ * W =
      (CFC.sqrt KC)⁻¹ * (Cᵀ * (CFC.sqrt K * CFC.sqrt K) * C) * (CFC.sqrt KC)⁻¹ by
        simp only [W, transpose_mul, sqrt_transpose_eq_self, inv_sqrt_transpose_eq_self,
          Matrix.mul_assoc], hSK_sq,
      show Cᵀ * K * C = KC by simp only [KC, K, transpose_mul, Matrix.mul_assoc]]
    exact inv_sqrt_mul_self_mul_inv_sqrt hKC
  have hconj : Wᴴ * pencilNormalized A D Z * W = pencilNormalized A D (Z * C) := by
    rw [conjTranspose_eq_transpose_of_trivial, show Wᵀ = (CFC.sqrt KC)⁻¹ * (Cᵀ * CFC.sqrt K) by
      simp only [W, transpose_mul, sqrt_transpose_eq_self, inv_sqrt_transpose_eq_self,
        Matrix.mul_assoc], pencilNormalized_def, pencilNormalized_def]
    have hL : Cᵀ * CFC.sqrt K * (CFC.sqrt K)⁻¹ = Cᵀ := by
      rw [Matrix.mul_assoc, mul_nonsing_inv _ hSK_det, Matrix.mul_one]
    have hR : (CFC.sqrt K)⁻¹ * CFC.sqrt K * C = C := by
      rw [nonsing_inv_mul _ hSK_det, Matrix.one_mul]
    rw [show (CFC.sqrt KC)⁻¹ * (Cᵀ * CFC.sqrt K) *
        ((CFC.sqrt K)⁻¹ * (Zᵀ * A * Z) * (CFC.sqrt K)⁻¹) * (CFC.sqrt K * C * (CFC.sqrt KC)⁻¹) =
        (CFC.sqrt KC)⁻¹ * ((Cᵀ * CFC.sqrt K * (CFC.sqrt K)⁻¹) * (Zᵀ * A * Z) *
          ((CFC.sqrt K)⁻¹ * CFC.sqrt K * C)) * (CFC.sqrt KC)⁻¹ by simp only [Matrix.mul_assoc],
      hL, hR]
    simp only [KC, transpose_mul, Matrix.mul_assoc]
  ext i
  rw [← (isHermitian_pencilNormalized hA D Z).eigenvaluesInc_conjTranspose_mul_mul_of_unitary hWHW,
    IsHermitian.eigenvaluesInc_congr hconj]

/-- Spectral shift identity: `negInertia (Zᵀ * (A + t • D) * Z)` equals the number of eigenvalues of
`pencilNormalized A D Z` strictly below `-t`. -/
theorem negInertia_pencil_add_smul_eq_card_lt [DecidableEq S] {A D : Matrix V V ℝ}
    (hA : A.IsHermitian) (hD : D.PosDef) {Z : Matrix V S ℝ} (hZ : Function.Injective Z.mulVec)
    (t : ℝ) :
    (isHermitian_transpose_mul_mul Z
        (hA.add (hD.isHermitian.smul (IsSelfAdjoint.all t)))).negInertia =
      #{i : S | (isHermitian_pencilNormalized hA D Z).eigenvalues i < -t} := by
  let K := Zᵀ * D * Z
  have hSK_inv_det : IsUnit ((CFC.sqrt K)⁻¹).det :=
    isUnit_nonsing_inv_det _ (posDef_transpose_mul_mul_of_injective hD hZ).posDef_cfcSqrt.2
  let H := pencilNormalized A D Z
  have hH : H.IsHermitian := isHermitian_pencilNormalized hA D Z
  let hZADZ := isHermitian_transpose_mul_mul Z (hA.add (hD.isHermitian.smul (IsSelfAdjoint.all t)))
  let p : ℝ[X] := Polynomial.X + Polynomial.C t
  have hp_eq : Polynomial.aeval H p = H + t • 1 := by simp [p, Algebra.algebraMap_eq_smul_one]
  rw [← hZADZ.negInertia_transpose_mul_mul hSK_inv_det,
    IsHermitian.negInertia_congr_eq ((inv_sqrt_pencil_add_smul hD hZ t).trans hp_eq.symm)
      (isHermitian_transpose_mul_mul (CFC.sqrt K)⁻¹ hZADZ) (hH.aeval p),
    (hH.aeval p).negInertia_def, hH.card_eigenvalues_aeval p (fun x ↦ x < 0)]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  simp only [p, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For a real symmetric matrix `Q`, `hQ.posPart` has rank equal to `hQ.posInertia`. -/
theorem IsHermitian.rank_posPart [DecidableEq S] {Q : Matrix S S ℝ} (hQ : Q.IsHermitian) :
    hQ.posPart.rank = hQ.posInertia := by
  have hspec : hQ.posPart = (hQ.eigenvectorUnitary : Matrix S S ℝ) *
      diagonal (fun i ↦ max (hQ.eigenvalues i) 0) * ((hQ.eigenvectorUnitary : Matrix S S ℝ))ᴴ := by
    rw [hQ.posPart_def, hQ.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose]; rfl
  have hU : IsUnit ((hQ.eigenvectorUnitary : Matrix S S ℝ)).det :=
    (isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  have hUH : IsUnit ((hQ.eigenvectorUnitary : Matrix S S ℝ))ᴴ.det := by
    rw [det_conjTranspose]; exact hU.star
  rw [hspec, rank_mul_eq_left_of_isUnit_det _ _ hUH, rank_mul_eq_right_of_isUnit_det _ _ hU,
    rank_diagonal, hQ.posInertia_def, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.filter_congr fun i _ ↦
    ⟨fun h ↦ by by_contra hle; push Not at hle; exact h (max_eq_right hle),
      fun h ↦ (h.trans_le (le_max_left _ _)).ne'⟩)

/-- Canonical minimum-rank PSD correction `D * U * (-(H + t • 1)).posPart * Uᵀ * D`. -/
noncomputable def pencilCorrection [DecidableEq S] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (D : Matrix V V ℝ) (Z : Matrix V S ℝ) (t : ℝ) : Matrix V V ℝ :=
  let U := Z * (CFC.sqrt (Zᵀ * D * Z))⁻¹
  let hHt := ((isHermitian_pencilNormalized hA D Z).add
    (isHermitian_one.smul (IsSelfAdjoint.all t))).neg
  D * U * hHt.posPart * Uᵀ * D

/-- Definitional unfolding of `pencilCorrection`. -/
theorem pencilCorrection_def [DecidableEq S] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (D : Matrix V V ℝ) (Z : Matrix V S ℝ) (t : ℝ) :
    pencilCorrection hA D Z t =
      let U := Z * (CFC.sqrt (Zᵀ * D * Z))⁻¹
      let hHt := ((isHermitian_pencilNormalized hA D Z).add
        (isHermitian_one.smul (IsSelfAdjoint.all t))).neg
      D * U * hHt.posPart * Uᵀ * D := rfl

/-- **Minimum-rank PSD correction theorem for restricted symmetric matrix pencils**. -/
theorem pencil_min_rank_psd_correction [DecidableEq S]
    {A D : Matrix V V ℝ} (hA : A.IsHermitian) (hD : D.PosDef)
    {Z : Matrix V S ℝ} (hZ : Function.Injective Z.mulVec) {t : ℝ} (ht : 0 ≤ t)
    (hDA : (D + A).PosSemidef) :
    let hM := isHermitian_transpose_mul_mul Z (hA.add (hD.isHermitian.smul (IsSelfAdjoint.all t)))
    let Pstar := pencilCorrection hA D Z t
    (∀ P : Matrix V V ℝ, P.PosSemidef → (Zᵀ * (A + t • D + P) * Z).PosSemidef →
      hM.negInertia ≤ P.rank) ∧
    Pstar.PosSemidef ∧ (D - Pstar).PosSemidef ∧
    (Zᵀ * (A + t • D + Pstar) * Z).PosSemidef ∧ Pstar.rank = hM.negInertia := by
  classical
  intro hM Pstar
  let K := Zᵀ * D * Z
  have hK : K.PosDef := posDef_transpose_mul_mul_of_injective hD hZ
  have hSK_det : IsUnit (CFC.sqrt K).det := hK.posDef_cfcSqrt.2
  have hSK_inv_det : IsUnit ((CFC.sqrt K)⁻¹).det := isUnit_nonsing_inv_det _ hSK_det
  let U := Z * (CFC.sqrt K)⁻¹; let H := pencilNormalized A D Z
  have hH : H.IsHermitian := isHermitian_pencilNormalized hA D Z
  let hHt := (hH.add (isHermitian_one.smul (IsSelfAdjoint.all t))).neg; let R := hHt.posPart
  have hD_tr : Dᵀ = D := by simpa only [conjTranspose_eq_transpose_of_trivial] using hD.1.eq
  have hSD_sq : CFC.sqrt D * CFC.sqrt D = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hSK_sq : CFC.sqrt K * CFC.sqrt K = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P hP hZMP
    have hsplit : Zᵀ * (A + t • D + P) * Z = Zᵀ * (A + t • D) * Z + Zᵀ * P * Z := by
      simp only [Matrix.mul_add, Matrix.add_mul]
    have hZPZ : (Zᵀ * P * Z).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hP.conjTranspose_mul_mul_same Z
    exact (hM.negInertia_le_rank_of_add_posSemidef hZPZ (hsplit ▸ hZMP)).trans
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  · rw [show Pstar = (Uᵀ * D)ᴴ * R * (Uᵀ * D) by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hD_tr, transpose_transpose]
      change D * U * R * Uᵀ * D = D * U * R * (Uᵀ * D); simp only [Matrix.mul_assoc]]
    exact hHt.posPart_posSemidef.conjTranspose_mul_mul_same (Uᵀ * D)
  · let Q := CFC.sqrt D * U
    have hQTQ : Qᵀ * Q = 1 := by
      rw [show Qᵀ * Q = (CFC.sqrt K)⁻¹ * (Zᵀ * (CFC.sqrt D * CFC.sqrt D) * Z) * (CFC.sqrt K)⁻¹ by
        simp only [Q, U, transpose_mul, sqrt_transpose_eq_self, inv_sqrt_transpose_eq_self,
          Matrix.mul_assoc], hSD_sq]
      exact inv_sqrt_mul_self_mul_inv_sqrt hK
    have h1H : (1 + H).PosSemidef := by
      have hZDA : (Zᵀ * (D + A) * Z).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hDA.conjTranspose_mul_mul_same Z
      have hU_psd : (Uᵀ * (D + A) * U).PosSemidef := by
        rw [show Uᵀ * (D + A) * U = ((CFC.sqrt K)⁻¹)ᴴ * (Zᵀ * (D + A) * Z) * (CFC.sqrt K)⁻¹ by
          simp only [U, conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc]]
        exact hZDA.conjTranspose_mul_mul_same _
      have hUDU : Uᵀ * D * U = 1 := by
        rw [show Uᵀ * D * U = (CFC.sqrt K)⁻¹ * K * (CFC.sqrt K)⁻¹ by
          simp only [U, K, transpose_mul, inv_sqrt_transpose_eq_self, Matrix.mul_assoc]]
        exact inv_sqrt_mul_self_mul_inv_sqrt hK
      have hUAU : Uᵀ * A * U = H := by
        simp only [U, H, pencilNormalized_def, K, transpose_mul, inv_sqrt_transpose_eq_self,
          Matrix.mul_assoc]
      rwa [← show Uᵀ * (D + A) * U = 1 + H by
        simp only [Matrix.mul_add, Matrix.add_mul, hUDU, hUAU]]
    have h1R : (1 - R).PosSemidef := by
      let M := -(H + t • 1); have hM_herm : M.IsHermitian := hHt
      have h1M : (1 - M).PosSemidef := by
        rw [show 1 - M = (1 + H) + t • 1 by simp only [M]; abel]
        exact h1H.add (PosSemidef.one.smul ht)
      have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) :=
        M.finite_real_spectrum.continuousOn f
      have hle1 : ∀ x ∈ spectrum ℝ M, x ≤ 1 := by
        rw [hM_herm.spectrum_real_eq_range_eigenvalues]; rintro _ ⟨i, rfl⟩
        let v := hM_herm.eigenvectorBasis i
        have hv1 : star v.ofLp ⬝ᵥ v.ofLp = (1 : ℝ) := by
          simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
            hM_herm.eigenvectorBasis.inner_eq_one i
        have hq := h1M.dotProduct_mulVec_nonneg v.ofLp
        rw [sub_mulVec, one_mulVec, hM_herm.mulVec_eigenvectorBasis i, dotProduct_sub,
          dotProduct_smul, hv1, smul_eq_mul, mul_one] at hq; linarith
      have hc1 : cfc (fun _ : ℝ ↦ (1 : ℝ)) M = 1 := by
        rw [cfc_const (1 : ℝ) M hM_herm.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul]
      rw [show 1 - R = cfc (fun x : ℝ ↦ 1 - max x 0) M by
        change 1 - hHt.posPart = _; rw [hHt.posPart_def]
        change 1 - cfc (fun x : ℝ ↦ max x 0) M = _; rw [← hc1, ← cfc_sub _ _ _ (hcont _) (hcont _)]]
      exact posSemidef_cfc_of_nonneg fun x hx ↦ by
        rcases le_total x 0 with hx0 | hx0
        · rw [max_eq_right hx0]; norm_num
        · rw [max_eq_left hx0]; linarith [hle1 x hx]
    have hP_Q : Pstar = CFC.sqrt D * (Q * R * Qᵀ) * CFC.sqrt D := by
      have hDU : D * U = CFC.sqrt D * Q := by simp only [Q, ← Matrix.mul_assoc, hSD_sq]
      have hUTD : Uᵀ * D = Qᵀ * CFC.sqrt D := by
        simp only [Q, transpose_mul, sqrt_transpose_eq_self, Matrix.mul_assoc, hSD_sq]
      change D * U * R * Uᵀ * D = CFC.sqrt D * (Q * R * Qᵀ) * CFC.sqrt D
      rw [show D * U * R * Uᵀ * D = (D * U) * R * (Uᵀ * D) by simp only [Matrix.mul_assoc],
        hDU, hUTD]; simp [Matrix.mul_assoc]
    rw [show D - Pstar = (CFC.sqrt D)ᴴ * (1 - Q * R * Qᵀ) * CFC.sqrt D by
      rw [conjTranspose_eq_transpose_of_trivial, sqrt_transpose_eq_self D,
        hP_Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSD_sq]]
    refine (PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_one.sub (isHermitian_mul_mul_transpose Q hHt.posPart_isHermitian)) fun x ↦ ?_
      ).conjTranspose_mul_mul_same (CFC.sqrt D)
    rw [star_trivial]; let y := Qᵀ *ᵥ x
    have hy_norm : y ⬝ᵥ y ≤ x ⬝ᵥ x := by
      have hproj : 0 ≤ (x - Q *ᵥ y) ⬝ᵥ (x - Q *ᵥ y) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hQy : (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ y := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQTQ, one_mulVec]
      have hxQy : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hxQy, dotProduct_comm (Q *ᵥ y) x,
        hxQy, hQy] at hproj; linarith
    have hRy := h1R.dotProduct_mulVec_nonneg y
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at hRy
    rw [sub_mulVec, one_mulVec, dotProduct_sub, show x ⬝ᵥ (Q * R * Qᵀ) *ᵥ x = y ⬝ᵥ R *ᵥ y by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]]; linarith
  · have hZDU : Zᵀ * D * U = CFC.sqrt K := by
      calc Zᵀ * D * U = K * (CFC.sqrt K)⁻¹ := by simp only [U, K, Matrix.mul_assoc]
        _ = (CFC.sqrt K * CFC.sqrt K) * (CFC.sqrt K)⁻¹ := by rw [hSK_sq]
        _ = CFC.sqrt K := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hSK_det, Matrix.mul_one]
    have hUTDZ : Uᵀ * D * Z = CFC.sqrt K := by
      rw [show Uᵀ * D * Z = (Zᵀ * D * U)ᵀ by
        simp only [transpose_mul, transpose_transpose, hD_tr, Matrix.mul_assoc],
        hZDU, sqrt_transpose_eq_self K]
    have hZPZ : Zᵀ * Pstar * Z = CFC.sqrt K * R * CFC.sqrt K := by
      change Zᵀ * (D * U * R * Uᵀ * D) * Z = _
      rw [show Zᵀ * (D * U * R * Uᵀ * D) * Z = (Zᵀ * D * U) * R * (Uᵀ * D * Z) by
        simp only [Matrix.mul_assoc], hZDU, hUTDZ]
    have hZAZ_conj : CFC.sqrt K * H * CFC.sqrt K = Zᵀ * A * Z :=
      sqrt_mul_inv_sqrt_conj hK (Zᵀ * A * Z)
    have hZADZ : Zᵀ * (A + t • D) * Z = CFC.sqrt K * (H + t • 1) * CFC.sqrt K := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hZAZ_conj,
        show Zᵀ * D * Z = CFC.sqrt K * 1 * CFC.sqrt K by rw [Matrix.mul_one, hSK_sq]]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hHR : H + t • 1 + R = hHt.negPart := by
      have hsub := hHt.posPart_sub_negPart; change R - hHt.negPart = -(H + t • 1) at hsub
      ext i j; have hij := congrFun (congrFun hsub i) j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply] at hij ⊢; linarith
    rw [show Zᵀ * (A + t • D + Pstar) * Z = (CFC.sqrt K)ᴴ * hHt.negPart * CFC.sqrt K by
      rw [Matrix.mul_add, Matrix.add_mul, hZADZ, hZPZ, ← Matrix.add_mul, ← Matrix.mul_add, hHR,
        conjTranspose_eq_transpose_of_trivial, sqrt_transpose_eq_self K]]
    exact hHt.negPart_posSemidef.conjTranspose_mul_mul_same (CFC.sqrt K)
  · have hDU_inj : Function.Injective (D * U).mulVec := fun x y hxy ↦
      mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hSK_inv_det)
        (hZ (by simpa only [U, mulVec_mulVec] using
          hD.mulVec_injective (by simpa only [mulVec_mulVec] using hxy)))
    have hDU_rank : (D * U).rank = Fintype.card S :=
      (rank_eq_card_iff_mulVec_injective (D * U)).mpr hDU_inj
    have hUTD_rank : (Uᵀ * D).rank = Fintype.card S := by
      rw [← show (D * U)ᵀ = Uᵀ * D by rw [transpose_mul, hD_tr], rank_transpose, hDU_rank]
    have hP_rank : Pstar.rank = R.rank := by
      change (D * U * R * Uᵀ * D).rank = R.rank
      rw [show D * U * R * Uᵀ * D = (D * U) * (R * (Uᵀ * D)) by simp only [Matrix.mul_assoc],
        rank_mul_eq_right_of_rank_eq_card (D * U) _ hDU_rank, ← rank_transpose, transpose_mul,
        rank_mul_eq_right_of_rank_eq_card _ _ (by rw [rank_transpose, hUTD_rank]), rank_transpose]
    rw [hP_rank, hHt.rank_posPart,
      (hH.add (isHermitian_one.smul (IsSelfAdjoint.all t))).posInertia_neg,
      ← hM.negInertia_transpose_mul_mul hSK_inv_det]
    exact IsHermitian.negInertia_congr_eq (inv_sqrt_pencil_add_smul (A := A) hD hZ t).symm _ _

/-- Minimum nonnegative threshold `τ_q`: `max 0 (-λ_q(H))` when `q < |S|`, else `0`. -/
noncomputable def pencilThreshold [DecidableEq S] {H : Matrix S S ℝ} (hH : H.IsHermitian)
    (q : ℕ) : ℝ :=
  if hq : q < Fintype.card S then max 0 (-hH.eigenvaluesInc ⟨q, hq⟩) else 0

/-- Definitional unfolding of `pencilThreshold`. -/
theorem pencilThreshold_def [DecidableEq S] {H : Matrix S S ℝ} (hH : H.IsHermitian) (q : ℕ) :
    pencilThreshold hH q =
      if hq : q < Fintype.card S then max 0 (-hH.eigenvaluesInc ⟨q, hq⟩) else 0 := rfl

/-- The minimum threshold `pencilThreshold hH q` is always nonnegative. -/
theorem pencilThreshold_nonneg [DecidableEq S] {H : Matrix S S ℝ} (hH : H.IsHermitian) (q : ℕ) :
    0 ≤ pencilThreshold hH q := by
  rw [pencilThreshold_def]; split_ifs; exacts [le_max_left 0 _, le_rfl]

/-- Variational threshold characterization: for `t ≥ 0`, `#{i | λ_i(H) < -t} ≤ q ↔ τ_q ≤ t`. -/
theorem card_eigenvalues_lt_neg_le_iff_pencilThreshold_le [DecidableEq S]
    {H : Matrix S S ℝ} (hH : H.IsHermitian) (q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    #{i : S | hH.eigenvalues i < -t} ≤ q ↔ pencilThreshold hH q ≤ t := by
  rw [hH.card_eigenvalues_eq_card_eigenvaluesInc (fun x ↦ x < -t), pencilThreshold_def]
  split_ifs with hq
  · rw [max_le_iff]; refine ⟨fun hcard ↦ ⟨ht, ?_⟩, fun ⟨_, hle⟩ ↦ ?_⟩
    · by_contra hlt; push Not at hlt
      have hsub : Finset.Iic (⟨q, hq⟩ : Fin (Fintype.card S)) ⊆
          Finset.filter (fun i : Fin (Fintype.card S) ↦ hH.eigenvaluesInc i < -t) Finset.univ :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          (hH.eigenvaluesInc_mono (Finset.mem_Iic.mp hi)).trans_lt (by linarith)⟩
      have hc := Finset.card_le_card hsub; rw [Fin.card_Iic] at hc; dsimp only at hc; omega
    · have hsub : Finset.filter (fun i : Fin (Fintype.card S) ↦ hH.eigenvaluesInc i < -t)
          Finset.univ ⊆ Finset.Iio (⟨q, hq⟩ : Fin (Fintype.card S)) := fun i hi ↦ by
        rw [Finset.mem_Iio]; by_contra hge; push Not at hge
        linarith [(Finset.mem_filter.mp hi).2, hH.eigenvaluesInc_mono hge]
      exact (Finset.card_le_card hsub).trans_eq (Fin.card_Iio _)
  · simp only [ht, iff_true]
    exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; omega)

/-- Spectral residual upper bound: if `0 ≤ ϱ` and `(ϱ • D + A).PosSemidef`, then `τ_q ≤ ϱ`. -/
theorem pencilThreshold_le_of_smul_add_posSemidef [DecidableEq S]
    {A D : Matrix V V ℝ} (hA : A.IsHermitian) (hD : D.PosDef)
    {Z : Matrix V S ℝ} (hZ : Function.Injective Z.mulVec) (q : ℕ)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (hϱDA : (ϱ • D + A).PosSemidef) :
    pencilThreshold (isHermitian_pencilNormalized hA D Z) q ≤ ϱ := by
  rw [← card_eigenvalues_lt_neg_le_iff_pencilThreshold_le _ q hϱ,
    ← negInertia_pencil_add_smul_eq_card_lt hA hD hZ ϱ]
  have hpsd : (Zᵀ * (A + ϱ • D) * Z).PosSemidef := by
    rw [add_comm A (ϱ • D), ← conjTranspose_eq_transpose_of_trivial]
    exact hϱDA.conjTranspose_mul_mul_same Z
  rw [hpsd.negInertia_eq_zero]; exact Nat.zero_le q

end PencilHelpers

/-! ### 3. Unnormalized `K`-Orthogonalization, Low-Rank Factorization, and Gram Perturbation -/

section UnnormalizedKOrthog

/-- Generalized eigenvectors of `(Q, K)` belonging to distinct eigenvalues `λ ≠ μ` are
`K`-orthogonal (`u ⬝ᵥ K *ᵥ v = 0`). -/
theorem dotProduct_mulVec_eq_zero_of_generalized_eigenvector {S : Type*} [Fintype S]
    {Q K : Matrix S S ℝ} (hQ : Q.IsHermitian) (hK : K.IsHermitian) {lam mu : ℝ} (hne : lam ≠ mu)
    {u v : S → ℝ} (hu : (Q - lam • K) *ᵥ u = 0) (hv : (Q - mu • K) *ᵥ v = 0) :
    u ⬝ᵥ K *ᵥ v = 0 := by
  have hQu : Q *ᵥ u = lam • (K *ᵥ u) := by
    rw [sub_mulVec, smul_mulVec] at hu; exact sub_eq_zero.mp hu
  have hQv : Q *ᵥ v = mu • (K *ᵥ v) := by
    rw [sub_mulVec, smul_mulVec] at hv; exact sub_eq_zero.mp hv
  have hQ_tr : Qᵀ = Q := by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.eq
  have hK_tr : Kᵀ = K := by simpa only [conjTranspose_eq_transpose_of_trivial] using hK.eq
  have hsymQ : u ⬝ᵥ Q *ᵥ v = v ⬝ᵥ Q *ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ_tr, dotProduct_comm]
  have hsymK : v ⬝ᵥ K *ᵥ u = u ⬝ᵥ K *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hK_tr, dotProduct_comm]
  rw [hQv, hQu, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hsymK] at hsymQ
  exact (mul_eq_zero.mp (show (lam - mu) * (u ⬝ᵥ K *ᵥ v) = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hne)

/-- Prefix column matrix `W_j : Matrix S (Fin j) ℝ` with columns `w_0, ..., w_{j-1}`. -/
def kOrthogPrefixMatrix {S : Type*} {m : ℕ} (w : Fin m → S → ℝ) (j : Fin m) :
    Matrix S (Fin j.val) ℝ :=
  Matrix.of fun s (r : Fin j.val) ↦ w ⟨r.val, r.isLt.trans j.isLt⟩ s

/-- Entrywise evaluation of `kOrthogPrefixMatrix`. -/
@[simp, grind =]
theorem kOrthogPrefixMatrix_apply {S : Type*} {m : ℕ} (w : Fin m → S → ℝ) (j : Fin m)
    (s : S) (r : Fin j.val) : kOrthogPrefixMatrix w j s r = w ⟨r.val, r.isLt.trans j.isLt⟩ s := rfl

private lemma mulVec_kOrthogPrefixMatrix {S : Type*} {m : ℕ} (w : Fin m → S → ℝ) (j : Fin m)
    (c : Fin j.val → ℝ) :
    kOrthogPrefixMatrix w j *ᵥ c = ∑ r : Fin j.val, c r • w ⟨r.val, r.isLt.trans j.isLt⟩ := by
  ext s; simp [mulVec, dotProduct, mul_comm]

private lemma prefixMatrix_mulVec_injective {S : Type*} {m : ℕ} {w : Fin m → S → ℝ}
    (hw : LinearIndependent ℝ w) (j : Fin m) :
    Function.Injective (kOrthogPrefixMatrix w j).mulVec := by
  intro x y hxy
  have hsub : kOrthogPrefixMatrix w j *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  rw [mulVec_kOrthogPrefixMatrix] at hsub
  have hw_prefix : LinearIndependent ℝ (fun r : Fin j.val ↦ w ⟨r.val, r.isLt.trans j.isLt⟩) :=
    hw.comp (fun r : Fin j.val ↦ ⟨r.val, r.isLt.trans j.isLt⟩) fun _ _ h ↦
      Fin.ext (by simpa using congrArg Fin.val h)
  have hzero := (Fintype.linearIndependent_iff.mp hw_prefix) (x - y) hsub
  ext r; exact sub_eq_zero.mp (hzero r)

variable {S : Type*} [Fintype S]

/-- Unnormalized `K`-orthogonalization `v_j = w_j - W_j *ᵥ (W_jᵀ * K * W_j)⁻¹ *ᵥ (W_jᵀ *ᵥ K *ᵥ w_j)`
where `W_j` has columns `w_0, ..., w_{j-1}` (no square-root normalizations). -/
noncomputable def unnormalizedKOrthog {m : ℕ} (K : Matrix S S ℝ) (w : Fin m → S → ℝ)
    (j : Fin m) : S → ℝ :=
  let W := kOrthogPrefixMatrix w j
  w j - W *ᵥ ((Wᵀ * K * W)⁻¹ *ᵥ (Wᵀ *ᵥ (K *ᵥ w j)))

/-- Definitional unfolding of `unnormalizedKOrthog`. -/
theorem unnormalizedKOrthog_def {m : ℕ} (K : Matrix S S ℝ) (w : Fin m → S → ℝ) (j : Fin m) :
    unnormalizedKOrthog K w j =
      let W := kOrthogPrefixMatrix w j
      w j - W *ᵥ ((Wᵀ * K * W)⁻¹ *ᵥ (Wᵀ *ᵥ (K *ᵥ w j))) := rfl

/-- At index `0` (when `0 < m`), `unnormalizedKOrthog K w 0 = w 0`. -/
@[simp, grind =]
theorem unnormalizedKOrthog_zero {m : ℕ} (K : Matrix S S ℝ) (w : Fin (m + 1) → S → ℝ) :
    unnormalizedKOrthog K w 0 = w 0 := by
  ext s; rw [unnormalizedKOrthog_def]; dsimp only
  rw [Pi.sub_apply, sub_eq_self]; simp only [mulVec, dotProduct]
  exact Finset.sum_eq_zero fun r _ ↦ nomatch r

private lemma subfield_mem_det {n : Type*} [Fintype n] [DecidableEq n] (F : Subfield ℝ)
    {M : Matrix n n ℝ} (hM : ∀ a b, M a b ∈ F) : M.det ∈ F := by
  rw [det_apply]; refine F.sum_mem fun σ _ ↦ ?_
  have hprod : (∏ i, M (σ i) i) ∈ F := F.prod_mem fun i _ ↦ hM (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, hprod, F.neg_mem]

private lemma subfield_mem_inv {n : Type*} [Fintype n] [DecidableEq n] (F : Subfield ℝ)
    {M : Matrix n n ℝ} (hM : ∀ a b, M a b ∈ F) (a b : n) : M⁻¹ a b ∈ F := by
  rw [inv_def, Matrix.smul_apply, smul_eq_mul]
  by_cases hdet : M.det = 0
  · simp [hdet, F.zero_mem]
  · rw [Ring.inverse_eq_inv', adjugate_apply]
    refine F.mul_mem (F.inv_mem (subfield_mem_det F hM)) (subfield_mem_det F fun p q ↦ ?_)
    by_cases hp : p = b
    · subst hp; by_cases hqa : q = a <;> simp [hqa, F.one_mem, F.zero_mem]
    · simp [hp, hM p q]

private lemma subfield_mem_mulVec {α β : Type*} [Fintype β] (F : Subfield ℝ)
    {M : Matrix α β ℝ} {x : β → ℝ} (hM : ∀ a b, M a b ∈ F) (hx : ∀ b, x b ∈ F) (a : α) :
    (M *ᵥ x) a ∈ F := by
  simp only [mulVec, dotProduct]; exact F.sum_mem fun b _ ↦ F.mul_mem (hM a b) (hx b)

/-- **Subfield rationality / single-root preservation**: over ANY `F : Subfield ℝ` containing all
entries of `K` and `w`, every coordinate of `unnormalizedKOrthog K w j` lies in `F`. -/
theorem unnormalizedKOrthog_mem_subfield {m : ℕ} {K : Matrix S S ℝ} {w : Fin m → S → ℝ}
    (F : Subfield ℝ) (hK : ∀ s₁ s₂, K s₁ s₂ ∈ F) (hw : ∀ i s, w i s ∈ F) (j : Fin m) (s : S) :
    unnormalizedKOrthog K w j s ∈ F := by
  rw [unnormalizedKOrthog_def]; dsimp only
  let W := kOrthogPrefixMatrix w j
  have hW : ∀ a r, W a r ∈ F := fun a r ↦ hw ⟨r.val, r.isLt.trans j.isLt⟩ a
  have hG : ∀ r₁ r₂, (Wᵀ * K * W) r₁ r₂ ∈ F := fun r₁ r₂ ↦ by
    simp only [Matrix.mul_apply, transpose_apply]
    exact F.sum_mem fun b _ ↦ F.mul_mem
      (F.sum_mem fun a _ ↦ F.mul_mem (hW a r₁) (hK a b)) (hW b r₂)
  exact F.sub_mem (hw j s) (subfield_mem_mulVec F hW (subfield_mem_mulVec F (subfield_mem_inv F hG)
    (subfield_mem_mulVec F (fun r a ↦ hW a r) (subfield_mem_mulVec F hK (hw j)))) s)

/-- For linearly independent `w`, each vector `unnormalizedKOrthog K w j` is nonzero. -/
theorem unnormalizedKOrthog_ne_zero {m : ℕ} {K : Matrix S S ℝ} {w : Fin m → S → ℝ}
    (hw : LinearIndependent ℝ w) (j : Fin m) : unnormalizedKOrthog K w j ≠ 0 := by
  intro h0; rw [unnormalizedKOrthog_def] at h0; dsimp only at h0
  let c := ((kOrthogPrefixMatrix w j)ᵀ * K * kOrthogPrefixMatrix w j)⁻¹ *ᵥ
    ((kOrthogPrefixMatrix w j)ᵀ *ᵥ (K *ᵥ w j))
  have hwj : w j = ∑ r : Fin j.val, c r • w ⟨r.val, r.isLt.trans j.isLt⟩ := by
    rw [← mulVec_kOrthogPrefixMatrix]; exact sub_eq_zero.mp h0
  have hmem : w j ∈ Submodule.span ℝ (w '' {k : Fin m | k.val < j.val}) := by
    rw [hwj]; exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨r.val, r.isLt.trans j.isLt⟩, r.isLt, rfl⟩)
  exact hw.notMem_span_image (show j ∉ {k : Fin m | k.val < j.val} by simp) hmem

/-- For positive-definite `K` and linearly independent `w`, `0 < v_j ⬝ᵥ K *ᵥ v_j`. -/
theorem dotProduct_mulVec_unnormalizedKOrthog_pos {m : ℕ} {K : Matrix S S ℝ} (hK : K.PosDef)
    {w : Fin m → S → ℝ} (hw : LinearIndependent ℝ w) (j : Fin m) :
    0 < unnormalizedKOrthog K w j ⬝ᵥ K *ᵥ unnormalizedKOrthog K w j := by
  simpa only [star_trivial] using hK.dotProduct_mulVec_pos (unnormalizedKOrthog_ne_zero hw j)

private lemma prefix_transpose_mulVec_K_unnormalizedKOrthog {m : ℕ} {K : Matrix S S ℝ}
    (hK : K.PosDef) {w : Fin m → S → ℝ} (hw : LinearIndependent ℝ w) (j : Fin m) :
    (kOrthogPrefixMatrix w j)ᵀ *ᵥ (K *ᵥ unnormalizedKOrthog K w j) = 0 := by
  let W := kOrthogPrefixMatrix w j
  have hG_det : IsUnit (Wᵀ * K * W).det := (isUnit_iff_isUnit_det _).mp
    (posDef_transpose_mul_mul_of_injective hK (prefixMatrix_mulVec_injective hw j)).isUnit
  rw [unnormalizedKOrthog_def]; dsimp only; rw [mulVec_sub, mulVec_sub]
  rw [show Wᵀ *ᵥ (K *ᵥ (W *ᵥ ((Wᵀ * K * W)⁻¹ *ᵥ (Wᵀ *ᵥ (K *ᵥ w j))))) =
      ((Wᵀ * K * W) * (Wᵀ * K * W)⁻¹) *ᵥ (Wᵀ *ᵥ (K *ᵥ w j)) by
        simp only [Matrix.mul_assoc, mulVec_mulVec],
    mul_nonsing_inv _ hG_det, one_mulVec, sub_self]

/-- **Pairwise `K`-orthogonality** of `unnormalizedKOrthog`: `i ≠ j → v_i ⬝ᵥ K *ᵥ v_j = 0`. -/
theorem dotProduct_mulVec_unnormalizedKOrthog_eq_zero_of_ne {m : ℕ} {K : Matrix S S ℝ}
    (hK : K.PosDef) {w : Fin m → S → ℝ} (hw : LinearIndependent ℝ w) {i j : Fin m}
    (hij : i ≠ j) :
    unnormalizedKOrthog K w i ⬝ᵥ K *ᵥ unnormalizedKOrthog K w j = 0 := by
  have hlt : ∀ {a b : Fin m}, a.val < b.val →
      unnormalizedKOrthog K w a ⬝ᵥ K *ᵥ unnormalizedKOrthog K w b = 0 := fun {a b} hab ↦ by
    have hw_orth : ∀ r : Fin b.val,
        w ⟨r.val, r.isLt.trans b.isLt⟩ ⬝ᵥ K *ᵥ unnormalizedKOrthog K w b = 0 := fun r ↦ by
      simpa only [mulVec, dotProduct, transpose_apply, kOrthogPrefixMatrix_apply,
        Pi.zero_apply] using congrFun (prefix_transpose_mulVec_K_unnormalizedKOrthog hK hw b) r
    rw [unnormalizedKOrthog_def K w a]; dsimp only
    let Wa := kOrthogPrefixMatrix w a
    let ca := (Waᵀ * K * Wa)⁻¹ *ᵥ (Waᵀ *ᵥ (K *ᵥ w a))
    rw [mulVec_kOrthogPrefixMatrix w a ca, sub_dotProduct, sum_dotProduct, hw_orth ⟨a.val, hab⟩,
      Finset.sum_eq_zero (fun r _ ↦ by
        rw [smul_dotProduct, smul_eq_mul, hw_orth ⟨r.val, r.isLt.trans hab⟩, mul_zero]), sub_zero]
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact hlt h
  · exact absurd (Fin.ext h) hij
  · have hK_tr : Kᵀ = K := by simpa only [conjTranspose_eq_transpose_of_trivial] using hK.1.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, hK_tr, dotProduct_comm]; exact hlt h

/-- **Generalized eigenspace preservation**: `unnormalizedKOrthog` preserves `ker (Q - λ • K)`. -/
theorem unnormalizedKOrthog_mem_ker_sub_smul {m : ℕ} {Q K : Matrix S S ℝ} {lam : ℝ}
    {w : Fin m → S → ℝ} (hw : ∀ i, (Q - lam • K) *ᵥ w i = 0) (j : Fin m) :
    (Q - lam • K) *ᵥ unnormalizedKOrthog K w j = 0 := by
  rw [unnormalizedKOrthog_def]; dsimp only
  let W := kOrthogPrefixMatrix w j
  rw [mulVec_kOrthogPrefixMatrix w j ((Wᵀ * K * W)⁻¹ *ᵥ (Wᵀ *ᵥ (K *ᵥ w j))), mulVec_sub, hw j,
    zero_sub, neg_eq_zero, mulVec_sum]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [mulVec_smul, hw ⟨r.val, r.isLt.trans j.isLt⟩, smul_zero]

end UnnormalizedKOrthog

section LowRankAndPerturbation

/-- **Exact low-rank spectral factorization of `(1 - δ / 4) • pencilCorrection`**. -/
theorem exists_pencilCorrection_low_rank_factor {V S : Type*} [Fintype V]
    [Fintype S] [DecidableEq S] {A D : Matrix V V ℝ}
    (hA : A.IsHermitian) (hD : D.PosDef) {Z : Matrix V S ℝ} (hZ : Function.Injective Z.mulVec)
    (t₀ : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 4) :
    let K := Zᵀ * D * Z; let Q := Zᵀ * A * Z
    let hM := isHermitian_transpose_mul_mul Z (hA.add (hD.isHermitian.smul (IsSelfAdjoint.all t₀)))
    let k := hM.negInertia
    (1 - δ / 4 ≤ 1) ∧
    ∃ (lam : Fin k → ℝ) (v : Fin k → S → ℝ),
      (∀ j, lam j < -t₀) ∧ (∀ j, (Q - lam j • K) *ᵥ v j = 0) ∧
      (∀ j, 0 < v j ⬝ᵥ K *ᵥ v j) ∧ (∀ i j, i ≠ j → v i ⬝ᵥ K *ᵥ v j = 0) ∧
      let R : Matrix V (Fin k) ℝ := Matrix.of fun x j ↦
        (D *ᵥ (Z *ᵥ v j)) x * Real.sqrt ((1 - δ / 4) * (-lam j - t₀) / (v j ⬝ᵥ K *ᵥ v j))
      R * Rᵀ = (1 - δ / 4) • pencilCorrection hA D Z t₀ := by
  intro K Q hM k; refine ⟨by linarith, ?_⟩
  have hK : K.PosDef := posDef_transpose_mul_mul_of_injective hD hZ
  have hSK_det : IsUnit (CFC.sqrt K).det := hK.posDef_cfcSqrt.2
  let H := pencilNormalized A D Z
  have hH : H.IsHermitian := isHermitian_pencilNormalized hA D Z
  have hk_card : k = #{i : S | hH.eigenvalues i < -t₀} :=
    negInertia_pencil_add_smul_eq_card_lt hA hD hZ t₀
  let e : Fin k ≃ {i : S // hH.eigenvalues i < -t₀} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_subtype, hk_card])
  let lam : Fin k → ℝ := fun j ↦ hH.eigenvalues (e j).val
  let u : Fin k → S → ℝ := fun j ↦ ⇑(hH.eigenvectorBasis (e j).val)
  let v : Fin k → S → ℝ := fun j ↦ (CFC.sqrt K)⁻¹ *ᵥ u j
  have hSK_sq : CFC.sqrt K * CFC.sqrt K = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hSKv : ∀ j, CFC.sqrt K *ᵥ v j = u j := fun j ↦ by
    simp only [v, mulVec_mulVec, mul_nonsing_inv _ hSK_det, one_mulVec]
  have hKv : ∀ j, K *ᵥ v j = CFC.sqrt K *ᵥ u j := fun j ↦
    calc K *ᵥ v j = (CFC.sqrt K * CFC.sqrt K) *ᵥ v j := by rw [hSK_sq]
      _ = CFC.sqrt K *ᵥ u j := by rw [← mulVec_mulVec, hSKv]
  have hHu : ∀ j, H *ᵥ u j = lam j • u j := fun j ↦ hH.mulVec_eigenvectorBasis (e j).val
  have hu_norm : ∀ j, u j ⬝ᵥ u j = 1 := fun j ↦ by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      hH.eigenvectorBasis.inner_eq_one (e j).val
  have hu_orth : ∀ i j, i ≠ j → u i ⬝ᵥ u j = 0 := fun i j hij ↦ by
    have horth := hH.eigenvectorBasis.orthonormal.2
      (fun h : (e i).val = (e j).val ↦ hij (e.injective (Subtype.ext h)))
    dsimp only at horth
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
  have hvKv : ∀ i j, v i ⬝ᵥ K *ᵥ v j = u i ⬝ᵥ u j := fun i j ↦ by
    rw [hKv, dotProduct_mulVec, ← mulVec_transpose, sqrt_transpose_eq_self K, hSKv]
  refine ⟨lam, v, fun j ↦ (e j).property, ?_, ?_, ?_, ?_⟩
  · intro j
    have hZAZ : Q = CFC.sqrt K * H * CFC.sqrt K := (sqrt_mul_inv_sqrt_conj hK (Zᵀ * A * Z)).symm
    rw [sub_mulVec, smul_mulVec, show Q *ᵥ v j = CFC.sqrt K *ᵥ (lam j • u j) by
      rw [hZAZ, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hSKv, hHu],
      hKv, mulVec_smul, sub_self]
  · intro j; rw [hvKv j j, hu_norm j]; exact zero_lt_one
  · intro i j hij; rw [hvKv i j, hu_orth i j hij]
  · intro R
    have h1δ : 0 ≤ 1 - δ / 4 := by linarith
    let U := Z * (CFC.sqrt K)⁻¹
    let hHt : (-(H + t₀ • 1)).IsHermitian :=
      (hH.add (isHermitian_one.smul (IsSelfAdjoint.all t₀))).neg
    let p : ℝ[X] := -(Polynomial.X + Polynomial.C t₀)
    have hp_aeval : Polynomial.aeval H p = -(H + t₀ • 1) := by
      simp [p, Algebra.algebraMap_eq_smul_one]
    have hdiag_Ht : -(H + t₀ • 1) = (hH.eigenvectorUnitary : Matrix S S ℝ) *
        diagonal (fun s ↦ -hH.eigenvalues s - t₀) * ((hH.eigenvectorUnitary : Matrix S S ℝ))ᴴ := by
      rw [← hp_aeval, hH.aeval_eq_conj_diagonal p,
        show (fun s : S ↦ (RCLike.ofReal (Polynomial.eval (hH.eigenvalues s) p) : ℝ)) =
          fun s : S ↦ -hH.eigenvalues s - t₀ by
            ext s; simp only [p, RCLike.ofReal_real_eq_id, id_eq, Polynomial.eval_neg,
              Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; ring]
    have hposPart_eq : hHt.posPart = (hH.eigenvectorUnitary : Matrix S S ℝ) *
        diagonal (fun s ↦ max (-hH.eigenvalues s - t₀) 0) *
        ((hH.eigenvectorUnitary : Matrix S S ℝ))ᴴ := by
      let W : Matrix S S ℝ := hH.eigenvectorUnitary
      have hWW : W * Wᴴ = 1 := by
        simpa [W, Matrix.star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hH.eigenvectorUnitary
      have hWWH : Wᴴ * W = 1 := by
        simpa [W, Matrix.star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hH.eigenvectorUnitary
      let D_Ht : Matrix S S ℝ := diagonal (fun s ↦ -hH.eigenvalues s - t₀)
      have hDHt_herm : D_Ht.IsHermitian := isHermitian_diagonal _
      have hintertwine : (-(H + t₀ • 1)) * W = W * D_Ht := by
        rw [hdiag_Ht]; change W * D_Ht * Wᴴ * W = W * D_Ht
        rw [Matrix.mul_assoc, hWWH, Matrix.mul_one]
      have hcfc_diag : cfc (fun x : ℝ ↦ max x 0) D_Ht =
          diagonal (fun s ↦ max (-hH.eigenvalues s - t₀) 0) := by
        ext a b
        have hcb := congrArg (fun z : EuclideanSpace ℝ S ↦ z.ofLp a)
          (hDHt_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ max x 0)
            (μ := -hH.eigenvalues b - t₀) (x := EuclideanSpace.single b (1 : ℝ))
            (by ext c; simp [D_Ht, EuclideanSpace.single, toLpLin_apply]))
        by_cases hab : a = b
        · subst hab; simpa [EuclideanSpace.single, toLpLin_apply, diagonal_apply] using hcb
        · simpa [EuclideanSpace.single, toLpLin_apply, diagonal_apply, hab] using hcb
      rw [hHt.posPart_def]
      calc cfc (fun x : ℝ ↦ max x 0) (-(H + t₀ • 1))
          = (cfc (fun x : ℝ ↦ max x 0) (-(H + t₀ • 1)) * W) * Wᴴ := by
            rw [Matrix.mul_assoc, hWW, Matrix.mul_one]
        _ = W * diagonal (fun s ↦ max (-hH.eigenvalues s - t₀) 0) * Wᴴ := by
            rw [IsHermitian.cfc_mul_eq_mul_cfc hHt hDHt_herm hintertwine, hcfc_diag]
    have hw_col : ∀ j : Fin k, D *ᵥ (Z *ᵥ v j) = (D * U) *ᵥ u j := fun j ↦ by
      simp only [U, v, mulVec_mulVec]
    have hnu_one : ∀ j : Fin k, v j ⬝ᵥ K *ᵥ v j = 1 := fun j ↦ by rw [hvKv j j, hu_norm j]
    ext a b; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [R, transpose_apply, of_apply, hw_col, hnu_one, div_one]
    have hsq_term : ∀ j : Fin k,
        ((D * U) *ᵥ u j) a * Real.sqrt ((1 - δ / 4) * (-lam j - t₀)) *
          (((D * U) *ᵥ u j) b * Real.sqrt ((1 - δ / 4) * (-lam j - t₀))) =
        (1 - δ / 4) * (((D * U) *ᵥ u j) a * (-lam j - t₀) * ((D * U) *ᵥ u j) b) := fun j ↦ by
      have hpos : 0 ≤ (1 - δ / 4) * (-lam j - t₀) :=
        mul_nonneg h1δ (by have :=
            (e j).property; linarith [show lam j = hH.eigenvalues (e j).val from rfl])
      have hsq := Real.mul_self_sqrt hpos
      linear_combination ((D * U) *ᵥ u j) a * ((D * U) *ᵥ u j) b * hsq
    simp_rw [hsq_term, ← Finset.mul_sum]; congr 1
    let fS : S → ℝ := fun s ↦ ((D * U) *ᵥ ⇑(hH.eigenvectorBasis s)) a *
      (-hH.eigenvalues s - t₀) * ((D * U) *ᵥ ⇑(hH.eigenvectorBasis s)) b
    rw [show ∑ j : Fin k, ((D * U) *ᵥ u j) a * (-lam j - t₀) * ((D * U) *ᵥ u j) b =
      ∑ s : {i : S // hH.eigenvalues i < -t₀}, fS s.val from Fintype.sum_equiv e _ _ fun _ ↦ rfl]
    rw [← Finset.sum_subtype (Finset.filter (fun i : S ↦ hH.eigenvalues i < -t₀) Finset.univ)
      (fun _ ↦ by simp) fS, show ∑ s ∈ Finset.filter (fun i : S ↦ hH.eigenvalues i < -t₀)
        Finset.univ, fS s = ∑ s : S, ((D * U) *ᵥ ⇑(hH.eigenvectorBasis s)) a *
          max (-hH.eigenvalues s - t₀) 0 * ((D * U) *ᵥ ⇑(hH.eigenvectorBasis s)) b by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [fS]
      split_ifs with hs
      · rw [max_eq_left (by linarith)]
      · rw [max_eq_right (by linarith)]; ring]
    have hD_tr : Dᵀ = D := by simpa only [conjTranspose_eq_transpose_of_trivial] using hD.1.eq
    rw [show pencilCorrection hA D Z t₀ = (D * U * (hH.eigenvectorUnitary : Matrix S S ℝ)) *
          diagonal (fun s ↦ max (-hH.eigenvalues s - t₀) 0) *
          (D * U * (hH.eigenvectorUnitary : Matrix S S ℝ))ᵀ by
      change D * U * hHt.posPart * Uᵀ * D = _
      rw [hposPart_eq, conjTranspose_eq_transpose_of_trivial]
      simp only [transpose_mul, hD_tr, Matrix.mul_assoc], Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcol : ∀ c : V, (D * U * (hH.eigenvectorUnitary : Matrix S S ℝ)) c s =
        ((D * U) *ᵥ ⇑(hH.eigenvectorBasis s)) c := fun c ↦ by
      simp only [Matrix.mul_apply, mulVec, dotProduct, IsHermitian.eigenvectorUnitary_apply]
    rw [hcol a, hcol b]

/-- **Operator-norm perturbation bound for normalized Gram matrices**. -/
theorem l2_opNorm_gram_sub_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (D : Matrix V V ℝ) {R Rhat : Matrix V (Fin k) ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hR : @Norm.norm (Matrix V (Fin k) ℝ) instL2OpNormedAddCommGroup.toNorm
      ((CFC.sqrt D)⁻¹ * R) ≤ 1)
    (hdiff : @Norm.norm (Matrix V (Fin k) ℝ) frobeniusSeminormedAddCommGroup.toNorm
      ((CFC.sqrt D)⁻¹ * (Rhat - R)) ≤ η) :
    open scoped Matrix.Norms.L2Operator in
    ‖(CFC.sqrt D)⁻¹ * (Rhat * Rhatᵀ - R * Rᵀ) * (CFC.sqrt D)⁻¹‖ ≤ 2 * η + η ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  let A : Matrix V (Fin k) ℝ := (CFC.sqrt D)⁻¹ * R
  let E : Matrix V (Fin k) ℝ := (CFC.sqrt D)⁻¹ * (Rhat - R)
  have hE_le : ‖E‖ ≤ η := (l2_opNorm_le_frobeniusNorm E).trans hdiff
  have hAE : (CFC.sqrt D)⁻¹ * Rhat = A + E := by simp only [A, E, ← Matrix.mul_add, add_sub_cancel]
  have hgram (X : Matrix V (Fin k) ℝ) : (CFC.sqrt D)⁻¹ * (X * Xᵀ) * (CFC.sqrt D)⁻¹ =
      ((CFC.sqrt D)⁻¹ * X) * ((CFC.sqrt D)⁻¹ * X)ᵀ := by
    rw [transpose_mul, inv_sqrt_transpose_eq_self D]; simp only [Matrix.mul_assoc]
  rw [show (CFC.sqrt D)⁻¹ * (Rhat * Rhatᵀ - R * Rᵀ) * (CFC.sqrt D)⁻¹ = A * Eᵀ + E * Aᵀ + E * Eᵀ by
    rw [Matrix.mul_sub, Matrix.sub_mul, hgram Rhat, hgram R, hAE, transpose_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add]; abel]
  have hAT : ‖Aᵀ‖ = ‖A‖ := by rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hET : ‖Eᵀ‖ = ‖E‖ := by rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  calc ‖A * Eᵀ + E * Aᵀ + E * Eᵀ‖
      ≤ ‖A * Eᵀ‖ + ‖E * Aᵀ‖ + ‖E * Eᵀ‖ := by
        linarith [norm_add_le (A * Eᵀ + E * Aᵀ) (E * Eᵀ), norm_add_le (A * Eᵀ) (E * Aᵀ)]
    _ ≤ ‖A‖ * ‖Eᵀ‖ + ‖E‖ * ‖Aᵀ‖ + ‖E‖ * ‖Eᵀ‖ := by
        linarith [l2_opNorm_mul A Eᵀ, l2_opNorm_mul E Aᵀ, l2_opNorm_mul E Eᵀ]
    _ = 2 * (‖A‖ * ‖E‖) + ‖E‖ ^ 2 := by rw [hAT, hET]; ring
    _ ≤ 2 * η + η ^ 2 := by
        linarith [mul_le_mul hR hE_le (norm_nonneg E) zero_le_one,
          sq_le_sq' (by linarith [norm_nonneg E]) hE_le]

/-- **Quadratic-form Gram perturbation corollary**: for `hD : D.PosDef` under the norm bounds of
`l2_opNorm_gram_sub_le`, `|v ⬝ᵥ (Rhat * Rhatᵀ - R * Rᵀ) *ᵥ v| ≤ (2 * η + η ^ 2) * (v ⬝ᵥ D *ᵥ v)`. -/
theorem abs_dotProduct_gram_sub_mulVec_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {D : Matrix V V ℝ} (hD : D.PosDef) {R Rhat : Matrix V (Fin k) ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hR : @Norm.norm (Matrix V (Fin k) ℝ) instL2OpNormedAddCommGroup.toNorm
      ((CFC.sqrt D)⁻¹ * R) ≤ 1)
    (hdiff : @Norm.norm (Matrix V (Fin k) ℝ) frobeniusSeminormedAddCommGroup.toNorm
      ((CFC.sqrt D)⁻¹ * (Rhat - R)) ≤ η) (v : V → ℝ) :
    |v ⬝ᵥ (Rhat * Rhatᵀ - R * Rᵀ) *ᵥ v| ≤ (2 * η + η ^ 2) * (v ⬝ᵥ D *ᵥ v) := by
  open scoped Matrix.Norms.L2Operator in
  have hop := l2_opNorm_gram_sub_le D hη hR hdiff
  let M := (CFC.sqrt D)⁻¹ * (Rhat * Rhatᵀ - R * Rᵀ) * (CFC.sqrt D)⁻¹
  have hSD_sq : CFC.sqrt D * CFC.sqrt D = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  let w : EuclideanSpace ℝ V := WithLp.toLp 2 (CFC.sqrt D *ᵥ v)
  have hw_sq : ‖w‖ ^ 2 = v ⬝ᵥ D *ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [w, Real.norm_eq_abs, sq_abs]
    rw [show ∑ i, (CFC.sqrt D *ᵥ v) i ^ 2 = (CFC.sqrt D *ᵥ v) ⬝ᵥ (CFC.sqrt D *ᵥ v) by
      simp only [dotProduct, sq], dotProduct_mulVec, ← mulVec_transpose, sqrt_transpose_eq_self D,
      mulVec_mulVec, hSD_sq, dotProduct_comm]
  have hquad : v ⬝ᵥ (Rhat * Rhatᵀ - R * Rᵀ) *ᵥ v = ⟪w, M.toEuclideanLin w⟫_ℝ := by
    rw [← sqrt_mul_inv_sqrt_conj hD (Rhat * Rhatᵀ - R * Rᵀ),
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change v ⬝ᵥ (CFC.sqrt D * M * CFC.sqrt D) *ᵥ v = (M *ᵥ w.ofLp) ⬝ᵥ w.ofLp
    rw [dotProduct_comm _ w.ofLp]
    change v ⬝ᵥ (CFC.sqrt D * M * CFC.sqrt D) *ᵥ v = (CFC.sqrt D *ᵥ v) ⬝ᵥ (M *ᵥ (CFC.sqrt D *ᵥ v))
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, sqrt_transpose_eq_self D]
  rw [hquad, ← Real.norm_eq_abs]
  calc ‖⟪w, M.toEuclideanLin w⟫_ℝ‖ ≤ ‖w‖ * ‖M.toEuclideanLin w‖ := norm_inner_le_norm w _
    _ ≤ ‖w‖ * (‖M‖ * ‖w‖) := mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec w) (norm_nonneg w)
    _ = ‖M‖ * ‖w‖ ^ 2 := by ring
    _ ≤ (2 * η + η ^ 2) * (v ⬝ᵥ D *ᵥ v) := by
        rw [hw_sq]; exact mul_le_mul_of_nonneg_right hop (by rw [← hw_sq]; positivity)

end LowRankAndPerturbation

/-! ### 4. Nontrivial `Fin 2` Verification and Sharpness Witnesses -/

section Witnesses

/-- Active `2 × 2` witness for `pencil_min_rank_psd_correction` and `pencilThreshold`:
on `Fin 2` with `D = 1`, `A = diagonal ![-1/2, 1/2]`, and `Z = 1`, at `t = 0` we have
`negInertia = 1`, `rank(pencilCorrection) = 1`, `pencilThreshold 0 = 1/2`, and
`pencilThreshold 1 = 0`. -/
theorem pencilInertia_finTwo_witness :
    ∃ (A D Z : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (hD : D.PosDef),
      Function.Injective Z.mulVec ∧ (D + A).PosSemidef ∧
      (isHermitian_transpose_mul_mul Z
        (hA.add (hD.isHermitian.smul (IsSelfAdjoint.all (0 : ℝ))))).negInertia = 1 ∧
      (pencilCorrection hA D Z 0).rank = 1 ∧
      pencilThreshold (isHermitian_pencilNormalized hA D Z) 0 = 1 / 2 ∧
      pencilThreshold (isHermitian_pencilNormalized hA D Z) 1 = 0 := by
  let d : Fin 2 → ℝ := ![-1 / 2, 1 / 2]; let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1; let Z : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA : A.IsHermitian := isHermitian_diagonal d; have hD : D.PosDef := PosDef.one
  have hZ : Function.Injective Z.mulVec := fun x y h ↦ by simpa [Z] using h
  have hDA : (D + A).PosSemidef := by
    rw [show D + A = diagonal ![1 / 2, 3 / 2] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, A, d] <;> norm_num, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hH_eq : pencilNormalized A D Z = A := by
    rw [pencilNormalized_def, show Zᵀ * D * Z = 1 by simp [Z, D], CFC.sqrt_one, inv_one,
      Matrix.one_mul, Matrix.mul_one]; simp [Z]
  have hd_mono : Monotone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · simp [d]; norm_num
    · simp at hij
    · rfl
  have heig : ∀ i : Fin (Fintype.card (Fin 2)),
      (isHermitian_pencilNormalized hA D Z).eigenvaluesInc i =
        d (Fin.cast (Fintype.card_fin 2) i) := fun i ↦ by
    rw [IsHermitian.eigenvaluesInc_congr hH_eq _ hA]
    simpa using hA.eigenvaluesInc_diagonal (𝕜 := ℝ) hd_mono i
  have hneg : (isHermitian_transpose_mul_mul Z
      (hA.add (hD.isHermitian.smul (IsSelfAdjoint.all (0 : ℝ))))).negInertia = 1 := by
    rw [IsHermitian.negInertia_congr_eq (show Zᵀ * (A + (0 : ℝ) • D) * Z =
        diagonal (fun i ↦ (d i : ℝ)) by simp [Z, A]) _
      (isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : ℝ)) (by ext i; simp)),
      IsHermitian.negInertia_diagonal (𝕜 := ℝ) (d := d),
      show Finset.filter (fun i : Fin 2 ↦ d i < 0) Finset.univ = {0} by
        ext i; fin_cases i <;> simp [d]; norm_num, Finset.card_singleton]
  have hcorr := pencil_min_rank_psd_correction hA hD hZ le_rfl hDA
  refine ⟨A, D, Z, hA, hD, hZ, hDA, hneg, hcorr.2.2.2.2.trans hneg, ?_, ?_⟩
  · simp [pencilThreshold_def, heig, d]; norm_num
  · simp [pencilThreshold_def, heig, d]

/-- Sharpness witness for `negInertia_le_rank_of_add_posSemidef` on `Fin 2`:
`M = diagonal ![-1, -2]` has `negInertia = 2`, so no PSD `P` of rank `≤ 1` makes `M + P` PSD,
whereas the rank-`2` witness `P = -M` succeeds. -/
theorem pencilInertia_rank_lower_bound_sharp_finTwo :
    let d : Fin 2 → ℝ := ![-1, -2]; let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
    let hM : M.IsHermitian := isHermitian_diagonal d
    hM.negInertia = 2 ∧
      (∀ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosSemidef → P.rank ≤ 1 → ¬ (M + P).PosSemidef) ∧
      ((-M).PosSemidef ∧ (-M).rank = 2 ∧ (M + -M).PosSemidef) := by
  intro d M hM
  have hneg : hM.negInertia = 2 := by
    rw [IsHermitian.negInertia_congr_eq rfl hM
      (isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : ℝ)) (by ext i; simp)),
      IsHermitian.negInertia_diagonal (𝕜 := ℝ) (d := d),
      show Finset.filter (fun i : Fin 2 ↦ d i < 0) Finset.univ = Finset.univ by
        ext i; fin_cases i <;> simp [d], Finset.card_univ, Fintype.card_fin]
  refine ⟨hneg, fun P hP hrk hMP ↦ by have := hM.negInertia_le_rank_of_add_posSemidef hP hMP; omega,
    ?_, ?_, by rw [add_neg_cancel]; exact PosSemidef.zero⟩
  · rw [show -M = diagonal ![1, 2] by ext i j; fin_cases i <;> fin_cases j <;> simp [M, d],
      posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  · rw [Matrix.rank_neg, rank_diagonal, Fintype.card_subtype,
      show Finset.filter (fun i : Fin 2 ↦ d i ≠ 0) Finset.univ = Finset.univ by
        ext i; fin_cases i <;> simp [d], Finset.card_univ, Fintype.card_fin]

end Witnesses

end Matrix
