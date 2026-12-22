module

public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Discrete Empirical Interpolation Method (DEIM), Greedy Selection, and Separable Compression

Chaturantabut--Sorensen's (2010) Discrete Empirical Interpolation Method (DEIM): canonical selection
matrices `Matrix.deimSelectionMatrix`, oblique DEIM projector
$\mathbb{P} = U (E^{\mathsf{T}} U)^{-1} E^{\mathsf{T}}$ (`Matrix.deimProj`), Szyld's norm bound
and the weighted $Q$-norm DEIM error bound, greedy index selection (`Matrix.deimIndices`) with
unconditional invertibility of $E_m^{\mathsf{T}} U_m$ via inductive Schur complement, complementary
coordinate decomposition and the universal convex pencil determinant
$\det(\theta I_n + (1 - \theta) \mathbb{P}^{\mathsf{T}}) = \theta^{|n| - |m|}$, exact $O(m)$
separable Fréchet gradient compression, Bochner-integrated POD gradient covariance trace tail-sums,
and explicit `Fin 2` non-vacuity and sharpness witnesses.

## Main declarations

- `Matrix.deimSelectionMatrix`, `Matrix.transpose_deimSelectionMatrix_mulVec`,
  `Matrix.transpose_deimSelectionMatrix_mul`, `Matrix.deimSelectionMatrix_transpose_mul_self`.
- `Matrix.deimProj`, `Matrix.isBiorthogonalPair_mul_inv_of_isUnit`,
  `Matrix.deimProj_eq_obliqueProj`, `Matrix.deimProj_mul_self`, `Matrix.deimProj_mul_left`,
  `Matrix.transpose_mul_deimProj`, `Matrix.deimProj_mulVec_of_mem_range`,
  `Matrix.deimProj_interp_eq`, `Matrix.one_sub_deimProj_mul_one_sub_qOrthProj`,
  `Matrix.qOpNorm_one_sub_deimProj_le_qOpNorm_deimProj`, `Matrix.qOpNorm_deimProj_eq_qOpNormFromTo`,
  `Matrix.qOpNorm_deimProj_eq_qOpNorm_inv`, `Matrix.qNorm_sub_deimProj_le`,
  `Matrix.qNorm_sub_deimProj_one_le`.
- `Matrix.deimPrefixMatrix`, `Matrix.deimArgmax`, `Matrix.deimResidual`, `Matrix.deimGreedyStep`,
  `Matrix.deimIndicesPrefix`, `Matrix.deimIndices`, `Matrix.deimIndices_injective`,
  `Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_linearIndependent`,
  `Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_mulVec_injective`,
  `Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_isQOrthonormal`.
- `Matrix.deimCoordZeta1`, `Matrix.deimCoordZeta2`, `Matrix.transpose_deimProj_mulVec_eq`,
  `Matrix.one_sub_transpose_deimProj_mulVec_eq`, `Matrix.deim_complementary_coord_decomp`,
  `Matrix.deim_convex_pencil_mulVec`, `Matrix.qNormSq_inv_one_sub_transpose_deimProj`,
  `Matrix.det_smul_one_add_one_sub_smul_transpose_deimProj`,
  `Matrix.det_smul_one_add_one_sub_smul_deimProj`, `Matrix.complementary_selection_gram_add`.
- `Matrix.separableScalar`, `Matrix.separableGrad`, `Matrix.hasFDerivAt_separableScalar`,
  `Matrix.hasFDerivAt_separableScalar_comp_mulVec`, `Matrix.deimProj_separableGrad_eq_compressed`,
  `Matrix.deimProj_separableGrad_transpose_deimProj_eq_compressed`, `Matrix.podCovarianceOp`,
  `Matrix.integral_qNormSq_one_sub_qOrthProj_eq_trace`,
  `Matrix.integral_qNormSq_one_sub_qOrthProj_eq_sum_tailEigenvalues`.
- `Matrix.deim_witness_fin_two`, `Matrix.deim_non_greedy_singular_witness_fin_two`.
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Selection Matrices and DEIM Oblique Projectors -/

section SelectionMatrix

variable {m n r : Type*}

/-- Canonical selection matrix $E_p \in M_{n \times m}(\mathbb{R})$ with columns $e_{p(j)}$. -/
def deimSelectionMatrix [DecidableEq n] (p : m → n) : Matrix n m ℝ :=
  Matrix.of fun i j ↦ if i = p j then 1 else 0

/-- Unfolded definition of `Matrix.deimSelectionMatrix`. -/
theorem deimSelectionMatrix_def [DecidableEq n] (p : m → n) :
    deimSelectionMatrix p = Matrix.of fun i j ↦ if i = p j then 1 else 0 := by rfl

@[simp, grind =] theorem deimSelectionMatrix_apply [DecidableEq n] (p : m → n) (i : n) (j : m) :
    deimSelectionMatrix p i j = if i = p j then 1 else 0 := by rfl

/-- Applying $E_p^{\mathsf{T}}$ extracts the selected coordinates:
$E_p^{\mathsf{T}} v = v \circ p$. -/
theorem transpose_deimSelectionMatrix_mulVec [Fintype n] [DecidableEq n] (p : m → n) (v : n → ℝ) :
    (deimSelectionMatrix p)ᵀ *ᵥ v = v ∘ p := by
  ext j; simp [mulVec, dotProduct, deimSelectionMatrix_apply]

/-- Left-multiplying by $E_p^{\mathsf{T}}$ selects the rows indexed by `p`. -/
theorem transpose_deimSelectionMatrix_mul [Fintype n] [DecidableEq n] (p : m → n)
    (A : Matrix n r ℝ) : (deimSelectionMatrix p)ᵀ * A = A.submatrix p id := by
  ext j k; simp [Matrix.mul_apply, deimSelectionMatrix_apply]

/-- For injective `p : m → n`, the selection columns are orthonormal:
$E_p^{\mathsf{T}} E_p = I_m$. -/
theorem deimSelectionMatrix_transpose_mul_self [Fintype n] [DecidableEq n] [DecidableEq m]
    {p : m → n} (hp : Function.Injective p) :
    (deimSelectionMatrix p)ᵀ * deimSelectionMatrix p = 1 := by
  rw [transpose_deimSelectionMatrix_mul]; ext j k
  simp only [submatrix_apply, id_eq, deimSelectionMatrix_apply, Matrix.one_apply, hp.eq_iff]

/-- For injective `p : m → n`, coordinate selection does not increase squared Euclidean norm. -/
theorem deimSelectionMatrix_dotProduct_le [Fintype m] [Fintype n] [DecidableEq n]
    {p : m → n} (hp : Function.Injective p) (v : n → ℝ) :
    dotProduct ((deimSelectionMatrix p)ᵀ *ᵥ v) ((deimSelectionMatrix p)ᵀ *ᵥ v) ≤
      dotProduct v v := by
  rw [transpose_deimSelectionMatrix_mulVec]; simp only [dotProduct, Function.comp_apply]
  have hsum : ∑ j : m, v (p j) * v (p j) = ∑ i ∈ Finset.univ.image p, v i * v i :=
    (Finset.sum_image (f := fun i ↦ v i * v i) fun a _ b _ hab ↦ hp hab).symm
  rw [hsum]; exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_self_nonneg (v i)

end SelectionMatrix

section DeimProjector

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- The DEIM oblique projector $\mathbb{P}_{U, E} = U (E^{\mathsf{T}} U)^{-1} E^{\mathsf{T}}$ onto
$\mathrm{range}(U)$ along $\ker(E^{\mathsf{T}})$. -/
noncomputable def deimProj (U E : Matrix n m ℝ) : Matrix n n ℝ := U * (Eᵀ * U)⁻¹ * Eᵀ

/-- Unfolded definition of `Matrix.deimProj`. -/
theorem deimProj_def (U E : Matrix n m ℝ) : deimProj U E = U * (Eᵀ * U)⁻¹ * Eᵀ := by rfl

/-- When $E^{\mathsf{T}} U$ is invertible, $(U (E^{\mathsf{T}} U)^{-1}, E)$ is biorthogonal. -/
theorem isBiorthogonalPair_mul_inv_of_isUnit {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) :
    IsBiorthogonalPair (U * (Eᵀ * U)⁻¹) E := by
  rw [isBiorthogonalPair_real_iff, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (Eᵀ * U) ((Matrix.isUnit_iff_isUnit_det _).mp hInv)

/-- The DEIM projector coincides with `Matrix.obliqueProj (U * (Eᵀ * U)⁻¹) E`. -/
theorem deimProj_eq_obliqueProj (U E : Matrix n m ℝ) :
    deimProj U E = obliqueProj (U * (Eᵀ * U)⁻¹) E := by rw [deimProj_def, obliqueProj_def]

/-- Idempotence of the DEIM oblique projector whenever $E^{\mathsf{T}} U$ is invertible. -/
theorem deimProj_mul_self {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) :
    deimProj U E * deimProj U E = deimProj U E := by
  rw [deimProj_eq_obliqueProj]
  exact obliqueProj_mul_self (isBiorthogonalPair_mul_inv_of_isUnit hInv)

/-- Exactness of the DEIM projector on the basis matrix $U$: $\mathbb{P} U = U$. -/
theorem deimProj_mul_left {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) :
    deimProj U E * U = U := by
  calc deimProj U E * U = U * ((Eᵀ * U)⁻¹ * (Eᵀ * U)) := by
        simp only [deimProj_def, Matrix.mul_assoc]
    _ = U := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.mul_one]

/-- Left-transpose invariance on $E$: $E^{\mathsf{T}} \mathbb{P} = E^{\mathsf{T}}$. -/
theorem transpose_mul_deimProj {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) :
    Eᵀ * deimProj U E = Eᵀ := by
  rw [deimProj_eq_obliqueProj]
  exact transpose_mul_obliqueProj (isBiorthogonalPair_mul_inv_of_isUnit hInv)

/-- Exactness of the DEIM projector on $\mathrm{range}(U)$: $\mathbb{P}(U c) = U c$. -/
theorem deimProj_mulVec_of_mem_range {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) (c : m → ℝ) :
    deimProj U E *ᵥ (U *ᵥ c) = U *ᵥ c := by rw [mulVec_mulVec, deimProj_mul_left hInv]

/-- Coordinate interpolation property: $E^{\mathsf{T}} (\mathbb{P} f) = E^{\mathsf{T}} f$. -/
theorem deimProj_interp_eq {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) (f : n → ℝ) :
    Eᵀ *ᵥ (deimProj U E *ᵥ f) = Eᵀ *ᵥ f := by rw [mulVec_mulVec, transpose_mul_deimProj hInv]

/-- When `m` is nonempty and $E^{\mathsf{T}} U$ is invertible, `deimProj U E ≠ 0`. -/
theorem deimProj_ne_zero [Nonempty m] {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) :
    deimProj U E ≠ 0 := by
  intro h0
  have hEt : Eᵀ = 0 := by
    have h := transpose_mul_deimProj hInv; rw [h0, Matrix.mul_zero] at h; exact h.symm
  have hdet : IsUnit (0 : Matrix m m ℝ).det := by
    rw [← Matrix.zero_mul U, ← hEt]; exact (Matrix.isUnit_iff_isUnit_det _).mp hInv
  rw [det_zero] at hdet; exact not_isUnit_zero hdet

/-- Full-dimension collapse: when `Fintype.card m = Fintype.card n` and $E^{\mathsf{T}} U$ is
invertible, `deimProj U E = 1`. -/
theorem deimProj_eq_one_of_card_eq [DecidableEq n] {U E : Matrix n m ℝ}
    (hInv : IsUnit (Eᵀ * U)) (hcard : Fintype.card m = Fintype.card n) : deimProj U E = 1 := by
  let e : m ≃ n := Fintype.equivOfCardEq hcard
  let U' : Matrix n n ℝ := U.submatrix id e.symm; let E' : Matrix n n ℝ := E.submatrix id e.symm
  have hdet' : IsUnit (E'ᵀ * U').det := by
    have hprod : E'ᵀ * U' = (Eᵀ * U).submatrix e.symm e.symm := by
      ext i j; simp only [U', E', Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
    rw [hprod, det_submatrix_equiv_self e.symm]; exact (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have hU'det : IsUnit U'.det := by rw [det_mul] at hdet'; exact isUnit_of_mul_isUnit_right hdet'
  have hPU' : deimProj U E * U' = U' := by
    ext i j; simpa only [U', Matrix.mul_apply, submatrix_apply, id_eq] using
      congrFun (congrFun (deimProj_mul_left hInv) i) (e.symm j)
  calc deimProj U E = deimProj U E * U' * U'⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv U' hU'det, Matrix.mul_one]
    _ = 1 := by rw [hPU', Matrix.mul_nonsing_inv U' hU'det]

/-- Oblique-orthogonal residual factorization:
$(I - \mathbb{P})(I - \Pi_{U, Q}) = I - \mathbb{P}$. -/
theorem one_sub_deimProj_mul_one_sub_qOrthProj [DecidableEq n] (Q : Matrix n n ℝ)
    {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) :
    (1 - deimProj U E) * (1 - qOrthProj Q U) = 1 - deimProj U E := by
  have hUeq : U = (U * (Eᵀ * U)⁻¹) * (Eᵀ * U) := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (Eᵀ * U)
      ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.mul_one]
  rw [deimProj_eq_obliqueProj]
  exact one_sub_obliqueProj_mul_one_sub_qOrthProj (isBiorthogonalPair_mul_inv_of_isUnit hInv) hUeq

/-- Szyld inequality for the DEIM projector: $\|I - \mathbb{P}\|_Q \le \|\mathbb{P}\|_Q$. -/
theorem qOpNorm_one_sub_deimProj_le_qOpNorm_deimProj [DecidableEq n] [Nonempty m]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) :
    qOpNorm Q (1 - deimProj U E) ≤ qOpNorm Q (deimProj U E) :=
  qOpNorm_one_sub_le_of_isIdempotentElem hQ (deimProj_mul_self hInv) (deimProj_ne_zero hInv)

/-- Szyld equality for a nontrivial DEIM projector ($\mathbb{P} \ne I$):
$\|I - \mathbb{P}\|_Q = \|\mathbb{P}\|_Q$. -/
theorem qOpNorm_one_sub_deimProj_eq_qOpNorm_deimProj [DecidableEq n] [Nonempty m]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U))
    (hP1 : deimProj U E ≠ 1) : qOpNorm Q (1 - deimProj U E) = qOpNorm Q (deimProj U E) :=
  qOpNorm_one_sub_eq_of_isIdempotentElem hQ (deimProj_mul_self hInv) (deimProj_ne_zero hInv) hP1

/-- Weighted operator norm reduction for a $Q$-orthonormal DEIM basis:
$\|\mathbb{P}\|_Q = \|(E^{\mathsf{T}} U)^{-1} E^{\mathsf{T}}\|_{Q \to I_m}$. -/
theorem qOpNorm_deimProj_eq_qOpNormFromTo {Q : Matrix n n ℝ} {U E : Matrix n m ℝ}
    (hU : IsQOrthonormal Q U) :
    qOpNorm Q (deimProj U E) = qOpNormFromTo Q (1 : Matrix m m ℝ) ((Eᵀ * U)⁻¹ * Eᵀ) := by
  have hpt : ∀ x : n → ℝ,
      qNorm Q (deimProj U E *ᵥ x) = qNorm (1 : Matrix m m ℝ) (((Eᵀ * U)⁻¹ * Eᵀ) *ᵥ x) := fun x ↦ by
    rw [deimProj_def, Matrix.mul_assoc, ← mulVec_mulVec, hU.qNorm_mulVec, qNorm_def, qNormSq_one]
  rw [qOpNorm_def, qOpNormFromTo_def, qOpNormFromTo_def]; simp_rw [hpt]

/-- Euclidean Chaturantabut--Sorensen projector norm identity: for `IsQOrthonormal 1 U` and
injective `p : m → n`, $\|\mathbb{P}\|_{I_n} = \|(E_p^{\mathsf{T}} U)^{-1}\|_{I_m}$. -/
theorem qOpNorm_deimProj_eq_qOpNorm_inv [DecidableEq n] {U : Matrix n m ℝ}
    (hU : IsQOrthonormal (1 : Matrix n n ℝ) U) {p : m → n} (hp : Function.Injective p) :
    qOpNorm (1 : Matrix n n ℝ) (deimProj U (deimSelectionMatrix p)) =
      qOpNorm (1 : Matrix m m ℝ) ((deimSelectionMatrix p)ᵀ * U)⁻¹ := by
  let E : Matrix n m ℝ := deimSelectionMatrix p; let A : Matrix m m ℝ := (Eᵀ * U)⁻¹
  rw [qOpNorm_deimProj_eq_qOpNormFromTo hU]
  refine le_antisymm ?_ ?_
  · refine qOpNormFromTo_le_of_forall_le (qOpNorm_nonneg (1 : Matrix m m ℝ) A) fun x ↦ ?_
    rw [← mulVec_mulVec]
    have h2 : qNorm (1 : Matrix m m ℝ) (Eᵀ *ᵥ x) ≤ qNorm (1 : Matrix n n ℝ) x := by
      rw [qNorm_def, qNorm_def, qNormSq_one, qNormSq_one]
      exact Real.sqrt_le_sqrt (deimSelectionMatrix_dotProduct_le hp x)
    exact (qNorm_mulVec_le_qOpNorm (PosDef.one (n := m) (R := ℝ)) A (Eᵀ *ᵥ x)).trans
      (mul_le_mul_of_nonneg_left h2 (qOpNorm_nonneg _ _))
  · refine qOpNorm_le_of_forall_le (qOpNormFromTo_nonneg _ _ _) fun y ↦ ?_
    have hEtE : Eᵀ * E = 1 := deimSelectionMatrix_transpose_mul_self hp
    have hEq : (A * Eᵀ) *ᵥ (E *ᵥ y) = A *ᵥ y := by
      rw [mulVec_mulVec, Matrix.mul_assoc, hEtE, Matrix.mul_one]
    have hnorm : qNorm (1 : Matrix n n ℝ) (E *ᵥ y) = qNorm (1 : Matrix m m ℝ) y := by
      rw [qNorm_def, qNorm_def, qNormSq_one, qNormSq_one, dotProduct_mulVec, ← mulVec_transpose,
        mulVec_mulVec, hEtE, one_mulVec]
    rw [← hEq, ← hnorm]
    exact qNorm_mulVec_le_qOpNormFromTo (PosDef.one (n := n) (R := ℝ))
      (PosDef.one (n := m) (R := ℝ)).posSemidef (A * Eᵀ) (E *ᵥ y)

/-- **Weighted $Q$-norm DEIM error bound (Chaturantabut--Sorensen with Szyld's identity)**:
$\|f - \mathbb{P} f\|_Q \le \|\mathbb{P}\|_Q \|(I - \Pi_{U, Q}) f\|_Q$. -/
theorem qNorm_sub_deimProj_le [DecidableEq n] [Nonempty m] {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) (f : n → ℝ) :
    qNorm Q (f - deimProj U E *ᵥ f) ≤
      qOpNorm Q (deimProj U E) * qNorm Q ((1 - qOrthProj Q U) *ᵥ f) := by
  have hfac : f - deimProj U E *ᵥ f = (1 - deimProj U E) *ᵥ ((1 - qOrthProj Q U) *ᵥ f) := by
    rw [mulVec_mulVec, one_sub_deimProj_mul_one_sub_qOrthProj Q hInv, sub_mulVec, one_mulVec]
  rw [hfac]
  exact (qNorm_mulVec_le_qOpNorm hQ (1 - deimProj U E) _).trans
    (mul_le_mul_of_nonneg_right (qOpNorm_one_sub_deimProj_le_qOpNorm_deimProj hQ hInv)
      (qNorm_nonneg Q _))

/-- Quasi-optimal weighted DEIM error bound against any $U a$ when `IsQOrthonormal Q U`. -/
theorem qNorm_sub_deimProj_le_of_isQOrthonormal [Nonempty m] {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {U E : Matrix n m ℝ} (hU : IsQOrthonormal Q U) (hInv : IsUnit (Eᵀ * U))
    (f : n → ℝ) (a : m → ℝ) :
    qNorm Q (f - deimProj U E *ᵥ f) ≤ qOpNorm Q (deimProj U E) * qNorm Q (f - U *ᵥ a) := by
  classical
  have h1 := qNorm_sub_deimProj_le (Q := Q) hQ hInv f; rw [sub_mulVec, one_mulVec] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hU.qNorm_sub_qOrthProj_le hQ.posSemidef f a)
    (qOpNorm_nonneg Q _))

/-- **Unweighted Euclidean Chaturantabut--Sorensen DEIM error bound**:
$\|f - \mathbb{P} f\|_2 \le \|(E_p^{\mathsf{T}} U)^{-1}\|_2 \|(I - U U^{\mathsf{T}}) f\|_2$. -/
theorem qNorm_sub_deimProj_one_le [DecidableEq n] [Nonempty m] {U : Matrix n m ℝ}
    (hU : IsQOrthonormal (1 : Matrix n n ℝ) U) {p : m → n} (hp : Function.Injective p)
    (hInv : IsUnit ((deimSelectionMatrix p)ᵀ * U)) (f : n → ℝ) :
    qNorm (1 : Matrix n n ℝ) (f - deimProj U (deimSelectionMatrix p) *ᵥ f) ≤
      qOpNorm (1 : Matrix m m ℝ) ((deimSelectionMatrix p)ᵀ * U)⁻¹ *
        qNorm (1 : Matrix n n ℝ) ((1 - qOrthProj (1 : Matrix n n ℝ) U) *ᵥ f) := by
  rw [← qOpNorm_deimProj_eq_qOpNorm_inv hU hp]
  exact qNorm_sub_deimProj_le (PosDef.one (n := n) (R := ℝ)) hInv f

end DeimProjector

/-! ### 2. Greedy DEIM Index Selection and Unconditional Invertibility -/

section GreedySelection

variable {n : Type*}

/-- Leading `j`-column prefix submatrix $U_{<j}$ of `U : Matrix n (Fin k) ℝ` (`hj : j ≤ k`). -/
def deimPrefixMatrix {k : ℕ} (U : Matrix n (Fin k) ℝ) (j : ℕ) (hj : j ≤ k) :
    Matrix n (Fin j) ℝ := Matrix.of fun i l ↦ U i (Fin.castLE hj l)

/-- Unfolded definition of `Matrix.deimPrefixMatrix`. -/
theorem deimPrefixMatrix_def {k : ℕ} (U : Matrix n (Fin k) ℝ) (j : ℕ) (hj : j ≤ k) :
    deimPrefixMatrix U j hj = Matrix.of fun i l ↦ U i (Fin.castLE hj l) := by rfl

@[simp, grind =] theorem deimPrefixMatrix_apply {k : ℕ} (U : Matrix n (Fin k) ℝ) (j : ℕ)
    (hj : j ≤ k) (i : n) (l : Fin j) :
    deimPrefixMatrix U j hj i l = U i (Fin.castLE hj l) := by rfl

@[simp, grind =] theorem deimPrefixMatrix_self {k : ℕ} (U : Matrix n (Fin k) ℝ) :
    deimPrefixMatrix U k le_rfl = U := by ext i l; rfl

/-- An index achieving $\max_{i \in n} |r_i|$ on a nonempty finite index type `n`. -/
noncomputable def deimArgmax [Fintype n] [Nonempty n] (r : n → ℝ) : n :=
  (Finset.exists_max_image Finset.univ (fun i : n ↦ |r i|) Finset.univ_nonempty).choose

/-- Maximality of `Matrix.deimArgmax`: $|r_i| \le |r_{\mathrm{argmax}(r)}|$ for all `i`. -/
theorem le_abs_deimArgmax [Fintype n] [Nonempty n] (r : n → ℝ) (i : n) :
    |r i| ≤ |r (deimArgmax r)| :=
  (Finset.exists_max_image Finset.univ (fun i : n ↦ |r i|) Finset.univ_nonempty).choose_spec.2
    i (Finset.mem_univ i)

/-- Every nonzero vector has a nonzero entry at `Matrix.deimArgmax r`. -/
theorem deimArgmax_apply_ne_zero [Fintype n] [Nonempty n] {r : n → ℝ} (hr : r ≠ 0) :
    r (deimArgmax r) ≠ 0 := by
  intro h0; apply hr; ext i
  have hle := le_abs_deimArgmax r i; rw [h0, abs_zero] at hle; exact abs_nonpos_iff.mp hle

/-- DEIM residual $u - U_{\mathrm{prev}} (E_{\mathrm{prev}}^{\mathsf{T}} U_{\mathrm{prev}})^{-1}
E_{\mathrm{prev}}^{\mathsf{T}} u$. -/
noncomputable def deimResidual [Fintype n] [DecidableEq n] {j : ℕ}
    (U_prev : Matrix n (Fin j) ℝ) (p_prev : Fin j → n) (u : n → ℝ) : n → ℝ :=
  let E := deimSelectionMatrix p_prev; u - U_prev *ᵥ ((Eᵀ * U_prev)⁻¹ *ᵥ (Eᵀ *ᵥ u))

/-- Unfolded definition of `Matrix.deimResidual`. -/
theorem deimResidual_def [Fintype n] [DecidableEq n] {j : ℕ}
    (U_prev : Matrix n (Fin j) ℝ) (p_prev : Fin j → n) (u : n → ℝ) :
    deimResidual U_prev p_prev u =
      u - U_prev *ᵥ (((deimSelectionMatrix p_prev)ᵀ * U_prev)⁻¹ *ᵥ
        ((deimSelectionMatrix p_prev)ᵀ *ᵥ u)) := by rfl

/-- One greedy DEIM selection step: appends `deimArgmax (deimResidual U_prev p_prev u)`. -/
noncomputable def deimGreedyStep [Fintype n] [DecidableEq n] [Nonempty n] {j : ℕ}
    (U_prev : Matrix n (Fin j) ℝ) (p_prev : Fin j → n) (u : n → ℝ) : Fin (j + 1) → n :=
  Fin.snoc p_prev (deimArgmax (deimResidual U_prev p_prev u))

/-- Unfolded definition of `Matrix.deimGreedyStep`. -/
theorem deimGreedyStep_def [Fintype n] [DecidableEq n] [Nonempty n] {j : ℕ}
    (U_prev : Matrix n (Fin j) ℝ) (p_prev : Fin j → n) (u : n → ℝ) :
    deimGreedyStep U_prev p_prev u =
      Fin.snoc p_prev (deimArgmax (deimResidual U_prev p_prev u)) := by rfl

/-- Recursive prefix of the first `j` greedy DEIM indices for `U : Matrix n (Fin k) ℝ`. -/
noncomputable def deimIndicesPrefix [Fintype n] [DecidableEq n] [Nonempty n] {k : ℕ}
    (U : Matrix n (Fin k) ℝ) : (j : ℕ) → j ≤ k → (Fin j → n)
  | 0, _ => Fin.elim0
  | j + 1, hj =>
    deimGreedyStep (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
      (deimIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩)

@[simp, grind =] theorem deimIndicesPrefix_zero [Fintype n] [DecidableEq n] [Nonempty n] {k : ℕ}
    (U : Matrix n (Fin k) ℝ) (h0 : 0 ≤ k) : deimIndicesPrefix U 0 h0 = Fin.elim0 := by rfl

/-- Recursive step equation for `Matrix.deimIndicesPrefix`. -/
theorem deimIndicesPrefix_succ [Fintype n] [DecidableEq n] [Nonempty n] {k : ℕ}
    (U : Matrix n (Fin k) ℝ) (j : ℕ) (hj : j + 1 ≤ k) :
    deimIndicesPrefix U (j + 1) hj =
      deimGreedyStep (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
        (deimIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩) := by rfl

/-- Complete tuple of greedy DEIM interpolation indices for `U : Matrix n (Fin k) ℝ`. -/
noncomputable def deimIndices [Fintype n] [DecidableEq n] [Nonempty n] {k : ℕ}
    (U : Matrix n (Fin k) ℝ) : Fin k → n := deimIndicesPrefix U k le_rfl

/-- Unfolded definition of `Matrix.deimIndices`. -/
theorem deimIndices_def [Fintype n] [DecidableEq n] [Nonempty n] {k : ℕ}
    (U : Matrix n (Fin k) ℝ) : deimIndices U = deimIndicesPrefix U k le_rfl := by rfl

private lemma deimResidual_apply_prev_eq_zero [Fintype n] [DecidableEq n] {j : ℕ}
    {U_prev : Matrix n (Fin j) ℝ} {p_prev : Fin j → n}
    (hInv : IsUnit ((deimSelectionMatrix p_prev)ᵀ * U_prev)) (u : n → ℝ) (a : Fin j) :
    deimResidual U_prev p_prev u (p_prev a) = 0 := by
  let E := deimSelectionMatrix p_prev
  have h1 : Eᵀ *ᵥ deimResidual U_prev p_prev u = 0 := by
    rw [deimResidual_def, mulVec_sub, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_nonsing_inv (Eᵀ * U_prev) ((Matrix.isUnit_iff_isUnit_det _).mp hInv),
      one_mulVec, sub_self]
  have h2 := congrFun h1 a; rwa [transpose_deimSelectionMatrix_mulVec] at h2

private lemma deimResidual_ne_zero_of_linearIndependent [Fintype n] [DecidableEq n] {k j : ℕ}
    {U : Matrix n (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) (hj : j + 1 ≤ k)
    (p_prev : Fin j → n) :
    deimResidual (deimPrefixMatrix U j (Nat.le_of_succ_le hj)) p_prev
      (fun i ↦ U i ⟨j, hj⟩) ≠ 0 := by
  intro h0
  let hj' : j ≤ k := Nat.le_of_succ_le hj; let U_prev := deimPrefixMatrix U j hj'
  obtain ⟨c, hUc⟩ : ∃ c : Fin j → ℝ, (fun i ↦ U i ⟨j, hj⟩) = U_prev *ᵥ c := ⟨_, sub_eq_zero.mp h0⟩
  have hcol : U.col ⟨j, hj⟩ = ∑ a : Fin j, c a • U.col (Fin.castLE hj' a) := by
    ext i; simpa [U_prev, mulVec, dotProduct, mul_comm] using congrFun hUc i
  have hmem : U.col ⟨j, hj⟩ ∈ Submodule.span ℝ (U.col '' Set.range (Fin.castLE hj')) := by
    rw [hcol]; exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hj' a, ⟨a, rfl⟩, rfl⟩)
  have hnotmem : (⟨j, hj⟩ : Fin k) ∉ Set.range (Fin.castLE hj') := by
    rintro ⟨a, ha⟩; exact absurd (congrArg Fin.val ha) (Nat.ne_of_lt a.isLt)
  exact hU.notMem_span_image hnotmem hmem

private lemma det_deimPrefix_succ [Fintype n] [DecidableEq n] [Nonempty n] {k j : ℕ}
    (U : Matrix n (Fin k) ℝ) (hj : j + 1 ≤ k)
    (hInv : IsUnit ((deimSelectionMatrix (deimIndicesPrefix U j (Nat.le_of_succ_le hj)))ᵀ *
      deimPrefixMatrix U j (Nat.le_of_succ_le hj))) :
    ((deimSelectionMatrix (deimIndicesPrefix U (j + 1) hj))ᵀ *
      deimPrefixMatrix U (j + 1) hj).det =
      ((deimSelectionMatrix (deimIndicesPrefix U j (Nat.le_of_succ_le hj)))ᵀ *
        deimPrefixMatrix U j (Nat.le_of_succ_le hj)).det *
        deimResidual (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
          (deimIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩)
          (deimArgmax (deimResidual (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
            (deimIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩))) := by
  let hj' : j ≤ k := Nat.le_of_succ_le hj
  let U_prev := deimPrefixMatrix U j hj'; let p_prev := deimIndicesPrefix U j hj'
  let u : n → ℝ := fun i ↦ U i ⟨j, hj⟩; let r : n → ℝ := deimResidual U_prev p_prev u
  let p_last : n := deimArgmax r
  let M_next := (deimSelectionMatrix (deimIndicesPrefix U (j + 1) hj))ᵀ *
    deimPrefixMatrix U (j + 1) hj
  let A : Matrix (Fin j) (Fin j) ℝ := (deimSelectionMatrix p_prev)ᵀ * U_prev
  let B : Matrix (Fin j) (Fin 1) ℝ := Matrix.of fun a _ ↦ u (p_prev a)
  let C : Matrix (Fin 1) (Fin j) ℝ := Matrix.of fun _ b ↦ U_prev p_last b
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ u p_last
  have hcast : ∀ a : Fin j, Fin.castAdd 1 a = a.castSucc := fun _ ↦ Fin.ext rfl
  have hlast : ∀ h : 0 < 1, Fin.natAdd j (⟨0, h⟩ : Fin 1) = Fin.last j :=
    fun _ ↦ Fin.ext (Nat.add_zero j)
  have hsub : M_next.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks A B C D := by
    ext (a | a) (b | b)
    · simp only [M_next, A, U_prev, transpose_deimSelectionMatrix_mul, submatrix_apply, id_eq,
        deimPrefixMatrix_apply, fromBlocks_apply₁₁, finSumFinEquiv_apply_left, hcast,
        deimIndicesPrefix_succ, deimGreedyStep_def, Fin.snoc_castSucc, Fin.castLE_castSucc]; rfl
    · fin_cases b; simp only [M_next, B, u, transpose_deimSelectionMatrix_mul, submatrix_apply,
        id_eq, deimPrefixMatrix_apply, fromBlocks_apply₁₂, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, hcast, deimIndicesPrefix_succ, deimGreedyStep_def,
        Fin.snoc_castSucc, of_apply]; rfl
    · fin_cases a; simp only [M_next, C, U_prev, p_last, r, transpose_deimSelectionMatrix_mul,
        submatrix_apply, id_eq, deimPrefixMatrix_apply, fromBlocks_apply₂₁,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hlast,
        deimIndicesPrefix_succ, deimGreedyStep_def, Fin.snoc_last, Fin.castLE_castSucc,
        of_apply]; rfl
    · fin_cases a; fin_cases b; simp only [M_next, D, u, p_last, r,
        transpose_deimSelectionMatrix_mul, submatrix_apply, id_eq, deimPrefixMatrix_apply,
        fromBlocks_apply₂₂, finSumFinEquiv_apply_right, hlast, deimIndicesPrefix_succ,
        deimGreedyStep_def, Fin.snoc_last, of_apply]; rfl
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hInv
  let _ : Invertible A := ⟨A⁻¹, Matrix.nonsing_inv_mul A hdetA, Matrix.mul_nonsing_inv A hdetA⟩
  have hdet : M_next.det = A.det * (D - C * A⁻¹ * B).det := by
    rw [← det_submatrix_equiv_self finSumFinEquiv M_next, hsub]
    exact det_fromBlocks₁₁ A B C D
  have hschur : (D - C * A⁻¹ * B).det = r p_last := by
    rw [det_unique]
    change u p_last - (C * A⁻¹ * B) 0 0 =
      u p_last - (U_prev *ᵥ (A⁻¹ *ᵥ ((deimSelectionMatrix p_prev)ᵀ *ᵥ u))) p_last
    congr 1; rw [transpose_deimSelectionMatrix_mulVec]
    simp only [C, B, of_apply, Matrix.mul_apply, mulVec, dotProduct, Function.comp_apply]
    calc ∑ x : Fin j, (∑ y : Fin j, U_prev p_last y * A⁻¹ y x) * u (p_prev x)
        = ∑ x : Fin j, ∑ y : Fin j, U_prev p_last y * (A⁻¹ y x * u (p_prev x)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ y : Fin j, ∑ x : Fin j, U_prev p_last y * (A⁻¹ y x * u (p_prev x)) := Finset.sum_comm
      _ = ∑ y : Fin j, U_prev p_last y * ∑ x : Fin j, A⁻¹ y x * u (p_prev x) :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
  rw [hdet, hschur]

/-- Inductive invariant of greedy DEIM: when `U.col` is linearly independent, every prefix `j ≤ k`
yields distinct indices and an invertible restricted matrix $E_j^{\mathsf{T}} U_j$. -/
theorem deimIndicesPrefix_injective_and_isUnit [Fintype n] [DecidableEq n] [Nonempty n] {k : ℕ}
    {U : Matrix n (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) :
    ∀ (j : ℕ) (hj : j ≤ k),
      Function.Injective (deimIndicesPrefix U j hj) ∧
        IsUnit ((deimSelectionMatrix (deimIndicesPrefix U j hj))ᵀ * deimPrefixMatrix U j hj) := by
  intro j; induction j with
  | zero =>
    intro h0; refine ⟨fun a _ ↦ a.elim0, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, det_isEmpty]; exact isUnit_one
  | succ j ih =>
    intro hj; have hj' : j ≤ k := Nat.le_of_succ_le hj
    obtain ⟨hinj_prev, hInv_prev⟩ := ih hj'
    let U_prev := deimPrefixMatrix U j hj'; let p_prev := deimIndicesPrefix U j hj'
    let u : n → ℝ := fun i ↦ U i ⟨j, hj⟩; let r : n → ℝ := deimResidual U_prev p_prev u
    have hr_max_ne : r (deimArgmax r) ≠ 0 :=
      deimArgmax_apply_ne_zero (deimResidual_ne_zero_of_linearIndependent hU hj p_prev)
    have hnotmem : ∀ a : Fin j, p_prev a ≠ deimArgmax r := fun a heq ↦
      hr_max_ne (heq ▸ deimResidual_apply_prev_eq_zero hInv_prev u a)
    have hinj : Function.Injective (deimIndicesPrefix U (j + 1) hj) := by
      rw [deimIndicesPrefix_succ, deimGreedyStep_def]; intro a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a
      · refine Fin.lastCases (fun _ ↦ rfl) (fun b' hab' ↦ ?_) b
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab'; exact absurd hab'.symm (hnotmem b')
      · refine Fin.lastCases (fun hab' ↦ ?_) (fun b' hab' ↦ ?_) b
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab'; exact absurd hab' (hnotmem a')
        · simp only [Fin.snoc_castSucc] at hab'; exact congrArg Fin.castSucc (hinj_prev hab')
    have hdet_next : IsUnit ((deimSelectionMatrix (deimIndicesPrefix U (j + 1) hj))ᵀ *
        deimPrefixMatrix U (j + 1) hj).det := by
      rw [det_deimPrefix_succ U hj hInv_prev]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hInv_prev).mul (Ne.isUnit hr_max_ne)
    exact ⟨hinj, (Matrix.isUnit_iff_isUnit_det _).mpr hdet_next⟩

/-- **Distinctness of greedy DEIM indices**: if `U.col` is linearly independent, then
`deimIndices U : Fin k → n` is injective. -/
theorem deimIndices_injective [Fintype n] [DecidableEq n] [Nonempty n] {k : ℕ}
    {U : Matrix n (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) :
    Function.Injective (deimIndices U) :=
  (deimIndicesPrefix_injective_and_isUnit hU k le_rfl).1

/-- **Unconditional invertibility of $E_m^{\mathsf{T}} U_m$ (Chaturantabut--Sorensen)**: for any
`U : Matrix n (Fin k) ℝ` with linearly independent columns, greedy DEIM yields invertible
$E^{\mathsf{T}} U$. -/
theorem isUnit_transpose_deimSelectionMatrix_mul_of_linearIndependent [Fintype n] [DecidableEq n]
    [Nonempty n] {k : ℕ} {U : Matrix n (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) :
    IsUnit ((deimSelectionMatrix (deimIndices U))ᵀ * U) := by
  simpa only [deimIndices_def, deimPrefixMatrix_self] using
    (deimIndicesPrefix_injective_and_isUnit hU k le_rfl).2

/-- Unconditional invertibility of $E_m^{\mathsf{T}} U_m$ under `Function.Injective U.mulVec`. -/
theorem isUnit_transpose_deimSelectionMatrix_mul_of_mulVec_injective [Fintype n] [DecidableEq n]
    [Nonempty n] {k : ℕ} {U : Matrix n (Fin k) ℝ} (hU : Function.Injective U.mulVec) :
    IsUnit ((deimSelectionMatrix (deimIndices U))ᵀ * U) :=
  isUnit_transpose_deimSelectionMatrix_mul_of_linearIndependent (Matrix.mulVec_injective_iff.mp hU)

/-- Unconditional invertibility of $E_m^{\mathsf{T}} U_m$ for any `IsQOrthonormal Q U`. -/
theorem isUnit_transpose_deimSelectionMatrix_mul_of_isQOrthonormal [Fintype n] [DecidableEq n]
    [Nonempty n] {k : ℕ} {Q : Matrix n n ℝ} {U : Matrix n (Fin k) ℝ} (hU : IsQOrthonormal Q U) :
    IsUnit ((deimSelectionMatrix (deimIndices U))ᵀ * U) :=
  isUnit_transpose_deimSelectionMatrix_mul_of_mulVec_injective hU.mulVec_injective

end GreedySelection

/-! ### 3. Complementary Coordinate Decomposition and Convex Pencil Determinant -/

section ComplementaryCoordsAndPencil

variable {k m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- First complementary DEIM coordinate $\zeta_1(x) = ((E^{\mathsf{T}} U)^{-1})^{\mathsf{T}}
U^{\mathsf{T}} x$, satisfying $\mathbb{P}^{\mathsf{T}} x = E \zeta_1(x)$. -/
noncomputable def deimCoordZeta1 (U E : Matrix n m ℝ) (x : n → ℝ) : m → ℝ :=
  ((Eᵀ * U)⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ x)

/-- Unfolded definition of `Matrix.deimCoordZeta1`. -/
theorem deimCoordZeta1_def (U E : Matrix n m ℝ) (x : n → ℝ) :
    deimCoordZeta1 U E x = ((Eᵀ * U)⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ x) := by rfl

/-- Second complementary DEIM coordinate $\zeta_2(x) = \widetilde{U}^{\mathsf{T}}
(I - \mathbb{P}^{\mathsf{T}}) x$. -/
noncomputable def deimCoordZeta2 [DecidableEq n] (U E : Matrix n m ℝ) (Utilde : Matrix n k ℝ)
    (x : n → ℝ) : k → ℝ := Utildeᵀ *ᵥ ((1 - (deimProj U E)ᵀ) *ᵥ x)

/-- Unfolded definition of `Matrix.deimCoordZeta2`. -/
theorem deimCoordZeta2_def [DecidableEq n] (U E : Matrix n m ℝ) (Utilde : Matrix n k ℝ)
    (x : n → ℝ) : deimCoordZeta2 U E Utilde x = Utildeᵀ *ᵥ ((1 - (deimProj U E)ᵀ) *ᵥ x) := by rfl

/-- Transpose-projector coordinate representation: $\mathbb{P}^{\mathsf{T}} x = E \zeta_1(x)$. -/
theorem transpose_deimProj_mulVec_eq (U E : Matrix n m ℝ) (x : n → ℝ) :
    (deimProj U E)ᵀ *ᵥ x = E *ᵥ deimCoordZeta1 U E x := by
  rw [deimProj_def, deimCoordZeta1_def, transpose_mul, transpose_mul, transpose_transpose,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Complementary transpose-projector representation:
$(I - \mathbb{P}^{\mathsf{T}}) x = (Q \widetilde{U}) \zeta_2(x)$. -/
theorem one_sub_transpose_deimProj_mulVec_eq [Fintype k] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {U E : Matrix n m ℝ} {Utilde : Matrix n k ℝ}
    (hInv : IsUnit (Eᵀ * U)) (hComp : qOrthProj Q U + qOrthProj Q Utilde = 1) (x : n → ℝ) :
    (1 - (deimProj U E)ᵀ) *ᵥ x = (Q * Utilde) *ᵥ deimCoordZeta2 U E Utilde x := by
  have h1 : (1 - (qOrthProj Q U)ᵀ) * (1 - (deimProj U E)ᵀ) = 1 - (deimProj U E)ᵀ := by
    have htr := congrArg Matrix.transpose (one_sub_deimProj_mul_one_sub_qOrthProj Q hInv)
    simpa only [transpose_mul, transpose_sub, transpose_one] using htr
  have h2 : (1 : Matrix n n ℝ) - (qOrthProj Q U)ᵀ = Q * Utilde * Utildeᵀ := by
    have htr := congrArg Matrix.transpose (sub_eq_of_eq_add' hComp.symm)
    rw [transpose_sub, transpose_one] at htr
    rw [htr, qOrthProj_def, transpose_mul, transpose_mul, transpose_transpose, hQ.eq,
      Matrix.mul_assoc]
  rw [deimCoordZeta2_def, mulVec_mulVec, mulVec_mulVec, ← h2, h1]

/-- **Complementary coordinate decomposition**:
$x = E \zeta_1(x) + (Q \widetilde{U}) \zeta_2(x)$. -/
theorem deim_complementary_coord_decomp [Fintype k] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {U E : Matrix n m ℝ} {Utilde : Matrix n k ℝ}
    (hInv : IsUnit (Eᵀ * U)) (hComp : qOrthProj Q U + qOrthProj Q Utilde = 1) (x : n → ℝ) :
    x = E *ᵥ deimCoordZeta1 U E x + (Q * Utilde) *ᵥ deimCoordZeta2 U E Utilde x := by
  rw [← transpose_deimProj_mulVec_eq U E x,
    ← one_sub_transpose_deimProj_mulVec_eq hQ hInv hComp x, sub_mulVec, one_mulVec]; abel

/-- Action of the convex pencil in complementary DEIM coordinates:
$(\theta I_n + (1 - \theta) \mathbb{P}^{\mathsf{T}}) x =
E \zeta_1(x) + \theta (Q \widetilde{U}) \zeta_2(x)$. -/
theorem deim_convex_pencil_mulVec [Fintype k] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {U E : Matrix n m ℝ} {Utilde : Matrix n k ℝ}
    (hInv : IsUnit (Eᵀ * U)) (hComp : qOrthProj Q U + qOrthProj Q Utilde = 1)
    (θ : ℝ) (x : n → ℝ) :
    (θ • (1 : Matrix n n ℝ) + (1 - θ) • (deimProj U E)ᵀ) *ᵥ x =
      E *ᵥ deimCoordZeta1 U E x + θ • ((Q * Utilde) *ᵥ deimCoordZeta2 U E Utilde x) := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    ← one_sub_transpose_deimProj_mulVec_eq hQ hInv hComp x,
    ← transpose_deimProj_mulVec_eq U E x, sub_mulVec, one_mulVec]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- Dual $Q^{-1}$ squared norm of $(I - \mathbb{P}^{\mathsf{T}}) x$ equals
$\|\zeta_2(x)\|_2^2$ when $\widetilde{U}$ is $Q$-orthonormal. -/
theorem qNormSq_inv_one_sub_transpose_deimProj [Fintype k] [DecidableEq n] [DecidableEq k]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) {U E : Matrix n m ℝ} {Utilde : Matrix n k ℝ}
    (hInv : IsUnit (Eᵀ * U)) (hComp : qOrthProj Q U + qOrthProj Q Utilde = 1)
    (hUt : IsQOrthonormal Q Utilde) (x : n → ℝ) :
    qNormSq Q⁻¹ ((1 - (deimProj U E)ᵀ) *ᵥ x) =
      dotProduct (deimCoordZeta2 U E Utilde x) (deimCoordZeta2 U E Utilde x) := by
  have hQsymm : Q.IsSymm := by
    change Qᵀ = Q
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  rw [one_sub_transpose_deimProj_mulVec_eq hQsymm hInv hComp x, ← mulVec_mulVec,
    qNormSq_inv_mulVec hQ, hUt.qNormSq_mulVec]

/-- Invertibility of $E^{\mathsf{T}} U \in M_{m \times m}(\mathbb{R})$ implies
`Fintype.card m ≤ Fintype.card n`. -/
theorem card_le_of_isUnit_transpose_mul {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) :
    Fintype.card m ≤ Fintype.card n := by
  have hinj : Function.Injective U.mulVecLin := fun a b hab ↦
    Matrix.mulVec_injective_of_isUnit hInv (by
      rw [← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg (Eᵀ *ᵥ ·) hab)
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

/-- **Convex pencil determinant identity**: for any `U, E : Matrix n m ℝ` with invertible
$E^{\mathsf{T}} U$ and any $\theta \in \mathbb{R}$,
$\det(\theta I_n + (1 - \theta) \mathbb{P}^{\mathsf{T}}) = \theta^{|n| - |m|}$. -/
theorem det_smul_one_add_one_sub_smul_transpose_deimProj [DecidableEq n]
    {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) (θ : ℝ) :
    (θ • (1 : Matrix n n ℝ) + (1 - θ) • (deimProj U E)ᵀ).det =
      θ ^ (Fintype.card n - Fintype.card m) := by
  have hcard : Fintype.card m ≤ Fintype.card n := card_le_of_isUnit_transpose_mul hInv
  have hdetT : IsUnit ((Eᵀ * U)ᵀ).det := by
    rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hInv
  let A : Matrix n m ℝ := E * ((Eᵀ * U)⁻¹)ᵀ; let B : Matrix m n ℝ := Uᵀ
  have hP : (deimProj U E)ᵀ = A * B := by
    simp only [A, B, deimProj_def, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hBA : B * A = 1 := by
    calc B * A = (Eᵀ * U)ᵀ * ((Eᵀ * U)ᵀ)⁻¹ := by
          simp only [A, B, transpose_mul, transpose_nonsing_inv, transpose_transpose,
            Matrix.mul_assoc]
      _ = 1 := Matrix.mul_nonsing_inv _ hdetT
  have hne : ∀ t : ℝ, t ≠ 0 →
      (t • (1 : Matrix n n ℝ) + (1 - t) • (deimProj U E)ᵀ).det =
        t ^ (Fintype.card n - Fintype.card m) := fun t ht ↦ by
    have hfac : t • (1 : Matrix n n ℝ) + (1 - t) • (deimProj U E)ᵀ =
        t • ((1 : Matrix n n ℝ) + (((1 - t) / t) • A) * B) := by
      rw [hP, smul_add, Matrix.smul_mul, smul_smul, mul_div_cancel₀ _ ht]
    rw [hfac, det_smul, det_one_add_mul_comm, Matrix.mul_smul, hBA]
    have hcomb : (1 : Matrix m m ℝ) + ((1 - t) / t) • (1 : Matrix m m ℝ) =
        t⁻¹ • (1 : Matrix m m ℝ) := by
      nth_rw 1 [← one_smul ℝ (1 : Matrix m m ℝ)]; rw [← add_smul]; congr 1; field_simp [ht]; ring
    rw [hcomb, det_smul, det_one, mul_one, inv_pow, ← pow_sub₀ t ht hcard]
  by_cases hθ : θ = 0
  · subst hθ
    let f : ℝ → ℝ := fun t ↦ (t • (1 : Matrix n n ℝ) + (1 - t) • (deimProj U E)ᵀ).det
    have hf : Continuous f := Continuous.matrix_det
      ((continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const))
    have hseq : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hft := (hf.tendsto 0).comp hseq
    have heq : (f ∘ fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) =
        ((fun t : ℝ ↦ t ^ (Fintype.card n - Fintype.card m)) ∘ fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
      ext k; exact hne _ (inv_ne_zero (by positivity))
    rw [heq] at hft; exact tendsto_nhds_unique hft (((continuous_pow _).tendsto 0).comp hseq)
  · exact hne θ hθ

/-- Non-transposed convex pencil determinant identity:
$\det(\theta I_n + (1 - \theta) \mathbb{P}) = \theta^{|n| - |m|}$. -/
theorem det_smul_one_add_one_sub_smul_deimProj [DecidableEq n]
    {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) (θ : ℝ) :
    (θ • (1 : Matrix n n ℝ) + (1 - θ) • deimProj U E).det =
      θ ^ (Fintype.card n - Fintype.card m) := by
  rw [← det_transpose, transpose_add, transpose_smul, transpose_smul, transpose_one]
  exact det_smul_one_add_one_sub_smul_transpose_deimProj hInv θ

/-- Complementary selection Gram identity: if $U^{\mathsf{T}} U = I_m$ and
$E E^{\mathsf{T}} + E_\perp E_\perp^{\mathsf{T}} = I_n$, then
$(E^{\mathsf{T}} U)^{\mathsf{T}} (E^{\mathsf{T}} U) +
(E_\perp^{\mathsf{T}} U)^{\mathsf{T}} (E_\perp^{\mathsf{T}} U) = I_m$. -/
theorem complementary_selection_gram_add [Fintype k] [DecidableEq n]
    {U E : Matrix n m ℝ} {Eperp : Matrix n k ℝ}
    (hU : IsQOrthonormal (1 : Matrix n n ℝ) U) (hcomp : E * Eᵀ + Eperp * Eperpᵀ = 1) :
    (Eᵀ * U)ᵀ * (Eᵀ * U) + (Eperpᵀ * U)ᵀ * (Eperpᵀ * U) = 1 := by
  calc (Eᵀ * U)ᵀ * (Eᵀ * U) + (Eperpᵀ * U)ᵀ * (Eperpᵀ * U)
      = Uᵀ * (E * Eᵀ + Eperp * Eperpᵀ) * U := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_assoc]
    _ = Uᵀ * (1 : Matrix n n ℝ) * U := by rw [hcomp]
    _ = 1 := (isQOrthonormal_def (1 : Matrix n n ℝ) U).mp hU

end ComplementaryCoordsAndPencil

/-! ### 4. Separable Fréchet Gradient Compression and POD Gradient Covariance -/

section SeparableGradient

variable {m n : Type*}

/-- Separable scalar potential $h(x) = \sum_{i \in n} \phi_i(x_i)$ on `n → ℝ`. -/
def separableScalar [Fintype n] (φ : n → ℝ → ℝ) (x : n → ℝ) : ℝ := ∑ i : n, φ i (x i)

/-- Unfolded definition of `Matrix.separableScalar`. -/
theorem separableScalar_def [Fintype n] (φ : n → ℝ → ℝ) (x : n → ℝ) :
    separableScalar φ x = ∑ i : n, φ i (x i) := by rfl

/-- Componentwise gradient $\nabla h(x) = (\phi'_i(x_i))_{i \in n}$ of a separable potential. -/
def separableGrad (φ' : n → ℝ → ℝ) (x : n → ℝ) : n → ℝ := fun i ↦ φ' i (x i)

/-- Unfolded definition of `Matrix.separableGrad`. -/
theorem separableGrad_def (φ' : n → ℝ → ℝ) (x : n → ℝ) :
    separableGrad φ' x = fun i ↦ φ' i (x i) := by rfl

@[simp, grind =] theorem separableGrad_apply (φ' : n → ℝ → ℝ) (x : n → ℝ) (i : n) :
    separableGrad φ' x i = φ' i (x i) := by rfl

/-- Fréchet derivative of `separableScalar φ` is `Dynamics.dotProductCLM (separableGrad φ' x)`. -/
theorem hasFDerivAt_separableScalar [Fintype n] {φ φ' : n → ℝ → ℝ} {x : n → ℝ}
    (hφ : ∀ i : n, HasDerivAt (φ i) (φ' i (x i)) (x i)) :
    HasFDerivAt (separableScalar φ) (Dynamics.dotProductCLM (separableGrad φ' x)) x := by
  have hterm : ∀ i : n, HasFDerivAt (fun y : n → ℝ ↦ φ i (y i))
      (φ' i (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) x := fun i ↦
    (hφ i).comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt
  refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_fderiv ?_
  ext h
  simp only [Dynamics.dotProductCLM_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, separableGrad_apply]

/-- Exact Fréchet gradient of a reduced separable potential $z \mapsto h(V z)$ is
$V^{\mathsf{T}} \nabla h(V z)$. -/
theorem hasFDerivAt_separableScalar_comp_mulVec [Fintype m] [Fintype n] {φ φ' : n → ℝ → ℝ}
    (V : Matrix n m ℝ) (z : m → ℝ)
    (hφ : ∀ i : n, HasDerivAt (φ i) (φ' i ((V *ᵥ z) i)) ((V *ᵥ z) i)) :
    HasFDerivAt (fun w ↦ separableScalar φ (V *ᵥ w))
      (Dynamics.dotProductCLM (Vᵀ *ᵥ separableGrad φ' (V *ᵥ z))) z :=
  Dynamics.hasFDerivAt_comp_mulVec V z (hasFDerivAt_separableScalar hφ)

/-- **Sparse $O(m)$ DEIM evaluation for separable gradients**: applying the DEIM projector to
`separableGrad φ' z` evaluates $\phi'_{p(j)}(z_{p(j)})$ only at the $m$ selected indices. -/
theorem deimProj_separableGrad_eq_compressed [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix n m ℝ) (p : m → n) (φ' : n → ℝ → ℝ) (z : n → ℝ) :
    deimProj U (deimSelectionMatrix p) *ᵥ separableGrad φ' z =
      (U * ((deimSelectionMatrix p)ᵀ * U)⁻¹) *ᵥ (fun j ↦ φ' (p j) (z (p j))) := by
  rw [deimProj_def, ← mulVec_mulVec, transpose_deimSelectionMatrix_mulVec]; rfl

/-- **Fully compressed $O(m)$ evaluation of $\mathbb{P} \nabla h(\mathbb{P}^{\mathsf{T}} x)$**:
for injective `p : m → n`, evaluating $\mathbb{P} \nabla h(\mathbb{P}^{\mathsf{T}} x)$ depends only
on the $m$ selected coordinates $\zeta_1(x)_j$. -/
theorem deimProj_separableGrad_transpose_deimProj_eq_compressed [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : Matrix n m ℝ) {p : m → n} (hp : Function.Injective p)
    (φ' : n → ℝ → ℝ) (x : n → ℝ) :
    deimProj U (deimSelectionMatrix p) *ᵥ
        separableGrad φ' ((deimProj U (deimSelectionMatrix p))ᵀ *ᵥ x) =
      (U * ((deimSelectionMatrix p)ᵀ * U)⁻¹) *ᵥ
        (fun j ↦ φ' (p j) (deimCoordZeta1 U (deimSelectionMatrix p) x j)) := by
  rw [deimProj_separableGrad_eq_compressed]; congr 1; ext j
  have hcoord : ((deimProj U (deimSelectionMatrix p))ᵀ *ᵥ x) (p j) =
      deimCoordZeta1 U (deimSelectionMatrix p) x j := by
    calc ((deimProj U (deimSelectionMatrix p))ᵀ *ᵥ x) (p j)
        = ((deimSelectionMatrix p)ᵀ *ᵥ ((deimProj U (deimSelectionMatrix p))ᵀ *ᵥ x)) j := by
          rw [transpose_deimSelectionMatrix_mulVec]; rfl
      _ = deimCoordZeta1 U (deimSelectionMatrix p) x j := by
          rw [transpose_deimProj_mulVec_eq, mulVec_mulVec,
            deimSelectionMatrix_transpose_mul_self hp, one_mulVec]
  rw [hcoord]

end SeparableGradient

section PodGradientCovariance

variable {α m n s : Type*} [MeasurableSpace α] [Fintype n]

/-- POD gradient covariance operator
$K^\circ = \int g(x) g(x)^{\mathsf{T}} Q \, d\mu(x) \in M_{n \times n}(\mathbb{R})$. -/
noncomputable def podCovarianceOp (μ : MeasureTheory.Measure α) (g : α → n → ℝ)
    (Q : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ∫ x, (vecMulVec (g x) (g x) * Q) i j ∂μ

/-- Unfolded definition of `Matrix.podCovarianceOp`. -/
theorem podCovarianceOp_def (μ : MeasureTheory.Measure α) (g : α → n → ℝ) (Q : Matrix n n ℝ) :
    podCovarianceOp μ g Q = Matrix.of fun i j ↦ ∫ x, (vecMulVec (g x) (g x) * Q) i j ∂μ := by rfl

@[simp, grind =] theorem podCovarianceOp_apply (μ : MeasureTheory.Measure α) (g : α → n → ℝ)
    (Q : Matrix n n ℝ) (i j : n) :
    podCovarianceOp μ g Q i j = ∫ x, (vecMulVec (g x) (g x) * Q) i j ∂μ := by rfl

private lemma trace_vecMulVec_mul (v : n → ℝ) (A : Matrix n n ℝ) :
    Matrix.trace (vecMulVec v v * A) = dotProduct v (A *ᵥ v) := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec]
  calc ∑ i : n, ∑ j : n, v i * v j * A j i
      = ∑ j : n, ∑ i : n, v j * (A j i * v i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j : n, v j * ∑ i : n, A j i * v i :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm

/-- Trace of $K^\circ M$ equals $\int \mathrm{tr}(g(x) g(x)^{\mathsf{T}} Q M) \, d\mu(x)$ under
entrywise integrability of $g(x) g(x)^{\mathsf{T}} Q$. -/
theorem trace_podCovarianceOp_mul_eq_integral {μ : MeasureTheory.Measure α} {g : α → n → ℝ}
    {Q : Matrix n n ℝ}
    (hint : ∀ i j : n, MeasureTheory.Integrable (fun x ↦ (vecMulVec (g x) (g x) * Q) i j) μ)
    (M : Matrix n n ℝ) :
    Matrix.trace (podCovarianceOp μ g Q * M) =
      ∫ x, Matrix.trace (vecMulVec (g x) (g x) * Q * M) ∂μ := by
  have hinner : ∀ i : n,
      ∑ j : n, (∫ x, (vecMulVec (g x) (g x) * Q) i j ∂μ) * M j i =
        ∫ x, ∑ j : n, (vecMulVec (g x) (g x) * Q) i j * M j i ∂μ := fun i ↦ by
    simp_rw [← MeasureTheory.integral_mul_const]
    exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hint i j).mul_const _).symm
  calc Matrix.trace (podCovarianceOp μ g Q * M)
      = ∑ i : n, ∑ j : n, (∫ x, (vecMulVec (g x) (g x) * Q) i j ∂μ) * M j i := by
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, podCovarianceOp_apply]
    _ = ∑ i : n, ∫ x, ∑ j : n, (vecMulVec (g x) (g x) * Q) i j * M j i ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ hinner i
    _ = ∫ x, Matrix.trace (vecMulVec (g x) (g x) * Q * M) ∂μ :=
        (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).mul_const _).symm

/-- **Mean squared $Q$-projection error via the POD covariance trace**:
$\int \|(I - \Pi_{U, Q}) g(x)\|_Q^2 \, d\mu(x) = \mathrm{tr}(K^\circ (I - \Pi_{U, Q}))$. -/
theorem integral_qNormSq_one_sub_qOrthProj_eq_trace [Fintype m] [DecidableEq m] [DecidableEq n]
    {μ : MeasureTheory.Measure α} {g : α → n → ℝ} {Q : Matrix n n ℝ} {U : Matrix n m ℝ}
    (hQ : Q.IsSymm) (hU : IsQOrthonormal Q U)
    (hint : ∀ i j : n, MeasureTheory.Integrable (fun x ↦ (vecMulVec (g x) (g x) * Q) i j) μ) :
    ∫ x, qNormSq Q ((1 - qOrthProj Q U) *ᵥ g x) ∂μ =
      Matrix.trace (podCovarianceOp μ g Q * (1 - qOrthProj Q U)) := by
  rw [trace_podCovarianceOp_mul_eq_integral hint]
  have h1 : (1 - qOrthProj Q U)ᵀ * Q = Q * (1 - qOrthProj Q U) := by
    rw [transpose_sub, transpose_one, sub_mul, Matrix.one_mul, qOrthProj_transpose_mul hQ,
      Matrix.mul_sub, Matrix.mul_one]
  have h2 : (1 - qOrthProj Q U) * (1 - qOrthProj Q U) = 1 - qOrthProj Q U := by
    rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hU.qOrthProj_mul_self]; abel
  have hproj : (1 - qOrthProj Q U)ᵀ * Q * (1 - qOrthProj Q U) = Q * (1 - qOrthProj Q U) := by
    rw [h1, Matrix.mul_assoc, h2]
  have hpt : ∀ x : α,
      Matrix.trace (vecMulVec (g x) (g x) * Q * (1 - qOrthProj Q U)) =
        qNormSq Q ((1 - qOrthProj Q U) *ᵥ g x) := fun x ↦ by
    rw [Matrix.mul_assoc, trace_vecMulVec_mul]; symm
    rw [qNormSq_def, qInner_def]; nth_rw 1 [← vecMul_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hproj]
  simp_rw [hpt]

/-- **POD covariance trace tail-sum identity**: if `qOrthProj Q U + qOrthProj Q Utilde = 1`,
`IsQOrthonormal Q Utilde`, and `podCovarianceOp μ g Q * Utilde = Utilde * diagonal σ`, then
$\int \|(I - \Pi_{U, Q}) g(x)\|_Q^2 \, d\mu(x) = \sum_{i \in s} \sigma_i$. -/
theorem integral_qNormSq_one_sub_qOrthProj_eq_sum_tailEigenvalues [Fintype m] [Fintype s]
    [DecidableEq m] [DecidableEq n] [DecidableEq s]
    {μ : MeasureTheory.Measure α} {g : α → n → ℝ} {Q : Matrix n n ℝ}
    {U : Matrix n m ℝ} {Utilde : Matrix n s ℝ} {σ : s → ℝ}
    (hQ : Q.IsSymm) (hU : IsQOrthonormal Q U) (hUt : IsQOrthonormal Q Utilde)
    (hcomp : qOrthProj Q U + qOrthProj Q Utilde = 1)
    (heig : podCovarianceOp μ g Q * Utilde = Utilde * diagonal σ)
    (hint : ∀ i j : n, MeasureTheory.Integrable (fun x ↦ (vecMulVec (g x) (g x) * Q) i j) μ) :
    ∫ x, qNormSq Q ((1 - qOrthProj Q U) *ᵥ g x) ∂μ = ∑ i : s, σ i := by
  rw [integral_qNormSq_one_sub_qOrthProj_eq_trace hQ hU hint]
  exact trace_mul_one_sub_qOrthProj_eq_sum_tailEigenvalues hcomp hUt heig

end PodGradientCovariance

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma qOpNorm_one_fin_one_const (c : ℝ) (hc : 0 ≤ c) :
    qOpNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ ↦ c) = c := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
  have hact : ∀ x : Fin 1 → ℝ, qNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (A *ᵥ x) =
      c * qNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) x := fun x ↦ by
    have hmul : A *ᵥ x = c • x := by ext i; fin_cases i; simp [A, mulVec, dotProduct]
    rw [hmul, qNorm_smul, abs_of_nonneg hc]
  refine le_antisymm (qOpNorm_le_of_forall_le hc fun x ↦ (hact x).le) ?_
  have h1 := qNorm_mulVec_le_qOpNorm (PosDef.one (n := Fin 1) (R := ℝ)) A (fun _ ↦ 1)
  have hq1 : qNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) = 1 := by
    simp [qNorm_def, qNormSq_one, dotProduct]
  rw [hact, hq1, mul_one, mul_one] at h1; exact h1

/-- **Non-vacuity and sharpness witness for DEIM on `Fin 2`**: for $U = [3/5, 4/5]^{\mathsf{T}}$,
greedy DEIM selects index `1`, $E^{\mathsf{T}} U = [4/5]$ is invertible, $\|\mathbb{P}\|_2 = 5/4 >
1$, the DEIM error bound is attained with equality at $f = [1, 0]^{\mathsf{T}}$, and
$\det(\theta I_2 + (1 - \theta) \mathbb{P}^{\mathsf{T}}) = \theta$ for all
$\theta \in \mathbb{R}$. -/
theorem deim_witness_fin_two :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5
    let p : Fin 1 → Fin 2 := deimIndices U
    let E : Matrix (Fin 2) (Fin 1) ℝ := deimSelectionMatrix p
    let f : Fin 2 → ℝ := ![1, 0]
    IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) U ∧ p 0 = 1 ∧ Function.Injective p ∧
      IsUnit (Eᵀ * U) ∧ qOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (deimProj U E) = 5 / 4 ∧
      qNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (f - deimProj U E *ᵥ f) =
        qOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (deimProj U E) *
          qNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
            ((1 - qOrthProj (1 : Matrix (Fin 2) (Fin 2) ℝ) U) *ᵥ f) ∧
      ∀ θ : ℝ, (θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 - θ) • (deimProj U E)ᵀ).det = θ := by
  dsimp only
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5
  let p : Fin 1 → Fin 2 := deimIndices U; let E : Matrix (Fin 2) (Fin 1) ℝ := deimSelectionMatrix p
  let f : Fin 2 → ℝ := ![1, 0]
  have hU : IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) U := by
    rw [isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hp0 : p 0 = 1 := by
    let r0 := deimResidual (deimPrefixMatrix U 0 (Nat.zero_le 1))
      (deimIndicesPrefix U 0 (Nat.zero_le 1)) (fun i ↦ U i 0)
    have hmax := le_abs_deimArgmax r0 1
    have hp0_eq : p 0 = deimArgmax r0 := by
      change deimGreedyStep (deimPrefixMatrix U 0 (Nat.zero_le 1))
        (deimIndicesPrefix U 0 (Nat.zero_le 1)) (fun i ↦ U i 0) (Fin.last 0) = deimArgmax r0
      rw [deimGreedyStep_def, Fin.snoc_last]
    have hres : ∀ i : Fin 2, r0 i = U i 0 := fun i ↦ by simp [r0, deimResidual_def]
    rw [← hp0_eq, hres 1, hres (p 0)] at hmax
    match h : p 0 with
    | 0 => rw [h] at hmax; simp [U] at hmax; norm_num at hmax
    | 1 => rfl
  have hinj : Function.Injective p :=
    deimIndices_injective (Matrix.mulVec_injective_iff.mp hU.mulVec_injective)
  have hInv : IsUnit (Eᵀ * U) := isUnit_transpose_deimSelectionMatrix_mul_of_isQOrthonormal hU
  have hEtU : Eᵀ * U = Matrix.of fun _ _ ↦ (4 / 5 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [E, transpose_deimSelectionMatrix_mul, hp0, U]
  have hEtU_inv : (Eᵀ * U)⁻¹ = Matrix.of fun _ _ ↦ (5 / 4 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hEtU]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hnormP : qOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (deimProj U E) = 5 / 4 := by
    rw [qOpNorm_deimProj_eq_qOpNorm_inv hU hinj, hEtU_inv]
    exact qOpNorm_one_fin_one_const (5 / 4) (by norm_num)
  have hPf : deimProj U E *ᵥ f = 0 := by
    ext i; fin_cases i <;>
      simp [deimProj_def, hEtU_inv, E, U, f, hp0, mulVec, dotProduct, Matrix.mul_apply,
        deimSelectionMatrix_apply, Fin.sum_univ_two]
  have hLHS : qNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (f - deimProj U E *ᵥ f) = 1 := by
    rw [hPf, sub_zero, qNorm_def, qNormSq_one]; simp [f, dotProduct, Fin.sum_univ_two]
  have hOrth : (1 - qOrthProj (1 : Matrix (Fin 2) (Fin 2) ℝ) U) *ᵥ f = ![16 / 25, -12 / 25] := by
    ext i; fin_cases i <;>
      simp [qOrthProj_def, U, f, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
  have hRHS_norm :
      qNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1 - qOrthProj (1 : Matrix (Fin 2) (Fin 2) ℝ) U) *ᵥ f) = 4 / 5 := by
    rw [hOrth, qNorm_def, qNormSq_one]
    have hdot : dotProduct (![16 / 25, -12 / 25] : Fin 2 → ℝ) ![16 / 25, -12 / 25] =
        (4 / 5 : ℝ) ^ 2 := by simp [dotProduct, Fin.sum_univ_two]; norm_num
    rw [hdot, Real.sqrt_sq (by norm_num)]
  refine ⟨hU, hp0, hinj, hInv, hnormP, ?_, fun θ ↦ ?_⟩
  · rw [hLHS, hnormP, hRHS_norm]; norm_num
  · rw [det_smul_one_add_one_sub_smul_transpose_deimProj hInv θ]; simp

/-- **Sharpness witness for greedy index selection on `Fin 2`**: for $U = [0, 1]^{\mathsf{T}}$,
non-greedy $p_{\mathrm{bad}}(0) = 0$ gives singular $E_{p_{\mathrm{bad}}}^{\mathsf{T}} U = 0$,
whereas greedy `deimIndices U` guarantees invertibility. -/
theorem deim_non_greedy_singular_witness_fin_two :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0
    let pBad : Fin 1 → Fin 2 := fun _ ↦ 0
    IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) U ∧
      ¬ IsUnit ((deimSelectionMatrix pBad)ᵀ * U) ∧
      IsUnit ((deimSelectionMatrix (deimIndices U))ᵀ * U) := by
  dsimp only
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0
  let pBad : Fin 1 → Fin 2 := fun _ ↦ 0
  have hU : IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) U := by
    rw [isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
  have hbad : (deimSelectionMatrix pBad)ᵀ * U = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [pBad, U, transpose_deimSelectionMatrix_mul]
  refine ⟨hU, ?_, isUnit_transpose_deimSelectionMatrix_mul_of_isQOrthonormal hU⟩
  rw [hbad, Matrix.isUnit_iff_isUnit_det, det_zero]; exact not_isUnit_zero

end Witnesses

end Matrix
