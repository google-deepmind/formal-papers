module

public import PaperLib.LinearAlgebra.TubalTensor.TubalArray
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Third-Order Tubal Tensor Algebras, Matrix Subalgebras, and Transformation Invariances

Transform-domain tubal multiplication `tubalMul M`, its commutative matrix subalgebra
`tubalMatrixSubalgebra M hM` (`R_M[a] = M⁻¹ * Matrix.diagonal (M *ᵥ a) * M`), the tensor
`⋆_M`-product `starM` and transpose-mode-3 variant `starMOrth`, `idTensor M`, `⋆_M`-orthogonality
(`IsStarMOrthogonal`), `⋆_M`-orthonormal columns (`HasStarMOrthonormalCols`), `⋆_M`-invertibility
(`IsStarMInvertible`, `starMInv`), Frobenius bounds and isometries over `ℝ`, sign and diagonal-sign
laws, and sharp left permutation invariance (`Matrix.IsPermMatrix`).

## Main declarations

* `Matrix.IsPermMatrix`: permutation matrices `∃ σ : Equiv.Perm n, P = σ.permMatrix R`, `{0, 1}`
  form, closure (`1`, `*`, `ᵀ`, `⁻¹`), `Matrix.orthogonalGroup`, and `mulVec` characterization.
* `TubalArray.tubalMul`, `TubalArray.idTube`, `TubalArray.tubalAlgMatrix`,
  `TubalArray.tubalMatrixSubalgebra`, `TubalArray.tubalMatrixSubalgebraAlgEquiv`.
* `TubalArray.starM`, `TubalArray.starMOrth`, `TubalArray.idTensor`,
  `TubalArray.HasStarMOrthonormalCols`, `TubalArray.IsStarMOrthogonal`, `TubalArray.starMInv`,
  `TubalArray.IsStarMInvertible`, `TubalArray.norm_starM_le`,
  `TubalArray.norm_starM_of_hasStarMOrthonormalCols`,
  `TubalArray.IsStarMOrthogonal.norm_starM_left`, `TubalArray.IsStarMOrthogonal.norm_starM_right`.
* `TubalArray.starMChain`, `TubalArray.starMChain_neg_matrix`,
  `TubalArray.starM_diagonal_of_sign`, `TubalArray.forall_tubalMul_mul_eq_iff_isPermMatrix`,
  `TubalArray.forall_tubalAlgMatrix_mul_eq_iff_isPermMatrix`,
  `TubalArray.forall_starM_mul_eq_iff_isPermMatrix`.

## References

* Elizabeth Newman, Katherine Keegan, *Optimal Matrix-Mimetic Tensor Algebras via Variable
  Projection*, arXiv:2406.06942 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped Matrix InnerProductSpace

/-! ### 1. Permutation Matrices (`Matrix.IsPermMatrix`) -/

namespace Matrix
private lemma permMatrix_apply_eq {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) (i j : n) : σ.permMatrix R i j = if j = σ i then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

section BasicPerm
variable {n R : Type*} [DecidableEq n]
section ZeroOne
variable [Zero R] [One R]
/-- `P : Matrix n n R` is a *permutation matrix* if `P = σ.permMatrix R` for `σ : Equiv.Perm n`. -/
def IsPermMatrix (P : Matrix n n R) : Prop := ∃ σ : Equiv.Perm n, P = σ.permMatrix R

theorem isPermMatrix_def (P : Matrix n n R) :
    P.IsPermMatrix = ∃ σ : Equiv.Perm n, P = σ.permMatrix R := rfl

@[simp, grind =] theorem isPermMatrix_iff {P : Matrix n n R} :
    P.IsPermMatrix ↔ ∃ σ : Equiv.Perm n, P = σ.permMatrix R := Iff.rfl

/-- `P` is a permutation matrix iff `P = Matrix.of fun i j ↦ if j = σ i then 1 else 0`. -/
theorem isPermMatrix_iff_exists_of {P : Matrix n n R} :
    P.IsPermMatrix ↔ ∃ σ : Equiv.Perm n, P = Matrix.of fun i j ↦ if j = σ i then 1 else 0 :=
  exists_congr fun σ ↦ by
    rw [show σ.permMatrix R = Matrix.of fun i j ↦ if j = σ i then 1 else 0 from
      Matrix.ext (permMatrix_apply_eq σ)]

/-- Every `σ.permMatrix R` satisfies `Matrix.IsPermMatrix`. -/
theorem isPermMatrix_permMatrix (σ : Equiv.Perm n) : (σ.permMatrix R).IsPermMatrix := ⟨σ, rfl⟩

/-- The identity matrix `1` is a permutation matrix. -/
theorem isPermMatrix_one : (1 : Matrix n n R).IsPermMatrix := ⟨1, Matrix.permMatrix_one.symm⟩

/-- Every entry of a permutation matrix equals `0` or `1`. -/
theorem IsPermMatrix.apply_eq_zero_or_one {P : Matrix n n R} (hP : P.IsPermMatrix) (i j : n) :
    P i j = 0 ∨ P i j = 1 := by
  rcases hP with ⟨σ, rfl⟩; rw [permMatrix_apply_eq]; split_ifs <;> [exact .inr rfl; exact .inl rfl]

/-- `Matrix.IsPermMatrix` is closed under transposition. -/
theorem IsPermMatrix.transpose {P : Matrix n n R} (hP : P.IsPermMatrix) : Pᵀ.IsPermMatrix := by
  rcases hP with ⟨σ, rfl⟩; exact ⟨σ⁻¹, Matrix.transpose_permMatrix σ⟩
end ZeroOne

/-- Over a non-associative semiring, `Matrix.IsPermMatrix` is closed under multiplication. -/
theorem IsPermMatrix.mul [Fintype n] [NonAssocSemiring R] {P Q : Matrix n n R}
    (hP : P.IsPermMatrix) (hQ : Q.IsPermMatrix) : (P * Q).IsPermMatrix := by
  rcases hP with ⟨σ, rfl⟩; rcases hQ with ⟨τ, rfl⟩; exact ⟨τ * σ, (Matrix.permMatrix_mul τ σ).symm⟩

section CommRing
variable [Fintype n] [CommRing R]
/-- Every permutation matrix belongs to `Matrix.orthogonalGroup n R`. -/
theorem IsPermMatrix.mem_orthogonalGroup {P : Matrix n n R} (hP : P.IsPermMatrix) :
    P ∈ Matrix.orthogonalGroup n R := by
  rcases hP with ⟨σ, rfl⟩
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

/-- Every permutation matrix has orthonormal columns (`Pᵀ * P = 1`). -/
theorem IsPermMatrix.isOrthonormalCols {P : Matrix n n R} (hP : P.IsPermMatrix) :
    P.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' n R).mp hP.mem_orthogonalGroup)

/-- Every permutation matrix has unit determinant. -/
theorem IsPermMatrix.isUnit_det {P : Matrix n n R} (hP : P.IsPermMatrix) : IsUnit P.det :=
  Matrix.isUnit_det_of_left_inverse
    ((Matrix.mem_orthogonalGroup_iff' n R).mp hP.mem_orthogonalGroup)

/-- The nonsingular inverse of a permutation matrix equals its transpose. -/
theorem IsPermMatrix.inv_eq_transpose {P : Matrix n n R} (hP : P.IsPermMatrix) : P⁻¹ = Pᵀ :=
  Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' n R).mp hP.mem_orthogonalGroup)

/-- `Matrix.IsPermMatrix` is closed under nonsingular matrix inversion. -/
theorem IsPermMatrix.inv {P : Matrix n n R} (hP : P.IsPermMatrix) : P⁻¹.IsPermMatrix :=
  hP.inv_eq_transpose ▸ hP.transpose

private lemma permMatrix_inv_eq (σ : Equiv.Perm n) : (σ.permMatrix R)⁻¹ = (σ⁻¹).permMatrix R := by
  rw [(isPermMatrix_permMatrix σ).inv_eq_transpose, Matrix.transpose_permMatrix]

private lemma permMatrix_inv_mul_diagonal_mul_permMatrix (σ : Equiv.Perm n) (u : n → R) :
    (σ.permMatrix R)⁻¹ * Matrix.diagonal (u ∘ σ) * σ.permMatrix R = Matrix.diagonal u := by
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, permMatrix_inv_eq, Matrix.permMatrix_mulVec,
    Matrix.permMatrix_mulVec]
  rw [show Matrix.diagonal (u ∘ σ) *ᵥ ((Pi.single j 1 : n → R) ∘ σ) = (u * Pi.single j 1) ∘ σ by
    ext i; simp [Matrix.mulVec_diagonal]]
  ext i; simp [Function.comp_apply, Matrix.mulVec_diagonal]

/-- Over an integral domain, invertible `P` has multiplicative `mulVec` iff `P.IsPermMatrix`. -/
theorem isPermMatrix_iff_mulVec_mul [IsDomain R] {P : Matrix n n R} (hP : IsUnit P.det) :
    (∀ u v : n → R, P *ᵥ (u * v) = (P *ᵥ u) * (P *ᵥ v)) ↔ P.IsPermMatrix := by
  refine ⟨fun hmul ↦ ?_, fun ⟨σ, hσ⟩ u v ↦ by subst hσ; simp only [Matrix.permMatrix_mulVec]; rfl⟩
  have hidem : ∀ i j : n, P i j = 0 ∨ P i j = 1 := fun i j ↦ by
    have hsingle : (Pi.single j 1 : n → R) * Pi.single j 1 = Pi.single j 1 := by
      ext l; by_cases hl : l = j <;> simp [hl]
    have hcol := congr_fun (hmul (Pi.single j 1) (Pi.single j 1)) i
    rw [hsingle, Matrix.mulVec_single_one, Pi.mul_apply, Matrix.col_apply] at hcol
    exact (mul_eq_zero.mp (by linear_combination -hcol : P i j * (P i j - 1) = 0)).imp
      id sub_eq_zero.mp
  have hdisj : ∀ (i j₁ j₂ : n), j₁ ≠ j₂ → P i j₁ * P i j₂ = 0 := fun i j₁ j₂ hj ↦ by
    have hsingle : (Pi.single j₁ 1 : n → R) * Pi.single j₂ 1 = 0 := by
      ext l; by_cases hl : l = j₁ <;> simp [hl, hj]
    simpa only [hsingle, Matrix.mulVec_zero, Pi.zero_apply, Pi.mul_apply, Matrix.mulVec_single_one,
      Matrix.col_apply] using (congr_fun (hmul (Pi.single j₁ 1) (Pi.single j₂ 1)) i).symm
  have hexists : ∀ i : n, ∃ j : n, P i j ≠ 0 := fun i ↦ by
    by_contra! hall
    have h1 : (P * P⁻¹) i i = 1 := by rw [Matrix.mul_nonsing_inv P hP, Matrix.one_apply_eq]
    simp [Matrix.mul_apply, hall] at h1
  choose f hf using hexists
  have hentry : ∀ i j : n, P i j = if j = f i then 1 else 0 := fun i j ↦ by
    by_cases hj : j = f i
    · subst hj; simp [(hidem i (f i)).resolve_left (hf i)]
    · simp [hj, (mul_eq_zero.mp (hdisj i (f i) j (Ne.symm hj))).resolve_left (hf i)]
  have hfinj : Function.Injective f := fun i₁ i₂ hfi ↦ by
    have hrow : (Pi.single i₁ 1 : n → R) ᵥ* P = Pi.single i₂ 1 ᵥ* P := by
      rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one]; ext j; simp [hentry, hfi]
    have hcan := congr_arg (fun v ↦ v ᵥ* P⁻¹) hrow
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv P hP, Matrix.vecMul_one] at hcan
    by_contra hne; have heval := congr_fun hcan i₁; simp [hne] at heval
  exact isPermMatrix_iff_exists_of.mpr
    ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), Matrix.ext hentry⟩

/-- Non-identity permutation matrix witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_isPermMatrix_ne_one_fin_two :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.IsPermMatrix ∧ P ≠ 1 := by
  refine ⟨(Equiv.swap (0 : Fin 2) 1).permMatrix ℝ, isPermMatrix_permMatrix _, fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun h 0) 0; rw [permMatrix_apply_eq] at h00; simp at h00

/-- `Matrix.givensFinTwo` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem givensFinTwo_mem_orthogonalGroup : givensFinTwo ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mpr
    (Matrix.isOrthonormalCols_iff.mp isOrthonormalCols_givensFinTwo)

/-- `Matrix.givensFinTwo` is not a permutation matrix. -/
theorem not_isPermMatrix_givensFinTwo : ¬ givensFinTwo.IsPermMatrix := fun hP ↦ by
  have h00 := hP.apply_eq_zero_or_one 0 0; rw [givensFinTwo_def] at h00; norm_num at h00

/-- Non-tautology witness: a `2 × 2` real orthogonal matrix that is not a permutation matrix. -/
theorem exists_mem_orthogonalGroup_not_isPermMatrix_fin_two :
    ∃ G : Matrix (Fin 2) (Fin 2) ℝ, G ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ ¬ G.IsPermMatrix :=
  ⟨givensFinTwo, givensFinTwo_mem_orthogonalGroup, not_isPermMatrix_givensFinTwo⟩
end CommRing
end BasicPerm
end Matrix

/-! ### 2. Tubal Multiplication & Underlying Matrix Subalgebra -/

namespace TubalTensor.TubalArray
noncomputable section TubalAlgebra

section CommRing
variable {n₃ R : Type*} [Fintype n₃] [DecidableEq n₃] [CommRing R]
section Unconditional
variable (M : Matrix n₃ n₃ R)
/-- Transform-domain *tubal multiplication* `tubalMul M a b := M⁻¹ *ᵥ ((M *ᵥ a) * (M *ᵥ b))`. -/
def tubalMul (a b : n₃ → R) : n₃ → R := M⁻¹ *ᵥ ((M *ᵥ a) * (M *ᵥ b))

theorem tubalMul_def (a b : n₃ → R) : tubalMul M a b = M⁻¹ *ᵥ ((M *ᵥ a) * (M *ᵥ b)) := rfl

@[simp, grind =] theorem zero_tubalMul (b : n₃ → R) : tubalMul M 0 b = 0 := by simp [tubalMul]

@[simp, grind =] theorem tubalMul_zero (a : n₃ → R) : tubalMul M a 0 = 0 := by simp [tubalMul]

/-- Tubal multiplication is unconditionally commutative. -/
theorem tubalMul_comm (a b : n₃ → R) : tubalMul M a b = tubalMul M b a := by
  rw [tubalMul_def, tubalMul_def, mul_comm]

/-- Tubal multiplication distributes over addition on the right. -/
theorem tubalMul_add (a b₁ b₂ : n₃ → R) :
    tubalMul M a (b₁ + b₂) = tubalMul M a b₁ + tubalMul M a b₂ := by
  rw [tubalMul_def, tubalMul_def, tubalMul_def, Matrix.mulVec_add, mul_add, Matrix.mulVec_add]

/-- Tubal multiplication distributes over addition on the left. -/
theorem add_tubalMul (a₁ a₂ b : n₃ → R) :
    tubalMul M (a₁ + a₂) b = tubalMul M a₁ b + tubalMul M a₂ b := by
  rw [tubalMul_def, tubalMul_def, tubalMul_def, Matrix.mulVec_add, add_mul, Matrix.mulVec_add]

theorem smul_tubalMul (r : R) (a b : n₃ → R) : tubalMul M (r • a) b = r • tubalMul M a b := by
  rw [tubalMul_def, tubalMul_def, Matrix.mulVec_smul, smul_mul_assoc, Matrix.mulVec_smul]

theorem tubalMul_smul (r : R) (a b : n₃ → R) : tubalMul M a (r • b) = r • tubalMul M a b := by
  rw [tubalMul_comm, smul_tubalMul, tubalMul_comm]

@[simp, grind =] theorem neg_tubalMul (a b : n₃ → R) : tubalMul M (-a) b = -tubalMul M a b := by
  simpa only [neg_one_smul] using smul_tubalMul M (-1) a b

@[simp, grind =] theorem tubalMul_neg (a b : n₃ → R) : tubalMul M a (-b) = -tubalMul M a b := by
  simpa only [neg_one_smul] using tubalMul_smul M (-1) a b

/-- Matrix operator `tubalAlgMatrix M a := M⁻¹ * Matrix.diagonal (M *ᵥ a) * M`. -/
def tubalAlgMatrix (a : n₃ → R) : Matrix n₃ n₃ R := M⁻¹ * Matrix.diagonal (M *ᵥ a) * M

theorem tubalAlgMatrix_def (a : n₃ → R) :
    tubalAlgMatrix M a = M⁻¹ * Matrix.diagonal (M *ᵥ a) * M := rfl

@[simp, grind =] theorem tubalAlgMatrix_zero : tubalAlgMatrix M 0 = 0 := by simp [tubalAlgMatrix]

/-- `tubalAlgMatrix M` is additive in the tube `a`. -/
theorem tubalAlgMatrix_add (a b : n₃ → R) :
    tubalAlgMatrix M (a + b) = tubalAlgMatrix M a + tubalAlgMatrix M b := by
  rw [tubalAlgMatrix_def, tubalAlgMatrix_def, tubalAlgMatrix_def, Matrix.mulVec_add, Pi.add_def,
    ← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul]

/-- `tubalAlgMatrix M` commutes with scalar multiplication in `a`. -/
theorem tubalAlgMatrix_smul (r : R) (a : n₃ → R) :
    tubalAlgMatrix M (r • a) = r • tubalAlgMatrix M a := by
  rw [tubalAlgMatrix_def, tubalAlgMatrix_def, Matrix.mulVec_smul, Matrix.diagonal_smul,
    Matrix.mul_smul, Matrix.smul_mul]

@[simp, grind =] theorem tubalAlgMatrix_neg (a : n₃ → R) :
    tubalAlgMatrix M (-a) = -tubalAlgMatrix M a := by
  simpa only [neg_one_smul] using tubalAlgMatrix_smul M (-1) a

/-- Unconditional vectorized action `tubalMul M a b = tubalAlgMatrix M a *ᵥ b`. -/
theorem tubalMul_eq_mulVec (a b : n₃ → R) : tubalMul M a b = tubalAlgMatrix M a *ᵥ b := by
  rw [tubalAlgMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, tubalMul_def]
  congr 1; ext k; exact (Matrix.mulVec_diagonal (M *ᵥ a) (M *ᵥ b) k).symm

/-- Transpose formula for `tubalAlgMatrix M a`. -/
theorem transpose_tubalAlgMatrix (a : n₃ → R) :
    (tubalAlgMatrix M a)ᵀ = Mᵀ * Matrix.diagonal (M *ᵥ a) * M⁻¹ᵀ := by
  rw [tubalAlgMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- Explicit evaluation of `(tubalAlgMatrix M a)ᵀ *ᵥ c`. -/
theorem transpose_tubalAlgMatrix_mulVec (a c : n₃ → R) :
    (tubalAlgMatrix M a)ᵀ *ᵥ c = Mᵀ *ᵥ ((M *ᵥ a) * (M⁻¹ᵀ *ᵥ c)) := by
  rw [transpose_tubalAlgMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1; ext k; exact Matrix.mulVec_diagonal (M *ᵥ a) (M⁻¹ᵀ *ᵥ c) k

/-- Transposed dot-product adjointness `tubalMul M a b ⬝ᵥ c = b ⬝ᵥ ((tubalAlgMatrix M a)ᵀ *ᵥ c)`. -/
theorem tubalMul_dotProduct_right (a b c : n₃ → R) :
    tubalMul M a b ⬝ᵥ c = b ⬝ᵥ ((tubalAlgMatrix M a)ᵀ *ᵥ c) := by
  rw [dotProduct_comm, tubalMul_eq_mulVec, Matrix.dotProduct_mulVec, dotProduct_comm,
    ← Matrix.mulVec_transpose]

/-- Transposed dot-product adjointness `tubalMul M a b ⬝ᵥ c = a ⬝ᵥ ((tubalAlgMatrix M b)ᵀ *ᵥ c)`. -/
theorem tubalMul_dotProduct_left (a b c : n₃ → R) :
    tubalMul M a b ⬝ᵥ c = a ⬝ᵥ ((tubalAlgMatrix M b)ᵀ *ᵥ c) := by
  rw [tubalMul_comm, tubalMul_dotProduct_right]

/-- Transform-domain *identity tube* `idTube M := M⁻¹ *ᵥ 1`. -/
def idTube : n₃ → R := M⁻¹ *ᵥ 1

theorem idTube_def : idTube M = M⁻¹ *ᵥ 1 := rfl
end Unconditional
@[simp, grind =] theorem idTube_one : idTube (1 : Matrix n₃ n₃ R) = 1 := by simp [idTube]

@[simp, grind =] theorem idTube_zero : idTube (0 : Matrix n₃ n₃ R) = 0 := by simp [idTube]

section InvertibleTransform
variable {M : Matrix n₃ n₃ R}
private lemma conj_diagonal_cancel (hM : IsUnit M.det) (u : n₃ → R) :
    M * (M⁻¹ * Matrix.diagonal u * M) * M⁻¹ = Matrix.diagonal u := by
  calc M * (M⁻¹ * Matrix.diagonal u * M) * M⁻¹
      = (M * M⁻¹) * Matrix.diagonal u * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal u := by rw [Matrix.mul_nonsing_inv M hM, Matrix.one_mul, Matrix.mul_one]

private lemma conj_diagonal_mul (hM : IsUnit M.det) (u v : n₃ → R) :
    M⁻¹ * Matrix.diagonal (u * v) * M =
      (M⁻¹ * Matrix.diagonal u * M) * (M⁻¹ * Matrix.diagonal v * M) := by
  rw [Pi.mul_def, ← Matrix.diagonal_mul_diagonal]
  calc M⁻¹ * (Matrix.diagonal u * Matrix.diagonal v) * M
      = M⁻¹ * Matrix.diagonal u * (M * M⁻¹) * Matrix.diagonal v * M := by
          rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (M⁻¹ * Matrix.diagonal u * M) * (M⁻¹ * Matrix.diagonal v * M) := by
          simp only [Matrix.mul_assoc]

/-- Under `IsUnit M.det`, `M *ᵥ ·` intertwines `tubalMul M` with entrywise multiplication. -/
theorem mulVec_tubalMul (hM : IsUnit M.det) (a b : n₃ → R) :
    M *ᵥ tubalMul M a b = (M *ᵥ a) * (M *ᵥ b) := by
  rw [tubalMul_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]

/-- Under `IsUnit M.det`, `M *ᵥ idTube M = 1`. -/
theorem mulVec_idTube (hM : IsUnit M.det) : M *ᵥ idTube M = 1 := by
  rw [idTube_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]

/-- Under `IsUnit M.det`, tubal multiplication `tubalMul M` is associative. -/
theorem tubalMul_assoc (hM : IsUnit M.det) (a b c : n₃ → R) :
    tubalMul M (tubalMul M a b) c = tubalMul M a (tubalMul M b c) := by
  rw [tubalMul_def, mulVec_tubalMul hM, tubalMul_def, mulVec_tubalMul hM, mul_assoc]

/-- Under `IsUnit M.det`, `idTube M` is the right identity for `tubalMul M`. -/
theorem tubalMul_idTube (hM : IsUnit M.det) (a : n₃ → R) : tubalMul M a (idTube M) = a := by
  rw [tubalMul_def, mulVec_idTube hM, mul_one, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]

/-- Under `IsUnit M.det`, `idTube M` is the left identity for `tubalMul M`. -/
theorem idTube_tubalMul (hM : IsUnit M.det) (a : n₃ → R) : tubalMul M (idTube M) a = a := by
  rw [tubalMul_comm, tubalMul_idTube hM]

/-- Under `IsUnit M.det`, `tubalAlgMatrix M (idTube M) = 1`. -/
theorem tubalAlgMatrix_idTube (hM : IsUnit M.det) : tubalAlgMatrix M (idTube M) = 1 := by
  rw [tubalAlgMatrix_def, mulVec_idTube hM, Pi.one_def, Matrix.diagonal_one, Matrix.mul_one,
    Matrix.nonsing_inv_mul M hM]

/-- Under `IsUnit M.det`, `tubalAlgMatrix M` intertwines `tubalMul M` with matrix multiplication. -/
theorem tubalAlgMatrix_tubalMul (hM : IsUnit M.det) (a b : n₃ → R) :
    tubalAlgMatrix M (tubalMul M a b) = tubalAlgMatrix M a * tubalAlgMatrix M b := by
  rw [tubalAlgMatrix_def, mulVec_tubalMul hM, conj_diagonal_mul hM, ← tubalAlgMatrix_def,
    ← tubalAlgMatrix_def]

/-- Under `IsUnit M.det`, matrices in the image of `tubalAlgMatrix M` commute. -/
theorem tubalAlgMatrix_mul_comm (hM : IsUnit M.det) (a b : n₃ → R) :
    tubalAlgMatrix M a * tubalAlgMatrix M b = tubalAlgMatrix M b * tubalAlgMatrix M a := by
  rw [← tubalAlgMatrix_tubalMul hM, tubalMul_comm, tubalAlgMatrix_tubalMul hM]

/-- Under `IsUnit M.det`, `tubalAlgMatrix M` is injective. -/
theorem tubalAlgMatrix_injective (hM : IsUnit M.det) : Function.Injective (tubalAlgMatrix M) :=
  fun a b hab ↦ by
    have h1 : tubalMul M a (idTube M) = tubalMul M b (idTube M) := by
      rw [tubalMul_eq_mulVec, tubalMul_eq_mulVec, hab]
    rwa [tubalMul_idTube hM, tubalMul_idTube hM] at h1

/-- Under `IsUnit M.det`, the trace of `tubalAlgMatrix M a` equals `∑ k, (M *ᵥ a) k`. -/
theorem trace_tubalAlgMatrix (hM : IsUnit M.det) (a : n₃ → R) :
    Matrix.trace (tubalAlgMatrix M a) = ∑ k, (M *ᵥ a) k := by
  rw [tubalAlgMatrix_def, Matrix.trace_conj' (M.isUnit_iff_isUnit_det.mpr hM),
    Matrix.trace_diagonal]

/-- Bundled commutative `R`-subalgebra `{tubalAlgMatrix M a | a : n₃ → R}` for invertible `M`. -/
def tubalMatrixSubalgebra (M : Matrix n₃ n₃ R) (hM : IsUnit M.det) :
    Subalgebra R (Matrix n₃ n₃ R) where
  carrier := Set.range (tubalAlgMatrix M)
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨tubalMul M a b, tubalAlgMatrix_tubalMul hM a b⟩
  one_mem' := ⟨idTube M, tubalAlgMatrix_idTube hM⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, tubalAlgMatrix_add M a b⟩
  zero_mem' := ⟨0, tubalAlgMatrix_zero M⟩
  algebraMap_mem' r := ⟨r • idTube M, by
    rw [tubalAlgMatrix_smul, tubalAlgMatrix_idTube hM, Algebra.algebraMap_eq_smul_one]⟩

@[simp, grind =] theorem mem_tubalMatrixSubalgebra_iff {hM : IsUnit M.det} {X : Matrix n₃ n₃ R} :
    X ∈ tubalMatrixSubalgebra M hM ↔ ∃ a : n₃ → R, tubalAlgMatrix M a = X := Iff.rfl

/-- Canonical `R`-algebra equivalence `(n₃ → R) ≃ₐ[R] tubalMatrixSubalgebra M hM` sending `u` to
`M⁻¹ * Matrix.diagonal u * M` with inverse `X ↦ Matrix.diag (M * X * M⁻¹)`. -/
def tubalMatrixSubalgebraAlgEquiv (M : Matrix n₃ n₃ R) (hM : IsUnit M.det) :
    (n₃ → R) ≃ₐ[R] tubalMatrixSubalgebra M hM where
  toFun u := ⟨M⁻¹ * Matrix.diagonal u * M, mem_tubalMatrixSubalgebra_iff.mpr ⟨M⁻¹ *ᵥ u, by
    rw [tubalAlgMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]⟩⟩
  invFun X := Matrix.diag (M * (X : Matrix n₃ n₃ R) * M⁻¹)
  left_inv u := by dsimp only; rw [conj_diagonal_cancel hM u, Matrix.diag_diagonal]
  right_inv := by
    rintro ⟨X, hX⟩; rcases mem_tubalMatrixSubalgebra_iff.mp hX with ⟨a, rfl⟩; apply Subtype.ext
    dsimp only; rw [tubalAlgMatrix_def, conj_diagonal_cancel hM (M *ᵥ a), Matrix.diag_diagonal]
  map_mul' u v := by exact Subtype.ext (conj_diagonal_mul hM u v)
  map_add' u v := by
    apply Subtype.ext; change M⁻¹ * Matrix.diagonal (u + v) * M = _ + _
    rw [Pi.add_def, ← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r u := by
    apply Subtype.ext
    change M⁻¹ * Matrix.diagonal (r • u) * M = r • (M⁻¹ * Matrix.diagonal u * M)
    rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

@[simp, grind =] theorem coe_tubalMatrixSubalgebraAlgEquiv_apply (hM : IsUnit M.det) (u : n₃ → R) :
    ((tubalMatrixSubalgebraAlgEquiv M hM u : tubalMatrixSubalgebra M hM) : Matrix n₃ n₃ R) =
      M⁻¹ * Matrix.diagonal u * M := rfl

@[simp, grind =] theorem tubalMatrixSubalgebraAlgEquiv_symm_apply (hM : IsUnit M.det)
    (X : tubalMatrixSubalgebra M hM) :
    (tubalMatrixSubalgebraAlgEquiv M hM).symm X =
      Matrix.diag (M * (X : Matrix n₃ n₃ R) * M⁻¹) := rfl
end InvertibleTransform
end CommRing

/-! ### 3. Tensor `⋆_M`-Product, Identity, Orthogonality, and Invertibility -/

section StarMOrth
variable {n₁ p n₂ n₃ R : Type*} [Fintype p] [Fintype n₃] [CommSemiring R]
/-- Transpose-mode-3 product `((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod Mᵀ`. -/
def starMOrth (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    TubalArray n₁ n₂ n₃ R := ((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod Mᵀ

theorem starMOrth_def (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    A.starMOrth B M = ((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod Mᵀ := rfl

@[simp, grind =] theorem zero_starMOrth (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    (0 : TubalArray n₁ p n₃ R).starMOrth B M = 0 := by simp [starMOrth]

@[simp, grind =] theorem starMOrth_zero (A : TubalArray n₁ p n₃ R) (M : Matrix n₃ n₃ R) :
    A.starMOrth (0 : TubalArray p n₂ n₃ R) M = 0 := by simp [starMOrth]

theorem add_starMOrth (A₁ A₂ : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R)
    (M : Matrix n₃ n₃ R) : (A₁ + A₂).starMOrth B M = A₁.starMOrth B M + A₂.starMOrth B M := by
  rw [starMOrth_def, add_mode3Prod, add_facewiseProd, add_mode3Prod]; rfl

theorem starMOrth_add (A : TubalArray n₁ p n₃ R) (B₁ B₂ : TubalArray p n₂ n₃ R)
    (M : Matrix n₃ n₃ R) : A.starMOrth (B₁ + B₂) M = A.starMOrth B₁ M + A.starMOrth B₂ M := by
  rw [starMOrth_def, add_mode3Prod, facewiseProd_add, add_mode3Prod]; rfl
section FixedABOrth
variable (c : R) (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R)
theorem smul_starMOrth : (c • A).starMOrth B M = c • A.starMOrth B M := by
  rw [starMOrth_def, smul_mode3Prod, smul_facewiseProd, smul_mode3Prod]; rfl

theorem starMOrth_smul : A.starMOrth (c • B) M = c • A.starMOrth B M := by
  rw [starMOrth_def, smul_mode3Prod, facewiseProd_smul, smul_mode3Prod]; rfl
end FixedABOrth
theorem transpose_starMOrth (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R)
    (M : Matrix n₃ n₃ R) : (A.starMOrth B M).transpose = B.transpose.starMOrth A.transpose M := by
  rw [starMOrth_def, transpose_mode3Prod, transpose_facewiseProd, transpose_mode3Prod,
    transpose_mode3Prod, starMOrth_def]
end StarMOrth

section StarM
variable {n₁ p q n₂ m r n₃ R : Type*} [Fintype n₃] [DecidableEq n₃] [CommRing R]
theorem mode3Prod_inj {M : Matrix n₃ n₃ R} (hM : IsUnit M.det) {A B : TubalArray n₁ n₂ n₃ R} :
    A.mode3Prod M = B.mode3Prod M ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa only [mode3Prod_mode3Prod, Matrix.nonsing_inv_mul M hM, mode3Prod_one] using
    congr_arg (fun X ↦ X.mode3Prod M⁻¹) h

section BinaryStarM
variable [Fintype p]
/-- Tubal `⋆_M`-product `((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod M⁻¹`. -/
def starM (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    TubalArray n₁ n₂ n₃ R := ((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod M⁻¹

theorem starM_def (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    A.starM B M = ((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod M⁻¹ := rfl

@[simp, grind =] theorem zero_starM (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    (0 : TubalArray n₁ p n₃ R).starM B M = 0 := by simp [starM]

@[simp, grind =] theorem starM_zero (A : TubalArray n₁ p n₃ R) (M : Matrix n₃ n₃ R) :
    A.starM (0 : TubalArray p n₂ n₃ R) M = 0 := by simp [starM]
section FixedAB
variable (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R)
/-- Whenever `M ∈ Matrix.orthogonalGroup n₃ R`, `starM` coincides with `starMOrth`. -/
theorem starM_eq_starMOrth {M : Matrix n₃ n₃ R} (hM : M ∈ Matrix.orthogonalGroup n₃ R) :
    A.starM B M = A.starMOrth B M := by
  rw [starM_def, starMOrth_def,
    Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' n₃ R).mp hM)]

/-- Matrix-mimetic tube-sum formula `(A.starM B M).tube i j = ∑ r, tubalMul M (A.tube i r) ...`. -/
theorem tube_starM (M : Matrix n₃ n₃ R) (i : n₁) (j : n₂) :
    (A.starM B M).tube i j = ∑ r : p, tubalMul M (A.tube i r) (B.tube r j) := by
  rw [starM_def, tube_mode3Prod]
  have hface : ((A.mode3Prod M).facewiseProd (B.mode3Prod M)).tube i j =
      ∑ r : p, (M *ᵥ A.tube i r) * (M *ᵥ B.tube r j) := by
    ext k; rw [tube_apply, facewiseProd_apply, Finset.sum_apply]; exact Finset.sum_congr rfl
      fun s _ ↦ by rw [Pi.mul_apply, ← tube_mode3Prod, ← tube_mode3Prod, tube_apply, tube_apply]
  rw [hface, Matrix.mulVec_sum]; rfl

/-- Left scalar compatibility of `starM`. -/
theorem smul_starM (c : R) (M : Matrix n₃ n₃ R) : (c • A).starM B M = c • A.starM B M := by
  rw [starM_def, smul_mode3Prod, smul_facewiseProd, smul_mode3Prod]; rfl

/-- Right scalar compatibility of `starM`. -/
theorem starM_smul (c : R) (M : Matrix n₃ n₃ R) : A.starM (c • B) M = c • A.starM B M := by
  rw [starM_def, smul_mode3Prod, facewiseProd_smul, smul_mode3Prod]; rfl

@[simp, grind =] theorem neg_starM (M : Matrix n₃ n₃ R) : (-A).starM B M = -(A.starM B M) := by
  simpa only [neg_one_smul] using smul_starM A B (-1) M

@[simp, grind =] theorem starM_neg (M : Matrix n₃ n₃ R) : A.starM (-B) M = -(A.starM B M) := by
  simpa only [neg_one_smul] using starM_smul A B (-1) M

/-- Slicewise transposition reverses the order of `starM` factors. -/
theorem transpose_starM (M : Matrix n₃ n₃ R) :
    (A.starM B M).transpose = B.transpose.starM A.transpose M := by
  rw [starM_def, transpose_mode3Prod, transpose_facewiseProd, transpose_mode3Prod,
    transpose_mode3Prod, starM_def]

/-- Under `IsUnit M.det`, mode-3 contraction by `M` intertwines `starM` with `facewiseProd`. -/
theorem mode3Prod_starM {M : Matrix n₃ n₃ R} (hM : IsUnit M.det) :
    (A.starM B M).mode3Prod M = (A.mode3Prod M).facewiseProd (B.mode3Prod M) := by
  rw [starM_def, mode3Prod_mode3Prod, Matrix.mul_nonsing_inv M hM, mode3Prod_one]

/-- Under `IsUnit M.det`, frontal slices of `(A.starM B M).mode3Prod M` multiply slicewise. -/
theorem frontalSlice_mode3Prod_starM {M : Matrix n₃ n₃ R} (hM : IsUnit M.det) (k : n₃) :
    ((A.starM B M).mode3Prod M).frontalSlice k =
      (A.mode3Prod M).frontalSlice k * (B.mode3Prod M).frontalSlice k := by
  rw [mode3Prod_starM A B hM, frontalSlice_facewiseProd]
end FixedAB
/-- Left distributivity of `starM` over tensor addition. -/
theorem add_starM (A₁ A₂ : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R)
    (M : Matrix n₃ n₃ R) : (A₁ + A₂).starM B M = A₁.starM B M + A₂.starM B M := by
  rw [starM_def, add_mode3Prod, add_facewiseProd, add_mode3Prod]; rfl

/-- Right distributivity of `starM` over tensor addition. -/
theorem starM_add (A : TubalArray n₁ p n₃ R) (B₁ B₂ : TubalArray p n₂ n₃ R)
    (M : Matrix n₃ n₃ R) : A.starM (B₁ + B₂) M = A.starM B₁ M + A.starM B₂ M := by
  rw [starM_def, add_mode3Prod, facewiseProd_add, add_mode3Prod]; rfl

/-- Under `IsUnit M.det`, `starM` is associative across compatible dimensions. -/
theorem starM_assoc [Fintype q] (A : TubalArray n₁ p n₃ R) (B : TubalArray p q n₃ R)
    (C : TubalArray q n₂ n₃ R) {M : Matrix n₃ n₃ R} (hM : IsUnit M.det) :
    (A.starM B M).starM C M = A.starM (B.starM C M) M := by
  rw [starM_def, mode3Prod_starM A B hM, starM_def (A := A), mode3Prod_starM B C hM,
    facewiseProd_assoc]
end BinaryStarM

/-- `IsFDiagonal` is closed under `starM`. -/
theorem IsFDiagonal.starM [Fintype m] {D₁ D₂ : TubalArray m m n₃ R}
    (h₁ : D₁.IsFDiagonal) (h₂ : D₂.IsFDiagonal) (M : Matrix n₃ n₃ R) :
    (D₁.starM D₂ M).IsFDiagonal :=
  ((h₁.mode3Prod M).facewiseProd (h₂.mode3Prod M)).mode3Prod M⁻¹

section IdTensor
variable [DecidableEq m]
/-- Square `⋆_M`-identity tensor `idTensor M := fDiagonal fun _ ↦ idTube M`. -/
def idTensor (M : Matrix n₃ n₃ R) : TubalArray m m n₃ R := fDiagonal fun _ ↦ idTube M

theorem idTensor_def (M : Matrix n₃ n₃ R) :
    (idTensor M : TubalArray m m n₃ R) = fDiagonal fun _ ↦ idTube M := rfl

/-- `idTensor M` equals `(fDiagonal 1).mode3Prod M⁻¹`. -/
theorem idTensor_eq_mode3Prod (M : Matrix n₃ n₃ R) :
    (idTensor M : TubalArray m m n₃ R) =
      (fDiagonal fun (_ : m) (_ : n₃) ↦ (1 : R)).mode3Prod M⁻¹ := by rw [fDiagonal_mode3Prod]; rfl

/-- `idTensor M` is `f`-diagonal. -/
theorem isFDiagonal_idTensor (M : Matrix n₃ n₃ R) :
    (idTensor M : TubalArray m m n₃ R).IsFDiagonal := isFDiagonal_fDiagonal _

/-- `idTensor M` is invariant under slicewise transposition. -/
@[simp, grind =] theorem transpose_idTensor (M : Matrix n₃ n₃ R) :
    (idTensor M : TubalArray m m n₃ R).transpose = idTensor M :=
  ext_frontalSlice fun k ↦ by simp [idTensor]

theorem mode3Prod_idTensor {M : Matrix n₃ n₃ R} (hM : IsUnit M.det) :
    (idTensor M : TubalArray m m n₃ R).mode3Prod M = fDiagonal (1 : m → n₃ → R) := by
  rw [idTensor_eq_mode3Prod, mode3Prod_mode3Prod, Matrix.mul_nonsing_inv M hM, mode3Prod_one]; rfl

/-- Under `IsUnit M.det`, every frontal slice of `(idTensor M).mode3Prod M` is `1`. -/
theorem frontalSlice_mode3Prod_idTensor {M : Matrix n₃ n₃ R} (hM : IsUnit M.det) (k : n₃) :
    ((idTensor M : TubalArray m m n₃ R).mode3Prod M).frontalSlice k = 1 := by
  rw [mode3Prod_idTensor hM, frontalSlice_fDiagonal]; exact Matrix.diagonal_one
end IdTensor

section OrthonormalCols
variable [Fintype n₁] [DecidableEq r]
/-- `U` has *`⋆_M`-orthonormal columns* if `U.transpose.starM U M = idTensor M`. -/
def HasStarMOrthonormalCols (U : TubalArray n₁ r n₃ R) (M : Matrix n₃ n₃ R) : Prop :=
  U.transpose.starM U M = idTensor M

theorem hasStarMOrthonormalCols_def (U : TubalArray n₁ r n₃ R) (M : Matrix n₃ n₃ R) :
    U.HasStarMOrthonormalCols M = (U.transpose.starM U M = idTensor M) := rfl

@[simp, grind =] theorem hasStarMOrthonormalCols_iff {U : TubalArray n₁ r n₃ R}
    {M : Matrix n₃ n₃ R} : U.HasStarMOrthonormalCols M ↔ U.transpose.starM U M = idTensor M :=
  Iff.rfl

/-- Under `IsUnit M.det`, `HasStarMOrthonormalCols` iff every transform slice is orthonormal. -/
theorem hasStarMOrthonormalCols_iff_frontalSlice_isOrthonormalCols
    {U : TubalArray n₁ r n₃ R} {M : Matrix n₃ n₃ R} (hM : IsUnit M.det) :
    U.HasStarMOrthonormalCols M ↔ ∀ k, ((U.mode3Prod M).frontalSlice k).IsOrthonormalCols := by
  rw [hasStarMOrthonormalCols_iff, ← mode3Prod_inj hM]
  refine ⟨fun h k ↦ ?_, fun h ↦ ext_frontalSlice fun k ↦ ?_⟩
  · have hk := congr_arg (fun X ↦ X.frontalSlice k) h
    rw [frontalSlice_mode3Prod_starM U.transpose U hM, ← transpose_mode3Prod,
      frontalSlice_transpose, frontalSlice_mode3Prod_idTensor hM] at hk
    exact Matrix.isOrthonormalCols_iff.mpr hk
  · rw [frontalSlice_mode3Prod_starM U.transpose U hM, ← transpose_mode3Prod,
      frontalSlice_transpose, frontalSlice_mode3Prod_idTensor hM]
    exact Matrix.isOrthonormalCols_iff.mp (h k)

/-- Under `IsUnit M.det`, `HasStarMOrthonormalCols` is closed under `starM`. -/
theorem HasStarMOrthonormalCols.starM [Fintype p] [DecidableEq p]
    {U₁ : TubalArray n₁ p n₃ R} {U₂ : TubalArray p r n₃ R} {M : Matrix n₃ n₃ R}
    (hM : IsUnit M.det) (h₁ : U₁.HasStarMOrthonormalCols M) (h₂ : U₂.HasStarMOrthonormalCols M) :
    (U₁.starM U₂ M).HasStarMOrthonormalCols M := by
  rw [hasStarMOrthonormalCols_iff_frontalSlice_isOrthonormalCols hM] at h₁ h₂ ⊢
  intro k; rw [frontalSlice_mode3Prod_starM U₁ U₂ hM]; exact (h₁ k).mul (h₂ k)
end OrthonormalCols

section SquareStarM
variable [Fintype m] [DecidableEq m] {M : Matrix n₃ n₃ R}
/-- Under `IsUnit M.det`, `idTensor M` is the left `⋆_M`-identity. -/
theorem idTensor_starM (hM : IsUnit M.det) (A : TubalArray m n₂ n₃ R) :
    (idTensor M).starM A M = A := by
  rw [starM_def, mode3Prod_idTensor hM, fDiagonal_one_facewiseProd, mode3Prod_mode3Prod,
    Matrix.nonsing_inv_mul M hM, mode3Prod_one]

/-- Under `IsUnit M.det`, `idTensor M` is the right `⋆_M`-identity. -/
theorem starM_idTensor (hM : IsUnit M.det) (A : TubalArray n₁ m n₃ R) :
    A.starM (idTensor M) M = A := by
  rw [starM_def, mode3Prod_idTensor hM, facewiseProd_fDiagonal_one, mode3Prod_mode3Prod,
    Matrix.nonsing_inv_mul M hM, mode3Prod_one]

theorem hasStarMOrthonormalCols_idTensor (hM : IsUnit M.det) :
    (idTensor M : TubalArray m m n₃ R).HasStarMOrthonormalCols M := by
  rw [hasStarMOrthonormalCols_iff, transpose_idTensor, idTensor_starM hM]

/-- `Q` is *`⋆_M`-orthogonal* if `Qᵀ ⋆_M Q = idTensor M` and `Q ⋆_M Qᵀ = idTensor M`. -/
def IsStarMOrthogonal (Q : TubalArray m m n₃ R) (M : Matrix n₃ n₃ R) : Prop :=
  Q.transpose.starM Q M = idTensor M ∧ Q.starM Q.transpose M = idTensor M

theorem isStarMOrthogonal_def (Q : TubalArray m m n₃ R) (M : Matrix n₃ n₃ R) :
    Q.IsStarMOrthogonal M =
      (Q.transpose.starM Q M = idTensor M ∧ Q.starM Q.transpose M = idTensor M) := rfl

@[simp, grind =] theorem isStarMOrthogonal_iff {Q : TubalArray m m n₃ R} :
    Q.IsStarMOrthogonal M ↔
      Q.transpose.starM Q M = idTensor M ∧ Q.starM Q.transpose M = idTensor M := Iff.rfl

theorem IsStarMOrthogonal.hasStarMOrthonormalCols {Q : TubalArray m m n₃ R}
    (hQ : Q.IsStarMOrthogonal M) : Q.HasStarMOrthonormalCols M := hQ.1

/-- `IsStarMOrthogonal` is closed under slicewise transposition. -/
theorem IsStarMOrthogonal.transpose {Q : TubalArray m m n₃ R} (hQ : Q.IsStarMOrthogonal M) :
    Q.transpose.IsStarMOrthogonal M :=
  ⟨by simpa only [transpose_transpose] using hQ.2, by simpa only [transpose_transpose] using hQ.1⟩

/-- Under `IsUnit M.det`, `Q.transpose.starM Q M = idTensor M` iff `Q.IsStarMOrthogonal M`. -/
theorem transpose_starM_self_eq_idTensor_iff {Q : TubalArray m m n₃ R} (hM : IsUnit M.det) :
    Q.transpose.starM Q M = idTensor M ↔ Q.IsStarMOrthogonal M := by
  refine ⟨fun hleft ↦ ⟨hleft, ?_⟩, And.left⟩
  rw [← mode3Prod_inj hM] at hleft ⊢; refine ext_frontalSlice fun k ↦ ?_
  have hk := congr_arg (fun X ↦ X.frontalSlice k) hleft
  rw [frontalSlice_mode3Prod_starM Q.transpose Q hM, ← transpose_mode3Prod,
    frontalSlice_transpose, frontalSlice_mode3Prod_idTensor hM] at hk
  rw [frontalSlice_mode3Prod_starM Q Q.transpose hM, ← transpose_mode3Prod,
    frontalSlice_transpose, frontalSlice_mode3Prod_idTensor hM, mul_eq_one_comm]; exact hk

theorem hasStarMOrthonormalCols_iff_isStarMOrthogonal {Q : TubalArray m m n₃ R}
    (hM : IsUnit M.det) : Q.HasStarMOrthonormalCols M ↔ Q.IsStarMOrthogonal M :=
  transpose_starM_self_eq_idTensor_iff hM

/-- Under `IsUnit M.det`, `Q.IsStarMOrthogonal M` iff every transform slice is orthogonal. -/
theorem isStarMOrthogonal_iff_frontalSlice_mem_orthogonalGroup {Q : TubalArray m m n₃ R}
    (hM : IsUnit M.det) :
    Q.IsStarMOrthogonal M ↔ ∀ k, (Q.mode3Prod M).frontalSlice k ∈ Matrix.orthogonalGroup m R := by
  rw [← hasStarMOrthonormalCols_iff_isStarMOrthogonal hM,
    hasStarMOrthonormalCols_iff_frontalSlice_isOrthonormalCols hM]
  exact forall_congr' fun k ↦
    Matrix.isOrthonormalCols_iff.trans (Matrix.mem_orthogonalGroup_iff' m R).symm

/-- Under `IsUnit M.det`, `idTensor M` is `⋆_M`-orthogonal. -/
theorem isStarMOrthogonal_idTensor (hM : IsUnit M.det) :
    (idTensor M : TubalArray m m n₃ R).IsStarMOrthogonal M :=
  (hasStarMOrthonormalCols_iff_isStarMOrthogonal hM).mp (hasStarMOrthonormalCols_idTensor hM)

/-- Under `IsUnit M.det`, `IsStarMOrthogonal` is closed under `starM`. -/
theorem IsStarMOrthogonal.starM {Q₁ Q₂ : TubalArray m m n₃ R} (hM : IsUnit M.det)
    (h₁ : Q₁.IsStarMOrthogonal M) (h₂ : Q₂.IsStarMOrthogonal M) :
    (Q₁.starM Q₂ M).IsStarMOrthogonal M :=
  (hasStarMOrthonormalCols_iff_isStarMOrthogonal hM).mp
    (h₁.hasStarMOrthonormalCols.starM hM h₂.hasStarMOrthonormalCols)

/-- Transform-domain slicewise `⋆_M`-inverse of `A`. -/
def starMInv (A : TubalArray m m n₃ R) (M : Matrix n₃ n₃ R) : TubalArray m m n₃ R :=
  (ofFrontalSlices fun k ↦ ((A.mode3Prod M).frontalSlice k)⁻¹).mode3Prod M⁻¹

theorem starMInv_def (A : TubalArray m m n₃ R) (M : Matrix n₃ n₃ R) :
    A.starMInv M =
      (ofFrontalSlices fun k ↦ ((A.mode3Prod M).frontalSlice k)⁻¹).mode3Prod M⁻¹ := rfl

/-- `A : TubalArray m m n₃ R` is *`⋆_M`-invertible* if it admits a two-sided `⋆_M`-inverse `B`. -/
def IsStarMInvertible (A : TubalArray m m n₃ R) (M : Matrix n₃ n₃ R) : Prop :=
  ∃ B, A.starM B M = idTensor M ∧ B.starM A M = idTensor M

theorem isStarMInvertible_def (A : TubalArray m m n₃ R) (M : Matrix n₃ n₃ R) :
    A.IsStarMInvertible M = ∃ B, A.starM B M = idTensor M ∧ B.starM A M = idTensor M := rfl

@[simp, grind =] theorem isStarMInvertible_iff {A : TubalArray m m n₃ R} :
    A.IsStarMInvertible M ↔ ∃ B, A.starM B M = idTensor M ∧ B.starM A M = idTensor M := Iff.rfl

theorem frontalSlice_mode3Prod_starMInv (A : TubalArray m m n₃ R) (hM : IsUnit M.det) (k : n₃) :
    ((A.starMInv M).mode3Prod M).frontalSlice k = ((A.mode3Prod M).frontalSlice k)⁻¹ := by
  rw [starMInv_def, mode3Prod_mode3Prod, Matrix.mul_nonsing_inv M hM, mode3Prod_one,
    frontalSlice_ofFrontalSlices]

/-- Under `IsUnit M.det`, any right `⋆_M`-inverse of `A` equals `A.starMInv M`. -/
theorem eq_starMInv_of_starM_eq_idTensor {A B : TubalArray m m n₃ R} (hM : IsUnit M.det)
    (hAB : A.starM B M = idTensor M) : B = A.starMInv M := by
  rw [← mode3Prod_inj hM] at hAB ⊢; refine ext_frontalSlice fun k ↦ ?_
  have hk := congr_arg (fun X ↦ X.frontalSlice k) hAB
  rw [frontalSlice_mode3Prod_starM A B hM, frontalSlice_mode3Prod_idTensor hM] at hk
  rw [frontalSlice_mode3Prod_starMInv A hM]; exact (Matrix.inv_eq_right_inv hk).symm

/-- Uniqueness of `⋆_M`-inverses under `IsUnit M.det`. -/
theorem starM_inv_unique {A B₁ B₂ : TubalArray m m n₃ R} (hM : IsUnit M.det)
    (h₁ : A.starM B₁ M = idTensor M) (h₂ : A.starM B₂ M = idTensor M) : B₁ = B₂ :=
  (eq_starMInv_of_starM_eq_idTensor hM h₁).trans (eq_starMInv_of_starM_eq_idTensor hM h₂).symm

/-- Under `IsUnit M.det`, `A.IsStarMInvertible M` iff every transform slice has unit determinant. -/
theorem isStarMInvertible_iff_isUnit_det {A : TubalArray m m n₃ R} (hM : IsUnit M.det) :
    A.IsStarMInvertible M ↔ ∀ k, IsUnit (((A.mode3Prod M).frontalSlice k).det) := by
  refine ⟨fun ⟨B, hAB, _⟩ k ↦ ?_, fun hk ↦ ⟨A.starMInv M, ?_, ?_⟩⟩
  · have hslice := congr_arg (fun X ↦ (X.mode3Prod M).frontalSlice k) hAB
    rw [frontalSlice_mode3Prod_starM A B hM, frontalSlice_mode3Prod_idTensor hM] at hslice
    exact Matrix.isUnit_det_of_right_inverse hslice
  · rw [← mode3Prod_inj hM]; refine ext_frontalSlice fun k ↦ ?_
    rw [frontalSlice_mode3Prod_starM A (A.starMInv M) hM, frontalSlice_mode3Prod_starMInv A hM,
      frontalSlice_mode3Prod_idTensor hM, Matrix.mul_nonsing_inv _ (hk k)]
  · rw [← mode3Prod_inj hM]; refine ext_frontalSlice fun k ↦ ?_
    rw [frontalSlice_mode3Prod_starM (A.starMInv M) A hM, frontalSlice_mode3Prod_starMInv A hM,
      frontalSlice_mode3Prod_idTensor hM, Matrix.nonsing_inv_mul _ (hk k)]

/-- Under `IsUnit M.det` and `A.IsStarMInvertible M`, `A.starMInv M` is a right `⋆_M`-inverse. -/
theorem IsStarMInvertible.starM_starMInv {A : TubalArray m m n₃ R} (hM : IsUnit M.det)
    (hA : A.IsStarMInvertible M) : A.starM (A.starMInv M) M = idTensor M := by
  rcases hA with ⟨B, hAB, _⟩; rwa [← eq_starMInv_of_starM_eq_idTensor hM hAB]

/-- Under `IsUnit M.det` and `A.IsStarMInvertible M`, `A.starMInv M` is a left `⋆_M`-inverse. -/
theorem IsStarMInvertible.starMInv_starM {A : TubalArray m m n₃ R} (hM : IsUnit M.det)
    (hA : A.IsStarMInvertible M) : (A.starMInv M).starM A M = idTensor M := by
  rcases hA with ⟨B, hAB, hBA⟩; rwa [← eq_starMInv_of_starM_eq_idTensor hM hAB]

theorem IsStarMOrthogonal.isStarMInvertible {Q : TubalArray m m n₃ R}
    (hQ : Q.IsStarMOrthogonal M) : Q.IsStarMInvertible M := ⟨Q.transpose, hQ.2, hQ.1⟩

theorem IsStarMOrthogonal.starMInv_eq_transpose {Q : TubalArray m m n₃ R} (hM : IsUnit M.det)
    (hQ : Q.IsStarMOrthogonal M) : Q.starMInv M = Q.transpose :=
  (eq_starMInv_of_starM_eq_idTensor hM hQ.2).symm
end SquareStarM
end StarM

/-! ### 4. Frobenius Submultiplicativity, Isometries, & Transformation Invariances -/

section RealFrobenius
open scoped Matrix.Norms.Frobenius
variable {n₁ p r m n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype r] [Fintype m]
  [Fintype n₂] [Fintype n₃] [DecidableEq n₃] {M : Matrix n₃ n₃ ℝ}
private lemma orthogonalGroup_isOrthonormalCols (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    M.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)

private lemma orthogonalGroup_transpose_isOrthonormalCols (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    Mᵀ.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr
    (by simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff n₃ ℝ).mp hM)

private lemma orthogonalGroup_isUnit_det (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) : IsUnit M.det :=
  Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)

/-- Real Frobenius submultiplicativity of `starMOrth` for `M ∈ Matrix.orthogonalGroup n₃ ℝ`. -/
theorem norm_starMOrth_le (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) : ‖A.starMOrth B M‖ ≤ ‖A‖ * ‖B‖ := by
  rw [starMOrth_def,
    norm_mode3Prod_of_isOrthonormalCols (orthogonalGroup_transpose_isOrthonormalCols hM)]
  refine (norm_facewiseProd_le (A.mode3Prod M) (B.mode3Prod M)).trans ?_
  rw [norm_mode3Prod_of_isOrthonormalCols (orthogonalGroup_isOrthonormalCols hM) A,
    norm_mode3Prod_of_isOrthonormalCols (orthogonalGroup_isOrthonormalCols hM) B]

/-- Real Frobenius submultiplicativity of `starM` for `M ∈ Matrix.orthogonalGroup n₃ ℝ`. -/
theorem norm_starM_le (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) : ‖A.starM B M‖ ≤ ‖A‖ * ‖B‖ :=
  starM_eq_starMOrth A B hM ▸ norm_starMOrth_le A B hM

/-- Left multiplication by `U` with `⋆_M`-orthonormal columns preserves the Frobenius inner
product over `ℝ` whenever `M ∈ Matrix.orthogonalGroup n₃ ℝ`. -/
theorem inner_starM_of_hasStarMOrthonormalCols [DecidableEq r] {U : TubalArray n₁ r n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hU : U.HasStarMOrthonormalCols M)
    (A₁ A₂ : TubalArray r n₂ n₃ ℝ) : ⟪U.starM A₁ M, U.starM A₂ M⟫_ℝ = ⟪A₁, A₂⟫_ℝ := by
  have hMdet := orthogonalGroup_isUnit_det hM; have hMcols := orthogonalGroup_isOrthonormalCols hM
  have hUslice := (hasStarMOrthonormalCols_iff_frontalSlice_isOrthonormalCols hMdet).mp hU
  rw [← inner_mode3Prod_of_isOrthonormalCols hMcols (U.starM A₁ M) (U.starM A₂ M),
    mode3Prod_starM U A₁ hMdet, mode3Prod_starM U A₂ hMdet,
    ← inner_mode3Prod_of_isOrthonormalCols hMcols A₁ A₂,
    inner_eq_sum_frontalSlice, inner_eq_sum_frontalSlice]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frontalSlice_facewiseProd, frontalSlice_facewiseProd,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((U.mode3Prod M).frontalSlice k)ᵀ,
    Matrix.isOrthonormalCols_iff.mp (hUslice k), Matrix.one_mul]

/-- Left multiplication by `U` with `⋆_M`-orthonormal columns preserves the Frobenius norm. -/
theorem norm_starM_of_hasStarMOrthonormalCols [DecidableEq r] {U : TubalArray n₁ r n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hU : U.HasStarMOrthonormalCols M)
    (A : TubalArray r n₂ n₃ ℝ) : ‖U.starM A M‖ = ‖A‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_starM_of_hasStarMOrthonormalCols hM hU]

/-- Left `⋆_M`-orthogonal Frobenius isometry over `ℝ`: `‖Q.starM A M‖ = ‖A‖`. -/
theorem IsStarMOrthogonal.norm_starM_left [DecidableEq m] {Q : TubalArray m m n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hQ : Q.IsStarMOrthogonal M)
    (A : TubalArray m n₂ n₃ ℝ) : ‖Q.starM A M‖ = ‖A‖ :=
  norm_starM_of_hasStarMOrthonormalCols hM hQ.hasStarMOrthonormalCols A

/-- Right `⋆_M`-orthogonal Frobenius isometry over `ℝ`: `‖B.starM Q M‖ = ‖B‖`. -/
theorem IsStarMOrthogonal.norm_starM_right [DecidableEq m] {Q : TubalArray m m n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hQ : Q.IsStarMOrthogonal M)
    (B : TubalArray n₁ m n₃ ℝ) : ‖B.starM Q M‖ = ‖B‖ := by
  rw [← norm_transpose (B.starM Q M), transpose_starM, hQ.transpose.norm_starM_left hM,
    norm_transpose]
end RealFrobenius

private lemma mode3Prod_neg_matrix {n₁ n₂ n₃ p R : Type*} [Fintype n₃] [Ring R]
    (A : TubalArray n₁ n₂ n₃ R) (M : Matrix p n₃ R) : A.mode3Prod (-M) = -A.mode3Prod M := by
  simpa only [neg_one_smul] using mode3Prod_smul A (-1) M

private lemma neg_facewiseProd_neg {n₁ p n₂ n₃ R : Type*} [Fintype p] [CommRing R]
    (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) :
    (-A).facewiseProd (-B) = A.facewiseProd B := by
  rw [← neg_one_smul R A, ← neg_one_smul R B, smul_facewiseProd, facewiseProd_smul, smul_smul]
  norm_num

/-- Negating `M` negates `starMOrth`: `A.starMOrth B (-M) = -(A.starMOrth B M)`. -/
theorem starMOrth_neg_matrix {n₁ p n₂ n₃ R : Type*} [Fintype p] [Fintype n₃] [CommRing R]
    (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    A.starMOrth B (-M) = -(A.starMOrth B M) := by
  rw [starMOrth_def, Matrix.transpose_neg, mode3Prod_neg_matrix A M, mode3Prod_neg_matrix B M,
    neg_facewiseProd_neg, mode3Prod_neg_matrix, ← starMOrth_def]

section Invariances
variable {n₁ p m n₂ n₃ R : Type*} [Fintype n₃] [DecidableEq n₃] [CommRing R]
private lemma matrix_inv_neg (M : Matrix n₃ n₃ R) : (-M)⁻¹ = -M⁻¹ := by
  by_cases hM : IsUnit M.det
  · exact Matrix.inv_eq_right_inv (by rw [neg_mul_neg, Matrix.mul_nonsing_inv M hM])
  · have hneg : ¬ IsUnit (-M).det := fun h ↦ hM (isUnit_of_mul_isUnit_right (Matrix.det_neg M ▸ h))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hneg, Matrix.nonsing_inv_apply_not_isUnit _ hM,
      neg_zero]

/-- Negating `M` negates `tubalMul`: `tubalMul (-M) a b = -tubalMul M a b`. -/
theorem tubalMul_neg_matrix (M : Matrix n₃ n₃ R) (a b : n₃ → R) :
    tubalMul (-M) a b = -tubalMul M a b := by
  rw [tubalMul_def, matrix_inv_neg, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec,
    neg_mul_neg, ← tubalMul_def]

/-- Negating `M` negates `starM`: `A.starM B (-M) = -(A.starM B M)`. -/
theorem starM_neg_matrix [Fintype p] (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R)
    (M : Matrix n₃ n₃ R) : A.starM B (-M) = -(A.starM B M) := by
  rw [starM_def, matrix_inv_neg, mode3Prod_neg_matrix A M, mode3Prod_neg_matrix B M,
    neg_facewiseProd_neg, mode3Prod_neg_matrix, ← starM_def]

/-- Left-associated `(q + 1)`-factor tubal `⋆_M`-product `F 0 ⋆_M F 1 ⋆_M ⋯ ⋆_M F q`. -/
def starMChain [Fintype m] (M : Matrix n₃ n₃ R) :
    ∀ {q : ℕ}, (Fin (q + 1) → TubalArray m m n₃ R) → TubalArray m m n₃ R
  | 0, F => F 0
  | _ + 1, F => (starMChain M fun i ↦ F i.castSucc).starM (F (.last _)) M

@[simp, grind =] theorem starMChain_zero [Fintype m] (M : Matrix n₃ n₃ R)
    (F : Fin 1 → TubalArray m m n₃ R) : starMChain M F = F 0 := rfl

@[simp, grind =] theorem starMChain_succ [Fintype m] (M : Matrix n₃ n₃ R) {q : ℕ}
    (F : Fin (q + 2) → TubalArray m m n₃ R) :
    starMChain M F = (starMChain M fun i ↦ F i.castSucc).starM (F (.last (q + 1))) M := rfl

/-- Sign law `starMChain (-M) F = (-1 : R) ^ q • starMChain M F` for a `(q + 1)`-factor chain. -/
theorem starMChain_neg_matrix [Fintype m] (M : Matrix n₃ n₃ R) :
    ∀ {q : ℕ} (F : Fin (q + 1) → TubalArray m m n₃ R),
      starMChain (-M) F = (-1 : R) ^ q • starMChain M F
  | 0, F => by simp [starMChain]
  | q + 1, F => by
      rw [starMChain_succ, starMChain_neg_matrix M (fun i ↦ F i.castSucc), smul_starM,
        starM_neg_matrix, smul_neg, ← neg_smul, pow_succ, mul_neg_one, starMChain_succ]

/-- A diagonal sign matrix `D = Matrix.diagonal s` (`s k ∈ {1, -1}`) is involutive: `D * D = 1`. -/
theorem diagonal_mul_self_of_sign {s : n₃ → R} (hs : ∀ k, s k = 1 ∨ s k = -1) :
    Matrix.diagonal s * Matrix.diagonal s = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext k; rcases hs k with h | h <;> simp [h]

/-- A diagonal sign matrix `D = Matrix.diagonal s` (`s k ∈ {1, -1}`) satisfies `D⁻¹ = D`. -/
theorem inv_diagonal_of_sign {s : n₃ → R} (hs : ∀ k, s k = 1 ∨ s k = -1) :
    (Matrix.diagonal s)⁻¹ = Matrix.diagonal s :=
  Matrix.inv_eq_left_inv (diagonal_mul_self_of_sign hs)

/-- Bundled involution, inverse, transpose, and orthogonality properties of `Matrix.diagonal s`. -/
theorem diagonal_sign_props {s : n₃ → R} (hs : ∀ k, s k = 1 ∨ s k = -1) :
    Matrix.diagonal s * Matrix.diagonal s = 1 ∧ (Matrix.diagonal s)⁻¹ = Matrix.diagonal s ∧
      (Matrix.diagonal s)ᵀ = Matrix.diagonal s ∧ Matrix.diagonal s ∈ Matrix.orthogonalGroup n₃ R :=
  ⟨diagonal_mul_self_of_sign hs, inv_diagonal_of_sign hs, Matrix.diagonal_transpose s,
    (Matrix.mem_orthogonalGroup_iff n₃ R).mpr
      (by rw [Matrix.diagonal_transpose]; exact diagonal_mul_self_of_sign hs)⟩

private lemma frontalSlice_mode3Prod_diagonal (X : TubalArray n₁ n₂ n₃ R) (s : n₃ → R) (k : n₃) :
    (X.mode3Prod (Matrix.diagonal s)).frontalSlice k = s k • X.frontalSlice k := by
  ext i j; simp [Matrix.diagonal_apply]

/-- Mode-3 contraction by `Matrix.diagonal s * M` scales `(X.mode3Prod M).frontalSlice k`. -/
theorem frontalSlice_mode3Prod_diagonal_mul (X : TubalArray n₁ n₂ n₃ R) (s : n₃ → R)
    (M : Matrix n₃ n₃ R) (k : n₃) :
    (X.mode3Prod (Matrix.diagonal s * M)).frontalSlice k =
      s k • (X.mode3Prod M).frontalSlice k := by
  rw [← mode3Prod_mode3Prod, frontalSlice_mode3Prod_diagonal]

/-- For diagonal sign `D = Matrix.diagonal s`, `A.starM B D = (A.facewiseProd B).mode3Prod D`. -/
theorem starM_diagonal_of_sign [Fintype p] (A : TubalArray n₁ p n₃ R)
    (B : TubalArray p n₂ n₃ R) {s : n₃ → R} (hs : ∀ k, s k = 1 ∨ s k = -1) :
    A.starM B (Matrix.diagonal s) = (A.facewiseProd B).mode3Prod (Matrix.diagonal s) := by
  rw [starM_def, inv_diagonal_of_sign hs]; congr 1; refine ext_frontalSlice fun k ↦ ?_
  rw [frontalSlice_facewiseProd, frontalSlice_mode3Prod_diagonal, frontalSlice_mode3Prod_diagonal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← frontalSlice_facewiseProd]
  rcases hs k with hk | hk <;> simp [hk]

/-- Left permutation invariance of `tubalMul`: `tubalMul (P * M) a b = tubalMul M a b`. -/
theorem tubalMul_mul_of_isPermMatrix (M : Matrix n₃ n₃ R) {P : Matrix n₃ n₃ R}
    (hP : P.IsPermMatrix) (a b : n₃ → R) : tubalMul (P * M) a b = tubalMul M a b := by
  rcases hP with ⟨σ, rfl⟩; rw [tubalMul_def, Matrix.mul_inv_rev, Matrix.permMatrix_inv_eq]
  simp only [← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  rw [tubalMul_def]; congr 1; ext k; simp

/-- Left permutation invariance `tubalAlgMatrix (P * M) a = tubalAlgMatrix M a`. -/
theorem tubalAlgMatrix_mul_of_isPermMatrix (M : Matrix n₃ n₃ R) {P : Matrix n₃ n₃ R}
    (hP : P.IsPermMatrix) (a : n₃ → R) : tubalAlgMatrix (P * M) a = tubalAlgMatrix M a := by
  rcases hP with ⟨σ, rfl⟩
  rw [tubalAlgMatrix_def, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  calc M⁻¹ * (σ.permMatrix R)⁻¹ * Matrix.diagonal ((M *ᵥ a) ∘ σ) * (σ.permMatrix R * M)
      = M⁻¹ * ((σ.permMatrix R)⁻¹ * Matrix.diagonal ((M *ᵥ a) ∘ σ) * σ.permMatrix R) * M := by
          simp only [Matrix.mul_assoc]
    _ = tubalAlgMatrix M a := by
          rw [Matrix.permMatrix_inv_mul_diagonal_mul_permMatrix, tubalAlgMatrix_def]

/-- Left permutation invariance of `starM`: `A.starM B (P * M) = A.starM B M`. -/
theorem starM_mul_of_isPermMatrix [Fintype p] (M : Matrix n₃ n₃ R) {P : Matrix n₃ n₃ R}
    (hP : P.IsPermMatrix) (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) :
    A.starM B (P * M) = A.starM B M :=
  ext_tube fun i j ↦ by simp_rw [tube_starM, tubalMul_mul_of_isPermMatrix M hP]

/-- Over an integral domain, `tubalMul (P * M) = tubalMul M` iff `P.IsPermMatrix`. -/
theorem forall_tubalMul_mul_eq_iff_isPermMatrix [IsDomain R] {M P : Matrix n₃ n₃ R}
    (hM : IsUnit M.det) (hP : IsUnit P.det) :
    (∀ a b : n₃ → R, tubalMul (P * M) a b = tubalMul M a b) ↔ P.IsPermMatrix := by
  refine ⟨fun h ↦ (Matrix.isPermMatrix_iff_mulVec_mul hP).mp fun u v ↦ ?_,
    fun hP' a b ↦ tubalMul_mul_of_isPermMatrix M hP' a b⟩
  have hab := h (M⁻¹ *ᵥ u) (M⁻¹ *ᵥ v)
  have hMuv : ∀ w : n₃ → R, M *ᵥ (M⁻¹ *ᵥ w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  rw [tubalMul_def, tubalMul_def, Matrix.mul_inv_rev] at hab
  simp only [← Matrix.mulVec_mulVec, hMuv] at hab
  have hab' := congr_arg (fun w ↦ P *ᵥ (M *ᵥ w)) hab
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.one_mul,
    Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec] at hab'
  exact hab'.symm

/-- Over an integral domain, `tubalAlgMatrix (P * M) = tubalAlgMatrix M` iff `P.IsPermMatrix`. -/
theorem forall_tubalAlgMatrix_mul_eq_iff_isPermMatrix [IsDomain R] {M P : Matrix n₃ n₃ R}
    (hM : IsUnit M.det) (hP : IsUnit P.det) :
    (∀ a : n₃ → R, tubalAlgMatrix (P * M) a = tubalAlgMatrix M a) ↔ P.IsPermMatrix :=
  ⟨fun h ↦ (forall_tubalMul_mul_eq_iff_isPermMatrix hM hP).mp fun a b ↦ by
    rw [tubalMul_eq_mulVec, tubalMul_eq_mulVec, h a],
    fun hP' a ↦ tubalAlgMatrix_mul_of_isPermMatrix M hP' a⟩

/-- Over an integral domain (`Nonempty n₁, p, n₂`), `starM (P * M) = starM M` ↔ `P.IsPermMatrix`. -/
theorem forall_starM_mul_eq_iff_isPermMatrix [Fintype p] [Nonempty n₁] [Nonempty p] [Nonempty n₂]
    [IsDomain R] {M P : Matrix n₃ n₃ R} (hM : IsUnit M.det) (hP : IsUnit P.det) :
    (∀ (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R),
      A.starM B (P * M) = A.starM B M) ↔ P.IsPermMatrix := by
  refine ⟨fun h ↦ (forall_tubalMul_mul_eq_iff_isPermMatrix hM hP).mp fun a b ↦ ?_,
    fun hP' A B ↦ starM_mul_of_isPermMatrix M hP' A B⟩
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n₁›; obtain ⟨r₀⟩ := ‹Nonempty p›; obtain ⟨j₀⟩ := ‹Nonempty n₂›
  let A : TubalArray n₁ p n₃ R := of fun _ r k ↦ if r = r₀ then a k else 0
  let B : TubalArray p n₂ n₃ R := of fun r _ k ↦ if r = r₀ then b k else 0
  have heval : ∀ N : Matrix n₃ n₃ R, (A.starM B N).tube i₀ j₀ = tubalMul N a b := fun N ↦ by
    rw [tube_starM, Finset.sum_eq_single r₀]
    · rw [show A.tube i₀ r₀ = a by ext k; simp [A], show B.tube r₀ j₀ = b by ext k; simp [B]]
    · intro r _ hr; rw [show A.tube i₀ r = 0 by ext k; simp [A, hr], zero_tubalMul]
    · intro hr₀; exact False.elim (hr₀ (Finset.mem_univ r₀))
  have htube := congr_arg (fun X ↦ X.tube i₀ j₀) (h A B); rwa [heval, heval] at htube
end Invariances

/-! ### 5. Concrete `Fin 2` and `Fin 3 × Fin 2` Witnesses over `ℝ` -/

section Witnesses
private lemma isUnit_det_givensFinTwo : IsUnit Matrix.givensFinTwo.det :=
  Matrix.isUnit_det_of_left_inverse
    ((Matrix.mem_orthogonalGroup_iff' _ _).mp Matrix.givensFinTwo_mem_orthogonalGroup)

private lemma isUnit_det_one_fin_two : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp

private lemma not_isStarMOrthogonal_two :
    ¬ (fDiagonal fun _ _ ↦ (2 : ℝ) : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ).IsStarMOrthogonal 1 :=
  fun h ↦ by
    have hslice := (isStarMOrthogonal_iff_frontalSlice_mem_orthogonalGroup
      isUnit_det_one_fin_two).mp h 0
    rw [mode3Prod_one, Matrix.mem_orthogonalGroup_iff'] at hslice
    have h00 := congr_fun (congr_fun hslice 0) 0; simp at h00; norm_num at h00

/-- Non-`f`-diagonal `2 × 2 × 2` real tensor `⋆_G`-orthogonal under `G = Matrix.givensFinTwo`. -/
def starMOrthogonalWitnessFinTwo : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ :=
  (ofFrontalSlices fun _ ↦ Matrix.givensFinTwo).mode3Prod Matrix.givensFinTwoᵀ

/-- Active witness: non-`f`-diagonal `⋆_G`-orthogonal tensor preserving Frobenius norm. -/
theorem exists_isStarMOrthogonal_not_isFDiagonal_fin_two :
    ∃ Q : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ,
      Q.IsStarMOrthogonal Matrix.givensFinTwo ∧ ¬ Q.IsFDiagonal ∧
        ‖Q.starM fDiagWitnessFinTwo Matrix.givensFinTwo‖ = ‖fDiagWitnessFinTwo‖ := by
  have hG := Matrix.givensFinTwo_mem_orthogonalGroup
  have hmode : starMOrthogonalWitnessFinTwo.mode3Prod Matrix.givensFinTwo =
      ofFrontalSlices fun _ ↦ Matrix.givensFinTwo := by
    rw [starMOrthogonalWitnessFinTwo, mode3Prod_mode3Prod,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hG, mode3Prod_one]
  have hQ : starMOrthogonalWitnessFinTwo.IsStarMOrthogonal Matrix.givensFinTwo := by
    rw [isStarMOrthogonal_iff_frontalSlice_mem_orthogonalGroup isUnit_det_givensFinTwo, hmode]
    intro k; simp [hG]
  refine ⟨starMOrthogonalWitnessFinTwo, hQ, fun hdiag ↦ ?_,
    hQ.norm_starM_left hG fDiagWitnessFinTwo⟩
  have hdiag' := hdiag.mode3Prod Matrix.givensFinTwo; rw [hmode] at hdiag'
  exact Matrix.givensFinTwo_offDiag_ne_zero (hdiag'.apply_eq_zero (by decide : (0 : Fin 2) ≠ 1) 0)

/-- Non-tautology witness: a nonzero `2 × 2 × 2` real tensor that is not `⋆_1`-orthogonal. -/
theorem exists_not_isStarMOrthogonal_fin_two :
    ∃ A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ, A ≠ 0 ∧ ¬ A.IsStarMOrthogonal 1 := by
  refine ⟨fDiagonal fun _ _ ↦ 2, fun h0 ↦ ?_, not_isStarMOrthogonal_two⟩
  have h00 := congr_fun (congr_fun (congr_fun h0 0) 0) 0; simp at h00

/-- Positive witness on `TubalArray (Fin 3) (Fin 2) (Fin 2) ℝ` with `⋆_G`-orthonormal columns. -/
theorem exists_hasStarMOrthonormalCols_fin_three_two :
    ∃ U : TubalArray (Fin 3) (Fin 2) (Fin 2) ℝ,
      U.HasStarMOrthonormalCols Matrix.givensFinTwo ∧
        ‖U.starM fDiagWitnessFinTwo Matrix.givensFinTwo‖ = ‖fDiagWitnessFinTwo‖ := by
  have hG := Matrix.givensFinTwo_mem_orthogonalGroup
  let S : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let U : TubalArray (Fin 3) (Fin 2) (Fin 2) ℝ :=
    (ofFrontalSlices fun _ ↦ S).mode3Prod Matrix.givensFinTwoᵀ
  have hmode : U.mode3Prod Matrix.givensFinTwo = ofFrontalSlices fun _ ↦ S := by
    rw [mode3Prod_mode3Prod, (Matrix.mem_orthogonalGroup_iff _ _).mp hG, mode3Prod_one]
  have hU : U.HasStarMOrthonormalCols Matrix.givensFinTwo := by
    rw [hasStarMOrthonormalCols_iff_frontalSlice_isOrthonormalCols isUnit_det_givensFinTwo, hmode]
    intro k; rw [frontalSlice_ofFrontalSlices, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨U, hU, norm_starM_of_hasStarMOrthonormalCols hG hU fDiagWitnessFinTwo⟩

/-- Negative witness on `TubalArray (Fin 3) (Fin 2) (Fin 2) ℝ` without `⋆_G`-orthonormal cols. -/
theorem exists_not_hasStarMOrthonormalCols_fin_three_two :
    ∃ U : TubalArray (Fin 3) (Fin 2) (Fin 2) ℝ,
      ¬ U.HasStarMOrthonormalCols Matrix.givensFinTwo := by
  refine ⟨0, fun h ↦ ?_⟩
  have h0 :=
    (hasStarMOrthonormalCols_iff_frontalSlice_isOrthonormalCols isUnit_det_givensFinTwo).mp h 0
  simp only [zero_mode3Prod, frontalSlice_zero] at h0; exact Matrix.not_isOrthonormalCols_zero h0

/-- Active witness on `TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ` invertible yet not orthogonal. -/
theorem exists_isStarMInvertible_not_isStarMOrthogonal_fin_two :
    ∃ A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ,
      A.IsStarMInvertible 1 ∧ ¬ A.IsStarMOrthogonal 1 :=
  ⟨fDiagonal fun _ _ ↦ 2, (isStarMInvertible_iff_isUnit_det isUnit_det_one_fin_two).mpr fun k ↦ by
    rw [mode3Prod_one]; simp [Matrix.det_diagonal], not_isStarMOrthogonal_two⟩

/-- Non-tautology witness: a nonzero `2 × 2 × 2` real tensor that is not `⋆_1`-invertible. -/
theorem exists_ne_zero_not_isStarMInvertible_fin_two :
    ∃ A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ, A ≠ 0 ∧ ¬ A.IsStarMInvertible 1 := by
  let A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ := fDiagonal fun i _ ↦ if i = 0 then 1 else 0
  refine ⟨A, fun h0 ↦ ?_, fun h ↦ ?_⟩
  · have h00 : A 0 0 0 = 0 := congr_fun (congr_fun (congr_fun h0 0) 0) 0; simp [A] at h00
  · have hdet := (isStarMInvertible_iff_isUnit_det isUnit_det_one_fin_two).mp h 0
    rw [mode3Prod_one, frontalSlice_fDiagonal, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
    simp at hdet

/-- Sharpness witness: orthogonal `givensFinTwo` breaks `starM` invariance on `Fin 2`. -/
theorem exists_starM_givensFinTwo_ne_starM_one :
    ∃ A B : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ,
      A.starM B Matrix.givensFinTwo ≠ A.starM B 1 := by
  by_contra! hall
  exact Matrix.not_isPermMatrix_givensFinTwo ((forall_starM_mul_eq_iff_isPermMatrix
    (n₁ := Fin 2) (p := Fin 2) (n₂ := Fin 2) isUnit_det_one_fin_two isUnit_det_givensFinTwo).mp
    (by simpa only [Matrix.mul_one] using hall))
end Witnesses

end TubalAlgebra
end TubalTensor.TubalArray
