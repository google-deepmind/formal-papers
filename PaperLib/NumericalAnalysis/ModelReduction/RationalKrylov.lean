module

public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Petrov–Galerkin Rational Krylov Interpolation, Extended Krylov, and Pencil Deflation

Reusable algebraic foundations for Petrov–Galerkin model order reduction of descriptor matrix
pencils `(E, A)` over commutative rings and involutive rings:

1. **General Petrov–Galerkin descriptor resolvent tangential interpolation**:
   For `E_hat := Wᵀ * E * V`, `A_hat := Wᵀ * A * V`, `B_hat := Wᵀ * B`, and `C_hat := C * V`,
   whenever `(s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin` (and the full and projected
   pencils are units), the resolvent vector and transfer function satisfy exact tangential
   interpolation (`Matrix.petrovGalerkin_resolvent_tangential_interp`,
   `Matrix.petrovGalerkin_resolvent_block_interp`,
   `Matrix.petrovGalerkin_pencilTransfer_tangential_interp`), together with dual left-tangential
   interpolation (`Matrix.petrovGalerkin_dual_resolvent_tangential_interp`), bitangential Hermite
   resolvent-product matching, and Hermitian `conjTranspose` variants.
2. **Block positive and extended Krylov subspaces and exact moment matching**:
   Defines `Matrix.blockPosKrylovSubspace M B k` and `Matrix.blockExtKrylovSubspace E A B k`,
   establishes their complete lattice and recurrence API, and proves exact moment matching at
   `s = ∞` (`Matrix.petrovGalerkin_moment_match_infty`), at `s = 0`
   (`Matrix.petrovGalerkin_moment_match_zero`), combined extended Krylov moment matching
   (`Matrix.petrovGalerkin_extKrylov_moment_match`), and the dual `(Eᵀ, Aᵀ, Cᵀ)` moment matching
   theorem.
3. **Oblique and orthogonal pencil deflation operators**:
   Defines `Matrix.pencilDeflateRight E V W B := B - E * V * (Wᵀ * E * V)⁻¹ * (Wᵀ * B)` and
   `Matrix.pencilDeflateLeft E V W C := C - (C * V) * (Wᵀ * E * V)⁻¹ * (Wᵀ * E)`, proves transpose
   duality, oblique orthogonality, idempotence, orthonormal-column range recovery
   (`Matrix.eq_mul_transpose_mul_of_isOrthonormalCols_of_range_le`), and reduction to orthogonal
   complement projectors `(1 - W * Wᵀ) * B` and `C * (1 - V * Vᵀ)` when `W` or `V` has orthonormal
   columns and `range (E * V) ≤ range W` or `range (Eᵀ * W) ≤ range V`.
4. **Concrete `Fin 2` witnesses**:
   Positive witness on `Fin 2` (reduced order `Fin 1`) verifying tangential interpolation,
   extended Krylov moment matching, and nontrivial orthogonal deflation, paired with a negative
   sharpness witness where the resolvent vector lies outside `range V` and tangential interpolation
   fails.

## Main declarations

* `Matrix.petrovGalerkin_resolvent_tangential_interp`,
  `Matrix.petrovGalerkin_resolvent_block_interp`,
  `Matrix.petrovGalerkin_pencilTransfer_tangential_interp`,
  `Matrix.petrovGalerkin_pencilTransfer_block_interp`,
  `Matrix.petrovGalerkin_dual_resolvent_tangential_interp`,
  `Matrix.petrovGalerkin_pencilTransfer_left_tangential_interp`,
  `Matrix.petrovGalerkin_pencilTransfer_hermite_tangential_interp`,
  `Matrix.petrovGalerkin_resolvent_tangential_interp_conjTranspose`,
  `Matrix.petrovGalerkin_pencilTransfer_tangential_interp_conjTranspose`,
  `Matrix.petrovGalerkin_dual_resolvent_tangential_interp_conjTranspose`.
* `Matrix.blockPosKrylovSubspace`, `Matrix.blockExtKrylovSubspace`,
  `Matrix.petrovGalerkin_moment_match_infty`, `Matrix.petrovGalerkin_moment_match_zero`,
  `Matrix.petrovGalerkin_extKrylov_moment_match`,
  `Matrix.petrovGalerkin_dual_extKrylov_moment_match`,
  `Matrix.petrovGalerkin_markov_match_infty`, `Matrix.petrovGalerkin_markov_match_zero`.
* `Matrix.pencilDeflateRight`, `Matrix.pencilDeflateLeft`,
  `Matrix.transpose_pencilDeflateRight`, `Matrix.transpose_pencilDeflateLeft`,
  `Matrix.transpose_mul_pencilDeflateRight_eq_zero`, `Matrix.pencilDeflateLeft_mul_eq_zero`,
  `Matrix.pencilDeflateRight_idem`, `Matrix.pencilDeflateLeft_idem`,
  `Matrix.exists_eq_mul_of_range_le`,
  `Matrix.eq_mul_transpose_mul_of_isOrthonormalCols_of_range_le`,
  `Matrix.eq_mul_conjTranspose_mul_of_isUnitaryCols_of_range_le`,
  `Matrix.pencilDeflateRight_eq_one_sub_mul_transpose`,
  `Matrix.pencilDeflateLeft_eq_mul_one_sub_mul_transpose`.
* `Matrix.petrovGalerkin_rational_extKrylov_deflation_witness_fin_two`,
  `Matrix.not_petrovGalerkin_tangential_interp_witness_fin_two`.

## References

* Davide Palitta, Sanda Lefteriu, *An efficient, memory-saving approach for the Loewner
  framework*, arXiv:2103.07146 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

private lemma mul_inv_mul_cancel_left {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (B : Matrix n m R) :
    A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA),
    Matrix.one_mul]

private lemma inv_mul_mul_cancel_left {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (B : Matrix n m R) :
    A⁻¹ * (A * B) = B := by
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA),
    Matrix.one_mul]

private lemma mulVec_inv_mulVec_cancel {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (x : n → R) :
    A *ᵥ (A⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA), one_mulVec]

private lemma inv_mulVec_mulVec_cancel {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (x : n → R) :
    A⁻¹ *ᵥ (A *ᵥ x) = x := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA), one_mulVec]

private lemma isUnit_transpose' {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : IsUnit Aᵀ := by
  rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  exact hA

private lemma isUnit_conjTranspose' {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] [StarRing 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) : IsUnit Aᴴ := by
  rw [isUnit_iff_isUnit_det, det_conjTranspose]
  exact ((isUnit_iff_isUnit_det A).1 hA).star

/-! ### 1. General Petrov–Galerkin Descriptor Resolvent Tangential Interpolation -/

section TangentialInterpolation

section CommRingInterp

variable {n m p r R : Type*} [Fintype n] [Fintype m] [Fintype r]
  [DecidableEq n] [DecidableEq r] [CommRing R]

/-- **Petrov–Galerkin descriptor resolvent tangential interpolation**: given a descriptor pencil
`(E, A)`, input matrix `B`, trial basis `V`, and test basis `W` with projected matrices
`E_hat := Wᵀ * E * V`, `A_hat := Wᵀ * A * V`, and `B_hat := Wᵀ * B`, if `s • E - A` and
`s • E_hat - A_hat` are units and `(s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin`,
then the full resolvent vector equals `V` applied to the reduced resolvent vector. -/
theorem petrovGalerkin_resolvent_tangential_interp
    (E A : Matrix n n R) (B : Matrix n m R) (V W : Matrix n r R) (s : R) (d : m → R)
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V))
    (hrange : (s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin) :
    (s • E - A)⁻¹ *ᵥ (B *ᵥ d) =
      V *ᵥ ((s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ d)) := by
  obtain ⟨z, hz⟩ := hrange
  change V *ᵥ z = (s • E - A)⁻¹ *ᵥ (B *ᵥ d) at hz
  have hfull_eq : (s • E - A) *ᵥ (V *ᵥ z) = B *ᵥ d := by
    rw [hz, mulVec_inv_mulVec_cancel hfull]
  have hred_eq : (s • (Wᵀ * E * V) - Wᵀ * A * V) *ᵥ z = (Wᵀ * B) *ᵥ d := by
    calc
      (s • (Wᵀ * E * V) - Wᵀ * A * V) *ᵥ z
          = (Wᵀ * ((s • E - A) * V)) *ᵥ z := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.mul_assoc]
      _ = Wᵀ *ᵥ ((s • E - A) *ᵥ (V *ᵥ z)) := by simp only [mulVec_mulVec]
      _ = Wᵀ *ᵥ (B *ᵥ d) := by rw [hfull_eq]
      _ = (Wᵀ * B) *ᵥ d := by rw [mulVec_mulVec]
  have hz_eq : z = (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ d) := by
    calc
      z = (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((s • (Wᵀ * E * V) - Wᵀ * A * V) *ᵥ z) :=
          (inv_mulVec_mulVec_cancel hred z).symm
      _ = (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ d) := by rw [hred_eq]
  rw [← hz, hz_eq]

/-- **Petrov–Galerkin descriptor resolvent block interpolation**: if `s • E - A` and
`s • (Wᵀ * E * V) - Wᵀ * A * V` are units and the columns of `(s • E - A)⁻¹ * (B * D)` lie in
the column space of `V` (witnessed by `(s • E - A)⁻¹ * (B * D) = V * Z`), then
`(s • E - A)⁻¹ * (B * D) = V * ((s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * ((Wᵀ * B) * D))`. -/
theorem petrovGalerkin_resolvent_block_interp
    (E A : Matrix n n R) (B : Matrix n m R) (D : Matrix m p R)
    (V W : Matrix n r R) (s : R)
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V))
    (hrange : ∃ Z : Matrix r p R, (s • E - A)⁻¹ * (B * D) = V * Z) :
    (s • E - A)⁻¹ * (B * D) =
      V * ((s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * ((Wᵀ * B) * D)) := by
  obtain ⟨Z, hZ⟩ := hrange
  have hfull_eq : (s • E - A) * (V * Z) = B * D := by
    rw [← hZ, mul_inv_mul_cancel_left hfull (B * D)]
  have hred_eq : (s • (Wᵀ * E * V) - Wᵀ * A * V) * Z = (Wᵀ * B) * D := by
    calc
      (s • (Wᵀ * E * V) - Wᵀ * A * V) * Z
          = Wᵀ * ((s • E - A) * (V * Z)) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.mul_assoc]
      _ = Wᵀ * (B * D) := by rw [hfull_eq]
      _ = (Wᵀ * B) * D := (Matrix.mul_assoc Wᵀ B D).symm
  have hZ_eq : Z = (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * ((Wᵀ * B) * D) := by
    calc
      Z = (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * ((s • (Wᵀ * E * V) - Wᵀ * A * V) * Z) :=
          (inv_mul_mul_cancel_left hred Z).symm
      _ = (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * ((Wᵀ * B) * D) := by rw [hred_eq]
  rw [hZ, hZ_eq]

/-- **Petrov–Galerkin descriptor transfer-function right tangential interpolation**: for any output
matrix `C` with `C_hat := C * V`, under the resolvent range condition
`(s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin`, the full and reduced descriptor
transfer functions match along direction `d`. -/
theorem petrovGalerkin_pencilTransfer_tangential_interp
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (V W : Matrix n r R) (s : R) (d : m → R)
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V))
    (hrange : (s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin) :
    pencilTransfer E A B C s *ᵥ d =
      pencilTransfer (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) s *ᵥ d := by
  have hres := petrovGalerkin_resolvent_tangential_interp E A B V W s d hfull hred hrange
  rw [pencilTransfer_def, pencilTransfer_def]
  calc
    (C * (s • E - A)⁻¹ * B) *ᵥ d
        = C *ᵥ ((s • E - A)⁻¹ *ᵥ (B *ᵥ d)) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
    _ = C *ᵥ (V *ᵥ ((s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ d))) := by
          rw [hres]
    _ = ((C * V) * (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * (Wᵀ * B)) *ᵥ d := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]

/-- **Petrov–Galerkin descriptor transfer-function block interpolation**: if
`(s • E - A)⁻¹ * (B * D) = V * Z` for some `Z`, then
`pencilTransfer E A B C s * D = pencilTransfer (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) s * D`. -/
theorem petrovGalerkin_pencilTransfer_block_interp {q : Type*}
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix q n R) (D : Matrix m p R)
    (V W : Matrix n r R) (s : R)
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V))
    (hrange : ∃ Z : Matrix r p R, (s • E - A)⁻¹ * (B * D) = V * Z) :
    pencilTransfer E A B C s * D =
      pencilTransfer (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) s * D := by
  have hres := petrovGalerkin_resolvent_block_interp E A B D V W s hfull hred hrange
  rw [pencilTransfer_def, pencilTransfer_def]
  calc
    C * (s • E - A)⁻¹ * B * D
        = C * ((s • E - A)⁻¹ * (B * D)) := by simp only [Matrix.mul_assoc]
    _ = C * (V * ((s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * ((Wᵀ * B) * D))) := by rw [hres]
    _ = (C * V) * (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * (Wᵀ * B) * D := by
          simp only [Matrix.mul_assoc]

end CommRingInterp

section DualAndHermiteInterp

variable {n p r R : Type*} [Fintype n] [Fintype p] [Fintype r]
  [DecidableEq n] [DecidableEq r] [CommRing R]

/-- **Dual Petrov–Galerkin left-tangential resolvent interpolation**: for `E_hat := Wᵀ * E * V`,
`A_hat := Wᵀ * A * V`, and `C_hat := C * V` (so `E_hatᵀ = Vᵀ * Eᵀ * W`, `A_hatᵀ = Vᵀ * Aᵀ * W`,
and `C_hatᵀ = Vᵀ * Cᵀ`), whenever `(s • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ b) ∈ LinearMap.range W.mulVecLin`,
the dual resolvent vector matches `W` applied to the transposed reduced resolvent vector. -/
theorem petrovGalerkin_dual_resolvent_tangential_interp
    (E A : Matrix n n R) (C : Matrix p n R) (V W : Matrix n r R) (s : R) (b : p → R)
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V))
    (hrange : (s • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ b) ∈ LinearMap.range W.mulVecLin) :
    (s • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ b) =
      W *ᵥ ((s • (Wᵀ * E * V)ᵀ - (Wᵀ * A * V)ᵀ)⁻¹ *ᵥ ((C * V)ᵀ *ᵥ b)) := by
  have hfullT : IsUnit (s • Eᵀ - Aᵀ) := by
    rw [← transpose_smul, ← transpose_sub]
    exact isUnit_transpose' hfull
  have hredT : IsUnit (s • (Vᵀ * Eᵀ * W) - Vᵀ * Aᵀ * W) := by
    have hEq : s • (Vᵀ * Eᵀ * W) - Vᵀ * Aᵀ * W = (s • (Wᵀ * E * V) - Wᵀ * A * V)ᵀ := by
      simp only [transpose_sub, transpose_smul, transpose_mul, transpose_transpose,
        Matrix.mul_assoc]
    rw [hEq]
    exact isUnit_transpose' hred
  have h := petrovGalerkin_resolvent_tangential_interp Eᵀ Aᵀ Cᵀ W V s b hfullT hredT hrange
  have hE : Vᵀ * Eᵀ * W = (Wᵀ * E * V)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hA : Vᵀ * Aᵀ * W = (Wᵀ * A * V)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hC : Vᵀ * Cᵀ = (C * V)ᵀ := (transpose_mul C V).symm
  rwa [hE, hA, hC] at h

/-- **Petrov–Galerkin descriptor transfer-function left tangential interpolation**: when
`(s • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ b) ∈ LinearMap.range W.mulVecLin`, left-multiplying the full and
reduced transfer functions by row vector `b` yields identical results. -/
theorem petrovGalerkin_pencilTransfer_left_tangential_interp {m : Type*}
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (V W : Matrix n r R) (s : R) (b : p → R)
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V))
    (hrange : (s • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ b) ∈ LinearMap.range W.mulVecLin) :
    b ᵥ* pencilTransfer E A B C s =
      b ᵥ* pencilTransfer (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) s := by
  have hdual := petrovGalerkin_dual_resolvent_tangential_interp E A C V W s b hfull hred hrange
  rw [← mulVec_transpose, ← mulVec_transpose, transpose_pencilTransfer, transpose_pencilTransfer,
    pencilTransfer_def, pencilTransfer_def]
  calc
    (Bᵀ * (s • Eᵀ - Aᵀ)⁻¹ * Cᵀ) *ᵥ b
        = Bᵀ *ᵥ ((s • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ b)) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
    _ = Bᵀ *ᵥ (W *ᵥ ((s • (Wᵀ * E * V)ᵀ - (Wᵀ * A * V)ᵀ)⁻¹ *ᵥ ((C * V)ᵀ *ᵥ b))) := by
          rw [hdual]
    _ = ((Wᵀ * B)ᵀ * (s • (Wᵀ * E * V)ᵀ - (Wᵀ * A * V)ᵀ)⁻¹ * (C * V)ᵀ) *ᵥ b := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, mulVec_mulVec]

/-- **Petrov–Galerkin Hermite bitangential resolvent-product matching**: when both
`(s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin` and
`(s • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ b) ∈ LinearMap.range W.mulVecLin`, the bilinear pairing
`b ⬝ᵥ ((C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B) *ᵥ d)` (which equals
`- b ⬝ᵥ (deriv (pencilTransfer E A B C) s *ᵥ d)` over `ℂ`) is matched by the reduced pencil. -/
theorem petrovGalerkin_pencilTransfer_hermite_tangential_interp {m : Type*} [Fintype m]
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (V W : Matrix n r R) (s : R) (b : p → R) (d : m → R)
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V))
    (hrangeR : (s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin)
    (hrangeL : (s • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ b) ∈ LinearMap.range W.mulVecLin) :
    b ⬝ᵥ ((C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B) *ᵥ d) =
      b ⬝ᵥ (((C * V) * (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * (Wᵀ * E * V) *
        (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * (Wᵀ * B)) *ᵥ d) := by
  have hR := petrovGalerkin_resolvent_tangential_interp E A B V W s d hfull hred hrangeR
  have hL := petrovGalerkin_dual_resolvent_tangential_interp E A C V W s b hfull hred hrangeL
  have hL_dot : ∀ x : n → R,
      b ⬝ᵥ ((C * (s • E - A)⁻¹) *ᵥ x) =
        b ⬝ᵥ (((C * V) * (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹) *ᵥ (Wᵀ *ᵥ x)) := fun x ↦ by
    calc
      b ⬝ᵥ ((C * (s • E - A)⁻¹) *ᵥ x)
          = ((C * (s • E - A)⁻¹)ᵀ *ᵥ b) ⬝ᵥ x := by
            rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = ((s • Eᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ b)) ⬝ᵥ x := by
            simp only [transpose_mul, transpose_nonsing_inv, transpose_sub, transpose_smul,
              mulVec_mulVec]
      _ = (W *ᵥ ((s • (Wᵀ * E * V)ᵀ - (Wᵀ * A * V)ᵀ)⁻¹ *ᵥ ((C * V)ᵀ *ᵥ b))) ⬝ᵥ x := by
            rw [hL]
      _ = ((s • (Wᵀ * E * V)ᵀ - (Wᵀ * A * V)ᵀ)⁻¹ *ᵥ ((C * V)ᵀ *ᵥ b)) ⬝ᵥ (Wᵀ *ᵥ x) := by
            rw [dotProduct_mulVec, vecMul_transpose]
      _ = (((C * V) * (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹)ᵀ *ᵥ b) ⬝ᵥ (Wᵀ *ᵥ x) := by
            simp only [transpose_mul, transpose_nonsing_inv, transpose_sub, transpose_smul,
              mulVec_mulVec]
      _ = b ⬝ᵥ (((C * V) * (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹) *ᵥ (Wᵀ *ᵥ x)) := by
            rw [mulVec_transpose, ← dotProduct_mulVec]
  calc
    b ⬝ᵥ ((C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B) *ᵥ d)
        = b ⬝ᵥ ((C * (s • E - A)⁻¹) *ᵥ (E *ᵥ ((s • E - A)⁻¹ *ᵥ (B *ᵥ d)))) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
    _ = b ⬝ᵥ (((C * V) * (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹) *ᵥ
          (Wᵀ *ᵥ (E *ᵥ (V *ᵥ ((s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ d)))))) := by
          rw [hL_dot, hR]
    _ = b ⬝ᵥ (((C * V) * (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * (Wᵀ * E * V) *
          (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ * (Wᵀ * B)) *ᵥ d) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]

end DualAndHermiteInterp

section ConjTransposeInterp

variable {n m r 𝕜 : Type*} [Fintype n] [Fintype m] [Fintype r]
  [DecidableEq n] [DecidableEq r] [CommRing 𝕜] [StarRing 𝕜]

/-- **Hermitian Petrov–Galerkin descriptor resolvent tangential interpolation**: over any
commutative involutive ring `𝕜`, with `E_hat := Wᴴ * E * V`, `A_hat := Wᴴ * A * V`, and
`B_hat := Wᴴ * B`, if `s • E - A` and `s • E_hat - A_hat` are units and
`(s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin`, then
`(s • E - A)⁻¹ *ᵥ (B *ᵥ d) = V *ᵥ ((s • E_hat - A_hat)⁻¹ *ᵥ (B_hat *ᵥ d))`. -/
theorem petrovGalerkin_resolvent_tangential_interp_conjTranspose
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (V W : Matrix n r 𝕜) (s : 𝕜) (d : m → 𝕜)
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᴴ * E * V) - Wᴴ * A * V))
    (hrange : (s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin) :
    (s • E - A)⁻¹ *ᵥ (B *ᵥ d) =
      V *ᵥ ((s • (Wᴴ * E * V) - Wᴴ * A * V)⁻¹ *ᵥ ((Wᴴ * B) *ᵥ d)) :=
  petrovGalerkin_resolvent_tangential_interp E A B V (W.map star) s d hfull hred hrange

/-- **Hermitian Petrov–Galerkin descriptor transfer-function tangential interpolation**: over any
commutative involutive ring `𝕜`, if `(s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin`,
then
`pencilTransfer E A B C s *ᵥ d = pencilTransfer (Wᴴ * E * V) (Wᴴ * A * V) (Wᴴ * B) (C * V) s *ᵥ d`.
-/
theorem petrovGalerkin_pencilTransfer_tangential_interp_conjTranspose {p : Type*}
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜)
    (V W : Matrix n r 𝕜) (s : 𝕜) (d : m → 𝕜)
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᴴ * E * V) - Wᴴ * A * V))
    (hrange : (s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin) :
    pencilTransfer E A B C s *ᵥ d =
      pencilTransfer (Wᴴ * E * V) (Wᴴ * A * V) (Wᴴ * B) (C * V) s *ᵥ d :=
  petrovGalerkin_pencilTransfer_tangential_interp E A B C V (W.map star) s d hfull hred hrange

end ConjTransposeInterp

section DualConjTransposeInterp

variable {n p r 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype r]
  [DecidableEq n] [DecidableEq r] [CommRing 𝕜] [StarRing 𝕜]

/-- **Dual Hermitian Petrov–Galerkin left-tangential resolvent interpolation**: over any
commutative involutive ring `𝕜`, if
`(star s • Eᴴ - Aᴴ)⁻¹ *ᵥ (Cᴴ *ᵥ b) ∈ LinearMap.range W.mulVecLin`, then
`(star s • Eᴴ - Aᴴ)⁻¹ *ᵥ (Cᴴ *ᵥ b)` equals
`W *ᵥ ((star s • (Wᴴ * E * V)ᴴ - (Wᴴ * A * V)ᴴ)⁻¹ *ᵥ ((C * V)ᴴ *ᵥ b))`. -/
theorem petrovGalerkin_dual_resolvent_tangential_interp_conjTranspose
    (E A : Matrix n n 𝕜) (C : Matrix p n 𝕜) (V W : Matrix n r 𝕜) (s : 𝕜) (b : p → 𝕜)
    (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wᴴ * E * V) - Wᴴ * A * V))
    (hrange : (star s • Eᴴ - Aᴴ)⁻¹ *ᵥ (Cᴴ *ᵥ b) ∈ LinearMap.range W.mulVecLin) :
    (star s • Eᴴ - Aᴴ)⁻¹ *ᵥ (Cᴴ *ᵥ b) =
      W *ᵥ ((star s • (Wᴴ * E * V)ᴴ - (Wᴴ * A * V)ᴴ)⁻¹ *ᵥ ((C * V)ᴴ *ᵥ b)) := by
  have hfullH : IsUnit (star s • Eᴴ - Aᴴ) := by
    rw [← conjTranspose_smul, ← conjTranspose_sub]
    exact isUnit_conjTranspose' hfull
  have hredH : IsUnit (star s • (Vᴴ * Eᴴ * W) - Vᴴ * Aᴴ * W) := by
    have hEq : star s • (Vᴴ * Eᴴ * W) - Vᴴ * Aᴴ * W = (s • (Wᴴ * E * V) - Wᴴ * A * V)ᴴ := by
      simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hEq]
    exact isUnit_conjTranspose' hred
  have h := petrovGalerkin_resolvent_tangential_interp_conjTranspose
    Eᴴ Aᴴ Cᴴ W V (star s) b hfullH hredH hrange
  have hE : Vᴴ * Eᴴ * W = (Wᴴ * E * V)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hA : Vᴴ * Aᴴ * W = (Wᴴ * A * V)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hC : Vᴴ * Cᴴ = (C * V)ᴴ := (conjTranspose_mul C V).symm
  rwa [hE, hA, hC] at h

end DualConjTransposeInterp

end TangentialInterpolation

/-! ### 2. Block Positive and Extended Krylov Subspaces and Exact Moment Matching -/

section ExtendedKrylov

section SubspaceDefs

variable {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]

section CommSemiring

variable [CommSemiring R]

/-- The order-`k` block positive Krylov subspace
`⨆ (j : Fin k), LinearMap.range (M ^ (j : ℕ) * B).mulVecLin`. -/
def blockPosKrylovSubspace (M : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    Submodule R (n → R) :=
  ⨆ (j : Fin k), LinearMap.range (M ^ (j : ℕ) * B).mulVecLin

/-- Definitional expansion of `Matrix.blockPosKrylovSubspace`. -/
theorem blockPosKrylovSubspace_def (M : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    blockPosKrylovSubspace M B k =
      ⨆ (j : Fin k), LinearMap.range (M ^ (j : ℕ) * B).mulVecLin :=
  rfl

/-- The order-`0` block positive Krylov subspace is `⊥`. -/
@[simp, grind =]
theorem blockPosKrylovSubspace_zero (M : Matrix n n R) (B : Matrix n m R) :
    blockPosKrylovSubspace M B 0 = ⊥ := by
  simp [blockPosKrylovSubspace_def]

/-- The order-`1` block positive Krylov subspace is `LinearMap.range B.mulVecLin`. -/
@[simp, grind =]
theorem blockPosKrylovSubspace_one (M : Matrix n n R) (B : Matrix n m R) :
    blockPosKrylovSubspace M B 1 = LinearMap.range B.mulVecLin := by
  simp [blockPosKrylovSubspace_def]

/-- The order-`k` block positive Krylov subspace generated by `B = 0` is `⊥`. -/
@[simp, grind =]
theorem blockPosKrylovSubspace_zero_right (M : Matrix n n R) (k : ℕ) :
    blockPosKrylovSubspace M (0 : Matrix n m R) k = ⊥ := by
  simp [blockPosKrylovSubspace_def]

/-- Monotonicity of `Matrix.blockPosKrylovSubspace` in the step order `k`. -/
theorem blockPosKrylovSubspace_mono (M : Matrix n n R) (B : Matrix n m R)
    {k l : ℕ} (hkl : k ≤ l) :
    blockPosKrylovSubspace M B k ≤ blockPosKrylovSubspace M B l :=
  iSup_le fun j ↦
    le_iSup_of_le ⟨j, lt_of_lt_of_le j.isLt hkl⟩ le_rfl

/-- For every `j < k`, `LinearMap.range (M ^ j * B).mulVecLin ≤ blockPosKrylovSubspace M B k`. -/
theorem range_pow_mul_le_blockPosKrylovSubspace (M : Matrix n n R) (B : Matrix n m R)
    {j k : ℕ} (hj : j < k) :
    LinearMap.range (M ^ j * B).mulVecLin ≤ blockPosKrylovSubspace M B k :=
  le_iSup (fun t : Fin k ↦ LinearMap.range (M ^ (t : ℕ) * B).mulVecLin) ⟨j, hj⟩

/-- For every `j < k` and `u : m → R`, `(M ^ j * B) *ᵥ u ∈ blockPosKrylovSubspace M B k`. -/
theorem pow_mul_mulVec_mem_blockPosKrylovSubspace (M : Matrix n n R) (B : Matrix n m R)
    {j k : ℕ} (hj : j < k) (u : m → R) :
    (M ^ j * B) *ᵥ u ∈ blockPosKrylovSubspace M B k :=
  range_pow_mul_le_blockPosKrylovSubspace M B hj ⟨u, rfl⟩

/-- Step recurrence for `Matrix.blockPosKrylovSubspace`:
`blockPosKrylovSubspace M B (k + 1) =
  blockPosKrylovSubspace M B k ⊔ LinearMap.range (M ^ k * B).mulVecLin`. -/
theorem blockPosKrylovSubspace_succ (M : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    blockPosKrylovSubspace M B (k + 1) =
      blockPosKrylovSubspace M B k ⊔ LinearMap.range (M ^ k * B).mulVecLin := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j ↦ ?_
    cases j using Fin.lastCases with
    | last => simp
    | cast i =>
      exact le_sup_of_le_left
        (le_iSup (fun t : Fin k ↦ LinearMap.range (M ^ (t : ℕ) * B).mulVecLin) i)
  · refine sup_le (iSup_le fun j ↦ ?_) ?_
    · exact le_iSup
        (fun t : Fin (k + 1) ↦ LinearMap.range (M ^ (t : ℕ) * B).mulVecLin) j.castSucc
    · exact le_iSup
        (fun t : Fin (k + 1) ↦ LinearMap.range (M ^ (t : ℕ) * B).mulVecLin) (Fin.last k)

/-- Shift-and-join recurrence for `Matrix.blockPosKrylovSubspace`:
`blockPosKrylovSubspace M B (k + 1) =
  LinearMap.range B.mulVecLin ⊔ (blockPosKrylovSubspace M B k).map M.mulVecLin`. -/
theorem blockPosKrylovSubspace_succ_eq_sup_map (M : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    blockPosKrylovSubspace M B (k + 1) =
      LinearMap.range B.mulVecLin ⊔ (blockPosKrylovSubspace M B k).map M.mulVecLin := by
  have hcomp : ∀ j : ℕ, M.mulVecLin.comp (M ^ j * B).mulVecLin = (M ^ (j + 1) * B).mulVecLin :=
    fun j ↦ by ext x; simp [pow_succ']
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j ↦ ?_
    cases j using Fin.cases with
    | zero => simp
    | succ i =>
      refine le_sup_of_le_right ?_
      rw [Fin.val_succ, ← hcomp i, LinearMap.range_comp]
      exact Submodule.map_mono
        (le_iSup (fun t : Fin k ↦ LinearMap.range (M ^ (t : ℕ) * B).mulVecLin) i)
  · refine sup_le ?_ ?_
    · have h0 : LinearMap.range B.mulVecLin =
          LinearMap.range (M ^ ((0 : Fin (k + 1)) : ℕ) * B).mulVecLin := by simp
      rw [h0]
      exact le_iSup (fun t : Fin (k + 1) ↦ LinearMap.range (M ^ (t : ℕ) * B).mulVecLin) 0
    · rw [blockPosKrylovSubspace_def, Submodule.map_iSup]
      refine iSup_le fun i ↦ ?_
      have hi : M.mulVecLin.comp (M ^ (i : ℕ) * B).mulVecLin =
          (M ^ (i.succ : ℕ) * B).mulVecLin := hcomp i
      rw [← LinearMap.range_comp, hi]
      exact le_iSup
        (fun t : Fin (k + 1) ↦ LinearMap.range (M ^ (t : ℕ) * B).mulVecLin) i.succ

/-- Universal characterization of `blockPosKrylovSubspace M B k ≤ U`. -/
theorem blockPosKrylovSubspace_le_iff (M : Matrix n n R) (B : Matrix n m R) (k : ℕ)
    (U : Submodule R (n → R)) :
    blockPosKrylovSubspace M B k ≤ U ↔
      ∀ j < k, LinearMap.range (M ^ j * B).mulVecLin ≤ U := by
  rw [blockPosKrylovSubspace_def, iSup_le_iff, Fin.forall_iff]

end CommSemiring

section CommRingExt

variable [CommRing R]

/-- The order-`k` block extended Krylov subspace for a descriptor pencil `(E, A)` and input matrix
`B`, combining the positive Krylov subspaces of `(E⁻¹ * A, E⁻¹ * B)` (expansion at `s = ∞`) and
`(A⁻¹ * E, A⁻¹ * B)` (expansion at `s = 0`). -/
noncomputable def blockExtKrylovSubspace (E A : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    Submodule R (n → R) :=
  blockPosKrylovSubspace (E⁻¹ * A) (E⁻¹ * B) k ⊔
    blockPosKrylovSubspace (A⁻¹ * E) (A⁻¹ * B) k

/-- Definitional expansion of `Matrix.blockExtKrylovSubspace`. -/
theorem blockExtKrylovSubspace_def (E A : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    blockExtKrylovSubspace E A B k =
      blockPosKrylovSubspace (E⁻¹ * A) (E⁻¹ * B) k ⊔
        blockPosKrylovSubspace (A⁻¹ * E) (A⁻¹ * B) k :=
  rfl

/-- The order-`0` block extended Krylov subspace is `⊥`. -/
@[simp, grind =]
theorem blockExtKrylovSubspace_zero (E A : Matrix n n R) (B : Matrix n m R) :
    blockExtKrylovSubspace E A B 0 = ⊥ := by
  simp [blockExtKrylovSubspace_def]

/-- The order-`k` block extended Krylov subspace generated by `B = 0` is `⊥`. -/
@[simp, grind =]
theorem blockExtKrylovSubspace_zero_right (E A : Matrix n n R) (k : ℕ) :
    blockExtKrylovSubspace E A (0 : Matrix n m R) k = ⊥ := by
  simp [blockExtKrylovSubspace_def]

/-- The order-`1` block extended Krylov subspace is
`LinearMap.range (E⁻¹ * B).mulVecLin ⊔ LinearMap.range (A⁻¹ * B).mulVecLin`. -/
@[simp, grind =]
theorem blockExtKrylovSubspace_one (E A : Matrix n n R) (B : Matrix n m R) :
    blockExtKrylovSubspace E A B 1 =
      LinearMap.range (E⁻¹ * B).mulVecLin ⊔ LinearMap.range (A⁻¹ * B).mulVecLin := by
  simp [blockExtKrylovSubspace_def]

/-- Monotonicity of `Matrix.blockExtKrylovSubspace` in the step order `k`. -/
theorem blockExtKrylovSubspace_mono (E A : Matrix n n R) (B : Matrix n m R)
    {k l : ℕ} (hkl : k ≤ l) :
    blockExtKrylovSubspace E A B k ≤ blockExtKrylovSubspace E A B l :=
  sup_le_sup (blockPosKrylovSubspace_mono _ _ hkl) (blockPosKrylovSubspace_mono _ _ hkl)

/-- For every `j < k`, the `s = ∞` Krylov block `(E⁻¹ * A) ^ j * (E⁻¹ * B)` has range contained in
`blockExtKrylovSubspace E A B k`. -/
theorem range_pow_inv_mul_le_blockExtKrylovSubspace_left
    (E A : Matrix n n R) (B : Matrix n m R) {j k : ℕ} (hj : j < k) :
    LinearMap.range ((E⁻¹ * A) ^ j * (E⁻¹ * B)).mulVecLin ≤ blockExtKrylovSubspace E A B k :=
  le_sup_of_le_left (range_pow_mul_le_blockPosKrylovSubspace _ _ hj)

/-- For every `j < k`, the `s = 0` Krylov block `(A⁻¹ * E) ^ j * (A⁻¹ * B)` has range contained in
`blockExtKrylovSubspace E A B k`. -/
theorem range_pow_inv_mul_le_blockExtKrylovSubspace_right
    (E A : Matrix n n R) (B : Matrix n m R) {j k : ℕ} (hj : j < k) :
    LinearMap.range ((A⁻¹ * E) ^ j * (A⁻¹ * B)).mulVecLin ≤ blockExtKrylovSubspace E A B k :=
  le_sup_of_le_right (range_pow_mul_le_blockPosKrylovSubspace _ _ hj)

/-- Step recurrence for `Matrix.blockExtKrylovSubspace`. -/
theorem blockExtKrylovSubspace_succ (E A : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    blockExtKrylovSubspace E A B (k + 1) =
      blockExtKrylovSubspace E A B k ⊔
        LinearMap.range ((E⁻¹ * A) ^ k * (E⁻¹ * B)).mulVecLin ⊔
        LinearMap.range ((A⁻¹ * E) ^ k * (A⁻¹ * B)).mulVecLin := by
  rw [blockExtKrylovSubspace_def, blockPosKrylovSubspace_succ, blockPosKrylovSubspace_succ,
    blockExtKrylovSubspace_def]
  ac_rfl

/-- Characterization of `blockExtKrylovSubspace E A B k ≤ U`. -/
theorem blockExtKrylovSubspace_le_iff (E A : Matrix n n R) (B : Matrix n m R) (k : ℕ)
    (U : Submodule R (n → R)) :
    blockExtKrylovSubspace E A B k ≤ U ↔
      blockPosKrylovSubspace (E⁻¹ * A) (E⁻¹ * B) k ≤ U ∧
        blockPosKrylovSubspace (A⁻¹ * E) (A⁻¹ * B) k ≤ U :=
  sup_le_iff

end CommRingExt

end SubspaceDefs

section RangeFactorization

/-- If `LinearMap.range M.mulVecLin ≤ LinearMap.range Q.mulVecLin`, then `M` factors on the left
through `Q` as `M = Q * Z` for some matrix `Z`. -/
theorem exists_eq_mul_of_range_le
    {m n p R : Type*} [Fintype n] [Fintype p] [CommSemiring R]
    {Q : Matrix m n R} {M : Matrix m p R}
    (hrange : LinearMap.range M.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    ∃ Z : Matrix n p R, M = Q * Z := by
  classical
  have hcol : ∀ j : p, ∃ z : n → R, Q *ᵥ z = M *ᵥ Pi.single j 1 := fun j ↦
    hrange ⟨Pi.single j 1, rfl⟩
  refine ⟨Matrix.of fun i j ↦ Classical.choose (hcol j) i, ?_⟩
  ext i j
  calc
    M i j = (M *ᵥ Pi.single j 1) i := by simp [mulVec_single]
    _ = (Q *ᵥ Classical.choose (hcol j)) i :=
        (congrFun (Classical.choose_spec (hcol j)) i).symm
    _ = (Q * Matrix.of fun i j ↦ Classical.choose (hcol j) i) i j := by
        simp [Matrix.mul_apply, mulVec, dotProduct]

private lemma oblique_proj_mul_eq_of_range_le
    {n r p R : Type*} [Fintype n] [Fintype r] [Fintype p] [DecidableEq r] [CommRing R]
    {E : Matrix n n R} {V W : Matrix n r R} {X : Matrix n p R}
    (hE_hat : IsUnit (Wᵀ * E * V))
    (hrange : LinearMap.range X.mulVecLin ≤ LinearMap.range V.mulVecLin) :
    V * ((Wᵀ * E * V)⁻¹ * (Wᵀ * (E * X))) = X := by
  obtain ⟨Z, rfl⟩ := exists_eq_mul_of_range_le hrange
  calc
    V * ((Wᵀ * E * V)⁻¹ * (Wᵀ * (E * (V * Z))))
        = V * ((Wᵀ * E * V)⁻¹ * ((Wᵀ * E * V) * Z)) := by
          simp only [Matrix.mul_assoc]
    _ = V * Z := by rw [inv_mul_mul_cancel_left hE_hat Z]

end RangeFactorization

section MomentMatching

variable {n m r R : Type*} [Fintype n] [Fintype m] [Fintype r]
  [DecidableEq n] [DecidableEq r] [CommRing R]

/-- **Exact moment matching at `s = ∞`**: if `E` and `E_hat := Wᵀ * E * V` are units and
`blockPosKrylovSubspace (E⁻¹ * A) (E⁻¹ * B) k ≤ LinearMap.range V.mulVecLin`, then for all
`j < k`, `(E⁻¹ * A) ^ j * (E⁻¹ * B)` equals
`V * (((Wᵀ * E * V)⁻¹ * (Wᵀ * A * V)) ^ j * ((Wᵀ * E * V)⁻¹ * (Wᵀ * B)))`. -/
theorem petrovGalerkin_moment_match_infty
    (E A : Matrix n n R) (B : Matrix n m R) (V W : Matrix n r R) (k : ℕ)
    (hE : IsUnit E) (hE_hat : IsUnit (Wᵀ * E * V))
    (hsub : blockPosKrylovSubspace (E⁻¹ * A) (E⁻¹ * B) k ≤ LinearMap.range V.mulVecLin) :
    ∀ j < k,
      (E⁻¹ * A) ^ j * (E⁻¹ * B) =
        V * (((Wᵀ * E * V)⁻¹ * (Wᵀ * A * V)) ^ j * ((Wᵀ * E * V)⁻¹ * (Wᵀ * B))) := by
  intro j
  induction j with
  | zero =>
    intro hj
    have hrange : LinearMap.range ((E⁻¹ * A) ^ 0 * (E⁻¹ * B)).mulVecLin ≤
        LinearMap.range V.mulVecLin :=
      (range_pow_mul_le_blockPosKrylovSubspace (E⁻¹ * A) (E⁻¹ * B) hj).trans hsub
    have hproj := oblique_proj_mul_eq_of_range_le hE_hat hrange
    simp only [pow_zero, Matrix.one_mul] at hproj ⊢
    rw [mul_inv_mul_cancel_left hE B] at hproj
    exact hproj.symm
  | succ j ih =>
    intro hj
    have ih' := ih (Nat.lt_of_succ_lt hj)
    have hrange : LinearMap.range ((E⁻¹ * A) ^ (j + 1) * (E⁻¹ * B)).mulVecLin ≤
        LinearMap.range V.mulVecLin :=
      (range_pow_mul_le_blockPosKrylovSubspace (E⁻¹ * A) (E⁻¹ * B) hj).trans hsub
    have hproj := oblique_proj_mul_eq_of_range_le hE_hat hrange
    have hEX : E * ((E⁻¹ * A) ^ (j + 1) * (E⁻¹ * B)) =
        (A * V) * (((Wᵀ * E * V)⁻¹ * (Wᵀ * A * V)) ^ j * ((Wᵀ * E * V)⁻¹ * (Wᵀ * B))) := by
      calc
        E * ((E⁻¹ * A) ^ (j + 1) * (E⁻¹ * B))
            = (E * (E⁻¹ * A)) * ((E⁻¹ * A) ^ j * (E⁻¹ * B)) := by
              rw [pow_succ']; simp only [Matrix.mul_assoc]
        _ = A * ((E⁻¹ * A) ^ j * (E⁻¹ * B)) := by rw [mul_inv_mul_cancel_left hE A]
        _ = (A * V) * (((Wᵀ * E * V)⁻¹ * (Wᵀ * A * V)) ^ j * ((Wᵀ * E * V)⁻¹ * (Wᵀ * B))) := by
              rw [ih']; simp only [Matrix.mul_assoc]
    rw [hEX] at hproj
    have hstep : (Wᵀ * E * V)⁻¹ * (Wᵀ * ((A * V) *
        (((Wᵀ * E * V)⁻¹ * (Wᵀ * A * V)) ^ j * ((Wᵀ * E * V)⁻¹ * (Wᵀ * B))))) =
        ((Wᵀ * E * V)⁻¹ * (Wᵀ * A * V)) ^ (j + 1) * ((Wᵀ * E * V)⁻¹ * (Wᵀ * B)) := by
      rw [pow_succ']
      simp only [Matrix.mul_assoc]
    rw [hstep] at hproj
    exact hproj.symm

/-- **Exact moment matching at `s = 0`**: if `A` and `A_hat := Wᵀ * A * V` are units and
`blockPosKrylovSubspace (A⁻¹ * E) (A⁻¹ * B) k ≤ LinearMap.range V.mulVecLin`, then for all
`j < k`, `(A⁻¹ * E) ^ j * (A⁻¹ * B)` equals
`V * (((Wᵀ * A * V)⁻¹ * (Wᵀ * E * V)) ^ j * ((Wᵀ * A * V)⁻¹ * (Wᵀ * B)))`. -/
theorem petrovGalerkin_moment_match_zero
    (E A : Matrix n n R) (B : Matrix n m R) (V W : Matrix n r R) (k : ℕ)
    (hA : IsUnit A) (hA_hat : IsUnit (Wᵀ * A * V))
    (hsub : blockPosKrylovSubspace (A⁻¹ * E) (A⁻¹ * B) k ≤ LinearMap.range V.mulVecLin) :
    ∀ j < k,
      (A⁻¹ * E) ^ j * (A⁻¹ * B) =
        V * (((Wᵀ * A * V)⁻¹ * (Wᵀ * E * V)) ^ j * ((Wᵀ * A * V)⁻¹ * (Wᵀ * B))) :=
  petrovGalerkin_moment_match_infty A E B V W k hA hA_hat hsub

/-- **Combined extended Krylov moment matching at `s = ∞` and `s = 0`**: when
`blockExtKrylovSubspace E A B k ≤ LinearMap.range V.mulVecLin` and `E`, `A`, `Wᵀ * E * V`, and
`Wᵀ * A * V` are all units, both the expansion moments at `s = ∞` and at `s = 0` match for all
`j < k`. -/
theorem petrovGalerkin_extKrylov_moment_match
    (E A : Matrix n n R) (B : Matrix n m R) (V W : Matrix n r R) (k : ℕ)
    (hE : IsUnit E) (hA : IsUnit A)
    (hE_hat : IsUnit (Wᵀ * E * V)) (hA_hat : IsUnit (Wᵀ * A * V))
    (hsub : blockExtKrylovSubspace E A B k ≤ LinearMap.range V.mulVecLin) :
    ∀ j < k,
      (E⁻¹ * A) ^ j * (E⁻¹ * B) =
        V * (((Wᵀ * E * V)⁻¹ * (Wᵀ * A * V)) ^ j * ((Wᵀ * E * V)⁻¹ * (Wᵀ * B))) ∧
      (A⁻¹ * E) ^ j * (A⁻¹ * B) =
        V * (((Wᵀ * A * V)⁻¹ * (Wᵀ * E * V)) ^ j * ((Wᵀ * A * V)⁻¹ * (Wᵀ * B))) := by
  rw [blockExtKrylovSubspace_le_iff] at hsub
  intro j hj
  exact ⟨petrovGalerkin_moment_match_infty E A B V W k hE hE_hat hsub.1 j hj,
    petrovGalerkin_moment_match_zero E A B V W k hA hA_hat hsub.2 j hj⟩

/-- **Dual extended Krylov moment matching for `(Eᵀ, Aᵀ, Cᵀ)`**: when
`blockExtKrylovSubspace Eᵀ Aᵀ Cᵀ k ≤ LinearMap.range W.mulVecLin` and `E`, `A`, `Wᵀ * E * V`, and
`Wᵀ * A * V` are units, both the dual `s = ∞` and `s = 0` moments match for all `j < k` with
reduced transposed matrices `(Wᵀ * E * V)ᵀ`, `(Wᵀ * A * V)ᵀ`, and `(C * V)ᵀ`. -/
theorem petrovGalerkin_dual_extKrylov_moment_match {p : Type*} [Fintype p]
    (E A : Matrix n n R) (C : Matrix p n R) (V W : Matrix n r R) (k : ℕ)
    (hE : IsUnit E) (hA : IsUnit A)
    (hE_hat : IsUnit (Wᵀ * E * V)) (hA_hat : IsUnit (Wᵀ * A * V))
    (hsub : blockExtKrylovSubspace Eᵀ Aᵀ Cᵀ k ≤ LinearMap.range W.mulVecLin) :
    ∀ j < k,
      ((Eᵀ)⁻¹ * Aᵀ) ^ j * ((Eᵀ)⁻¹ * Cᵀ) =
        W * ((((Wᵀ * E * V)ᵀ)⁻¹ * (Wᵀ * A * V)ᵀ) ^ j * (((Wᵀ * E * V)ᵀ)⁻¹ * (C * V)ᵀ)) ∧
      ((Aᵀ)⁻¹ * Eᵀ) ^ j * ((Aᵀ)⁻¹ * Cᵀ) =
        W * ((((Wᵀ * A * V)ᵀ)⁻¹ * (Wᵀ * E * V)ᵀ) ^ j * (((Wᵀ * A * V)ᵀ)⁻¹ * (C * V)ᵀ)) := by
  have hE_hatT : IsUnit (Vᵀ * Eᵀ * W) := by
    have hEq : Vᵀ * Eᵀ * W = (Wᵀ * E * V)ᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hEq]
    exact isUnit_transpose' hE_hat
  have hA_hatT : IsUnit (Vᵀ * Aᵀ * W) := by
    have hEq : Vᵀ * Aᵀ * W = (Wᵀ * A * V)ᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hEq]
    exact isUnit_transpose' hA_hat
  have h := petrovGalerkin_extKrylov_moment_match
    Eᵀ Aᵀ Cᵀ W V k (isUnit_transpose' hE) (isUnit_transpose' hA)
    hE_hatT hA_hatT hsub
  have hEeq : Vᵀ * Eᵀ * W = (Wᵀ * E * V)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hAeq : Vᵀ * Aᵀ * W = (Wᵀ * A * V)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hCeq : Vᵀ * Cᵀ = (C * V)ᵀ := (transpose_mul C V).symm
  simpa only [hEeq, hAeq, hCeq] using h

/-- **Transfer-function Markov parameter matching at `s = ∞`**: under the hypotheses of
`Matrix.petrovGalerkin_moment_match_infty`, multiplying on the left by `C` matches the full and
reduced Markov blocks `C * (E⁻¹ * A) ^ j * (E⁻¹ * B)` for all `j < k`. -/
theorem petrovGalerkin_markov_match_infty {p : Type*}
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (V W : Matrix n r R) (k : ℕ)
    (hE : IsUnit E) (hE_hat : IsUnit (Wᵀ * E * V))
    (hsub : blockPosKrylovSubspace (E⁻¹ * A) (E⁻¹ * B) k ≤ LinearMap.range V.mulVecLin) :
    ∀ j < k,
      C * ((E⁻¹ * A) ^ j * (E⁻¹ * B)) =
        (C * V) * (((Wᵀ * E * V)⁻¹ * (Wᵀ * A * V)) ^ j * ((Wᵀ * E * V)⁻¹ * (Wᵀ * B))) := by
  intro j hj
  rw [petrovGalerkin_moment_match_infty E A B V W k hE hE_hat hsub j hj]
  simp only [Matrix.mul_assoc]

/-- **Transfer-function Markov parameter matching at `s = 0`**: under the hypotheses of
`Matrix.petrovGalerkin_moment_match_zero`, multiplying on the left by `C` matches the full and
reduced low-frequency Markov blocks `C * (A⁻¹ * E) ^ j * (A⁻¹ * B)` for all `j < k`. -/
theorem petrovGalerkin_markov_match_zero {p : Type*}
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (V W : Matrix n r R) (k : ℕ)
    (hA : IsUnit A) (hA_hat : IsUnit (Wᵀ * A * V))
    (hsub : blockPosKrylovSubspace (A⁻¹ * E) (A⁻¹ * B) k ≤ LinearMap.range V.mulVecLin) :
    ∀ j < k,
      C * ((A⁻¹ * E) ^ j * (A⁻¹ * B)) =
        (C * V) * (((Wᵀ * A * V)⁻¹ * (Wᵀ * E * V)) ^ j * ((Wᵀ * A * V)⁻¹ * (Wᵀ * B))) :=
  petrovGalerkin_markov_match_infty A E B C V W k hA hA_hat hsub

end MomentMatching

end ExtendedKrylov

/-! ### 3. Oblique and Orthogonal Pencil Deflation Operators -/

section PencilDeflation

section CommRingDeflate

variable {n r m R : Type*} [Fintype n] [Fintype r] [DecidableEq r] [CommRing R]

/-- **Right oblique pencil deflation operator**:
`pencilDeflateRight E V W B := B - E * V * (Wᵀ * E * V)⁻¹ * (Wᵀ * B)`, removing the component of
`B` along `range (E * V)` parallel to `ker Wᵀ`. -/
noncomputable def pencilDeflateRight (E : Matrix n n R) (V W : Matrix n r R)
    (B : Matrix n m R) : Matrix n m R :=
  B - E * V * (Wᵀ * E * V)⁻¹ * (Wᵀ * B)

/-- **Left oblique pencil deflation operator**:
`pencilDeflateLeft E V W C := C - (C * V) * (Wᵀ * E * V)⁻¹ * (Wᵀ * E)`, removing the row component
of `C` along `range (Eᵀ * W)` parallel to `ker Vᵀ`. -/
noncomputable def pencilDeflateLeft (E : Matrix n n R) (V W : Matrix n r R)
    (C : Matrix m n R) : Matrix m n R :=
  C - (C * V) * (Wᵀ * E * V)⁻¹ * (Wᵀ * E)

/-- Definitional expansion of `Matrix.pencilDeflateRight`. -/
theorem pencilDeflateRight_def (E : Matrix n n R) (V W : Matrix n r R) (B : Matrix n m R) :
    pencilDeflateRight E V W B = B - E * V * (Wᵀ * E * V)⁻¹ * (Wᵀ * B) :=
  rfl

/-- Definitional expansion of `Matrix.pencilDeflateLeft`. -/
theorem pencilDeflateLeft_def (E : Matrix n n R) (V W : Matrix n r R) (C : Matrix m n R) :
    pencilDeflateLeft E V W C = C - (C * V) * (Wᵀ * E * V)⁻¹ * (Wᵀ * E) :=
  rfl

/-- Right pencil deflation maps `0` to `0`. -/
@[simp, grind =]
theorem pencilDeflateRight_zero (E : Matrix n n R) (V W : Matrix n r R) :
    pencilDeflateRight E V W (0 : Matrix n m R) = 0 := by
  simp [pencilDeflateRight_def]

/-- Left pencil deflation maps `0` to `0`. -/
@[simp, grind =]
theorem pencilDeflateLeft_zero (E : Matrix n n R) (V W : Matrix n r R) :
    pencilDeflateLeft E V W (0 : Matrix m n R) = 0 := by
  simp [pencilDeflateLeft_def]

/-- Additivity of `Matrix.pencilDeflateRight`. -/
theorem pencilDeflateRight_add (E : Matrix n n R) (V W : Matrix n r R)
    (B₁ B₂ : Matrix n m R) :
    pencilDeflateRight E V W (B₁ + B₂) =
      pencilDeflateRight E V W B₁ + pencilDeflateRight E V W B₂ := by
  simp only [pencilDeflateRight_def, Matrix.mul_add]
  abel

/-- Subtraction compatibility of `Matrix.pencilDeflateRight`. -/
theorem pencilDeflateRight_sub (E : Matrix n n R) (V W : Matrix n r R)
    (B₁ B₂ : Matrix n m R) :
    pencilDeflateRight E V W (B₁ - B₂) =
      pencilDeflateRight E V W B₁ - pencilDeflateRight E V W B₂ := by
  simp only [pencilDeflateRight_def, Matrix.mul_sub]
  abel

/-- Scalar compatibility of `Matrix.pencilDeflateRight`. -/
theorem pencilDeflateRight_smul (E : Matrix n n R) (V W : Matrix n r R)
    (c : R) (B : Matrix n m R) :
    pencilDeflateRight E V W (c • B) = c • pencilDeflateRight E V W B := by
  simp only [pencilDeflateRight_def, Matrix.mul_smul, smul_sub]

/-- Additivity of `Matrix.pencilDeflateLeft`. -/
theorem pencilDeflateLeft_add (E : Matrix n n R) (V W : Matrix n r R)
    (C₁ C₂ : Matrix m n R) :
    pencilDeflateLeft E V W (C₁ + C₂) =
      pencilDeflateLeft E V W C₁ + pencilDeflateLeft E V W C₂ := by
  simp only [pencilDeflateLeft_def, Matrix.add_mul]
  abel

/-- Subtraction compatibility of `Matrix.pencilDeflateLeft`. -/
theorem pencilDeflateLeft_sub (E : Matrix n n R) (V W : Matrix n r R)
    (C₁ C₂ : Matrix m n R) :
    pencilDeflateLeft E V W (C₁ - C₂) =
      pencilDeflateLeft E V W C₁ - pencilDeflateLeft E V W C₂ := by
  simp only [pencilDeflateLeft_def, Matrix.sub_mul]
  abel

/-- Scalar compatibility of `Matrix.pencilDeflateLeft`. -/
theorem pencilDeflateLeft_smul (E : Matrix n n R) (V W : Matrix n r R)
    (c : R) (C : Matrix m n R) :
    pencilDeflateLeft E V W (c • C) = c • pencilDeflateLeft E V W C := by
  simp only [pencilDeflateLeft_def, Matrix.smul_mul, smul_sub]

/-- Transpose duality between right and left pencil deflation:
`(pencilDeflateRight E V W B)ᵀ = pencilDeflateLeft Eᵀ W V Bᵀ`. -/
theorem transpose_pencilDeflateRight (E : Matrix n n R) (V W : Matrix n r R)
    (B : Matrix n m R) :
    (pencilDeflateRight E V W B)ᵀ = pencilDeflateLeft Eᵀ W V Bᵀ := by
  simp only [pencilDeflateRight_def, pencilDeflateLeft_def, transpose_sub, transpose_mul,
    transpose_nonsing_inv, transpose_transpose, Matrix.mul_assoc]

/-- Transpose duality between left and right pencil deflation:
`(pencilDeflateLeft E V W C)ᵀ = pencilDeflateRight Eᵀ W V Cᵀ`. -/
theorem transpose_pencilDeflateLeft (E : Matrix n n R) (V W : Matrix n r R)
    (C : Matrix m n R) :
    (pencilDeflateLeft E V W C)ᵀ = pencilDeflateRight Eᵀ W V Cᵀ := by
  have h := congrArg Matrix.transpose (transpose_pencilDeflateRight Eᵀ W V Cᵀ)
  simpa only [transpose_transpose] using h.symm

/-- **Oblique orthogonality of right deflation**: when `IsUnit (Wᵀ * E * V)`,
`Wᵀ * pencilDeflateRight E V W B = 0`. -/
theorem transpose_mul_pencilDeflateRight_eq_zero
    (E : Matrix n n R) (V W : Matrix n r R) (B : Matrix n m R)
    (hunit : IsUnit (Wᵀ * E * V)) :
    Wᵀ * pencilDeflateRight E V W B = 0 := by
  rw [pencilDeflateRight_def, Matrix.mul_sub]
  have hterm : Wᵀ * (E * V * (Wᵀ * E * V)⁻¹ * (Wᵀ * B)) = Wᵀ * B := by
    calc
      Wᵀ * (E * V * (Wᵀ * E * V)⁻¹ * (Wᵀ * B))
          = (Wᵀ * E * V) * ((Wᵀ * E * V)⁻¹ * (Wᵀ * B)) := by
            simp only [Matrix.mul_assoc]
      _ = Wᵀ * B := mul_inv_mul_cancel_left hunit (Wᵀ * B)
  rw [hterm, sub_self]

/-- **Oblique orthogonality of left deflation**: when `IsUnit (Wᵀ * E * V)`,
`pencilDeflateLeft E V W C * V = 0`. -/
theorem pencilDeflateLeft_mul_eq_zero
    (E : Matrix n n R) (V W : Matrix n r R) (C : Matrix m n R)
    (hunit : IsUnit (Wᵀ * E * V)) :
    pencilDeflateLeft E V W C * V = 0 := by
  have hunitT : IsUnit (Vᵀ * Eᵀ * W) := by
    have hEq : Vᵀ * Eᵀ * W = (Wᵀ * E * V)ᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hEq]
    exact isUnit_transpose' hunit
  have hT := transpose_mul_pencilDeflateRight_eq_zero Eᵀ W V Cᵀ hunitT
  have hT' : (pencilDeflateLeft E V W C * V)ᵀ = 0 := by
    rw [transpose_mul, transpose_pencilDeflateLeft]
    exact hT
  calc
    pencilDeflateLeft E V W C * V
        = ((pencilDeflateLeft E V W C * V)ᵀ)ᵀ := (transpose_transpose _).symm
    _ = 0 := by rw [hT', transpose_zero]

/-- **Idempotence of right pencil deflation**: when `IsUnit (Wᵀ * E * V)`,
`pencilDeflateRight E V W (pencilDeflateRight E V W B) = pencilDeflateRight E V W B`. -/
theorem pencilDeflateRight_idem
    (E : Matrix n n R) (V W : Matrix n r R) (B : Matrix n m R)
    (hunit : IsUnit (Wᵀ * E * V)) :
    pencilDeflateRight E V W (pencilDeflateRight E V W B) = pencilDeflateRight E V W B := by
  rw [pencilDeflateRight_def E V W (pencilDeflateRight E V W B),
    transpose_mul_pencilDeflateRight_eq_zero E V W B hunit, Matrix.mul_zero, sub_zero]

/-- **Idempotence of left pencil deflation**: when `IsUnit (Wᵀ * E * V)`,
`pencilDeflateLeft E V W (pencilDeflateLeft E V W C) = pencilDeflateLeft E V W C`. -/
theorem pencilDeflateLeft_idem
    (E : Matrix n n R) (V W : Matrix n r R) (C : Matrix m n R)
    (hunit : IsUnit (Wᵀ * E * V)) :
    pencilDeflateLeft E V W (pencilDeflateLeft E V W C) = pencilDeflateLeft E V W C := by
  rw [pencilDeflateLeft_def E V W (pencilDeflateLeft E V W C)]
  have hassoc : (pencilDeflateLeft E V W C * V) * (Wᵀ * E * V)⁻¹ * (Wᵀ * E) = 0 := by
    rw [pencilDeflateLeft_mul_eq_zero E V W C hunit, Matrix.zero_mul, Matrix.zero_mul]
  rw [hassoc, sub_zero]

/-- Right pencil deflation annihilates any matrix `E * V * Z` factored through `E * V`. -/
theorem pencilDeflateRight_mul_eq_zero
    (E : Matrix n n R) (V W : Matrix n r R) (Z : Matrix r m R)
    (hunit : IsUnit (Wᵀ * E * V)) :
    pencilDeflateRight E V W (E * V * Z) = 0 := by
  rw [pencilDeflateRight_def]
  have hterm : E * V * (Wᵀ * E * V)⁻¹ * (Wᵀ * (E * V * Z)) = E * V * Z := by
    calc
      E * V * (Wᵀ * E * V)⁻¹ * (Wᵀ * (E * V * Z))
          = E * V * ((Wᵀ * E * V)⁻¹ * ((Wᵀ * E * V) * Z)) := by
            simp only [Matrix.mul_assoc]
      _ = E * V * Z := by rw [inv_mul_mul_cancel_left hunit Z]
  rw [hterm, sub_self]

/-- Left pencil deflation annihilates any matrix `Z * (Wᵀ * E)` factored through `Wᵀ * E`. -/
theorem pencilDeflateLeft_mul_transpose_eq_zero
    (E : Matrix n n R) (V W : Matrix n r R) (Z : Matrix m r R)
    (hunit : IsUnit (Wᵀ * E * V)) :
    pencilDeflateLeft E V W (Z * (Wᵀ * E)) = 0 := by
  rw [pencilDeflateLeft_def]
  have hterm : (Z * (Wᵀ * E) * V) * (Wᵀ * E * V)⁻¹ * (Wᵀ * E) = Z * (Wᵀ * E) := by
    calc
      (Z * (Wᵀ * E) * V) * (Wᵀ * E * V)⁻¹ * (Wᵀ * E)
          = Z * ((Wᵀ * E * V) * (Wᵀ * E * V)⁻¹) * (Wᵀ * E) := by
            simp only [Matrix.mul_assoc]
      _ = Z * (Wᵀ * E) := by
            rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hunit), Matrix.mul_one]
  rw [hterm, sub_self]

end CommRingDeflate

section OrthogonalReduction

/-- **Orthonormal-column range recovery**: if `Q : Matrix m n R` has orthonormal columns
(`Q.IsOrthonormalCols`, i.e., `Qᵀ * Q = 1`) and
`LinearMap.range M.mulVecLin ≤ LinearMap.range Q.mulVecLin`, then `M = Q * (Qᵀ * M)`. -/
theorem eq_mul_transpose_mul_of_isOrthonormalCols_of_range_le
    {m n p R : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n] [CommSemiring R]
    {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) {M : Matrix m p R}
    (hrange : LinearMap.range M.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    M = Q * (Qᵀ * M) := by
  obtain ⟨Z, rfl⟩ := exists_eq_mul_of_range_le hrange
  rw [hQ.transpose_mul_of_eq_mul rfl]

/-- **Unitary-column range recovery**: if `Q : Matrix m n 𝕜` has unitary columns
(`Q.IsUnitaryCols`, i.e., `Qᴴ * Q = 1`) and
`LinearMap.range M.mulVecLin ≤ LinearMap.range Q.mulVecLin`, then `M = Q * (Qᴴ * M)`. -/
theorem eq_mul_conjTranspose_mul_of_isUnitaryCols_of_range_le
    {m n p 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    [CommSemiring 𝕜] [StarRing 𝕜]
    {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryCols) {M : Matrix m p 𝕜}
    (hrange : LinearMap.range M.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    M = Q * (Qᴴ * M) := by
  obtain ⟨Z, rfl⟩ := exists_eq_mul_of_range_le hrange
  rw [hQ.conjTranspose_mul_of_eq_mul rfl]

variable {n r m R : Type*} [Fintype n] [Fintype r]
  [DecidableEq n] [DecidableEq r] [CommRing R]

/-- **Orthogonal-projector reduction of right pencil deflation**: if `W.IsOrthonormalCols`,
`LinearMap.range (E * V).mulVecLin ≤ LinearMap.range W.mulVecLin`, and `IsUnit (Wᵀ * E * V)`,
then `E * V = W * (Wᵀ * E * V)` and `pencilDeflateRight E V W B = (1 - W * Wᵀ) * B`. -/
theorem pencilDeflateRight_eq_one_sub_mul_transpose
    (E : Matrix n n R) (V W : Matrix n r R) (B : Matrix n m R)
    (hW : W.IsOrthonormalCols)
    (hrange : LinearMap.range (E * V).mulVecLin ≤ LinearMap.range W.mulVecLin)
    (hunit : IsUnit (Wᵀ * E * V)) :
    pencilDeflateRight E V W B = (1 - W * Wᵀ) * B := by
  have hEV : E * V = W * (Wᵀ * E * V) := by
    simpa only [Matrix.mul_assoc] using
      eq_mul_transpose_mul_of_isOrthonormalCols_of_range_le hW hrange
  rw [pencilDeflateRight_def, hEV]
  have hterm : W * (Wᵀ * E * V) * (Wᵀ * E * V)⁻¹ * (Wᵀ * B) = (W * Wᵀ) * B := by
    calc
      W * (Wᵀ * E * V) * (Wᵀ * E * V)⁻¹ * (Wᵀ * B)
          = W * ((Wᵀ * E * V) * (Wᵀ * E * V)⁻¹) * (Wᵀ * B) := by
            simp only [Matrix.mul_assoc]
      _ = (W * Wᵀ) * B := by
            rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hunit), Matrix.mul_one,
              Matrix.mul_assoc]
  rw [hterm, Matrix.sub_mul, Matrix.one_mul]

/-- **Orthogonal-projector reduction of left pencil deflation**: if `V.IsOrthonormalCols`,
`LinearMap.range (Eᵀ * W).mulVecLin ≤ LinearMap.range V.mulVecLin`, and `IsUnit (Wᵀ * E * V)`,
then `pencilDeflateLeft E V W C = C * (1 - V * Vᵀ)`. -/
theorem pencilDeflateLeft_eq_mul_one_sub_mul_transpose
    (E : Matrix n n R) (V W : Matrix n r R) (C : Matrix m n R)
    (hV : V.IsOrthonormalCols)
    (hrange : LinearMap.range (Eᵀ * W).mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hunit : IsUnit (Wᵀ * E * V)) :
    pencilDeflateLeft E V W C = C * (1 - V * Vᵀ) := by
  have hunitT : IsUnit (Vᵀ * Eᵀ * W) := by
    have hEq : Vᵀ * Eᵀ * W = (Wᵀ * E * V)ᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hEq]
    exact isUnit_transpose' hunit
  have hR := pencilDeflateRight_eq_one_sub_mul_transpose Eᵀ W V Cᵀ hV hrange hunitT
  have hT : (pencilDeflateLeft E V W C)ᵀ = ((1 - V * Vᵀ) * Cᵀ) := by
    rw [transpose_pencilDeflateLeft]
    exact hR
  calc
    pencilDeflateLeft E V W C
        = ((pencilDeflateLeft E V W C)ᵀ)ᵀ := (transpose_transpose _).symm
    _ = ((1 - V * Vᵀ) * Cᵀ)ᵀ := by rw [hT]
    _ = C * (1 - V * Vᵀ) := by
          simp only [transpose_mul, transpose_sub, transpose_one, transpose_transpose]

end OrthogonalReduction

end PencilDeflation

/-! ### 4. Concrete `[Nontrivial]` `Fin 2` Witnesses -/

section Witnesses

private lemma isUnit_diagonal_fin_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (diagonal ![a, b]) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
  exact (mul_ne_zero ha hb).isUnit

private lemma inv_diagonal_fin_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha, hb]

/-- **Positive `Fin 2` witness** (reduced order `Fin 1`): for the non-identity descriptor pencil
`E = diagonal ![2, 1]`, `A = diagonal ![1, 3]` with `V = W = e₀`, `B = e₀`, `C = e₀ᵀ`, and
shift `s = 5`:
1. `E`, `A`, `s • E - A`, and their projected `1 × 1` reductions are all invertible.
2. Tangential resolvent and transfer-function interpolation hold (`H(5) d = H_hat(5) d`).
3. The order-`3` block extended Krylov subspace is contained in `range V`, and all `s = ∞` and
   `s = 0` moments match for `j < 3`.
4. Right pencil deflation on `B_def = 1` satisfies `Wᵀ * B_perp = 0`,
   `B_perp = (1 - W * Wᵀ) * B_def`, and `B_perp ≠ 0`. -/
theorem petrovGalerkin_rational_extKrylov_deflation_witness_fin_two :
    let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let W : Matrix (Fin 2) (Fin 1) ℝ := V
    let s : ℝ := 5
    let d : Fin 1 → ℝ := ![1]
    let B_def : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B_perp := pencilDeflateRight E V W B_def
    IsUnit E ∧ IsUnit A ∧ IsUnit (Wᵀ * E * V) ∧ IsUnit (Wᵀ * A * V) ∧
      IsUnit (s • E - A) ∧ IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V) ∧
      (s • E - A)⁻¹ *ᵥ (B *ᵥ d) =
        V *ᵥ ((s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ d)) ∧
      pencilTransfer E A B C s *ᵥ d =
        pencilTransfer (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) s *ᵥ d ∧
      blockExtKrylovSubspace E A B 3 ≤ LinearMap.range V.mulVecLin ∧
      (∀ j < 3,
        (E⁻¹ * A) ^ j * (E⁻¹ * B) =
          V * (((Wᵀ * E * V)⁻¹ * (Wᵀ * A * V)) ^ j * ((Wᵀ * E * V)⁻¹ * (Wᵀ * B))) ∧
        (A⁻¹ * E) ^ j * (A⁻¹ * B) =
          V * (((Wᵀ * A * V)⁻¹ * (Wᵀ * E * V)) ^ j * ((Wᵀ * A * V)⁻¹ * (Wᵀ * B)))) ∧
      (Wᵀ * B_perp = 0 ∧ B_perp = (1 - W * Wᵀ) * B_def ∧ B_perp ≠ 0) := by
  intro E A B C V W s d B_def B_perp
  have hE : IsUnit E := isUnit_diagonal_fin_two (by norm_num) (by norm_num)
  have hA : IsUnit A := isUnit_diagonal_fin_two (by norm_num) (by norm_num)
  have hE_hat_eq : Wᵀ * E * V = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [E, V, W, Matrix.mul_apply]
  have hA_hat_eq : Wᵀ * A * V = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [A, V, W, Matrix.mul_apply]
  have hE_hat : IsUnit (Wᵀ * E * V) := by
    rw [hE_hat_eq, isUnit_iff_isUnit_det]; norm_num
  have hA_hat : IsUnit (Wᵀ * A * V) := by
    rw [hA_hat_eq]; exact isUnit_one
  have hs_full_eq : s • E - A = diagonal ![9, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, A, s] <;> norm_num
  have hs_full : IsUnit (s • E - A) := by
    rw [hs_full_eq]; exact isUnit_diagonal_fin_two (by norm_num) (by norm_num)
  have hs_red : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V) := by
    have hEq : s • (Wᵀ * E * V) - Wᵀ * A * V = Matrix.of fun _ _ ↦ (9 : ℝ) := by
      rw [hE_hat_eq, hA_hat_eq]; ext i j; fin_cases i; fin_cases j; simp [s]; norm_num
    rw [hEq, isUnit_iff_isUnit_det]; norm_num
  have hEinv : E⁻¹ = diagonal ![(2 : ℝ)⁻¹, 1] := by
    simpa [E] using inv_diagonal_fin_two (a := 2) (b := 1) (by norm_num) (by norm_num)
  have hAinv : A⁻¹ = diagonal ![(1 : ℝ), 3⁻¹] := by
    simpa [A] using inv_diagonal_fin_two (a := 1) (b := 3) (by norm_num) (by norm_num)
  have hEA_pow : ∀ j : ℕ, (E⁻¹ * A) ^ j * (E⁻¹ * B) =
      Matrix.of fun i _ ↦ if i = 0 then ((2 : ℝ)⁻¹) ^ (j + 1) else 0 := by
    intro j
    have hEA : E⁻¹ * A = diagonal ![(2 : ℝ)⁻¹, 3] := by
      rw [hEinv]; ext i l; fin_cases i <;> fin_cases l <;> simp [A, Matrix.mul_apply]
    have hEB : E⁻¹ * B = Matrix.of fun i _ ↦ if i = 0 then (2 : ℝ)⁻¹ else 0 := by
      rw [hEinv]; ext i l; fin_cases i <;> fin_cases l <;> simp [B, Matrix.mul_apply]
    rw [hEA, diagonal_pow, hEB]
    ext i l; fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, pow_succ]
  have hAE_pow : ∀ j : ℕ, (A⁻¹ * E) ^ j * (A⁻¹ * B) =
      Matrix.of fun i _ ↦ if i = 0 then (2 : ℝ) ^ j else 0 := by
    intro j
    have hAE : A⁻¹ * E = diagonal ![(2 : ℝ), 3⁻¹] := by
      rw [hAinv]; ext i l; fin_cases i <;> fin_cases l <;> simp [E, Matrix.mul_apply]
    have hAB : A⁻¹ * B = B := by
      rw [hAinv]; ext i l; fin_cases i <;> fin_cases l <;> simp [B, Matrix.mul_apply]
    rw [hAE, diagonal_pow, hAB]
    ext i l; fin_cases i <;> fin_cases l <;> simp [B, Matrix.mul_apply]
  have hsub : blockExtKrylovSubspace E A B 3 ≤ LinearMap.range V.mulVecLin := by
    rw [blockExtKrylovSubspace_le_iff, blockPosKrylovSubspace_le_iff, blockPosKrylovSubspace_le_iff]
    constructor
    · rintro j _ _ ⟨u, rfl⟩
      refine ⟨![((2 : ℝ)⁻¹) ^ (j + 1) * u 0], ?_⟩
      rw [hEA_pow j]; ext i; fin_cases i <;> simp [V, mulVec, dotProduct]
    · rintro j _ _ ⟨u, rfl⟩
      refine ⟨![(2 : ℝ) ^ j * u 0], ?_⟩
      rw [hAE_pow j]; ext i; fin_cases i <;> simp [V, mulVec, dotProduct]
  have hres_range : (s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin := by
    have hs_inv : (s • E - A)⁻¹ = diagonal ![(9 : ℝ)⁻¹, 2⁻¹] := by
      rw [hs_full_eq]; exact inv_diagonal_fin_two (by norm_num) (by norm_num)
    refine ⟨![(9 : ℝ)⁻¹], ?_⟩
    rw [hs_inv]; ext i; fin_cases i <;> simp [V, B, d, mulVec, dotProduct]
  have hW : W.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [W, V, Matrix.mul_apply]
  have hEV_range : LinearMap.range (E * V).mulVecLin ≤ LinearMap.range W.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    refine ⟨![2 * u 0], ?_⟩
    ext i; fin_cases i <;> simp [E, V, W, mulVec, dotProduct]
  have hB_perp_ne : B_perp ≠ 0 := by
    have hred_eq := pencilDeflateRight_eq_one_sub_mul_transpose E V W B_def hW hEV_range hE_hat
    intro hzero
    have h11 := congrFun (congrFun (hred_eq.symm.trans hzero) 1) 1
    simp [B_def, W, V, Matrix.mul_apply] at h11
  refine ⟨hE, hA, hE_hat, hA_hat, hs_full, hs_red,
    petrovGalerkin_resolvent_tangential_interp E A B V W s d hs_full hs_red hres_range,
    petrovGalerkin_pencilTransfer_tangential_interp E A B C V W s d hs_full hs_red hres_range,
    hsub,
    petrovGalerkin_extKrylov_moment_match E A B V W 3 hE hA hE_hat hA_hat hsub,
    ⟨transpose_mul_pencilDeflateRight_eq_zero E V W B_def hE_hat,
      pencilDeflateRight_eq_one_sub_mul_transpose E V W B_def hW hEV_range hE_hat,
      hB_perp_ne⟩⟩

/-- **Negative `Fin 2` sharpness witness**: with `E = diagonal ![2, 1]`, `A = diagonal ![1, 3]`,
`V = W = e₀`, `B = e₁`, `C = e₁ᵀ`, and `s = 1`, both `s • E - A` and `s • (Wᵀ * E * V) - Wᵀ * A * V`
are invertible, yet `(s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∉ LinearMap.range V.mulVecLin` and both resolvent
interpolation and transfer-function interpolation fail. -/
theorem not_petrovGalerkin_tangential_interp_witness_fin_two :
    let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let W : Matrix (Fin 2) (Fin 1) ℝ := V
    let s : ℝ := 1
    let d : Fin 1 → ℝ := ![1]
    IsUnit (s • E - A) ∧
      IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V) ∧
      (s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∉ LinearMap.range V.mulVecLin ∧
      (s • E - A)⁻¹ *ᵥ (B *ᵥ d) ≠
        V *ᵥ ((s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ d)) ∧
      pencilTransfer E A B C s *ᵥ d ≠
        pencilTransfer (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) s *ᵥ d := by
  intro E A B C V W s d
  have hs_full_eq : s • E - A = diagonal ![1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, A, s] <;> norm_num
  have hs_full : IsUnit (s • E - A) := by
    rw [hs_full_eq]; exact isUnit_diagonal_fin_two (by norm_num) (by norm_num)
  have hs_red : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V) := by
    have hEq : s • (Wᵀ * E * V) - Wᵀ * A * V = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [E, A, V, W, s, Matrix.mul_apply]; norm_num
    rw [hEq]; exact isUnit_one
  have hs_inv : (s • E - A)⁻¹ = diagonal ![(1 : ℝ), (-2 : ℝ)⁻¹] := by
    rw [hs_full_eq]
    simpa using inv_diagonal_fin_two (a := 1) (b := -2) (by norm_num) (by norm_num)
  have hWB : Wᵀ * B = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [W, V, B, Matrix.mul_apply]
  have hnot_range : (s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∉ LinearMap.range V.mulVecLin := by
    rintro ⟨u, hu⟩
    have h1 := congrFun hu 1
    rw [hs_inv] at h1
    simp [V, B, d, mulVec, dotProduct] at h1
  have hneq_res : (s • E - A)⁻¹ *ᵥ (B *ᵥ d) ≠
      V *ᵥ ((s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ d)) := fun heq ↦
    hnot_range ⟨_, heq.symm⟩
  have hneq_tf : pencilTransfer E A B C s *ᵥ d ≠
      pencilTransfer (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) s *ᵥ d := by
    intro heq
    have h0 := congrFun heq 0
    rw [pencilTransfer_def, pencilTransfer_def, hWB, hs_inv] at h0
    simp [C, B, d, Matrix.mul_apply, mulVec, dotProduct] at h0
  refine ⟨hs_full, hs_red, hnot_range, hneq_res, hneq_tf⟩

end Witnesses

end Matrix
