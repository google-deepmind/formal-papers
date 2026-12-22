module

public import PaperLib.LinearAlgebra.TensorProduct.Einstein.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import PaperLib.LinearAlgebra.TensorProduct.EinsteinProduct.SVD
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Einstein Tensor Spectral Theory, E-SVD, Positivity, and Eigenproblem Reductions

This module develops spectral decompositions, rectangular Einstein singular value decompositions
(E-SVD, factored through `PaperLib.Matrix.exists_einsteinSVD` in
`PaperLib.LinearAlgebra.TensorProduct.EinsteinProduct.SVD`), eigenpair and generalized eigenpair
predicates, tensor square roots, positivity characterizations, reality of symmetric eigenvalues,
mode-weighted congruences, and generalized-to-standard eigenproblem reductions inside
`namespace EinsteinTensor` under standard Lean axioms.

## Main declarations

* `EinsteinTensor.colSlice`, `EinsteinTensor.IsEigenpair`, `EinsteinTensor.IsGenEigenpair`:
  column-block slices, standard and generalized tensor eigenpairs, and unfolding equivalences.
* `EinsteinTensor.spectral`: Einstein tensor spectral theorem `A = U *_M D *_M Uᵀ` for real
  symmetric square tensors with unitary `U`, diagonal `D = diagonal d`, and slice eigenpairs.
* `EinsteinTensor.rectDiagTensor`, `EinsteinTensor.exists_esvd`,
  `EinsteinTensor.colSlice_left_isEigenpair_of_eq_esvd`,
  `EinsteinTensor.colSlice_right_isEigenpair_of_eq_esvd`: general Einstein singular value
  decomposition (E-SVD) and spectral coupling of singular tensors to `X *_N Xᵀ` and `Xᵀ *_M X`.
* `EinsteinTensor.sqrt`, `EinsteinTensor.isPosSemidef_iff_exists_mul_transpose`,
  `EinsteinTensor.isPosDef_iff_exists_invertible_mul_transpose`,
  `EinsteinTensor.isPosSemidef_mul_transpose`, `EinsteinTensor.isPosDef_mul_transpose_iff`,
  `EinsteinTensor.eq_conj_of_isSymmetric_mulVec`,
  `EinsteinTensor.isPosDef_mul_lastModeProd_transpose_iff`: CFC tensor square roots, factorization
  and Gram positivity criteria, reality/sign of complex eigenvalues, and mode-weighted congruences.
* `EinsteinTensor.isGenEigenpair_iff_isEigenpair_mul_inv`,
  `EinsteinTensor.isGenEigenpair_iff_isEigenpair_sqrt`: asymmetric and symmetric-definite reductions
  from generalized to standard tensor eigenvalue problems.
* `EinsteinTensor.twoOneDim`, `EinsteinTensor.twoOneGenA`, `EinsteinTensor.twoOneGenM`,
  `EinsteinTensor.twoOneGenWitness_reduced`: concrete `2 × 1` generalized eigenproblem witness.

## References

* Alaeddine Zahir, Khalide Jbilou, Ahmed Ratnani, *Higher order multi-dimension reduction
  methods via Einstein product*, arXiv:2403.18171 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace EinsteinTensor

open Matrix

/-! ### 1. Column-block slices, eigenpair predicates, and `Ψ`-invertibility equivalences -/

section SlicesAndEigenpairs

variable {m n p : ℕ}

section ColSlice
variable {I : Fin m → ℕ} {K : Fin n → ℕ} {R : Type*}

/-- Column-block slice `X_{:, k}` of `X : Tensor (Fin.append I K) R` obtained by fixing the
trailing multi-index block to `k : MultiIdx K`. -/
def colSlice (X : Tensor (Fin.append I K) R) (k : MultiIdx K) : Tensor I R :=
  fun i ↦ X (multiIdxAppend I K i k)

/-- Definitional expansion of `EinsteinTensor.colSlice`. -/
theorem colSlice_def (X : Tensor (Fin.append I K) R) (k : MultiIdx K) :
    colSlice X k = fun i ↦ X (multiIdxAppend I K i k) := by rfl

/-- Coordinate evaluation of `EinsteinTensor.colSlice`. -/
@[simp, grind =] theorem colSlice_apply (X : Tensor (Fin.append I K) R) (k : MultiIdx K)
    (i : MultiIdx I) : colSlice X k i = X (multiIdxAppend I K i k) := by rfl

/-- For `K = singleDim p`, `frontalSlice X j` agrees with `colSlice X (fun _ ↦ j)`. -/
theorem frontalSlice_eq_colSlice (X : Tensor (Fin.append I (singleDim p)) R) (j : Fin p) :
    frontalSlice X j = colSlice X (fun _ ↦ j) := by
  funext i; simp only [frontalSlice_apply, colSlice_apply]

/-- Column-major vectorization identifies `colSlice X k` with the `(colMajorEquiv K k)`-th column
of `unfoldEquiv R I K X`. -/
theorem colMajorVecEquiv_colSlice [Semiring R] (X : Tensor (Fin.append I K) R)
    (k : MultiIdx K) (q : Fin (∏ r, I r)) :
    colMajorVecEquiv R I (colSlice X k) q = unfoldEquiv R I K X q (colMajorEquiv K k) := by
  simp [colSlice_apply]

/-- Column-block slices of `mul A X` evolve via `mulVec A`. -/
theorem colSlice_mul {J : Fin p → ℕ} [CommSemiring R] (A : Tensor (Fin.append J I) R)
    (X : Tensor (Fin.append I K) R) (k : MultiIdx K) :
    colSlice (mul A X) k = mulVec A (colSlice X k) := by
  funext j; simp [colSlice_apply, mul_apply_multiIdxAppend, mulVec_apply]

/-- Orthonormality of column-block slices when `mul (transpose U) U = id K ℝ`. -/
theorem frobeniusInner_colSlice_of_transpose_mul_eq_id {U : Tensor (Fin.append I K) ℝ}
    (hU : mul (transpose U) U = id K ℝ) (k₁ k₂ : MultiIdx K) :
    frobeniusInner (colSlice U k₁) (colSlice U k₂) = if k₁ = k₂ then 1 else 0 := by
  have hentry := congr_fun hU (multiIdxAppend K K k₁ k₂)
  rw [mul_apply_multiIdxAppend, id_apply_multiIdxAppend] at hentry
  rw [frobeniusInner_def]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hentry
  simp [colSlice_apply, transpose_apply_multiIdxAppend]

/-- Every column-block slice of `U` satisfying `mul (transpose U) U = id K ℝ` is nonzero. -/
theorem colSlice_ne_zero_of_transpose_mul_eq_id {U : Tensor (Fin.append I K) ℝ}
    (hU : mul (transpose U) U = id K ℝ) (k : MultiIdx K) : colSlice U k ≠ 0 := by
  intro h0
  have h1 := frobeniusInner_colSlice_of_transpose_mul_eq_id hU k k
  simp [h0] at h1

end ColSlice

section EigenPredicates
variable {I : Fin m → ℕ}

/-- A pair `(lam, X)` is an *eigenpair* of a real square tensor `A` if `X ≠ 0` and
`mulVec A X = lam • X`. -/
def IsEigenpair (A : Tensor (Fin.append I I) ℝ) (lam : ℝ) (X : Tensor I ℝ) : Prop :=
  X ≠ 0 ∧ mulVec A X = lam • X

/-- Definitional expansion of `EinsteinTensor.IsEigenpair`. -/
theorem isEigenpair_def (A : Tensor (Fin.append I I) ℝ) (lam : ℝ) (X : Tensor I ℝ) :
    IsEigenpair A lam X ↔ X ≠ 0 ∧ mulVec A X = lam • X := Iff.rfl

/-- Simplification equivalence for `EinsteinTensor.IsEigenpair`. -/
@[simp, grind =] theorem isEigenpair_iff {A : Tensor (Fin.append I I) ℝ} {lam : ℝ}
    {X : Tensor I ℝ} : IsEigenpair A lam X ↔ X ≠ 0 ∧ mulVec A X = lam • X := Iff.rfl

/-- `IsEigenpair A lam X` is equivalent to the matrix eigenpair equation on `unfoldEquiv ℝ I I A`
and `colMajorVecEquiv ℝ I X`. -/
theorem isEigenpair_iff_unfoldEquiv (A : Tensor (Fin.append I I) ℝ) (lam : ℝ) (X : Tensor I ℝ) :
    IsEigenpair A lam X ↔
      colMajorVecEquiv ℝ I X ≠ 0 ∧
        unfoldEquiv ℝ I I A *ᵥ colMajorVecEquiv ℝ I X = lam • colMajorVecEquiv ℝ I X := by
  rw [isEigenpair_iff, (colMajorVecEquiv ℝ I).map_ne_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← colMajorVecEquiv_mulVec, ← map_smul, (colMajorVecEquiv ℝ I).injective.eq_iff]

/-- A pair `(lam, X)` is a *generalized eigenpair* of `(A, B)` if `X ≠ 0` and
`mulVec A X = lam • mulVec B X`. -/
def IsGenEigenpair (A B : Tensor (Fin.append I I) ℝ) (lam : ℝ) (X : Tensor I ℝ) : Prop :=
  X ≠ 0 ∧ mulVec A X = lam • mulVec B X

/-- Definitional expansion of `EinsteinTensor.IsGenEigenpair`. -/
theorem isGenEigenpair_def (A B : Tensor (Fin.append I I) ℝ) (lam : ℝ) (X : Tensor I ℝ) :
    IsGenEigenpair A B lam X ↔ X ≠ 0 ∧ mulVec A X = lam • mulVec B X := Iff.rfl

/-- Simplification equivalence for `EinsteinTensor.IsGenEigenpair`. -/
@[simp, grind =] theorem isGenEigenpair_iff {A B : Tensor (Fin.append I I) ℝ} {lam : ℝ}
    {X : Tensor I ℝ} : IsGenEigenpair A B lam X ↔ X ≠ 0 ∧ mulVec A X = lam • mulVec B X := Iff.rfl

/-- `IsGenEigenpair A B lam X` is equivalent to the matrix generalized eigenpair equation on
`unfoldEquiv ℝ I I A` and `unfoldEquiv ℝ I I B`. -/
theorem isGenEigenpair_iff_unfoldEquiv (A B : Tensor (Fin.append I I) ℝ) (lam : ℝ)
    (X : Tensor I ℝ) :
    IsGenEigenpair A B lam X ↔
      colMajorVecEquiv ℝ I X ≠ 0 ∧
        unfoldEquiv ℝ I I A *ᵥ colMajorVecEquiv ℝ I X =
          lam • (unfoldEquiv ℝ I I B *ᵥ colMajorVecEquiv ℝ I X) := by
  rw [isGenEigenpair_iff, (colMajorVecEquiv ℝ I).map_ne_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← colMajorVecEquiv_mulVec, ← colMajorVecEquiv_mulVec, ← map_smul,
    (colMajorVecEquiv ℝ I).injective.eq_iff]

/-- Standard eigenpairs coincide with generalized eigenpairs for `(A, id I ℝ)`. -/
theorem isEigenpair_iff_isGenEigenpair_id (A : Tensor (Fin.append I I) ℝ) (lam : ℝ)
    (X : Tensor I ℝ) : IsEigenpair A lam X ↔ IsGenEigenpair A (id I ℝ) lam X := by
  simp only [isEigenpair_iff, isGenEigenpair_iff, mulVec_id]

end EigenPredicates

section PsiInvertibilityEquivs

/-- Over any commutative semiring `R`, left `Ψ`-invertibility of `A` is equivalent to right
`Ψ`-invertibility of `transpose A`. -/
theorem isLeftPsiInvertible_iff_isRightPsiInvertible_transpose {I : Fin m → ℕ} {K : Fin n → ℕ}
    {R : Type*} [CommSemiring R] (A : Tensor (Fin.append I K) R) :
    IsLeftPsiInvertible A ↔ IsRightPsiInvertible (transpose A) := by
  rw [isLeftPsiInvertible_iff, isRightPsiInvertible_iff, unfoldEquiv_transpose]
  constructor
  · rintro ⟨L, hL⟩; refine ⟨Lᵀ, ?_⟩
    simpa [Matrix.transpose_mul] using congr_arg Matrix.transpose hL
  · rintro ⟨B, hB⟩; refine ⟨Bᵀ, ?_⟩
    simpa [Matrix.transpose_mul] using congr_arg Matrix.transpose hB

/-- Over `ℝ`, right `Ψ`-invertibility of `X` is equivalent to injectivity of `mulVec (transpose X)`
(trivial kernel of `Ψ(X)ᵀ`). -/
theorem isRightPsiInvertible_iff_transpose_mulVec_injective {I : Fin m → ℕ} {K : Fin n → ℕ}
    (X : Tensor (Fin.append I K) ℝ) :
    IsRightPsiInvertible X ↔ Function.Injective (mulVec (transpose X)) := by
  rw [isRightPsiInvertible_iff]
  constructor
  · rintro ⟨B, hB⟩ y₁ y₂ hy
    have hv := congr_arg (colMajorVecEquiv ℝ K) hy
    rw [colMajorVecEquiv_mulVec, colMajorVecEquiv_mulVec, unfoldEquiv_transpose] at hv
    have hmul := congr_arg (Bᵀ *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hB,
      Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    exact (colMajorVecEquiv ℝ I).injective hmul
  · intro hinj
    let A := unfoldEquiv ℝ I K X
    have hker : ∀ v : Fin (∏ r, I r) → ℝ, Aᵀ *ᵥ v = 0 → v = 0 := fun v hv ↦ by
      have hy : mulVec (transpose X) ((colMajorVecEquiv ℝ I).symm v) = mulVec (transpose X) 0 := by
        apply (colMajorVecEquiv ℝ K).injective
        simpa [A, unfoldEquiv_transpose, colMajorVecEquiv_mulVec] using hv
      simpa using congr_arg (colMajorVecEquiv ℝ I) (hinj hy)
    have hpd : (A * Aᵀ).PosDef := by
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      · have hne : Aᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv (hker v h0)
        have hdot : star v ⬝ᵥ ((A * Aᵀ) *ᵥ v) = star (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, star_trivial,
            star_trivial]
        rw [hdot]; exact dotProduct_self_star_pos_iff.mpr (by simpa using hne)
    have hdet : IsUnit (A * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
    exact ⟨Aᵀ * (A * Aᵀ)⁻¹, by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]⟩

/-- Over `ℝ`, right `Ψ`-invertibility of `X` is equivalent to surjectivity of `mulVec X`. -/
theorem isRightPsiInvertible_iff_mulVec_surjective {I : Fin m → ℕ} {K : Fin n → ℕ}
    (X : Tensor (Fin.append I K) ℝ) :
    IsRightPsiInvertible X ↔ Function.Surjective (mulVec X) := by
  rw [isRightPsiInvertible_iff]
  constructor
  · rintro ⟨B, hB⟩ y
    refine ⟨(colMajorVecEquiv ℝ K).symm (B *ᵥ colMajorVecEquiv ℝ I y), ?_⟩
    apply (colMajorVecEquiv ℝ I).injective
    rw [colMajorVecEquiv_mulVec, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hB,
      Matrix.one_mulVec]
  · intro hsurj
    let A := unfoldEquiv ℝ I K X
    have hAsurj : Function.Surjective A.mulVec := fun v ↦ by
      obtain ⟨w, hw⟩ := hsurj ((colMajorVecEquiv ℝ I).symm v)
      refine ⟨colMajorVecEquiv ℝ K w, ?_⟩
      simpa [A, colMajorVecEquiv_mulVec] using congr_arg (colMajorVecEquiv ℝ I) hw
    choose col hcol using fun j : Fin (∏ r, I r) ↦ hAsurj (Pi.single j 1)
    refine ⟨Matrix.of fun k j ↦ col j k, ?_⟩
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [A] at hcol
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using congr_fun (hcol j) i

end PsiInvertibilityEquivs

end SlicesAndEigenpairs

/-! ### 2. Einstein Tensor Spectral Theorem -/

section SpectralTheorem

/-- **Einstein Tensor Spectral Theorem.** Every real square symmetric tensor `A` factors as
`U *_m diagonal d *_m Uᵀ` (equivalently `Uᵀ *_m A *_m U = diagonal d`) with unitary `U`, where
`d i` are the eigenvalues of `unfoldEquiv ℝ I I A` and the column-block slices `colSlice U i`
form an orthonormal system of eigen-tensors of `A`. -/
theorem spectral {m : ℕ} {I : Fin m → ℕ} {A : Tensor (Fin.append I I) ℝ} (hA : IsSymmetric A) :
    ∃ (U : Tensor (Fin.append I I) ℝ) (d : MultiIdx I → ℝ),
      IsUnitary U ∧
      A = mul (mul U (diagonal d)) (transpose U) ∧
      mul (mul (transpose U) A) U = diagonal d ∧
      (∀ i : MultiIdx I, IsEigenpair A (d i) (colSlice U i)) ∧
      (∀ i i' : MultiIdx I,
        frobeniusInner (colSlice U i) (colSlice U i') = if i = i' then 1 else 0) ∧
      (∀ i : MultiIdx I,
        d i = ((isSymmetric_iff_isHermitian_unfoldEquiv A).mp hA).eigenvalues
          (colMajorEquiv I i)) := by
  let hAH := (isSymmetric_iff_isHermitian_unfoldEquiv A).mp hA
  let Umat : unitaryGroup (Fin (∏ r, I r)) ℝ := hAH.eigenvectorUnitary
  let U : Tensor (Fin.append I I) ℝ := (unfoldEquiv ℝ I I).symm Umat
  let d : MultiIdx I → ℝ := fun i ↦ hAH.eigenvalues (colMajorEquiv I i)
  have hU : IsUnitary U := by
    rw [isUnitary_iff_mem_unitaryGroup, LinearEquiv.apply_symm_apply]; exact Umat.property
  have hspec : unfoldEquiv ℝ I I A =
      (Umat : Matrix (Fin (∏ r, I r)) (Fin (∏ r, I r)) ℝ) *
        Matrix.diagonal (d ∘ (colMajorEquiv I).symm) *
        (Umat : Matrix (Fin (∏ r, I r)) (Fin (∏ r, I r)) ℝ)ᵀ := by
    simpa [d, Umat, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hAH.spectral_theorem
  have hfac : A = mul (mul U (diagonal d)) (transpose U) := by
    apply (unfoldEquiv ℝ I I).injective
    simpa [U, unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_diagonal] using hspec
  have hdiag : mul (mul (transpose U) A) U = diagonal d := by
    calc mul (mul (transpose U) A) U
        = mul (mul (transpose U) (mul (mul U (diagonal d)) (transpose U))) U := by rw [← hfac]
      _ = mul (mul (mul (transpose U) U) (diagonal d)) (mul (transpose U) U) := by
          simp only [mul_assoc]
      _ = diagonal d := by rw [(isUnitary_iff.mp hU).1, id_mul, mul_id]
  have heig : ∀ i : MultiIdx I, IsEigenpair A (d i) (colSlice U i) := fun i ↦ by
    refine ⟨colSlice_ne_zero_of_transpose_mul_eq_id (isUnitary_iff.mp hU).1 i, ?_⟩
    have hAU : mul A U = mul U (diagonal d) := by
      calc mul A U = mul (mul (mul U (diagonal d)) (transpose U)) U := by rw [← hfac]
        _ = mul (mul U (diagonal d)) (mul (transpose U) U) := by simp only [mul_assoc]
        _ = mul U (diagonal d) := by rw [(isUnitary_iff.mp hU).1, mul_id]
    have hslice := congr_arg (fun T ↦ colSlice T i) hAU
    rw [colSlice_mul] at hslice
    refine hslice.trans ?_
    funext i'
    rw [colSlice_apply, mul_apply_multiIdxAppend]
    rw [Finset.sum_eq_single i
      (fun k _ hk ↦ by simp [diagonal_apply_multiIdxAppend, hk])
      (fun hm ↦ False.elim (hm (Finset.mem_univ i)))]
    simp only [diagonal_apply_multiIdxAppend, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      colSlice_apply, mul_comm]
  exact ⟨U, d, hU, hfac, hdiag, heig,
    frobeniusInner_colSlice_of_transpose_mul_eq_id (isUnitary_iff.mp hU).1, fun _ ↦ rfl⟩

end SpectralTheorem

/-! ### 3. Einstein Singular Value Decomposition (E-SVD) and Gram Eigen-Tensors -/

section ESVD

variable {m n : ℕ}

/-- Rectangular diagonal tensor `rectDiagTensor I K σ` placing `σ t` at `(i, k)` whenever
`colMajorEquiv I i = colMajorEquiv K k = t` with `t < min |I| |K|`, and `0` elsewhere. -/
def rectDiagTensor (I : Fin m → ℕ) (K : Fin n → ℕ)
    (σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ) : Tensor (Fin.append I K) ℝ :=
  (unfoldEquiv ℝ I K).symm (Matrix.rectDiagMatrix (𝕜 := ℝ) σ)

/-- Definitional expansion of `EinsteinTensor.rectDiagTensor`. -/
theorem rectDiagTensor_def (I : Fin m → ℕ) (K : Fin n → ℕ)
    (σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ) :
    rectDiagTensor I K σ =
      (unfoldEquiv ℝ I K).symm (Matrix.rectDiagMatrix (𝕜 := ℝ) σ) := by rfl

/-- Canonical unfolding sends `EinsteinTensor.rectDiagTensor` to `Matrix.rectDiagMatrix`. -/
@[simp, grind =] theorem unfoldEquiv_rectDiagTensor (I : Fin m → ℕ) (K : Fin n → ℕ)
    (σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ) :
    unfoldEquiv ℝ I K (rectDiagTensor I K σ) = Matrix.rectDiagMatrix (𝕜 := ℝ) σ := by
  rw [rectDiagTensor_def, LinearEquiv.apply_symm_apply]

/-- Entrywise evaluation of `EinsteinTensor.rectDiagTensor` in terms of `colMajorEquiv`. -/
theorem rectDiagTensor_apply_multiIdxAppend (I : Fin m → ℕ) (K : Fin n → ℕ)
    (σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ) (i : MultiIdx I) (k : MultiIdx K) :
    rectDiagTensor I K σ (multiIdxAppend I K i k) =
      if h : (colMajorEquiv I i).val = (colMajorEquiv K k).val then
        σ ⟨(colMajorEquiv I i).val,
          lt_min (colMajorEquiv I i).isLt (h ▸ (colMajorEquiv K k).isLt)⟩
      else 0 := by
  rw [rectDiagTensor_def, unfoldEquiv_symm_apply_multiIdxAppend, Matrix.rectDiagMatrix_apply]

/-- Row Gram tensor of `EinsteinTensor.rectDiagTensor`. -/
theorem rectDiagTensor_mul_transpose (I : Fin m → ℕ) (K : Fin n → ℕ)
    (σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ) :
    mul (rectDiagTensor I K σ) (transpose (rectDiagTensor I K σ)) =
      diagonal (fun i : MultiIdx I ↦
        if h : (colMajorEquiv I i).val < min (∏ r, I r) (∏ s, K s) then
          σ ⟨(colMajorEquiv I i).val, h⟩ ^ 2
        else 0) := by
  apply (unfoldEquiv ℝ I I).injective
  rw [unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_rectDiagTensor,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.rectDiagMatrix_mul_conjTranspose,
    unfoldEquiv_diagonal]
  congr 1; funext p; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  split_ifs
  · rw [star_trivial, ← sq]
  · rfl

/-- Column Gram tensor of `EinsteinTensor.rectDiagTensor`. -/
theorem transpose_mul_rectDiagTensor (I : Fin m → ℕ) (K : Fin n → ℕ)
    (σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ) :
    mul (transpose (rectDiagTensor I K σ)) (rectDiagTensor I K σ) =
      diagonal (fun k : MultiIdx K ↦
        if h : (colMajorEquiv K k).val < min (∏ r, I r) (∏ s, K s) then
          σ ⟨(colMajorEquiv K k).val, h⟩ ^ 2
        else 0) := by
  apply (unfoldEquiv ℝ K K).injective
  rw [unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_rectDiagTensor,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_rectDiagMatrix_mul,
    unfoldEquiv_diagonal]
  congr 1; funext q; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  split_ifs
  · rw [star_trivial, ← sq]
  · rfl

/-- **Einstein Singular Value Decomposition (E-SVD).** Every real tensor `X : Tensor (I ++ K) ℝ`
factors as `U *_m rectDiagTensor I K σ *_n Vᵀ` with unitary tensors `U`, `V` and nonnegative
nonincreasing singular values `σ t = (unfoldEquiv ℝ I K X).toEuclideanLin.singularValues t.1`,
satisfying `frobeniusNorm X ^ 2 = ∑ t, σ t ^ 2`. -/
theorem exists_esvd {I : Fin m → ℕ} {K : Fin n → ℕ} (X : Tensor (Fin.append I K) ℝ) :
    ∃ (U : Tensor (Fin.append I I) ℝ) (V : Tensor (Fin.append K K) ℝ)
      (σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ),
      IsUnitary U ∧ IsUnitary V ∧ (∀ t, 0 ≤ σ t) ∧ Antitone σ ∧
      (∀ t : Fin (min (∏ r, I r) (∏ s, K s)),
        σ t = (unfoldEquiv ℝ I K X).toEuclideanLin.singularValues t.val) ∧
      X = mul (mul U (rectDiagTensor I K σ)) (transpose V) ∧
      frobeniusNorm X ^ 2 = ∑ t, σ t ^ 2 := by
  obtain ⟨D, hD⟩ :=
    PaperLib.Matrix.exists_einsteinSVD (PaperLib.Matrix.unfoldEinsteinEquiv ℝ I K X)
  have hD' := (PaperLib.Matrix.EinsteinSVD.isEinsteinSVD_def D
    (PaperLib.Matrix.unfoldEinsteinEquiv ℝ I K X)).mp hD
  rcases hD' with ⟨hU_e, hV_e, hs_nonneg, hs_anti, hX_eval⟩
  rw [PaperLib.Matrix.isEinsteinOrthogonal_def] at hU_e hV_e
  let U : Tensor (Fin.append I I) ℝ := (PaperLib.Matrix.unfoldEinsteinEquiv ℝ I I).symm D.U
  let V : Tensor (Fin.append K K) ℝ := (PaperLib.Matrix.unfoldEinsteinEquiv ℝ K K).symm D.V
  have hU_orth : IsUnitary U := by
    rw [isUnitary_iff]
    refine ⟨(PaperLib.Matrix.unfoldEinsteinEquiv ℝ I I).injective ?_,
      (PaperLib.Matrix.unfoldEinsteinEquiv ℝ I I).injective ?_⟩
    · rw [unfoldEinsteinEquiv_mul, unfoldEinsteinEquiv_transpose, LinearEquiv.apply_symm_apply,
        unfoldEinsteinEquiv_id]
      exact hU_e.1
    · rw [unfoldEinsteinEquiv_mul, unfoldEinsteinEquiv_transpose, LinearEquiv.apply_symm_apply,
        unfoldEinsteinEquiv_id]
      exact hU_e.2
  have hV_orth : IsUnitary V := by
    rw [isUnitary_iff]
    refine ⟨(PaperLib.Matrix.unfoldEinsteinEquiv ℝ K K).injective ?_,
      (PaperLib.Matrix.unfoldEinsteinEquiv ℝ K K).injective ?_⟩
    · rw [unfoldEinsteinEquiv_mul, unfoldEinsteinEquiv_transpose, LinearEquiv.apply_symm_apply,
        unfoldEinsteinEquiv_id]
      exact hV_e.1
    · rw [unfoldEinsteinEquiv_mul, unfoldEinsteinEquiv_transpose, LinearEquiv.apply_symm_apply,
        unfoldEinsteinEquiv_id]
      exact hV_e.2
  have hσ_sv : ∀ t : Fin (min (∏ r, I r) (∏ s, K s)),
      D.s t = (unfoldEquiv ℝ I K X).toEuclideanLin.singularValues t.val := fun t ↦ by
    simpa [unfoldEquiv_eq_einsteinMatrixEquiv] using hD.s_eq_singularValues_einsteinMatrixEquiv t
  have hcore : PaperLib.Matrix.unfoldEinsteinEquiv ℝ I K (rectDiagTensor I K D.s) = D.core := by
    apply (PaperLib.Matrix.einsteinMatrixEquiv ℝ I K).injective
    rw [← unfoldEquiv_eq_einsteinMatrixEquiv, unfoldEquiv_rectDiagTensor]
    ext p q
    simp [PaperLib.Matrix.einsteinMatrixEquiv_apply, PaperLib.Matrix.EinsteinSVD.core_apply,
      Matrix.rectDiagMatrix_apply]
  have hX : X = mul (mul U (rectDiagTensor I K D.s)) (transpose V) := by
    apply (PaperLib.Matrix.unfoldEinsteinEquiv ℝ I K).injective
    rw [unfoldEinsteinEquiv_mul, unfoldEinsteinEquiv_mul, unfoldEinsteinEquiv_transpose, hcore]
    simpa [U, V, PaperLib.Matrix.EinsteinSVD.eval_def] using hX_eval
  have hnorm : frobeniusNorm X ^ 2 = ∑ t, D.s t ^ 2 := by
    rw [frobeniusNorm_eq_einsteinFrobNorm, hD.sq_einsteinFrobNorm_eq_sum_sq]
  exact ⟨U, V, D.s, hU_orth, hV_orth, hs_nonneg, hs_anti, hσ_sv, hX, hnorm⟩

/-- Row Gram diagonalization `X *_n Xᵀ = U *_m (S *_n Sᵀ) *_m Uᵀ` induced by an E-SVD
`X = U *_m S *_n Vᵀ`. -/
theorem mul_transpose_of_eq_esvd {I : Fin m → ℕ} {K : Fin n → ℕ}
    {X : Tensor (Fin.append I K) ℝ} {U : Tensor (Fin.append I I) ℝ}
    {V : Tensor (Fin.append K K) ℝ} {σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ}
    (hV : IsUnitary V)
    (hX : X = mul (mul U (rectDiagTensor I K σ)) (transpose V)) :
    mul X (transpose X) =
      mul (mul U (mul (rectDiagTensor I K σ) (transpose (rectDiagTensor I K σ))))
        (transpose U) := by
  rw [hX, transpose_mul, transpose_mul, transpose_transpose]
  calc mul (mul (mul U (rectDiagTensor I K σ)) (transpose V))
          (mul V (mul (transpose (rectDiagTensor I K σ)) (transpose U)))
      = mul (mul (mul U (rectDiagTensor I K σ)) (mul (transpose V) V))
          (mul (transpose (rectDiagTensor I K σ)) (transpose U)) := by simp only [mul_assoc]
    _ = mul (mul U (mul (rectDiagTensor I K σ) (transpose (rectDiagTensor I K σ))))
          (transpose U) := by rw [(isUnitary_iff.mp hV).1, mul_id]; simp only [mul_assoc]

/-- Column Gram diagonalization `Xᵀ *_m X = V *_n (Sᵀ *_m S) *_n Vᵀ` induced by an E-SVD
`X = U *_m S *_n Vᵀ`. -/
theorem transpose_mul_of_eq_esvd {I : Fin m → ℕ} {K : Fin n → ℕ}
    {X : Tensor (Fin.append I K) ℝ} {U : Tensor (Fin.append I I) ℝ}
    {V : Tensor (Fin.append K K) ℝ} {σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ}
    (hU : IsUnitary U)
    (hX : X = mul (mul U (rectDiagTensor I K σ)) (transpose V)) :
    mul (transpose X) X =
      mul (mul V (mul (transpose (rectDiagTensor I K σ)) (rectDiagTensor I K σ)))
        (transpose V) := by
  rw [hX, transpose_mul, transpose_mul, transpose_transpose]
  calc mul (mul V (mul (transpose (rectDiagTensor I K σ)) (transpose U)))
          (mul (mul U (rectDiagTensor I K σ)) (transpose V))
      = mul (mul V (mul (transpose (rectDiagTensor I K σ)) (mul (transpose U) U)))
          (mul (rectDiagTensor I K σ) (transpose V)) := by simp only [mul_assoc]
    _ = mul (mul V (mul (transpose (rectDiagTensor I K σ)) (rectDiagTensor I K σ)))
          (transpose V) := by rw [(isUnitary_iff.mp hU).1, mul_id]; simp only [mul_assoc]

/-- Every left singular tensor `colSlice U i` from an E-SVD `X = U *_m S *_n Vᵀ` is a unit
eigen-tensor of `X *_n Xᵀ` with eigenvalue `σ t ^ 2` (or `0` when `min |I| |K| ≤ t`). -/
theorem colSlice_left_isEigenpair_of_eq_esvd {I : Fin m → ℕ} {K : Fin n → ℕ}
    {X : Tensor (Fin.append I K) ℝ} {U : Tensor (Fin.append I I) ℝ}
    {V : Tensor (Fin.append K K) ℝ} {σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ}
    (hU : IsUnitary U) (hV : IsUnitary V)
    (hX : X = mul (mul U (rectDiagTensor I K σ)) (transpose V)) (i : MultiIdx I) :
    IsEigenpair (mul X (transpose X))
      (if h : (colMajorEquiv I i).val < min (∏ r, I r) (∏ s, K s) then
        σ ⟨(colMajorEquiv I i).val, h⟩ ^ 2
      else 0)
      (colSlice U i) := by
  refine ⟨colSlice_ne_zero_of_transpose_mul_eq_id (isUnitary_iff.mp hU).1 i, ?_⟩
  have hprod : mul (mul X (transpose X)) U =
      mul U (diagonal (fun j : MultiIdx I ↦
        if h : (colMajorEquiv I j).val < min (∏ r, I r) (∏ s, K s) then
          σ ⟨(colMajorEquiv I j).val, h⟩ ^ 2
        else 0)) := by
    rw [mul_transpose_of_eq_esvd hV hX, mul_assoc, (isUnitary_iff.mp hU).1, mul_id,
      rectDiagTensor_mul_transpose]
  have hslice := congr_arg (fun T ↦ colSlice T i) hprod
  rw [colSlice_mul] at hslice
  refine hslice.trans ?_
  funext i'
  rw [colSlice_apply, mul_apply_multiIdxAppend]
  rw [Finset.sum_eq_single i
    (fun k _ hk ↦ by simp [diagonal_apply_multiIdxAppend, hk])
    (fun hm ↦ False.elim (hm (Finset.mem_univ i)))]
  simp only [diagonal_apply_multiIdxAppend, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
    colSlice_apply, mul_comm]

/-- Every right singular tensor `colSlice V k` from an E-SVD `X = U *_m S *_n Vᵀ` is a unit
eigen-tensor of `Xᵀ *_m X` with eigenvalue `σ t ^ 2` (or `0` when `min |I| |K| ≤ t`). -/
theorem colSlice_right_isEigenpair_of_eq_esvd {I : Fin m → ℕ} {K : Fin n → ℕ}
    {X : Tensor (Fin.append I K) ℝ} {U : Tensor (Fin.append I I) ℝ}
    {V : Tensor (Fin.append K K) ℝ} {σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ}
    (hU : IsUnitary U) (hV : IsUnitary V)
    (hX : X = mul (mul U (rectDiagTensor I K σ)) (transpose V)) (k : MultiIdx K) :
    IsEigenpair (mul (transpose X) X)
      (if h : (colMajorEquiv K k).val < min (∏ r, I r) (∏ s, K s) then
        σ ⟨(colMajorEquiv K k).val, h⟩ ^ 2
      else 0)
      (colSlice V k) := by
  refine ⟨colSlice_ne_zero_of_transpose_mul_eq_id (isUnitary_iff.mp hV).1 k, ?_⟩
  have hprod : mul (mul (transpose X) X) V =
      mul V (diagonal (fun j : MultiIdx K ↦
        if h : (colMajorEquiv K j).val < min (∏ r, I r) (∏ s, K s) then
          σ ⟨(colMajorEquiv K j).val, h⟩ ^ 2
        else 0)) := by
    rw [transpose_mul_of_eq_esvd hU hX, mul_assoc, (isUnitary_iff.mp hV).1, mul_id,
      transpose_mul_rectDiagTensor]
  have hslice := congr_arg (fun T ↦ colSlice T k) hprod
  rw [colSlice_mul] at hslice
  refine hslice.trans ?_
  funext k'
  rw [colSlice_apply, mul_apply_multiIdxAppend]
  rw [Finset.sum_eq_single k
    (fun r _ hr ↦ by simp [diagonal_apply_multiIdxAppend, hr])
    (fun hm ↦ False.elim (hm (Finset.mem_univ k)))]
  simp only [diagonal_apply_multiIdxAppend, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
    colSlice_apply, mul_comm]

end ESVD

/-! ### 4. Tensor Square Root, Positivity, Complex Eigenvalues, and Congruences -/

section PositivityAndCongruence

open scoped MatrixOrder

section SqrtAndFactorization
variable {m : ℕ} {I : Fin m → ℕ}

/-- Canonical CFC square root `A^{1/2}` of a real square tensor `A`. -/
noncomputable def sqrt (A : Tensor (Fin.append I I) ℝ) : Tensor (Fin.append I I) ℝ :=
  (unfoldEquiv ℝ I I).symm (CFC.sqrt (unfoldEquiv ℝ I I A))

/-- Definitional expansion of `EinsteinTensor.sqrt`. -/
theorem sqrt_def (A : Tensor (Fin.append I I) ℝ) :
    sqrt A = (unfoldEquiv ℝ I I).symm (CFC.sqrt (unfoldEquiv ℝ I I A)) := by rfl

/-- Unfolding `EinsteinTensor.sqrt A` gives `CFC.sqrt (unfoldEquiv ℝ I I A)`. -/
@[simp, grind =] theorem unfoldEquiv_sqrt (A : Tensor (Fin.append I I) ℝ) :
    unfoldEquiv ℝ I I (sqrt A) = CFC.sqrt (unfoldEquiv ℝ I I A) := by
  rw [sqrt_def, LinearEquiv.apply_symm_apply]

/-- `EinsteinTensor.sqrt A` is positive semidefinite (and symmetric) for every real square tensor
`A`. -/
theorem isPosSemidef_sqrt (A : Tensor (Fin.append I I) ℝ) : IsPosSemidef (sqrt A) := by
  rw [isPosSemidef_iff_unfoldEquiv, unfoldEquiv_sqrt]
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

/-- `EinsteinTensor.sqrt A` is symmetric for every real square tensor `A`. -/
theorem isSymmetric_sqrt (A : Tensor (Fin.append I I) ℝ) : IsSymmetric (sqrt A) :=
  (isPosSemidef_iff.mp (isPosSemidef_sqrt A)).1

/-- For positive semidefinite `A`, `mul (sqrt A) (sqrt A) = A`. -/
theorem mul_sqrt_self {A : Tensor (Fin.append I I) ℝ} (hA : IsPosSemidef A) :
    mul (sqrt A) (sqrt A) = A := by
  apply (unfoldEquiv ℝ I I).injective
  rw [unfoldEquiv_mul, unfoldEquiv_sqrt]
  exact CFC.sqrt_mul_sqrt_self _ ((isPosSemidef_iff_unfoldEquiv A).mp hA).nonneg

/-- The square root of a positive definite real tensor is positive definite. -/
theorem IsPosDef.sqrt_isPosDef {A : Tensor (Fin.append I I) ℝ} (hA : IsPosDef A) :
    IsPosDef (sqrt A) := by
  rw [isPosDef_iff_unfoldEquiv, unfoldEquiv_sqrt]
  let S := CFC.sqrt (unfoldEquiv ℝ I I A)
  have hSpsd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSsq : S * S = unfoldEquiv ℝ I I A :=
    CFC.sqrt_mul_sqrt_self _ ((isPosSemidef_iff_unfoldEquiv A).mp hA.isPosSemidef).nonneg
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hSpsd.isHermitian, fun x hx ↦ ?_⟩
  have hnn : 0 ≤ star x ⬝ᵥ (S *ᵥ x) := hSpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
  have hx0 : star x ⬝ᵥ (unfoldEquiv ℝ I I A *ᵥ x) = 0 → False := fun hA0 ↦ by
    have hpos := ((isPosDef_iff_unfoldEquiv A).mp hA).dotProduct_mulVec_pos hx
    linarith
  have hSx : S *ᵥ x = 0 := by
    let CS := CFC.sqrt S
    have hCS_herm : CS.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
    have hCS_sq : CS * CS = S := CFC.sqrt_mul_sqrt_self S hSpsd.nonneg
    have hdot_norm : star (CS *ᵥ x) ⬝ᵥ (CS *ᵥ x) = 0 := by
      have hT : CSᵀ = CS := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hCS_herm
      calc star (CS *ᵥ x) ⬝ᵥ (CS *ᵥ x)
          = star x ⬝ᵥ (CSᵀ *ᵥ (CS *ᵥ x)) := by
            simp only [star_trivial, dotProduct_mulVec, vecMul_transpose]
        _ = star x ⬝ᵥ (S *ᵥ x) := by rw [hT, Matrix.mulVec_mulVec, hCS_sq]
        _ = 0 := h0
    have hCSx : CS *ᵥ x = 0 := dotProduct_self_star_eq_zero.mp (by simpa using hdot_norm)
    rw [← hCS_sq, ← Matrix.mulVec_mulVec, hCSx, Matrix.mulVec_zero]
  exact hx0 (by rw [← hSsq, ← Matrix.mulVec_mulVec, hSx, Matrix.mulVec_zero, dotProduct_zero])

/-- The square root of a positive definite real tensor is Einstein invertible. -/
theorem IsPosDef.sqrt_isInvertible {A : Tensor (Fin.append I I) ℝ} (hA : IsPosDef A) :
    IsInvertible (sqrt A) :=
  hA.sqrt_isPosDef.isInvertible

/-- A real square tensor `A` is positive semidefinite iff it factors as `B *_m Bᵀ` for some
square tensor `B`. -/
theorem isPosSemidef_iff_exists_mul_transpose (A : Tensor (Fin.append I I) ℝ) :
    IsPosSemidef A ↔ ∃ B : Tensor (Fin.append I I) ℝ, A = mul B (transpose B) := by
  constructor
  · intro hA
    refine ⟨sqrt A, ?_⟩
    rw [isSymmetric_iff.mp (isSymmetric_sqrt A), mul_sqrt_self hA]
  · rintro ⟨B, rfl⟩
    refine isPosSemidef_iff.mpr ⟨isSymmetric_mul_transpose B, fun x ↦ ?_⟩
    have hinner : frobeniusInner x (mulVec (mul B (transpose B)) x) =
        frobeniusInner (mulVec (transpose B) x) (mulVec (transpose B) x) := by
      rw [← dotProduct_colMajorVecEquiv_eq_frobeniusInner,
        ← dotProduct_colMajorVecEquiv_eq_frobeniusInner, colMajorVecEquiv_mulVec,
        colMajorVecEquiv_mulVec, unfoldEquiv_mul, unfoldEquiv_transpose, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hinner]
    exact frobeniusInner_self_nonneg _

/-- A real square tensor `A` is positive definite iff it factors as `B *_m Bᵀ` for an Einstein
invertible square tensor `B`. -/
theorem isPosDef_iff_exists_invertible_mul_transpose (A : Tensor (Fin.append I I) ℝ) :
    IsPosDef A ↔ ∃ B : Tensor (Fin.append I I) ℝ, IsInvertible B ∧ A = mul B (transpose B) := by
  constructor
  · intro hA
    refine ⟨sqrt A, hA.sqrt_isInvertible, ?_⟩
    rw [isSymmetric_iff.mp (isSymmetric_sqrt A), mul_sqrt_self hA.isPosSemidef]
  · rintro ⟨B, hB, rfl⟩
    refine isPosDef_iff.mpr ⟨isSymmetric_mul_transpose B, fun x hx ↦ ?_⟩
    have hinner : frobeniusInner x (mulVec (mul B (transpose B)) x) =
        frobeniusInner (mulVec (transpose B) x) (mulVec (transpose B) x) := by
      rw [← dotProduct_colMajorVecEquiv_eq_frobeniusInner,
        ← dotProduct_colMajorVecEquiv_eq_frobeniusInner, colMajorVecEquiv_mulVec,
        colMajorVecEquiv_mulVec, unfoldEquiv_mul, unfoldEquiv_transpose, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hinner]
    obtain ⟨Binv, hBinv, -⟩ := isInvertible_iff.mp hB
    have hBTx : mulVec (transpose B) x ≠ 0 := fun h0 ↦ by
      have hmul := congr_arg (mulVec (transpose Binv)) h0
      rw [mulVec_mulVec, ← transpose_mul, hBinv, transpose_id, mulVec_id, mulVec_zero] at hmul
      exact hx hmul
    exact lt_of_le_of_ne (frobeniusInner_self_nonneg _)
      (Ne.symm (mt (frobeniusInner_self_eq_zero _).mp hBTx))

end SqrtAndFactorization

section GramPositivity
variable {m n N : ℕ}

/-- Every Gram tensor `X *_n Xᵀ` is positive semidefinite (and symmetric). -/
theorem isPosSemidef_mul_transpose {I : Fin m → ℕ} {K : Fin n → ℕ}
    (X : Tensor (Fin.append I K) ℝ) : IsPosSemidef (mul X (transpose X)) := by
  refine isPosSemidef_iff.mpr ⟨isSymmetric_mul_transpose X, fun y ↦ ?_⟩
  have hinner : frobeniusInner y (mulVec (mul X (transpose X)) y) =
      frobeniusInner (mulVec (transpose X) y) (mulVec (transpose X) y) := by
    rw [← dotProduct_colMajorVecEquiv_eq_frobeniusInner,
      ← dotProduct_colMajorVecEquiv_eq_frobeniusInner, colMajorVecEquiv_mulVec,
      colMajorVecEquiv_mulVec, unfoldEquiv_mul, unfoldEquiv_transpose, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hinner]
  exact frobeniusInner_self_nonneg _

/-- A Gram tensor `X *_n Xᵀ` is positive definite if and only if `X` is right `Ψ`-invertible. -/
theorem isPosDef_mul_transpose_iff {I : Fin m → ℕ} {K : Fin n → ℕ}
    (X : Tensor (Fin.append I K) ℝ) :
    IsPosDef (mul X (transpose X)) ↔ IsRightPsiInvertible X := by
  rw [isRightPsiInvertible_iff_transpose_mulVec_injective]
  have hinner : ∀ y : Tensor I ℝ, frobeniusInner y (mulVec (mul X (transpose X)) y) =
      frobeniusInner (mulVec (transpose X) y) (mulVec (transpose X) y) := fun y ↦ by
    rw [← dotProduct_colMajorVecEquiv_eq_frobeniusInner,
      ← dotProduct_colMajorVecEquiv_eq_frobeniusInner, colMajorVecEquiv_mulVec,
      colMajorVecEquiv_mulVec, unfoldEquiv_mul, unfoldEquiv_transpose, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, ← Matrix.mulVec_transpose]
  constructor
  · intro hpd y₁ y₂ hy
    by_contra hne
    have hdiff : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos := (isPosDef_iff.mp hpd).2 (y₁ - y₂) hdiff
    rw [hinner, mulVec_sub_of_eq hy] at hpos
    simp at hpos
  · intro hinj
    refine isPosDef_iff.mpr ⟨isSymmetric_mul_transpose X, fun y hy ↦ ?_⟩
    rw [hinner]
    have hTy : mulVec (transpose X) y ≠ 0 := fun h0 ↦ by
      have hy0 : mulVec (transpose X) y = mulVec (transpose X) 0 := by simpa using h0
      exact hy (hinj hy0)
    exact lt_of_le_of_ne (frobeniusInner_self_nonneg _)
      (Ne.symm (mt (frobeniusInner_self_eq_zero _).mp hTy))
where
  mulVec_sub_of_eq {y₁ y₂ : Tensor I ℝ} (hy : mulVec (transpose X) y₁ = mulVec (transpose X) y₂) :
      mulVec (transpose X) (y₁ - y₂) = 0 := by
    apply (colMajorVecEquiv ℝ K).injective
    have hv := congr_arg (colMajorVecEquiv ℝ K) hy
    simpa [colMajorVecEquiv_mulVec, Matrix.mulVec_sub, sub_eq_zero] using hv

/-- For any order-`N` tensor `X` split at position `N - j` (contracting the last `j ≤ N` modes),
`X' *_j X'ᵀ` is positive semidefinite where
`X' = splitTensorEquiv ℝ d (N - j) (Nat.sub_le N j) X`. -/
theorem isPosSemidef_split_mul_transpose {d : Fin N → ℕ} (j : ℕ) (X : Tensor d ℝ) :
    let X' := splitTensorEquiv ℝ d (N - j) (Nat.sub_le N j) X
    IsPosSemidef (mul X' (transpose X')) :=
  isPosSemidef_mul_transpose (splitTensorEquiv ℝ d (N - j) (Nat.sub_le N j) X)

/-- For an order-`N` tensor `X` split at position `N - j` (contracting the last `j ≤ N` modes),
`X' *_j X'ᵀ` is positive definite iff `X'` is right `Ψ`-invertible (i.e., `Ψ_{N-j}(X)` has a right
inverse). -/
theorem isPosDef_split_mul_transpose_iff {d : Fin N → ℕ} (j : ℕ) (X : Tensor d ℝ) :
    let X' := splitTensorEquiv ℝ d (N - j) (Nat.sub_le N j) X
    IsPosDef (mul X' (transpose X')) ↔ IsRightPsiInvertible X' :=
  isPosDef_mul_transpose_iff (splitTensorEquiv ℝ d (N - j) (Nat.sub_le N j) X)

end GramPositivity

section ComplexEigenvalues
variable {m : ℕ} {I : Fin m → ℕ}

/-- Complexification of a real tensor via `Complex.ofReal`. -/
def ofRealTensor {J : Fin m → ℕ} (X : Tensor J ℝ) : Tensor J ℂ := fun i ↦ (X i : ℂ)

/-- Definitional expansion of `EinsteinTensor.ofRealTensor`. -/
theorem ofRealTensor_def {J : Fin m → ℕ} (X : Tensor J ℝ) :
    ofRealTensor X = fun i ↦ (X i : ℂ) := by rfl

/-- Coordinate evaluation of `EinsteinTensor.ofRealTensor`. -/
@[simp, grind =] theorem ofRealTensor_apply {J : Fin m → ℕ} (X : Tensor J ℝ) (i : MultiIdx J) :
    ofRealTensor X i = (X i : ℂ) := by rfl

/-- Every complex eigenvalue `lam : ℂ` of a real symmetric square tensor `A` is real
(`star lam = lam`). -/
theorem eq_conj_of_isSymmetric_mulVec {A : Tensor (Fin.append I I) ℝ} (hA : IsSymmetric A)
    {lam : ℂ} {Z : Tensor I ℂ} (hZ : Z ≠ 0)
    (heig : mulVec (ofRealTensor A) Z = lam • Z) : star lam = lam := by
  let M : Matrix (Fin (∏ r, I r)) (Fin (∏ r, I r)) ℂ :=
    (unfoldEquiv ℝ I I A).map Complex.ofReal
  let z : Fin (∏ r, I r) → ℂ := colMajorVecEquiv ℂ I Z
  have hz : z ≠ 0 := (colMajorVecEquiv ℂ I).map_ne_zero_iff.mpr hZ
  have hM_eq : unfoldEquiv ℂ I I (ofRealTensor A) = M := by
    ext p q; simp [M, unfoldEquiv_apply, ofRealTensor_apply]
  have hM_eig : M *ᵥ z = lam • z := by
    have hv := congr_arg (colMajorVecEquiv ℂ I) heig
    simpa [z, colMajorVecEquiv_mulVec, hM_eq] using hv
  have hMH : Mᴴ = M := by
    ext p q
    have hsym : unfoldEquiv ℝ I I A q p = unfoldEquiv ℝ I I A p q :=
      ((isSymmetric_iff_unfoldEquiv A).mp hA).apply p q
    simp [M, Matrix.conjTranspose_apply, hsym]
  have hnorm_pos : 0 < (star z ⬝ᵥ z).re := by
    have hre : (star z ⬝ᵥ z).re = ∑ p, ‖z p‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        simp [Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hre]
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hz
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp₀))
      (Finset.single_le_sum (fun p _ ↦ sq_nonneg ‖z p‖) (Finset.mem_univ p₀))
  have hzz0 : star z ⬝ᵥ z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hnorm_pos; exact lt_irrefl 0 hnorm_pos
  have h1 : star z ⬝ᵥ (M *ᵥ z) = lam * (star z ⬝ᵥ z) := by
    rw [hM_eig, dotProduct_smul, smul_eq_mul]
  have h2 : star (star z ⬝ᵥ (M *ᵥ z)) = star z ⬝ᵥ (M *ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    have hpq : star (M p q) = M q p := by
      have hqp := congr_fun (congr_fun hMH q) p
      simpa [Matrix.conjTranspose_apply] using hqp
    rw [hpq]; ring
  rw [h1, star_mul'] at h2
  have hstar_zz : star (star z ⬝ᵥ z) = star z ⬝ᵥ z := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [hstar_zz] at h2
  exact mul_right_cancel₀ hzz0 h2

/-- Every complex eigenvalue `lam : ℂ` of a real positive semidefinite tensor has `0 ≤ lam.re`. -/
theorem nonneg_re_of_isPosSemidef_mulVec {A : Tensor (Fin.append I I) ℝ} (hA : IsPosSemidef A)
    {lam : ℂ} {Z : Tensor I ℂ} (hZ : Z ≠ 0)
    (heig : mulVec (ofRealTensor A) Z = lam • Z) : 0 ≤ lam.re := by
  have hreal : star lam = lam := eq_conj_of_isSymmetric_mulVec (isPosSemidef_iff.mp hA).1 hZ heig
  have him : lam.im = 0 := by
    have h := congr_arg Complex.im hreal
    simp only [RCLike.star_def, Complex.conj_im] at h; linarith
  let X : Tensor I ℝ := fun i ↦ (Z i).re
  let Y : Tensor I ℝ := fun i ↦ (Z i).im
  have hAX : mulVec A X = lam.re • X := by
    funext i
    have hi := congr_arg Complex.re (congr_fun heig i)
    simpa [mulVec_apply, ofRealTensor_apply, X, him] using hi
  have hAY : mulVec A Y = lam.re • Y := by
    funext i
    have hi := congr_arg Complex.im (congr_fun heig i)
    simpa [mulVec_apply, ofRealTensor_apply, Y, him] using hi
  have hXY : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hZ; funext i
    exact Complex.ext (congr_fun hboth.1 i) (congr_fun hboth.2 i)
  rcases hXY with hX | hY
  · have hpos := (isPosSemidef_iff.mp hA).2 X
    rw [hAX, frobeniusInner_smul_right] at hpos
    have hnn : 0 < frobeniusInner X X := lt_of_le_of_ne (frobeniusInner_self_nonneg X)
      (Ne.symm (mt (frobeniusInner_self_eq_zero X).mp hX))
    exact nonneg_of_mul_nonneg_left hpos hnn
  · have hpos := (isPosSemidef_iff.mp hA).2 Y
    rw [hAY, frobeniusInner_smul_right] at hpos
    have hnn : 0 < frobeniusInner Y Y := lt_of_le_of_ne (frobeniusInner_self_nonneg Y)
      (Ne.symm (mt (frobeniusInner_self_eq_zero Y).mp hY))
    exact nonneg_of_mul_nonneg_left hpos hnn

/-- Every complex eigenvalue `lam : ℂ` of a real positive definite tensor has `0 < lam.re`. -/
theorem pos_re_of_isPosDef_mulVec {A : Tensor (Fin.append I I) ℝ} (hA : IsPosDef A)
    {lam : ℂ} {Z : Tensor I ℂ} (hZ : Z ≠ 0)
    (heig : mulVec (ofRealTensor A) Z = lam • Z) : 0 < lam.re := by
  have hreal : star lam = lam := eq_conj_of_isSymmetric_mulVec (isPosDef_iff.mp hA).1 hZ heig
  have him : lam.im = 0 := by
    have h := congr_arg Complex.im hreal
    simp only [RCLike.star_def, Complex.conj_im] at h; linarith
  let X : Tensor I ℝ := fun i ↦ (Z i).re
  let Y : Tensor I ℝ := fun i ↦ (Z i).im
  have hAX : mulVec A X = lam.re • X := by
    funext i
    have hi := congr_arg Complex.re (congr_fun heig i)
    simpa [mulVec_apply, ofRealTensor_apply, X, him] using hi
  have hAY : mulVec A Y = lam.re • Y := by
    funext i
    have hi := congr_arg Complex.im (congr_fun heig i)
    simpa [mulVec_apply, ofRealTensor_apply, Y, him] using hi
  have hXY : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hZ; funext i
    exact Complex.ext (congr_fun hboth.1 i) (congr_fun hboth.2 i)
  rcases hXY with hX | hY
  · have hpos := (isPosDef_iff.mp hA).2 X hX
    rw [hAX, frobeniusInner_smul_right] at hpos
    have hnn : 0 < frobeniusInner X X := lt_of_le_of_ne (frobeniusInner_self_nonneg X)
      (Ne.symm (mt (frobeniusInner_self_eq_zero X).mp hX))
    exact pos_of_mul_pos_left hpos hnn.le
  · have hpos := (isPosDef_iff.mp hA).2 Y hY
    rw [hAY, frobeniusInner_smul_right] at hpos
    have hnn : 0 < frobeniusInner Y Y := lt_of_le_of_ne (frobeniusInner_self_nonneg Y)
      (Ne.symm (mt (frobeniusInner_self_eq_zero Y).mp hY))
    exact pos_of_mul_pos_left hpos hnn.le

end ComplexEigenvalues

section ModeWeightedCongruence
variable {m n : ℕ} {I : Fin m → ℕ}

/-- Canonical unfolding of the mode-weighted congruence `mul (lastModeProd X S) (transpose X)`
equals `unfoldSliceMatrix ℝ I X * Sᵀ * (unfoldSliceMatrix ℝ I X)ᵀ`. -/
theorem unfoldEquiv_mul_lastModeProd_transpose (X : Tensor (Fin.append I (singleDim n)) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    unfoldEquiv ℝ I I (mul (lastModeProd X S) (transpose X)) =
      unfoldSliceMatrix ℝ I X * Sᵀ * (unfoldSliceMatrix ℝ I X)ᵀ := by
  rw [unfoldEquiv_mul_transpose_slice, unfoldSliceMatrix_lastModeProd]

/-- If `S : Matrix (Fin n) (Fin n) ℝ` is symmetric, then `mul (lastModeProd X S) (transpose X)`
is symmetric. -/
theorem isSymmetric_mul_lastModeProd_transpose (X : Tensor (Fin.append I (singleDim n)) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    IsSymmetric (mul (lastModeProd X S) (transpose X)) := by
  rw [isSymmetric_iff_unfoldEquiv, unfoldEquiv_mul_lastModeProd_transpose, hS.eq]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

/-- If `S : Matrix (Fin n) (Fin n) ℝ` is positive semidefinite, then
`mul (lastModeProd X S) (transpose X)` is positive semidefinite. -/
theorem isPosSemidef_mul_lastModeProd_transpose (X : Tensor (Fin.append I (singleDim n)) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    IsPosSemidef (mul (lastModeProd X S) (transpose X)) := by
  have hST : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  have hXeq : mul (lastModeProd X S) (transpose X) =
      mul (lastModeProd X (CFC.sqrt S)) (transpose (lastModeProd X (CFC.sqrt S))) := by
    apply (unfoldEquiv ℝ I I).injective
    have hsqrtT : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
    rw [unfoldEquiv_mul_lastModeProd_transpose, hST, unfoldEquiv_mul_transpose_slice,
      unfoldSliceMatrix_lastModeProd, Matrix.transpose_mul, Matrix.transpose_transpose, hsqrtT]
    calc unfoldSliceMatrix ℝ I X * S * (unfoldSliceMatrix ℝ I X)ᵀ
        = unfoldSliceMatrix ℝ I X * (CFC.sqrt S * CFC.sqrt S) * (unfoldSliceMatrix ℝ I X)ᵀ := by
          rw [CFC.sqrt_mul_sqrt_self S hS.nonneg]
      _ = unfoldSliceMatrix ℝ I X * CFC.sqrt S * (CFC.sqrt S * (unfoldSliceMatrix ℝ I X)ᵀ) := by
          simp only [Matrix.mul_assoc]
  rw [hXeq]
  exact isPosSemidef_mul_transpose _

/-- If `S : Matrix (Fin n) (Fin n) ℝ` is positive definite, then
`mul (lastModeProd X S) (transpose X)` is positive definite iff `X` is right `Ψ`-invertible. -/
theorem isPosDef_mul_lastModeProd_transpose_iff (X : Tensor (Fin.append I (singleDim n)) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    IsPosDef (mul (lastModeProd X S) (transpose X)) ↔ IsRightPsiInvertible X := by
  have hST : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  have hsqrtT : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hXeq : mul (lastModeProd X S) (transpose X) =
      mul (lastModeProd X (CFC.sqrt S)) (transpose (lastModeProd X (CFC.sqrt S))) := by
    apply (unfoldEquiv ℝ I I).injective
    rw [unfoldEquiv_mul_lastModeProd_transpose, hST, unfoldEquiv_mul_transpose_slice,
      unfoldSliceMatrix_lastModeProd, Matrix.transpose_mul, Matrix.transpose_transpose, hsqrtT]
    calc unfoldSliceMatrix ℝ I X * S * (unfoldSliceMatrix ℝ I X)ᵀ
        = unfoldSliceMatrix ℝ I X * (CFC.sqrt S * CFC.sqrt S) * (unfoldSliceMatrix ℝ I X)ᵀ := by
          rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
      _ = unfoldSliceMatrix ℝ I X * CFC.sqrt S * (CFC.sqrt S * (unfoldSliceMatrix ℝ I X)ᵀ) := by
          simp only [Matrix.mul_assoc]
  rw [hXeq, isPosDef_mul_transpose_iff]
  have hsqrt_unit : IsUnit (CFC.sqrt S) := hS.isStrictlyPositive.isUnit_cfcSqrt S
  let C : Matrix (Fin (∏ _ : Fin 1, n)) (Fin (∏ _ : Fin 1, n)) ℝ :=
    (CFC.sqrt S).reindex (singleDimProdEquiv n).symm (singleDimProdEquiv n).symm
  have hC_unit : IsUnit C := by
    rw [Matrix.isUnit_iff_isUnit_det] at hsqrt_unit ⊢
    simpa [C, Matrix.det_reindex_self] using hsqrt_unit
  have hunf : unfoldEquiv ℝ I (singleDim n) (lastModeProd X (CFC.sqrt S)) =
      unfoldEquiv ℝ I (singleDim n) X * C := by
    ext p q
    have hp := congr_fun (congr_fun (unfoldSliceMatrix_lastModeProd X (CFC.sqrt S)) p)
      (singleDimProdEquiv n q)
    rw [unfoldSliceMatrix_eq_submatrix, submatrix_apply, id_eq, Equiv.symm_apply_apply] at hp
    rw [hp, Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv (singleDimProdEquiv n) _ _ fun s ↦ ?_).symm
    have hs : CFC.sqrt S (singleDimProdEquiv n q) (singleDimProdEquiv n s) =
        CFC.sqrt S (singleDimProdEquiv n s) (singleDimProdEquiv n q) := by
      simpa using (congr_fun (congr_fun hsqrtT (singleDimProdEquiv n s)) (singleDimProdEquiv n q))
    simp [C, unfoldSliceMatrix_eq_submatrix, hs]
  rw [isRightPsiInvertible_iff, isRightPsiInvertible_iff, hunf]
  obtain ⟨uC, huC⟩ := hC_unit
  constructor
  · rintro ⟨B, hB⟩; exact ⟨C * B, by rw [← Matrix.mul_assoc, hB]⟩
  · rintro ⟨B, hB⟩; refine ⟨(↑uC⁻¹ : Matrix _ _ ℝ) * B, ?_⟩
    calc unfoldEquiv ℝ I (singleDim n) X * C * ((↑uC⁻¹ : Matrix _ _ ℝ) * B)
        = unfoldEquiv ℝ I (singleDim n) X * ((C * ↑uC⁻¹) * B) := by simp only [Matrix.mul_assoc]
      _ = unfoldEquiv ℝ I (singleDim n) X * B := by simp [← huC]
      _ = 1 := hB

end ModeWeightedCongruence

end PositivityAndCongruence

/-! ### 5. Reduction of Generalized to Standard Tensor Eigenproblems -/

section GenToStd

variable {m : ℕ} {I : Fin m → ℕ}

/-- **Asymmetric generalized-to-standard eigenproblem reduction.** If `M` is Einstein invertible,
then `(lam, X)` is a generalized eigenpair of `(A, M)` iff `(lam, mulVec M X)` is a standard
eigenpair of `mul A (inv M)`. -/
theorem isGenEigenpair_iff_isEigenpair_mul_inv {A M : Tensor (Fin.append I I) ℝ}
    (hM : IsInvertible M) (lam : ℝ) (X : Tensor I ℝ) :
    IsGenEigenpair A M lam X ↔ IsEigenpair (mul A (inv M)) lam (mulVec M X) := by
  have hMinv : ∀ Y : Tensor I ℝ, mulVec (inv M) (mulVec M Y) = Y := fun Y ↦ by
    rw [mulVec_mulVec, inv_mul_of_isInvertible hM, mulVec_id]
  have hMM_inv : ∀ Y : Tensor I ℝ, mulVec M (mulVec (inv M) Y) = Y := fun Y ↦ by
    rw [mulVec_mulVec, mul_inv_of_isInvertible hM, mulVec_id]
  have hne : X ≠ 0 ↔ mulVec M X ≠ 0 := ⟨fun hx h0 ↦ hx (by
    have h := congr_arg (mulVec (inv M)) h0
    rw [hMinv X, mulVec_zero] at h; exact h), fun hmx hx ↦ hmx (by rw [hx, mulVec_zero])⟩
  have heq : mulVec A X = lam • mulVec M X ↔
      mulVec (mul A (inv M)) (mulVec M X) = lam • mulVec M X := by
    rw [mulVec_mulVec, mul_assoc, inv_mul_of_isInvertible hM, mul_id]
  exact and_congr hne heq

/-- **Symmetric-definite generalized-to-standard eigenproblem reduction.** If `M` is positive
definite, then `(lam, X)` is a generalized eigenpair of `(A, M)` iff `(lam, mulVec (sqrt M) X)` is
a standard eigenpair of `mul (mul (inv (sqrt M)) A) (inv (sqrt M))`. -/
theorem isGenEigenpair_iff_isEigenpair_sqrt {A M : Tensor (Fin.append I I) ℝ} (hM : IsPosDef M)
    (lam : ℝ) (X : Tensor I ℝ) :
    IsGenEigenpair A M lam X ↔
      IsEigenpair (mul (mul (inv (sqrt M)) A) (inv (sqrt M))) lam (mulVec (sqrt M) X) := by
  have hSinv : IsInvertible (sqrt M) := hM.sqrt_isInvertible
  have hS_invS : mul (sqrt M) (inv (sqrt M)) = id I ℝ := mul_inv_of_isInvertible hSinv
  have hinvS_S : mul (inv (sqrt M)) (sqrt M) = id I ℝ := inv_mul_of_isInvertible hSinv
  have hS_sq : mul (sqrt M) (sqrt M) = M := mul_sqrt_self hM.isPosSemidef
  have hne : X ≠ 0 ↔ mulVec (sqrt M) X ≠ 0 := ⟨fun hx h0 ↦ hx (by
    have h := congr_arg (mulVec (inv (sqrt M))) h0
    rw [mulVec_mulVec, hinvS_S, mulVec_id, mulVec_zero] at h; exact h),
    fun hsx hx ↦ hsx (by rw [hx, mulVec_zero])⟩
  refine and_congr hne ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hM_mul : mul (inv (sqrt M)) M = sqrt M := by
      rw [show mul (inv (sqrt M)) M = mul (inv (sqrt M)) (mul (sqrt M) (sqrt M)) from
        congrArg (mul (inv (sqrt M))) hS_sq.symm, ← mul_assoc, hinvS_S, id_mul]
    have hmul := congr_arg (mulVec (inv (sqrt M))) h
    rw [mulVec_mulVec, mulVec_smul, mulVec_mulVec, hM_mul] at hmul
    simpa only [mulVec_mulVec, mul_assoc, hinvS_S, mul_id] using hmul
  · have hmul := congr_arg (mulVec (sqrt M)) h
    rw [mulVec_mulVec, mulVec_mulVec, ← mul_assoc (sqrt M), ← mul_assoc (sqrt M), hS_invS, id_mul,
      mul_assoc A, hinvS_S, mul_id, mulVec_smul, mulVec_mulVec, hS_sq] at hmul
    exact hmul

end GenToStd

/-! ### 6. Concrete Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Order-2 dimension profile `![2, 1]` with `∏ r, twoOneDim r = 2`. -/
def twoOneDim : Fin 2 → ℕ := ![2, 1]

/-- Definitional expansion of `EinsteinTensor.twoOneDim`. -/
theorem twoOneDim_def : twoOneDim = ![2, 1] := by rfl

private lemma prod_twoOneDim : (∏ r : Fin 2, twoOneDim r) = 2 := by
  simp [twoOneDim, Fin.prod_univ_two]

private def twoOneSymmMat :
    Matrix (Fin (∏ r, twoOneDim r)) (Fin (∏ r, twoOneDim r)) ℝ :=
  Matrix.of fun p q ↦ if p = q then (2 : ℝ) else 1

private theorem twoOneSymmMat_def :
    twoOneSymmMat = Matrix.of fun p q ↦ if p = q then (2 : ℝ) else 1 := by rfl

private def twoOneSymmWitness : Tensor (Fin.append twoOneDim twoOneDim) ℝ :=
  (unfoldEquiv ℝ twoOneDim twoOneDim).symm twoOneSymmMat

private theorem twoOneSymmWitness_def :
    twoOneSymmWitness = (unfoldEquiv ℝ twoOneDim twoOneDim).symm twoOneSymmMat := by rfl

private theorem isPosDef_twoOneSymmWitness : IsPosDef twoOneSymmWitness := by
  rw [isPosDef_iff_unfoldEquiv, twoOneSymmWitness_def, LinearEquiv.apply_symm_apply,
    Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext p q; simp [twoOneSymmMat_def, eq_comm]
  · let e : Fin (∏ r, twoOneDim r) ≃ Fin 2 := finCongr prod_twoOneDim
    let y : Fin 2 → ℝ := x ∘ e.symm
    have hsum : star x ⬝ᵥ twoOneSymmMat *ᵥ x = y 0 ^ 2 + y 1 ^ 2 + (y 0 + y 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, twoOneSymmMat_def, Matrix.of_apply]
      rw [← e.symm.sum_comp]
      simp_rw [← e.symm.sum_comp]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have he01 : e.symm 0 ≠ e.symm 1 := fun h ↦ by
        have hv := congr_arg Fin.val (e.symm.injective h); simp at hv
      have he10 : e.symm 1 ≠ e.symm 0 := he01.symm
      simp [y, he01, he10]; ring
    rw [hsum]
    have hy : y ≠ 0 := fun h0 ↦ hx (by
      ext p; simpa [y] using congr_fun h0 (e p))
    by_cases h0 : y 0 = 0
    · have h1 : y 1 ≠ 0 := fun h1 ↦ hy (by ext i; fin_cases i <;> assumption)
      nlinarith [sq_pos_of_ne_zero h1]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (y 1), sq_nonneg (y 0 + y 1)]

private theorem twoOneSymmWitness_spectral_witness :
    ∃ (U : Tensor (Fin.append twoOneDim twoOneDim) ℝ) (d : MultiIdx twoOneDim → ℝ),
      IsUnitary U ∧
      twoOneSymmWitness = mul (mul U (diagonal d)) (transpose U) ∧
      (∀ i : MultiIdx twoOneDim,
        d i = if (colMajorEquiv twoOneDim i).val = 0 then (3 : ℝ) else 1) := by
  let e : Fin (∏ r, twoOneDim r) ≃ Fin 2 := finCongr prod_twoOneDim
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s * s = (1 : ℝ) / 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [show s * s = (Real.sqrt 2 * Real.sqrt 2)⁻¹ from (mul_inv _ _).symm, h2]; norm_num
  let Umat : Matrix (Fin (∏ r, twoOneDim r)) (Fin (∏ r, twoOneDim r)) ℝ :=
    Matrix.of fun p q ↦ if (e p).val = 1 ∧ (e q).val = 1 then -s else s
  let U : Tensor (Fin.append twoOneDim twoOneDim) ℝ := (unfoldEquiv ℝ twoOneDim twoOneDim).symm Umat
  let d : MultiIdx twoOneDim → ℝ := fun i ↦
    if (colMajorEquiv twoOneDim i).val = 0 then (3 : ℝ) else 1
  have he01 : e.symm 0 ≠ e.symm 1 := fun h ↦ by
    have hv := congr_arg Fin.val (e.symm.injective h); simp at hv
  have he10 : e.symm 1 ≠ e.symm 0 := he01.symm
  have hd_eq : ∀ p : Fin (∏ r, twoOneDim r),
      (d ∘ (colMajorEquiv twoOneDim).symm) p = if (e p).val = 0 then (3 : ℝ) else 1 := fun p ↦ by
    simp only [d, e, Function.comp_apply, Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast]
  refine ⟨U, d, ?_, ?_, fun _ ↦ rfl⟩
  · rw [isUnitary_iff_mem_unitaryGroup, LinearEquiv.apply_symm_apply,
      Matrix.mem_unitaryGroup_iff]
    ext p q
    rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.one_apply, ← e.symm.sum_comp,
      Fin.sum_univ_two]
    obtain ⟨a, rfl⟩ := e.symm.surjective p; obtain ⟨b, rfl⟩ := e.symm.surjective q
    fin_cases a <;> fin_cases b <;> simp [Umat, hs2, he01, he10] <;> norm_num
  · apply (unfoldEquiv ℝ twoOneDim twoOneDim).injective
    rw [twoOneSymmWitness_def, LinearEquiv.apply_symm_apply, unfoldEquiv_mul, unfoldEquiv_mul,
      unfoldEquiv_transpose, unfoldEquiv_diagonal, LinearEquiv.apply_symm_apply]
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, hd_eq]
    rw [← e.symm.sum_comp]
    simp_rw [← e.symm.sum_comp, Fin.sum_univ_two]
    obtain ⟨a, rfl⟩ := e.symm.surjective p; obtain ⟨b, rfl⟩ := e.symm.surjective q
    fin_cases a <;> fin_cases b <;>
      simp [twoOneSymmMat_def, Umat, he01, he10] <;>
      nlinarith [hs2]

private def twoOneDiagRectMat :
    Matrix (Fin (∏ r, twoOneDim r)) (Fin (∏ r, twoOneDim r)) ℝ :=
  Matrix.of fun p q ↦ if p = q then (if p.val = 0 then (3 : ℝ) else 1) else 0

private theorem twoOneDiagRectMat_def :
    twoOneDiagRectMat =
      Matrix.of fun p q ↦ if p = q then (if p.val = 0 then (3 : ℝ) else 1) else 0 := by rfl

private def twoOneDiagRectWitness : Tensor (Fin.append twoOneDim twoOneDim) ℝ :=
  (unfoldEquiv ℝ twoOneDim twoOneDim).symm twoOneDiagRectMat

private theorem twoOneDiagRectWitness_def :
    twoOneDiagRectWitness = (unfoldEquiv ℝ twoOneDim twoOneDim).symm twoOneDiagRectMat := by rfl

private theorem twoOneDiagRectWitness_esvd :
    let σ : Fin (min (∏ r, twoOneDim r) (∏ r, twoOneDim r)) → ℝ :=
      fun t ↦ if t.val = 0 then 3 else 1
    twoOneDiagRectWitness =
      mul (mul (id twoOneDim ℝ) (rectDiagTensor twoOneDim twoOneDim σ))
        (transpose (id twoOneDim ℝ)) ∧
    IsPosDef (mul twoOneDiagRectWitness (transpose twoOneDiagRectWitness)) := by
  intro σ
  refine ⟨?_, ?_⟩
  · apply (unfoldEquiv ℝ twoOneDim twoOneDim).injective
    rw [twoOneDiagRectWitness_def, LinearEquiv.apply_symm_apply, unfoldEquiv_mul, unfoldEquiv_mul,
      unfoldEquiv_transpose, unfoldEquiv_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      unfoldEquiv_rectDiagTensor]
    ext p q; by_cases hpq : p = q
    · subst hpq; simp [twoOneDiagRectMat_def, σ]
    · have hne : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h)
      simp [twoOneDiagRectMat_def, hpq, hne]
  · rw [isPosDef_mul_transpose_iff, isRightPsiInvertible_iff]
    let B : Matrix (Fin (∏ r, twoOneDim r)) (Fin (∏ r, twoOneDim r)) ℝ :=
      Matrix.of fun p q ↦ if p = q then (if p.val = 0 then (1 : ℝ) / 3 else 1) else 0
    refine ⟨B, ?_⟩
    rw [twoOneDiagRectWitness_def, LinearEquiv.apply_symm_apply]
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    let e : Fin (∏ r, twoOneDim r) ≃ Fin 2 := finCongr prod_twoOneDim
    rw [← e.symm.sum_comp, Fin.sum_univ_two]
    obtain ⟨a, rfl⟩ := e.symm.surjective p; obtain ⟨b, rfl⟩ := e.symm.surjective q
    fin_cases a <;> fin_cases b <;>
      simp [twoOneDiagRectMat_def, B, e]

/-- Generalized eigenproblem diagonal witness tensor `A` unfolding to `diag(2, 12)`. -/
def twoOneGenA : Tensor (Fin.append twoOneDim twoOneDim) ℝ :=
  diagonal (fun i ↦ if (colMajorEquiv twoOneDim i).val = 0 then (2 : ℝ) else 12)

/-- Definitional expansion of `EinsteinTensor.twoOneGenA`. -/
theorem twoOneGenA_def :
    twoOneGenA = diagonal (fun i ↦ if (colMajorEquiv twoOneDim i).val = 0 then (2 : ℝ) else 12) :=
  by rfl

/-- Generalized eigenproblem metric witness tensor `M` unfolding to `diag(1, 4)`. -/
def twoOneGenM : Tensor (Fin.append twoOneDim twoOneDim) ℝ :=
  diagonal (fun i ↦ if (colMajorEquiv twoOneDim i).val = 0 then (1 : ℝ) else 4)

/-- Definitional expansion of `EinsteinTensor.twoOneGenM`. -/
theorem twoOneGenM_def :
    twoOneGenM = diagonal (fun i ↦ if (colMajorEquiv twoOneDim i).val = 0 then (1 : ℝ) else 4) :=
  by rfl

private lemma unfoldEquiv_twoOneGenA :
    unfoldEquiv ℝ twoOneDim twoOneDim twoOneGenA =
      Matrix.diagonal fun p ↦ if p.val = 0 then (2 : ℝ) else 12 := by
  rw [twoOneGenA_def, unfoldEquiv_diagonal]
  congr 1; funext p; simp only [Function.comp_apply, Equiv.apply_symm_apply]

private lemma unfoldEquiv_twoOneGenM :
    unfoldEquiv ℝ twoOneDim twoOneDim twoOneGenM =
      Matrix.diagonal fun p ↦ if p.val = 0 then (1 : ℝ) else 4 := by
  rw [twoOneGenM_def, unfoldEquiv_diagonal]
  congr 1; funext p; simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- Explicit reduction of `EinsteinTensor.twoOneGenA` and `EinsteinTensor.twoOneGenM` showing
`(2, e₀)` and `(3, (1/2) e₁)` are generalized eigenpairs corresponding to eigenvalues `2, 3` of
the reduced symmetric tensor. -/
theorem twoOneGenWitness_reduced :
    IsPosDef twoOneGenM ∧
    (∀ lam X, IsGenEigenpair twoOneGenA twoOneGenM lam X ↔
      IsEigenpair (mul (mul (inv (sqrt twoOneGenM)) twoOneGenA) (inv (sqrt twoOneGenM)))
        lam (mulVec (sqrt twoOneGenM) X)) ∧
    IsGenEigenpair twoOneGenA twoOneGenM 2
      ((colMajorVecEquiv ℝ twoOneDim).symm (fun p ↦ if p.val = 0 then 1 else 0)) ∧
    IsGenEigenpair twoOneGenA twoOneGenM 3
      ((colMajorVecEquiv ℝ twoOneDim).symm (fun p ↦ if p.val = 0 then 0 else (1 : ℝ) / 2)) := by
  have hM : IsPosDef twoOneGenM := by
    rw [isPosDef_iff_unfoldEquiv, unfoldEquiv_twoOneGenM, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_diagonal_iff.mpr (fun _ ↦ rfl), fun x hx ↦ ?_⟩
    let e : Fin (∏ r, twoOneDim r) ≃ Fin 2 := finCongr prod_twoOneDim
    have hdot : star x ⬝ᵥ (Matrix.diagonal (fun p ↦ if p.val = 0 then (1 : ℝ) else 4) *ᵥ x) =
        x (e.symm 0) ^ 2 + 4 * x (e.symm 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
      rw [← e.symm.sum_comp, Fin.sum_univ_two]
      simp [e]; ring
    rw [hdot]
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, x (e.symm a) ≠ 0 := by
      by_contra hall; push Not at hall; apply hx; ext p
      simpa using hall (e p)
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one] at ha
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (x (e.symm 1))]
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (x (e.symm 0))]
  refine ⟨hM, fun lam X ↦ isGenEigenpair_iff_isEigenpair_sqrt hM lam X, ?_, ?_⟩
  · rw [isGenEigenpair_iff_unfoldEquiv, LinearEquiv.apply_symm_apply, unfoldEquiv_twoOneGenA,
      unfoldEquiv_twoOneGenM]
    let e : Fin (∏ r, twoOneDim r) ≃ Fin 2 := finCongr prod_twoOneDim
    refine ⟨fun h0 ↦ by have hp := congr_fun h0 (e.symm 0); simp [e] at hp, ?_⟩
    ext p; obtain ⟨a, rfl⟩ := e.symm.surjective p
    fin_cases a <;> simp [e, Matrix.mulVec_diagonal]
  · rw [isGenEigenpair_iff_unfoldEquiv, LinearEquiv.apply_symm_apply, unfoldEquiv_twoOneGenA,
      unfoldEquiv_twoOneGenM]
    let e : Fin (∏ r, twoOneDim r) ≃ Fin 2 := finCongr prod_twoOneDim
    refine ⟨fun h0 ↦ by have hp := congr_fun h0 (e.symm 1); simp [e] at hp, ?_⟩
    ext p; obtain ⟨a, rfl⟩ := e.symm.surjective p
    fin_cases a <;> simp [e, Matrix.mulVec_diagonal]; norm_num

private def leftPsiOnlyWitness : Tensor (Fin.append (singleDim 2) (singleDim 1)) ℝ :=
  (unfoldEquiv ℝ (singleDim 2) (singleDim 1)).symm
    (Matrix.of fun p _ ↦ if p.val = 0 then (1 : ℝ) else 0)

private theorem leftPsiOnlyWitness_def :
    leftPsiOnlyWitness = (unfoldEquiv ℝ (singleDim 2) (singleDim 1)).symm
      (Matrix.of fun p _ ↦ if p.val = 0 then (1 : ℝ) else 0) := by rfl

private theorem isLeftPsiInvertible_leftPsiOnlyWitness :
    IsLeftPsiInvertible leftPsiOnlyWitness := by
  rw [isLeftPsiInvertible_iff, leftPsiOnlyWitness_def, LinearEquiv.apply_symm_apply]
  refine ⟨Matrix.of fun _ p ↦ if p.val = 0 then (1 : ℝ) else 0, ?_⟩
  ext q₁ q₂
  obtain ⟨a₁, rfl⟩ := (singleDimProdEquiv 1).symm.surjective q₁
  obtain ⟨a₂, rfl⟩ := (singleDimProdEquiv 1).symm.surjective q₂
  fin_cases a₁; fin_cases a₂
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  let e : Fin (∏ _ : Fin 1, 2) ≃ Fin 2 := singleDimProdEquiv 2
  rw [← e.symm.sum_comp, Fin.sum_univ_two]
  simp [e]

private theorem not_isRightPsiInvertible_leftPsiOnlyWitness :
    ¬ IsRightPsiInvertible leftPsiOnlyWitness := by
  intro hR
  obtain ⟨B, hB⟩ := isRightPsiInvertible_iff.mp hR
  rw [leftPsiOnlyWitness_def, LinearEquiv.apply_symm_apply] at hB
  let p₁ : Fin (∏ _ : Fin 1, 2) := (singleDimProdEquiv 2).symm 1
  have hp1 := congr_fun (congr_fun hB p₁) p₁
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hp1
  simp [p₁] at hp1

private theorem not_isPosDef_mul_transpose_leftPsiOnlyWitness :
    ¬ IsPosDef (mul leftPsiOnlyWitness (transpose leftPsiOnlyWitness)) := by
  rw [isPosDef_mul_transpose_iff]
  exact not_isRightPsiInvertible_leftPsiOnlyWitness

example :
    IsPosDef twoOneSymmWitness ∧
      (∃ U d, IsUnitary U ∧ twoOneSymmWitness = mul (mul U (diagonal d)) (transpose U) ∧
        ∀ i, d i = if (colMajorEquiv twoOneDim i).val = 0 then (3 : ℝ) else 1) ∧
      (let σ : Fin (min (∏ r, twoOneDim r) (∏ r, twoOneDim r)) → ℝ :=
        fun t ↦ if t.val = 0 then 3 else 1
      twoOneDiagRectWitness =
        mul (mul (id twoOneDim ℝ) (rectDiagTensor twoOneDim twoOneDim σ))
          (transpose (id twoOneDim ℝ)) ∧
      IsPosDef (mul twoOneDiagRectWitness (transpose twoOneDiagRectWitness))) ∧
      IsLeftPsiInvertible leftPsiOnlyWitness ∧
      ¬ IsRightPsiInvertible leftPsiOnlyWitness ∧
      ¬ IsPosDef (mul leftPsiOnlyWitness (transpose leftPsiOnlyWitness)) :=
  ⟨isPosDef_twoOneSymmWitness, twoOneSymmWitness_spectral_witness, twoOneDiagRectWitness_esvd,
    isLeftPsiInvertible_leftPsiOnlyWitness, not_isRightPsiInvertible_leftPsiOnlyWitness,
    not_isPosDef_mul_transpose_leftPsiOnlyWitness⟩

end Witnesses

end EinsteinTensor
