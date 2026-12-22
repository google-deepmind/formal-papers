module

public import PaperLib.Algebra.Quaternion.SplitQuaternion
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.BenIsrael

/-!
# Real and Complex Representations, Pseudoinverses, CUR, and Ben-Israel for Split Quaternions

This module develops matrix linear algebra over Cockle's split quaternion algebra
`SplitQuaternion R = ℍ[R, -1, 0, 1]` inside `namespace SplitQuaternion` and `namespace Matrix`:

1. **`i`-conjugate transpose and Euclidean Frobenius norm** (`Matrix.conjITranspose`,
   `Matrix.splitQuatFrobNormSq`, `Matrix.splitQuatFrobNorm`): the anti-multiplicative involution
   `A.conjITranspose = A.transpose.map SplitQuaternion.conjI` and the positive-definite Euclidean
   Frobenius norm over `ℝ`, linked via `splitQuatFrobNormSq A = ((A * A.conjITranspose).trace).re`.
2. **Block `4m × 4n` real representation** (`Matrix.splitQuatToReal`, `Matrix.realToSplitQuat`,
   `Matrix.splitQuatToRealLinearMap`, `Matrix.splitQuatToRealAlgHom`): faithful `R`-linear and
   multiplicative embedding of `Matrix m n (SplitQuaternion R)` into
   `Matrix (Fin 4 × m) (Fin 4 × n) R` extending `SplitQuaternion.toRealMatrix4`, intertwining
   `conjITranspose` with `ᵀ`, intertwining quaternion conjugate transpose `ᴴ` with signature
   conjugation via `Matrix.splitSignatureMatrix`, characterized by commutation with the orthogonal
   right-multiplication symmetry matrices `Matrix.splitRightMulI` and `Matrix.splitRightMulJ`,
   with trace, `Fin 1` determinant, submatrix, and Frobenius scaling identities.
3. **Block `2m × 2n` complex representation** (`SplitQuaternion.cFst`, `SplitQuaternion.cSnd`,
   `Matrix.splitQuatToComplex`, `Matrix.complexToSplitQuat`, `Matrix.splitQuatToComplexLinearMap`,
   `Matrix.splitQuatToComplexAlgHom`): faithful `ℝ`-linear and multiplicative embedding into
   `Matrix (m ⊕ m) (n ⊕ n) ℂ` intertwining `conjITranspose` with `ᴴ`, with explicit left inverse,
   range characterization, trace, and `Fin 1` determinant formulas.
4. **Split-quaternion `i`-Moore–Penrose pseudoinverse, CUR approximation, and Ben-Israel–Cohen
   iteration** (`Matrix.IsSplitQuatMoorePenrose`, `Matrix.splitQuatPinv`,
   `Matrix.splitQuatCurApprox`, `Matrix.splitQuatCurCore`, `Matrix.splitQuatBenIsraelIter`):
   existence and uniqueness of the `i`-Moore–Penrose pseudoinverse over `ℝ` via orthogonal-symmetry
   invariance of `Matrix.pinv`, exact rank-preserving CUR recovery for both `splitQuatCurApprox`
   and `splitQuatCurCore`, quadratic convergence of `splitQuatBenIsraelIter` under
   `0 < α` and `α * ‖splitQuatToReal A‖ ^ 2 < 2`, and concrete positive and negative witnesses.

## Main declarations

* `Matrix.conjITranspose`, `Matrix.splitQuatFrobNormSq`, `Matrix.splitQuatFrobNorm`,
  `Matrix.splitQuatFrobNormSq_eq_trace_re`.
* `Matrix.splitQuatToReal`, `Matrix.realToSplitQuat`, `Matrix.splitQuatToRealLinearMap`,
  `Matrix.splitQuatToRealAlgHom`, `Matrix.splitSignatureMatrix`, `Matrix.splitRightMulI`,
  `Matrix.splitRightMulJ`, `Matrix.splitQuatToReal_conjITranspose`,
  `Matrix.splitQuatToReal_conjTranspose`, `Matrix.mem_range_splitQuatToReal_iff`,
  `Matrix.trace_splitQuatToReal`, `Matrix.det_splitQuatToReal_fin_one`,
  `Matrix.sum_sq_splitQuatToReal`.
* `SplitQuaternion.cFst`, `SplitQuaternion.cSnd`, `Matrix.splitQuatToComplex`,
  `Matrix.complexToSplitQuat`, `Matrix.splitQuatToComplexLinearMap`,
  `Matrix.splitQuatToComplexAlgHom`, `Matrix.splitQuatToComplex_conjITranspose`,
  `Matrix.mem_range_splitQuatToComplex_iff`, `Matrix.trace_splitQuatToComplex`,
  `Matrix.det_splitQuatToComplex_fin_one`.
* `Matrix.IsSplitQuatMoorePenrose`, `Matrix.isSplitQuatMoorePenrose_iff_real`,
  `Matrix.splitQuatPinv`, `Matrix.splitQuatToReal_splitQuatPinv`,
  `Matrix.isSplitQuatMoorePenrose_splitQuatPinv`, `Matrix.eq_splitQuatPinv_iff`,
  `Matrix.IsUnit.splitQuatPinv_eq_inv`.
* `Matrix.splitQuatCurApprox`, `Matrix.splitQuatCurCore`,
  `Matrix.splitQuatToReal_splitQuatCurApprox`, `Matrix.splitQuatCurApprox_eq_self_of_rank_eq`,
  `Matrix.splitQuatCurCore_mul_eq_self_of_rank_eq`.
* `Matrix.splitQuatBenIsraelIter`, `Matrix.splitQuatToReal_splitQuatBenIsraelIter`,
  `Matrix.tendsto_splitQuatBenIsraelIter_pinv`,
  `Matrix.tendsto_splitQuatFrobNorm_splitQuatBenIsraelIter_sub_pinv`.

## References

* Salman Ahmadi-Asl, Abbas Moradi, Yang Zhang, *Split Quaternion Toolbox: A MATLAB
  Implementation*, arXiv:2610.39904 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix ComplexOrder Topology

namespace SplitQuaternion

/-! ### Complex components of a real split quaternion -/

/-- The first complex component `⟨q.re, q.imI⟩ : ℂ` of a real split quaternion `q`. -/
def cFst (q : SplitQuaternion ℝ) : ℂ := ⟨q.re, q.imI⟩

/-- The second complex component `⟨q.imJ, q.imK⟩ : ℂ` of a real split quaternion `q`. -/
def cSnd (q : SplitQuaternion ℝ) : ℂ := ⟨q.imJ, q.imK⟩

theorem cFst_def (q : SplitQuaternion ℝ) : cFst q = ⟨q.re, q.imI⟩ := by rfl
theorem cSnd_def (q : SplitQuaternion ℝ) : cSnd q = ⟨q.imJ, q.imK⟩ := by rfl

@[simp, grind =] theorem cFst_re (q : SplitQuaternion ℝ) : (cFst q).re = q.re := by rfl
@[simp, grind =] theorem cFst_im (q : SplitQuaternion ℝ) : (cFst q).im = q.imI := by rfl
@[simp, grind =] theorem cSnd_re (q : SplitQuaternion ℝ) : (cSnd q).re = q.imJ := by rfl
@[simp, grind =] theorem cSnd_im (q : SplitQuaternion ℝ) : (cSnd q).im = q.imK := by rfl
@[simp, grind =] theorem cFst_zero : cFst 0 = 0 := Complex.ext (by rfl) (by rfl)
@[simp, grind =] theorem cSnd_zero : cSnd 0 = 0 := Complex.ext (by rfl) (by rfl)
@[simp, grind =] theorem cFst_one : cFst 1 = 1 := Complex.ext (by rfl) (by rfl)
@[simp, grind =] theorem cSnd_one : cSnd 1 = 0 := Complex.ext (by rfl) (by rfl)
@[simp, grind =] theorem cFst_add (p q : SplitQuaternion ℝ) : cFst (p + q) = cFst p + cFst q :=
  Complex.ext (by rfl) (by rfl)
@[simp, grind =] theorem cSnd_add (p q : SplitQuaternion ℝ) : cSnd (p + q) = cSnd p + cSnd q :=
  Complex.ext (by rfl) (by rfl)
@[simp, grind =] theorem cFst_neg (q : SplitQuaternion ℝ) : cFst (-q) = -cFst q :=
  Complex.ext (by rfl) (by rfl)
@[simp, grind =] theorem cSnd_neg (q : SplitQuaternion ℝ) : cSnd (-q) = -cSnd q :=
  Complex.ext (by rfl) (by rfl)
@[simp, grind =] theorem cFst_sub (p q : SplitQuaternion ℝ) : cFst (p - q) = cFst p - cFst q :=
  Complex.ext (by rfl) (by rfl)
@[simp, grind =] theorem cSnd_sub (p q : SplitQuaternion ℝ) : cSnd (p - q) = cSnd p - cSnd q :=
  Complex.ext (by rfl) (by rfl)
@[simp, grind =] theorem cFst_smul (r : ℝ) (q : SplitQuaternion ℝ) : cFst (r • q) = r • cFst q := by
  apply Complex.ext <;> simp
@[simp, grind =] theorem cSnd_smul (r : ℝ) (q : SplitQuaternion ℝ) : cSnd (r • q) = r • cSnd q := by
  apply Complex.ext <;> simp
@[simp, grind =] theorem cFst_conjI (q : SplitQuaternion ℝ) : cFst (conjI q) = star (cFst q) := by
  apply Complex.ext <;> simp
@[simp, grind =] theorem cSnd_conjI (q : SplitQuaternion ℝ) : cSnd (conjI q) = cSnd q := by
  apply Complex.ext <;> simp
@[simp, grind =] theorem cFst_mul (p q : SplitQuaternion ℝ) :
    cFst (p * q) = cFst p * cFst q + cSnd p * star (cSnd q) := by
  apply Complex.ext <;> simp <;> ring
@[simp, grind =] theorem cSnd_mul (p q : SplitQuaternion ℝ) :
    cSnd (p * q) = cFst p * cSnd q + cSnd p * star (cFst q) := by
  apply Complex.ext <;> simp <;> ring
@[simp, grind =] theorem cFst_sum {ι : Type*} (s : Finset ι) (f : ι → SplitQuaternion ℝ) :
    cFst (∑ i ∈ s, f i) = ∑ i ∈ s, cFst (f i) :=
  map_sum (AddMonoidHom.mk' cFst cFst_add) f s
@[simp, grind =] theorem cSnd_sum {ι : Type*} (s : Finset ι) (f : ι → SplitQuaternion ℝ) :
    cSnd (∑ i ∈ s, f i) = ∑ i ∈ s, cSnd (f i) :=
  map_sum (AddMonoidHom.mk' cSnd cSnd_add) f s

/-- Two real split quaternions are equal whenever both complex components agree. -/
theorem ext_cFst_cSnd {p q : SplitQuaternion ℝ} (h₁ : cFst p = cFst q) (h₂ : cSnd p = cSnd q) :
    p = q :=
  QuaternionAlgebra.ext (congrArg Complex.re h₁) (congrArg Complex.im h₁)
    (congrArg Complex.re h₂) (congrArg Complex.im h₂)

end SplitQuaternion

namespace Matrix

/-! ### 1. `i`-conjugate transpose and Euclidean Frobenius norm -/

section ConjITranspose

/-- The `i`-conjugate transpose `A.transpose.map SplitQuaternion.conjI` of a split-quaternion
matrix `A : Matrix m n (SplitQuaternion R)`. -/
def conjITranspose {m n R : Type*} [Zero R] [One R] [Neg R]
    (A : Matrix m n (SplitQuaternion R)) : Matrix n m (SplitQuaternion R) :=
  A.transpose.map SplitQuaternion.conjI

theorem conjITranspose_def {m n R : Type*} [Zero R] [One R] [Neg R]
    (A : Matrix m n (SplitQuaternion R)) :
    A.conjITranspose = A.transpose.map SplitQuaternion.conjI := by rfl

@[simp, grind =] theorem conjITranspose_apply {m n R : Type*} [Zero R] [One R] [Neg R]
    (A : Matrix m n (SplitQuaternion R)) (i : n) (j : m) :
    A.conjITranspose i j = SplitQuaternion.conjI (A j i) := by rfl

@[simp, grind =] theorem conjITranspose_submatrix {m n k l R : Type*} [Zero R] [One R] [Neg R]
    (A : Matrix m n (SplitQuaternion R)) (r : k → m) (c : l → n) :
    (A.submatrix r c).conjITranspose = A.conjITranspose.submatrix c r := by rfl

section CommRing

variable {m n p R : Type*} [CommRing R]

private lemma conjI_sum {ι : Type*} (s : Finset ι) (f : ι → SplitQuaternion R) :
    SplitQuaternion.conjI (∑ k ∈ s, f k) = ∑ k ∈ s, SplitQuaternion.conjI (f k) := by
  simpa only [SplitQuaternion.conjILinearEquiv_apply] using
    map_sum (SplitQuaternion.conjILinearEquiv (R := R)) f s

@[simp, grind =] theorem conjITranspose_conjITranspose (A : Matrix m n (SplitQuaternion R)) :
    A.conjITranspose.conjITranspose = A := Matrix.ext fun i j ↦ by simp
@[simp, grind =] theorem conjITranspose_zero :
    (0 : Matrix m n (SplitQuaternion R)).conjITranspose = 0 := Matrix.ext fun i j ↦ by simp
@[simp, grind =] theorem conjITranspose_one [DecidableEq n] :
    (1 : Matrix n n (SplitQuaternion R)).conjITranspose = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]
@[simp, grind =] theorem conjITranspose_add (A B : Matrix m n (SplitQuaternion R)) :
    (A + B).conjITranspose = A.conjITranspose + B.conjITranspose := Matrix.ext fun i j ↦ by simp
@[simp, grind =] theorem conjITranspose_neg (A : Matrix m n (SplitQuaternion R)) :
    (-A).conjITranspose = -A.conjITranspose := Matrix.ext fun i j ↦ by simp
@[simp, grind =] theorem conjITranspose_sub (A B : Matrix m n (SplitQuaternion R)) :
    (A - B).conjITranspose = A.conjITranspose - B.conjITranspose := Matrix.ext fun i j ↦ by simp
@[simp, grind =] theorem conjITranspose_smul (r : R) (A : Matrix m n (SplitQuaternion R)) :
    (r • A).conjITranspose = r • A.conjITranspose := Matrix.ext fun i j ↦ by simp

/-- Anti-multiplicativity of `Matrix.conjITranspose`:
`(A * B).conjITranspose = B.conjITranspose * A.conjITranspose`. -/
@[simp, grind =]
theorem conjITranspose_mul [Fintype n] (A : Matrix m n (SplitQuaternion R))
    (B : Matrix n p (SplitQuaternion R)) :
    (A * B).conjITranspose = B.conjITranspose * A.conjITranspose :=
  Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, conjI_sum]

end CommRing

end ConjITranspose

section FrobeniusNorm

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma re_sum {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → SplitQuaternion R) :
    (∑ k ∈ s, f k).re = ∑ k ∈ s, (f k).re :=
  map_sum (AddMonoidHom.mk' (fun q : SplitQuaternion R ↦ q.re)
    (fun p q ↦ QuaternionAlgebra.re_add p q)) f s

/-- Squared Euclidean Frobenius norm `∑ i, ∑ j, SplitQuaternion.euclidNormSq (A i j)` of a real
split-quaternion matrix `A : Matrix m n (SplitQuaternion ℝ)`. -/
def splitQuatFrobNormSq (A : Matrix m n (SplitQuaternion ℝ)) : ℝ :=
  ∑ i, ∑ j, SplitQuaternion.euclidNormSq (A i j)

/-- Euclidean Frobenius norm `√(splitQuatFrobNormSq A)` of a real split-quaternion matrix. -/
noncomputable def splitQuatFrobNorm (A : Matrix m n (SplitQuaternion ℝ)) : ℝ :=
  Real.sqrt (splitQuatFrobNormSq A)

theorem splitQuatFrobNormSq_def (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatFrobNormSq A = ∑ i, ∑ j, SplitQuaternion.euclidNormSq (A i j) := by rfl

theorem splitQuatFrobNorm_def (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatFrobNorm A = Real.sqrt (splitQuatFrobNormSq A) := by rfl

/-- Trace representation of the squared Euclidean Frobenius norm:
`splitQuatFrobNormSq A = ((A * A.conjITranspose).trace).re`. -/
theorem splitQuatFrobNormSq_eq_trace_re (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatFrobNormSq A = ((A * A.conjITranspose).trace).re := by
  rw [Matrix.trace, re_sum, splitQuatFrobNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjITranspose_apply, SplitQuaternion.euclidNormSq_eq_re_mul_conjI]

/-- Nonnegativity of `Matrix.splitQuatFrobNormSq`. -/
theorem splitQuatFrobNormSq_nonneg (A : Matrix m n (SplitQuaternion ℝ)) :
    0 ≤ splitQuatFrobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ SplitQuaternion.euclidNormSq_nonneg _

/-- Positive definiteness of `Matrix.splitQuatFrobNormSq`: it vanishes if and only if `A = 0`. -/
@[simp, grind =]
theorem splitQuatFrobNormSq_eq_zero_iff {A : Matrix m n (SplitQuaternion ℝ)} :
    splitQuatFrobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [splitQuatFrobNormSq_def,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        SplitQuaternion.euclidNormSq_nonneg (A i j))] at h
    refine Matrix.ext fun i j ↦ ?_
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      SplitQuaternion.euclidNormSq_nonneg (A i j))] at hi
    exact SplitQuaternion.euclidNormSq_eq_zero_iff.mp (hi j (Finset.mem_univ j))
  · rintro rfl
    simp [splitQuatFrobNormSq_def, SplitQuaternion.euclidNormSq_def]

@[simp, grind =] theorem splitQuatFrobNormSq_zero :
    splitQuatFrobNormSq (0 : Matrix m n (SplitQuaternion ℝ)) = 0 :=
  splitQuatFrobNormSq_eq_zero_iff.mpr rfl

@[simp, grind =] theorem splitQuatFrobNormSq_conjITranspose (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatFrobNormSq A.conjITranspose = splitQuatFrobNormSq A := by
  rw [splitQuatFrobNormSq_def, splitQuatFrobNormSq_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [SplitQuaternion.euclidNormSq_def]

theorem splitQuatFrobNorm_nonneg (A : Matrix m n (SplitQuaternion ℝ)) :
    0 ≤ splitQuatFrobNorm A := Real.sqrt_nonneg _
@[simp, grind =] theorem splitQuatFrobNorm_sq (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatFrobNorm A ^ 2 = splitQuatFrobNormSq A := Real.sq_sqrt (splitQuatFrobNormSq_nonneg A)
@[simp, grind =] theorem splitQuatFrobNorm_eq_zero_iff {A : Matrix m n (SplitQuaternion ℝ)} :
    splitQuatFrobNorm A = 0 ↔ A = 0 := by
  rw [splitQuatFrobNorm_def, Real.sqrt_eq_zero (splitQuatFrobNormSq_nonneg A),
    splitQuatFrobNormSq_eq_zero_iff]
@[simp, grind =] theorem splitQuatFrobNorm_zero :
    splitQuatFrobNorm (0 : Matrix m n (SplitQuaternion ℝ)) = 0 :=
  splitQuatFrobNorm_eq_zero_iff.mpr rfl
@[simp, grind =] theorem splitQuatFrobNorm_conjITranspose (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatFrobNorm A.conjITranspose = splitQuatFrobNorm A := by
  rw [splitQuatFrobNorm_def, splitQuatFrobNorm_def, splitQuatFrobNormSq_conjITranspose]

/-- Scalar homogeneity of `Matrix.splitQuatFrobNormSq`: `‖r • A‖_F² = r² ‖A‖_F²`. -/
theorem splitQuatFrobNormSq_smul (r : ℝ) (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatFrobNormSq (r • A) = r ^ 2 * splitQuatFrobNormSq A := by
  rw [splitQuatFrobNormSq_def, splitQuatFrobNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, SplitQuaternion.euclidNormSq_def, QuaternionAlgebra.re_smul,
    QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
    smul_eq_mul]
  ring

/-- Scalar homogeneity of `Matrix.splitQuatFrobNorm`: `‖r • A‖_F = |r| * ‖A‖_F`. -/
@[simp, grind =] theorem splitQuatFrobNorm_smul (r : ℝ) (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatFrobNorm (r • A) = |r| * splitQuatFrobNorm A := by
  rw [splitQuatFrobNorm_def, splitQuatFrobNorm_def, splitQuatFrobNormSq_smul,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

/-- Negation invariance of `Matrix.splitQuatFrobNorm`: `‖-A‖_F = ‖A‖_F`. -/
@[simp, grind =] theorem splitQuatFrobNorm_neg (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatFrobNorm (-A) = splitQuatFrobNorm A := by
  rw [show (-A : Matrix m n (SplitQuaternion ℝ)) = (-1 : ℝ) • A by simp, splitQuatFrobNorm_smul]
  simp

private lemma euclidNormSq_add_le_aux (p q : SplitQuaternion ℝ) :
    SplitQuaternion.euclidNormSq (p + q) =
      SplitQuaternion.euclidNormSq p + SplitQuaternion.euclidNormSq q +
        2 * (p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK) := by
  simp only [SplitQuaternion.euclidNormSq_def, QuaternionAlgebra.re_add,
    QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]
  ring

private lemma real_inner_splitQuat_sq_le (A B : Matrix m n (SplitQuaternion ℝ)) :
    (∑ i : m, ∑ j : n,
        ((A i j).re * (B i j).re + (A i j).imI * (B i j).imI +
          (A i j).imJ * (B i j).imJ + (A i j).imK * (B i j).imK)) ^ 2 ≤
      splitQuatFrobNormSq A * splitQuatFrobNormSq B := by
  set f : (m × n) × Fin 4 → ℝ := fun ⟨⟨i, j⟩, a⟩ ↦
    match a with
    | 0 => (A i j).re | 1 => (A i j).imI | 2 => (A i j).imJ | 3 => (A i j).imK
  set g : (m × n) × Fin 4 → ℝ := fun ⟨⟨i, j⟩, a⟩ ↦
    match a with
    | 0 => (B i j).re | 1 => (B i j).imI | 2 => (B i j).imJ | 3 => (B i j).imK
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((m × n) × Fin 4)) f g
  have hfg : ∑ x : (m × n) × Fin 4, f x * g x =
      ∑ i : m, ∑ j : n,
        ((A i j).re * (B i j).re + (A i j).imI * (B i j).imI +
          (A i j).imJ * (B i j).imJ + (A i j).imK * (B i j).imK) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f, g, Fin.sum_univ_four, add_assoc]
  have hff : ∑ x : (m × n) × Fin 4, f x ^ 2 = splitQuatFrobNormSq A := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, splitQuatFrobNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f, SplitQuaternion.euclidNormSq_def, Fin.sum_univ_four, add_assoc]
  have hgg : ∑ x : (m × n) × Fin 4, g x ^ 2 = splitQuatFrobNormSq B := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, splitQuatFrobNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g, SplitQuaternion.euclidNormSq_def, Fin.sum_univ_four, add_assoc]
  rwa [hfg, hff, hgg] at hcs

/-- Triangle inequality for the Euclidean Frobenius norm on split-quaternion matrices:
`splitQuatFrobNorm (A + B) ≤ splitQuatFrobNorm A + splitQuatFrobNorm B`. -/
theorem splitQuatFrobNorm_add_le (A B : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatFrobNorm (A + B) ≤ splitQuatFrobNorm A + splitQuatFrobNorm B := by
  have hAB : splitQuatFrobNormSq (A + B) =
      splitQuatFrobNormSq A + splitQuatFrobNormSq B +
        2 * ∑ i : m, ∑ j : n,
          ((A i j).re * (B i j).re + (A i j).imI * (B i j).imI +
            (A i j).imJ * (B i j).imJ + (A i j).imK * (B i j).imK) := by
    rw [splitQuatFrobNormSq_def, splitQuatFrobNormSq_def, splitQuatFrobNormSq_def,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact euclidNormSq_add_le_aux (A i j) (B i j)
  have hcs := real_inner_splitQuat_sq_le A B
  have hprod : 0 ≤ splitQuatFrobNorm A * splitQuatFrobNorm B :=
    mul_nonneg (splitQuatFrobNorm_nonneg A) (splitQuatFrobNorm_nonneg B)
  have hcross : ∑ i : m, ∑ j : n,
      ((A i j).re * (B i j).re + (A i j).imI * (B i j).imI +
        (A i j).imJ * (B i j).imJ + (A i j).imK * (B i j).imK) ≤
      splitQuatFrobNorm A * splitQuatFrobNorm B := by
    have hsq : (∑ i : m, ∑ j : n,
        ((A i j).re * (B i j).re + (A i j).imI * (B i j).imI +
          (A i j).imJ * (B i j).imJ + (A i j).imK * (B i j).imK)) ^ 2 ≤
        (splitQuatFrobNorm A * splitQuatFrobNorm B) ^ 2 := by
      rw [mul_pow, splitQuatFrobNorm_sq, splitQuatFrobNorm_sq]
      exact hcs
    nlinarith [sq_nonneg ((∑ i : m, ∑ j : n,
        ((A i j).re * (B i j).re + (A i j).imI * (B i j).imI +
          (A i j).imJ * (B i j).imJ + (A i j).imK * (B i j).imK)) -
        splitQuatFrobNorm A * splitQuatFrobNorm B)]
  rw [splitQuatFrobNorm_def, Real.sqrt_le_left
    (add_nonneg (splitQuatFrobNorm_nonneg A) (splitQuatFrobNorm_nonneg B)), hAB]
  have hsqA := splitQuatFrobNorm_sq A
  have hsqB := splitQuatFrobNorm_sq B
  nlinarith

end FrobeniusNorm

/-! ### 2. Block `4m × 4n` real representation -/

section RealRepresentation

section Defs

variable {m n R : Type*} [Zero R] [One R] [Neg R]

/-- Block `4m × 4n` real matrix representation of `A : Matrix m n (SplitQuaternion R)`, arranged
into `4 × 4` blocks `[[A₀, -A₁, A₂, A₃], [A₁, A₀, A₃, -A₂], [A₂, A₃, A₀, -A₁], [A₃, -A₂, A₁, A₀]]`
matching `SplitQuaternion.toRealMatrix4` on each scalar entry. -/
def splitQuatToReal (A : Matrix m n (SplitQuaternion R)) :
    Matrix (Fin 4 × m) (Fin 4 × n) R :=
  Matrix.of fun p q ↦
    match p.1, q.1 with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => (A p.2 q.2).re
    | 1, 0 | 3, 2 => (A p.2 q.2).imI
    | 0, 1 | 2, 3 => -(A p.2 q.2).imI
    | 2, 0 | 0, 2 => (A p.2 q.2).imJ
    | 1, 3 | 3, 1 => -(A p.2 q.2).imJ
    | 3, 0 | 0, 3 | 1, 2 | 2, 1 => (A p.2 q.2).imK

theorem splitQuatToReal_def (A : Matrix m n (SplitQuaternion R)) :
    splitQuatToReal A = Matrix.of fun p q ↦
      match p.1, q.1 with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => (A p.2 q.2).re
      | 1, 0 | 3, 2 => (A p.2 q.2).imI
      | 0, 1 | 2, 3 => -(A p.2 q.2).imI
      | 2, 0 | 0, 2 => (A p.2 q.2).imJ
      | 1, 3 | 3, 1 => -(A p.2 q.2).imJ
      | 3, 0 | 0, 3 | 1, 2 | 2, 1 => (A p.2 q.2).imK := by rfl

/-- Left inverse `Matrix (Fin 4 × m) (Fin 4 × n) R → Matrix m n (SplitQuaternion R)` extracting
the first block column `(M (0, i) (0, j), M (1, i) (0, j), M (2, i) (0, j), M (3, i) (0, j))`. -/
def realToSplitQuat (M : Matrix (Fin 4 × m) (Fin 4 × n) R) : Matrix m n (SplitQuaternion R) :=
  Matrix.of fun i j ↦ ⟨M (0, i) (0, j), M (1, i) (0, j), M (2, i) (0, j), M (3, i) (0, j)⟩

theorem realToSplitQuat_def (M : Matrix (Fin 4 × m) (Fin 4 × n) R) :
    realToSplitQuat M = Matrix.of fun i j ↦
      ⟨M (0, i) (0, j), M (1, i) (0, j), M (2, i) (0, j), M (3, i) (0, j)⟩ := by rfl

@[simp, grind =] theorem realToSplitQuat_apply (M : Matrix (Fin 4 × m) (Fin 4 × n) R)
    (i : m) (j : n) :
    realToSplitQuat M i j =
      ⟨M (0, i) (0, j), M (1, i) (0, j), M (2, i) (0, j), M (3, i) (0, j)⟩ := by rfl

@[simp, grind =] theorem splitQuatToReal_apply_zero_zero (A : Matrix m n (SplitQuaternion R))
    (i : m) (j : n) : splitQuatToReal A (0, i) (0, j) = (A i j).re := by rfl
@[simp, grind =] theorem splitQuatToReal_apply_one_zero (A : Matrix m n (SplitQuaternion R))
    (i : m) (j : n) : splitQuatToReal A (1, i) (0, j) = (A i j).imI := by rfl
@[simp, grind =] theorem splitQuatToReal_apply_two_zero (A : Matrix m n (SplitQuaternion R))
    (i : m) (j : n) : splitQuatToReal A (2, i) (0, j) = (A i j).imJ := by rfl
@[simp, grind =] theorem splitQuatToReal_apply_three_zero (A : Matrix m n (SplitQuaternion R))
    (i : m) (j : n) : splitQuatToReal A (3, i) (0, j) = (A i j).imK := by rfl

/-- `Matrix.realToSplitQuat` is a left inverse to `Matrix.splitQuatToReal`. -/
@[simp, grind =] theorem realToSplitQuat_splitQuatToReal (A : Matrix m n (SplitQuaternion R)) :
    realToSplitQuat (splitQuatToReal A) = A := by ext i j <;> rfl

/-- The block real representation `Matrix.splitQuatToReal` is injective. -/
theorem splitQuatToReal_injective :
    Function.Injective (splitQuatToReal (m := m) (n := n) (R := R)) :=
  Function.LeftInverse.injective realToSplitQuat_splitQuatToReal

@[simp, grind =] theorem splitQuatToReal_inj {A B : Matrix m n (SplitQuaternion R)} :
    splitQuatToReal A = splitQuatToReal B ↔ A = B := splitQuatToReal_injective.eq_iff

/-- Submatrix extraction commutes with `Matrix.splitQuatToReal` via `Prod.map id`. -/
@[simp, grind =] theorem splitQuatToReal_submatrix {k l : Type*}
    (A : Matrix m n (SplitQuaternion R)) (r : k → m) (c : l → n) :
    splitQuatToReal (A.submatrix r c) =
      (splitQuatToReal A).submatrix (Prod.map id r) (Prod.map id c) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> rfl

end Defs

section CommRing

variable {m n p R : Type*} [CommRing R]

/-- Entrywise bridge between `Matrix.splitQuatToReal` and `SplitQuaternion.toRealMatrix4`:
`splitQuatToReal A (a, i) (b, j) = SplitQuaternion.toRealMatrix4 (A i j) a b`. -/
theorem splitQuatToReal_apply_eq_toRealMatrix4 (A : Matrix m n (SplitQuaternion R))
    (a b : Fin 4) (i : m) (j : n) :
    splitQuatToReal A (a, i) (b, j) = SplitQuaternion.toRealMatrix4 (A i j) a b := by
  rw [SplitQuaternion.toRealMatrix4_apply]
  fin_cases a <;> fin_cases b <;> rfl

@[simp, grind =] theorem splitQuatToReal_zero :
    splitQuatToReal (0 : Matrix m n (SplitQuaternion R)) = 0 := by
  ext ⟨a, i⟩ ⟨b, j⟩; rw [splitQuatToReal_apply_eq_toRealMatrix4]; simp

@[simp, grind =] theorem splitQuatToReal_one [DecidableEq n] :
    splitQuatToReal (1 : Matrix n n (SplitQuaternion R)) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [splitQuatToReal_apply_eq_toRealMatrix4]
  by_cases h : i = j
  · subst h; simp [Matrix.one_apply]
  · simp [h]

@[simp, grind =] theorem splitQuatToReal_eq_zero {A : Matrix m n (SplitQuaternion R)} :
    splitQuatToReal A = 0 ↔ A = 0 := by rw [← splitQuatToReal_zero, splitQuatToReal_inj]
@[simp, grind =] theorem splitQuatToReal_eq_one [DecidableEq n]
    {A : Matrix n n (SplitQuaternion R)} :
    splitQuatToReal A = 1 ↔ A = 1 := by rw [← splitQuatToReal_one, splitQuatToReal_inj]

@[simp, grind =] theorem splitQuatToReal_add (A B : Matrix m n (SplitQuaternion R)) :
    splitQuatToReal (A + B) = splitQuatToReal A + splitQuatToReal B := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [splitQuatToReal_apply_eq_toRealMatrix4, Matrix.add_apply, map_add]

@[simp, grind =] theorem splitQuatToReal_neg (A : Matrix m n (SplitQuaternion R)) :
    splitQuatToReal (-A) = -splitQuatToReal A := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [splitQuatToReal_apply_eq_toRealMatrix4, Matrix.neg_apply, map_neg]

@[simp, grind =] theorem splitQuatToReal_sub (A B : Matrix m n (SplitQuaternion R)) :
    splitQuatToReal (A - B) = splitQuatToReal A - splitQuatToReal B := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [splitQuatToReal_apply_eq_toRealMatrix4, Matrix.sub_apply, map_sub]

@[simp, grind =] theorem splitQuatToReal_smul (r : R) (A : Matrix m n (SplitQuaternion R)) :
    splitQuatToReal (r • A) = r • splitQuatToReal A := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [splitQuatToReal_apply_eq_toRealMatrix4, Matrix.smul_apply, map_smul]

/-- `Matrix.splitQuatToReal` preserves rectangular matrix multiplication. -/
@[simp, grind =]
theorem splitQuatToReal_mul [Fintype n] (A : Matrix m n (SplitQuaternion R))
    (B : Matrix n p (SplitQuaternion R)) :
    splitQuatToReal (A * B) = splitQuatToReal A * splitQuatToReal B := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [splitQuatToReal_apply_eq_toRealMatrix4, Matrix.mul_apply, map_sum,
    Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [splitQuatToReal_apply_eq_toRealMatrix4, splitQuatToReal_apply_eq_toRealMatrix4]

/-- `Matrix.splitQuatToReal` intertwines `conjITranspose` with matrix transpose `ᵀ`. -/
@[simp, grind =]
theorem splitQuatToReal_conjITranspose (A : Matrix m n (SplitQuaternion R)) :
    splitQuatToReal A.conjITranspose = (splitQuatToReal A)ᵀ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [splitQuatToReal_apply_eq_toRealMatrix4, conjITranspose_apply,
    SplitQuaternion.toRealMatrix4_conjI, transpose_apply, transpose_apply,
    splitQuatToReal_apply_eq_toRealMatrix4]

/-- The block split-signature matrix `diag(+I, +I, -I, -I)` on `Fin 4 × m`. -/
def splitSignatureMatrix (m : Type*) [DecidableEq m] : Matrix (Fin 4 × m) (Fin 4 × m) R :=
  Matrix.diagonal fun p ↦ if p.1.val < 2 then (1 : R) else -1

theorem splitSignatureMatrix_def (m : Type*) [DecidableEq m] :
    (splitSignatureMatrix m : Matrix (Fin 4 × m) (Fin 4 × m) R) =
      Matrix.diagonal fun p ↦ if p.1.val < 2 then (1 : R) else -1 := by rfl

@[simp, grind =] theorem splitSignatureMatrix_transpose [DecidableEq m] :
    (splitSignatureMatrix m : Matrix (Fin 4 × m) (Fin 4 × m) R)ᵀ = splitSignatureMatrix m := by
  rw [splitSignatureMatrix_def, diagonal_transpose]

@[simp, grind =] theorem splitSignatureMatrix_mul_self [Fintype m] [DecidableEq m] :
    (splitSignatureMatrix m : Matrix (Fin 4 × m) (Fin 4 × m) R) * splitSignatureMatrix m = 1 := by
  rw [splitSignatureMatrix_def, diagonal_mul_diagonal]
  convert Matrix.diagonal_one with ⟨a, i⟩
  fin_cases a <;> simp

/-- `Matrix.splitQuatToReal` intertwines quaternion conjugate transpose `ᴴ` with split-signature
conjugation of the transpose:
`splitQuatToReal Aᴴ = splitSignatureMatrix n * (splitQuatToReal A)ᵀ * splitSignatureMatrix m`. -/
theorem splitQuatToReal_conjTranspose [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (SplitQuaternion R)) :
    splitQuatToReal Aᴴ =
      splitSignatureMatrix n * (splitQuatToReal A)ᵀ * splitSignatureMatrix m := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [splitSignatureMatrix_def, splitSignatureMatrix_def, mul_diagonal, diagonal_mul,
    transpose_apply, splitQuatToReal_apply_eq_toRealMatrix4, splitQuatToReal_apply_eq_toRealMatrix4,
    conjTranspose_apply, SplitQuaternion.toRealMatrix4_apply, SplitQuaternion.toRealMatrix4_apply]
  fin_cases a <;> fin_cases b <;> simp

/-- Block orthogonal matrix representing right multiplication by `i` on `Fin 4 × m`:
`(a, b, c, d) ↦ (-b, a, d, -c)` entrywise. -/
def splitRightMulI (m : Type*) [DecidableEq m] : Matrix (Fin 4 × m) (Fin 4 × m) R :=
  Matrix.of fun p q ↦
    if p.2 = q.2 then
      match p.1, q.1 with | 0, 1 | 3, 2 => -1 | 1, 0 | 2, 3 => 1 | _, _ => 0
    else 0

theorem splitRightMulI_def (m : Type*) [DecidableEq m] :
    (splitRightMulI m : Matrix (Fin 4 × m) (Fin 4 × m) R) =
      Matrix.of fun p q ↦
        if p.2 = q.2 then
          match p.1, q.1 with | 0, 1 | 3, 2 => -1 | 1, 0 | 2, 3 => 1 | _, _ => 0
        else 0 := by rfl

/-- Block orthogonal permutation matrix representing right multiplication by `j` on `Fin 4 × m`:
`(a, b, c, d) ↦ (c, d, a, b)` entrywise. -/
def splitRightMulJ (m : Type*) [DecidableEq m] : Matrix (Fin 4 × m) (Fin 4 × m) R :=
  Matrix.of fun p q ↦
    if p.2 = q.2 then
      match p.1, q.1 with | 0, 2 | 1, 3 | 2, 0 | 3, 1 => 1 | _, _ => 0
    else 0

theorem splitRightMulJ_def (m : Type*) [DecidableEq m] :
    (splitRightMulJ m : Matrix (Fin 4 × m) (Fin 4 × m) R) =
      Matrix.of fun p q ↦
        if p.2 = q.2 then
          match p.1, q.1 with | 0, 2 | 1, 3 | 2, 0 | 3, 1 => 1 | _, _ => 0
        else 0 := by rfl

@[simp, grind =] theorem splitRightMulI_transpose [DecidableEq m] :
    (splitRightMulI m : Matrix (Fin 4 × m) (Fin 4 × m) R)ᵀ = -splitRightMulI m := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [transpose_apply, Matrix.neg_apply, splitRightMulI_def, of_apply, of_apply]
  by_cases h : i = j
  · subst h; fin_cases a <;> fin_cases b <;> simp
  · have h' : j ≠ i := Ne.symm h; simp [h, h']

@[simp, grind =] theorem splitRightMulJ_transpose [DecidableEq m] :
    (splitRightMulJ m : Matrix (Fin 4 × m) (Fin 4 × m) R)ᵀ = splitRightMulJ m := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [transpose_apply, splitRightMulJ_def, of_apply, of_apply]
  by_cases h : i = j
  · subst h; fin_cases a <;> fin_cases b <;> simp
  · have h' : j ≠ i := Ne.symm h; simp [h, h']

private lemma mul_splitRightMulI_apply [Fintype n] [DecidableEq n]
    (M : Matrix (Fin 4 × m) (Fin 4 × n) R) (a b : Fin 4) (i : m) (j : n) :
    (M * splitRightMulI (R := R) n) (a, i) (b, j) =
      match b with
      | 0 => M (a, i) (1, j) | 1 => -M (a, i) (0, j)
      | 2 => -M (a, i) (3, j) | 3 => M (a, i) (2, j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [splitRightMulI_def, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Fin.sum_univ_four]
  fin_cases b <;> simp

private lemma splitRightMulI_mul_apply [Fintype m] [DecidableEq m]
    (M : Matrix (Fin 4 × m) (Fin 4 × n) R) (a b : Fin 4) (i : m) (j : n) :
    (splitRightMulI (R := R) m * M) (a, i) (b, j) =
      match a with
      | 0 => -M (1, i) (b, j) | 1 => M (0, i) (b, j)
      | 2 => M (3, i) (b, j) | 3 => -M (2, i) (b, j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [splitRightMulI_def, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Fin.sum_univ_four]
  fin_cases a <;> simp

private lemma mul_splitRightMulJ_apply [Fintype n] [DecidableEq n]
    (M : Matrix (Fin 4 × m) (Fin 4 × n) R) (a b : Fin 4) (i : m) (j : n) :
    (M * splitRightMulJ (R := R) n) (a, i) (b, j) =
      match b with
      | 0 => M (a, i) (2, j) | 1 => M (a, i) (3, j)
      | 2 => M (a, i) (0, j) | 3 => M (a, i) (1, j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [splitRightMulJ_def, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Fin.sum_univ_four]
  fin_cases b <;> simp

private lemma splitRightMulJ_mul_apply [Fintype m] [DecidableEq m]
    (M : Matrix (Fin 4 × m) (Fin 4 × n) R) (a b : Fin 4) (i : m) (j : n) :
    (splitRightMulJ (R := R) m * M) (a, i) (b, j) =
      match a with
      | 0 => M (2, i) (b, j) | 1 => M (3, i) (b, j)
      | 2 => M (0, i) (b, j) | 3 => M (1, i) (b, j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [splitRightMulJ_def, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Fin.sum_univ_four]
  fin_cases a <;> simp

/-- Orthogonality of `Matrix.splitRightMulI`: `(splitRightMulI m)ᵀ * splitRightMulI m = 1`. -/
@[grind =] theorem splitRightMulI_transpose_mul_self [Fintype m] [DecidableEq m] :
    (splitRightMulI m : Matrix (Fin 4 × m) (Fin 4 × m) R)ᵀ * splitRightMulI m = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [splitRightMulI_transpose, Matrix.neg_mul, Matrix.neg_apply, mul_splitRightMulI_apply,
    splitRightMulI_def]
  by_cases h : i = j
  · subst h; fin_cases a <;> fin_cases b <;> simp
  · fin_cases a <;> fin_cases b <;> simp [h]

/-- Orthogonality of `Matrix.splitRightMulI`: `splitRightMulI m * (splitRightMulI m)ᵀ = 1`. -/
@[grind =] theorem splitRightMulI_mul_transpose_self [Fintype m] [DecidableEq m] :
    (splitRightMulI m : Matrix (Fin 4 × m) (Fin 4 × m) R) * (splitRightMulI m)ᵀ = 1 := by
  rw [splitRightMulI_transpose, Matrix.mul_neg]
  have h := splitRightMulI_transpose_mul_self (m := m) (R := R)
  rw [splitRightMulI_transpose, Matrix.neg_mul] at h
  exact h

/-- Orthogonality of `Matrix.splitRightMulJ`: `(splitRightMulJ m)ᵀ * splitRightMulJ m = 1`. -/
@[grind =] theorem splitRightMulJ_transpose_mul_self [Fintype m] [DecidableEq m] :
    (splitRightMulJ m : Matrix (Fin 4 × m) (Fin 4 × m) R)ᵀ * splitRightMulJ m = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [splitRightMulJ_transpose, mul_splitRightMulJ_apply, splitRightMulJ_def]
  by_cases h : i = j
  · subst h; fin_cases a <;> fin_cases b <;> simp
  · fin_cases a <;> fin_cases b <;> simp [h]

/-- Orthogonality of `Matrix.splitRightMulJ`: `splitRightMulJ m * (splitRightMulJ m)ᵀ = 1`. -/
@[grind =] theorem splitRightMulJ_mul_transpose_self [Fintype m] [DecidableEq m] :
    (splitRightMulJ m : Matrix (Fin 4 × m) (Fin 4 × m) R) * (splitRightMulJ m)ᵀ = 1 := by
  rw [splitRightMulJ_transpose]
  simpa only [splitRightMulJ_transpose] using splitRightMulJ_transpose_mul_self (m := m) (R := R)

/-- Every real representation matrix commutes with `Matrix.splitRightMulI`. -/
theorem splitQuatToReal_mul_splitRightMulI [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (SplitQuaternion R)) :
    splitQuatToReal A * splitRightMulI n = splitRightMulI m * splitQuatToReal A := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [mul_splitRightMulI_apply, splitRightMulI_mul_apply]
  fin_cases a <;> fin_cases b <;> simp [splitQuatToReal_def]

/-- Every real representation matrix commutes with `Matrix.splitRightMulJ`. -/
theorem splitQuatToReal_mul_splitRightMulJ [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (SplitQuaternion R)) :
    splitQuatToReal A * splitRightMulJ n = splitRightMulJ m * splitQuatToReal A := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [mul_splitRightMulJ_apply, splitRightMulJ_mul_apply]
  fin_cases a <;> fin_cases b <;> simp [splitQuatToReal_def]

/-- **Range characterization of `Matrix.splitQuatToReal`**: a block matrix
`M : Matrix (Fin 4 × m) (Fin 4 × n) R` lies in `Set.range splitQuatToReal` if and only if it
commutes with the two orthogonal right-multiplication symmetries `splitRightMulI` and
`splitRightMulJ`. -/
theorem mem_range_splitQuatToReal_iff [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {M : Matrix (Fin 4 × m) (Fin 4 × n) R} :
    M ∈ Set.range (splitQuatToReal (m := m) (n := n) (R := R)) ↔
      M * splitRightMulI n = splitRightMulI m * M ∧
        M * splitRightMulJ n = splitRightMulJ m * M := by
  refine ⟨fun ⟨A, hA⟩ ↦ hA ▸ ⟨splitQuatToReal_mul_splitRightMulI A,
      splitQuatToReal_mul_splitRightMulJ A⟩, fun ⟨hI, hJ⟩ ↦ ⟨realToSplitQuat M, ?_⟩⟩
  have hI_at (a b : Fin 4) (i : m) (j : n) :
      (M * splitRightMulI (R := R) n) (a, i) (b, j) =
        (splitRightMulI (R := R) m * M) (a, i) (b, j) := congr_fun₂ hI (a, i) (b, j)
  have hJ_at (a b : Fin 4) (i : m) (j : n) :
      (M * splitRightMulJ (R := R) n) (a, i) (b, j) =
        (splitRightMulJ (R := R) m * M) (a, i) (b, j) := congr_fun₂ hJ (a, i) (b, j)
  simp only [mul_splitRightMulI_apply, splitRightMulI_mul_apply] at hI_at
  simp only [mul_splitRightMulJ_apply, splitRightMulJ_mul_apply] at hJ_at
  ext ⟨a, i⟩ ⟨b, j⟩
  have e01 : M (0, i) (1, j) = -M (1, i) (0, j) := hI_at 0 0 i j
  have e11 : M (1, i) (1, j) = M (0, i) (0, j) := hI_at 1 0 i j
  have e21 : M (2, i) (1, j) = M (3, i) (0, j) := hI_at 2 0 i j
  have e31 : M (3, i) (1, j) = -M (2, i) (0, j) := hI_at 3 0 i j
  have e02 : M (0, i) (2, j) = M (2, i) (0, j) := hJ_at 0 0 i j
  have e12 : M (1, i) (2, j) = M (3, i) (0, j) := hJ_at 1 0 i j
  have e22 : M (2, i) (2, j) = M (0, i) (0, j) := hJ_at 2 0 i j
  have e32 : M (3, i) (2, j) = M (1, i) (0, j) := hJ_at 3 0 i j
  have e03 : M (0, i) (3, j) = M (3, i) (0, j) :=
    neg_inj.mp (by simpa only [e12] using hI_at 0 2 i j)
  have e13 : M (1, i) (3, j) = -M (2, i) (0, j) :=
    neg_eq_iff_eq_neg.mp (by simpa only [e02] using hI_at 1 2 i j)
  have e23 : M (2, i) (3, j) = -M (1, i) (0, j) :=
    neg_eq_iff_eq_neg.mp (by simpa only [e32] using hI_at 2 2 i j)
  have e33 : M (3, i) (3, j) = M (0, i) (0, j) :=
    neg_inj.mp (by simpa only [e22] using hI_at 3 2 i j)
  fin_cases a <;> fin_cases b <;>
    simp [splitQuatToReal_def, e01, e11, e21, e31, e02, e12, e22, e32, e03, e13, e23, e33]

/-- Trace formula for `Matrix.splitQuatToReal`:
`(splitQuatToReal A).trace = 4 * ∑ i, (A i i).re`. -/
@[simp, grind =] theorem trace_splitQuatToReal [Fintype n] (A : Matrix n n (SplitQuaternion R)) :
    (splitQuatToReal A).trace = 4 * ∑ i : n, (A i i).re := by
  rw [Matrix.trace, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htr : ∑ a : Fin 4, (splitQuatToReal A).diag (a, i) =
      (SplitQuaternion.toRealMatrix4 (A i i)).trace := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ splitQuatToReal_apply_eq_toRealMatrix4 A a a i i
  rw [htr, SplitQuaternion.trace_toRealMatrix4]

/-- Reindexing `splitQuatToReal` on `1 × 1` matrices along `Equiv.prodUnique (Fin 4) (Fin 1)`
recovers `SplitQuaternion.toRealMatrix4`. -/
theorem reindex_prodUnique_splitQuatToReal (q : SplitQuaternion R) :
    Matrix.reindex (Equiv.prodUnique (Fin 4) (Fin 1)) (Equiv.prodUnique (Fin 4) (Fin 1))
        (splitQuatToReal (Matrix.of fun _ _ : Fin 1 ↦ q)) =
      SplitQuaternion.toRealMatrix4 q := by
  ext a b
  simpa using splitQuatToReal_apply_eq_toRealMatrix4 (Matrix.of fun _ _ : Fin 1 ↦ q) a b 0 0

/-- Determinant formula for `Matrix.splitQuatToReal` on `1 × 1` matrices: it equals the square of
the split-quaternion reduced norm. -/
@[simp] theorem det_splitQuatToReal_fin_one (q : SplitQuaternion R) :
    (splitQuatToReal (Matrix.of fun _ _ : Fin 1 ↦ q)).det =
      QuaternionAlgebra.normForm (-1) 0 1 q ^ 2 := by
  rw [← Matrix.det_reindex_self (Equiv.prodUnique (Fin 4) (Fin 1)),
    reindex_prodUnique_splitQuatToReal, SplitQuaternion.det_toRealMatrix4]

end CommRing

/-- `Matrix.splitQuatToReal` bundled as an `R`-linear map. -/
def splitQuatToRealLinearMap (m n R : Type*) [CommRing R] :
    Matrix m n (SplitQuaternion R) →ₗ[R] Matrix (Fin 4 × m) (Fin 4 × n) R where
  toFun := splitQuatToReal
  map_add' := splitQuatToReal_add
  map_smul' := splitQuatToReal_smul

@[simp, grind =] theorem splitQuatToRealLinearMap_apply {m n R : Type*} [CommRing R]
    (A : Matrix m n (SplitQuaternion R)) :
    splitQuatToRealLinearMap m n R A = splitQuatToReal A := by rfl

/-- `Matrix.splitQuatToReal` on square matrices bundled as an `R`-algebra homomorphism. -/
def splitQuatToRealAlgHom (n R : Type*) [CommRing R] [Fintype n] [DecidableEq n] :
    Matrix n n (SplitQuaternion R) →ₐ[R] Matrix (Fin 4 × n) (Fin 4 × n) R :=
  AlgHom.ofLinearMap (splitQuatToRealLinearMap n n R) splitQuatToReal_one splitQuatToReal_mul

@[simp, grind =] theorem splitQuatToRealAlgHom_apply {n R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (A : Matrix n n (SplitQuaternion R)) :
    splitQuatToRealAlgHom n R A = splitQuatToReal A := by rfl

/-- Frobenius scaling identity over `ℝ`: the sum of squares of all entries of `splitQuatToReal A`
equals `4 * splitQuatFrobNormSq A`. -/
theorem sum_sq_splitQuatToReal {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (SplitQuaternion ℝ)) :
    ∑ p : Fin 4 × m, ∑ q : Fin 4 × n, (splitQuatToReal A p q) ^ 2 =
      4 * splitQuatFrobNormSq A := by
  have htr : ∑ p : Fin 4 × m, ∑ q : Fin 4 × n, (splitQuatToReal A p q) ^ 2 =
      (splitQuatToReal A * (splitQuatToReal A)ᵀ).trace := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [transpose_apply, sq]
  rw [htr, ← splitQuatToReal_conjITranspose, ← splitQuatToReal_mul, trace_splitQuatToReal,
    splitQuatFrobNormSq_eq_trace_re, Matrix.trace, re_sum]
  rfl

/-- Unsquared Frobenius scaling identity over `ℝ`:
`√(∑ p, ∑ q, (splitQuatToReal A p q) ^ 2) = 2 * splitQuatFrobNorm A`. -/
theorem sqrt_sum_sq_splitQuatToReal {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (SplitQuaternion ℝ)) :
    Real.sqrt (∑ p : Fin 4 × m, ∑ q : Fin 4 × n, (splitQuatToReal A p q) ^ 2) =
      2 * splitQuatFrobNorm A := by
  rw [sum_sq_splitQuatToReal, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), ← splitQuatFrobNorm_def]

end RealRepresentation

/-! ### 3. Block `2m × 2n` complex representation -/

section ComplexRepresentation

variable {m n p : Type*}

/-- Block `2m × 2n` complex representation of a real split-quaternion matrix
`A : Matrix m n (SplitQuaternion ℝ)`, given by
`[[A.map cFst, A.map cSnd], [A.map (star ∘ cSnd), A.map (star ∘ cFst)]]`. -/
def splitQuatToComplex (A : Matrix m n (SplitQuaternion ℝ)) : Matrix (m ⊕ m) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (A.map SplitQuaternion.cFst) (A.map SplitQuaternion.cSnd)
    (A.map (star ∘ SplitQuaternion.cSnd)) (A.map (star ∘ SplitQuaternion.cFst))

theorem splitQuatToComplex_def (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatToComplex A =
      Matrix.fromBlocks (A.map SplitQuaternion.cFst) (A.map SplitQuaternion.cSnd)
        (A.map (star ∘ SplitQuaternion.cSnd)) (A.map (star ∘ SplitQuaternion.cFst)) := by rfl

@[simp, grind =] theorem splitQuatToComplex_inl_inl (A : Matrix m n (SplitQuaternion ℝ))
    (i : m) (j : n) : splitQuatToComplex A (Sum.inl i) (Sum.inl j) =
      SplitQuaternion.cFst (A i j) := by rfl
@[simp, grind =] theorem splitQuatToComplex_inl_inr (A : Matrix m n (SplitQuaternion ℝ))
    (i : m) (j : n) : splitQuatToComplex A (Sum.inl i) (Sum.inr j) =
      SplitQuaternion.cSnd (A i j) := by rfl
@[simp, grind =] theorem splitQuatToComplex_inr_inl (A : Matrix m n (SplitQuaternion ℝ))
    (i : m) (j : n) : splitQuatToComplex A (Sum.inr i) (Sum.inl j) =
      star (SplitQuaternion.cSnd (A i j)) := by rfl
@[simp, grind =] theorem splitQuatToComplex_inr_inr (A : Matrix m n (SplitQuaternion ℝ))
    (i : m) (j : n) : splitQuatToComplex A (Sum.inr i) (Sum.inr j) =
      star (SplitQuaternion.cFst (A i j)) := by rfl

/-- Left inverse `Matrix (m ⊕ m) (n ⊕ n) ℂ → Matrix m n (SplitQuaternion ℝ)` recovering a
split-quaternion matrix from the top block row of its complex representation. -/
def complexToSplitQuat (M : Matrix (m ⊕ m) (n ⊕ n) ℂ) : Matrix m n (SplitQuaternion ℝ) :=
  Matrix.of fun i j ↦
    ⟨(M (Sum.inl i) (Sum.inl j)).re, (M (Sum.inl i) (Sum.inl j)).im,
      (M (Sum.inl i) (Sum.inr j)).re, (M (Sum.inl i) (Sum.inr j)).im⟩

theorem complexToSplitQuat_def (M : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    complexToSplitQuat M = Matrix.of fun i j ↦
      ⟨(M (Sum.inl i) (Sum.inl j)).re, (M (Sum.inl i) (Sum.inl j)).im,
        (M (Sum.inl i) (Sum.inr j)).re, (M (Sum.inl i) (Sum.inr j)).im⟩ := by rfl

@[simp, grind =] theorem complexToSplitQuat_apply (M : Matrix (m ⊕ m) (n ⊕ n) ℂ) (i : m) (j : n) :
    complexToSplitQuat M i j =
      ⟨(M (Sum.inl i) (Sum.inl j)).re, (M (Sum.inl i) (Sum.inl j)).im,
        (M (Sum.inl i) (Sum.inr j)).re, (M (Sum.inl i) (Sum.inr j)).im⟩ := by rfl

/-- `Matrix.complexToSplitQuat` is a left inverse to `Matrix.splitQuatToComplex`. -/
@[simp, grind =] theorem complexToSplitQuat_splitQuatToComplex
    (A : Matrix m n (SplitQuaternion ℝ)) :
    complexToSplitQuat (splitQuatToComplex A) = A := by ext i j <;> rfl

/-- The complex representation `Matrix.splitQuatToComplex` is injective. -/
theorem splitQuatToComplex_injective :
    Function.Injective (splitQuatToComplex (m := m) (n := n)) :=
  Function.LeftInverse.injective complexToSplitQuat_splitQuatToComplex

@[simp, grind =] theorem splitQuatToComplex_inj {A B : Matrix m n (SplitQuaternion ℝ)} :
    splitQuatToComplex A = splitQuatToComplex B ↔ A = B := splitQuatToComplex_injective.eq_iff

@[simp, grind =] theorem splitQuatToComplex_zero :
    splitQuatToComplex (0 : Matrix m n (SplitQuaternion ℝ)) = 0 := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp

@[simp, grind =] theorem splitQuatToComplex_one [DecidableEq n] :
    splitQuatToComplex (1 : Matrix n n (SplitQuaternion ℝ)) = 1 := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> by_cases h : i = j <;>
    simp [Matrix.one_apply, h]

@[simp, grind =] theorem splitQuatToComplex_add (A B : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatToComplex (A + B) = splitQuatToComplex A + splitQuatToComplex B := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp

@[simp, grind =] theorem splitQuatToComplex_neg (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatToComplex (-A) = -splitQuatToComplex A := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp

@[simp, grind =] theorem splitQuatToComplex_sub (A B : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatToComplex (A - B) = splitQuatToComplex A - splitQuatToComplex B := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp

@[simp, grind =] theorem splitQuatToComplex_smul (r : ℝ) (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatToComplex (r • A) = r • splitQuatToComplex A := by
  ext a b; rcases a with i | i <;> rcases b with j | j <;> simp

/-- `Matrix.splitQuatToComplex` preserves rectangular matrix multiplication. -/
@[simp, grind =]
theorem splitQuatToComplex_mul [Fintype n] (A : Matrix m n (SplitQuaternion ℝ))
    (B : Matrix n p (SplitQuaternion ℝ)) :
    splitQuatToComplex (A * B) = splitQuatToComplex A * splitQuatToComplex B := by
  ext r s
  rcases r with i | i <;> rcases s with j | j
  · rw [splitQuatToComplex_inl_inl, Matrix.mul_apply, SplitQuaternion.cFst_sum, Matrix.mul_apply,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  · rw [splitQuatToComplex_inl_inr, Matrix.mul_apply, SplitQuaternion.cSnd_sum, Matrix.mul_apply,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  · rw [splitQuatToComplex_inr_inl, Matrix.mul_apply, SplitQuaternion.cSnd_sum, star_sum,
      Matrix.mul_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [add_comm, mul_comm]
  · rw [splitQuatToComplex_inr_inr, Matrix.mul_apply, SplitQuaternion.cFst_sum, star_sum,
      Matrix.mul_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [add_comm, mul_comm]

/-- `Matrix.splitQuatToComplex` bundled as an `ℝ`-linear map. -/
def splitQuatToComplexLinearMap (m n : Type*) :
    Matrix m n (SplitQuaternion ℝ) →ₗ[ℝ] Matrix (m ⊕ m) (n ⊕ n) ℂ where
  toFun := splitQuatToComplex
  map_add' := splitQuatToComplex_add
  map_smul' := splitQuatToComplex_smul

@[simp, grind =] theorem splitQuatToComplexLinearMap_apply (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatToComplexLinearMap m n A = splitQuatToComplex A := by rfl

/-- `Matrix.splitQuatToComplex` on square matrices bundled as an `ℝ`-algebra homomorphism. -/
noncomputable def splitQuatToComplexAlgHom (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n (SplitQuaternion ℝ) →ₐ[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  AlgHom.ofLinearMap (splitQuatToComplexLinearMap n n) splitQuatToComplex_one
    splitQuatToComplex_mul

@[simp, grind =] theorem splitQuatToComplexAlgHom_apply [Fintype n] [DecidableEq n]
    (A : Matrix n n (SplitQuaternion ℝ)) :
    splitQuatToComplexAlgHom n A = splitQuatToComplex A := by rfl

/-- `Matrix.splitQuatToComplex` intertwines `conjITranspose` with complex conjugate transpose
`ᴴ`. -/
@[simp, grind =] theorem splitQuatToComplex_conjITranspose (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatToComplex A.conjITranspose = (splitQuatToComplex A)ᴴ := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp [conjTranspose_apply]

/-- **Range characterization of `Matrix.splitQuatToComplex`**: a block complex matrix
`M : Matrix (m ⊕ m) (n ⊕ n) ℂ` lies in `Set.range splitQuatToComplex` if and only if
`M.toBlocks₂₂ = M.toBlocks₁₁.map star ∧ M.toBlocks₂₁ = M.toBlocks₁₂.map star`. -/
theorem mem_range_splitQuatToComplex_iff {M : Matrix (m ⊕ m) (n ⊕ n) ℂ} :
    M ∈ Set.range (splitQuatToComplex (m := m) (n := n)) ↔
      M.toBlocks₂₂ = M.toBlocks₁₁.map star ∧ M.toBlocks₂₁ = M.toBlocks₁₂.map star := by
  refine ⟨fun ⟨A, hA⟩ ↦ hA ▸ ⟨Matrix.ext fun _ _ ↦ rfl, Matrix.ext fun _ _ ↦ rfl⟩,
    fun ⟨h₂₂, h₂₁⟩ ↦ ⟨complexToSplitQuat M, ?_⟩⟩
  ext r s
  rcases r with i | i <;> rcases s with j | j
  · apply Complex.ext <;> rfl
  · apply Complex.ext <;> rfl
  · simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, SplitQuaternion.cSnd_def] using
      (congr_fun₂ h₂₁ i j).symm
  · simpa [Matrix.toBlocks₂₂, Matrix.toBlocks₁₁, SplitQuaternion.cFst_def] using
      (congr_fun₂ h₂₂ i j).symm

/-- Trace formula for `Matrix.splitQuatToComplex`:
`(splitQuatToComplex A).trace = ((2 * ∑ i, (A i i).re : ℝ) : ℂ)`. -/
@[simp, grind =] theorem trace_splitQuatToComplex [Fintype n] (A : Matrix n n (SplitQuaternion ℝ)) :
    (splitQuatToComplex A).trace = ((2 * ∑ i : n, (A i i).re : ℝ) : ℂ) := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  simp only [diag_apply, splitQuatToComplex_inl_inl, splitQuatToComplex_inr_inr,
    ← Finset.sum_add_distrib]
  apply Complex.ext <;> simp [two_mul, Finset.sum_add_distrib]

/-- Reindexing `splitQuatToComplex` on `1 × 1` matrices along `finSumFinEquiv` recovers
`SplitQuaternion.toComplexMatrix`. -/
theorem reindex_finSumFinEquiv_splitQuatToComplex (q : SplitQuaternion ℝ) :
    Matrix.reindex (finSumFinEquiv (m := 1) (n := 1)) (finSumFinEquiv (m := 1) (n := 1))
        (splitQuatToComplex (Matrix.of fun _ _ : Fin 1 ↦ q)) =
      SplitQuaternion.toComplexMatrix q := by
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd 0
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 :=
    finSumFinEquiv_symm_apply_natAdd 0
  rw [SplitQuaternion.toComplexMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [h0, h1]

/-- Determinant formula for `Matrix.splitQuatToComplex` on `1 × 1` matrices: it equals the reduced
norm `normForm (-1) 0 1 q` coerced into `ℂ`. -/
@[simp] theorem det_splitQuatToComplex_fin_one (q : SplitQuaternion ℝ) :
    (splitQuatToComplex (Matrix.of fun _ _ : Fin 1 ↦ q)).det =
      ((QuaternionAlgebra.normForm (-1 : ℝ) 0 1 q : ℝ) : ℂ) := by
  rw [← Matrix.det_reindex_self (finSumFinEquiv (m := 1) (n := 1)),
    reindex_finSumFinEquiv_splitQuatToComplex, SplitQuaternion.det_toComplexMatrix]

end ComplexRepresentation

/-! ### 4. Split-quaternion `i`-Moore–Penrose pseudoinverse, CUR, and Ben-Israel iteration -/

section SplitQuatPinv

/-- A split-quaternion matrix `X : Matrix n m (SplitQuaternion R)` is an *`i`-Moore–Penrose
pseudoinverse* of `A : Matrix m n (SplitQuaternion R)` if it satisfies the four Penrose equations
with respect to `Matrix.conjITranspose`. -/
def IsSplitQuatMoorePenrose {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m n (SplitQuaternion R)) (X : Matrix n m (SplitQuaternion R)) : Prop :=
  A * X * A = A ∧ X * A * X = X ∧
    (A * X).conjITranspose = A * X ∧ (X * A).conjITranspose = X * A

theorem isSplitQuatMoorePenrose_def {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m n (SplitQuaternion R)) (X : Matrix n m (SplitQuaternion R)) :
    IsSplitQuatMoorePenrose A X ↔
      A * X * A = A ∧ X * A * X = X ∧
        (A * X).conjITranspose = A * X ∧ (X * A).conjITranspose = X * A := Iff.rfl

@[grind =] theorem isSplitQuatMoorePenrose_iff {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    {A : Matrix m n (SplitQuaternion R)} {X : Matrix n m (SplitQuaternion R)} :
    IsSplitQuatMoorePenrose A X ↔
      A * X * A = A ∧ X * A * X = X ∧
        (A * X).conjITranspose = A * X ∧ (X * A).conjITranspose = X * A := Iff.rfl

/-- Bridge between split-quaternion `i`-Moore–Penrose inverses and ordinary Moore–Penrose inverses
of `Matrix.splitQuatToReal` over any commutative ring with trivial star (in particular `ℝ`). -/
theorem isSplitQuatMoorePenrose_iff_real {m n R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    [Fintype m] [Fintype n] {A : Matrix m n (SplitQuaternion R)}
    {X : Matrix n m (SplitQuaternion R)} :
    IsSplitQuatMoorePenrose A X ↔
      IsMoorePenroseInverse (splitQuatToReal A) (splitQuatToReal X) := by
  rw [isSplitQuatMoorePenrose_iff, isMoorePenroseInverse_iff, Matrix.IsHermitian,
    Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial]
  simp only [← splitQuatToReal_mul, ← splitQuatToReal_conjITranspose, splitQuatToReal_inj]

private lemma isMoorePenroseInverse_orthogonal_conj
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : Matrix m n ℝ} {G : Matrix n m ℝ} {U : Matrix m m ℝ} {V : Matrix n n ℝ}
    (hU1 : Uᵀ * U = 1) (hV1 : Vᵀ * V = 1) (hG : IsMoorePenroseInverse M G) :
    IsMoorePenroseInverse (U * M * Vᵀ) (V * G * Uᵀ) := by
  have h1 : (U * M * Vᵀ) * (V * G * Uᵀ) = U * (M * G) * Uᵀ := by
    calc (U * M * Vᵀ) * (V * G * Uᵀ)
        = U * M * (Vᵀ * V) * G * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (M * G) * Uᵀ := by rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (V * G * Uᵀ) * (U * M * Vᵀ) = V * (G * M) * Vᵀ := by
    calc (V * G * Uᵀ) * (U * M * Vᵀ)
        = V * G * (Uᵀ * U) * M * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (G * M) * Vᵀ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (U * M * Vᵀ) * (V * G * Uᵀ) * (U * M * Vᵀ)
        = U * (M * G) * (Uᵀ * U) * M * Vᵀ := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = U * (M * G * M) * Vᵀ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * M * Vᵀ := by rw [hG.1]
  · calc (V * G * Uᵀ) * (U * M * Vᵀ) * (V * G * Uᵀ)
        = V * (G * M) * (Vᵀ * V) * G * Uᵀ := by rw [h2]; simp only [Matrix.mul_assoc]
      _ = V * (G * M * G) * Uᵀ := by rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * G * Uᵀ := by rw [hG.2.1]
  · rw [h1, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, ← conjTranspose_eq_transpose_of_trivial (M * G), hG.2.2.1.eq]
    simp only [Matrix.mul_assoc]
  · rw [h2, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, ← conjTranspose_eq_transpose_of_trivial (G * M), hG.2.2.2.eq]
    simp only [Matrix.mul_assoc]

private lemma pinv_comm_of_orthogonal_intertwine
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : Matrix m n ℝ} {U : Matrix m m ℝ} {V : Matrix n n ℝ}
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1) (hV2 : V * Vᵀ = 1) (hcomm : M * V = U * M) :
    M.pinv * U = V * M.pinv := by
  have hM : Uᵀ * M * V = M := by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have hMP := isMoorePenroseInverse_orthogonal_conj
    (U := Uᵀ) (V := Vᵀ)
    (by simpa only [transpose_transpose] using hU2)
    (by simpa only [transpose_transpose] using hV2)
    (isMoorePenroseInverse_pinv M)
  rw [transpose_transpose, transpose_transpose, hM] at hMP
  have heq : Vᵀ * M.pinv * U = M.pinv := eq_pinv_iff_isMoorePenroseInverse.mpr hMP
  calc M.pinv * U = (V * Vᵀ) * M.pinv * U := by rw [hV2, Matrix.one_mul]
    _ = V * (Vᵀ * M.pinv * U) := by simp only [Matrix.mul_assoc]
    _ = V * M.pinv := by rw [heq]

/-- The real Moore–Penrose pseudoinverse of `splitQuatToReal A` lies in the range of
`Matrix.splitQuatToReal`. -/
theorem pinv_splitQuatToReal_mem_range {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (SplitQuaternion ℝ)) :
    (splitQuatToReal A).pinv ∈ Set.range (splitQuatToReal (m := n) (n := m) (R := ℝ)) := by
  classical
  rw [mem_range_splitQuatToReal_iff]
  exact ⟨pinv_comm_of_orthogonal_intertwine
      splitRightMulI_transpose_mul_self splitRightMulI_mul_transpose_self
      splitRightMulI_mul_transpose_self (splitQuatToReal_mul_splitRightMulI A),
    pinv_comm_of_orthogonal_intertwine
      splitRightMulJ_transpose_mul_self splitRightMulJ_mul_transpose_self
      splitRightMulJ_mul_transpose_self (splitQuatToReal_mul_splitRightMulJ A)⟩

section PinvAPI

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The canonical **split-quaternion `i`-Moore–Penrose pseudoinverse**
`realToSplitQuat (splitQuatToReal A).pinv` of `A : Matrix m n (SplitQuaternion ℝ)`. -/
noncomputable def splitQuatPinv (A : Matrix m n (SplitQuaternion ℝ)) :
    Matrix n m (SplitQuaternion ℝ) :=
  realToSplitQuat (splitQuatToReal A).pinv

theorem splitQuatPinv_def (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatPinv A = realToSplitQuat (splitQuatToReal A).pinv := by rfl

/-- `Matrix.splitQuatToReal` intertwines `Matrix.splitQuatPinv` with `Matrix.pinv`. -/
@[simp, grind =] theorem splitQuatToReal_splitQuatPinv (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatToReal (splitQuatPinv A) = (splitQuatToReal A).pinv := by
  obtain ⟨X, hX⟩ := pinv_splitQuatToReal_mem_range A
  rw [splitQuatPinv_def, ← hX, realToSplitQuat_splitQuatToReal]

/-- `splitQuatPinv A` satisfies all four split-quaternion `i`-Moore–Penrose equations for `A`. -/
theorem isSplitQuatMoorePenrose_splitQuatPinv (A : Matrix m n (SplitQuaternion ℝ)) :
    IsSplitQuatMoorePenrose A (splitQuatPinv A) := by
  rw [isSplitQuatMoorePenrose_iff_real, splitQuatToReal_splitQuatPinv]
  exact isMoorePenroseInverse_pinv (splitQuatToReal A)

/-- Uniqueness characterization of `Matrix.splitQuatPinv`:
`X = splitQuatPinv A ↔ IsSplitQuatMoorePenrose A X`. -/
theorem eq_splitQuatPinv_iff {A : Matrix m n (SplitQuaternion ℝ)}
    {X : Matrix n m (SplitQuaternion ℝ)} :
    X = splitQuatPinv A ↔ IsSplitQuatMoorePenrose A X := by
  rw [← splitQuatToReal_inj, splitQuatToReal_splitQuatPinv, eq_pinv_iff_isMoorePenroseInverse,
    isSplitQuatMoorePenrose_iff_real]

/-- Symmetric uniqueness characterization of `Matrix.splitQuatPinv`. -/
theorem splitQuatPinv_eq_iff {A : Matrix m n (SplitQuaternion ℝ)}
    {X : Matrix n m (SplitQuaternion ℝ)} :
    splitQuatPinv A = X ↔ IsSplitQuatMoorePenrose A X := by
  rw [eq_comm, eq_splitQuatPinv_iff]

@[simp, grind =] theorem mul_splitQuatPinv_mul_self (A : Matrix m n (SplitQuaternion ℝ)) :
    A * splitQuatPinv A * A = A := (isSplitQuatMoorePenrose_splitQuatPinv A).1
@[simp, grind =] theorem splitQuatPinv_mul_self_mul_splitQuatPinv
    (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatPinv A * A * splitQuatPinv A = splitQuatPinv A :=
  (isSplitQuatMoorePenrose_splitQuatPinv A).2.1
/-- Third `i`-Penrose condition: `(A * splitQuatPinv A).conjITranspose = A * splitQuatPinv A`. -/
theorem conjITranspose_mul_splitQuatPinv (A : Matrix m n (SplitQuaternion ℝ)) :
    (A * splitQuatPinv A).conjITranspose = A * splitQuatPinv A :=
  (isSplitQuatMoorePenrose_splitQuatPinv A).2.2.1

/-- Fourth `i`-Penrose condition: `(splitQuatPinv A * A).conjITranspose = splitQuatPinv A * A`. -/
theorem conjITranspose_splitQuatPinv_mul (A : Matrix m n (SplitQuaternion ℝ)) :
    (splitQuatPinv A * A).conjITranspose = splitQuatPinv A * A :=
  (isSplitQuatMoorePenrose_splitQuatPinv A).2.2.2

@[simp, grind =] theorem splitQuatPinv_zero :
    splitQuatPinv (0 : Matrix m n (SplitQuaternion ℝ)) = 0 := by
  rw [splitQuatPinv_eq_iff, isSplitQuatMoorePenrose_iff]; simp

@[simp, grind =] theorem splitQuatPinv_one [DecidableEq n] :
    splitQuatPinv (1 : Matrix n n (SplitQuaternion ℝ)) = 1 := by
  rw [splitQuatPinv_eq_iff, isSplitQuatMoorePenrose_iff]; simp

@[simp, grind =] theorem splitQuatPinv_splitQuatPinv (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatPinv (splitQuatPinv A) = A := by
  apply splitQuatToReal_injective
  rw [splitQuatToReal_splitQuatPinv, splitQuatToReal_splitQuatPinv, pinv_pinv]

@[simp, grind =] theorem splitQuatPinv_conjITranspose (A : Matrix m n (SplitQuaternion ℝ)) :
    splitQuatPinv A.conjITranspose = (splitQuatPinv A).conjITranspose := by
  apply splitQuatToReal_injective
  rw [splitQuatToReal_splitQuatPinv, splitQuatToReal_conjITranspose,
    splitQuatToReal_conjITranspose, splitQuatToReal_splitQuatPinv,
    ← conjTranspose_eq_transpose_of_trivial, ← conjTranspose_eq_transpose_of_trivial,
    pinv_conjTranspose]

/-- For an invertible square split-quaternion matrix `A` (`hA : IsUnit A`), `splitQuatPinv A`
coincides with its two-sided unit inverse `↑hA.unit⁻¹`. -/
theorem IsUnit.splitQuatPinv_eq_inv [DecidableEq n] {A : Matrix n n (SplitQuaternion ℝ)}
    (hA : IsUnit A) : splitQuatPinv A = ↑hA.unit⁻¹ := by
  rw [splitQuatPinv_eq_iff, isSplitQuatMoorePenrose_iff]
  have h1 : A * (↑hA.unit⁻¹ : Matrix n n (SplitQuaternion ℝ)) = 1 := by
    simpa only [IsUnit.unit_spec] using hA.unit.mul_inv
  have h2 : (↑hA.unit⁻¹ : Matrix n n (SplitQuaternion ℝ)) * A = 1 := by
    simpa only [IsUnit.unit_spec] using hA.unit.inv_mul
  rw [h1, h2, Matrix.one_mul, Matrix.one_mul, conjITranspose_one]
  exact ⟨rfl, rfl, rfl, rfl⟩

end PinvAPI

end SplitQuatPinv

section SplitQuatCUR

variable {m n p q : Type*}

/-- Split-quaternion **CUR / skeleton approximation**
`A(:, J) * splitQuatPinv (A(I, J)) * A(I, :)` with row selector `I : p → m` and column selector
`J : q → n`. -/
noncomputable def splitQuatCurApprox [Fintype p] [Fintype q]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : p → m) (J : q → n) :
    Matrix m n (SplitQuaternion ℝ) :=
  A.submatrix id J * splitQuatPinv (A.submatrix I J) * A.submatrix I id

theorem splitQuatCurApprox_def [Fintype p] [Fintype q]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : p → m) (J : q → n) :
    splitQuatCurApprox A I J =
      A.submatrix id J * splitQuatPinv (A.submatrix I J) * A.submatrix I id := by rfl

/-- Optimal split-quaternion **CUR core matrix**
`U = splitQuatPinv (A(:, J)) * A * splitQuatPinv (A(I, :))`. -/
noncomputable def splitQuatCurCore [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : p → m) (J : q → n) :
    Matrix q p (SplitQuaternion ℝ) :=
  splitQuatPinv (A.submatrix id J) * A * splitQuatPinv (A.submatrix I id)

theorem splitQuatCurCore_def [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : p → m) (J : q → n) :
    splitQuatCurCore A I J =
      splitQuatPinv (A.submatrix id J) * A * splitQuatPinv (A.submatrix I id) := by rfl

@[simp, grind =] theorem splitQuatCurApprox_zero [Fintype p] [Fintype q] (I : p → m) (J : q → n) :
    splitQuatCurApprox (0 : Matrix m n (SplitQuaternion ℝ)) I J = 0 := by
  simp [splitQuatCurApprox_def]

@[simp, grind =] theorem splitQuatCurCore_zero [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (I : p → m) (J : q → n) :
    splitQuatCurCore (0 : Matrix m n (SplitQuaternion ℝ)) I J = 0 := by
  simp [splitQuatCurCore_def]

/-- `Matrix.splitQuatToReal` intertwines `Matrix.splitQuatCurApprox` with `Matrix.pinvCurApprox`
on `splitQuatToReal A`. -/
theorem splitQuatToReal_splitQuatCurApprox [Fintype p] [Fintype q]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : p → m) (J : q → n) :
    splitQuatToReal (splitQuatCurApprox A I J) =
      (splitQuatToReal A).pinvCurApprox (Prod.map id I) (Prod.map id J) := by
  rw [splitQuatCurApprox_def, pinvCurApprox_def, splitQuatToReal_mul, splitQuatToReal_mul,
    splitQuatToReal_splitQuatPinv, splitQuatToReal_submatrix, splitQuatToReal_submatrix,
    splitQuatToReal_submatrix, Prod.map_id, Prod.map_id]

/-- Intersection interpolation: `splitQuatCurApprox A I J` always agrees with `A` on the sampled
submatrix `I × J`. -/
@[simp] theorem submatrix_splitQuatCurApprox_self [Fintype p] [Fintype q]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : p → m) (J : q → n) :
    (splitQuatCurApprox A I J).submatrix I J = A.submatrix I J := by
  apply splitQuatToReal_injective
  rw [splitQuatToReal_submatrix, splitQuatToReal_splitQuatCurApprox, submatrix_pinvCurApprox_self,
    splitQuatToReal_submatrix]

/-- **Exact split-quaternion CUR recovery**: if `splitQuatToReal (A.submatrix I J)` has the same
rank as `splitQuatToReal A`, then `splitQuatCurApprox A I J = A`. -/
theorem splitQuatCurApprox_eq_self_of_rank_eq [Finite n] [Fintype p] [Fintype q]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : p → m) (J : q → n)
    (hrank : (splitQuatToReal (A.submatrix I J)).rank = (splitQuatToReal A).rank) :
    splitQuatCurApprox A I J = A := by
  apply splitQuatToReal_injective
  rw [splitQuatToReal_splitQuatCurApprox]
  exact pinvCurApprox_eq_self_of_rank_eq (splitQuatToReal A) (Prod.map id I) (Prod.map id J)
    (by rwa [← splitQuatToReal_submatrix])

/-- **Exact split-quaternion CUR core recovery**: under the same rank-preservation condition
`(splitQuatToReal (A.submatrix I J)).rank = (splitQuatToReal A).rank`, the optimal core matrix
`U = splitQuatCurCore A I J` satisfies `A(:, J) * U * A(I, :) = A`. -/
theorem splitQuatCurCore_mul_eq_self_of_rank_eq [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : p → m) (J : q → n)
    (hrank : (splitQuatToReal (A.submatrix I J)).rank = (splitQuatToReal A).rank) :
    A.submatrix id J * splitQuatCurCore A I J * A.submatrix I id = A := by
  have hcur : A.submatrix id J * splitQuatPinv (A.submatrix I J) * A.submatrix I id = A :=
    splitQuatCurApprox_eq_self_of_rank_eq A I J hrank
  calc A.submatrix id J * splitQuatCurCore A I J * A.submatrix I id
      = A.submatrix id J * (splitQuatPinv (A.submatrix id J) *
          (A.submatrix id J * splitQuatPinv (A.submatrix I J) * A.submatrix I id) *
          splitQuatPinv (A.submatrix I id)) * A.submatrix I id := by
          rw [splitQuatCurCore_def, hcur]
    _ = (A.submatrix id J * splitQuatPinv (A.submatrix id J) * A.submatrix id J) *
          splitQuatPinv (A.submatrix I J) *
          (A.submatrix I id * splitQuatPinv (A.submatrix I id) * A.submatrix I id) := by
          simp only [Matrix.mul_assoc]
    _ = A.submatrix id J * splitQuatPinv (A.submatrix I J) * A.submatrix I id := by
          rw [mul_splitQuatPinv_mul_self, mul_splitQuatPinv_mul_self]
    _ = A := hcur

end SplitQuatCUR

section SplitQuatBenIsrael

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- Split-quaternion Ben-Israel–Cohen (Newton–Schulz) iteration for `A`, initialized at
`X_0 = α • A.conjITranspose` and updated by `X_{k+1} = benIsraelStep A X_k`. -/
def splitQuatBenIsraelIter (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) :
    ℕ → Matrix n m (SplitQuaternion ℝ)
  | 0 => α • A.conjITranspose
  | k + 1 => benIsraelStep A (splitQuatBenIsraelIter A α k)

@[simp, grind =] theorem splitQuatBenIsraelIter_zero (A : Matrix m n (SplitQuaternion ℝ))
    (α : ℝ) : splitQuatBenIsraelIter A α 0 = α • A.conjITranspose := by rfl
@[simp, grind =] theorem splitQuatBenIsraelIter_succ (A : Matrix m n (SplitQuaternion ℝ))
    (α : ℝ) (k : ℕ) :
    splitQuatBenIsraelIter A α (k + 1) = benIsraelStep A (splitQuatBenIsraelIter A α k) := by rfl

@[simp, grind =] theorem splitQuatBenIsraelIter_zero_matrix (α : ℝ) (k : ℕ) :
    splitQuatBenIsraelIter (0 : Matrix m n (SplitQuaternion ℝ)) α k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- `Matrix.splitQuatToReal` intertwines `Matrix.benIsraelStep` on split-quaternion matrices with
`Matrix.benIsraelStep` on their real representations. -/
theorem splitQuatToReal_benIsraelStep (A : Matrix m n (SplitQuaternion ℝ))
    (X : Matrix n m (SplitQuaternion ℝ)) :
    splitQuatToReal (benIsraelStep A X) =
      benIsraelStep (splitQuatToReal A) (splitQuatToReal X) := by
  rw [benIsraelStep_def, benIsraelStep_def, splitQuatToReal_mul, splitQuatToReal_sub,
    two_smul, two_smul, splitQuatToReal_add, splitQuatToReal_one, splitQuatToReal_mul]

/-- `Matrix.splitQuatToReal` intertwines `Matrix.splitQuatBenIsraelIter` with
`Matrix.benIsraelIter`. -/
theorem splitQuatToReal_splitQuatBenIsraelIter (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ)
    (k : ℕ) :
    splitQuatToReal (splitQuatBenIsraelIter A α k) = benIsraelIter (splitQuatToReal A) α k := by
  induction k with
  | zero =>
    rw [splitQuatBenIsraelIter_zero, benIsraelIter_zero, splitQuatToReal_smul,
      splitQuatToReal_conjITranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, id_eq]
  | succ k ih =>
    rw [splitQuatBenIsraelIter_succ, benIsraelIter_succ, splitQuatToReal_benIsraelStep, ih]

open scoped Matrix.Norms.L2Operator in
/-- **Quadratic convergence of split-quaternion Ben-Israel–Cohen iteration**: if `0 < α` and
`α * ‖splitQuatToReal A‖ ^ 2 < 2`, then `splitQuatToReal (splitQuatBenIsraelIter A α k)` converges
to `splitQuatToReal (splitQuatPinv A)` as `k → ∞`. -/
theorem tendsto_splitQuatBenIsraelIter_pinv [DecidableEq n] (A : Matrix m n (SplitQuaternion ℝ))
    {α : ℝ} (hα : 0 < α) (hαA : α * ‖splitQuatToReal A‖ ^ 2 < 2) :
    Tendsto (fun k ↦ splitQuatToReal (splitQuatBenIsraelIter A α k)) atTop
      (𝓝 (splitQuatToReal (splitQuatPinv A))) := by
  simp_rw [splitQuatToReal_splitQuatBenIsraelIter, splitQuatToReal_splitQuatPinv]
  exact tendsto_benIsraelIter_pinv (splitQuatToReal A) hα hαA

open scoped Matrix.Norms.L2Operator in
/-- **Frobenius-norm convergence of split-quaternion Ben-Israel–Cohen iteration**: under `0 < α`
and `α * ‖splitQuatToReal A‖ ^ 2 < 2`, `splitQuatFrobNorm (splitQuatBenIsraelIter A α k -
splitQuatPinv A) → 0` as `k → ∞`. -/
theorem tendsto_splitQuatFrobNorm_splitQuatBenIsraelIter_sub_pinv [DecidableEq n]
    (A : Matrix m n (SplitQuaternion ℝ)) {α : ℝ} (hα : 0 < α)
    (hαA : α * ‖splitQuatToReal A‖ ^ 2 < 2) :
    Tendsto (fun k ↦ splitQuatFrobNorm (splitQuatBenIsraelIter A α k - splitQuatPinv A))
      atTop (𝓝 0) := by
  have hreal : Tendsto
      (fun k ↦ splitQuatToReal (splitQuatBenIsraelIter A α k - splitQuatPinv A)) atTop (𝓝 0) := by
    simp_rw [splitQuatToReal_sub]
    simpa only [sub_self] using (tendsto_splitQuatBenIsraelIter_pinv A hα hαA).sub_const
      (splitQuatToReal (splitQuatPinv A))
  have hcont : Continuous
      (fun M : Matrix (Fin 4 × n) (Fin 4 × m) ℝ ↦
        ∑ p : Fin 4 × n, ∑ q : Fin 4 × m, (M p q) ^ 2) := by
    fun_prop
  have hsq : Tendsto
      (fun k ↦ ∑ p : Fin 4 × n, ∑ q : Fin 4 × m,
        (splitQuatToReal (splitQuatBenIsraelIter A α k - splitQuatPinv A) p q) ^ 2)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero] using (hcont.tendsto 0).comp hreal
  have hfrobSq : Tendsto
      (fun k ↦ splitQuatFrobNormSq (splitQuatBenIsraelIter A α k - splitQuatPinv A))
      atTop (𝓝 0) := by
    have hfun : (fun k ↦ splitQuatFrobNormSq (splitQuatBenIsraelIter A α k - splitQuatPinv A)) =
        fun k ↦ (1 / 4 : ℝ) * ∑ p : Fin 4 × n, ∑ q : Fin 4 × m,
          (splitQuatToReal (splitQuatBenIsraelIter A α k - splitQuatPinv A) p q) ^ 2 := by
      funext k; rw [sum_sq_splitQuatToReal]; ring
    rw [hfun]
    simpa only [mul_zero] using hsq.const_mul (1 / 4 : ℝ)
  simpa only [splitQuatFrobNorm_def, Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hfrobSq

end SplitQuatBenIsrael

/-! ### 5. Concrete positive and negative witnesses -/

section Witnesses

/-- Positive and negative witnesses for `Matrix.mem_range_splitQuatToReal_iff` on `Fin 2 × Fin 2`:
`splitQuatToReal 1` lies in the range, whereas the rank-one matrix unit `Matrix.single (0, 0)
(0, 0) 1` does not. -/
theorem exists_mem_and_not_mem_range_splitQuatToReal_fin_two :
    (∃ M : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ,
      M ∈ Set.range (splitQuatToReal (m := Fin 2) (n := Fin 2) (R := ℝ))) ∧
    (∃ M : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ,
      M ∉ Set.range (splitQuatToReal (m := Fin 2) (n := Fin 2) (R := ℝ))) := by
  refine ⟨⟨1, 1, splitQuatToReal_one⟩,
    ⟨Matrix.single ((0 : Fin 4), (0 : Fin 2)) ((0 : Fin 4), (0 : Fin 2)) (1 : ℝ), ?_⟩⟩
  rintro ⟨A, hA⟩
  have h00 := congr_fun₂ hA (0, 0) (0, 0)
  have h11 := congr_fun₂ hA (1, 0) (1, 0)
  simp [splitQuatToReal_def] at h00 h11
  linarith

/-- Positive witness for `Matrix.splitQuatPinv` on a parabolic (zero-divisor) split quaternion:
on the `1 × 1` matrix with entry `p = i + j` (which satisfies `p * p = 0`), the `i`-Moore–Penrose
pseudoinverse has entry `(1 / 4 : ℝ) • (-i + j)`. -/
theorem splitQuatPinv_parabolic_fin_one :
    let p : SplitQuaternion ℝ := SplitQuaternion.i + SplitQuaternion.j
    let x : SplitQuaternion ℝ := (1 / 4 : ℝ) • (-SplitQuaternion.i + SplitQuaternion.j)
    splitQuatPinv (Matrix.of fun _ _ : Fin 1 ↦ p) = Matrix.of fun _ _ : Fin 1 ↦ x := by
  intro p x
  rw [splitQuatPinv_eq_iff, isSplitQuatMoorePenrose_iff]
  have hpxp : p * x * p = p := by ext <;> simp [p, x] <;> norm_num
  have hxpx : x * p * x = x := by ext <;> simp [p, x] <;> norm_num
  have hpxc : SplitQuaternion.conjI (p * x) = p * x := by ext <;> simp [p, x]
  have hxpc : SplitQuaternion.conjI (x * p) = x * p := by ext <;> simp [p, x]
  refine ⟨Matrix.ext fun a b ↦ ?_, Matrix.ext fun a b ↦ ?_, Matrix.ext fun a b ↦ ?_,
    Matrix.ext fun a b ↦ ?_⟩
  · simpa [Matrix.mul_apply] using hpxp
  · simpa [Matrix.mul_apply] using hxpx
  · simpa [Matrix.mul_apply] using hpxc
  · simpa [Matrix.mul_apply] using hxpc

/-- Positive and negative witnesses for `Matrix.IsSplitQuatMoorePenrose` on `Fin 2 × Fin 2`:
for `P = Matrix.of ![![1, 0], ![0, 0]]`, `splitQuatPinv P = P`, whereas
`L = Matrix.of ![![1, 0], ![i, 0]]` is not an `i`-Moore–Penrose inverse of `P`. -/
theorem splitQuatPinv_and_not_isSplitQuatMoorePenrose_fin_two :
    let P : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) := Matrix.of ![![1, 0], ![0, 0]]
    let L : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) :=
      Matrix.of ![![1, 0], ![SplitQuaternion.i, 0]]
    splitQuatPinv P = P ∧ ¬ IsSplitQuatMoorePenrose P L := by
  intro P L
  refine ⟨?_, ?_⟩
  · rw [splitQuatPinv_eq_iff, isSplitQuatMoorePenrose_iff]
    have hPP : P * P = P := Matrix.ext fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    have hPc : P.conjITranspose = P := Matrix.ext fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [P]
    rw [hPP, hPP, hPc]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro h
    have hLP := congr_fun₂ h.2.2.2 0 1
    simp only [conjITranspose_apply, Matrix.mul_apply, Fin.sum_univ_two, L, P, of_apply,
      cons_val_zero, cons_val_one, mul_zero, add_zero, mul_one] at hLP
    have hI := congrArg QuaternionAlgebra.imI hLP
    simp at hI

/-- Positive and negative witnesses for `Matrix.splitQuatCurApprox` on `Fin 2 × Fin 2`:
the split-quaternion outer product `A = ![![1, i], ![j, -k]]` is recovered exactly by singleton
CUR approximation at `(0, 0)`, whereas the `2 × 2` identity matrix is not. -/
theorem splitQuatCurApprox_witnesses_fin_two :
    let A : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) :=
      Matrix.of ![![1, SplitQuaternion.i], ![SplitQuaternion.j, -SplitQuaternion.k]]
    splitQuatCurApprox A (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2)) = A ∧
      splitQuatCurApprox (1 : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ))
        (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ 1 := by
  intro A
  have hsub : A.submatrix (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2)) = 1 :=
    Matrix.ext fun a b ↦ by fin_cases a; fin_cases b; simp [A]
  refine ⟨?_, ?_⟩
  · rw [splitQuatCurApprox_def, hsub, splitQuatPinv_one, Matrix.mul_one]
    exact Matrix.ext fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply]
  · intro h
    have hsub1 : (1 : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ)).submatrix
        (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2)) = 1 :=
      Matrix.ext fun a b ↦ by fin_cases a; fin_cases b; simp
    rw [splitQuatCurApprox_def, hsub1, splitQuatPinv_one, Matrix.mul_one] at h
    have h11 := congr_fun₂ h 1 1
    simp [Matrix.mul_apply] at h11

end Witnesses

end Matrix
