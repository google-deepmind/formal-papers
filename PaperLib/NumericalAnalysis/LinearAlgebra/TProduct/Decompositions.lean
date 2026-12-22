module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Fourier
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Tensor QR, Symmetric T-EIG, and T-PSD Factorization

QR, symmetric eigendecomposition, positive semidefiniteness, and f-diagonal square-root
factorizations for third-order real tensors `X : Fin p → Matrix (Fin m) (Fin n) ℝ` under the
Kilmer–Martin T-product (`Matrix.tMul`), established via tube-wise discrete Fourier
diagonalization (`Matrix.tFftReal`, `Matrix.tConjSymmLift`) and proven under standard Lean axioms:

1. **Tensor QR and Thin Tensor QR (`Matrix.IsFUpperTrapezoidal`, `Matrix.IsTQR`,
   `Matrix.IsThinTQR`)**: frontal-slice upper trapezoidality with Fourier characterization
   `isFUpperTrapezoidal_iff_tFftReal`, full and thin tensor QR existence (`exists_tQR`,
   `exists_thinTQR`) with real nonnegative Fourier diagonals (strictly positive under full
   slicewise column rank), and uniqueness (`thinTQR_unique`) for positive-Fourier-diagonal thin
   T-QR factorizations.
2. **Symmetric Tensor Eigendecomposition, T-PSD Cone, and F-Diagonal Square Root (`Matrix.IsTEig`,
   `Matrix.IsTPSD`, `Matrix.tSqrtFDiag`)**: existence of ordered real-Fourier symmetric T-EIG
   factorizations (`exists_tEig_of_isTSymmetric`), four-way `List.TFAE` equivalence (`isTPSD_tfae`)
   between T-PSD quadratic nonnegativity, slicewise Fourier positive semidefiniteness,
   nonnegative Fourier eigenvalues, and Gram factorization `Bᵀ * B`, together with the f-diagonal
   principal square root `tSqrtFDiag` and symmetric T-EIG Cholesky factorization
   `tEig_cholesky_factorization`.
3. **Concrete `3 × 2 × 2` (`p = 2`) witness**: positive-Fourier-diagonal thin T-QR factorization
   with nonzero frontal slices (`exists_thinTQR_pos_fourier_diag_fin_three_two`).

## Main declarations

- `Matrix.IsFUpperTrapezoidal`, `Matrix.isFUpperTrapezoidal_iff_tFftReal`, `Matrix.IsTQR`,
  `Matrix.IsThinTQR`, `Matrix.exists_tQR`, `Matrix.exists_thinTQR`, `Matrix.thinTQR_unique`.
- `Matrix.IsTEig`, `Matrix.exists_tEig_of_isTSymmetric`, `Matrix.IsTPSD`, `Matrix.isTPSD_tfae`,
  `Matrix.isTPSD_iff_tFftReal_posSemidef`, `Matrix.isTPSD_iff_exists_tTranspose_tMul`,
  `Matrix.tSqrtFDiag`, `Matrix.tSqrtFDiag_isFDiagonal`, `Matrix.tSqrtFDiag_isTSymmetric`,
  `Matrix.tSqrtFDiag_isTPSD`, `Matrix.tSqrtFDiag_tMul_tSqrtFDiag`,
  `Matrix.tEig_cholesky_factorization`.
- `Matrix.exists_thinTQR_pos_fourier_diag_fin_three_two`.

## References

* Salman Ahmadi-Asl, Naeim Rezaeian, Cesar F. Caiafa, Andre L. F. de Almeidad, *Efficient
  Techniques for Low-Rank Tensor Approximation and Applications in Robust Object Detection*,
  arXiv:2412.02598 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### Private real-embedding and conjugate-reflection helpers -/

section PrivateHelpers

private lemma map_ofReal_mul {m n q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma map_ofReal_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j; simp

private lemma map_star_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (A.map star)ᴴ = Aᴴ.map star := by
  ext i j; simp

private lemma map_star_mul {m n q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin q) ℂ) :
    (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

private lemma map_ofReal_map_star {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.map Complex.ofReal).map star = A.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_re_of_map_star_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : A.map star = A) :
    (A.map Complex.re).map Complex.ofReal = A := by
  ext i j
  have hij : star (A i j) = A i j := congrFun (congrFun hA i) j
  have him : (A i j).im = 0 := by
    have h1 := congrArg Complex.im hij
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  exact Complex.ext rfl him.symm

private lemma map_ofReal_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ unitaryGroup (Fin n) ℝ) :
    U.map Complex.ofReal ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff'] at hU ⊢
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU
  rw [star_eq_conjTranspose, map_ofReal_conjTranspose, ← map_ofReal_mul, hU]
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_star_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    U.map star ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff'] at hU ⊢
  rw [star_eq_conjTranspose, map_star_conjTranspose, ← map_star_mul, ← star_eq_conjTranspose, hU]
  ext i j; simp [Matrix.one_apply]

private lemma map_ofReal_isUnitaryCols {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) : (Q.map Complex.ofReal).IsUnitaryCols := by
  rw [isUnitaryCols_iff] at hQ
  rw [isUnitaryCols_iff, map_ofReal_conjTranspose, ← map_ofReal_mul,
    ← conjTranspose_eq_transpose_of_trivial, hQ]
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_star_isUnitaryCols {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℂ}
    (hQ : Q.IsUnitaryCols) : (Q.map star).IsUnitaryCols := by
  rw [isUnitaryCols_iff, map_star_conjTranspose, ← map_star_mul, isUnitaryCols_iff.mp hQ]
  ext i j; simp [Matrix.one_apply]

private lemma map_ofReal_isUpperTrapezoidal {m n : ℕ} {R : Matrix (Fin m) (Fin n) ℝ}
    (hR : R.IsUpperTrapezoidal) : (R.map Complex.ofReal).IsUpperTrapezoidal := by
  rw [isUpperTrapezoidal_iff] at hR ⊢
  intro i j hij; simp [hR i j hij]

private lemma map_star_isUpperTrapezoidal {m n : ℕ} {R : Matrix (Fin m) (Fin n) ℂ}
    (hR : R.IsUpperTrapezoidal) : (R.map star).IsUpperTrapezoidal := by
  rw [isUpperTrapezoidal_iff] at hR ⊢
  intro i j hij; simp [hR i j hij]

private lemma stdAddChar_zmod_two_one : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have hz : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := rfl
  rw [hz, ZMod.stdAddChar_coe]
  push_cast
  have harg : 2 * Real.pi * Complex.I * 1 / 2 = Real.pi * Complex.I := by ring
  rw [harg, Complex.exp_pi_mul_I]

end PrivateHelpers

/-! ### 1. Tensor QR and Thin Tensor QR (`IsFUpperTrapezoidal`, `IsTQR`, `IsThinTQR`) -/

section TensorQR

/-- A third-order tensor `R : Fin p → Matrix (Fin m) (Fin n) α` is *f-upper-trapezoidal*
(`IsFUpperTrapezoidal`) if every frontal slice `R k` is upper trapezoidal (`R k i j = 0` for
`(j : ℕ) < (i : ℕ)`). -/
def IsFUpperTrapezoidal {m n p : ℕ} {α : Type*} [Zero α]
    (R : Fin p → Matrix (Fin m) (Fin n) α) : Prop :=
  ∀ k : Fin p, (R k).IsUpperTrapezoidal

/-- Definitional characterization of `Matrix.IsFUpperTrapezoidal`. -/
theorem isFUpperTrapezoidal_def {m n p : ℕ} {α : Type*} [Zero α]
    (R : Fin p → Matrix (Fin m) (Fin n) α) :
    IsFUpperTrapezoidal R ↔ ∀ k : Fin p, (R k).IsUpperTrapezoidal := Iff.rfl

@[simp, grind =]
theorem isFUpperTrapezoidal_iff {m n p : ℕ} {α : Type*} [Zero α]
    {R : Fin p → Matrix (Fin m) (Fin n) α} :
    IsFUpperTrapezoidal R ↔
      ∀ (k : Fin p) (i : Fin m) (j : Fin n), (j : ℕ) < (i : ℕ) → R k i j = 0 := by
  rw [isFUpperTrapezoidal_def]
  simp_rw [isUpperTrapezoidal_iff]

/-- The zero tensor is f-upper-trapezoidal. -/
theorem isFUpperTrapezoidal_zero {m n p : ℕ} {α : Type*} [Zero α] :
    IsFUpperTrapezoidal (0 : Fin p → Matrix (Fin m) (Fin n) α) := fun _ ↦
  isUpperTrapezoidal_zero

/-- The identity tensor `Matrix.tIdentity (Fin n) p α` is f-upper-trapezoidal. -/
theorem isFUpperTrapezoidal_tIdentity {n p : ℕ} [NeZero p] {α : Type*} [Zero α] [One α] :
    IsFUpperTrapezoidal (tIdentity (Fin n) p α) := by
  rw [isFUpperTrapezoidal_iff]
  intro k i j hij
  by_cases hk : k = 0 <;> simp [hk, Matrix.one_apply]
  omega

/-- Sums of f-upper-trapezoidal tensors are f-upper-trapezoidal. -/
theorem IsFUpperTrapezoidal.add {m n p : ℕ} {α : Type*} [AddZeroClass α]
    {R₁ R₂ : Fin p → Matrix (Fin m) (Fin n) α}
    (h₁ : IsFUpperTrapezoidal R₁) (h₂ : IsFUpperTrapezoidal R₂) :
    IsFUpperTrapezoidal (R₁ + R₂) := by
  rw [isFUpperTrapezoidal_iff] at h₁ h₂ ⊢
  intro k i j hij
  simp [h₁ k i j hij, h₂ k i j hij]

/-- Scalar multiples of f-upper-trapezoidal tensors are f-upper-trapezoidal. -/
theorem IsFUpperTrapezoidal.smul {m n p : ℕ} {M α : Type*} [Zero α] [SMulZeroClass M α] (c : M)
    {R : Fin p → Matrix (Fin m) (Fin n) α} (hR : IsFUpperTrapezoidal R) :
    IsFUpperTrapezoidal (c • R) := by
  rw [isFUpperTrapezoidal_iff] at hR ⊢
  intro k i j hij
  simp [hR k i j hij]

/-- Every f-diagonal tensor is f-upper-trapezoidal. -/
theorem IsFUpperTrapezoidal.of_isFDiagonal {m n p : ℕ} {α : Type*} [Zero α]
    {S : Fin p → Matrix (Fin m) (Fin n) α} (hS : IsFDiagonal S) :
    IsFUpperTrapezoidal S := by
  rw [isFUpperTrapezoidal_iff]
  intro k i j hij
  exact hS k i j (Nat.ne_of_gt hij)

/-- A complex rectangular tensor `R` is f-upper-trapezoidal if and only if every Fourier slice
`tFft R ξ` is upper trapezoidal. -/
theorem isFUpperTrapezoidal_iff_tFft {m n p : ℕ} [NeZero p]
    {R : Fin p → Matrix (Fin m) (Fin n) ℂ} :
    IsFUpperTrapezoidal R ↔ ∀ ξ : Fin p, (tFft R ξ).IsUpperTrapezoidal := by
  rw [isFUpperTrapezoidal_iff]
  simp_rw [isUpperTrapezoidal_iff]
  refine ⟨fun h ξ i j hij ↦ ?_, fun h k i j hij ↦ ?_⟩
  · rw [tFft_entry]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [h k i j hij, mul_zero]
  · rw [← tIfft_tFft R, tIfft_entry]
    have hsum : ∑ ξ : Fin p, ZMod.stdAddChar (ZMod.finEquiv p ξ * ZMod.finEquiv p k) *
        tFft R ξ i j = 0 :=
      Finset.sum_eq_zero fun ξ _ ↦ by rw [h ξ i j hij, mul_zero]
    rw [hsum, mul_zero]

/-- A real rectangular tensor `R` is f-upper-trapezoidal if and only if every Fourier slice
`tFftReal R ξ` is upper trapezoidal. -/
theorem isFUpperTrapezoidal_iff_tFftReal {m n p : ℕ} [NeZero p]
    {R : Fin p → Matrix (Fin m) (Fin n) ℝ} :
    IsFUpperTrapezoidal R ↔ ∀ ξ : Fin p, (tFftReal R ξ).IsUpperTrapezoidal := by
  have h1 : IsFUpperTrapezoidal R ↔ IsFUpperTrapezoidal (tComplexOfReal R) := by
    simp [isFUpperTrapezoidal_iff, tComplexOfReal_apply]
  rw [h1, isFUpperTrapezoidal_iff_tFft]
  rfl

/-- A full *tensor QR factorization* (`IsTQR X Q R`) of `X : Fin p → Matrix (Fin m) (Fin n) ℝ`
consists of a t-orthogonal tensor `Q` and an f-upper-trapezoidal tensor `R` satisfying
`X = tMul Q R`. -/
def IsTQR {m n p : ℕ} [NeZero p] (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (Q : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (R : Fin p → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsTOrthogonal Q ∧ IsFUpperTrapezoidal R ∧ X = tMul Q R

/-- Definitional characterization of `Matrix.IsTQR`. -/
theorem isTQR_def {m n p : ℕ} [NeZero p] (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (Q : Fin p → Matrix (Fin m) (Fin m) ℝ) (R : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    IsTQR X Q R ↔ IsTOrthogonal Q ∧ IsFUpperTrapezoidal R ∧ X = tMul Q R := Iff.rfl

@[simp, grind =]
theorem isTQR_iff {m n p : ℕ} [NeZero p] {X : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {Q : Fin p → Matrix (Fin m) (Fin m) ℝ} {R : Fin p → Matrix (Fin m) (Fin n) ℝ} :
    IsTQR X Q R ↔ IsTOrthogonal Q ∧ IsFUpperTrapezoidal R ∧ X = tMul Q R := Iff.rfl

/-- Left recovery `tMul (tTranspose Q) X = R` in a full T-QR factorization. -/
theorem IsTQR.tTranspose_tMul {m n p : ℕ} [NeZero p] {X : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {Q : Fin p → Matrix (Fin m) (Fin m) ℝ} {R : Fin p → Matrix (Fin m) (Fin n) ℝ}
    (h : IsTQR X Q R) : tMul (tTranspose Q) X = R :=
  h.1.isTOrthonormalCols.tTranspose_tMul_of_eq_tMul h.2.2

/-- A *thin tensor QR factorization* (`IsThinTQR X Q₁ R₁`) of `X : Fin p → Matrix (Fin m) (Fin n) ℝ`
consists of a tensor `Q₁` with t-orthonormal lateral slices (`IsTOrthonormalCols Q₁`) and an
f-upper-trapezoidal tensor `R₁` satisfying `X = tMul Q₁ R₁`. -/
def IsThinTQR {m n p : ℕ} [NeZero p] (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (Q₁ : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Fin p → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTOrthonormalCols Q₁ ∧ IsFUpperTrapezoidal R₁ ∧ X = tMul Q₁ R₁

/-- Definitional characterization of `Matrix.IsThinTQR`. -/
theorem isThinTQR_def {m n p : ℕ} [NeZero p] (X : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (Q₁ : Fin p → Matrix (Fin m) (Fin n) ℝ) (R₁ : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsThinTQR X Q₁ R₁ ↔ IsTOrthonormalCols Q₁ ∧ IsFUpperTrapezoidal R₁ ∧ X = tMul Q₁ R₁ := Iff.rfl

@[simp, grind =]
theorem isThinTQR_iff {m n p : ℕ} [NeZero p] {X : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Fin p → Matrix (Fin m) (Fin n) ℝ} {R₁ : Fin p → Matrix (Fin n) (Fin n) ℝ} :
    IsThinTQR X Q₁ R₁ ↔ IsTOrthonormalCols Q₁ ∧ IsFUpperTrapezoidal R₁ ∧ X = tMul Q₁ R₁ := Iff.rfl

/-- Left recovery `tMul (tTranspose Q₁) X = R₁` in a thin T-QR factorization. -/
theorem IsThinTQR.tTranspose_tMul {m n p : ℕ} [NeZero p] {X : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Fin p → Matrix (Fin m) (Fin n) ℝ} {R₁ : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (h : IsThinTQR X Q₁ R₁) : tMul (tTranspose Q₁) X = R₁ :=
  h.1.tTranspose_tMul_of_eq_tMul h.2.2

/-- **Existence of full tensor QR factorization**: every real tensor
`X : Fin p → Matrix (Fin m) (Fin n) ℝ` factors as `X = tMul Q R` with `Q` t-orthogonal and `R`
f-upper-trapezoidal with nonnegative real Fourier diagonal entries. -/
theorem exists_tQR {m n p : ℕ} [NeZero p] (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    ∃ (Q : Fin p → Matrix (Fin m) (Fin m) ℝ) (R : Fin p → Matrix (Fin m) (Fin n) ℝ),
      IsTQR X Q R ∧
      ∀ (ξ : Fin p) (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) →
        0 ≤ (tFftReal R ξ i j).re ∧ (tFftReal R ξ i j).im = 0 := by
  classical
  have hslice : ∀ ξ : Fin p, ∃ (Qξ : Matrix (Fin m) (Fin m) ℂ) (Rξ : Matrix (Fin m) (Fin n) ℂ),
      Qξ ∈ unitaryGroup (Fin m) ℂ ∧ Rξ.IsUpperTrapezoidal ∧
      (∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ (Rξ i j).re ∧ (Rξ i j).im = 0) ∧
      tFftReal X ξ = Qξ * Rξ ∧ (-ξ = ξ → Qξ.map star = Qξ ∧ Rξ.map star = Rξ) := by
    intro ξ
    by_cases hneg : -ξ = ξ
    · obtain ⟨Qr, hQr, Rr, hRr_trap, hRr_diag, hAr⟩ :=
        exists_qr_factorization ((tFftReal X ξ).map Complex.re)
      refine ⟨Qr.map Complex.ofReal, Rr.map Complex.ofReal, map_ofReal_mem_unitaryGroup hQr,
        map_ofReal_isUpperTrapezoidal hRr_trap, fun i j hij ↦ by simp [hRr_diag i j hij], ?_,
        fun _ ↦ ⟨map_ofReal_map_star Qr, map_ofReal_map_star Rr⟩⟩
      rw [← map_ofReal_mul, ← hAr]
      exact (map_ofReal_re_of_map_star_eq
        ((isConjSymmFreq_tFftReal X).map_star_of_neg_eq hneg)).symm
    · obtain ⟨Qc, hQc, Rc, hRc_trap, hRc_diag, hAc⟩ := exists_qr_factorization (tFftReal X ξ)
      refine ⟨Qc, Rc, hQc, hRc_trap,
        fun i j hij ↦ ⟨(Complex.nonneg_iff.mp (hRc_diag i j hij)).1,
          (Complex.nonneg_iff.mp (hRc_diag i j hij)).2.symm⟩,
        hAc, fun h ↦ absurd h hneg⟩
  choose Q₀ R₀ hQ₀_u hR₀_trap hR₀_diag hX₀ hself using hslice
  let Q := tIfftReal (tConjSymmLift Q₀)
  let R := tIfftReal (tConjSymmLift R₀)
  have hQ_fft : tFftReal Q = tConjSymmLift Q₀ :=
    tFftReal_tIfftReal_of_isConjSymmFreq
      (isConjSymmFreq_tConjSymmLift fun ξ hξ ↦ (hself ξ hξ).1)
  have hR_fft : tFftReal R = tConjSymmLift R₀ :=
    tFftReal_tIfftReal_of_isConjSymmFreq
      (isConjSymmFreq_tConjSymmLift fun ξ hξ ↦ (hself ξ hξ).2)
  refine ⟨Q, R, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [isTOrthogonal_iff_tFftReal_mem_unitaryGroup, hQ_fft]
    intro ξ
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le Q₀ hξ]; exact hQ₀_u ξ
    · rw [tConjSymmLift_apply_of_lt_two_mul Q₀ (not_le.mp hξ)]
      exact map_star_mem_unitaryGroup (hQ₀_u (-ξ))
  · rw [isFUpperTrapezoidal_iff_tFftReal, hR_fft]
    intro ξ
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le R₀ hξ]; exact hR₀_trap ξ
    · rw [tConjSymmLift_apply_of_lt_two_mul R₀ (not_le.mp hξ)]
      exact map_star_isUpperTrapezoidal (hR₀_trap (-ξ))
  · refine tFftReal_injective (funext fun ξ ↦ ?_)
    rw [tFftReal_tMul, hQ_fft, hR_fft]
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le Q₀ hξ, tConjSymmLift_apply_of_two_mul_le R₀ hξ, hX₀ ξ]
    · rw [tConjSymmLift_apply_of_lt_two_mul Q₀ (not_le.mp hξ),
        tConjSymmLift_apply_of_lt_two_mul R₀ (not_le.mp hξ), ← map_star_mul, ← hX₀ (-ξ),
        isConjSymmFreq_tFftReal X ξ]
      ext i j; simp
  · intro ξ i j hij
    rw [hR_fft]
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le R₀ hξ]; exact hR₀_diag ξ i j hij
    · rw [tConjSymmLift_apply_of_lt_two_mul R₀ (not_le.mp hξ)]
      simpa using hR₀_diag (-ξ) i j hij

/-- **Existence of thin tensor QR factorization**: when `n ≤ m`, every real tensor
`X : Fin p → Matrix (Fin m) (Fin n) ℝ` factors as `X = tMul Q₁ R₁` with `IsTOrthonormalCols Q₁`
and `R₁` f-upper-trapezoidal with nonnegative real Fourier diagonal entries, which are strictly
positive whenever every Fourier slice `tFftReal X ξ` has full column rank `n`. -/
theorem exists_thinTQR {m n p : ℕ} [NeZero p] (hmn : n ≤ m)
    (X : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    ∃ (Q₁ : Fin p → Matrix (Fin m) (Fin n) ℝ) (R₁ : Fin p → Matrix (Fin n) (Fin n) ℝ),
      IsThinTQR X Q₁ R₁ ∧
      (∀ (ξ : Fin p) (j : Fin n),
        0 ≤ (tFftReal R₁ ξ j j).re ∧ (tFftReal R₁ ξ j j).im = 0) ∧
      ((∀ ξ : Fin p, (tFftReal X ξ).rank = n) →
        ∀ (ξ : Fin p) (j : Fin n), 0 < (tFftReal R₁ ξ j j).re) := by
  classical
  have hslice : ∀ ξ : Fin p, ∃ (Qξ : Matrix (Fin m) (Fin n) ℂ) (Rξ : Matrix (Fin n) (Fin n) ℂ),
      Qξ.IsUnitaryCols ∧ Rξ.IsUpperTrapezoidal ∧
      (∀ j : Fin n, 0 ≤ (Rξ j j).re ∧ (Rξ j j).im = 0) ∧
      tFftReal X ξ = Qξ * Rξ ∧
      ((tFftReal X ξ).rank = n → ∀ j : Fin n, 0 < (Rξ j j).re) ∧
      (-ξ = ξ → Qξ.map star = Qξ ∧ Rξ.map star = Rξ) := by
    intro ξ
    by_cases hneg : -ξ = ξ
    · obtain ⟨Qr, Rr, hQr_c, hRr_tri, hRr_nn, hAr, _⟩ :=
        exists_thin_qr_factorization hmn ((tFftReal X ξ).map Complex.re)
      have hX_eq : tFftReal X ξ = Qr.map Complex.ofReal * Rr.map Complex.ofReal := by
        rw [← map_ofReal_mul, ← hAr]
        exact (map_ofReal_re_of_map_star_eq
          ((isConjSymmFreq_tFftReal X).map_star_of_neg_eq hneg)).symm
      refine ⟨Qr.map Complex.ofReal, Rr.map Complex.ofReal, map_ofReal_isUnitaryCols hQr_c,
        map_ofReal_isUpperTrapezoidal (isUpperTrapezoidal_iff_isUpperTriangular.mpr hRr_tri),
        fun j ↦ by simp [hRr_nn j], hX_eq, fun hrk j ↦ ?_,
        fun _ ↦ ⟨map_ofReal_map_star Qr, map_ofReal_map_star Rr⟩⟩
      have hR_rk : (Rr.map Complex.ofReal).rank = n := by
        have h1 : (tFftReal X ξ).rank ≤ (Rr.map Complex.ofReal).rank :=
          hX_eq ▸ rank_mul_le_right _ _
        have h2 : (Rr.map Complex.ofReal).rank ≤ n := by
          simpa using (Rr.map Complex.ofReal).rank_le_card_width
        omega
      have hdet : (Rr.map Complex.ofReal).det ≠ 0 := by
        have hcard : (Rr.map Complex.ofReal).rank = Fintype.card (Fin n) :=
          hR_rk.trans (Fintype.card_fin n).symm
        exact ((isUnit_iff_isUnit_det _).mp
          (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr hcard))).ne_zero
      rw [det_of_isUpperTriangular (isUpperTrapezoidal_iff_isUpperTriangular.mp
        (map_ofReal_isUpperTrapezoidal (isUpperTrapezoidal_iff_isUpperTriangular.mpr hRr_tri)))]
        at hdet
      have hne0 : Rr j j ≠ 0 := by
        simpa using (Finset.prod_ne_zero_iff.mp hdet) j (Finset.mem_univ j)
      simpa using lt_of_le_of_ne (hRr_nn j) hne0.symm
    · obtain ⟨Qc, Rc, hQc_c, hRc_tri, hRc_nn, hAc, hRc_pos⟩ :=
        exists_thin_qr_factorization hmn (tFftReal X ξ)
      refine ⟨Qc, Rc, hQc_c, isUpperTrapezoidal_iff_isUpperTriangular.mpr hRc_tri,
        fun j ↦ ⟨(Complex.nonneg_iff.mp (hRc_nn j)).1, (Complex.nonneg_iff.mp (hRc_nn j)).2.symm⟩,
        hAc, fun hrk j ↦ (Complex.pos_iff.mp (hRc_pos hrk j)).1, fun h ↦ absurd h hneg⟩
  choose Q₀ R₀ hQ₀_c hR₀_tri hR₀_nn hX₀ hR₀_pos hself using hslice
  let Q₁ := tIfftReal (tConjSymmLift Q₀)
  let R₁ := tIfftReal (tConjSymmLift R₀)
  have hQ_fft : tFftReal Q₁ = tConjSymmLift Q₀ :=
    tFftReal_tIfftReal_of_isConjSymmFreq
      (isConjSymmFreq_tConjSymmLift fun ξ hξ ↦ (hself ξ hξ).1)
  have hR_fft : tFftReal R₁ = tConjSymmLift R₀ :=
    tFftReal_tIfftReal_of_isConjSymmFreq
      (isConjSymmFreq_tConjSymmLift fun ξ hξ ↦ (hself ξ hξ).2)
  refine ⟨Q₁, R₁, ⟨?_, ?_, ?_⟩, ?_, fun hfull ξ j ↦ ?_⟩
  · rw [isTOrthonormalCols_iff_tFftReal, hQ_fft]
    intro ξ
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le Q₀ hξ]; exact isUnitaryCols_iff.mp (hQ₀_c ξ)
    · rw [tConjSymmLift_apply_of_lt_two_mul Q₀ (not_le.mp hξ)]
      exact isUnitaryCols_iff.mp (map_star_isUnitaryCols (hQ₀_c (-ξ)))
  · rw [isFUpperTrapezoidal_iff_tFftReal, hR_fft]
    intro ξ
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le R₀ hξ]; exact hR₀_tri ξ
    · rw [tConjSymmLift_apply_of_lt_two_mul R₀ (not_le.mp hξ)]
      exact map_star_isUpperTrapezoidal (hR₀_tri (-ξ))
  · refine tFftReal_injective (funext fun ξ ↦ ?_)
    rw [tFftReal_tMul, hQ_fft, hR_fft]
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le Q₀ hξ, tConjSymmLift_apply_of_two_mul_le R₀ hξ, hX₀ ξ]
    · rw [tConjSymmLift_apply_of_lt_two_mul Q₀ (not_le.mp hξ),
        tConjSymmLift_apply_of_lt_two_mul R₀ (not_le.mp hξ), ← map_star_mul, ← hX₀ (-ξ),
        isConjSymmFreq_tFftReal X ξ]
      ext i j; simp
  · intro ξ j
    rw [hR_fft]
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le R₀ hξ]; exact hR₀_nn ξ j
    · rw [tConjSymmLift_apply_of_lt_two_mul R₀ (not_le.mp hξ)]
      simpa using hR₀_nn (-ξ) j
  · rw [hR_fft]
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le R₀ hξ]; exact hR₀_pos ξ (hfull ξ) j
    · rw [tConjSymmLift_apply_of_lt_two_mul R₀ (not_le.mp hξ)]
      simpa using hR₀_pos (-ξ) (hfull (-ξ)) j

/-- **Uniqueness of positive-Fourier-diagonal thin T-QR factorization**: any two thin T-QR
factorizations `X = tMul Q₁ R₁ = tMul Q₂ R₂` whose Fourier right factors have strictly positive
real diagonals satisfy `Q₁ = Q₂` and `R₁ = R₂`. -/
theorem thinTQR_unique {m n p : ℕ} [NeZero p]
    {X Q₁ Q₂ : Fin p → Matrix (Fin m) (Fin n) ℝ}
    {R₁ R₂ : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsThinTQR X Q₁ R₁)
    (hR₁_pos : ∀ (ξ : Fin p) (j : Fin n),
      0 < (tFftReal R₁ ξ j j).re ∧ (tFftReal R₁ ξ j j).im = 0)
    (h₂ : IsThinTQR X Q₂ R₂)
    (hR₂_pos : ∀ (ξ : Fin p) (j : Fin n),
      0 < (tFftReal R₂ ξ j j).re ∧ (tFftReal R₂ ξ j j).im = 0) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hslice : ∀ ξ : Fin p, tFftReal Q₁ ξ = tFftReal Q₂ ξ ∧ tFftReal R₁ ξ = tFftReal R₂ ξ := by
    intro ξ
    refine thin_qr_unique
      (isUnitaryCols_iff.mpr (isTOrthonormalCols_iff_tFftReal.mp h₁.1 ξ))
      (isUpperTrapezoidal_iff_isUpperTriangular.mp (isFUpperTrapezoidal_iff_tFftReal.mp h₁.2.1 ξ))
      (fun j ↦ Complex.pos_iff.mpr ⟨(hR₁_pos ξ j).1, (hR₁_pos ξ j).2.symm⟩)
      (by rw [← tFftReal_tMul, ← h₁.2.2])
      (isUnitaryCols_iff.mpr (isTOrthonormalCols_iff_tFftReal.mp h₂.1 ξ))
      (isUpperTrapezoidal_iff_isUpperTriangular.mp (isFUpperTrapezoidal_iff_tFftReal.mp h₂.2.1 ξ))
      (fun j ↦ Complex.pos_iff.mpr ⟨(hR₂_pos ξ j).1, (hR₂_pos ξ j).2.symm⟩)
      (by rw [← tFftReal_tMul, ← h₂.2.2])
  exact ⟨tFftReal_injective (funext fun ξ ↦ (hslice ξ).1),
    tFftReal_injective (funext fun ξ ↦ (hslice ξ).2)⟩

end TensorQR

/-! ### 2. Symmetric T-EIG, T-PSD Cone, and F-Diagonal Square Root -/

section SymmetricTEigAndTPSD

/-- A *symmetric tensor eigendecomposition* (`IsTEig X V D`) of a square real tensor
`X : Fin p → Matrix (Fin n) (Fin n) ℝ` consists of a t-orthogonal tensor `V` and a t-symmetric
f-diagonal tensor `D` such that `X = tMul (tMul V D) (tTranspose V)`. -/
def IsTEig {n p : ℕ} [NeZero p] (X V D : Fin p → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTOrthogonal V ∧ IsFDiagonal D ∧ IsTSymmetric D ∧ X = tMul (tMul V D) (tTranspose V)

/-- Definitional characterization of `Matrix.IsTEig`. -/
theorem isTEig_def {n p : ℕ} [NeZero p] (X V D : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTEig X V D ↔
      IsTOrthogonal V ∧ IsFDiagonal D ∧ IsTSymmetric D ∧
        X = tMul (tMul V D) (tTranspose V) := Iff.rfl

@[simp, grind =]
theorem isTEig_iff {n p : ℕ} [NeZero p] {X V D : Fin p → Matrix (Fin n) (Fin n) ℝ} :
    IsTEig X V D ↔
      IsTOrthogonal V ∧ IsFDiagonal D ∧ IsTSymmetric D ∧
        X = tMul (tMul V D) (tTranspose V) := Iff.rfl

/-- Every tensor admitting a symmetric T-EIG factorization `IsTEig X V D` is t-symmetric. -/
theorem IsTEig.isTSymmetric {n p : ℕ} [NeZero p] {X V D : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hEig : IsTEig X V D) : IsTSymmetric X := by
  rw [isTSymmetric_iff, hEig.2.2.2, tTranspose_tMul, tTranspose_tTranspose, tTranspose_tMul,
    isTSymmetric_iff.mp hEig.2.2.1, tMul_assoc]

/-- Every Fourier diagonal entry of `D` in `IsTEig X V D` is real (`im = 0`). -/
theorem IsTEig.im_tFftReal_diag_eq_zero {n p : ℕ} [NeZero p]
    {X V D : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hEig : IsTEig X V D) (ξ : Fin p) (j : Fin n) :
    (tFftReal D ξ j j).im = 0 := by
  have hHerm : (tFftReal D ξ)ᴴ = tFftReal D ξ :=
    isTSymmetric_iff_tFftReal_isHermitian.mp hEig.2.2.1 ξ
  have hjj : star (tFftReal D ξ j j) = tFftReal D ξ j j :=
    congrFun (congrFun hHerm j) j
  exact Complex.conj_eq_iff_im.mp hjj

private lemma exists_hermitian_ordered_eig {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ∃ (V : Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → ℝ),
      V ∈ unitaryGroup (Fin n) 𝕜 ∧ Antitone d ∧
      A = V * diagonal (RCLike.ofReal ∘ d) * Vᴴ := by
  let e : Fin (Fintype.card (Fin n)) ≃o Fin n :=
    Fin.castOrderIso (Fintype.card_fin n)
  let b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
      finrank_euclideanSpace).reindex e
  let V : Matrix (Fin n) (Fin n) 𝕜 :=
    (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis.toMatrix b.toBasis
  have hV_mem : V ∈ unitaryGroup (Fin n) 𝕜 :=
    (EuclideanSpace.basisFun (Fin n) 𝕜).toMatrix_orthonormalBasis_mem_unitary b
  let d : Fin n → ℝ := fun j ↦ hA.eigenvalues₀ (e.symm j)
  refine ⟨V, d, hV_mem, fun i j hij ↦ hA.eigenvalues₀_antitone (e.symm.monotone hij), ?_⟩
  have hV_col : ∀ r : Fin n, V *ᵥ Pi.single r 1 = ⇑(b r) := by
    intro r
    rw [Matrix.mulVec_single_one]
    rfl
  have hVV : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV_mem
  have hVV' : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV_mem
  have hAV : A * V = V * diagonal (RCLike.ofReal ∘ d) := by
    ext i r
    have hcol : (A * V) *ᵥ Pi.single r 1 =
        (V * diagonal (RCLike.ofReal ∘ d)) *ᵥ Pi.single r 1 := by
      have hAbr : A *ᵥ ⇑(b r) = (RCLike.ofReal (K := 𝕜) (d r)) • ⇑(b r) := by
        have h1 := (isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
          finrank_euclideanSpace (e.symm r)
        have h2 := congrArg WithLp.ofLp h1
        simp only [b, d, OrthonormalBasis.reindex_apply, toEuclideanLin, toLpLin_apply] at h2 ⊢
        exact h2
      rw [← mulVec_mulVec, hV_col r, hAbr, ← mulVec_mulVec,
        show diagonal ((RCLike.ofReal (K := 𝕜)) ∘ d) *ᵥ Pi.single r 1 =
            (RCLike.ofReal (K := 𝕜) (d r)) • Pi.single r 1 by
          ext k
          by_cases hk : k = r
          · subst hk; simp [mulVec_diagonal]
          · simp [mulVec_diagonal, hk],
        mulVec_smul, hV_col r]
    simpa [Matrix.mulVec_single_one] using congrFun hcol i
  calc
    A = A * 1 := (Matrix.mul_one A).symm
    _ = A * (V * Vᴴ) := by rw [hVV']
    _ = (A * V) * Vᴴ := (Matrix.mul_assoc A V Vᴴ).symm
    _ = V * diagonal (RCLike.ofReal ∘ d) * Vᴴ := by rw [hAV]

/-- **Existence of ordered symmetric T-EIG factorization**: every real t-symmetric tensor
`X : Fin p → Matrix (Fin n) (Fin n) ℝ` factors as `X = tMul (tMul V D) (tTranspose V)` with
`IsTEig X V D` and nonincreasing real Fourier eigenvalues
`Antitone fun j ↦ (tFftReal D ξ j j).re`. -/
theorem exists_tEig_of_isTSymmetric {n p : ℕ} [NeZero p]
    {X : Fin p → Matrix (Fin n) (Fin n) ℝ} (hX : IsTSymmetric X) :
    ∃ V D : Fin p → Matrix (Fin n) (Fin n) ℝ,
      IsTEig X V D ∧
      ∀ ξ : Fin p, Antitone fun j : Fin n ↦ (tFftReal D ξ j j).re := by
  classical
  have hHerm : ∀ ξ : Fin p, (tFftReal X ξ).IsHermitian :=
    isTSymmetric_iff_tFftReal_isHermitian.mp hX
  have hslice : ∀ ξ : Fin p, ∃ (Vξ Dξ : Matrix (Fin n) (Fin n) ℂ),
      Vξ ∈ unitaryGroup (Fin n) ℂ ∧
      (∀ i j : Fin n, (i : ℕ) ≠ (j : ℕ) → Dξ i j = 0) ∧
      (∀ j : Fin n, (Dξ j j).im = 0) ∧
      Antitone (fun j : Fin n ↦ (Dξ j j).re) ∧
      tFftReal X ξ = Vξ * Dξ * Vξᴴ ∧
      (-ξ = ξ → Vξ.map star = Vξ ∧ Dξ.map star = Dξ) := by
    intro ξ
    by_cases hneg : -ξ = ξ
    · let Ar : Matrix (Fin n) (Fin n) ℝ := (tFftReal X ξ).map Complex.re
      have hAr_eq : Ar.map Complex.ofReal = tFftReal X ξ :=
        map_ofReal_re_of_map_star_eq ((isConjSymmFreq_tFftReal X).map_star_of_neg_eq hneg)
      have hAr_symm : Ar.IsHermitian := by
        ext i j
        have h1 : tFftReal X ξ j i = star (tFftReal X ξ i j) :=
          (congrFun (congrFun (hHerm ξ).eq j) i).symm
        have h2 := congrArg Complex.re h1
        simpa [Ar] using h2
      obtain ⟨Vr, dr, hVr_u, hdr_anti, hspec⟩ := exists_hermitian_ordered_eig hAr_symm
      let Dr : Matrix (Fin n) (Fin n) ℝ := diagonal (RCLike.ofReal ∘ dr)
      refine ⟨Vr.map Complex.ofReal, Dr.map Complex.ofReal,
        map_ofReal_mem_unitaryGroup hVr_u,
        fun i j hij ↦ by simp [Dr, Fin.ext_iff, hij],
        fun j ↦ by simp [Dr],
        fun i j hij ↦ by simpa [Dr] using hdr_anti hij,
        ?_, fun _ ↦ ⟨map_ofReal_map_star Vr, map_ofReal_map_star Dr⟩⟩
      rw [← hAr_eq, hspec, map_ofReal_mul, map_ofReal_mul, map_ofReal_conjTranspose,
        conjTranspose_eq_transpose_of_trivial]
    · obtain ⟨Vc, dc, hVc_u, hdc_anti, hspec⟩ := exists_hermitian_ordered_eig (hHerm ξ)
      let Dc : Matrix (Fin n) (Fin n) ℂ := diagonal (RCLike.ofReal ∘ dc)
      refine ⟨Vc, Dc, hVc_u,
        fun i j hij ↦ by simp [Dc, Fin.ext_iff, hij],
        fun j ↦ by simp [Dc],
        fun i j hij ↦ by simpa [Dc] using hdc_anti hij,
        hspec, fun h ↦ absurd h hneg⟩
  choose V₀ D₀ hV₀_u hD₀_diag hD₀_im hD₀_anti hX₀ hself using hslice
  let V := tIfftReal (tConjSymmLift V₀)
  let D := tIfftReal (tConjSymmLift D₀)
  have hV_fft : tFftReal V = tConjSymmLift V₀ :=
    tFftReal_tIfftReal_of_isConjSymmFreq
      (isConjSymmFreq_tConjSymmLift fun ξ hξ ↦ (hself ξ hξ).1)
  have hD_fft : tFftReal D = tConjSymmLift D₀ :=
    tFftReal_tIfftReal_of_isConjSymmFreq
      (isConjSymmFreq_tConjSymmLift fun ξ hξ ↦ (hself ξ hξ).2)
  have hD_diag : IsFDiagonal D := by
    rw [isFDiagonal_iff_tFftReal, hD_fft]
    intro ξ i j hij
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le D₀ hξ]; exact hD₀_diag ξ i j hij
    · rw [tConjSymmLift_apply_of_lt_two_mul D₀ (not_le.mp hξ)]; simp [hD₀_diag (-ξ) i j hij]
  have hD_symm : IsTSymmetric D := by
    rw [isTSymmetric_iff_tFftReal_isHermitian, hD_fft]
    intro ξ
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · by_cases hξ : 2 * ξ.val ≤ p
      · rw [tConjSymmLift_apply_of_two_mul_le D₀ hξ, conjTranspose_apply, Complex.star_def,
          Complex.conj_eq_iff_im]
        exact hD₀_im ξ i
      · rw [tConjSymmLift_apply_of_lt_two_mul D₀ (not_le.mp hξ), conjTranspose_apply, map_apply,
          star_star]
        exact (Complex.conj_eq_iff_im.mpr (hD₀_im (-ξ) i)).symm
    · have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hij.symm
      by_cases hξ : 2 * ξ.val ≤ p
      · rw [tConjSymmLift_apply_of_two_mul_le D₀ hξ, conjTranspose_apply,
          hD₀_diag ξ j i hne, hD₀_diag ξ i j (Fin.val_ne_of_ne hij), star_zero]
      · rw [tConjSymmLift_apply_of_lt_two_mul D₀ (not_le.mp hξ), conjTranspose_apply, map_apply,
          map_apply, hD₀_diag (-ξ) j i hne, hD₀_diag (-ξ) i j (Fin.val_ne_of_ne hij),
          star_zero, star_zero]
  refine ⟨V, D, ⟨?_, hD_diag, hD_symm, ?_⟩, fun ξ i j hij ↦ ?_⟩
  · rw [isTOrthogonal_iff_tFftReal_mem_unitaryGroup, hV_fft]
    intro ξ
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le V₀ hξ]; exact hV₀_u ξ
    · rw [tConjSymmLift_apply_of_lt_two_mul V₀ (not_le.mp hξ)]
      exact map_star_mem_unitaryGroup (hV₀_u (-ξ))
  · refine tFftReal_injective (funext fun ξ ↦ ?_)
    rw [tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose, hV_fft, hD_fft]
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le V₀ hξ, tConjSymmLift_apply_of_two_mul_le D₀ hξ,
        hX₀ ξ]
    · rw [tConjSymmLift_apply_of_lt_two_mul V₀ (not_le.mp hξ),
        tConjSymmLift_apply_of_lt_two_mul D₀ (not_le.mp hξ), map_star_conjTranspose,
        ← map_star_mul, ← map_star_mul, ← hX₀ (-ξ), isConjSymmFreq_tFftReal X ξ]
      ext i j; simp
  · rw [hD_fft]
    by_cases hξ : 2 * ξ.val ≤ p
    · rw [tConjSymmLift_apply_of_two_mul_le D₀ hξ]; exact hD₀_anti ξ hij
    · rw [tConjSymmLift_apply_of_lt_two_mul D₀ (not_le.mp hξ)]
      simpa using hD₀_anti (-ξ) hij

/-- A real square tensor `X : Fin p → Matrix (Fin n) (Fin n) ℝ` is *tensor positive
semidefinite* (`IsTPSD X`) if `X` is t-symmetric and `0 ≤ tFrobInner Y (tMul X Y)` for every
lateral-slice vector `Y : Fin p → Matrix (Fin n) (Fin 1) ℝ`. -/
def IsTPSD {n p : ℕ} (X : Fin p → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTSymmetric X ∧ ∀ Y : Fin p → Matrix (Fin n) (Fin 1) ℝ, 0 ≤ tFrobInner Y (tMul X Y)

/-- Definitional characterization of `Matrix.IsTPSD`. -/
theorem isTPSD_def {n p : ℕ} (X : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTPSD X ↔
      IsTSymmetric X ∧ ∀ Y : Fin p → Matrix (Fin n) (Fin 1) ℝ, 0 ≤ tFrobInner Y (tMul X Y) :=
  Iff.rfl

@[simp, grind =]
theorem isTPSD_iff {n p : ℕ} {X : Fin p → Matrix (Fin n) (Fin n) ℝ} :
    IsTPSD X ↔
      IsTSymmetric X ∧ ∀ Y : Fin p → Matrix (Fin n) (Fin 1) ℝ, 0 ≤ tFrobInner Y (tMul X Y) :=
  Iff.rfl

/-- Every T-PSD tensor is t-symmetric. -/
theorem IsTPSD.isTSymmetric {n p : ℕ} {X : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsTPSD X) : IsTSymmetric X := hX.1

/-- The zero tensor is T-PSD. -/
theorem isTPSD_zero {n p : ℕ} :
    IsTPSD (0 : Fin p → Matrix (Fin n) (Fin n) ℝ) := by
  cases p with
  | zero => exact ⟨isTSymmetric_zero, fun _ ↦ by simp [tFrobInner_def]⟩
  | succ p => exact ⟨isTSymmetric_zero, fun _ ↦ by simp⟩

/-- The identity tensor `Matrix.tIdentity (Fin n) p ℝ` is T-PSD. -/
theorem isTPSD_tIdentity {n p : ℕ} [NeZero p] :
    IsTPSD (tIdentity (Fin n) p ℝ) :=
  ⟨isTSymmetric_tIdentity, fun Y ↦ by simpa [tFrobNormSq_def] using tFrobNormSq_nonneg Y⟩

/-- Sums of T-PSD tensors are T-PSD. -/
theorem IsTPSD.add {n p : ℕ} {X₁ X₂ : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsTPSD X₁) (h₂ : IsTPSD X₂) : IsTPSD (X₁ + X₂) := by
  refine ⟨h₁.1.add h₂.1, fun Y ↦ ?_⟩
  cases p with
  | zero => simp [tFrobInner_def]
  | succ p =>
    rw [add_tMul, tFrobInner_add_right]
    exact add_nonneg (h₁.2 Y) (h₂.2 Y)

/-- Every Gram product `tMul (tTranspose B) B` is T-PSD. -/
theorem isTPSD_tTranspose_tMul_self {m n p : ℕ} [NeZero p]
    (B : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    IsTPSD (tMul (tTranspose B) B) := by
  refine ⟨?_, fun Y ↦ ?_⟩
  · rw [isTSymmetric_iff, tTranspose_tMul, tTranspose_tTranspose]
  · rw [tMul_assoc, ← tFrobInner_tMul_left, ← tFrobNormSq_def]
    exact tFrobNormSq_nonneg (tMul B Y)

/-- **F-diagonal principal square root** `tSqrtFDiag D` of `D : Fin p → Matrix (Fin n) (Fin n) ℝ`,
defined by taking `Real.sqrt` of the real parts of the Fourier diagonal entries and applying
`tIfftReal`. -/
noncomputable def tSqrtFDiag {n p : ℕ} [NeZero p]
    (D : Fin p → Matrix (Fin n) (Fin n) ℝ) : Fin p → Matrix (Fin n) (Fin n) ℝ :=
  tIfftReal fun ξ ↦ diagonal fun j ↦ (Real.sqrt (tFftReal D ξ j j).re : ℂ)

/-- Definitional expansion of `Matrix.tSqrtFDiag`. -/
theorem tSqrtFDiag_def {n p : ℕ} [NeZero p] (D : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    tSqrtFDiag D = tIfftReal fun ξ ↦ diagonal fun j ↦ (Real.sqrt (tFftReal D ξ j j).re : ℂ) :=
  rfl

/-- The Fourier transform of `Matrix.tSqrtFDiag D` has diagonal entries
`Real.sqrt (tFftReal D ξ j j).re`. -/
theorem tFftReal_tSqrtFDiag {n p : ℕ} [NeZero p] (D : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    tFftReal (tSqrtFDiag D) =
      fun ξ ↦ diagonal fun j ↦ (Real.sqrt (tFftReal D ξ j j).re : ℂ) := by
  refine tFftReal_tIfftReal_of_isConjSymmFreq fun ξ ↦ ?_
  have hdiag : ∀ j : Fin n, (tFftReal D (-ξ) j j).re = (tFftReal D ξ j j).re := fun j ↦ by
    have h := congrFun (congrFun (isConjSymmFreq_tFftReal D ξ) j) j
    rw [map_apply, Complex.star_def] at h
    simpa using congrArg Complex.re h
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag i]
  · simp [hij]

/-- `Matrix.tSqrtFDiag D` is always f-diagonal. -/
theorem tSqrtFDiag_isFDiagonal {n p : ℕ} [NeZero p] (D : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsFDiagonal (tSqrtFDiag D) := by
  rw [isFDiagonal_iff_tFftReal, tFftReal_tSqrtFDiag]
  intro ξ i j hij
  exact diagonal_apply_ne _ (Fin.ext_iff.not.mpr hij)

/-- `Matrix.tSqrtFDiag D` is always t-symmetric. -/
theorem tSqrtFDiag_isTSymmetric {n p : ℕ} [NeZero p] (D : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTSymmetric (tSqrtFDiag D) := by
  rw [isTSymmetric_iff_tFftReal_isHermitian, tFftReal_tSqrtFDiag]
  intro ξ
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hij.symm]

/-- `Matrix.tSqrtFDiag D` is always T-PSD. -/
theorem tSqrtFDiag_isTPSD {n p : ℕ} [NeZero p] (D : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    IsTPSD (tSqrtFDiag D) := by
  refine ⟨tSqrtFDiag_isTSymmetric D, fun Y ↦ ?_⟩
  rw [tFrobInner_eq_tFftReal]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (Finset.sum_nonneg fun ξ _ ↦ ?_)
  rw [tFftReal_tMul, tFftReal_tSqrtFDiag, trace, map_sum, Fin.sum_univ_one]
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [diagonal_apply_eq]
    have hre : RCLike.re (star (tFftReal Y ξ i 0) *
        ((Real.sqrt (tFftReal D ξ i i).re : ℂ) * tFftReal Y ξ i 0)) =
        Real.sqrt (tFftReal D ξ i i).re * Complex.normSq (tFftReal Y ξ i 0) := by
      simp only [RCLike.re_to_complex, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
      ring
    rw [hre]
    exact mul_nonneg (Real.sqrt_nonneg _) (Complex.normSq_nonneg _)
  · intro j _ hj
    simp [diagonal_apply_ne _ hj.symm]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private lemma tSqrtFDiag_tMul_self_of_diag_nonneg {n p : ℕ} [NeZero p]
    {D : Fin p → Matrix (Fin n) (Fin n) ℝ} (hdiag : IsFDiagonal D)
    (hnn : ∀ (ξ : Fin p) (j : Fin n),
      0 ≤ (tFftReal D ξ j j).re ∧ (tFftReal D ξ j j).im = 0) :
    tMul (tSqrtFDiag D) (tSqrtFDiag D) = D := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_tMul, tFftReal_tSqrtFDiag, diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [diagonal_apply_eq]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn ξ i).1]
    exact Complex.ext rfl (hnn ξ i).2.symm
  · simp [hij, isFDiagonal_iff_tFftReal.mp hdiag ξ i j (Fin.val_ne_of_ne hij)]

private lemma trace_col_quad_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    let V : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ v i
    (Vᴴ * (H * V)).trace = star v ⬝ᵥ H.mulVec v := by
  intro V
  rw [trace, Fin.sum_univ_one]
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply,
    dotProduct, mulVec, V, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

private lemma tFftReal_posSemidef_of_isTPSD {n p : ℕ} [NeZero p]
    {X : Fin p → Matrix (Fin n) (Fin n) ℝ} (hX : IsTPSD X) (ξ₀ : Fin p) :
    (tFftReal X ξ₀).PosSemidef := by
  classical
  have hHerm : ∀ ξ : Fin p, (tFftReal X ξ).IsHermitian :=
    isTSymmetric_iff_tFftReal_isHermitian.mp hX.1
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm ξ₀, fun v ↦ ?_⟩
  have him_zero : (star v ⬝ᵥ (tFftReal X ξ₀).mulVec v).im = 0 := by
    have hconj : star (star v ⬝ᵥ (tFftReal X ξ₀).mulVec v) =
        star v ⬝ᵥ (tFftReal X ξ₀).mulVec v := by
      simp only [dotProduct, mulVec, star_sum, star_mul']
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hji : star (tFftReal X ξ₀ i j) = tFftReal X ξ₀ j i :=
        congrFun (congrFun (hHerm ξ₀).eq j) i
      rw [← hji]
      simp only [Pi.star_apply, star_star]
      ring
    have h1 := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos p))
  have hre_nonneg : 0 ≤ (star v ⬝ᵥ (tFftReal X ξ₀).mulVec v).re := by
    by_cases hneg : -ξ₀ = ξ₀
    · have hreal_quad : ∀ u : Fin n → ℝ,
          0 ≤ (star (fun i ↦ (u i : ℂ)) ⬝ᵥ
            (tFftReal X ξ₀).mulVec (fun i ↦ (u i : ℂ))).re := by
        intro u
        let F : Fin p → Matrix (Fin n) (Fin 1) ℂ := fun ξ ↦
          if ξ = ξ₀ then Matrix.of fun i _ ↦ (u i : ℂ) else 0
        have hF_cs : IsConjSymmFreq F := by
          intro ξ
          by_cases h1 : ξ = ξ₀
          · subst h1; rw [hneg]; ext i j; simp [F]
          · have h2 : -ξ ≠ ξ₀ := fun h ↦ h1 (by rw [← neg_neg ξ, h, hneg])
            ext i j; simp [F, h1, h2]
        let Y := tIfftReal F
        have hY_fft : tFftReal Y = F := tFftReal_tIfftReal_of_isConjSymmFreq hF_cs
        have hinner := hX.2 Y
        rw [tFrobInner_eq_tFftReal] at hinner
        simp_rw [tFftReal_tMul, hY_fft] at hinner
        rw [Finset.sum_eq_single ξ₀ (fun ξ _ hξ ↦ by simp [F, hξ]) (by simp)] at hinner
        have htr := trace_col_quad_eq (tFftReal X ξ₀) (fun i ↦ (u i : ℂ))
        dsimp only at htr
        have heq : (F ξ₀)ᴴ * (tFftReal X ξ₀ * F ξ₀) =
            (Matrix.of fun i (_ : Fin 1) ↦ (u i : ℂ))ᴴ *
              (tFftReal X ξ₀ * Matrix.of fun i (_ : Fin 1) ↦ (u i : ℂ)) := by
          simp [F]
        rw [heq, htr] at hinner
        exact nonneg_of_mul_nonneg_right hinner hp_pos
      let x : Fin n → ℝ := fun i ↦ (v i).re
      let y : Fin n → ℝ := fun i ↦ (v i).im
      have hv_split : v = (fun i ↦ (x i : ℂ)) + Complex.I • (fun i ↦ (y i : ℂ)) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, y]
        rw [mul_comm Complex.I]
        exact (Complex.re_add_im (v i)).symm
      have hX_im : ∀ i j : Fin n, (tFftReal X ξ₀ i j).im = 0 :=
        (isConjSymmFreq_tFftReal X).im_eq_zero_of_neg_eq hneg
      have hexpand : (star v ⬝ᵥ (tFftReal X ξ₀).mulVec v).re =
          (star (fun i ↦ (x i : ℂ)) ⬝ᵥ (tFftReal X ξ₀).mulVec (fun i ↦ (x i : ℂ))).re +
          (star (fun i ↦ (y i : ℂ)) ⬝ᵥ (tFftReal X ξ₀).mulVec (fun i ↦ (y i : ℂ))).re := by
        rw [hv_split]
        simp only [dotProduct, mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hXij : tFftReal X ξ₀ i j = ((tFftReal X ξ₀ i j).re : ℂ) :=
          Complex.ext rfl (hX_im i j)
        rw [hXij]
        simp only [star_add, Pi.add_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
          Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re,
          Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, sub_zero, add_zero, one_mul]
        ring
      rw [hexpand]
      exact add_nonneg (hreal_quad x) (hreal_quad y)
    · let F : Fin p → Matrix (Fin n) (Fin 1) ℂ := fun ξ ↦
        if ξ = ξ₀ then Matrix.of fun i _ ↦ v i
        else if ξ = -ξ₀ then Matrix.of fun i _ ↦ star (v i)
        else 0
      have hF_cs : IsConjSymmFreq F := by
        intro ξ
        by_cases h1 : ξ = ξ₀
        · subst h1
          ext i j
          simp [F, hneg]
        · by_cases h2 : ξ = -ξ₀
          · subst h2
            ext i j
            simp [F, h1, neg_neg]
          · have h1' : -ξ ≠ ξ₀ := fun h ↦ h2 (by rw [← neg_neg ξ, h])
            have h2' : -ξ ≠ -ξ₀ := fun h ↦ h1 (neg_inj.mp h)
            ext i j
            simp [F, h1, h2, h1', h2']
      let Y := tIfftReal F
      have hY_fft : tFftReal Y = F := tFftReal_tIfftReal_of_isConjSymmFreq hF_cs
      have hinner := hX.2 Y
      rw [tFrobInner_eq_tFftReal] at hinner
      simp_rw [tFftReal_tMul, hY_fft] at hinner
      have hsum : ∑ ξ : Fin p, RCLike.re ((F ξ)ᴴ * (tFftReal X ξ * F ξ)).trace =
          RCLike.re ((F ξ₀)ᴴ * (tFftReal X ξ₀ * F ξ₀)).trace +
            RCLike.re ((F (-ξ₀))ᴴ * (tFftReal X (-ξ₀) * F (-ξ₀))).trace := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ξ₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hneg, Finset.mem_univ (-ξ₀)⟩)]
        congr 1
        suffices hrest : ∑ ξ ∈ (Finset.univ.erase ξ₀).erase (-ξ₀),
            RCLike.re ((F ξ)ᴴ * (tFftReal X ξ * F ξ)).trace = 0 by
          rw [hrest, add_zero]
        refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
        have h1 : ξ ≠ ξ₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hξ).2).1
        have h2 : ξ ≠ -ξ₀ := (Finset.mem_erase.mp hξ).1
        simp [F, h1, h2]
      have ht1 : RCLike.re ((F ξ₀)ᴴ * (tFftReal X ξ₀ * F ξ₀)).trace =
          (star v ⬝ᵥ (tFftReal X ξ₀).mulVec v).re := by
        have htr := trace_col_quad_eq (tFftReal X ξ₀) v
        dsimp only at htr
        have heq : (F ξ₀)ᴴ * (tFftReal X ξ₀ * F ξ₀) =
            (Matrix.of fun i (_ : Fin 1) ↦ v i)ᴴ *
              (tFftReal X ξ₀ * Matrix.of fun i (_ : Fin 1) ↦ v i) := by
          simp [F]
        rw [heq, htr]
        rfl
      have ht2 : RCLike.re ((F (-ξ₀))ᴴ * (tFftReal X (-ξ₀) * F (-ξ₀))).trace =
          (star v ⬝ᵥ (tFftReal X ξ₀).mulVec v).re := by
        have htr := trace_col_quad_eq (tFftReal X (-ξ₀)) (fun i ↦ star (v i))
        dsimp only at htr
        have heq : (F (-ξ₀))ᴴ * (tFftReal X (-ξ₀) * F (-ξ₀)) =
            (Matrix.of fun i (_ : Fin 1) ↦ star (v i))ᴴ *
              (tFftReal X (-ξ₀) * Matrix.of fun i (_ : Fin 1) ↦ star (v i)) := by
          simp [F, hneg]
        rw [heq, htr]
        change (star (fun i ↦ star (v i)) ⬝ᵥ (tFftReal X (-ξ₀)).mulVec (fun i ↦ star (v i))).re = _
        rw [isConjSymmFreq_tFftReal X ξ₀]
        have hconj : star (fun i ↦ star (v i)) ⬝ᵥ ((tFftReal X ξ₀).map star).mulVec
            (fun i ↦ star (v i)) = star (star v ⬝ᵥ (tFftReal X ξ₀).mulVec v) := by
          simp only [dotProduct, mulVec, Pi.star_apply, star_star, map_apply, star_sum, star_mul']
        rw [hconj, Complex.star_def, Complex.conj_re]
      rw [hsum, ht1, ht2] at hinner
      have h2pos : 0 ≤ 2 * (star v ⬝ᵥ (tFftReal X ξ₀).mulVec v).re :=
        by linarith [nonneg_of_mul_nonneg_right hinner hp_pos]
      linarith
  exact Complex.nonneg_iff.mpr ⟨hre_nonneg, him_zero.symm⟩

/-- **Four-way characterization (`List.TFAE`) of T-PSD tensors**: given any symmetric T-EIG
factorization `IsTEig X V D`, the following four conditions are equivalent:
1. `IsTPSD X` (`0 ≤ tFrobInner Y (tMul X Y)` for all lateral-slice vectors `Y`),
2. `∀ ξ, (tFftReal X ξ).PosSemidef` (every Fourier slice is Hermitian positive semidefinite),
3. `∀ ξ j, 0 ≤ (tFftReal D ξ j j).re` (all Fourier eigenvalues are nonnegative),
4. `∃ B : Fin p → Matrix (Fin n) (Fin n) ℝ, X = tMul (tTranspose B) B`. -/
theorem isTPSD_tfae {n p : ℕ} [NeZero p] {X V D : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hEig : IsTEig X V D) :
    List.TFAE [IsTPSD X,
      ∀ ξ : Fin p, (tFftReal X ξ).PosSemidef,
      ∀ (ξ : Fin p) (j : Fin n), 0 ≤ (tFftReal D ξ j j).re,
      ∃ B : Fin p → Matrix (Fin n) (Fin n) ℝ, X = tMul (tTranspose B) B] := by
  tfae_have 1 → 2 := fun hPSD ξ ↦ tFftReal_posSemidef_of_isTPSD hPSD ξ
  tfae_have 2 → 3 := fun hPSD ξ j ↦ by
    have hV_mem := isTOrthogonal_iff_tFftReal_mem_unitaryGroup.mp hEig.1 ξ
    have hX_eq : tFftReal X ξ = tFftReal V ξ * tFftReal D ξ * (tFftReal V ξ)ᴴ := by
      rw [hEig.2.2.2, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
    let v : Fin n → ℂ := (tFftReal V ξ).mulVec (Pi.single j 1)
    have hquad := (posSemidef_iff_dotProduct_mulVec.mp (hPSD ξ)).2 v
    have hD_quad : star v ⬝ᵥ (tFftReal X ξ).mulVec v = tFftReal D ξ j j := by
      have hVV : (tFftReal V ξ)ᴴ * tFftReal V ξ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV_mem
      calc star v ⬝ᵥ (tFftReal X ξ).mulVec v
          = star (Pi.single j 1) ⬝ᵥ
              ((tFftReal V ξ)ᴴ * (tFftReal X ξ * tFftReal V ξ)).mulVec (Pi.single j 1) := by
            simp only [v, star_mulVec, dotProduct_mulVec, mulVec_mulVec]
            rw [vecMul_vecMul]
        _ = star (Pi.single j 1) ⬝ᵥ (tFftReal D ξ).mulVec (Pi.single j 1) := by
            have hconj : (tFftReal V ξ)ᴴ * (tFftReal X ξ * tFftReal V ξ) = tFftReal D ξ := by
              rw [hX_eq]
              calc (tFftReal V ξ)ᴴ * (tFftReal V ξ * tFftReal D ξ * (tFftReal V ξ)ᴴ * tFftReal V ξ)
                  = ((tFftReal V ξ)ᴴ * tFftReal V ξ) * tFftReal D ξ *
                      ((tFftReal V ξ)ᴴ * tFftReal V ξ) := by simp only [Matrix.mul_assoc]
                _ = tFftReal D ξ := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
            rw [hconj]
        _ = tFftReal D ξ j j := by simp [dotProduct, mulVec, Pi.single_apply]
    rw [hD_quad] at hquad
    exact (Complex.nonneg_iff.mp hquad).1
  tfae_have 3 → 4 := fun hnn ↦ by
    refine ⟨tMul (tSqrtFDiag D) (tTranspose V), ?_⟩
    have hsqrt : tMul (tSqrtFDiag D) (tSqrtFDiag D) = D :=
      tSqrtFDiag_tMul_self_of_diag_nonneg hEig.2.1
        fun ξ j ↦ ⟨hnn ξ j, hEig.im_tFftReal_diag_eq_zero ξ j⟩
    rw [tTranspose_tMul, tTranspose_tTranspose, isTSymmetric_iff.mp (tSqrtFDiag_isTSymmetric D),
      tMul_assoc, ← tMul_assoc (tSqrtFDiag D), hsqrt, hEig.2.2.2, tMul_assoc]
  tfae_have 4 → 1 := by
    rintro ⟨B, rfl⟩
    exact isTPSD_tTranspose_tMul_self B
  tfae_finish

/-- Slicewise Fourier positive-semidefinite characterization of `Matrix.IsTPSD`. -/
theorem isTPSD_iff_tFftReal_posSemidef {n p : ℕ} [NeZero p]
    {X : Fin p → Matrix (Fin n) (Fin n) ℝ} :
    IsTPSD X ↔ ∀ ξ : Fin p, (tFftReal X ξ).PosSemidef := by
  refine ⟨fun h ξ ↦ tFftReal_posSemidef_of_isTPSD h ξ, fun h ↦ ?_⟩
  have hsymm : IsTSymmetric X :=
    isTSymmetric_iff_tFftReal_isHermitian.mpr fun ξ ↦ (h ξ).isHermitian
  obtain ⟨V, D, hEig, _⟩ := exists_tEig_of_isTSymmetric hsymm
  exact ((isTPSD_tfae hEig).out 1 2).mpr h

/-- Gram factorization `X = tMul (tTranspose B) B` characterization of `Matrix.IsTPSD`. -/
theorem isTPSD_iff_exists_tTranspose_tMul {n p : ℕ} [NeZero p]
    {X : Fin p → Matrix (Fin n) (Fin n) ℝ} :
    IsTPSD X ↔ ∃ B : Fin p → Matrix (Fin n) (Fin n) ℝ, X = tMul (tTranspose B) B := by
  refine ⟨fun h ↦ ?_, fun ⟨B, hB⟩ ↦ hB ▸ isTPSD_tTranspose_tMul_self B⟩
  obtain ⟨V, D, hEig, _⟩ := exists_tEig_of_isTSymmetric h.1
  exact ((isTPSD_tfae hEig).out 1 4).mp h

/-- Squaring `Matrix.tSqrtFDiag D` recovers `D` whenever `D` is f-diagonal and T-PSD. -/
theorem tSqrtFDiag_tMul_tSqrtFDiag {n p : ℕ} [NeZero p]
    {D : Fin p → Matrix (Fin n) (Fin n) ℝ} (hdiag : IsFDiagonal D) (hPSD : IsTPSD D) :
    tMul (tSqrtFDiag D) (tSqrtFDiag D) = D := by
  refine tSqrtFDiag_tMul_self_of_diag_nonneg hdiag fun ξ j ↦ ?_
  have hpos := isTPSD_iff_tFftReal_posSemidef.mp hPSD ξ
  have hquad := (posSemidef_iff_dotProduct_mulVec.mp hpos).2 (Pi.single j 1)
  have hjj : star (Pi.single j 1) ⬝ᵥ (tFftReal D ξ).mulVec (Pi.single j 1) =
      tFftReal D ξ j j := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [hjj] at hquad
  have hnn := Complex.nonneg_iff.mp hquad
  exact ⟨hnn.1, hnn.2.symm⟩

/-- **Symmetric T-EIG Cholesky factorization**: for any T-PSD tensor `X` with symmetric T-EIG
factorization `IsTEig X V D`,
`X = tMul (tMul V (tSqrtFDiag D)) (tMul (tSqrtFDiag D) (tTranspose V))`. -/
theorem tEig_cholesky_factorization {n p : ℕ} [NeZero p]
    {X V D : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hEig : IsTEig X V D) (hPSD : IsTPSD X) :
    X = tMul (tMul V (tSqrtFDiag D)) (tMul (tSqrtFDiag D) (tTranspose V)) := by
  have hnn : ∀ (ξ : Fin p) (j : Fin n), 0 ≤ (tFftReal D ξ j j).re :=
    ((isTPSD_tfae hEig).out 1 3).mp hPSD
  have hsqrt : tMul (tSqrtFDiag D) (tSqrtFDiag D) = D :=
    tSqrtFDiag_tMul_self_of_diag_nonneg hEig.2.1
      fun ξ j ↦ ⟨hnn ξ j, hEig.im_tFftReal_diag_eq_zero ξ j⟩
  rw [tMul_assoc, ← tMul_assoc (tSqrtFDiag D), hsqrt, hEig.2.2.2, tMul_assoc]

end SymmetricTEigAndTPSD

/-! ### 3. Concrete `3 × 2 × 2` (`p = 2`) thin T-QR witness -/

section Witnesses

/-- **Positive-Fourier-diagonal thin T-QR witness on `Fin 2 → Matrix (Fin 3) (Fin 2) ℝ` (`p = 2`)**:
an explicit `3 × 2 × 2` real tensor `X = tMul Q₁ R₁` with both frontal slices nonzero,
`IsThinTQR X Q₁ R₁`, and strictly positive real Fourier diagonal entries `(3, 2)` at `ξ = 0` and
`(1, 2)` at `ξ = 1`. -/
theorem exists_thinTQR_pos_fourier_diag_fin_three_two :
    ∃ (X Q₁ : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ) (R₁ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ IsThinTQR X Q₁ R₁ ∧
      ∀ (ξ : Fin 2) (j : Fin 2),
        0 < (tFftReal R₁ ξ j j).re ∧ (tFftReal R₁ ξ j j).im = 0 := by
  let Q₁ : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := fun k ↦
    if k = 0 then Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2], ![0, 0]]
    else Matrix.of ![![(1 / 2 : ℝ), -1 / 2], ![-1 / 2, 1 / 2], ![0, 0]]
  let R₁ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then Matrix.of ![![(2 : ℝ), 0], ![0, 2]]
    else Matrix.of ![![(1 : ℝ), 1], ![0, 0]]
  let X : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := tMul Q₁ R₁
  have hQ₁ : IsTOrthonormalCols Q₁ := by
    rw [isTOrthonormalCols_iff]
    ext k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Q₁, tMul_entry, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
  have hR₁ : IsFUpperTrapezoidal R₁ := by
    rw [isFUpperTrapezoidal_iff]
    intro k i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp at hij <;> simp [R₁]
  have hX0 : X 0 ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 0
    simp [X, Q₁, R₁, tMul_entry, Fin.sum_univ_two] at h
    norm_num at h
  have hX1 : X 1 ≠ 0 := fun h1 ↦ by
    have h := congrFun (congrFun h1 0) 0
    simp [X, Q₁, R₁, tMul_entry, Fin.sum_univ_two] at h
    norm_num at h
  refine ⟨X, Q₁, R₁, hX0, hX1, ⟨hQ₁, hR₁, rfl⟩, fun ξ j ↦ ?_⟩
  fin_cases ξ <;> fin_cases j <;>
    simp [tFftReal_def, tFft_entry, Fin.sum_univ_two, R₁, stdAddChar_zmod_two_one]; norm_num

end Witnesses

end Matrix
