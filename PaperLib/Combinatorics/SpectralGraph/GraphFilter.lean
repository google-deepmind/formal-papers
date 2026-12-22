module

public import PaperLib.Analysis.TotalPositivity.PosDefCriterion
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.GaleRyser.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Spectral Graph Filtering, Bi-Normalized Nonnegative Matrices, and Hadamard Power Contraction

Spectral graph signal processing and bi-normalized matrix contraction infrastructure on finite real
matrices:

1. **Spectral graph filtering (`Matrix.IsHermitian`) and Dirichlet smoothness**:
   the graph Fourier transform `Matrix.IsHermitian.graphFourierTransform`, spectral filter
   `Matrix.IsHermitian.spectralFilter` (via `Matrix.IsHermitian.cfc`), graph convolution
   `Matrix.IsHermitian.graphConv`, polynomial filter evaluation
   `Matrix.IsHermitian.spectralFilter_aeval_polynomial`, the quadratic filter identity for `1 - P`,
   and `Matrix.dirichletSmoothness` bridged to `Matrix.outLaplacian`.
2. **Bi-normalized nonnegative matrices and Hadamard power contraction**:
   inverse-square-root diagonal scaling `Matrix.invSqrtDiag`, row/column bi-normalization
   `Matrix.biNormalize` (reusing `Matrix.rowSum` and `Matrix.colSum`), the bi-normalized Gram
   matrix `Matrix.biNormGram`, contraction `Matrix.sum_sq_biNormalize_mulVec_le`, positivity and
   `[0, 1]` entry bounds, Loewner interval `[0, 1]` closure under principal injective submatrices
   and Hadamard products (`Matrix.posSemidef_hadamard_of_posSemidef_one_sub`), natural-number
   entrywise Hadamard powers `Matrix.hadamardPowNat` (reusing `Matrix.PosSemidef.hadamard_pow`), and
   order/symmetry lemmas for `Matrix.hadamardPow`, complemented by `Fin 2` witnesses and sharpness
   counterexamples.

## Main declarations

- **Spectral graph filtering & Dirichlet smoothness**:
  `Matrix.IsHermitian.graphFourierTransform`, `Matrix.IsHermitian.spectralFilter`,
  `Matrix.IsHermitian.graphConv`, `Matrix.IsHermitian.spectralFilter_isHermitian`,
  `Matrix.IsHermitian.spectralFilter_isSymm`,
  `Matrix.IsHermitian.graphConv_eq_eigenvectorUnitary_mulVec`,
  `Matrix.IsHermitian.graphFourierTransform_graphConv`,
  `Matrix.IsHermitian.spectralFilter_aeval_polynomial`,
  `Matrix.IsHermitian.spectralFilter_one_sub_sq_eq_two_mul_sub_sq`, `Matrix.dirichletSmoothness`,
  `Matrix.two_mul_dotProduct_outLaplacian_mulVec_eq_dirichletSmoothness`,
  `Matrix.dotProduct_outLaplacian_mulVec_eq_half_dirichletSmoothness`.
- **Bi-normalized matrices & Hadamard power contraction**:
  `Matrix.invSqrtDiag`, `Matrix.biNormalize`, `Matrix.biNormGram`, `Matrix.hadamardPowNat`,
  `Matrix.sum_sq_biNormalize_mulVec_le`, `Matrix.biNormalize_apply_nonneg`,
  `Matrix.biNormGram_apply_nonneg`, `Matrix.biNormGram_apply_le_one`,
  `Matrix.posSemidef_biNormGram`, `Matrix.posSemidef_one_sub_biNormGram`,
  `Matrix.posSemidef_one_sub_submatrix`, `Matrix.posSemidef_hadamard_of_posSemidef_one_sub`,
  `Matrix.posSemidef_hadamardPowNat`, `Matrix.posSemidef_one_sub_hadamardPowNat`,
  `Matrix.hadamardPow_natCast`, `Matrix.hadamardPow_zero`, `Matrix.isSymm_hadamardPow`,
  `Matrix.hadamardPow_apply_nonneg`, `Matrix.hadamardPow_apply_le_one`,
  `Matrix.not_posSemidef_one_sub_hadamardPowNat_zero_fin2`,
  `Matrix.not_posSemidef_one_sub_submatrix_const_fin2`.

## References

* Chae-Hyun Kim, Yoon-Ryung Choi, Jin-Duk Park, Won-Yong Shin, *Leveraging Member-Group
  Relations via Multi-View Graph Filtering for Effective Group Recommendation*, arXiv:2502.09050
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Spectral Graph Filtering and Dirichlet Smoothness -/

namespace IsHermitian

section SpectralFilter

variable {V : Type*} [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}

/-- The graph Fourier transform `Uᵀ *ᵥ x` of a vertex signal `x : V → ℝ` with respect to the
orthonormal eigenbasis of a real Hermitian matrix `L`. -/
noncomputable def graphFourierTransform (hL : L.IsHermitian) (x : V → ℝ) : V → ℝ :=
  (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x

/-- Definitional expansion of `Matrix.IsHermitian.graphFourierTransform`. -/
theorem graphFourierTransform_def (hL : L.IsHermitian) (x : V → ℝ) :
    hL.graphFourierTransform x = (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x :=
  rfl

/-- Applying the eigenvector unitary matrix recovers a signal from its graph Fourier transform. -/
theorem eigenvectorUnitary_mulVec_graphFourierTransform (hL : L.IsHermitian) (x : V → ℝ) :
    (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ hL.graphFourierTransform x = x := by
  rw [graphFourierTransform_def, mulVec_mulVec, ← conjTranspose_eq_transpose_of_trivial,
    ← star_eq_conjTranspose, hL.eigenvectorUnitary.property.2, one_mulVec]

/-- Taking the graph Fourier transform of `U *ᵥ y` recovers `y`. -/
theorem graphFourierTransform_eigenvectorUnitary_mulVec (hL : L.IsHermitian) (y : V → ℝ) :
    hL.graphFourierTransform ((hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ y) = y := by
  rw [graphFourierTransform_def, mulVec_mulVec, ← conjTranspose_eq_transpose_of_trivial,
    ← star_eq_conjTranspose, hL.eigenvectorUnitary.property.1, one_mulVec]

/-- The spectral graph filter `h(L)` formed via the Hermitian continuous functional calculus
`Matrix.IsHermitian.cfc`. -/
noncomputable def spectralFilter (hL : L.IsHermitian) (h : ℝ → ℝ) : Matrix V V ℝ :=
  hL.cfc h

/-- Definitional expansion of `Matrix.IsHermitian.spectralFilter`. -/
theorem spectralFilter_def (hL : L.IsHermitian) (h : ℝ → ℝ) :
    hL.spectralFilter h = hL.cfc h :=
  rfl

/-- `Matrix.IsHermitian.spectralFilter` coincides with the generic continuous functional calculus
`cfc h L`. -/
theorem spectralFilter_eq_cfc (hL : L.IsHermitian) (h : ℝ → ℝ) :
    hL.spectralFilter h = cfc h L :=
  (hL.cfc_eq h).symm

/-- Every spectral filter matrix `hL.spectralFilter h` is Hermitian. -/
theorem spectralFilter_isHermitian (hL : L.IsHermitian) (h : ℝ → ℝ) :
    (hL.spectralFilter h).IsHermitian := by
  rw [spectralFilter_def, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    RCLike.ofReal_real_eq_id, Function.id_comp]
  exact isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal _)

/-- Every spectral filter matrix `hL.spectralFilter h` is symmetric. -/
theorem spectralFilter_isSymm (hL : L.IsHermitian) (h : ℝ → ℝ) :
    (hL.spectralFilter h).IsSymm :=
  (hL.spectralFilter_isHermitian h).isSymm

/-- Spectral graph convolution `h(L) *ᵥ x` of a vertex signal `x : V → ℝ` by a filter
`h : ℝ → ℝ`. -/
noncomputable def graphConv (hL : L.IsHermitian) (h : ℝ → ℝ) (x : V → ℝ) : V → ℝ :=
  hL.spectralFilter h *ᵥ x

/-- Definitional expansion of `Matrix.IsHermitian.graphConv`. -/
theorem graphConv_def (hL : L.IsHermitian) (h : ℝ → ℝ) (x : V → ℝ) :
    hL.graphConv h x = hL.spectralFilter h *ᵥ x :=
  rfl

@[simp, grind =]
theorem graphConv_apply (hL : L.IsHermitian) (h : ℝ → ℝ) (x : V → ℝ) (i : V) :
    hL.graphConv h x i = (hL.spectralFilter h *ᵥ x) i :=
  rfl

/-- Spectral convolution acts by pointwise multiplication in the graph Fourier domain followed by
synthesis with `hL.eigenvectorUnitary`. -/
theorem graphConv_eq_eigenvectorUnitary_mulVec (hL : L.IsHermitian) (h : ℝ → ℝ) (x : V → ℝ) :
    hL.graphConv h x = (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ
      fun k ↦ h (hL.eigenvalues k) * hL.graphFourierTransform x k := by
  rw [graphConv_def, spectralFilter_def, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  have hstar : star (hL.eigenvectorUnitary : Matrix V V ℝ) =
      (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [hstar, ← graphFourierTransform_def]
  ext k
  simp [mulVec_diagonal]

/-- Taking the graph Fourier transform of a spectral convolution multiplies each spectral
coordinate by `h (hL.eigenvalues k)`. -/
theorem graphFourierTransform_graphConv (hL : L.IsHermitian) (h : ℝ → ℝ) (x : V → ℝ) :
    hL.graphFourierTransform (hL.graphConv h x) =
      fun k ↦ h (hL.eigenvalues k) * hL.graphFourierTransform x k := by
  rw [graphConv_eq_eigenvectorUnitary_mulVec, graphFourierTransform_eigenvectorUnitary_mulVec]

private lemma aeval_diagonal_real (d : V → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (diagonal d) p = diagonal (fun i ↦ p.eval (d i)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    ext i j
    by_cases hij : i = j <;> simp [algebraMap_matrix_apply, hij]
  | add p q hp hq =>
    simp [map_add, hp, hq, ← diagonal_add]
  | monomial n a hn =>
    simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : diagonal d ^ (n + 1) = diagonal (fun i ↦ d i ^ (n + 1)) := by
      rw [diagonal_pow]; rfl
    have hC : Polynomial.aeval (diagonal d) (Polynomial.C a) = diagonal (fun _ ↦ a) := by
      ext i j; by_cases hij : i = j <;> simp [algebraMap_matrix_apply, hij]
    rw [hpow, hC, diagonal_mul_diagonal]

/-- Evaluating a polynomial filter `t ↦ p.eval t` via `spectralFilter` agrees with matrix
polynomial evaluation `Polynomial.aeval L p`. -/
theorem spectralFilter_aeval_polynomial (hL : L.IsHermitian) (p : Polynomial ℝ) :
    hL.spectralFilter (fun t ↦ p.eval t) = Polynomial.aeval L p := by
  have hspec : L =
      ((Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hL.eigenvectorUnitary).toAlgEquiv.toAlgHom)
        (diagonal hL.eigenvalues) := by
    simpa [RCLike.ofReal_real_eq_id, Function.id_comp] using hL.spectral_theorem
  have haeval := Polynomial.aeval_algHom_apply
    ((Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hL.eigenvectorUnitary).toAlgEquiv.toAlgHom)
    (diagonal hL.eigenvalues) p
  conv_rhs => rw [hspec]
  rw [haeval]
  simp only [AlgEquiv.coe_toAlgHom, aeval_diagonal_real]
  rw [spectralFilter_def, IsHermitian.cfc, RCLike.ofReal_real_eq_id]
  rfl

/-- Evaluating the quadratic polynomial filter `t ↦ 1 - t ^ 2` at `1 - P` yields `2 • P - P ^ 2`
for any real Hermitian matrix `P`. -/
theorem spectralFilter_one_sub_sq_eq_two_mul_sub_sq {P : Matrix V V ℝ} (hP : P.IsHermitian) :
    (isHermitian_one.sub hP).spectralFilter (fun t ↦ 1 - t ^ 2) = (2 : ℝ) • P - P ^ 2 := by
  have hfun : (fun t : ℝ ↦ 1 - t ^ 2) = fun t ↦ (1 - Polynomial.X ^ 2 : Polynomial ℝ).eval t := by
    ext t; simp
  rw [hfun, spectralFilter_aeval_polynomial (isHermitian_one.sub hP) (1 - Polynomial.X ^ 2)]
  simp only [map_sub, map_one, map_pow, Polynomial.aeval_X]
  have hsq : (1 - P) ^ 2 = 1 - (2 : ℝ) • P + P ^ 2 := by
    rw [sq, sub_mul, mul_sub, one_mul, mul_sub, mul_one, one_mul, two_smul, ← sq]
    abel
  rw [hsq]
  abel

end SpectralFilter

end IsHermitian

section DirichletSmoothness

variable {V : Type*} [Fintype V]

/-- The quadratic Dirichlet smoothness energy `∑ i, ∑ j, A i j * (x i - x j) ^ 2` of a signal
`x : V → ℝ` on a weighted digraph with matrix `A`. -/
def dirichletSmoothness (A : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (x i - x j) ^ 2

/-- Definitional expansion of `Matrix.dirichletSmoothness`. -/
theorem dirichletSmoothness_def (A : Matrix V V ℝ) (x : V → ℝ) :
    A.dirichletSmoothness x = ∑ i, ∑ j, A i j * (x i - x j) ^ 2 :=
  rfl

/-- The Dirichlet smoothness energy is nonnegative when `A` has nonnegative entries. -/
theorem dirichletSmoothness_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (x : V → ℝ) :
    0 ≤ A.dirichletSmoothness x :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hA i j) (sq_nonneg _)

/-- Every constant signal has zero Dirichlet smoothness energy. -/
theorem dirichletSmoothness_const (A : Matrix V V ℝ) (c : ℝ) :
    A.dirichletSmoothness (fun _ ↦ c) = 0 := by
  simp [dirichletSmoothness_def]

/-- Twice the out-Laplacian quadratic form equals `dirichletSmoothness` plus the vertex
imbalance term. -/
theorem two_mul_dotProduct_outLaplacian_mulVec_eq_dirichletSmoothness [DecidableEq V]
    (A : Matrix V V ℝ) (x : V → ℝ) :
    2 * (x ⬝ᵥ A.outLaplacian *ᵥ x) =
      A.dirichletSmoothness x + ∑ i, (A.outWeight i - A.inWeight i) * (x i) ^ 2 := by
  rw [dirichletSmoothness_def]
  exact two_mul_dotProduct_outLaplacian_mulVec_eq A x

/-- For a weight-balanced matrix `A`, the out-Laplacian quadratic form equals half the Dirichlet
smoothness energy. -/
theorem dotProduct_outLaplacian_mulVec_eq_half_dirichletSmoothness [DecidableEq V]
    {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (x : V → ℝ) :
    x ⬝ᵥ A.outLaplacian *ᵥ x = (2 : ℝ)⁻¹ * A.dirichletSmoothness x := by
  rw [dirichletSmoothness_def]
  exact dotProduct_outLaplacian_mulVec_eq_dirichlet hbal x

/-- For a symmetric matrix `A`, the out-Laplacian quadratic form equals half the Dirichlet
smoothness energy. -/
theorem IsSymm.dotProduct_outLaplacian_mulVec_eq_half_dirichletSmoothness [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ A.outLaplacian *ᵥ x = (2 : ℝ)⁻¹ * A.dirichletSmoothness x :=
  Matrix.dotProduct_outLaplacian_mulVec_eq_half_dirichletSmoothness hA.isWeightBalanced x

end DirichletSmoothness

/-! ### 2. Bi-Normalized Nonnegative Matrices and Hadamard Power Contraction -/

section LineSumBounds

variable {m n : Type*}

/-- Every row sum of an entrywise nonnegative real matrix is nonnegative. -/
theorem rowSum_nonneg [Fintype n] {R : Matrix m n ℝ} (hR : ∀ i j, 0 ≤ R i j) (i : m) :
    0 ≤ R.rowSum i := by
  rw [rowSum_apply]
  exact Finset.sum_nonneg fun j _ ↦ hR i j

/-- Every column sum of an entrywise nonnegative real matrix is nonnegative. -/
theorem colSum_nonneg [Fintype m] {R : Matrix m n ℝ} (hR : ∀ i j, 0 ≤ R i j) (j : n) :
    0 ≤ R.colSum j := by
  rw [colSum_apply]
  exact Finset.sum_nonneg fun i _ ↦ hR i j

end LineSumBounds

section BiNormalize

variable {ι m n : Type*}

/-- The diagonal matrix `(Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹)` of inverse square roots
of `d`, taking value `0` where `d i ≤ 0`. -/
noncomputable def invSqrtDiag [DecidableEq ι] (d : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹

/-- Definitional expansion of `Matrix.invSqrtDiag`. -/
theorem invSqrtDiag_def [DecidableEq ι] (d : ι → ℝ) :
    invSqrtDiag d = Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹ :=
  rfl

@[simp, grind =]
theorem invSqrtDiag_apply [DecidableEq ι] (d : ι → ℝ) (i j : ι) :
    invSqrtDiag d i j = if i = j then (Real.sqrt (d i))⁻¹ else 0 := by
  simp [invSqrtDiag_def, diagonal_apply]

/-- Diagonal entry of `Matrix.invSqrtDiag`. -/
theorem invSqrtDiag_apply_self [DecidableEq ι] (d : ι → ℝ) (i : ι) :
    invSqrtDiag d i i = (Real.sqrt (d i))⁻¹ := by
  simp

/-- Off-diagonal entry of `Matrix.invSqrtDiag`. -/
theorem invSqrtDiag_apply_of_ne [DecidableEq ι] (d : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    invSqrtDiag d i j = 0 := by
  simp [hij]

/-- Every inverse-square-root diagonal matrix is symmetric. -/
theorem isSymm_invSqrtDiag [DecidableEq ι] (d : ι → ℝ) : (invSqrtDiag d).IsSymm :=
  isSymm_diagonal _

/-- Every inverse-square-root diagonal matrix is Hermitian. -/
theorem isHermitian_invSqrtDiag [DecidableEq ι] (d : ι → ℝ) : (invSqrtDiag d).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_invSqrtDiag d)

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Bi-normalized matrix `D_r^{-1/2} R D_c^{-1/2}` scaling rows by inverse square-root row sums
and columns by inverse square-root column sums. -/
noncomputable def biNormalize (R : Matrix m n ℝ) : Matrix m n ℝ :=
  invSqrtDiag (rowSum R) * R * invSqrtDiag (colSum R)

/-- Definitional expansion of `Matrix.biNormalize`. -/
theorem biNormalize_def (R : Matrix m n ℝ) :
    biNormalize R = invSqrtDiag (rowSum R) * R * invSqrtDiag (colSum R) :=
  rfl

@[simp, grind =]
theorem biNormalize_apply (R : Matrix m n ℝ) (i : m) (j : n) :
    biNormalize R i j = (Real.sqrt (R.rowSum i))⁻¹ * R i j * (Real.sqrt (R.colSum j))⁻¹ := by
  rw [biNormalize_def, invSqrtDiag_def, invSqrtDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Entrywise nonnegativity of `Matrix.biNormalize R` when `R` is entrywise nonnegative. -/
theorem biNormalize_apply_nonneg {R : Matrix m n ℝ} (hR : ∀ i j, 0 ≤ R i j) (i : m) (j : n) :
    0 ≤ biNormalize R i j := by
  rw [biNormalize_apply]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hR i j))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Bi-normalization commutes with matrix transposition. -/
theorem biNormalize_transpose (R : Matrix m n ℝ) :
    biNormalize Rᵀ = (biNormalize R)ᵀ := by
  ext j i
  simp only [transpose_apply, biNormalize_apply, rowSum_transpose, colSum_transpose]
  ring

/-- The symmetric Gram matrix `(biNormalize R)ᵀ * biNormalize R` of a bi-normalized matrix. -/
noncomputable def biNormGram (R : Matrix m n ℝ) : Matrix n n ℝ :=
  (biNormalize R)ᵀ * biNormalize R

/-- Definitional expansion of `Matrix.biNormGram`. -/
theorem biNormGram_def (R : Matrix m n ℝ) :
    biNormGram R = (biNormalize R)ᵀ * biNormalize R :=
  rfl

@[simp, grind =]
theorem biNormGram_apply (R : Matrix m n ℝ) (j₁ j₂ : n) :
    biNormGram R j₁ j₂ = ∑ i, biNormalize R i j₁ * biNormalize R i j₂ := by
  simp [biNormGram_def, Matrix.mul_apply, transpose_apply]

/-- The bi-normalized Gram matrix is symmetric. -/
theorem isSymm_biNormGram (R : Matrix m n ℝ) : (biNormGram R).IsSymm :=
  (isHermitian_iff_isSymm.mp (by
    rw [biNormGram_def, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_self _))

/-- The bi-normalized Gram matrix is Hermitian. -/
theorem isHermitian_biNormGram (R : Matrix m n ℝ) : (biNormGram R).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_biNormGram R)

/-- Contraction bound for bi-normalized nonnegative matrices: `‖biNormalize R *ᵥ x‖₂² ≤ ‖x‖₂²`
for every `x : n → ℝ`. -/
theorem sum_sq_biNormalize_mulVec_le {R : Matrix m n ℝ} (hR : ∀ i j, 0 ≤ R i j) (x : n → ℝ) :
    ∑ i, (biNormalize R *ᵥ x) i ^ 2 ≤ ∑ j, x j ^ 2 := by
  have hrow_step : ∀ i : m,
      (biNormalize R *ᵥ x) i ^ 2 ≤ ∑ j, (R i j / R.colSum j) * x j ^ 2 := fun i ↦ by
    let f : n → ℝ := fun j ↦ Real.sqrt (R i j / R.rowSum i)
    let g : n → ℝ := fun j ↦ Real.sqrt (R i j / R.colSum j) * x j
    have hmul : (biNormalize R *ᵥ x) i = ∑ j, f j * g j := by
      simp only [mulVec, dotProduct, biNormalize_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f, g]
      rw [Real.sqrt_div (hR i j), Real.sqrt_div (hR i j)]
      have hsq : Real.sqrt (R i j) * Real.sqrt (R i j) = R i j := Real.mul_self_sqrt (hR i j)
      calc (Real.sqrt (R.rowSum i))⁻¹ * R i j * (Real.sqrt (R.colSum j))⁻¹ * x j
          = (Real.sqrt (R.rowSum i))⁻¹ * (Real.sqrt (R i j) * Real.sqrt (R i j)) *
              (Real.sqrt (R.colSum j))⁻¹ * x j := by rw [hsq]
        _ = (Real.sqrt (R i j) / Real.sqrt (R.rowSum i)) *
              (Real.sqrt (R i j) / Real.sqrt (R.colSum j) * x j) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hf_sum : ∑ j, f j ^ 2 ≤ 1 := by
      have hterm : ∀ j, f j ^ 2 = R i j / R.rowSum i := fun j ↦ by
        dsimp only [f]
        exact Real.sq_sqrt (div_nonneg (hR i j) (rowSum_nonneg hR i))
      simp_rw [hterm, ← Finset.sum_div, ← rowSum_apply]
      by_cases hr : R.rowSum i = 0
      · simp [hr]
      · simp [div_self hr]
    have hg_sum : ∑ j, g j ^ 2 = ∑ j, (R i j / R.colSum j) * x j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (hR i j) (colSum_nonneg hR j))]
    have hg_nonneg : 0 ≤ ∑ j, g j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hmul, ← hg_sum]
    calc (∑ j, f j * g j) ^ 2 ≤ (∑ j, f j ^ 2) * ∑ j, g j ^ 2 := hcs
      _ ≤ 1 * ∑ j, g j ^ 2 := mul_le_mul_of_nonneg_right hf_sum hg_nonneg
      _ = ∑ j, g j ^ 2 := one_mul _
  calc ∑ i, (biNormalize R *ᵥ x) i ^ 2
      ≤ ∑ i, ∑ j, (R i j / R.colSum j) * x j ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow_step i
    _ = ∑ j, (∑ i, R i j / R.colSum j) * x j ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
    _ = ∑ j, (R.colSum j / R.colSum j) * x j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_div, ← colSum_apply]
    _ ≤ ∑ j, 1 * x j ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          by_cases hc : R.colSum j = 0
          · simp [hc]
          · simp [div_self hc]
    _ = ∑ j, x j ^ 2 := by simp

/-- Every entry of the bi-normalized Gram matrix of a nonnegative matrix is nonnegative. -/
theorem biNormGram_apply_nonneg {R : Matrix m n ℝ} (hR : ∀ i j, 0 ≤ R i j) (j₁ j₂ : n) :
    0 ≤ biNormGram R j₁ j₂ := by
  rw [biNormGram_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (biNormalize_apply_nonneg hR i j₁) (biNormalize_apply_nonneg hR i j₂)

/-- Every diagonal entry of `biNormGram R` for a nonnegative matrix `R` is at most `1`. -/
theorem biNormGram_diag_le_one {R : Matrix m n ℝ} (hR : ∀ i j, 0 ≤ R i j) (j : n) :
    biNormGram R j j ≤ 1 := by
  have hle := sum_sq_biNormalize_mulVec_le hR (Pi.single j (1 : ℝ))
  have hlhs : ∑ i, (biNormalize R *ᵥ Pi.single j (1 : ℝ)) i ^ 2 = biNormGram R j j := by
    rw [biNormGram_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  have hrhs : ∑ k : n, (Pi.single j (1 : ℝ) k) ^ 2 = (1 : ℝ) := by
    simp [Pi.single_apply]
  rwa [hlhs, hrhs] at hle

/-- Every entry of `biNormGram R` for a nonnegative matrix `R` is at most `1`. -/
theorem biNormGram_apply_le_one {R : Matrix m n ℝ} (hR : ∀ i j, 0 ≤ R i j) (j₁ j₂ : n) :
    biNormGram R j₁ j₂ ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ biNormalize R i j₁) (fun i ↦ biNormalize R i j₂)
  have h1 : ∑ i, biNormalize R i j₁ ^ 2 ≤ 1 := by
    simpa [biNormGram_apply, sq] using biNormGram_diag_le_one hR j₁
  have h2 : ∑ i, biNormalize R i j₂ ^ 2 ≤ 1 := by
    simpa [biNormGram_apply, sq] using biNormGram_diag_le_one hR j₂
  have hsq : biNormGram R j₁ j₂ ^ 2 ≤ 1 := by
    rw [biNormGram_apply]
    calc (∑ i, biNormalize R i j₁ * biNormalize R i j₂) ^ 2
        ≤ (∑ i, biNormalize R i j₁ ^ 2) * ∑ i, biNormalize R i j₂ ^ 2 := hcs
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  nlinarith [biNormGram_apply_nonneg hR j₁ j₂]

/-- Unconditionally, the bi-normalized Gram matrix `biNormGram R` is positive semidefinite. -/
theorem posSemidef_biNormGram (R : Matrix m n ℝ) : (biNormGram R).PosSemidef := by
  rw [biNormGram_def, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self (biNormalize R)

/-- For an entrywise nonnegative matrix `R`, `1 - biNormGram R` is positive semidefinite. -/
theorem posSemidef_one_sub_biNormGram {R : Matrix m n ℝ} (hR : ∀ i j, 0 ≤ R i j) :
    (1 - biNormGram R).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_one.sub (posSemidef_biNormGram R).isHermitian) fun x ↦ ?_
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub]
  have hgram : x ⬝ᵥ biNormGram R *ᵥ x = ∑ i, (biNormalize R *ᵥ x) i ^ 2 := by
    rw [biNormGram_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [dotProduct, sq]
  have hxx : x ⬝ᵥ x = ∑ j, x j ^ 2 := by
    simp [dotProduct, sq]
  rw [hgram, hxx, sub_nonneg]
  exact sum_sq_biNormalize_mulVec_le hR x

end BiNormalize

section LoewnerIntervalAndHadamardPow

/-- If `1 - P` is positive semidefinite and `e : ι → n` is injective, then `1 - P.submatrix e e`
is positive semidefinite. -/
theorem posSemidef_one_sub_submatrix {ι n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [DecidableEq ι] [DecidableEq n] {P : Matrix n n R} (h1P : (1 - P).PosSemidef)
    {e : ι → n} (he : Function.Injective e) : (1 - P.submatrix e e).PosSemidef := by
  have hsub : (1 - P).submatrix e e = 1 - P.submatrix e e := by
    ext i j
    simp [submatrix_apply, Matrix.one_apply, he.eq_iff]
  exact hsub ▸ h1P.submatrix e

/-- Loewner-interval `[0, 1]` closure under Hadamard products: if `A`, `1 - A`, `B`, and `1 - B`
are all positive semidefinite, then `A ⊙ B` and `1 - A ⊙ B` are positive semidefinite. -/
theorem posSemidef_hadamard_of_posSemidef_one_sub {n : Type*} [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (h1A : (1 - A).PosSemidef)
    (hB : B.PosSemidef) (h1B : (1 - B).PosSemidef) :
    (A ⊙ B).PosSemidef ∧ (1 - A ⊙ B).PosSemidef := by
  refine ⟨hA.hadamard hB, ?_⟩
  have hsplit : 1 - A ⊙ B = (diagonal fun i ↦ 1 - A i i) + A ⊙ (1 - B) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_sub]
  have hdiag : (diagonal fun i : n ↦ 1 - A i i).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by simpa using h1A.diag_nonneg (i := i)
  rw [hsplit]
  exact hdiag.add (hA.hadamard h1B)

variable {m n : Type*}

/-- Natural-number entrywise Hadamard power `(hadamardPowNat A k) i j = A i j ^ k`. -/
def hadamardPowNat (A : Matrix m n ℝ) (k : ℕ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ A i j ^ k

/-- Definitional expansion of `Matrix.hadamardPowNat`. -/
theorem hadamardPowNat_def (A : Matrix m n ℝ) (k : ℕ) :
    A.hadamardPowNat k = Matrix.of fun i j ↦ A i j ^ k :=
  rfl

@[simp, grind =]
theorem hadamardPowNat_apply (A : Matrix m n ℝ) (k : ℕ) (i : m) (j : n) :
    A.hadamardPowNat k i j = A i j ^ k :=
  rfl

@[simp, grind =]
theorem hadamardPowNat_zero (A : Matrix m n ℝ) :
    A.hadamardPowNat 0 = Matrix.of 1 := by
  ext i j; simp

@[simp]
theorem hadamardPowNat_one (A : Matrix m n ℝ) :
    A.hadamardPowNat 1 = A := by
  ext i j; simp

/-- Recursive Hadamard product decomposition `A^{⊙ (k + 1)} = A^{⊙ k} ⊙ A`. -/
theorem hadamardPowNat_succ_eq_hadamard (A : Matrix m n ℝ) (k : ℕ) :
    A.hadamardPowNat (k + 1) = A.hadamardPowNat k ⊙ A := by
  ext i j; simp [pow_succ]

/-- Transposition commutes with `Matrix.hadamardPowNat`. -/
@[simp]
theorem hadamardPowNat_transpose (A : Matrix m n ℝ) (k : ℕ) :
    Aᵀ.hadamardPowNat k = (A.hadamardPowNat k)ᵀ :=
  rfl

/-- Symmetry is preserved by `Matrix.hadamardPowNat`. -/
theorem isSymm_hadamardPowNat {A : Matrix m m ℝ} (hA : A.IsSymm) (k : ℕ) :
    (A.hadamardPowNat k).IsSymm := by
  ext i j
  simp [transpose_apply, hA.apply i j]

/-- Real Hermitianness is preserved by `Matrix.hadamardPowNat`. -/
theorem isHermitian_hadamardPowNat {A : Matrix m m ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A.hadamardPowNat k).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_hadamardPowNat hA.isSymm k)

/-- Every natural-number Hadamard power of a real positive semidefinite matrix is positive
semidefinite (reusing `Matrix.PosSemidef.hadamard_pow`). -/
theorem posSemidef_hadamardPowNat {A : Matrix m m ℝ} (hA : A.PosSemidef) (k : ℕ) :
    (A.hadamardPowNat k).PosSemidef :=
  hA.hadamard_pow k

/-- For `1 ≤ k`, if `A` and `1 - A` are positive semidefinite, then `1 - A.hadamardPowNat k` is
positive semidefinite. -/
theorem posSemidef_one_sub_hadamardPowNat [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosSemidef) (h1A : (1 - A).PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    (1 - A.hadamardPowNat k).PosSemidef := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  clear hk
  induction k' with
  | zero => simpa using h1A
  | succ k' ih =>
    rw [hadamardPowNat_succ_eq_hadamard]
    exact (posSemidef_hadamard_of_posSemidef_one_sub
      (posSemidef_hadamardPowNat hA (k' + 1)) ih hA h1A).2

/-- Natural-number cast compatibility between `Matrix.hadamardPow` and `Matrix.hadamardPowNat`. -/
@[simp]
theorem hadamardPow_natCast (A : Matrix m n ℝ) (k : ℕ) :
    A.hadamardPow (k : ℝ) = A.hadamardPowNat k := by
  ext i j
  simp [Real.rpow_natCast]

/-- Zeroth real Hadamard power `A.hadamardPow 0` has all entries equal to `1`. -/
@[simp]
theorem hadamardPow_zero (A : Matrix m n ℝ) :
    A.hadamardPow 0 = Matrix.of 1 := by
  ext i j; simp

/-- Symmetry is preserved by `Matrix.hadamardPow`. -/
theorem isSymm_hadamardPow {A : Matrix m m ℝ} (hA : A.IsSymm) (s : ℝ) :
    (A.hadamardPow s).IsSymm :=
  (hadamardPow_isHermitian (isHermitian_iff_isSymm.mpr hA) s).isSymm

/-- Entrywise nonnegativity of `Matrix.hadamardPow A s` when `0 ≤ A i j`. -/
theorem hadamardPow_apply_nonneg {A : Matrix m n ℝ} {i : m} {j : n}
    (hA : 0 ≤ A i j) (s : ℝ) : 0 ≤ A.hadamardPow s i j := by
  rw [hadamardPow_apply]
  exact Real.rpow_nonneg hA s

/-- Entrywise upper bound `A.hadamardPow s i j ≤ 1` when `0 ≤ A i j ≤ 1` and `0 ≤ s`. -/
theorem hadamardPow_apply_le_one {A : Matrix m n ℝ} {i : m} {j : n}
    (hA0 : 0 ≤ A i j) (hA1 : A i j ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    A.hadamardPow s i j ≤ 1 := by
  rw [hadamardPow_apply]
  exact Real.rpow_le_one hA0 hA1 hs

end LoewnerIntervalAndHadamardPow

/-! ### 3. Concrete `Fin 2` Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Sharpness of `1 ≤ k` in `Matrix.posSemidef_one_sub_hadamardPowNat`: for the `2 × 2` identity
matrix, `1 - hadamardPowNat 1 0` has negative quadratic form at `![1, 1]`. -/
theorem not_posSemidef_one_sub_hadamardPowNat_zero_fin2 :
    ¬ (1 - hadamardPowNat (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).PosSemidef := by
  intro hpsd
  have hq := hpsd.dotProduct_mulVec_nonneg ![(1 : ℝ), 1]
  simp [dotProduct, mulVec, Fin.sum_univ_two] at hq
  norm_num at hq

/-- Sharpness of injectivity in `Matrix.posSemidef_one_sub_submatrix`: pulling back
`(1 : Matrix (Fin 1) (Fin 1) ℝ)` along the non-injective map `fun _ : Fin 2 ↦ (0 : Fin 1)` fails
to preserve `(1 - P).PosSemidef`. -/
theorem not_posSemidef_one_sub_submatrix_const_fin2 :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let e : Fin 2 → Fin 1 := fun _ ↦ 0
    P.PosSemidef ∧ (1 - P).PosSemidef ∧ ¬ (1 - P.submatrix e e).PosSemidef := by
  refine ⟨PosSemidef.one, by simpa only [sub_self] using PosSemidef.zero, fun hpsd ↦ ?_⟩
  have hq := hpsd.dotProduct_mulVec_nonneg ![(1 : ℝ), 1]
  simp [dotProduct, mulVec, Fin.sum_univ_two] at hq
  norm_num at hq

/-- Non-vacuity witness on `Fin 2`: a nonnegative `2 × 2` matrix with bi-normalized Gram matrix
lying in the Loewner interval `[0, 1]`, together with its quadratic Hadamard power, strictly
positive Dirichlet smoothness, and exact spectral filter action on `![1, -1]`. -/
theorem biNormGram_and_spectralFilter_fin2_witness :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let hL : A.outLaplacian.IsHermitian :=
      isHermitian_iff_isSymm.mpr ((isSymm_outLaplacian_iff A).mpr
        (ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]))
    (∀ i j, 0 ≤ biNormGram R i j ∧ biNormGram R i j ≤ 1) ∧
      (biNormGram R).PosSemidef ∧ (1 - biNormGram R).PosSemidef ∧
      ((biNormGram R).hadamardPowNat 2).PosSemidef ∧
      (1 - (biNormGram R).hadamardPowNat 2).PosSemidef ∧
      0 < A.dirichletSmoothness ![(1 : ℝ), -1] ∧
      hL.graphConv (fun t ↦ 1 - t ^ 2) ![(1 : ℝ), -1] = ![(-3 : ℝ), 3] := by
  dsimp only
  set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hsym : A.IsSymm := ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have hL : A.outLaplacian.IsHermitian :=
    isHermitian_iff_isSymm.mpr ((isSymm_outLaplacian_iff A).mpr hsym)
  have hR : ∀ i j, 0 ≤ R i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [R]
  have hgram : (biNormGram R).PosSemidef := posSemidef_biNormGram R
  have h1gram : (1 - biNormGram R).PosSemidef := posSemidef_one_sub_biNormGram hR
  refine ⟨fun i j ↦ ⟨biNormGram_apply_nonneg hR i j, biNormGram_apply_le_one hR i j⟩,
    hgram, h1gram, posSemidef_hadamardPowNat hgram 2,
    posSemidef_one_sub_hadamardPowNat hgram h1gram (by norm_num), ?_, ?_⟩
  · simp [dirichletSmoothness_def, Fin.sum_univ_two]
    norm_num
  · have hfun : (fun t : ℝ ↦ 1 - t ^ 2) =
        fun t ↦ (1 - Polynomial.X ^ 2 : Polynomial ℝ).eval t := by
      ext t; simp
    rw [IsHermitian.graphConv_def, hfun,
      IsHermitian.spectralFilter_aeval_polynomial hL (1 - Polynomial.X ^ 2)]
    simp only [map_sub, map_one, sub_mulVec, one_mulVec, sq]
    ext i
    fin_cases i <;> simp [Matrix.mul_apply, mulVec, dotProduct, outLaplacian_apply, outWeight_def,
      A, Fin.sum_univ_two] <;> norm_num

end Witnesses

end Matrix
