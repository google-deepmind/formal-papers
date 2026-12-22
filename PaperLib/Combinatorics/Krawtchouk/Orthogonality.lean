module

public import PaperLib.Combinatorics.Krawtchouk.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Krawtchouk Matrices, Binomial Orthogonality, and Weight-Diagonal Inversion

Reusable matrix, transform, binomial orthogonality, and weight-diagonal inversion theory for
general one-variable Krawtchouk polynomials over commutative rings and fields:

- The $(N + 1) \times (N + 1)$ Krawtchouk matrix $\Phi^{(N)}_{ij} = k_i(j, N)$, row-action
  transform $\mathcal{K}(f) = f \Phi^{(N)}$, column-action dual transform
  $\mathcal{K}^*(f) = \Phi^{(N)} f$, and bundled $R$-linear endomorphisms.
- Binomial expectation $\langle f \rangle$, inner product $\langle f, g \rangle$,
  generating-function pairing $\langle G_N(v), G_N(w) \rangle = (1 + v w \sigma^2)^N$, matrix
  orthogonality $\Phi B \Phi^T = \Gamma$ over commutative rings with $p + q = 1$, entrywise
  orthogonality, and the orthogonality inverse $B \Phi^T \Gamma^{-1}$ over characteristic-zero
  fields.
- Weight-diagonal inversion $\Phi P \Phi = \lambda^N P'$ over commutative rings with $p + q = 1$,
  its field inverse $\Phi^{-1} = \lambda^{-N} P \Phi P'^{-1}$ requiring neither
  $\mathrm{char}(K) = 0$ nor $q \ne 0$, transform and dual-transform inversion, agreement with the
  orthogonality inverse, and rational positive and boundary-sharpness witnesses.

## Main declarations

- `Krawtchouk.matrix`, `Krawtchouk.map_matrix`, `Krawtchouk.transform`,
  `Krawtchouk.transform_eq_vecMul`, `Krawtchouk.transformLinearMap`, `Krawtchouk.dualTransform`,
  `Krawtchouk.dualTransform_eq_mulVec`, `Krawtchouk.dualTransformLinearMap`.
- `Krawtchouk.binomialExpectation`, `Krawtchouk.binomialInner`, `Krawtchouk.binomialInner_genFun`,
  `Krawtchouk.binomialDiag`, `Krawtchouk.normDiag`,
  `Krawtchouk.matrix_mul_binomialDiag_mul_transpose`, `Krawtchouk.binomialInner_coeff`,
  `Krawtchouk.binomialInner_coeff_self`, `Krawtchouk.binomialInner_coeff_of_ne`,
  `Krawtchouk.normDiagInv`, `Krawtchouk.orthogInv`, `Krawtchouk.matrix_mul_orthogInv`,
  `Krawtchouk.orthogInv_mul_matrix`.
- `Krawtchouk.probDiag`, `Krawtchouk.probSwapDiag`, `Krawtchouk.sum_genFun_mul_probDiag_mul_coeff`,
  `Krawtchouk.bivariate_genFun_probDiag`, `Krawtchouk.matrix_mul_probDiag_mul_matrix`,
  `Krawtchouk.probSwapDiagInv`, `Krawtchouk.invMatrix`, `Krawtchouk.invMatrix_apply`,
  `Krawtchouk.matrix_mul_invMatrix`, `Krawtchouk.invMatrix_mul_matrix`,
  `Krawtchouk.vecMul_transform_invMatrix`, `Krawtchouk.invMatrix_mulVec_dualTransform`,
  `Krawtchouk.orthogInv_eq_invMatrix`.
- `Krawtchouk.exists_rational_ortho_and_inv_witness`,
  `Krawtchouk.exists_zero_q_inversion_sharpness_witness`,
  `Krawtchouk.exists_zero_p_inversion_sharpness_witness`.

## References

* Quentin Labriet, Lucia Morey, Luc Vinet, *Algebraic interpretation of discrete families of
  matrix valued orthogonal polynomials*, arXiv:2510.25948 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Krawtchouk

open Finset Nat Polynomial
open scoped Matrix

/-! ### Krawtchouk Matrix and Transforms -/

section MatrixAndTransforms

variable {R : Type*} [CommRing R]

/-- The $(N + 1) \times (N + 1)$ Krawtchouk matrix $\Phi^{(N)}$ with entry
$\Phi^{(N)}_{ij} = k_i(j, N)$. -/
def matrix (lam p q : R) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun i j ↦ coeff lam p q (i : ℕ) (j : ℕ) N

theorem matrix_def (lam p q : R) (N : ℕ) :
    matrix lam p q N =
      Matrix.of fun (i j : Fin (N + 1)) ↦ coeff lam p q (i : ℕ) (j : ℕ) N :=
  rfl

@[simp, grind =]
theorem matrix_apply (lam p q : R) (N : ℕ) (i j : Fin (N + 1)) :
    matrix lam p q N i j = coeff lam p q (i : ℕ) (j : ℕ) N :=
  rfl

/-- Ring-homomorphism compatibility of `Krawtchouk.matrix`. -/
theorem map_matrix {S : Type*} [CommRing S] (f : R →+* S) (lam p q : R) (N : ℕ) :
    (matrix lam p q N).map f = matrix (f lam) (f p) (f q) N := by
  ext i j
  simp only [Matrix.map_apply, matrix_apply, map_coeff]

/-- Standard (row-action) Krawtchouk transform of $f : \mathrm{Fin}\, (N + 1) \to R$:
$\mathcal{K}(f)(j) = \sum_{n=0}^N f(n) k_n(j, N)$. -/
def transform (lam p q : R) (N : ℕ) (f : Fin (N + 1) → R) (j : Fin (N + 1)) : R :=
  ∑ n : Fin (N + 1), f n * coeff lam p q (n : ℕ) (j : ℕ) N

theorem transform_def (lam p q : R) (N : ℕ) (f : Fin (N + 1) → R) (j : Fin (N + 1)) :
    transform lam p q N f j = ∑ n : Fin (N + 1), f n * coeff lam p q (n : ℕ) (j : ℕ) N :=
  rfl

@[simp, grind =]
theorem transform_apply (lam p q : R) (N : ℕ) (f : Fin (N + 1) → R) (j : Fin (N + 1)) :
    transform lam p q N f j = ∑ n : Fin (N + 1), f n * coeff lam p q (n : ℕ) (j : ℕ) N :=
  rfl

/-- Matrix-row characterization of the standard Krawtchouk transform:
$\mathcal{K}(f) = f \Phi^{(N)}$. -/
theorem transform_eq_vecMul (lam p q : R) (N : ℕ) (f : Fin (N + 1) → R) :
    transform lam p q N f = f ᵥ* matrix lam p q N := by
  funext j; simp [Matrix.vecMul, dotProduct]

theorem transform_add (lam p q : R) (N : ℕ) (f g : Fin (N + 1) → R) :
    transform lam p q N (f + g) = transform lam p q N f + transform lam p q N g := by
  funext j; simp [add_mul, sum_add_distrib]

theorem transform_smul (lam p q : R) (N : ℕ) (c : R) (f : Fin (N + 1) → R) :
    transform lam p q N (c • f) = c • transform lam p q N f := by
  funext j; simp [mul_sum, mul_assoc]

theorem transform_zero (lam p q : R) (N : ℕ) :
    transform lam p q N 0 = 0 := by
  funext j; simp

/-- The standard Krawtchouk transform bundled as an $R$-linear endomorphism of
$\mathrm{Fin}\, (N + 1) \to R$. -/
def transformLinearMap (lam p q : R) (N : ℕ) :
    (Fin (N + 1) → R) →ₗ[R] (Fin (N + 1) → R) where
  toFun := transform lam p q N
  map_add' := transform_add lam p q N
  map_smul' := transform_smul lam p q N

@[simp, grind =]
theorem transformLinearMap_apply (lam p q : R) (N : ℕ) (f : Fin (N + 1) → R) :
    transformLinearMap lam p q N f = transform lam p q N f :=
  rfl

/-- Dual (column-action) Krawtchouk transform of $f : \mathrm{Fin}\, (N + 1) \to R$:
$\mathcal{K}^*(f)(n) = \sum_{j=0}^N k_n(j, N) f(j)$. -/
def dualTransform (lam p q : R) (N : ℕ) (f : Fin (N + 1) → R) (n : Fin (N + 1)) : R :=
  ∑ j : Fin (N + 1), coeff lam p q (n : ℕ) (j : ℕ) N * f j

theorem dualTransform_def (lam p q : R) (N : ℕ) (f : Fin (N + 1) → R) (n : Fin (N + 1)) :
    dualTransform lam p q N f n = ∑ j : Fin (N + 1), coeff lam p q (n : ℕ) (j : ℕ) N * f j :=
  rfl

@[simp, grind =]
theorem dualTransform_apply (lam p q : R) (N : ℕ) (f : Fin (N + 1) → R) (n : Fin (N + 1)) :
    dualTransform lam p q N f n = ∑ j : Fin (N + 1), coeff lam p q (n : ℕ) (j : ℕ) N * f j :=
  rfl

/-- Matrix-column characterization of the dual Krawtchouk transform:
$\mathcal{K}^*(f) = \Phi^{(N)} f$. -/
theorem dualTransform_eq_mulVec (lam p q : R) (N : ℕ) (f : Fin (N + 1) → R) :
    dualTransform lam p q N f = matrix lam p q N *ᵥ f := by
  funext n; simp [Matrix.mulVec, dotProduct]

theorem dualTransform_add (lam p q : R) (N : ℕ) (f g : Fin (N + 1) → R) :
    dualTransform lam p q N (f + g) = dualTransform lam p q N f + dualTransform lam p q N g := by
  funext n; simp [mul_add, sum_add_distrib]

theorem dualTransform_smul (lam p q : R) (N : ℕ) (c : R) (f : Fin (N + 1) → R) :
    dualTransform lam p q N (c • f) = c • dualTransform lam p q N f := by
  funext n; simp [mul_sum, mul_left_comm]

theorem dualTransform_zero (lam p q : R) (N : ℕ) :
    dualTransform lam p q N 0 = 0 := by
  funext n; simp

/-- The dual Krawtchouk transform bundled as an $R$-linear endomorphism of
$\mathrm{Fin}\, (N + 1) \to R$. -/
def dualTransformLinearMap (lam p q : R) (N : ℕ) :
    (Fin (N + 1) → R) →ₗ[R] (Fin (N + 1) → R) where
  toFun := dualTransform lam p q N
  map_add' := dualTransform_add lam p q N
  map_smul' := dualTransform_smul lam p q N

@[simp, grind =]
theorem dualTransformLinearMap_apply (lam p q : R) (N : ℕ) (f : Fin (N + 1) → R) :
    dualTransformLinearMap lam p q N f = dualTransform lam p q N f :=
  rfl

end MatrixAndTransforms

/-! ### Binomial Expectation, Inner Product, and Orthogonality -/

section BinomialOrthogonality

variable {R : Type*} [CommRing R]

/-- Binomial expectation of $f : \mathrm{Fin}\, (N + 1) \to R$ with weights $p, q$:
$\langle f \rangle = \sum_{j=0}^N \binom{N}{j} f(j) p^{N - j} q^j$. -/
def binomialExpectation (p q : R) (N : ℕ) (f : Fin (N + 1) → R) : R :=
  ∑ j : Fin (N + 1), (N.choose (j : ℕ) : R) * f j * p ^ (N - (j : ℕ)) * q ^ (j : ℕ)

theorem binomialExpectation_def (p q : R) (N : ℕ) (f : Fin (N + 1) → R) :
    binomialExpectation p q N f =
      ∑ j : Fin (N + 1), (N.choose (j : ℕ) : R) * f j * p ^ (N - (j : ℕ)) * q ^ (j : ℕ) :=
  rfl

theorem binomialExpectation_add (p q : R) (N : ℕ) (f g : Fin (N + 1) → R) :
    binomialExpectation p q N (f + g) =
      binomialExpectation p q N f + binomialExpectation p q N g := by
  simp_rw [binomialExpectation_def]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]; ring

theorem binomialExpectation_smul (p q : R) (N : ℕ) (c : R) (f : Fin (N + 1) → R) :
    binomialExpectation p q N (c • f) = c * binomialExpectation p q N f := by
  rw [binomialExpectation_def, binomialExpectation_def, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Binomial expectation of a constant function: $\langle c \rangle = c (p + q)^N$. -/
theorem binomialExpectation_const (p q c : R) (N : ℕ) :
    binomialExpectation p q N (fun _ ↦ c) = c * (p + q) ^ N := by
  rw [binomialExpectation_def, add_comm p q, add_pow, mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_; ring

/-- Binomial expectation of a constant function when $p + q = 1$: $\langle c \rangle = c$. -/
theorem binomialExpectation_const_of_add_eq_one {p q : R} (c : R) (N : ℕ) (hpq : p + q = 1) :
    binomialExpectation p q N (fun _ ↦ c) = c := by
  rw [binomialExpectation_const, hpq, one_pow, mul_one]

/-- Binomial inner product of $f, g : \mathrm{Fin}\, (N + 1) \to R$:
$\langle f, g \rangle = \langle f \cdot g \rangle$. -/
def binomialInner (p q : R) (N : ℕ) (f g : Fin (N + 1) → R) : R :=
  binomialExpectation p q N (fun j ↦ f j * g j)

theorem binomialInner_def (p q : R) (N : ℕ) (f g : Fin (N + 1) → R) :
    binomialInner p q N f g = binomialExpectation p q N (fun j ↦ f j * g j) :=
  rfl

theorem binomialInner_comm (p q : R) (N : ℕ) (f g : Fin (N + 1) → R) :
    binomialInner p q N f g = binomialInner p q N g f := by
  simp only [binomialInner_def, mul_comm]

theorem binomialInner_add_left (p q : R) (N : ℕ) (f₁ f₂ g : Fin (N + 1) → R) :
    binomialInner p q N (f₁ + f₂) g =
      binomialInner p q N f₁ g + binomialInner p q N f₂ g := by
  have hfun : (fun j ↦ (f₁ + f₂) j * g j) =
      (fun j ↦ f₁ j * g j) + (fun j ↦ f₂ j * g j) := by
    funext j; simp [add_mul]
  rw [binomialInner_def, hfun, binomialExpectation_add]; rfl

theorem binomialInner_smul_left (p q : R) (N : ℕ) (c : R) (f g : Fin (N + 1) → R) :
    binomialInner p q N (c • f) g = c * binomialInner p q N f g := by
  have hfun : (fun j ↦ (c • f) j * g j) = c • (fun j ↦ f j * g j) := by
    funext j; simp [mul_assoc]
  rw [binomialInner_def, hfun, binomialExpectation_smul]; rfl

/-- Binomial inner product of two Krawtchouk generating functions: whenever $p + q = 1$,
$\langle G_N(v), G_N(w) \rangle = (1 + v w \sigma^2)^N$ where $\sigma^2 = \lambda^2 p q$. -/
theorem binomialInner_genFun (lam : R) {p q : R} (v w : R) (N : ℕ) (hpq : p + q = 1) :
    binomialInner p q N
        (fun j ↦ genFun lam p q v (j : ℕ) N) (fun j ↦ genFun lam p q w (j : ℕ) N) =
      (1 + v * w * bernoulliVar lam p q) ^ N := by
  have hbase :
      q * (1 - lam * p * v) * (1 - lam * p * w) +
        p * (1 + lam * q * v) * (1 + lam * q * w) =
      1 + v * w * bernoulliVar lam p q := by
    rw [bernoulliVar_eq]
    have hq : q = 1 - p := by linear_combination hpq
    subst hq; ring
  rw [← hbase, add_pow, binomialInner_def, binomialExpectation_def, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [genFun_def, genFun_def, mul_pow, mul_pow, mul_pow, mul_pow]; ring

/-- The $(N + 1) \times (N + 1)$ diagonal matrix of binomial weights
$B = \mathrm{diag}\bigl(\binom{N}{i} p^{N - i} q^i\bigr)$. -/
def binomialDiag (p q : R) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.diagonal fun i : Fin (N + 1) ↦
    (N.choose (i : ℕ) : R) * p ^ (N - (i : ℕ)) * q ^ (i : ℕ)

theorem binomialDiag_def (p q : R) (N : ℕ) :
    binomialDiag p q N = Matrix.diagonal fun i : Fin (N + 1) ↦
      (N.choose (i : ℕ) : R) * p ^ (N - (i : ℕ)) * q ^ (i : ℕ) :=
  rfl

@[simp, grind =]
theorem binomialDiag_apply (p q : R) (N : ℕ) (i j : Fin (N + 1)) :
    binomialDiag p q N i j =
      if i = j then (N.choose (i : ℕ) : R) * p ^ (N - (i : ℕ)) * q ^ (i : ℕ) else 0 :=
  rfl

/-- The $(N + 1) \times (N + 1)$ diagonal matrix of Krawtchouk squared norms
$\Gamma = \mathrm{diag}\bigl(\binom{N}{i} (\lambda^2 p q)^i\bigr)$. -/
def normDiag (lam p q : R) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.diagonal fun i : Fin (N + 1) ↦
    (N.choose (i : ℕ) : R) * bernoulliVar lam p q ^ (i : ℕ)

theorem normDiag_def (lam p q : R) (N : ℕ) :
    normDiag lam p q N = Matrix.diagonal fun i : Fin (N + 1) ↦
      (N.choose (i : ℕ) : R) * bernoulliVar lam p q ^ (i : ℕ) :=
  rfl

@[simp, grind =]
theorem normDiag_apply (lam p q : R) (N : ℕ) (i j : Fin (N + 1)) :
    normDiag lam p q N i j =
      if i = j then (N.choose (i : ℕ) : R) * bernoulliVar lam p q ^ (i : ℕ) else 0 :=
  rfl

private theorem matrix_mul_binomialDiag_mul_transpose_apply (lam p q : R) (N : ℕ)
    (i m : Fin (N + 1)) :
    (matrix lam p q N * binomialDiag p q N * (matrix lam p q N)ᵀ) i m =
      binomialInner p q N
        (fun j ↦ coeff lam p q (i : ℕ) (j : ℕ) N)
        (fun j ↦ coeff lam p q (m : ℕ) (j : ℕ) N) := by
  rw [Matrix.mul_apply, binomialInner_def, binomialExpectation_def]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [binomialDiag_def, Matrix.mul_diagonal, matrix_apply, Matrix.transpose_apply, matrix_apply]
  ring

private theorem sum_bivariate_matrix_mul_binomialDiag_mul_transpose (lam : R) {p q : R}
    (v w : R) (N : ℕ) (hpq : p + q = 1) :
    (∑ i : Fin (N + 1), ∑ m : Fin (N + 1),
      v ^ (i : ℕ) * w ^ (m : ℕ) *
        (matrix lam p q N * binomialDiag p q N * (matrix lam p q N)ᵀ) i m) =
      ∑ i : Fin (N + 1), ∑ m : Fin (N + 1),
        v ^ (i : ℕ) * w ^ (m : ℕ) * normDiag lam p q N i m := by
  have hlhs :
      (∑ i : Fin (N + 1), ∑ m : Fin (N + 1),
        v ^ (i : ℕ) * w ^ (m : ℕ) *
          (matrix lam p q N * binomialDiag p q N * (matrix lam p q N)ᵀ) i m) =
      (1 + v * w * bernoulliVar lam p q) ^ N := by
    rw [← binomialInner_genFun lam v w N hpq, binomialInner_def, binomialExpectation_def]
    simp_rw [matrix_mul_binomialDiag_mul_transpose_apply, binomialInner_def,
      binomialExpectation_def, mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext m; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj_le : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.isLt
    rw [genFun_eq_sum lam p q v hj_le, genFun_eq_sum lam p q w hj_le,
      ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    symm
    rw [sum_mul, mul_sum, sum_mul, sum_mul, sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum, mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_; ring
  have hrhs :
      (∑ i : Fin (N + 1), ∑ m : Fin (N + 1),
        v ^ (i : ℕ) * w ^ (m : ℕ) * normDiag lam p q N i m) =
      (1 + v * w * bernoulliVar lam p q) ^ N := by
    rw [add_comm (1 : R) (v * w * bernoulliVar lam p q), add_pow, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_single i]
    · simp only [normDiag_apply, ↓reduceIte, one_pow, mul_one, mul_pow]; ring
    · intro m _ hmi; simp [normDiag_apply, hmi.symm]
    · intro hi; exact absurd (mem_univ i) hi
  rw [hlhs, hrhs]

/-- Matrix orthogonality of Krawtchouk polynomials over an arbitrary commutative ring: whenever
$p + q = 1$, $\Phi B \Phi^T = \Gamma$. -/
theorem matrix_mul_binomialDiag_mul_transpose (lam : R) {p q : R} (N : ℕ) (hpq : p + q = 1) :
    matrix lam p q N * binomialDiag p q N * (matrix lam p q N)ᵀ = normDiag lam p q N := by
  let f : R →+* Polynomial (Polynomial R) := Polynomial.C.comp Polynomial.C
  have hpq' : f p + f q = (1 : Polynomial (Polynomial R)) := by rw [← map_add, hpq, map_one]
  have hbiv := sum_bivariate_matrix_mul_binomialDiag_mul_transpose
    (f lam) (X : Polynomial (Polynomial R)) (C (X : Polynomial R)) N hpq'
  have hmapLHS (i m : Fin (N + 1)) :
      f ((matrix lam p q N * binomialDiag p q N * (matrix lam p q N)ᵀ) i m) =
        (matrix (f lam) (f p) (f q) N * binomialDiag (f p) (f q) N *
          (matrix (f lam) (f p) (f q) N)ᵀ) i m := by
    rw [matrix_mul_binomialDiag_mul_transpose_apply, matrix_mul_binomialDiag_mul_transpose_apply,
      binomialInner_def, binomialInner_def, binomialExpectation_def, binomialExpectation_def,
      map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_pow, map_natCast, map_coeff]
  have hmapRHS (i m : Fin (N + 1)) :
      f (normDiag lam p q N i m) = normDiag (f lam) (f p) (f q) N i m := by
    by_cases him : i = m
    · subst him
      simp only [normDiag_apply, ↓reduceIte, bernoulliVar_eq, map_mul, map_pow, map_natCast]
    · simp [normDiag_apply, him]
  ext i m
  have houter :
      (∑ a : Fin (N + 1), (X : Polynomial (Polynomial R)) ^ (a : ℕ) *
        C (∑ b : Fin (N + 1), (X : Polynomial R) ^ (b : ℕ) *
          C ((matrix lam p q N * binomialDiag p q N * (matrix lam p q N)ᵀ) a b))) =
      ∑ a : Fin (N + 1), (X : Polynomial (Polynomial R)) ^ (a : ℕ) *
        C (∑ b : Fin (N + 1), (X : Polynomial R) ^ (b : ℕ) * C (normDiag lam p q N a b)) := by
    have hre (M : Matrix (Fin (N + 1)) (Fin (N + 1)) R) :
        (∑ a : Fin (N + 1), (X : Polynomial (Polynomial R)) ^ (a : ℕ) *
          C (∑ b : Fin (N + 1), (X : Polynomial R) ^ (b : ℕ) * C (M a b))) =
        ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          (X : Polynomial (Polynomial R)) ^ (a : ℕ) * (C (X : Polynomial R)) ^ (b : ℕ) *
            f (M a b) := by
      refine sum_congr rfl fun a _ ↦ ?_
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      simp only [f, RingHom.comp_apply, map_mul, map_pow, mul_assoc]
    rw [hre, hre]
    simp_rw [hmapLHS, hmapRHS]
    exact hbiv
  exact eq_of_sum_X_pow_mul_C_eq _ _ (eq_of_sum_X_pow_mul_C_eq _ _ houter i) m

/-- Entrywise orthogonality of Krawtchouk polynomials under the binomial inner product: whenever
$p + q = 1$, $\langle k_i, k_m \rangle = \delta_{i m} \binom{N}{i} (\lambda^2 p q)^i$. -/
theorem binomialInner_coeff (lam : R) {p q : R} {N : ℕ} (i m : Fin (N + 1)) (hpq : p + q = 1) :
    binomialInner p q N
        (fun j ↦ coeff lam p q (i : ℕ) (j : ℕ) N)
        (fun j ↦ coeff lam p q (m : ℕ) (j : ℕ) N) =
      if i = m then (N.choose (i : ℕ) : R) * bernoulliVar lam p q ^ (i : ℕ) else 0 := by
  have h := congr_fun (congr_fun (matrix_mul_binomialDiag_mul_transpose lam N hpq) i) m
  rw [matrix_mul_binomialDiag_mul_transpose_apply, normDiag_apply] at h
  exact h

/-- Squared binomial norm of $k_i(\cdot, N)$: whenever $p + q = 1$,
$\langle k_i, k_i \rangle = \binom{N}{i} (\lambda^2 p q)^i$. -/
theorem binomialInner_coeff_self (lam : R) {p q : R} {N : ℕ} (i : Fin (N + 1)) (hpq : p + q = 1) :
    binomialInner p q N
        (fun j ↦ coeff lam p q (i : ℕ) (j : ℕ) N)
        (fun j ↦ coeff lam p q (i : ℕ) (j : ℕ) N) =
      (N.choose (i : ℕ) : R) * bernoulliVar lam p q ^ (i : ℕ) := by
  simpa using binomialInner_coeff lam i i hpq

/-- Orthogonality of distinct Krawtchouk polynomials: whenever $i \ne m$ and $p + q = 1$,
$\langle k_i, k_m \rangle = 0$. -/
theorem binomialInner_coeff_of_ne (lam : R) {p q : R} {N : ℕ} {i m : Fin (N + 1)}
    (him : i ≠ m) (hpq : p + q = 1) :
    binomialInner p q N
        (fun j ↦ coeff lam p q (i : ℕ) (j : ℕ) N)
        (fun j ↦ coeff lam p q (m : ℕ) (j : ℕ) N) = 0 := by
  simpa [him] using binomialInner_coeff lam i m hpq

end BinomialOrthogonality

section OrthogonalityInverse

variable {K : Type*} [Field K]

/-- Formal inverse of the diagonal norm matrix $\Gamma$:
$\Gamma^{-1} = \mathrm{diag}\bigl((\binom{N}{i} (\lambda^2 p q)^i)^{-1}\bigr)$. -/
def normDiagInv (lam p q : K) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  Matrix.diagonal fun i : Fin (N + 1) ↦
    ((N.choose (i : ℕ) : K) * bernoulliVar lam p q ^ (i : ℕ))⁻¹

theorem normDiagInv_def (lam p q : K) (N : ℕ) :
    normDiagInv lam p q N = Matrix.diagonal fun i : Fin (N + 1) ↦
      ((N.choose (i : ℕ) : K) * bernoulliVar lam p q ^ (i : ℕ))⁻¹ :=
  rfl

@[simp, grind =]
theorem normDiagInv_apply (lam p q : K) (N : ℕ) (i j : Fin (N + 1)) :
    normDiagInv lam p q N i j =
      if i = j then ((N.choose (i : ℕ) : K) * bernoulliVar lam p q ^ (i : ℕ))⁻¹ else 0 :=
  rfl

/-- Orthogonality-based formal inverse of the Krawtchouk matrix:
$B \Phi^T \Gamma^{-1}$. -/
def orthogInv (lam p q : K) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  binomialDiag p q N * (matrix lam p q N)ᵀ * normDiagInv lam p q N

theorem orthogInv_def (lam p q : K) (N : ℕ) :
    orthogInv lam p q N = binomialDiag p q N * (matrix lam p q N)ᵀ * normDiagInv lam p q N :=
  rfl

private theorem normDiag_mul_normDiagInv [CharZero K] {lam p q : K} (N : ℕ)
    (hlam : lam ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    normDiag lam p q N * normDiagInv lam p q N = 1 := by
  rw [normDiag_def, normDiagInv_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have hchoose : (N.choose (i : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)).ne'
    have hvar : bernoulliVar lam p q ≠ 0 := by
      rw [bernoulliVar_eq]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam) hp) hq
    exact mul_inv_cancel₀ (mul_ne_zero hchoose (pow_ne_zero (i : ℕ) hvar))
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Right-inverse identity for the orthogonality inverse over a characteristic-zero field:
whenever $p + q = 1$ and $\lambda, p, q \ne 0$, $\Phi (B \Phi^T \Gamma^{-1}) = I_{N+1}$. -/
theorem matrix_mul_orthogInv [CharZero K] {lam p q : K} (N : ℕ)
    (hpq : p + q = 1) (hlam : lam ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    matrix lam p q N * orthogInv lam p q N = 1 := by
  rw [orthogInv_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    matrix_mul_binomialDiag_mul_transpose lam N hpq, normDiag_mul_normDiagInv N hlam hp hq]

/-- Left-inverse identity for the orthogonality inverse over a characteristic-zero field:
whenever $p + q = 1$ and $\lambda, p, q \ne 0$, $(B \Phi^T \Gamma^{-1}) \Phi = I_{N+1}$. -/
theorem orthogInv_mul_matrix [CharZero K] {lam p q : K} (N : ℕ)
    (hpq : p + q = 1) (hlam : lam ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    orthogInv lam p q N * matrix lam p q N = 1 :=
  mul_eq_one_comm.mp (matrix_mul_orthogInv N hpq hlam hp hq)

end OrthogonalityInverse

/-! ### Weight-Diagonal Matrix Inversion -/

section WeightDiagonalInversion

variable {R : Type*} [CommRing R]

/-- The $(N + 1) \times (N + 1)$ diagonal weight matrix
$P = \mathrm{diag}\bigl((\lambda p)^{N - j}\bigr)$. -/
def probDiag (lam p : R) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.diagonal fun j : Fin (N + 1) ↦ (lam * p) ^ (N - (j : ℕ))

theorem probDiag_def (lam p : R) (N : ℕ) :
    probDiag lam p N = Matrix.diagonal fun j : Fin (N + 1) ↦ (lam * p) ^ (N - (j : ℕ)) :=
  rfl

@[simp, grind =]
theorem probDiag_apply (lam p : R) (N : ℕ) (i j : Fin (N + 1)) :
    probDiag lam p N i j = if i = j then (lam * p) ^ (N - (i : ℕ)) else 0 :=
  rfl

/-- The $(N + 1) \times (N + 1)$ reversed diagonal weight matrix
$P' = \mathrm{diag}\bigl((\lambda p)^j\bigr)$. -/
def probSwapDiag (lam p : R) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.diagonal fun j : Fin (N + 1) ↦ (lam * p) ^ (j : ℕ)

theorem probSwapDiag_def (lam p : R) (N : ℕ) :
    probSwapDiag lam p N = Matrix.diagonal fun j : Fin (N + 1) ↦ (lam * p) ^ (j : ℕ) :=
  rfl

@[simp, grind =]
theorem probSwapDiag_apply (lam p : R) (N : ℕ) (i j : Fin (N + 1)) :
    probSwapDiag lam p N i j = if i = j then (lam * p) ^ (i : ℕ) else 0 :=
  rfl

/-- Generating-function contraction with the diagonal weight matrix $P$: whenever $p + q = 1$,
$\sum_{n=0}^N G_N(v; n) (\lambda p)^{N - n} k_n(j, N) = \lambda^N (\lambda p)^j v^j$. -/
theorem sum_genFun_mul_probDiag_mul_coeff (lam : R) {p q : R} (v : R) {N : ℕ}
    (j : Fin (N + 1)) (hpq : p + q = 1) :
    (∑ n : Fin (N + 1),
      genFun lam p q v (n : ℕ) N * (lam * p) ^ (N - (n : ℕ)) *
        coeff lam p q (n : ℕ) (j : ℕ) N) =
      lam ^ N * (lam * p) ^ (j : ℕ) * v ^ (j : ℕ) := by
  have hj_le : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.isLt
  have hcongr :
      (∑ n : Fin (N + 1),
        genFun lam p q v (n : ℕ) N * (lam * p) ^ (N - (n : ℕ)) *
          coeff lam p q (n : ℕ) (j : ℕ) N) =
      ∑ n ∈ range (N + 1),
        (lam * p * (1 + lam * q * v)) ^ (N - n) * (1 - lam * p * v) ^ n *
          coeff lam p q n (j : ℕ) N := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [genFun_def, mul_pow (lam * p) (1 + lam * q * v)]; ring
  rw [hcongr, sum_pow_mul_coeff lam p q (lam * p * (1 + lam * q * v)) (1 - lam * p * v) hj_le]
  have hq : q = 1 - p := by linear_combination hpq
  have h1 : lam * p * (1 + lam * q * v) + lam * q * (1 - lam * p * v) = lam := by
    subst hq; ring
  have h2 : lam * p * (1 + lam * q * v) - lam * p * (1 - lam * p * v) =
      lam * (lam * p) * v := by
    subst hq; ring
  rw [h1, h2, mul_pow, mul_pow]
  have hpow : lam ^ (N - (j : ℕ)) * lam ^ (j : ℕ) = lam ^ N := by
    rw [← pow_add, Nat.sub_add_cancel hj_le]
  calc
    lam ^ (N - (j : ℕ)) * (lam ^ (j : ℕ) * (lam * p) ^ (j : ℕ) * v ^ (j : ℕ))
      = (lam ^ (N - (j : ℕ)) * lam ^ (j : ℕ)) * (lam * p) ^ (j : ℕ) * v ^ (j : ℕ) := by ring
    _ = lam ^ N * (lam * p) ^ (j : ℕ) * v ^ (j : ℕ) := by rw [hpow]

/-- Bivariate generating-function identity for the weight-diagonal Krawtchouk product: whenever
$p + q = 1$,
$\sum_{i, j, n = 0}^N v^i k_i(n, N) (\lambda p)^{N - n} k_n(j, N) w^j \binom{N}{j} =
\lambda^N (1 + \lambda p v w)^N$. -/
theorem bivariate_genFun_probDiag (lam : R) {p q : R} (v w : R) (N : ℕ) (hpq : p + q = 1) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ∑ n : Fin (N + 1),
      v ^ (i : ℕ) * coeff lam p q (i : ℕ) (n : ℕ) N * (lam * p) ^ (N - (n : ℕ)) *
        coeff lam p q (n : ℕ) (j : ℕ) N * w ^ (j : ℕ) * (N.choose (j : ℕ) : R)) =
      lam ^ N * (1 + lam * p * v * w) ^ N := by
  rw [sum_comm]
  have hstep : ∀ j : Fin (N + 1),
      (∑ i : Fin (N + 1), ∑ n : Fin (N + 1),
        v ^ (i : ℕ) * coeff lam p q (i : ℕ) (n : ℕ) N * (lam * p) ^ (N - (n : ℕ)) *
          coeff lam p q (n : ℕ) (j : ℕ) N * w ^ (j : ℕ) * (N.choose (j : ℕ) : R)) =
      lam ^ N * ((lam * p * v * w) ^ (j : ℕ) * (N.choose (j : ℕ) : R)) := by
    intro j
    rw [sum_comm]
    have hinner : ∀ n : Fin (N + 1),
        (∑ i : Fin (N + 1),
          v ^ (i : ℕ) * coeff lam p q (i : ℕ) (n : ℕ) N * (lam * p) ^ (N - (n : ℕ)) *
            coeff lam p q (n : ℕ) (j : ℕ) N * w ^ (j : ℕ) * (N.choose (j : ℕ) : R)) =
        (genFun lam p q v (n : ℕ) N * (lam * p) ^ (N - (n : ℕ)) *
          coeff lam p q (n : ℕ) (j : ℕ) N) * (w ^ (j : ℕ) * (N.choose (j : ℕ) : R)) := by
      intro n
      have hn_le : (n : ℕ) ≤ N := Nat.lt_succ_iff.mp n.isLt
      rw [genFun_eq_sum lam p q v hn_le, ← Fin.sum_univ_eq_sum_range, sum_mul, sum_mul, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_; ring
    simp_rw [hinner]
    rw [← sum_mul, sum_genFun_mul_probDiag_mul_coeff lam v j hpq, mul_pow, mul_pow]; ring
  simp_rw [hstep]
  rw [← mul_sum, add_comm (1 : R) (lam * p * v * w), add_pow, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one]

/-- Weight-diagonal matrix inversion identity over an arbitrary commutative ring: whenever
$p + q = 1$, $\Phi P \Phi = \lambda^N P'$. -/
theorem matrix_mul_probDiag_mul_matrix (lam : R) {p q : R} (N : ℕ) (hpq : p + q = 1) :
    matrix lam p q N * probDiag lam p N * matrix lam p q N =
      lam ^ N • probSwapDiag lam p N := by
  have hpqP : C p + C q = (1 : Polynomial R) := by rw [← map_add, hpq, map_one]
  ext i j
  have hentry :
      (matrix lam p q N * probDiag lam p N * matrix lam p q N) i j =
        if i = j then lam ^ N * (lam * p) ^ (j : ℕ) else 0 := by
    have hgen := sum_genFun_mul_probDiag_mul_coeff (C lam) (X : Polynomial R) j hpqP
    refine eq_of_sum_X_pow_mul_C_eq
      (fun a : Fin (N + 1) ↦ (matrix lam p q N * probDiag lam p N * matrix lam p q N) a j)
      (fun a : Fin (N + 1) ↦ if a = j then lam ^ N * (lam * p) ^ (j : ℕ) else 0) ?_ i
    have hlhs :
        (∑ a : Fin (N + 1), (X : Polynomial R) ^ (a : ℕ) *
          C ((matrix lam p q N * probDiag lam p N * matrix lam p q N) a j)) =
        ∑ n : Fin (N + 1),
          genFun (C lam) (C p) (C q) (X : Polynomial R) (n : ℕ) N *
            (C lam * C p) ^ (N - (n : ℕ)) *
            coeff (C lam) (C p) (C q) (n : ℕ) (j : ℕ) N := by
      have hterm : ∀ a : Fin (N + 1),
          (X : Polynomial R) ^ (a : ℕ) *
            C ((matrix lam p q N * probDiag lam p N * matrix lam p q N) a j) =
          ∑ n : Fin (N + 1),
            ((X : Polynomial R) ^ (a : ℕ) * coeff (C lam) (C p) (C q) (a : ℕ) (n : ℕ) N) *
              ((C lam * C p) ^ (N - (n : ℕ)) *
                coeff (C lam) (C p) (C q) (n : ℕ) (j : ℕ) N) := by
        intro a
        rw [Matrix.mul_apply, map_sum, mul_sum]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [probDiag_def, Matrix.mul_diagonal, matrix_apply, matrix_apply]
        simp only [map_mul, map_pow, map_coeff]; ring
      simp_rw [hterm]
      rw [sum_comm]
      refine sum_congr rfl fun n _ ↦ ?_
      have hn_le : (n : ℕ) ≤ N := Nat.lt_succ_iff.mp n.isLt
      rw [← sum_mul, genFun_eq_sum (C lam) (C p) (C q) X hn_le, ← Fin.sum_univ_eq_sum_range]
      ring
    rw [hlhs, hgen]
    symm
    rw [sum_eq_single j]
    · simp only [↓reduceIte, map_mul, map_pow]; ring
    · intro a _ haj; simp [haj]
    · intro hj; exact absurd (mem_univ j) hj
  rw [hentry, Matrix.smul_apply, probSwapDiag_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

end WeightDiagonalInversion

section WeightDiagonalFieldInverse

variable {K : Type*} [Field K]

/-- Formal inverse of the reversed diagonal weight matrix $P'$:
$P'^{-1} = \mathrm{diag}\bigl(((\lambda p)^j)^{-1}\bigr)$. -/
def probSwapDiagInv (lam p : K) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  Matrix.diagonal fun j : Fin (N + 1) ↦ ((lam * p) ^ (j : ℕ))⁻¹

theorem probSwapDiagInv_def (lam p : K) (N : ℕ) :
    probSwapDiagInv lam p N =
      Matrix.diagonal fun j : Fin (N + 1) ↦ ((lam * p) ^ (j : ℕ))⁻¹ :=
  rfl

@[simp, grind =]
theorem probSwapDiagInv_apply (lam p : K) (N : ℕ) (i j : Fin (N + 1)) :
    probSwapDiagInv lam p N i j = if i = j then ((lam * p) ^ (i : ℕ))⁻¹ else 0 :=
  rfl

/-- Explicit weight-diagonal inverse of the Krawtchouk matrix over a field:
$\Phi^{-1} = \lambda^{-N} P \Phi P'^{-1}$. -/
def invMatrix (lam p q : K) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  (lam ^ N)⁻¹ • (probDiag lam p N * matrix lam p q N * probSwapDiagInv lam p N)

theorem invMatrix_def (lam p q : K) (N : ℕ) :
    invMatrix lam p q N =
      (lam ^ N)⁻¹ • (probDiag lam p N * matrix lam p q N * probSwapDiagInv lam p N) :=
  rfl

/-- Entrywise formula for `Krawtchouk.invMatrix`:
$(\Phi^{-1})_{j n} = \lambda^{-N} (\lambda p)^{N - j} k_j(n, N) ((\lambda p)^n)^{-1}$. -/
@[simp, grind =]
theorem invMatrix_apply (lam p q : K) (N : ℕ) (j n : Fin (N + 1)) :
    invMatrix lam p q N j n =
      (lam ^ N)⁻¹ *
        ((lam * p) ^ (N - (j : ℕ)) * coeff lam p q (j : ℕ) (n : ℕ) N *
          ((lam * p) ^ (n : ℕ))⁻¹) := by
  rw [invMatrix_def, Matrix.smul_apply, probSwapDiagInv_def, Matrix.mul_diagonal, probDiag_def,
    Matrix.diagonal_mul, matrix_apply, smul_eq_mul]

private theorem probSwapDiag_mul_probSwapDiagInv {lam p : K} (N : ℕ)
    (hlam : lam ≠ 0) (hp : p ≠ 0) :
    probSwapDiag lam p N * probSwapDiagInv lam p N = 1 := by
  rw [probSwapDiag_def, probSwapDiagInv_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (pow_ne_zero (i : ℕ) (mul_ne_zero hlam hp))
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Right-inverse identity for `Krawtchouk.invMatrix` over an arbitrary field (without requiring
$\mathrm{char}(K) = 0$ or $q \ne 0$): whenever $p + q = 1$, $\lambda \ne 0$, and $p \ne 0$,
$\Phi \Phi^{-1} = I_{N+1}$. -/
theorem matrix_mul_invMatrix {lam p q : K} (N : ℕ)
    (hpq : p + q = 1) (hlam : lam ≠ 0) (hp : p ≠ 0) :
    matrix lam p q N * invMatrix lam p q N = 1 := by
  rw [invMatrix_def, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    matrix_mul_probDiag_mul_matrix lam N hpq, Matrix.smul_mul,
    probSwapDiag_mul_probSwapDiagInv N hlam hp, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero N hlam), one_smul]

/-- Left-inverse identity for `Krawtchouk.invMatrix` over an arbitrary field (without requiring
$\mathrm{char}(K) = 0$ or $q \ne 0$): whenever $p + q = 1$, $\lambda \ne 0$, and $p \ne 0$,
$\Phi^{-1} \Phi = I_{N+1}$. -/
theorem invMatrix_mul_matrix {lam p q : K} (N : ℕ)
    (hpq : p + q = 1) (hlam : lam ≠ 0) (hp : p ≠ 0) :
    invMatrix lam p q N * matrix lam p q N = 1 :=
  mul_eq_one_comm.mp (matrix_mul_invMatrix N hpq hlam hp)

/-- Inversion of the standard Krawtchouk transform via `Krawtchouk.invMatrix`: whenever
$p + q = 1$, $\lambda \ne 0$, and $p \ne 0$, $\mathcal{K}(f) \Phi^{-1} = f$. -/
theorem vecMul_transform_invMatrix {lam p q : K} (N : ℕ) (f : Fin (N + 1) → K)
    (hpq : p + q = 1) (hlam : lam ≠ 0) (hp : p ≠ 0) :
    transform lam p q N f ᵥ* invMatrix lam p q N = f := by
  rw [transform_eq_vecMul, Matrix.vecMul_vecMul, matrix_mul_invMatrix N hpq hlam hp,
    Matrix.vecMul_one]

/-- Inversion of the dual Krawtchouk transform via `Krawtchouk.invMatrix`: whenever
$p + q = 1$, $\lambda \ne 0$, and $p \ne 0$, $\Phi^{-1} \mathcal{K}^*(f) = f$. -/
theorem invMatrix_mulVec_dualTransform {lam p q : K} (N : ℕ) (f : Fin (N + 1) → K)
    (hpq : p + q = 1) (hlam : lam ≠ 0) (hp : p ≠ 0) :
    invMatrix lam p q N *ᵥ dualTransform lam p q N f = f := by
  rw [dualTransform_eq_mulVec, Matrix.mulVec_mulVec, invMatrix_mul_matrix N hpq hlam hp,
    Matrix.one_mulVec]

/-- Agreement of the orthogonality inverse $B \Phi^T \Gamma^{-1}$ and the weight-diagonal inverse
$\lambda^{-N} P \Phi P'^{-1}$ over a characteristic-zero field when $p + q = 1$ and
$\lambda, p, q \ne 0$. -/
theorem orthogInv_eq_invMatrix [CharZero K] {lam p q : K} (N : ℕ)
    (hpq : p + q = 1) (hlam : lam ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    orthogInv lam p q N = invMatrix lam p q N := by
  calc
    orthogInv lam p q N = orthogInv lam p q N * 1 := (Matrix.mul_one _).symm
    _ = orthogInv lam p q N * (matrix lam p q N * invMatrix lam p q N) := by
      rw [matrix_mul_invMatrix N hpq hlam hp]
    _ = (orthogInv lam p q N * matrix lam p q N) * invMatrix lam p q N :=
      (Matrix.mul_assoc _ _ _).symm
    _ = invMatrix lam p q N := by rw [orthogInv_mul_matrix N hpq hlam hp hq, Matrix.one_mul]

end WeightDiagonalFieldInverse

/-! ### Explicit `[Nontrivial]` Positive and Boundary-Sharpness Witnesses -/

section ConcreteWitnesses

/-- Positive rational witness on `[Nontrivial]` field `ℚ` ($N = 2, \lambda = 2, p = 1/4,
q = 3/4$): verifies $\Phi B \Phi^T = \Gamma$ with $\Gamma_{11} = 3/2 \ne 0$,
$\Phi P \Phi = 4 P'$, and $\Phi \Phi^{-1} = I_3$. -/
theorem exists_rational_ortho_and_inv_witness :
    matrix (2 : ℚ) (1 / 4) (3 / 4) 2 * binomialDiag (1 / 4) (3 / 4) 2 *
        (matrix (2 : ℚ) (1 / 4) (3 / 4) 2)ᵀ = normDiag (2 : ℚ) (1 / 4) (3 / 4) 2 ∧
      normDiag (2 : ℚ) (1 / 4) (3 / 4) 2 1 1 = 3 / 2 ∧
      normDiag (2 : ℚ) (1 / 4) (3 / 4) 2 1 1 ≠ 0 ∧
      matrix (2 : ℚ) (1 / 4) (3 / 4) 2 * probDiag (2 : ℚ) (1 / 4) 2 *
        matrix (2 : ℚ) (1 / 4) (3 / 4) 2 = (4 : ℚ) • probSwapDiag (2 : ℚ) (1 / 4) 2 ∧
      matrix (2 : ℚ) (1 / 4) (3 / 4) 2 * invMatrix (2 : ℚ) (1 / 4) (3 / 4) 2 = 1 := by
  have hpq : (1 / 4 : ℚ) + 3 / 4 = 1 := by norm_num
  have hnorm : normDiag (2 : ℚ) (1 / 4) (3 / 4) 2 1 1 = 3 / 2 := by
    norm_num [normDiag_apply, bernoulliVar_eq]
  refine ⟨matrix_mul_binomialDiag_mul_transpose (2 : ℚ) 2 hpq, hnorm,
    by rw [hnorm]; norm_num, ?_, matrix_mul_invMatrix 2 hpq (by norm_num) (by norm_num)⟩
  simpa only [show (2 : ℚ) ^ 2 = 4 by norm_num] using
    matrix_mul_probDiag_mul_matrix (2 : ℚ) 2 hpq

/-- Boundary sharpness witness at $q = 0$ ($N = 1, \lambda = 2, p = 1, q = 0$ over `ℚ`):
the squared norm $\Gamma_{11}$ vanishes so $\Phi (B \Phi^T \Gamma^{-1}) \ne I_2$, yet the
weight-diagonal inverse still satisfies $\Phi \Phi^{-1} = I_2$. -/
theorem exists_zero_q_inversion_sharpness_witness :
    normDiag (2 : ℚ) 1 0 1 1 1 = 0 ∧
      matrix (2 : ℚ) 1 0 1 * orthogInv (2 : ℚ) 1 0 1 ≠ 1 ∧
      matrix (2 : ℚ) 1 0 1 * invMatrix (2 : ℚ) 1 0 1 = 1 := by
  have hpq : (1 : ℚ) + 0 = 1 := by norm_num
  have hnorm : normDiag (2 : ℚ) 1 0 1 1 1 = 0 := by
    norm_num [normDiag_apply, bernoulliVar_eq]
  refine ⟨hnorm, ?_, matrix_mul_invMatrix 1 hpq (by norm_num) (by norm_num)⟩
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  rw [orthogInv_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    matrix_mul_binomialDiag_mul_transpose (2 : ℚ) 1 hpq, normDiagInv_def, Matrix.mul_diagonal,
    hnorm, zero_mul, Matrix.one_apply_eq] at h11
  norm_num at h11

/-- Boundary sharpness witness at $p = 0$ ($N = 1, \lambda = 2, p = 0, q = 1$ over `ℚ`):
when $p = 0$, the weight-diagonal formal inverse fails to invert $\Phi$
($\Phi \Phi^{-1} \ne I_2$). -/
theorem exists_zero_p_inversion_sharpness_witness :
    matrix (2 : ℚ) 0 1 1 * invMatrix (2 : ℚ) 0 1 1 ≠ 1 := by
  have hpq : (0 : ℚ) + 1 = 1 := by norm_num
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  rw [invMatrix_def, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    matrix_mul_probDiag_mul_matrix (2 : ℚ) 1 hpq, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℚ) ^ 1 ≠ 0), one_smul, probSwapDiagInv_def,
    Matrix.mul_diagonal, probSwapDiag_apply] at h11
  norm_num at h11

end ConcreteWitnesses

end Krawtchouk
