module

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Metric-Orthogonal Lanczos Decompositions (`K`-Self-Adjoint and `K`-Positive Definite)

Domain-agnostic numerical linear algebra for $K$-orthogonal Lanczos reductions of
$K$-self-adjoint and $K$-positive definite matrices $A \in \mathbb{R}^{n \times n}$ with respect to
a symmetric positive definite metric matrix $K \in \mathbb{R}^{n \times n}$:

1. **Metric self-adjointness and metric positive definiteness (`Matrix.IsMetricSelfAdjoint`,
   `Matrix.IsMetricPosDef`)**: definitions $K A = A^{\mathsf{T}} K$ and
   $\langle x, A x \rangle_K > 0$ ($x \ne 0$), bilinear symmetry and polynomial closure under
   `Polynomial.aeval`, and preconditioned symmetric-product realizations
   (`Matrix.isMetricSelfAdjoint_mul_of_isSymm`, `Matrix.isMetricPosDef_mul_of_posDef`).
2. **Square and rectangular metric Lanczos decompositions (`Matrix.IsMetricLanczosDecomp`,
   `Matrix.IsRectMetricLanczosDecomp`)**: $K$-orthonormal Lanczos bases $Q$, symmetric tridiagonal
   compressions $T$, $K$-orthogonal residual vectors $f$, rectangular $(m + 1) \times m$
   reductions with forward bridge `Matrix.IsRectMetricLanczosDecomp.isMetricLanczosDecomp`,
   Galerkin projection `Qᵀ * K * A * Q = T`, symmetry (`isSymm_tridiag`), positive definiteness
   (`posDef_tridiag`), and positivity of Ritz values (`ritzValues_pos`, `ritzValues₀_pos`).
3. **Ritz vectors, happy breakdown, full eigendecomposition, and constructive existence
   (`Matrix.ritzVectors`)**: $K$-orthonormality of Ritz vectors (`isQOrthonormal_ritzVectors`),
   invariant-subspace eigenrelation (`mul_ritzVectors_of_residual_eq_zero`), automatic vanishing of
   the residual at full dimension $m = |n|$ (`residual_eq_zero_of_card_eq`), complete
   $K$-orthonormal eigendecomposition and inverse metric factorization $K^{-1} = Z Z^{\mathsf{T}}$
   (`full_eigendecomp_of_card_eq`, `full_eigendecomp_fin`), and unconditional existence via
   $K^{1/2}$-similarity (`Matrix.PosDef.exists_isMetricLanczosDecomp`).

## Main declarations

- `Matrix.IsMetricSelfAdjoint`, `Matrix.isMetricSelfAdjoint_def`, `Matrix.isMetricSelfAdjoint_iff`,
  `Matrix.IsMetricPosDef`, `Matrix.isMetricPosDef_def`, `Matrix.isMetricPosDef_iff`,
  `Matrix.isMetricSelfAdjoint_mul_of_isSymm`, `Matrix.isMetricPosDef_mul_of_posDef`.
- `Matrix.IsMetricLanczosDecomp`, `Matrix.isMetricLanczosDecomp_def`,
  `Matrix.isMetricLanczosDecomp_iff`, `Matrix.IsRectMetricLanczosDecomp`,
  `Matrix.isRectMetricLanczosDecomp_def`, `Matrix.isRectMetricLanczosDecomp_iff`,
  `Matrix.IsRectMetricLanczosDecomp.isMetricLanczosDecomp`.
- `Matrix.IsMetricLanczosDecomp.galerkin_eq`, `Matrix.IsMetricLanczosDecomp.isSymm_tridiag`,
  `Matrix.IsMetricLanczosDecomp.posDef_tridiag`, `Matrix.IsMetricLanczosDecomp.ritzValues_pos`,
  `Matrix.IsMetricLanczosDecomp.ritzValues₀_pos`.
- `Matrix.ritzVectors`, `Matrix.ritzVectors_def`,
  `Matrix.IsMetricLanczosDecomp.isQOrthonormal_ritzVectors`,
  `Matrix.IsMetricLanczosDecomp.mul_ritzVectors_of_residual_eq_zero`,
  `Matrix.IsMetricLanczosDecomp.residual_eq_zero_of_card_eq`,
  `Matrix.IsMetricLanczosDecomp.full_eigendecomp_of_card_eq`,
  `Matrix.IsMetricLanczosDecomp.full_eigendecomp_fin`,
  `Matrix.PosDef.exists_isMetricLanczosDecomp`.

## References

* Dong Min Roh, Chao Yang, Jonathan Engel, Matthew L. Dai, *Lanczos Method for QRPA Strength
  Functions in Atomic Nuclei*, arXiv:2607.01114 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

namespace Matrix

open scoped Matrix MatrixOrder ComplexOrder

/-! ### 1. Metric Self-Adjointness and Metric Positive Definiteness -/

section MetricPredicates

variable {n : Type*} [Fintype n]

/-- A matrix `A` is *`K`-self-adjoint* (metric self-adjoint with respect to `K`) if
`K * A = Aᵀ * K`. -/
def IsMetricSelfAdjoint (K A : Matrix n n ℝ) : Prop := K * A = Aᵀ * K

/-- Definitional expansion of `Matrix.IsMetricSelfAdjoint`. -/
theorem isMetricSelfAdjoint_def (K A : Matrix n n ℝ) :
    IsMetricSelfAdjoint K A ↔ K * A = Aᵀ * K := by rfl

/-- Simplification characterization of `Matrix.IsMetricSelfAdjoint`. -/
@[simp, grind =]
theorem isMetricSelfAdjoint_iff {K A : Matrix n n ℝ} :
    IsMetricSelfAdjoint K A ↔ K * A = Aᵀ * K := by rfl

/-- A matrix `A` is *`K`-positive definite* (metric positive definite with respect to `K`) if
`0 < qInner K x (A *ᵥ x)` for every nonzero `x : n → ℝ`. -/
def IsMetricPosDef (K A : Matrix n n ℝ) : Prop :=
  ∀ x : n → ℝ, x ≠ 0 → 0 < qInner K x (A *ᵥ x)

/-- Definitional expansion of `Matrix.IsMetricPosDef`. -/
theorem isMetricPosDef_def (K A : Matrix n n ℝ) :
    IsMetricPosDef K A ↔ ∀ x : n → ℝ, x ≠ 0 → 0 < qInner K x (A *ᵥ x) := by rfl

/-- Simplification characterization of `Matrix.IsMetricPosDef`. -/
@[simp, grind =]
theorem isMetricPosDef_iff {K A : Matrix n n ℝ} :
    IsMetricPosDef K A ↔ ∀ x : n → ℝ, x ≠ 0 → 0 < qInner K x (A *ᵥ x) := by rfl

/-- The zero matrix is `K`-self-adjoint for any `K`. -/
theorem isMetricSelfAdjoint_zero_right (K : Matrix n n ℝ) : IsMetricSelfAdjoint K 0 := by
  rw [isMetricSelfAdjoint_iff, Matrix.mul_zero, transpose_zero, Matrix.zero_mul]

/-- Every matrix is `0`-self-adjoint. -/
theorem isMetricSelfAdjoint_zero_left (A : Matrix n n ℝ) : IsMetricSelfAdjoint 0 A := by
  rw [isMetricSelfAdjoint_iff, Matrix.zero_mul, Matrix.mul_zero]

/-- The identity matrix is `K`-self-adjoint for any `K`. -/
theorem isMetricSelfAdjoint_one_right [DecidableEq n] (K : Matrix n n ℝ) :
    IsMetricSelfAdjoint K 1 := by
  rw [isMetricSelfAdjoint_iff, Matrix.mul_one, transpose_one, Matrix.one_mul]

/-- With respect to the identity metric `1`, metric self-adjointness reduces to `A.IsSymm`. -/
theorem isMetricSelfAdjoint_one_left [DecidableEq n] (A : Matrix n n ℝ) :
    IsMetricSelfAdjoint 1 A ↔ A.IsSymm := by
  rw [isMetricSelfAdjoint_iff, Matrix.one_mul, Matrix.mul_one, IsSymm, eq_comm]

/-- Sum of `K`-self-adjoint matrices is `K`-self-adjoint. -/
theorem IsMetricSelfAdjoint.add {K A B : Matrix n n ℝ}
    (hA : IsMetricSelfAdjoint K A) (hB : IsMetricSelfAdjoint K B) :
    IsMetricSelfAdjoint K (A + B) := by
  rw [isMetricSelfAdjoint_iff, Matrix.mul_add, transpose_add, Matrix.add_mul,
    isMetricSelfAdjoint_iff.mp hA, isMetricSelfAdjoint_iff.mp hB]

/-- Scalar multiple of a `K`-self-adjoint matrix is `K`-self-adjoint. -/
theorem IsMetricSelfAdjoint.smul {K A : Matrix n n ℝ} (c : ℝ)
    (hA : IsMetricSelfAdjoint K A) : IsMetricSelfAdjoint K (c • A) := by
  rw [isMetricSelfAdjoint_iff, Matrix.mul_smul, transpose_smul, Matrix.smul_mul,
    isMetricSelfAdjoint_iff.mp hA]

/-- Every power `A ^ k` of a `K`-self-adjoint matrix is `K`-self-adjoint. -/
theorem IsMetricSelfAdjoint.pow [DecidableEq n] {K A : Matrix n n ℝ}
    (hA : IsMetricSelfAdjoint K A) (k : ℕ) : IsMetricSelfAdjoint K (A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [isMetricSelfAdjoint_iff]
    calc K * A ^ (k + 1)
        = K * (A * A ^ k) := by rw [pow_succ']
      _ = (K * A) * A ^ k := (Matrix.mul_assoc _ _ _).symm
      _ = (Aᵀ * K) * A ^ k := by rw [isMetricSelfAdjoint_iff.mp hA]
      _ = Aᵀ * (K * A ^ k) := Matrix.mul_assoc _ _ _
      _ = Aᵀ * ((A ^ k)ᵀ * K) := by rw [isMetricSelfAdjoint_iff.mp ih]
      _ = (Aᵀ * (A ^ k)ᵀ) * K := (Matrix.mul_assoc _ _ _).symm
      _ = (A ^ k * A)ᵀ * K := by rw [transpose_mul]
      _ = (A ^ (k + 1))ᵀ * K := by rw [← pow_succ]

/-- Every polynomial `Polynomial.aeval A p` in a `K`-self-adjoint matrix is `K`-self-adjoint. -/
theorem IsMetricSelfAdjoint.aeval [DecidableEq n] {K A : Matrix n n ℝ}
    (hA : IsMetricSelfAdjoint K A) (p : ℝ[X]) :
    IsMetricSelfAdjoint K (Polynomial.aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hA.pow k).smul c

/-- Adjointness of `A` in the `K`-inner product:
`qInner K x (A *ᵥ y) = qInner K (A *ᵥ x) y`. -/
theorem IsMetricSelfAdjoint.qInner_mulVec_right {K A : Matrix n n ℝ}
    (hA : IsMetricSelfAdjoint K A) (x y : n → ℝ) :
    qInner K x (A *ᵥ y) = qInner K (A *ᵥ x) y := by
  rw [qInner_def, qInner_def, mulVec_mulVec, isMetricSelfAdjoint_iff.mp hA,
    ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]

/-- Symmetry of the bilinear form `(x, y) ↦ qInner K x (A *ᵥ y)` when `K.IsSymm` and
`IsMetricSelfAdjoint K A`. -/
theorem IsMetricSelfAdjoint.qInner_mulVec_comm {K A : Matrix n n ℝ}
    (hK : K.IsSymm) (hA : IsMetricSelfAdjoint K A) (x y : n → ℝ) :
    qInner K x (A *ᵥ y) = qInner K y (A *ᵥ x) := by
  rw [hA.qInner_mulVec_right, qInner_symm hK]

/-- Nonnegativity of `qInner K x (A *ᵥ x)` for all `x` when `IsMetricPosDef K A`. -/
theorem IsMetricPosDef.qInner_mulVec_nonneg {K A : Matrix n n ℝ}
    (hA : IsMetricPosDef K A) (x : n → ℝ) : 0 ≤ qInner K x (A *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (isMetricPosDef_iff.mp hA x hx).le

/-- With respect to `1`, a symmetric matrix `A` is `1`-positive definite iff `A.PosDef`. -/
theorem isMetricPosDef_one_left [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    IsMetricPosDef 1 A ↔ A.PosDef := by
  rw [isMetricPosDef_iff]
  refine ⟨fun h ↦ PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hA) fun x hx ↦ ?_,
    fun h x hx ↦ ?_⟩
  · simpa only [star_trivial, qInner_one] using h x hx
  · simpa only [qInner_one, star_trivial] using h.dotProduct_mulVec_pos hx

/-- If `M` and `K` are symmetric, then `M * K` is `K`-self-adjoint and `K * M` is
`M`-self-adjoint (even when `M * K ≠ K * M`). -/
theorem isMetricSelfAdjoint_mul_of_isSymm {M K : Matrix n n ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) :
    IsMetricSelfAdjoint K (M * K) ∧ IsMetricSelfAdjoint M (K * M) := by
  refine ⟨?_, ?_⟩ <;>
    rw [isMetricSelfAdjoint_iff, transpose_mul, hM.eq, hK.eq, Matrix.mul_assoc]

/-- If `M` and `K` are positive definite, then `M * K` is `K`-positive definite and `K * M` is
`M`-positive definite. -/
theorem isMetricPosDef_mul_of_posDef {M K : Matrix n n ℝ}
    (hM : M.PosDef) (hK : K.PosDef) :
    IsMetricPosDef K (M * K) ∧ IsMetricPosDef M (K * M) := by
  have hhalf : ∀ {P Q : Matrix n n ℝ}, P.PosDef → Q.PosDef → IsMetricPosDef Q (P * Q) := by
    intro P Q hP hQ
    rw [isMetricPosDef_iff]
    intro x hx
    have hQx : Q *ᵥ x ≠ 0 := fun h0 ↦ hx (hQ.mulVec_injective (by simpa using h0))
    have hQsymm : Q.IsSymm := isHermitian_iff_isSymm.mp hQ.isHermitian
    rw [qInner_def, dotProduct_mulVec, ← mulVec_transpose, hQsymm.eq, ← mulVec_mulVec]
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos hQx
  exact ⟨hhalf hM hK, hhalf hK hM⟩

end MetricPredicates

/-! ### 2. Square and Rectangular Metric Lanczos Decompositions -/

section MetricLanczosDefs

/-- A square `m`-step *`K`-metric Lanczos decomposition* of `A` with respect to `K`:
`Q` has `K`-orthonormal columns (`Qᵀ * K * Q = 1`), `T` is tridiagonal, the residual `f` is
`K`-orthogonal to every column of `Q`, and
`A * Q = Q * T + f * e_{m-1}ᵀ` (when `0 < m`). -/
def IsMetricLanczosDecomp {n : Type*} [Fintype n] (K A : Matrix n n ℝ) {m : ℕ}
    (Q : Matrix n (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (f : n → ℝ) : Prop :=
  IsQOrthonormal K Q ∧ T.IsTridiagonal ∧
    (∀ j : Fin m, qInner K (fun i ↦ Q i j) f = 0) ∧
    A * Q = Q * T +
      (if hm : 0 < m then
        Matrix.vecMulVec f (Pi.single ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ 1)
      else 0)

/-- Definitional expansion of `Matrix.IsMetricLanczosDecomp`. -/
theorem isMetricLanczosDecomp_def {n : Type*} [Fintype n] (K A : Matrix n n ℝ) {m : ℕ}
    (Q : Matrix n (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (f : n → ℝ) :
    IsMetricLanczosDecomp K A Q T f ↔
      IsQOrthonormal K Q ∧ T.IsTridiagonal ∧
        (∀ j : Fin m, qInner K (fun i ↦ Q i j) f = 0) ∧
        A * Q = Q * T +
          (if hm : 0 < m then
            Matrix.vecMulVec f (Pi.single ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ 1)
          else 0) := by rfl

/-- Simplification characterization of `Matrix.IsMetricLanczosDecomp`. -/
@[simp, grind =]
theorem isMetricLanczosDecomp_iff {n : Type*} [Fintype n] {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ} :
    IsMetricLanczosDecomp K A Q T f ↔
      IsQOrthonormal K Q ∧ T.IsTridiagonal ∧
        (∀ j : Fin m, qInner K (fun i ↦ Q i j) f = 0) ∧
        A * Q = Q * T +
          (if hm : 0 < m then
            Matrix.vecMulVec f (Pi.single ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ 1)
          else 0) := by rfl

/-- A rectangular `(m + 1) × m` *`K`-metric Lanczos decomposition* of `A`:
`Q : Matrix n (Fin (m + 1)) ℝ` has `K`-orthonormal columns, `T : Matrix (Fin (m + 1)) (Fin m) ℝ`
is rectangular tridiagonal, and `A * Q.firstCols = Q * T`. -/
def IsRectMetricLanczosDecomp {n : Type*} [Fintype n] (K A : Matrix n n ℝ) {m : ℕ}
    (Q : Matrix n (Fin (m + 1)) ℝ) (T : Matrix (Fin (m + 1)) (Fin m) ℝ) : Prop :=
  IsQOrthonormal K Q ∧ T.IsRectTridiagonal ∧ A * Q.firstCols = Q * T

/-- Definitional expansion of `Matrix.IsRectMetricLanczosDecomp`. -/
theorem isRectMetricLanczosDecomp_def {n : Type*} [Fintype n] (K A : Matrix n n ℝ) {m : ℕ}
    (Q : Matrix n (Fin (m + 1)) ℝ) (T : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    IsRectMetricLanczosDecomp K A Q T ↔
      IsQOrthonormal K Q ∧ T.IsRectTridiagonal ∧ A * Q.firstCols = Q * T := by rfl

/-- Simplification characterization of `Matrix.IsRectMetricLanczosDecomp`. -/
@[simp, grind =]
theorem isRectMetricLanczosDecomp_iff {n : Type*} [Fintype n] {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin (m + 1)) ℝ} {T : Matrix (Fin (m + 1)) (Fin m) ℝ} :
    IsRectMetricLanczosDecomp K A Q T ↔
      IsQOrthonormal K Q ∧ T.IsRectTridiagonal ∧ A * Q.firstCols = Q * T := by rfl

/-- Ritz vectors `Q * Y` formed from `K`-orthonormal basis columns `Q` and reduced modal
coefficients `Y`. -/
def ritzVectors {n : Type*} {m : ℕ} (Q : Matrix n (Fin m) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) :
    Matrix n (Fin m) ℝ := Q * Y

/-- Definitional expansion of `Matrix.ritzVectors`. -/
theorem ritzVectors_def {n : Type*} {m : ℕ} (Q : Matrix n (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin m) ℝ) : ritzVectors Q Y = Q * Y := by rfl

@[simp, grind =]
theorem ritzVectors_one {n : Type*} {m : ℕ} (Q : Matrix n (Fin m) ℝ) :
    ritzVectors Q 1 = Q := by
  rw [ritzVectors_def, Matrix.mul_one]

end MetricLanczosDefs

/-! ### 3. Galerkin Projection, Tridiagonal Symmetry/Definiteness, and Bridges -/

section MetricLanczosAlgebra

variable {n : Type*} [Fintype n]

private lemma isQOrthonormal_firstCols {K : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin (m + 1)) ℝ} (hQ : IsQOrthonormal K Q) :
    IsQOrthonormal K Q.firstCols := by
  rw [isQOrthonormal_def] at hQ ⊢
  ext r s
  simpa [Matrix.mul_apply, firstCols_apply, Matrix.one_apply] using
    congr_fun (congr_fun hQ r.castSucc) s.castSucc

private lemma transpose_mul_mul_vecMulVec_eq_zero {K : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {f : n → ℝ}
    (hf : ∀ j : Fin m, qInner K (fun i ↦ Q i j) f = 0) (w : Fin m → ℝ) :
    Qᵀ * K * Matrix.vecMulVec f w = 0 := by
  ext r c
  have hr : qInner K (fun i ↦ Q i r) f = 0 := hf r
  rw [qInner_def, dotProduct] at hr
  simp only [Matrix.mul_apply, transpose_apply, vecMulVec_apply, Matrix.zero_apply, mulVec,
    dotProduct] at hr ⊢
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∑ i : n, ∑ x : n, Q i r * K i x * (f x * w c) =
      (∑ x : n, Q x r * ∑ i : n, K x i * f i) * w c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hterm, hr, zero_mul]

/-- The `K`-orthonormality component of `Matrix.IsMetricLanczosDecomp`. -/
theorem IsMetricLanczosDecomp.isQOrthonormal {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) : IsQOrthonormal K Q := h.1

/-- The tridiagonality component of `Matrix.IsMetricLanczosDecomp`. -/
theorem IsMetricLanczosDecomp.isTridiagonal {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) : T.IsTridiagonal := h.2.1

/-- The `K`-orthogonality of the residual `f` to every basis column of `Q`. -/
theorem IsMetricLanczosDecomp.qInner_col_residual {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) (j : Fin m) :
    qInner K (fun i ↦ Q i j) f = 0 := h.2.2.1 j

/-- The residual `f` is `K`-orthogonal to every vector `Q *ᵥ v` in `range Q`. -/
theorem IsMetricLanczosDecomp.qInner_mulVec_residual {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) (v : Fin m → ℝ) :
    qInner K (Q *ᵥ v) f = 0 := by
  have hcol : Q *ᵥ v = ∑ j : Fin m, v j • (fun i ↦ Q i j) := by
    ext i; simp [mulVec, dotProduct, mul_comm]
  rw [hcol]
  simp only [qInner_def, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  exact Finset.sum_eq_zero fun j _ ↦ by
    have hj := h.qInner_col_residual j
    rw [qInner_def] at hj
    rw [hj, mul_zero]

/-- The matrix Lanczos recurrence `A * Q = Q * T + ...`. -/
theorem IsMetricLanczosDecomp.mul_eq {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) :
    A * Q = Q * T +
      (if hm : 0 < m then
        Matrix.vecMulVec f (Pi.single ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ 1)
      else 0) := h.2.2.2

/-- When `0 < m`, `A * Q = Q * T + Matrix.vecMulVec f (Pi.single ⟨m - 1, _⟩ 1)`. -/
theorem IsMetricLanczosDecomp.mul_eq_of_pos {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) (hm : 0 < m) :
    A * Q = Q * T +
      Matrix.vecMulVec f (Pi.single ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ 1) := by
  rw [h.mul_eq, dite_eq_left_of_eq_true (eq_true hm)]

/-- Happy-breakdown invariant relation: if `f = 0`, then `A * Q = Q * T`. -/
theorem IsMetricLanczosDecomp.mul_eq_of_residual_eq_zero {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) (hf : f = 0) :
    A * Q = Q * T := by
  rw [h.mul_eq, hf]
  split_ifs <;> simp

/-- **Forward bridge (`IsRectMetricLanczosDecomp` to `IsMetricLanczosDecomp`)**: splitting off
the `(m + 1)`-th `K`-orthonormal column of `Q` and the bottom subdiagonal entry of `T` yields a
square `m`-step `Matrix.IsMetricLanczosDecomp`. -/
theorem IsRectMetricLanczosDecomp.isMetricLanczosDecomp {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin (m + 1)) ℝ} {T : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (h : IsRectMetricLanczosDecomp K A Q T) :
    IsMetricLanczosDecomp K A Q.firstCols T.topSquare
      ((if hm : 0 < m then T (Fin.last m) ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ else 0) •
        fun i ↦ Q i (Fin.last m)) := by
  rcases isRectMetricLanczosDecomp_iff.mp h with ⟨hQ, hT, hAQ⟩
  refine isMetricLanczosDecomp_iff.mpr
    ⟨isQOrthonormal_firstCols hQ, hT.isTridiagonal_topSquare, fun j ↦ ?_, ?_⟩
  · rw [qInner_smul_right, qInner_def]
    have hne : j.castSucc ≠ Fin.last m := Fin.ne_of_lt j.castSucc_lt_last
    have h0 : (fun i ↦ Q.firstCols i j) ⬝ᵥ (K *ᵥ fun i ↦ Q i (Fin.last m)) = 0 := by
      have hQQ := congr_fun (congr_fun ((isQOrthonormal_def K Q).mp hQ) j.castSucc) (Fin.last m)
      rw [Matrix.one_apply_ne hne, Matrix.mul_apply] at hQQ
      simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul] at hQQ
      rw [Finset.sum_comm] at hQQ
      simpa only [firstCols_apply, mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hQQ
    rw [h0, mul_zero]
  · rw [hAQ]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    split_ifs with hm
    · rw [Matrix.add_apply, Matrix.mul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      simp only [firstCols_apply, topSquare_apply]
      congr 1
      by_cases hj : j = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
      · subst hj; simp [mul_comm]
      · have hjlt : (j : ℕ) + 1 < (Fin.last m : ℕ) := by
          have hne : (j : ℕ) ≠ m - 1 := fun e ↦ hj (Fin.ext e)
          simp only [Fin.val_last]
          omega
        rw [(isRectTridiagonal_iff.mp hT) (Fin.last m) j (Or.inl hjlt),
          Pi.single_eq_of_ne hj]
        simp
    · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm
      exact Fin.elim0 j

/-- Rectangular Galerkin projection: `Qᵀ * K * A * Q.firstCols = T`. -/
theorem IsRectMetricLanczosDecomp.galerkin_eq {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin (m + 1)) ℝ} {T : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (h : IsRectMetricLanczosDecomp K A Q T) :
    Qᵀ * K * A * Q.firstCols = T := by
  rcases isRectMetricLanczosDecomp_iff.mp h with ⟨hQ, -, hAQ⟩
  rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, (isQOrthonormal_def K Q).mp hQ, Matrix.one_mul]

/-- **Metric Galerkin projection identity**: in any `K`-metric Lanczos decomposition,
`Qᵀ * K * A * Q = T`. -/
theorem IsMetricLanczosDecomp.galerkin_eq {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) : Qᵀ * K * A * Q = T := by
  rw [Matrix.mul_assoc, h.mul_eq, Matrix.mul_add, ← Matrix.mul_assoc,
    (isQOrthonormal_def K Q).mp h.isQOrthonormal, Matrix.one_mul]
  split_ifs with hm
  · rw [transpose_mul_mul_vecMulVec_eq_zero h.qInner_col_residual, add_zero]
  · rw [Matrix.mul_zero, add_zero]

/-- **Tridiagonal symmetry**: if `A` is `K`-self-adjoint (`K * A = Aᵀ * K`), then the reduced
tridiagonal matrix `T` is symmetric (`T.IsSymm`). -/
theorem IsMetricLanczosDecomp.isSymm_tridiag {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) (hsa : IsMetricSelfAdjoint K A) :
    T.IsSymm := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  · let last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    have hT_gal : T = Qᵀ * K * A * Q := h.galerkin_eq.symm
    have hT_eq : T = Tᵀ + Matrix.vecMulVec (Pi.single last 1) ((K * Q)ᵀ *ᵥ f) := by
      calc T = Qᵀ * (K * A) * Q := by rw [hT_gal]; simp only [Matrix.mul_assoc]
        _ = Qᵀ * (Aᵀ * K) * Q := by rw [isMetricSelfAdjoint_iff.mp hsa]
        _ = (A * Q)ᵀ * (K * Q) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (Q * T + Matrix.vecMulVec f (Pi.single last 1))ᵀ * (K * Q) := by
            rw [h.mul_eq_of_pos hm]
        _ = Tᵀ * (Qᵀ * K * Q) + Matrix.vecMulVec (Pi.single last 1) f * (K * Q) := by
            rw [transpose_add, transpose_mul, transpose_vecMulVec, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
        _ = Tᵀ + Matrix.vecMulVec (Pi.single last 1) ((K * Q)ᵀ *ᵥ f) := by
            rw [(isQOrthonormal_def K Q).mp h.isQOrthonormal, Matrix.mul_one]
            congr 1
            ext i j
            simp only [Matrix.mul_apply, transpose_apply, vecMulVec_apply, mulVec, dotProduct,
              Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            ring
    let w : Fin m → ℝ := (K * Q)ᵀ *ᵥ f
    have hentry : ∀ i j : Fin m, T i j = T j i + (if i = last then w j else 0) := by
      intro i j
      have hij := congr_fun (congr_fun hT_eq i) j
      simpa [w, vecMulVec_apply, Pi.single_apply] using hij
    ext i j
    rw [transpose_apply]
    by_cases hi : i = last
    · subst hi
      by_cases hj : j = last
      · subst hj; rfl
      · have hjl := hentry j last
        simp only [hj, ↓reduceIte, add_zero] at hjl
        exact hjl
    · have hij := hentry i j
      simp only [hi, ↓reduceIte, add_zero] at hij
      exact hij.symm

/-- **Tridiagonal positive definiteness**: if `A` is `K`-positive definite and `K`-self-adjoint,
then the reduced tridiagonal matrix `T` is positive definite (`T.PosDef`). -/
theorem IsMetricLanczosDecomp.posDef_tridiag {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f)
    (hpos : IsMetricPosDef K A) (hsa : IsMetricSelfAdjoint K A) :
    T.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (h.isSymm_tridiag hsa)) fun y hy ↦ ?_
  have hQy : Q *ᵥ y ≠ 0 := fun h0 ↦
    hy (h.isQOrthonormal.mulVec_injective (by simpa using h0))
  have hquad : star y ⬝ᵥ (T *ᵥ y) = qInner K (Q *ᵥ y) (A *ᵥ (Q *ᵥ y)) := by
    calc star y ⬝ᵥ (T *ᵥ y)
        = y ⬝ᵥ ((Qᵀ * K * A * Q) *ᵥ y) := by rw [star_trivial, h.galerkin_eq]
      _ = y ⬝ᵥ (Qᵀ * (K * (A * Q))) *ᵥ y := by simp only [Matrix.mul_assoc]
      _ = y ⬝ᵥ (Qᵀ *ᵥ (K *ᵥ (A *ᵥ (Q *ᵥ y)))) := by simp only [← mulVec_mulVec]
      _ = (y ᵥ* Qᵀ) ⬝ᵥ (K *ᵥ (A *ᵥ (Q *ᵥ y))) := dotProduct_mulVec _ _ _
      _ = (Q *ᵥ y) ⬝ᵥ (K *ᵥ (A *ᵥ (Q *ᵥ y))) := by rw [← mulVec_transpose, transpose_transpose]
      _ = qInner K (Q *ᵥ y) (A *ᵥ (Q *ᵥ y)) := (qInner_def _ _ _).symm
  rw [hquad]
  exact isMetricPosDef_iff.mp hpos (Q *ᵥ y) hQy

/-- **Positivity of Ritz values**: when `A` is `K`-positive definite and `K`-self-adjoint,
every eigenvalue `(h.posDef_tridiag hpos hsa).isHermitian.eigenvalues i` is strictly positive. -/
theorem IsMetricLanczosDecomp.ritzValues_pos {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) (hpos : IsMetricPosDef K A)
    (hsa : IsMetricSelfAdjoint K A) (i : Fin m) :
    0 < (h.posDef_tridiag hpos hsa).isHermitian.eigenvalues i :=
  (h.posDef_tridiag hpos hsa).eigenvalues_pos i

/-- **Positivity of sorted Ritz values**: when `A` is `K`-positive definite and `K`-self-adjoint,
every sorted eigenvalue `(h.posDef_tridiag hpos hsa).isHermitian.eigenvalues₀ i` is strictly
positive. -/
theorem IsMetricLanczosDecomp.ritzValues₀_pos {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) (hpos : IsMetricPosDef K A)
    (hsa : IsMetricSelfAdjoint K A) (i : Fin (Fintype.card (Fin m))) :
    0 < (h.posDef_tridiag hpos hsa).isHermitian.eigenvalues₀ i :=
  ((h.posDef_tridiag hpos hsa).isHermitian.posDef_iff_eigenvalues₀_pos.mp
    (h.posDef_tridiag hpos hsa)) i

end MetricLanczosAlgebra

/-! ### 4. Ritz Vectors, Happy Breakdown, and Full Eigendecomposition -/

section RitzAndSpectral

variable {n : Type*} [Fintype n]

/-- Orthogonal transformations `Yᵀ * Y = 1` preserve `K`-orthonormality on Ritz vectors
`ritzVectors Q Y = Q * Y`. -/
theorem IsMetricLanczosDecomp.isQOrthonormal_ritzVectors {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) {Y : Matrix (Fin m) (Fin m) ℝ}
    (hY : Yᵀ * Y = 1) : IsQOrthonormal K (ritzVectors Q Y) := by
  rw [isQOrthonormal_def, ritzVectors_def, transpose_mul]
  calc Yᵀ * Qᵀ * K * (Q * Y)
      = Yᵀ * (Qᵀ * K * Q) * Y := by simp only [Matrix.mul_assoc]
    _ = Yᵀ * 1 * Y := by rw [(isQOrthonormal_def K Q).mp h.isQOrthonormal]
    _ = 1 := by rw [Matrix.mul_one, hY]

/-- Under happy breakdown `f = 0`, eigenvectors `T * Y = Y * Matrix.diagonal θ` lift to exact
eigenvectors `A * ritzVectors Q Y = ritzVectors Q Y * Matrix.diagonal θ`. -/
theorem IsMetricLanczosDecomp.mul_ritzVectors_of_residual_eq_zero
    {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f) (hf : f = 0)
    {Y : Matrix (Fin m) (Fin m) ℝ} {θ : Fin m → ℝ}
    (hTY : T * Y = Y * Matrix.diagonal θ) :
    A * ritzVectors Q Y = ritzVectors Q Y * Matrix.diagonal θ := by
  rw [ritzVectors_def, ← Matrix.mul_assoc, h.mul_eq_of_residual_eq_zero hf, Matrix.mul_assoc,
    hTY, ← Matrix.mul_assoc]

/-- **Automatic termination at full dimension**: when `m = Fintype.card n` and `K.PosDef`,
the Lanczos residual vector `f` vanishes automatically (`f = 0`). -/
theorem IsMetricLanczosDecomp.residual_eq_zero_of_card_eq
    {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f)
    (hm : m = Fintype.card n) (hK : K.PosDef) : f = 0 := by
  classical
  have hinj : Function.Injective Q.mulVecLin := h.isQOrthonormal.mulVec_injective
  have hfin : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (n → ℝ) := by
    simp [hm]
  have hsurj : Function.Surjective Q.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  obtain ⟨c, hc⟩ := hsurj f
  have hq0 : qNormSq K f = 0 := by
    rw [qNormSq_def]
    nth_rewrite 1 [← show Q *ᵥ c = f from hc]
    exact h.qInner_mulVec_residual c
  exact (qNormSq_eq_zero_iff hK).mp hq0

/-- **Full `K`-orthonormal eigendecomposition at `m = Fintype.card n`**: when `m = Fintype.card n`,
`K.PosDef`, and `IsMetricSelfAdjoint K A`, the Ritz matrix
`Z₀ := ritzVectors Q (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)`
(and its square reindexing `Z := Z₀.submatrix id e` along
`e := Fintype.equivFinOfCardEq hm.symm`) satisfies `IsUnit Z`, `IsQOrthonormal K Z`,
`K⁻¹ = Z * Zᵀ`, `A * Z = Z * Matrix.diagonal (θ ∘ e)`, and
`A = Z * Matrix.diagonal (θ ∘ e) * Z⁻¹`. -/
theorem IsMetricLanczosDecomp.full_eigendecomp_of_card_eq [DecidableEq n]
    {K A : Matrix n n ℝ} {m : ℕ}
    {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f)
    (hm : m = Fintype.card n) (hK : K.PosDef) (hsa : IsMetricSelfAdjoint K A) :
    let hT : T.IsHermitian := isHermitian_iff_isSymm.mpr (h.isSymm_tridiag hsa)
    let U : Matrix (Fin m) (Fin m) ℝ := (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    let θ : Fin m → ℝ := hT.eigenvalues
    let Z₀ : Matrix n (Fin m) ℝ := ritzVectors Q U
    let e : n ≃ Fin m := Fintype.equivFinOfCardEq hm.symm
    let Z : Matrix n n ℝ := Z₀.submatrix id e
    IsUnit Z ∧ IsQOrthonormal K Z ∧ K⁻¹ = Z * Zᵀ ∧
      A * Z = Z * Matrix.diagonal (θ ∘ e) ∧
      A = Z * Matrix.diagonal (θ ∘ e) * Z⁻¹ ∧
      IsQOrthonormal K Z₀ ∧ K⁻¹ = Z₀ * Z₀ᵀ ∧ A * Z₀ = Z₀ * Matrix.diagonal θ := by
  intro hT U θ Z₀ e Z
  have hf : f = 0 := h.residual_eq_zero_of_card_eq hm hK
  have hUU : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hZ₀_orth : IsQOrthonormal K Z₀ := h.isQOrthonormal_ritzVectors hUU
  have hspec : T = U * Matrix.diagonal θ *
      (star hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hT.spectral_theorem
  have hTU : T * U = U * Matrix.diagonal θ := by
    calc T * U
        = (U * Matrix.diagonal θ *
            (star hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) * U := by
          rw [← hspec]
      _ = U * Matrix.diagonal θ *
            ((star hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * U) := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal θ * 1 := by
          rw [Unitary.coe_star_mul_self hT.eigenvectorUnitary]
      _ = U * Matrix.diagonal θ := Matrix.mul_one _
  have hAZ₀ : A * Z₀ = Z₀ * Matrix.diagonal θ :=
    h.mul_ritzVectors_of_residual_eq_zero hf hTU
  have hZ_orth : IsQOrthonormal K Z := by
    rw [isQOrthonormal_def]
    ext i j
    have hij := congr_fun (congr_fun ((isQOrthonormal_def K Z₀).mp hZ₀_orth) (e i)) (e j)
    simpa [Z, Matrix.mul_apply, Matrix.one_apply] using hij
  have hZ_unit : IsUnit Z := by
    have hdet : IsUnit Z.det := by
      refine isUnit_iff_exists_inv.mpr ⟨(Zᵀ * K).det, ?_⟩
      rw [mul_comm, ← Matrix.det_mul, (isQOrthonormal_def K Z).mp hZ_orth, Matrix.det_one]
    exact Z.isUnit_iff_isUnit_det.mpr hdet
  have hZZT : Z * Zᵀ = Z₀ * Z₀ᵀ := by
    ext i j
    simp only [Z, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
    exact e.sum_comp fun k ↦ Z₀ i k * Z₀ j k
  have hK_inv : K⁻¹ = Z * Zᵀ := by
    have h1 : Zᵀ * (K * Z) = 1 := by
      rw [← Matrix.mul_assoc]
      exact (isQOrthonormal_def K Z).mp hZ_orth
    have h2 : K * (Z * Zᵀ) = 1 := by
      rw [← Matrix.mul_assoc]
      exact mul_eq_one_comm.mp h1
    have hK_det : IsUnit K.det := K.isUnit_iff_isUnit_det.mp hK.isUnit
    calc K⁻¹ = K⁻¹ * (K * (Z * Zᵀ)) := by rw [h2, Matrix.mul_one]
      _ = (K⁻¹ * K) * (Z * Zᵀ) := (Matrix.mul_assoc _ _ _).symm
      _ = Z * Zᵀ := by rw [nonsing_inv_mul K hK_det, Matrix.one_mul]
  have hAZ : A * Z = Z * Matrix.diagonal (θ ∘ e) := by
    ext i j
    have hij := congr_fun (congr_fun hAZ₀ i) (e j)
    simpa [Z, Matrix.mul_apply, diagonal_apply] using hij
  have hA_eq : A = Z * Matrix.diagonal (θ ∘ e) * Z⁻¹ := by
    have hZ_det : IsUnit Z.det := Z.isUnit_iff_isUnit_det.mp hZ_unit
    calc A = A * (Z * Z⁻¹) := by rw [mul_nonsing_inv Z hZ_det, Matrix.mul_one]
      _ = (A * Z) * Z⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = Z * Matrix.diagonal (θ ∘ e) * Z⁻¹ := by rw [hAZ]
  exact ⟨hZ_unit, hZ_orth, hK_inv, hAZ, hA_eq, hZ₀_orth, hK_inv.trans hZZT, hAZ₀⟩

/-- **Square `Fin m` specialization of full eigendecomposition**: when `n = Fin m`, `K.PosDef`,
and `IsMetricSelfAdjoint K A`,
`Z := ritzVectors Q (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)` itself satisfies
`IsUnit Z`, `IsQOrthonormal K Z`, `K⁻¹ = Z * Zᵀ`, `A * Z = Z * Matrix.diagonal θ`, and
`A = Z * Matrix.diagonal θ * Z⁻¹`. -/
theorem IsMetricLanczosDecomp.full_eigendecomp_fin {m : ℕ}
    {K A : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : Fin m → ℝ}
    (h : IsMetricLanczosDecomp K A Q T f)
    (hK : K.PosDef) (hsa : IsMetricSelfAdjoint K A) :
    let hT : T.IsHermitian := isHermitian_iff_isSymm.mpr (h.isSymm_tridiag hsa)
    let Z : Matrix (Fin m) (Fin m) ℝ :=
      ritzVectors Q (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    let θ : Fin m → ℝ := hT.eigenvalues
    IsUnit Z ∧ IsQOrthonormal K Z ∧ K⁻¹ = Z * Zᵀ ∧
      A * Z = Z * Matrix.diagonal θ ∧ A = Z * Matrix.diagonal θ * Z⁻¹ := by
  intro hT Z θ
  obtain ⟨-, -, -, -, -, hZ₀_orth, hK_inv, hAZ₀⟩ :=
    h.full_eigendecomp_of_card_eq (Fintype.card_fin m).symm hK hsa
  have hZ_unit : IsUnit Z := by
    have hdet : IsUnit Z.det := by
      refine isUnit_iff_exists_inv.mpr ⟨(Zᵀ * K).det, ?_⟩
      rw [mul_comm, ← Matrix.det_mul, (isQOrthonormal_def K Z).mp hZ₀_orth, Matrix.det_one]
    exact Z.isUnit_iff_isUnit_det.mpr hdet
  have hZ_det : IsUnit Z.det := Z.isUnit_iff_isUnit_det.mp hZ_unit
  refine ⟨hZ_unit, hZ₀_orth, hK_inv, hAZ₀, ?_⟩
  calc A = A * (Z * Z⁻¹) := by rw [mul_nonsing_inv Z hZ_det, Matrix.mul_one]
    _ = (A * Z) * Z⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = Z * Matrix.diagonal θ * Z⁻¹ := by rw [hAZ₀]

end RitzAndSpectral

/-! ### 5. Unconditional Existence via `CFC.sqrt K` Similarity -/

section Existence

private lemma exists_unit_orth_fin {n : Type*} [Fintype n] {k : ℕ}
    (hk : k < Fintype.card n) (V : Matrix n (Fin k) ℝ) :
    ∃ q : n → ℝ, q ⬝ᵥ q = 1 ∧ Vᵀ *ᵥ q = 0 := by
  classical
  let S : Fin k → EuclideanSpace ℝ n := fun j ↦ WithLp.toLp 2 fun i ↦ V i j
  let U : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (Set.range S)
  have hfin_U : Module.finrank ℝ U ≤ k :=
    (finrank_span_le_card (R := ℝ) (Set.range S)).trans
      (by simpa using Finset.card_image_le (f := S) (s := Finset.univ))
  have hU_ne_top : U ≠ ⊤ := fun htop ↦ by
    have h1 : Module.finrank ℝ U = Module.finrank ℝ (EuclideanSpace ℝ n) := by
      rw [htop, finrank_top]
    rw [finrank_euclideanSpace] at h1
    omega
  have hU_orth_ne : Uᗮ ≠ ⊥ := fun hbot ↦
    hU_ne_top (by simpa [hbot] using U.orthogonal_orthogonal.symm)
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_orth_ne
  let w : EuclideanSpace ℝ n := ‖z‖⁻¹ • z
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hz_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
  refine ⟨w.ofLp, ?_, ?_⟩
  · have hsq : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  · ext j
    have hw_orth : @inner ℝ _ _ (S j) w = 0 := by
      have hz_orth : @inner ℝ _ _ (S j) z = 0 :=
        (Submodule.mem_orthogonal U z).mp hz_mem (S j) (Submodule.subset_span ⟨j, rfl⟩)
      rw [inner_smul_right, hz_orth, mul_zero]
    simpa [S, mulVec, dotProduct, PiLp.inner_apply, mul_comm] using hw_orth

private lemma appendCol_transpose_mul_self {n : Type*} [Fintype n] {k : ℕ}
    {V : Matrix n (Fin k) ℝ} (hV : Vᵀ * V = 1) {q : n → ℝ}
    (hq_orth : Vᵀ *ᵥ q = 0) (hq_norm : q ⬝ᵥ q = 1) :
    let V' : Matrix n (Fin (k + 1)) ℝ :=
      Matrix.of fun i l ↦ Fin.lastCases (q i) (fun j ↦ V i j) l
    V'ᵀ * V' = 1 := by
  intro V'
  ext r s
  cases r using Fin.lastCases with
  | last =>
    cases s using Fin.lastCases with
    | last => simpa [V', Matrix.mul_apply, dotProduct, Function.swap] using hq_norm
    | cast s' =>
      have hs := congr_fun hq_orth s'
      have hne : (Fin.last k : Fin (k + 1)) ≠ s'.castSucc := Fin.ne_of_gt s'.castSucc_lt_last
      rw [Matrix.one_apply_ne hne]
      simpa [V', Matrix.mul_apply, mulVec, dotProduct, mul_comm, Function.swap] using hs
  | cast r' =>
    cases s using Fin.lastCases with
    | last =>
      have hr := congr_fun hq_orth r'
      have hne : r'.castSucc ≠ Fin.last k := Fin.ne_of_lt r'.castSucc_lt_last
      rw [Matrix.one_apply_ne hne]
      simpa [V', Matrix.mul_apply, mulVec, dotProduct, Function.swap] using hr
    | cast s' =>
      simpa [V', Matrix.mul_apply, Matrix.one_apply, Function.swap] using
        congr_fun (congr_fun hV r') s'

private lemma euclidean_lanczos_step {n : Type*} [Fintype n] {k : ℕ}
    (hk : k < Fintype.card n) (B : Matrix n n ℝ)
    {V : Matrix n (Fin k) ℝ} {T : Matrix (Fin k) (Fin k) ℝ} {v_next : n → ℝ}
    (hV : Vᵀ * V = 1) (hT : T.IsUpperHessenberg) (hv : Vᵀ *ᵥ v_next = 0)
    (hBV : B * V = V * T +
      (if hk0 : 0 < k then
        Matrix.vecMulVec v_next (Pi.single ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩ 1)
      else 0)) :
    ∃ (V' : Matrix n (Fin (k + 1)) ℝ) (T' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
      (v_next' : n → ℝ),
      V'ᵀ * V' = 1 ∧ T'.IsUpperHessenberg ∧ V'ᵀ *ᵥ v_next' = 0 ∧
      B * V' = V' * T' + Matrix.vecMulVec v_next' (Pi.single (Fin.last k) 1) ∧
      (∀ j : Fin k, (fun i ↦ V' i j.castSucc) = (fun i ↦ V i j)) ∧
      (v_next ⬝ᵥ v_next = 1 → (fun i ↦ V' i (Fin.last k)) = v_next) := by
  have hunit_rem : ∃ (β : ℝ) (q : n → ℝ),
      q ⬝ᵥ q = 1 ∧ Vᵀ *ᵥ q = 0 ∧ β • q = v_next ∧
      (v_next ⬝ᵥ v_next = 1 → q = v_next) := by
    by_cases hv0 : v_next = 0
    · obtain ⟨q, hq_norm, hq_orth⟩ := exists_unit_orth_fin hk V
      exact ⟨0, q, hq_norm, hq_orth, by simp [hv0], fun h1 ↦ by
        rw [hv0, zero_dotProduct] at h1; exact absurd h1 zero_ne_one⟩
    · have hpos : 0 < v_next ⬝ᵥ v_next := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
        exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v_next i))
          ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
      let r : ℝ := Real.sqrt (v_next ⬝ᵥ v_next)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_sq : r ^ 2 = v_next ⬝ᵥ v_next := Real.sq_sqrt hpos.le
      refine ⟨r, r⁻¹ • v_next, ?_, ?_, ?_, fun h1 ↦ ?_⟩
      · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hr_sq]
        field_simp [hr_pos.ne']
      · rw [mulVec_smul, hv, smul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      · simp [r, h1]
  obtain ⟨β, q, hq_norm, hq_orth, hβq, hq_unit⟩ := hunit_rem
  let V' : Matrix n (Fin (k + 1)) ℝ :=
    Matrix.of fun i l ↦ Fin.lastCases (q i) (fun j ↦ V i j) l
  have hV' : V'ᵀ * V' = 1 := appendCol_transpose_mul_self hV hq_orth hq_norm
  let col : Fin (k + 1) → ℝ := V'ᵀ *ᵥ (B *ᵥ q)
  let v_next' : n → ℝ := B *ᵥ q - V' *ᵥ col
  let T' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun r c ↦ Fin.lastCases (col r)
      (fun c' ↦ Fin.lastCases (if (c' : ℕ) + 1 = k then β else 0) (fun r' ↦ T r' c') r) c
  refine ⟨V', T', v_next', hV', ?_, ?_, ?_,
    fun j ↦ by ext i; simp [V'],
    fun h1 ↦ by ext i; simp [V', hq_unit h1]⟩
  · rw [isUpperHessenberg_fin_iff]
    intro r c hrc
    cases c using Fin.lastCases with
    | last => simp at hrc; omega
    | cast c' =>
      cases r using Fin.lastCases with
      | last =>
        simp only [T', Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
          ite_eq_right_iff]
        intro heq
        simp at hrc
        omega
      | cast r' =>
        simpa [T'] using isUpperHessenberg_fin_iff.mp hT r' c' (by simpa using hrc)
  · rw [mulVec_sub]
    nth_rewrite 2 [mulVec_mulVec]
    rw [hV', one_mulVec, sub_self]
  · ext i c
    cases c using Fin.lastCases with
    | last =>
      have hBq : (B * V') i (Fin.last k) = (B *ᵥ q) i := by
        simp [V', Matrix.mul_apply, mulVec, dotProduct]
      have hVT : (V' * T') i (Fin.last k) = (V' *ᵥ col) i := by
        simp [T', Matrix.mul_apply, mulVec, dotProduct]
      rw [Matrix.add_apply, vecMulVec_apply, Pi.single_eq_same, mul_one, hBq, hVT]
      simp [v_next']
    | cast c' =>
      have hne : c'.castSucc ≠ Fin.last k := Fin.ne_of_lt c'.castSucc_lt_last
      rw [Matrix.add_apply, vecMulVec_apply, Pi.single_eq_of_ne hne, mul_zero, add_zero]
      have hBV_c' := congr_fun (congr_fun hBV i) c'
      have hleft : (B * V') i c'.castSucc = (B * V) i c' := by
        simp [V', Matrix.mul_apply]
      rw [hleft, hBV_c']
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, T', V',
        Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
      congr 1
      split_ifs with hk0 hck
      · have hc'_eq : c' = ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        rw [← hc'_eq, vecMulVec_apply, Pi.single_eq_same, mul_one, ← hβq, Pi.smul_apply,
          smul_eq_mul, mul_comm]
      · have hc'_ne : c' ≠ ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩ :=
          fun e ↦ hck (by have := congrArg Fin.val e; dsimp at this; omega)
        rw [vecMulVec_apply, Pi.single_eq_of_ne hc'_ne, mul_zero, mul_zero]
      · omega
      · obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk0
        exact Fin.elim0 c'

private lemma transpose_mul_vecMulVec_eq_zero {n : Type*} {m : ℕ} [Fintype n]
    {V : Matrix n (Fin m) ℝ} {v : n → ℝ} (hv : Vᵀ *ᵥ v = 0) (w : Fin m → ℝ) :
    Vᵀ * Matrix.vecMulVec v w = 0 := by
  ext r c
  have hr : (Vᵀ *ᵥ v) r = 0 := congr_fun hv r
  simp only [Matrix.mul_apply, transpose_apply, vecMulVec_apply, Matrix.zero_apply, mulVec,
    dotProduct] at hr ⊢
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, hr, zero_mul]

private lemma exists_euclidean_lanczos_of_unit {n : Type*} [Fintype n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) {m : ℕ} (hm : m ≤ Fintype.card n)
    (u₀ : n → ℝ) (hu₀ : u₀ ⬝ᵥ u₀ = 1) :
    ∃ (V : Matrix n (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (v_next : n → ℝ),
      Vᵀ * V = 1 ∧ T.IsTridiagonal ∧ Vᵀ *ᵥ v_next = 0 ∧
      B * V = V * T +
        (if hm0 : 0 < m then
          Matrix.vecMulVec v_next (Pi.single ⟨m - 1, Nat.sub_lt hm0 Nat.zero_lt_one⟩ 1)
        else 0) ∧
      ∀ hm0 : 0 < m, (fun i ↦ V i ⟨0, hm0⟩) = u₀ := by
  have hex : ∀ k : ℕ, k ≤ Fintype.card n →
      ∃ (V : Matrix n (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ) (v_next : n → ℝ),
        Vᵀ * V = 1 ∧ T.IsUpperHessenberg ∧ Vᵀ *ᵥ v_next = 0 ∧
        B * V = V * T +
          (if hk0 : 0 < k then
            Matrix.vecMulVec v_next (Pi.single ⟨k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩ 1)
          else 0) ∧
        (∀ hk0 : 0 < k, (fun i ↦ V i ⟨0, hk0⟩) = u₀) ∧
        (k = 0 → v_next = u₀) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Matrix.of fun _ j ↦ Fin.elim0 j, 0, u₀, ?_, ?_, ?_, ?_,
        fun h0 ↦ absurd h0 (Nat.not_lt_zero 0), fun _ ↦ rfl⟩
      · ext i; exact Fin.elim0 i
      · rw [isUpperHessenberg_fin_iff]; intro i; exact Fin.elim0 i
      · ext i; exact Fin.elim0 i
      · ext i j; exact Fin.elim0 j
    | succ k ih =>
      intro hk
      have hk_lt : k < Fintype.card n := lt_of_lt_of_le (Nat.lt_succ_self k) hk
      obtain ⟨V, T, v_next, hV, hT, hv, hBV, h0pos, h0eq⟩ := ih hk_lt.le
      obtain ⟨V', T', v_next', hV', hT', hv', hBV', hV'_col, hV'_last⟩ :=
        euclidean_lanczos_step hk_lt B hV hT hv hBV
      have hlast : (Fin.last k : Fin (k + 1)) =
          ⟨k + 1 - 1, Nat.sub_lt (Nat.succ_pos k) Nat.zero_lt_one⟩ := rfl
      refine ⟨V', T', v_next', hV', hT', hv', ?_, fun _ ↦ ?_,
        fun h0 ↦ absurd h0 (Nat.succ_ne_zero k)⟩
      · rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_pos k)), ← hlast]
        exact hBV'
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [h0eq rfl] at hV'_last
          exact hV'_last hu₀
        · have hcast : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = (⟨0, hk0⟩ : Fin k).castSucc := rfl
          rw [hcast, hV'_col ⟨0, hk0⟩, h0pos hk0]
  obtain ⟨V, T, v_next, hV, hT_hess, hv, hBV, h0pos, -⟩ := hex m hm
  have hT_gal : Vᵀ * B * V = T := by
    rw [Matrix.mul_assoc, hBV, Matrix.mul_add, ← Matrix.mul_assoc, hV, Matrix.one_mul]
    split_ifs with hm0
    · rw [transpose_mul_vecMulVec_eq_zero hv, add_zero]
    · rw [Matrix.mul_zero, add_zero]
  have hT_symm : T.IsSymm := by
    rw [IsSymm, ← hT_gal, transpose_mul, transpose_mul, transpose_transpose, hB.eq,
      Matrix.mul_assoc]
  have hT_tri : T.IsTridiagonal :=
    isTridiagonal_of_isHermitian_of_isUpperHessenberg
      (isHermitian_iff_isSymm.mpr hT_symm) hT_hess
  exact ⟨V, T, v_next, hV, hT_tri, hv, hBV, h0pos⟩

/-- **Unconditional existence of metric Lanczos decompositions**: for any positive-definite `K`,
`K`-self-adjoint `A`, `m ≤ Fintype.card n`, and vector `v₀ : n → ℝ`, there exist `Q`, `T`, and `f`
satisfying `Matrix.IsMetricLanczosDecomp K A Q T f` such that whenever `0 < m` and `v₀ ≠ 0`, the
first column of `Q` is `(qNorm K v₀)⁻¹ • v₀`. -/
theorem PosDef.exists_isMetricLanczosDecomp {n : Type*} [Fintype n]
    {K : Matrix n n ℝ} (hK : K.PosDef) {A : Matrix n n ℝ} (hsa : IsMetricSelfAdjoint K A)
    {m : ℕ} (hm : m ≤ Fintype.card n) (v₀ : n → ℝ) :
    ∃ (Q : Matrix n (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (f : n → ℝ),
      IsMetricLanczosDecomp K A Q T f ∧
        ∀ (hm0 : 0 < m), v₀ ≠ 0 →
          (fun i ↦ Q i ⟨0, hm0⟩) = (qNorm K v₀)⁻¹ • v₀ := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · refine ⟨Matrix.of fun _ j ↦ Fin.elim0 j, 0, 0, ?_, fun h0 ↦ absurd h0 (Nat.not_lt_zero 0)⟩
    refine isMetricLanczosDecomp_iff.mpr ⟨?_, isTridiagonal_zero, fun j ↦ Fin.elim0 j, ?_⟩
    · rw [isQOrthonormal_def]; ext i; exact Fin.elim0 i
    · ext i j; exact Fin.elim0 j
  · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le hm0 hm)
    let w₀ : n → ℝ := if v₀ = 0 then Pi.single i₀ (1 : ℝ) else v₀
    have hw₀ : w₀ ≠ 0 := by
      by_cases hv₀ : v₀ = 0
      · simp [w₀, hv₀]
      · simp [w₀, hv₀]
    let S : Matrix n n ℝ := CFC.sqrt K
    have hK_psd : K.PosSemidef := hK.posSemidef
    have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K)
    have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS_psd.isHermitian
    have hS_sq : S * S = K := CFC.sqrt_mul_sqrt_self K hK_psd.nonneg
    have hS_unit : IsUnit S := hK.isStrictlyPositive.isUnit_cfcSqrt K
    have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
    have hS_inv_symm : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS_symm.eq]
    let B : Matrix n n ℝ := S * A * S⁻¹
    have hB_symm : B.IsSymm := by
      dsimp only [B]
      rw [IsSymm, transpose_mul, transpose_mul, hS_symm.eq, hS_inv_symm]
      have hKA : S * S * A = Aᵀ * (S * S) := by
        rw [hS_sq]; exact isMetricSelfAdjoint_iff.mp hsa
      have h1 : S⁻¹ * (Aᵀ * (S * S)) * S⁻¹ = S⁻¹ * Aᵀ * S := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv S hS_det,
          Matrix.mul_one, ← Matrix.mul_assoc]
      have h2 : S⁻¹ * (S * S * A) * S⁻¹ = S * A * S⁻¹ := by
        simp only [← Matrix.mul_assoc, nonsing_inv_mul S hS_det, Matrix.one_mul]
      rw [← Matrix.mul_assoc, ← h1, ← hKA, h2]
    let q₀ : n → ℝ := (qNorm K w₀)⁻¹ • w₀
    let u₀ : n → ℝ := S *ᵥ q₀
    have hu₀ : u₀ ⬝ᵥ u₀ = 1 := by
      have hq₀_sq : q₀ ⬝ᵥ (K *ᵥ q₀) = 1 := by
        rw [← qInner_def, ← qNormSq_def, qNormSq_smul, inv_pow, qNorm_sq hK_psd,
          inv_mul_cancel₀ (qNormSq_pos hK hw₀).ne']
      calc u₀ ⬝ᵥ u₀ = (S *ᵥ q₀) ⬝ᵥ (S *ᵥ q₀) := rfl
        _ = ((S *ᵥ q₀) ᵥ* S) ⬝ᵥ q₀ := dotProduct_mulVec _ _ _
        _ = (Sᵀ *ᵥ (S *ᵥ q₀)) ⬝ᵥ q₀ := by rw [← mulVec_transpose]
        _ = ((Sᵀ * S) *ᵥ q₀) ⬝ᵥ q₀ := by rw [← mulVec_mulVec]
        _ = ((S * S) *ᵥ q₀) ⬝ᵥ q₀ := by rw [hS_symm.eq]
        _ = (K *ᵥ q₀) ⬝ᵥ q₀ := by rw [hS_sq]
        _ = q₀ ⬝ᵥ (K *ᵥ q₀) := dotProduct_comm _ _
        _ = 1 := hq₀_sq
    obtain ⟨V, T, v_next, hV, hT, hv, hBV, hV0⟩ :=
      exists_euclidean_lanczos_of_unit hB_symm hm u₀ hu₀
    let Q : Matrix n (Fin m) ℝ := S⁻¹ * V
    let f : n → ℝ := S⁻¹ *ᵥ v_next
    refine ⟨Q, T, f, isMetricLanczosDecomp_iff.mpr ⟨?_, hT, fun j ↦ ?_, ?_⟩, fun hm0' hv₀ ↦ ?_⟩
    · rw [isQOrthonormal_def]
      calc Qᵀ * K * Q
          = Vᵀ * ((S⁻¹)ᵀ * (S * S) * S⁻¹) * V := by
            simp only [Q, transpose_mul, hS_sq, Matrix.mul_assoc]
        _ = Vᵀ * ((S⁻¹ * S) * (S * S⁻¹)) * V := by
            rw [hS_inv_symm]; simp only [Matrix.mul_assoc]
        _ = Vᵀ * ((1 : Matrix n n ℝ) * (1 : Matrix n n ℝ)) * V := by
            rw [nonsing_inv_mul S hS_det, mul_nonsing_inv S hS_det]
        _ = 1 := by rw [Matrix.mul_one, Matrix.mul_one, hV]
    · have hcol : (fun i ↦ Q i j) = S⁻¹ *ᵥ (fun i ↦ V i j) := by
        ext i; simp [Q, Matrix.mul_apply, mulVec, dotProduct]
      rw [qInner_def, hcol]
      have hK_inv : K *ᵥ (S⁻¹ *ᵥ v_next) = S *ᵥ v_next := by
        rw [← hS_sq, ← mulVec_mulVec, mulVec_mulVec v_next S S⁻¹, mul_nonsing_inv S hS_det,
          one_mulVec]
      rw [show f = S⁻¹ *ᵥ v_next from rfl, hK_inv, dotProduct_mulVec, ← mulVec_transpose,
        hS_symm.eq, mulVec_mulVec, mul_nonsing_inv S hS_det, one_mulVec]
      simpa [mulVec, dotProduct] using congr_fun hv j
    · have hAQ : A * Q = S⁻¹ * (B * V) := by
        calc A * Q
            = (S⁻¹ * S) * A * (S⁻¹ * V) := by
              rw [nonsing_inv_mul S hS_det, Matrix.one_mul]
          _ = S⁻¹ * (S * A * S⁻¹ * V) := by simp only [Matrix.mul_assoc]
          _ = S⁻¹ * (B * V) := rfl
      rw [hAQ, hBV, Matrix.mul_add, ← Matrix.mul_assoc]
      simp_rw [dite_eq_left_of_eq_true (eq_true hm0)]
      congr 1
      ext i j
      simp only [f, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    · have hw₀_eq : w₀ = v₀ := by simp [w₀, hv₀]
      have hq₀_eq : q₀ = (qNorm K v₀)⁻¹ • v₀ := by rw [← hw₀_eq]
      have hcol : (fun i ↦ Q i ⟨0, hm0'⟩) = S⁻¹ *ᵥ (fun i ↦ V i ⟨0, hm0'⟩) := by
        ext i; simp [Q, Matrix.mul_apply, mulVec, dotProduct]
      rw [hcol, hV0 hm0', show u₀ = S *ᵥ q₀ from rfl, mulVec_mulVec,
        nonsing_inv_mul S hS_det, one_mulVec, hq₀_eq]

end Existence

end Matrix
