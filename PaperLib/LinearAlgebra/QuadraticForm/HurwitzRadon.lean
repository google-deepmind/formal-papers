module

public import PaperLib.AlgebraicTopology.Sphere.RadonHurwitz
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hurwitz–Radon Theorem on Composition of Sums of Squares

This module formalizes the Hurwitz–Radon theorem on bilinear sum-of-squares identities
`(∑_{i=1}^r x_i^2)(∑_{j=1}^s y_j^2) = ∑_{k=1}^n z_k(x, y)^2` over `ℝ`, proved completely under
standard Lean axioms.

## Main declarations

- `HurwitzRadon.SumOfSquaresFormula`: a real bilinear map `ℝ^r × ℝ^s → ℝ^n` satisfying the
  sum-of-squares composition identity, with matrix representations `leftMatrix` and `rightMatrix`
  and orthogonality identities `transpose_leftMatrix_mul_leftMatrix`,
  `transpose_rightMatrix_mul_rightMatrix`, `leftMatrix_mul_transpose_leftMatrix`, and
  `rightMatrix_mul_transpose_rightMatrix`.
- `HurwitzRadon.IsHurwitzAdmissible`: admissibility predicate
  `Nonempty (SumOfSquaresFormula r s n)`, with symmetry `isHurwitzAdmissible_comm`, dimension
  lower bound `IsHurwitzAdmissible.le_of_pos`, and equivalence
  `isHurwitzAdmissible_self_iff_exists_hurwitzRadonFamily` with Hurwitz–Radon operator families
  `TauCeti.IsHurwitzRadonFamily`.
- `HurwitzRadon.two_pow_adamsCliffordExp_dvd_finrank` and
  `HurwitzRadon.radonHurwitz_ge_of_isHurwitzRadonFamily`: Hurwitz–Radon necessity on any
  finite-dimensional real inner product space, showing `2 ^ adamsCliffordExp k ∣ finrank ℝ E`
  and `k < radonHurwitz (finrank ℝ E)`.
- `HurwitzRadon.exists_isHurwitzRadonFamily_of_lt_radonHurwitz`: explicit Hurwitz–Radon
  sufficiency constructing families of any size `k < radonHurwitz n` on `EuclideanSpace ℝ (Fin n)`
  from the complex, quaternionic, and octonionic families via Bott period-16 block-Kronecker
  doubling and odd-factor scaling.
- `HurwitzRadon.isHurwitzAdmissible_self_iff`: the Hurwitz–Radon theorem
  `IsHurwitzAdmissible r n n ↔ r ≤ TauCeti.radonHurwitz n` for `0 < r` and `0 < n`.
- `HurwitzRadon.isHurwitzAdmissible_triple_eq_iff`: Hurwitz's `1, 2, 4, 8` theorem
  `IsHurwitzAdmissible n n n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8` for `0 < n`.

## References

* Hideto Nakashima, *An example of homogeneous cones whose basic relative invariant has maximal
  degree*, arXiv:2405.09089 (2024) (source licensed under CC BY 4.0).
-/

public section

open Matrix Module
open scoped RealInnerProductSpace Kronecker

namespace HurwitzRadon

/-! ### Sum-of-squares formulas and matrix representations -/

section SumOfSquares

/-- A real bilinear sum-of-squares formula of size `(r, s, n)`: a bilinear map
`bilin : ℝ^r × ℝ^s → ℝ^n` satisfying `(∑ i, x i ^ 2) * (∑ j, y j ^ 2) = ∑ k, (bilin x y k) ^ 2`. -/
structure SumOfSquaresFormula (r s n : ℕ) where
  /-- The underlying real bilinear map `ℝ^r →ₗ[ℝ] ℝ^s →ₗ[ℝ] ℝ^n`. -/
  bilin : (Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ) →ₗ[ℝ] (Fin n → ℝ)
  /-- The sum-of-squares composition identity. -/
  sum_sq : ∀ x y, (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = ∑ k, (bilin x y k) ^ 2

/-- A triple `(r, s, n)` is *Hurwitz-admissible* if there exists a real bilinear sum-of-squares
formula of size `(r, s, n)`. -/
def IsHurwitzAdmissible (r s n : ℕ) : Prop :=
  Nonempty (SumOfSquaresFormula r s n)

/-- Definitional expansion of `HurwitzRadon.IsHurwitzAdmissible`. -/
theorem isHurwitzAdmissible_def (r s n : ℕ) :
    IsHurwitzAdmissible r s n = Nonempty (SumOfSquaresFormula r s n) := by rfl

/-- Characterization of `HurwitzRadon.IsHurwitzAdmissible`. -/
@[grind =]
theorem isHurwitzAdmissible_iff {r s n : ℕ} :
    IsHurwitzAdmissible r s n ↔ Nonempty (SumOfSquaresFormula r s n) := Iff.rfl

/-- The left matrix representation `x ↦ A(x) ∈ M_{n × s}(ℝ)` of a sum-of-squares formula `F`,
satisfying `F.leftMatrix x *ᵥ y = F.bilin x y`. -/
def SumOfSquaresFormula.leftMatrix {r s n : ℕ} (F : SumOfSquaresFormula r s n) :
    (Fin r → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin s) ℝ :=
  LinearMap.toMatrix'.toLinearMap.comp F.bilin

/-- The right matrix representation `y ↦ B(y) ∈ M_{n × r}(ℝ)` of a sum-of-squares formula `F`,
satisfying `F.rightMatrix y *ᵥ x = F.bilin x y`. -/
def SumOfSquaresFormula.rightMatrix {r s n : ℕ} (F : SumOfSquaresFormula r s n) :
    (Fin s → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin r) ℝ :=
  LinearMap.toMatrix'.toLinearMap.comp F.bilin.flip

/-- Definitional characterization of `SumOfSquaresFormula.leftMatrix`. -/
theorem SumOfSquaresFormula.leftMatrix_def {r s n : ℕ} (F : SumOfSquaresFormula r s n)
    (x : Fin r → ℝ) : F.leftMatrix x = LinearMap.toMatrix' (F.bilin x) := by rfl

/-- Definitional characterization of `SumOfSquaresFormula.rightMatrix`. -/
theorem SumOfSquaresFormula.rightMatrix_def {r s n : ℕ} (F : SumOfSquaresFormula r s n)
    (y : Fin s → ℝ) : F.rightMatrix y = LinearMap.toMatrix' (F.bilin.flip y) := by rfl

/-- Matrix-vector action of `SumOfSquaresFormula.leftMatrix`. -/
@[simp, grind =]
theorem SumOfSquaresFormula.leftMatrix_mulVec {r s n : ℕ} (F : SumOfSquaresFormula r s n)
    (x : Fin r → ℝ) (y : Fin s → ℝ) : F.leftMatrix x *ᵥ y = F.bilin x y := by
  rw [F.leftMatrix_def, LinearMap.toMatrix'_mulVec]

/-- Matrix-vector action of `SumOfSquaresFormula.rightMatrix`. -/
@[simp, grind =]
theorem SumOfSquaresFormula.rightMatrix_mulVec {r s n : ℕ} (F : SumOfSquaresFormula r s n)
    (y : Fin s → ℝ) (x : Fin r → ℝ) : F.rightMatrix y *ᵥ x = F.bilin x y := by
  rw [F.rightMatrix_def, LinearMap.toMatrix'_mulVec, LinearMap.flip_apply]

/-- Swapping the two input spaces of a sum-of-squares formula. -/
private def SumOfSquaresFormula.swap {r s n : ℕ} (F : SumOfSquaresFormula r s n) :
    SumOfSquaresFormula s r n where
  bilin := F.bilin.flip
  sum_sq y x := by
    rw [mul_comm, LinearMap.flip_apply, F.sum_sq]

/-- A symmetric real matrix whose quadratic form vanishes everywhere is zero. -/
private lemma eq_zero_of_isSymm_of_dotProduct_mulVec_eq_zero {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (hsym : Mᵀ = M) (hquad : ∀ y, y ⬝ᵥ (M *ᵥ y) = 0) :
    M = 0 := by
  have hbil : ∀ u v, u ⬝ᵥ (M *ᵥ v) = 0 := by
    intro u v
    have h1 := hquad (u + v)
    have h2 := hquad u
    have h3 := hquad v
    have hcomm : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
      rw [dotProduct_mulVec, ← vecMul_transpose, hsym, dotProduct_comm]
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h2, h3, hcomm] at h1
    linarith
  ext i j
  have h := hbil (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single, single_dotProduct] using h

/-- Orthogonality identity `(F.leftMatrix x)ᵀ * F.leftMatrix x = (∑ i, x i ^ 2) • 1`. -/
theorem SumOfSquaresFormula.transpose_leftMatrix_mul_leftMatrix {r s n : ℕ}
    (F : SumOfSquaresFormula r s n) (x : Fin r → ℝ) :
    (F.leftMatrix x)ᵀ * F.leftMatrix x = (∑ i, x i ^ 2) • (1 : Matrix (Fin s) (Fin s) ℝ) := by
  set A := F.leftMatrix x
  set c : ℝ := ∑ i, x i ^ 2
  suffices h : Aᵀ * A - c • (1 : Matrix (Fin s) (Fin s) ℝ) = 0 from sub_eq_zero.mp h
  refine eq_zero_of_isSymm_of_dotProduct_mulVec_eq_zero _ ?_ ?_
  · simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul]
  · intro y
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm (A *ᵥ y)]
    have h1 : (A *ᵥ y) ⬝ᵥ (A *ᵥ y) = ∑ k, (F.bilin x y k) ^ 2 := by
      simp [A, dotProduct, sq]
    have h2 : y ⬝ᵥ y = ∑ j, y j ^ 2 := by
      simp [dotProduct, sq]
    rw [h1, h2, ← F.sum_sq x y, smul_eq_mul, sub_self]

/-- Orthogonality identity `(F.rightMatrix y)ᵀ * F.rightMatrix y = (∑ j, y j ^ 2) • 1`. -/
theorem SumOfSquaresFormula.transpose_rightMatrix_mul_rightMatrix {r s n : ℕ}
    (F : SumOfSquaresFormula r s n) (y : Fin s → ℝ) :
    (F.rightMatrix y)ᵀ * F.rightMatrix y = (∑ j, y j ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ) :=
  F.swap.transpose_leftMatrix_mul_leftMatrix y

/-- Square orthogonality identity `F.leftMatrix x * (F.leftMatrix x)ᵀ = (∑ i, x i ^ 2) • 1`
when `s = n`. -/
theorem SumOfSquaresFormula.leftMatrix_mul_transpose_leftMatrix {r n : ℕ}
    (F : SumOfSquaresFormula r n n) (x : Fin r → ℝ) :
    F.leftMatrix x * (F.leftMatrix x)ᵀ = (∑ i, x i ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  set c : ℝ := ∑ i, x i ^ 2
  by_cases hc : c = 0
  · have hx : x = 0 := by
      ext i
      have h0 : x i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j))).mp hc i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp h0
    simp [hx, hc]
  · have hleft : (c⁻¹ • (F.leftMatrix x)ᵀ) * F.leftMatrix x = 1 := by
      rw [Matrix.smul_mul, F.transpose_leftMatrix_mul_leftMatrix, smul_smul, inv_mul_cancel₀ hc,
        one_smul]
    have hright : F.leftMatrix x * (c⁻¹ • (F.leftMatrix x)ᵀ) = 1 :=
      mul_eq_one_comm.mp hleft
    rw [Matrix.mul_smul] at hright
    calc F.leftMatrix x * (F.leftMatrix x)ᵀ
        = c • (c⁻¹ • (F.leftMatrix x * (F.leftMatrix x)ᵀ)) := by
          rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = c • 1 := by rw [hright]

/-- Square orthogonality identity `F.rightMatrix y * (F.rightMatrix y)ᵀ = (∑ j, y j ^ 2) • 1`
when `r = n`. -/
theorem SumOfSquaresFormula.rightMatrix_mul_transpose_rightMatrix {s n : ℕ}
    (F : SumOfSquaresFormula n s n) (y : Fin s → ℝ) :
    F.rightMatrix y * (F.rightMatrix y)ᵀ = (∑ j, y j ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  F.swap.leftMatrix_mul_transpose_leftMatrix y

/-- Admissibility is symmetric in the first two arguments `r` and `s`. -/
theorem isHurwitzAdmissible_comm {r s n : ℕ} :
    IsHurwitzAdmissible r s n ↔ IsHurwitzAdmissible s r n :=
  ⟨fun ⟨F⟩ ↦ ⟨F.swap⟩, fun ⟨F⟩ ↦ ⟨F.swap⟩⟩

/-- If `(r, s, n)` is Hurwitz-admissible with `0 < r` and `0 < s`, then `max r s ≤ n`. -/
theorem IsHurwitzAdmissible.le_of_pos {r s n : ℕ} (h : IsHurwitzAdmissible r s n)
    (hr : 0 < r) (hs : 0 < s) : max r s ≤ n := by
  have hle : ∀ {a b m : ℕ}, IsHurwitzAdmissible a b m → 0 < a → b ≤ m := by
    intro a b m ⟨F⟩ ha
    let x₀ : Fin a → ℝ := Pi.single ⟨0, ha⟩ 1
    have hx₀ : ∑ i, x₀ i ^ 2 = 1 := by
      simp [x₀, Pi.single_apply]
    have hinj : Function.Injective (F.bilin x₀) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hsq := F.sum_sq x₀ y
      rw [hx₀, one_mul, hy] at hsq
      have hsum : ∑ j, y j ^ 2 = 0 := by simpa using hsq
      ext j
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (y k))).mp hsum j
          (Finset.mem_univ j))
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_fin_fun] using hfr
  exact max_le (hle (isHurwitzAdmissible_comm.mp h) hs) (hle h hr)

end SumOfSquares

/-! ### Equivalence between Hurwitz–Radon matrices and operator families -/

section MatrixOperatorBridge

/-- Matrix formulation of a Hurwitz–Radon family of size `k` in dimension `n`. -/
private def IsHRMatrixFamily (k n : ℕ) (M : Fin k → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, (M i)ᵀ = -M i) ∧ (∀ i, M i * M i = -1) ∧ (∀ i j, i ≠ j → M i * M j + M j * M i = 0)

/-- Convert an `n × n` real matrix to a linear operator on `EuclideanSpace ℝ (Fin n)`. -/
private def matrixToEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (M *ᵥ x.ofLp)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]

private lemma matrixToEuclideanLin_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matrixToEuclideanLin M x i = (M *ᵥ x.ofLp) i := rfl

private lemma matrixToEuclideanLin_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixToEuclideanLin (M * N) x = matrixToEuclideanLin M (matrixToEuclideanLin N x) := by
  ext i
  change ((M * N) *ᵥ x.ofLp) i = (M *ᵥ (N *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma matrixToEuclideanLin_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matrixToEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i
  simp [matrixToEuclideanLin_apply]

private lemma matrixToEuclideanLin_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixToEuclideanLin (-M) x = -matrixToEuclideanLin M x := by
  ext i
  simp [matrixToEuclideanLin_apply, Matrix.neg_mulVec]

private lemma matrixToEuclideanLin_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixToEuclideanLin (M + N) x = matrixToEuclideanLin M x + matrixToEuclideanLin N x := by
  ext i
  simp [matrixToEuclideanLin_apply, Matrix.add_mulVec]

private lemma matrixToEuclideanLin_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matrixToEuclideanLin (0 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  ext i
  simp [matrixToEuclideanLin_apply]

private lemma inner_matrixToEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪matrixToEuclideanLin M x, y⟫ = ⟪x, matrixToEuclideanLin Mᵀ y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matrixToEuclideanLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma isHurwitzRadonFamily_of_isHRMatrixFamily {k n : ℕ}
    {M : Fin k → Matrix (Fin n) (Fin n) ℝ} (hM : IsHRMatrixFamily k n M) :
    TauCeti.IsHurwitzRadonFamily k (fun i ↦ matrixToEuclideanLin (M i)) := by
  refine TauCeti.isHurwitzRadonFamily_iff.mpr ⟨fun i x y ↦ ?_, fun i x ↦ ?_, fun i j hij x ↦ ?_⟩
  · rw [inner_matrixToEuclideanLin, hM.1 i, matrixToEuclideanLin_neg, inner_neg_right]
  · rw [← matrixToEuclideanLin_mul, hM.2.1 i, matrixToEuclideanLin_neg, matrixToEuclideanLin_one]
  · rw [← matrixToEuclideanLin_mul, ← matrixToEuclideanLin_mul, ← matrixToEuclideanLin_add,
      hM.2.2 i j hij, matrixToEuclideanLin_zero]

/-- Extract the matrix of a linear operator on `EuclideanSpace ℝ (Fin n)` in the standard basis. -/
private noncomputable def euclideanLinToMatrix {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ L (EuclideanSpace.single j 1) i

private lemma matrixToEuclideanLin_euclideanLinToMatrix {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixToEuclideanLin (euclideanLinToMatrix L) x = L x := by
  have hx : x = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  ext i
  simp [matrixToEuclideanLin_apply, Matrix.mulVec, dotProduct, euclideanLinToMatrix, mul_comm]

private lemma euclideanLinToMatrix_comp {n : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    euclideanLinToMatrix (L₁.comp L₂) = euclideanLinToMatrix L₁ * euclideanLinToMatrix L₂ := by
  ext i j
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
    (matrixToEuclideanLin_euclideanLinToMatrix L₁ (L₂ (EuclideanSpace.single j 1)))
  simpa [euclideanLinToMatrix, matrixToEuclideanLin_apply, Matrix.mulVec, Matrix.mul_apply,
    dotProduct] using h.symm

private lemma isHRMatrixFamily_of_isHurwitzRadonFamily {k n : ℕ}
    {J : Fin k → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hJ : TauCeti.IsHurwitzRadonFamily k J) :
    IsHRMatrixFamily k n (fun i ↦ euclideanLinToMatrix (J i)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · ext a b
    have h1 := hJ.skew_adjoint i (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
    simp only [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
      conj_trivial, one_mul] at h1
    simpa [Matrix.transpose_apply, euclideanLinToMatrix] using h1
  · ext a b
    rw [← euclideanLinToMatrix_comp]
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v a)
      (hJ.sq_eq_neg i (EuclideanSpace.single b 1))
    simpa [euclideanLinToMatrix, Matrix.one_apply, PiLp.single_apply, eq_comm] using h
  · ext a b
    rw [Matrix.add_apply, ← euclideanLinToMatrix_comp, ← euclideanLinToMatrix_comp]
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v a)
      (hJ.anticomm hij (EuclideanSpace.single b 1))
    simpa [euclideanLinToMatrix] using h

/-- For `0 < r`, admissibility of `(r, n, n)` is equivalent to the existence of a
Hurwitz–Radon family of `r - 1` operators on `EuclideanSpace ℝ (Fin n)`. -/
theorem isHurwitzAdmissible_self_iff_exists_hurwitzRadonFamily {r n : ℕ}
    (hr : 0 < r) :
    IsHurwitzAdmissible r n n ↔
      ∃ J : Fin (r - 1) → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
        TauCeti.IsHurwitzRadonFamily (r - 1) J := by
  constructor
  · rintro ⟨F⟩
    let A : Fin r → Matrix (Fin n) (Fin n) ℝ := fun i ↦ F.leftMatrix (Pi.single i 1)
    have hA_orth : ∀ i, (A i)ᵀ * A i = 1 := fun i ↦ by
      have h := F.transpose_leftMatrix_mul_leftMatrix (Pi.single i 1)
      simpa [A, Pi.single_apply] using h
    have hA_orth' : ∀ i, A i * (A i)ᵀ = 1 := fun i ↦ by
      have h := F.leftMatrix_mul_transpose_leftMatrix (Pi.single i 1)
      simpa [A, Pi.single_apply] using h
    have hA_anti : ∀ i j, i ≠ j → (A i)ᵀ * A j + (A j)ᵀ * A i = 0 := by
      intro i j hij
      have h := F.transpose_leftMatrix_mul_leftMatrix (Pi.single i 1 + Pi.single j 1)
      have hsum :
          ∑ k : Fin r, ((Pi.single i (1 : ℝ) : Fin r → ℝ) k +
            (Pi.single j (1 : ℝ) : Fin r → ℝ) k) ^ 2 = 2 := by
        have h1 : ∀ k : Fin r,
            ((Pi.single i (1 : ℝ) : Fin r → ℝ) k + (Pi.single j (1 : ℝ) : Fin r → ℝ) k) ^ 2 =
              (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki; simp [hij]
          · by_cases hkj : k = j
            · subst hkj; simp [Ne.symm hij]
            · simp [hki, hkj]
        simp [h1, Finset.sum_add_distrib]
        norm_num
      have hlin : F.leftMatrix (Pi.single i 1 + Pi.single j 1) = A i + A j := map_add _ _ _
      simp only [Pi.add_apply] at h
      rw [hlin, hsum, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        hA_orth i, hA_orth j] at h
      have h2 : (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = 1 + 1 := two_smul ℝ 1
      rw [h2] at h
      have h' : (1 : Matrix (Fin n) (Fin n) ℝ) + ((A i)ᵀ * A j + (A j)ᵀ * A i) + 1 = 1 + 0 + 1 := by
        simpa [add_assoc] using h
      exact add_left_cancel (add_right_cancel h')
    let e₀ : Fin r := ⟨0, hr⟩
    let idx : Fin (r - 1) → Fin r := fun a ↦ ⟨a.val + 1, by omega⟩
    let M : Fin (r - 1) → Matrix (Fin n) (Fin n) ℝ := fun a ↦ (A e₀)ᵀ * A (idx a)
    have hM_skew : ∀ a, (M a)ᵀ = -M a := by
      intro a
      have hne : e₀ ≠ idx a := by simp [e₀, idx, Fin.ext_iff]
      have ha := hA_anti e₀ (idx a) hne
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      exact eq_neg_of_add_eq_zero_right ha
    have hM : IsHRMatrixFamily (r - 1) n M := by
      refine ⟨hM_skew, fun a ↦ ?_, fun a b hab ↦ ?_⟩
      · have h1 : M a = -(M a)ᵀ := by rw [hM_skew a, neg_neg]
        calc M a * M a = -(M a)ᵀ * M a := congrArg (· * M a) h1
          _ = -((A (idx a))ᵀ * (A e₀ * (A e₀)ᵀ) * A (idx a)) := by
            simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.neg_mul,
              Matrix.mul_assoc]
          _ = -1 := by rw [hA_orth' e₀, Matrix.mul_one, hA_orth (idx a)]
      · have hne : idx a ≠ idx b := by
          intro heq
          apply hab
          ext
          have := congrArg Fin.val heq
          dsimp [idx] at this
          omega
        have ha : M a = -(M a)ᵀ := by rw [hM_skew a, neg_neg]
        have hb : M b = -(M b)ᵀ := by rw [hM_skew b, neg_neg]
        calc M a * M b + M b * M a
            = -(M a)ᵀ * M b + -(M b)ᵀ * M a :=
              congrArg₂ (· + ·) (congrArg (· * M b) ha) (congrArg (· * M a) hb)
          _ = -((A (idx a))ᵀ * A (idx b) + (A (idx b))ᵀ * A (idx a)) := by
            simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.neg_mul,
              Matrix.mul_assoc, ← Matrix.mul_assoc (A e₀), hA_orth' e₀, Matrix.one_mul, neg_add]
          _ = 0 := by rw [hA_anti (idx a) (idx b) hne, neg_zero]
    exact ⟨fun a ↦ matrixToEuclideanLin (M a), isHurwitzRadonFamily_of_isHRMatrixFamily hM⟩
  · rintro ⟨J, hJ⟩
    let e₀ : Fin r := ⟨0, hr⟩
    let idx : Fin (r - 1) → Fin r := fun a ↦ ⟨a.val + 1, by omega⟩
    let bil : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun x ↦
          { toFun := fun y ↦
              (x e₀ • WithLp.toLp 2 y + ∑ a : Fin (r - 1), x (idx a) • J a (WithLp.toLp 2 y)).ofLp
            map_add' := fun y₁ y₂ ↦ by
              ext k
              simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply,
                Pi.smul_apply, WithLp.toLp_add, smul_add, map_add, Finset.sum_add_distrib,
                Finset.sum_apply, smul_eq_mul]
              ring
            map_smul' := fun c y ↦ by
              ext k
              simp only [WithLp.toLp_smul, map_smul, smul_comm _ c, ← Finset.smul_sum, ← smul_add,
                WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul] }
        map_add' := fun x₁ x₂ ↦ by
          refine LinearMap.ext fun y ↦ funext fun k ↦ ?_
          change ((x₁ e₀ + x₂ e₀) • WithLp.toLp 2 y +
            ∑ a : Fin (r - 1), (x₁ (idx a) + x₂ (idx a)) • J a (WithLp.toLp 2 y)).ofLp k =
            (x₁ e₀ • WithLp.toLp 2 y +
              ∑ a : Fin (r - 1), x₁ (idx a) • J a (WithLp.toLp 2 y)).ofLp k +
            (x₂ e₀ • WithLp.toLp 2 y +
              ∑ a : Fin (r - 1), x₂ (idx a) • J a (WithLp.toLp 2 y)).ofLp k
          simp only [add_smul, Finset.sum_add_distrib, WithLp.ofLp_add, WithLp.ofLp_smul,
            WithLp.ofLp_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
          ring
        map_smul' := fun c x ↦ by
          refine LinearMap.ext fun y ↦ funext fun k ↦ ?_
          change ((c * x e₀) • WithLp.toLp 2 y +
            ∑ a : Fin (r - 1), (c * x (idx a)) • J a (WithLp.toLp 2 y)).ofLp k =
            c * (x e₀ • WithLp.toLp 2 y +
              ∑ a : Fin (r - 1), x (idx a) • J a (WithLp.toLp 2 y)).ofLp k
          simp only [mul_smul, ← Finset.smul_sum, ← smul_add, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul] }
    refine ⟨⟨bil, fun x y ↦ ?_⟩⟩
    set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
    set w : EuclideanSpace ℝ (Fin n) :=
      x e₀ • v + ∑ a : Fin (r - 1), x (idx a) • J a v
    have hnorm_v : ⟪v, v⟫ = ∑ j, y j ^ 2 := by
      rw [PiLp.inner_apply]
      simp [v, sq]
    have hnorm_w : ⟪w, w⟫ = ∑ k, (bil x y k) ^ 2 := by
      rw [PiLp.inner_apply]
      simp [w, bil, v, sq]
    rw [← hnorm_v, ← hnorm_w]
    have hinner_v : ∀ a : Fin (r - 1), ⟪v, J a v⟫ = 0 := fun a ↦ hJ.inner_self_eq_zero a v
    have hinner_J : ∀ a b : Fin (r - 1), ⟪J a v, J b v⟫ = if a = b then ⟪v, v⟫ else 0 := by
      intro a b
      split_ifs with hab
      · subst hab
        rw [real_inner_self_eq_norm_sq, hJ.norm_apply a v, ← real_inner_self_eq_norm_sq]
      · exact hJ.inner_apply_eq_zero hab v
    have hw_expand :
        ⟪w, w⟫ = (x e₀ ^ 2 + ∑ a : Fin (r - 1), x (idx a) ^ 2) * ⟪v, v⟫ := by
      dsimp only [w]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, inner_sum, sum_inner]
      have hcross1 : ∑ a : Fin (r - 1), ⟪x e₀ • v, x (idx a) • J a v⟫ = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right, hinner_v a, mul_zero, mul_zero]
      have hcross2 : ∑ a : Fin (r - 1), ⟪x (idx a) • J a v, x e₀ • v⟫ = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [real_inner_comm, real_inner_smul_left, real_inner_smul_right, hinner_v a, mul_zero,
          mul_zero]
      have hdiag :
          ⟪∑ a : Fin (r - 1), x (idx a) • J a v, ∑ b : Fin (r - 1), x (idx b) • J b v⟫ =
            (∑ a : Fin (r - 1), x (idx a) ^ 2) * ⟪v, v⟫ := by
        rw [sum_inner]
        calc ∑ a : Fin (r - 1),
              ⟪x (idx a) • J a v, ∑ b : Fin (r - 1), x (idx b) • J b v⟫
            = ∑ a : Fin (r - 1), ∑ b : Fin (r - 1),
                x (idx a) * (x (idx b) * ⟪J a v, J b v⟫) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [inner_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [real_inner_smul_left, real_inner_smul_right]
          _ = ∑ a : Fin (r - 1), x (idx a) ^ 2 * ⟪v, v⟫ := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp [hinner_J, sq, mul_assoc]
          _ = (∑ a : Fin (r - 1), x (idx a) ^ 2) * ⟪v, v⟫ := (Finset.sum_mul _ _ _).symm
      rw [hcross1, hcross2, hdiag]
      ring
    have hsum_x : ∑ i : Fin r, x i ^ 2 = x e₀ ^ 2 + ∑ a : Fin (r - 1), x (idx a) ^ 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      rw [Fin.sum_univ_succ]
      rfl
    rw [hw_expand, hsum_x]

end MatrixOperatorBridge

/-! ### Hurwitz–Radon necessity via involution splitting -/

section Necessity

/-- If `U` is invariant under a skew-adjoint linear map `T`, then `Uᗮ` is also `T`-invariant. -/
private lemma orthogonal_invariant_of_skew {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Submodule ℝ E} {T : E →ₗ[ℝ] E}
    (hskew : ∀ x y, ⟪T x, y⟫ = -⟪x, T y⟫) (hinv : ∀ x ∈ U, T x ∈ U) :
    ∀ x ∈ Uᗮ, T x ∈ Uᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  have h1 : ⟪u, T x⟫ = -⟪T u, x⟫ := by
    have := hskew u x
    linarith
  rw [h1, hx (T u) (hinv u hu), neg_zero]

/-- Restricting a Hurwitz–Radon family to a common invariant submodule yields a Hurwitz–Radon
family on that submodule. -/
private lemma isHurwitzRadonFamily_restrict {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {J : Fin k → E →ₗ[ℝ] E}
    (hJ : TauCeti.IsHurwitzRadonFamily k J) (U : Submodule ℝ E)
    (hinv : ∀ i, ∀ x ∈ U, J i x ∈ U) :
    TauCeti.IsHurwitzRadonFamily k (fun i ↦ (J i).restrict (hinv i)) := by
  refine TauCeti.isHurwitzRadonFamily_iff.mpr ⟨fun i x y ↦ ?_, fun i x ↦ ?_, fun i j hij x ↦ ?_⟩
  · exact hJ.skew_adjoint i (x : E) (y : E)
  · exact Subtype.ext (hJ.sq_eq_neg i (x : E))
  · exact Subtype.ext (hJ.anticomm hij (x : E))

/-- Base case `k = 1`: a skew-adjoint operator squaring to `-id` forces `2 ∣ finrank ℝ E`. -/
private lemma two_dvd_finrank_of_complex_struct :
    ∀ n : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ (T : E →ₗ[ℝ] E), (∀ x y, ⟪T x, y⟫ = -⟪x, T y⟫) → (∀ x, T (T x) = -x) →
      2 ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ hn T hskew hsq
    rcases eq_or_ne n 0 with rfl | hn0
    · exact dvd_zero 2
    · have hpos : 0 < Module.finrank ℝ E := by omega
      have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      let b : Fin 2 → E := ![v, T v]
      have hTv_orth : ⟪v, T v⟫ = 0 := by
        have h1 := hskew v v
        rw [real_inner_comm] at h1
        linarith
      have hTv_ne : T v ≠ 0 := by
        intro h0
        have := hsq v
        rw [h0, map_zero] at this
        exact hv (neg_eq_zero.mp this.symm)
      have hli : LinearIndependent ℝ b := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_two] at hg
        dsimp [b] at hg
        have hg0 : g 0 = 0 := by
          have := congrArg (fun w ↦ ⟪v, w⟫) hg
          simp [inner_add_right, real_inner_smul_right, hTv_orth] at this
          exact this.resolve_right hv
        have hg1 : g 1 = 0 := by
          rw [hg0, zero_smul, zero_add] at hg
          exact (smul_eq_zero.mp hg).resolve_right hTv_ne
        intro i
        fin_cases i
        · exact hg0
        · exact hg1
      let U : Submodule ℝ E := Submodule.span ℝ (Set.range b)
      have hU_rank : Module.finrank ℝ U = 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hU_inv : ∀ x ∈ U, T x ∈ U := by
        intro x hx
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_add]; exact U.add_mem ha hb)
          (fun c a _ ha ↦ by rw [map_smul]; exact U.smul_mem c ha) hx
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨1, rfl⟩
        · dsimp [b]
          rw [hsq v]
          exact U.neg_mem (Submodule.subset_span ⟨0, rfl⟩)
      have hUperp_inv : ∀ x ∈ Uᗮ, T x ∈ Uᗮ := orthogonal_invariant_of_skew hskew hU_inv
      have hsum : Module.finrank ℝ U + Module.finrank ℝ Uᗮ = Module.finrank ℝ E :=
        Submodule.finrank_add_finrank_orthogonal U
      have hlt : Module.finrank ℝ Uᗮ < n := by omega
      have hdvd : 2 ∣ Module.finrank ℝ Uᗮ :=
        ih (Module.finrank ℝ Uᗮ) hlt rfl (T.restrict hUperp_inv)
          (fun x y ↦ hskew (x : E) (y : E)) (fun x ↦ Subtype.ext (hsq (x : E)))
      have heq : n = 2 + Module.finrank ℝ Uᗮ := by omega
      rw [heq]
      exact dvd_add (dvd_refl 2) hdvd

/-- Base case `k = 2`: two anticommuting skew-adjoint complex structures force `4 ∣ finrank ℝ E`. -/
private lemma four_dvd_finrank_of_quat_struct :
    ∀ n : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ (J₀ J₁ : E →ₗ[ℝ] E),
        (∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) → (∀ x y, ⟪J₁ x, y⟫ = -⟪x, J₁ y⟫) →
        (∀ x, J₀ (J₀ x) = -x) → (∀ x, J₁ (J₁ x) = -x) →
        (∀ x, J₀ (J₁ x) + J₁ (J₀ x) = 0) →
      4 ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ hn J₀ J₁ hs₀ hs₁ hq₀ hq₁ hanti
    rcases eq_or_ne n 0 with rfl | hn0
    · exact dvd_zero 4
    · have hpos : 0 < Module.finrank ℝ E := by omega
      have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      let b : Fin 4 → E := ![v, J₀ v, J₁ v, J₀ (J₁ v)]
      have h01 : ∀ x, J₁ (J₀ x) = -J₀ (J₁ x) := fun x ↦ eq_neg_of_add_eq_zero_right (hanti x)
      have hv_norm : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv
      have hi0 : ∀ x, ⟪x, J₀ x⟫ = 0 := fun x ↦ by
        have h := hs₀ x x; rw [real_inner_comm] at h; linarith
      have hi1 : ∀ x, ⟪x, J₁ x⟫ = 0 := fun x ↦ by
        have h := hs₁ x x; rw [real_inner_comm] at h; linarith
      have hnorm0 : ∀ x, ⟪J₀ x, J₀ x⟫ = ⟪x, x⟫ := fun x ↦ by
        rw [hs₀ x (J₀ x), hq₀ x, inner_neg_right, neg_neg]
      have hnorm1 : ∀ x, ⟪J₁ x, J₁ x⟫ = ⟪x, x⟫ := fun x ↦ by
        rw [hs₁ x (J₁ x), hq₁ x, inner_neg_right, neg_neg]
      have hJ0_J1 : ⟪J₀ v, J₁ v⟫ = 0 := by
        have h1 : ⟪J₀ v, J₁ v⟫ = -⟪v, J₀ (J₁ v)⟫ := hs₀ v (J₁ v)
        have h2 : ⟪J₁ v, J₀ v⟫ = -⟪v, J₁ (J₀ v)⟫ := hs₁ v (J₀ v)
        rw [h01 v, inner_neg_right, neg_neg, real_inner_comm] at h2
        linarith
      have horth : ∀ i j : Fin 4, i ≠ j → ⟪b i, b j⟫ = 0 := by
        have h03 : ⟪v, J₀ (J₁ v)⟫ = 0 := by
          have := hs₀ v (J₁ v); linarith [hJ0_J1]
        have h13 : ⟪J₀ v, J₀ (J₁ v)⟫ = 0 := by
          rw [hs₀ v (J₀ (J₁ v)), hq₀ (J₁ v), inner_neg_right, neg_neg, hi1 v]
        have h23 : ⟪J₁ v, J₀ (J₁ v)⟫ = 0 := by
          rw [← neg_eq_zero, ← inner_neg_right, ← h01 v, hs₁ v (J₁ (J₀ v)), hq₁ (J₀ v),
            inner_neg_right, neg_neg, hi0 v]
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [b, ne_eq, not_true_eq_false] at hij ⊢
        all_goals first
          | exact hi0 v | exact hi1 v | exact h03 | exact hJ0_J1 | exact h13 | exact h23
          | (rw [real_inner_comm]; first
              | exact hi0 v | exact hi1 v | exact h03 | exact hJ0_J1 | exact h13 | exact h23)
      have hb_norm : ∀ i : Fin 4, ⟪b i, b i⟫ = ⟪v, v⟫ := by
        intro i
        fin_cases i
        · rfl
        · exact hnorm0 v
        · exact hnorm1 v
        · dsimp [b]
          rw [hnorm0 (J₁ v), hnorm1 v]
      have hli : LinearIndependent ℝ b := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h := congrArg (fun w ↦ ⟪b i, w⟫) hg
        rw [inner_zero_right, inner_sum] at h
        have hsum : ∑ j : Fin 4, ⟪b i, g j • b j⟫ = g i * ⟪v, v⟫ := by
          rw [Finset.sum_eq_single i]
          · rw [real_inner_smul_right, hb_norm i]
          · intro j _ hji
            rw [real_inner_smul_right, horth i j hji.symm, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum] at h
        exact (mul_eq_zero.mp h).resolve_right hv_norm.ne'
      let U : Submodule ℝ E := Submodule.span ℝ (Set.range b)
      have hU_rank : Module.finrank ℝ U = 4 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hU_inv0 : ∀ x ∈ U, J₀ x ∈ U := by
        intro x hx
        refine Submodule.span_induction ?_ (by simp)
          (fun a c _ _ ha hc ↦ by rw [map_add]; exact U.add_mem ha hc)
          (fun c a _ ha ↦ by rw [map_smul]; exact U.smul_mem c ha) hx
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨1, rfl⟩
        · dsimp [b]; rw [hq₀ v]; exact U.neg_mem (Submodule.subset_span ⟨0, rfl⟩)
        · exact Submodule.subset_span ⟨3, rfl⟩
        · dsimp [b]; rw [hq₀ (J₁ v)]; exact U.neg_mem (Submodule.subset_span ⟨2, rfl⟩)
      have hU_inv1 : ∀ x ∈ U, J₁ x ∈ U := by
        intro x hx
        refine Submodule.span_induction ?_ (by simp)
          (fun a c _ _ ha hc ↦ by rw [map_add]; exact U.add_mem ha hc)
          (fun c a _ ha ↦ by rw [map_smul]; exact U.smul_mem c ha) hx
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨2, rfl⟩
        · dsimp [b]; rw [h01 v]; exact U.neg_mem (Submodule.subset_span ⟨3, rfl⟩)
        · dsimp [b]; rw [hq₁ v]; exact U.neg_mem (Submodule.subset_span ⟨0, rfl⟩)
        · dsimp [b]
          rw [h01 (J₁ v), hq₁ v, map_neg, neg_neg]
          exact Submodule.subset_span ⟨1, rfl⟩
      have hp0 := orthogonal_invariant_of_skew hs₀ hU_inv0
      have hp1 := orthogonal_invariant_of_skew hs₁ hU_inv1
      have hsum : Module.finrank ℝ U + Module.finrank ℝ Uᗮ = Module.finrank ℝ E :=
        Submodule.finrank_add_finrank_orthogonal U
      have hlt : Module.finrank ℝ Uᗮ < n := by omega
      have hdvd : 4 ∣ Module.finrank ℝ Uᗮ :=
        ih (Module.finrank ℝ Uᗮ) hlt rfl (J₀.restrict hp0) (J₁.restrict hp1)
          (fun x y ↦ hs₀ (x : E) (y : E)) (fun x y ↦ hs₁ (x : E) (y : E))
          (fun x ↦ Subtype.ext (hq₀ (x : E))) (fun x ↦ Subtype.ext (hq₁ (x : E)))
          (fun x ↦ Subtype.ext (hanti (x : E)))
      have heq : n = 4 + Module.finrank ℝ Uᗮ := by omega
      rw [heq]
      exact dvd_add (dvd_refl 4) hdvd

/-- Involution eigenspace splitting on an invariant submodule: if `P` is a linear involution on `U`
anticommuting with `Q` satisfying `Q² = -id` on `U`, then
`finrank U = 2 * finrank (U ⊓ ker(P - id))`. -/
private lemma finrank_eq_two_mul_inf_ker {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (P Q : E →ₗ[ℝ] E)
    (hPU : ∀ x ∈ U, P x ∈ U) (hQU : ∀ x ∈ U, Q x ∈ U)
    (hP : ∀ x, P (P x) = x) (hQ : ∀ x, Q (Q x) = -x) (hPQ : ∀ x, P (Q x) = -Q (P x)) :
    Module.finrank ℝ U = 2 * Module.finrank ℝ ↥(U ⊓ LinearMap.ker (P - LinearMap.id)) := by
  set Vp : Submodule ℝ E := U ⊓ LinearMap.ker (P - LinearMap.id)
  set Vm : Submodule ℝ E := U ⊓ LinearMap.ker (P + LinearMap.id)
  have hmem_Vp : ∀ x, x ∈ Vp ↔ x ∈ U ∧ P x = x := fun x ↦ by
    simp [Vp, sub_eq_zero]
  have hmem_Vm : ∀ x, x ∈ Vm ↔ x ∈ U ∧ P x = -x := fun x ↦ by
    simp [Vm, add_eq_zero_iff_eq_neg]
  have hinf : Vp ⊓ Vm = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have ⟨_, h1⟩ := (hmem_Vp x).mp hx.1
    have ⟨_, h2⟩ := (hmem_Vm x).mp hx.2
    have h2x : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      calc x + x = P x + x := by rw [h1]
        _ = -x + x := by rw [h2]
        _ = 0 := neg_add_cancel x
    exact (smul_eq_zero.mp h2x).resolve_left two_ne_zero
  have hsup : Vp ⊔ Vm = U := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ ?_
    have hxp : (2 : ℝ)⁻¹ • (x + P x) ∈ Vp := by
      rw [hmem_Vp]
      refine ⟨U.smul_mem _ (U.add_mem hx (hPU x hx)), ?_⟩
      rw [map_smul, map_add, hP x, add_comm]
    have hxm : (2 : ℝ)⁻¹ • (x - P x) ∈ Vm := by
      rw [hmem_Vm]
      refine ⟨U.smul_mem _ (U.sub_mem hx (hPU x hx)), ?_⟩
      rw [map_smul, map_sub, hP x, ← smul_neg, neg_sub]
    have hsum : (2 : ℝ)⁻¹ • (x + P x) + (2 : ℝ)⁻¹ • (x - P x) = x := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hxp hxm
  have heq_rank : Module.finrank ℝ Vp = Module.finrank ℝ Vm := by
    let e : Vp ≃ₗ[ℝ] Vm :=
      { toFun := fun x ↦ ⟨Q x, (hmem_Vm _).mpr ⟨hQU x ((hmem_Vp x).mp x.property).1, by
          rw [hPQ, ((hmem_Vp x).mp x.property).2]⟩⟩
        invFun := fun y ↦ ⟨-Q y, (hmem_Vp _).mpr ⟨U.neg_mem (hQU y
            ((hmem_Vm y).mp y.property).1), by
          rw [map_neg, hPQ, ((hmem_Vm y).mp y.property).2, map_neg, neg_neg]⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add Q (x : E) (y : E))
        map_smul' := fun c x ↦ Subtype.ext (map_smul Q c (x : E))
        left_inv := fun x ↦ Subtype.ext (by simp [hQ])
        right_inv := fun y ↦ Subtype.ext (by simp [hQ]) }
    exact e.finrank_eq
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq Vp Vm
  rw [hsup, hinf, finrank_bot, add_zero, ← heq_rank] at hfr
  omega

/-- Product of four operators `J a ∘ J b ∘ J c ∘ J d`. -/
private def prod4 {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (J : Fin k → E →ₗ[ℝ] E) (a b c d : Fin k) : E →ₗ[ℝ] E :=
  J a ∘ₗ J b ∘ₗ J c ∘ₗ J d

private lemma anticomm_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {J : Fin k → E →ₗ[ℝ] E} (hJ : TauCeti.IsHurwitzRadonFamily k J)
    {i j : Fin k} (hij : i ≠ j) (x : E) : J i (J j x) = -J j (J i x) :=
  eq_neg_of_add_eq_zero_left (hJ.anticomm hij x)

private lemma prod4_comm_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {J : Fin k → E →ₗ[ℝ] E} (hJ : TauCeti.IsHurwitzRadonFamily k J)
    {a b c d m : Fin k} (hma : m ≠ a) (hmb : m ≠ b) (hmc : m ≠ c) (hmd : m ≠ d) (x : E) :
    prod4 J a b c d (J m x) = J m (prod4 J a b c d x) := by
  simp only [prod4, LinearMap.comp_apply]
  rw [anticomm_swap hJ hmd.symm]; simp only [map_neg]
  rw [anticomm_swap hJ hmc.symm]; simp only [map_neg, neg_neg]
  rw [anticomm_swap hJ hmb.symm]; simp only [map_neg]
  rw [anticomm_swap hJ hma.symm]; simp only [neg_neg]

private lemma prod4_anticomm_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {J : Fin k → E →ₗ[ℝ] E} (hJ : TauCeti.IsHurwitzRadonFamily k J)
    {a b c d m : Fin k} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hm : m = a ∨ m = b ∨ m = c ∨ m = d) (x : E) :
    prod4 J a b c d (J m x) = -J m (prod4 J a b c d x) := by
  simp only [prod4, LinearMap.comp_apply]
  rcases hm with rfl | rfl | rfl | rfl
  · rw [anticomm_swap hJ had.symm]; simp only [map_neg]
    rw [anticomm_swap hJ hac.symm]; simp only [map_neg, neg_neg]
    rw [anticomm_swap hJ hab.symm]; simp only [map_neg]
  · rw [anticomm_swap hJ hbd.symm]; simp only [map_neg]
    rw [anticomm_swap hJ hbc.symm]; simp only [map_neg, neg_neg]
    rw [hJ.sq_eq_neg]; simp only [map_neg]
    rw [anticomm_swap hJ hab]; simp only [map_neg]
    rw [hJ.sq_eq_neg]; simp only [neg_neg]
  · rw [anticomm_swap hJ hcd.symm]; simp only [map_neg]
    rw [hJ.sq_eq_neg]; simp only [map_neg, neg_neg]
    rw [anticomm_swap hJ hbc]; simp only [map_neg]
    rw [anticomm_swap hJ hac]; simp only [map_neg, neg_neg]
    rw [hJ.sq_eq_neg]; simp only [neg_neg]
  · rw [hJ.sq_eq_neg]; simp only [map_neg]
    rw [anticomm_swap hJ hcd]; simp only [map_neg, neg_neg]
    rw [anticomm_swap hJ hbd]; simp only [map_neg]
    rw [anticomm_swap hJ had]; simp only [map_neg, neg_neg]
    rw [hJ.sq_eq_neg]

private lemma prod4_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {J : Fin k → E →ₗ[ℝ] E} (hJ : TauCeti.IsHurwitzRadonFamily k J)
    {a b c d : Fin k} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (x : E) :
    prod4 J a b c d (prod4 J a b c d x) = x := by
  simp only [prod4, LinearMap.comp_apply]
  rw [anticomm_swap hJ had.symm]; simp only [map_neg]
  rw [anticomm_swap hJ hac.symm]; simp only [map_neg, neg_neg]
  rw [anticomm_swap hJ hab.symm]; simp only [map_neg]
  rw [hJ.sq_eq_neg]; simp only [neg_neg]
  rw [anticomm_swap hJ hbd.symm]; simp only [map_neg]
  rw [anticomm_swap hJ hbc.symm]; simp only [map_neg, neg_neg]
  rw [hJ.sq_eq_neg]
  rw [anticomm_swap hJ hcd.symm]; simp only [map_neg, neg_neg]
  rw [hJ.sq_eq_neg]
  rw [hJ.sq_eq_neg, neg_neg]

/-- Hurwitz–Radon necessity: if a finite-dimensional real inner product space `E` admits a
Hurwitz–Radon family of size `k`, then `2 ^ adamsCliffordExp k ∣ Module.finrank ℝ E`. -/
theorem two_pow_adamsCliffordExp_dvd_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {J : Fin k → E →ₗ[ℝ] E}
    (hJ : TauCeti.IsHurwitzRadonFamily k J) :
    2 ^ TauCeti.adamsCliffordExp k ∣ Module.finrank ℝ E := by
  induction k using Nat.strong_induction_on generalizing E with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · by_cases hk1 : k = 1
      · subst hk1
        rw [TauCeti.adamsCliffordExp_one, pow_one]
        exact two_dvd_finrank_of_complex_struct (Module.finrank ℝ E) rfl (J 0)
          (hJ.skew_adjoint 0) (hJ.sq_eq_neg 0)
      · by_cases hk4 : k < 4
        · have hk2 : 2 ≤ k := by omega
          have hexp : TauCeti.adamsCliffordExp k = 2 := by
            interval_cases k <;> simp
          rw [hexp]
          let i0 : Fin k := ⟨0, by omega⟩
          let i1 : Fin k := ⟨1, by omega⟩
          have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
          exact four_dvd_finrank_of_quat_struct (Module.finrank ℝ E) rfl (J i0) (J i1)
            (hJ.skew_adjoint i0) (hJ.skew_adjoint i1) (hJ.sq_eq_neg i0) (hJ.sq_eq_neg i1)
            (hJ.anticomm h01)
        · by_cases hk8 : k < 8
          · have hexp : TauCeti.adamsCliffordExp k = 3 := by
              interval_cases k <;> simp
            rw [hexp]
            let i0 : Fin k := ⟨0, by omega⟩
            let i1 : Fin k := ⟨1, by omega⟩
            let i2 : Fin k := ⟨2, by omega⟩
            let i3 : Fin k := ⟨3, by omega⟩
            have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
            have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
            have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
            have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
            have h13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
            have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
            let P := prod4 J i0 i1 i2 i3
            have hPsq : ∀ x, P (P x) = x := prod4_sq hJ h01 h02 h03 h12 h13 h23
            have hP3 : ∀ x, P (J i3 x) = -J i3 (P x) :=
              prod4_anticomm_of_mem hJ h01 h02 h03 h12 h13 h23 (Or.inr (Or.inr (Or.inr rfl)))
            have hfr := finrank_eq_two_mul_inf_ker (⊤ : Submodule ℝ E) P (J i3)
              (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hPsq (hJ.sq_eq_neg i3) hP3
            rw [finrank_top, top_inf_eq] at hfr
            set Vp : Submodule ℝ E := LinearMap.ker (P - LinearMap.id)
            let K0 : E →ₗ[ℝ] E := J i0 ∘ₗ J i1
            let K1 : E →ₗ[ℝ] E := J i0 ∘ₗ J i2
            have hK0_comm : ∀ x, P (K0 x) = K0 (P x) := fun x ↦ by
              simp only [K0, LinearMap.comp_apply]
              rw [prod4_anticomm_of_mem hJ h01 h02 h03 h12 h13 h23 (Or.inl rfl),
                prod4_anticomm_of_mem hJ h01 h02 h03 h12 h13 h23 (Or.inr (Or.inl rfl)),
                map_neg, neg_neg]
            have hK1_comm : ∀ x, P (K1 x) = K1 (P x) := fun x ↦ by
              simp only [K1, LinearMap.comp_apply]
              rw [prod4_anticomm_of_mem hJ h01 h02 h03 h12 h13 h23 (Or.inl rfl),
                prod4_anticomm_of_mem hJ h01 h02 h03 h12 h13 h23
                  (Or.inr (Or.inr (Or.inl rfl))), map_neg, neg_neg]
            have hK0_inv : ∀ x ∈ Vp, K0 x ∈ Vp := fun x hx ↦ by
              simp only [Vp, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
                sub_eq_zero] at hx ⊢
              rw [hK0_comm, hx]
            have hK1_inv : ∀ x ∈ Vp, K1 x ∈ Vp := fun x hx ↦ by
              simp only [Vp, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
                sub_eq_zero] at hx ⊢
              rw [hK1_comm, hx]
            have h4 : 4 ∣ Module.finrank ℝ Vp :=
              four_dvd_finrank_of_quat_struct (Module.finrank ℝ Vp) rfl
                (K0.restrict hK0_inv) (K1.restrict hK1_inv)
                (fun x y ↦ by
                  change ⟪J i0 (J i1 x), (y : E)⟫ = -⟪(x : E), J i0 (J i1 y)⟫
                  rw [hJ.skew_adjoint i0, hJ.skew_adjoint i1, neg_neg,
                    anticomm_swap hJ h01.symm, inner_neg_right])
                (fun x y ↦ by
                  change ⟪J i0 (J i2 x), (y : E)⟫ = -⟪(x : E), J i0 (J i2 y)⟫
                  rw [hJ.skew_adjoint i0, hJ.skew_adjoint i2, neg_neg,
                    anticomm_swap hJ h02.symm, inner_neg_right])
                (fun x ↦ Subtype.ext (by
                  change J i0 (J i1 (J i0 (J i1 x))) = -(x : E)
                  rw [anticomm_swap hJ h01.symm, map_neg, hJ.sq_eq_neg i0, neg_neg,
                    hJ.sq_eq_neg i1]))
                (fun x ↦ Subtype.ext (by
                  change J i0 (J i2 (J i0 (J i2 x))) = -(x : E)
                  rw [anticomm_swap hJ h02.symm, map_neg, hJ.sq_eq_neg i0, neg_neg,
                    hJ.sq_eq_neg i2]))
                (fun x ↦ Subtype.ext (by
                  change J i0 (J i1 (J i0 (J i2 x))) + J i0 (J i2 (J i0 (J i1 x))) = 0
                  rw [anticomm_swap hJ h01.symm, map_neg, hJ.sq_eq_neg i0, neg_neg,
                    anticomm_swap hJ h02.symm, map_neg, hJ.sq_eq_neg i0, neg_neg,
                    hJ.anticomm h12]))
            rw [hfr]
            obtain ⟨m, hm⟩ := h4
            exact ⟨m, by omega⟩
          · -- k ≥ 8: split by 4 pairwise-commuting involutions P₁, P₂, P₃, P₄
            have hkge8 : 8 ≤ k := by omega
            let f : Fin 8 → Fin k := fun a ↦ ⟨a.val, by omega⟩
            have hf_ne : ∀ {a b : Fin 8}, a ≠ b → f a ≠ f b := by
              intro a b hab heq
              apply hab
              have hval := congrArg Fin.val heq
              exact Fin.ext hval
            let P1 := prod4 J (f 0) (f 1) (f 2) (f 3)
            let P2 := prod4 J (f 0) (f 1) (f 4) (f 5)
            let P3 := prod4 J (f 0) (f 2) (f 4) (f 6)
            let P1' := prod4 J (f 4) (f 5) (f 6) (f 7)
            let P4 := P1 ∘ₗ P1'
            have hP1_sq : ∀ x, P1 (P1 x) = x :=
              prod4_sq hJ (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
            have hP2_sq : ∀ x, P2 (P2 x) = x :=
              prod4_sq hJ (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
            have hP3_sq : ∀ x, P3 (P3 x) = x :=
              prod4_sq hJ (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
            have hP1'_sq : ∀ x, P1' (P1' x) = x :=
              prod4_sq hJ (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
            -- Helper: J (f m) commutes or anticommutes with P1, P2, P3, P1'
            have hP1_a : ∀ {m : Fin 8}, m ∈ ({0, 1, 2, 3} : Finset (Fin 8)) →
                ∀ x, P1 (J (f m) x) = -J (f m) (P1 x) := by
              intro m hm x
              fin_cases m <;> simp at hm
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inl rfl) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inl rfl)) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inr (Or.inl rfl))) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inr (Or.inr rfl))) x
            have hP1_c : ∀ {m : Fin k}, m ≠ f 0 → m ≠ f 1 → m ≠ f 2 → m ≠ f 3 →
                ∀ x, P1 (J m x) = J m (P1 x) :=
              fun h0 h1 h2 h3 ↦ prod4_comm_of_ne hJ h0 h1 h2 h3
            have hP2_a : ∀ {m : Fin 8}, m ∈ ({0, 1, 4, 5} : Finset (Fin 8)) →
                ∀ x, P2 (J (f m) x) = -J (f m) (P2 x) := by
              intro m hm x
              fin_cases m <;> simp at hm
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inl rfl) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inl rfl)) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inr (Or.inl rfl))) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inr (Or.inr rfl))) x
            have hP2_c : ∀ {m : Fin k}, m ≠ f 0 → m ≠ f 1 → m ≠ f 4 → m ≠ f 5 →
                ∀ x, P2 (J m x) = J m (P2 x) :=
              fun h0 h1 h4 h5 ↦ prod4_comm_of_ne hJ h0 h1 h4 h5
            have hP3_a : ∀ {m : Fin 8}, m ∈ ({0, 2, 4, 6} : Finset (Fin 8)) →
                ∀ x, P3 (J (f m) x) = -J (f m) (P3 x) := by
              intro m hm x
              fin_cases m <;> simp at hm
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inl rfl) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inl rfl)) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inr (Or.inl rfl))) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inr (Or.inr rfl))) x
            have hP3_c : ∀ {m : Fin k}, m ≠ f 0 → m ≠ f 2 → m ≠ f 4 → m ≠ f 6 →
                ∀ x, P3 (J m x) = J m (P3 x) :=
              fun h0 h2 h4 h6 ↦ prod4_comm_of_ne hJ h0 h2 h4 h6
            have hP1'_a : ∀ {m : Fin 8}, m ∈ ({4, 5, 6, 7} : Finset (Fin 8)) →
                ∀ x, P1' (J (f m) x) = -J (f m) (P1' x) := by
              intro m hm x
              fin_cases m <;> simp at hm
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inl rfl) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inl rfl)) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inr (Or.inl rfl))) x
              · exact prod4_anticomm_of_mem hJ (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (Or.inr (Or.inr (Or.inr rfl))) x
            have hP1'_c : ∀ {m : Fin k}, m ≠ f 4 → m ≠ f 5 → m ≠ f 6 → m ≠ f 7 →
                ∀ x, P1' (J m x) = J m (P1' x) :=
              fun h4 h5 h6 h7 ↦ prod4_comm_of_ne hJ h4 h5 h6 h7
            -- Pairwise commutation of P1, P2, P3, P1', P4
            have hP1_P2 : ∀ x, P1 (P2 x) = P2 (P1 x) := fun x ↦ by
              dsimp only [P2, prod4, LinearMap.comp_apply]
              rw [hP1_a (by decide), hP1_a (by decide), map_neg, neg_neg,
                hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)),
                hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide))]
            have hP1_P3 : ∀ x, P1 (P3 x) = P3 (P1 x) := fun x ↦ by
              dsimp only [P3, prod4, LinearMap.comp_apply]
              rw [hP1_a (by decide), hP1_a (by decide), map_neg, neg_neg,
                hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)),
                hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide))]
            have hP1_P1' : ∀ x, P1 (P1' x) = P1' (P1 x) := fun x ↦ by
              dsimp only [P1', prod4, LinearMap.comp_apply]
              rw [hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)),
                hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)),
                hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)),
                hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide))]
            have hP2_P3 : ∀ x, P2 (P3 x) = P3 (P2 x) := fun x ↦ by
              dsimp only [P3, prod4, LinearMap.comp_apply]
              rw [hP2_a (by decide),
                hP2_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)),
                hP2_a (by decide), map_neg, map_neg, neg_neg,
                hP2_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide))]
            have hP2_P1' : ∀ x, P2 (P1' x) = P1' (P2 x) := fun x ↦ by
              dsimp only [P1', prod4, LinearMap.comp_apply]
              rw [hP2_a (by decide), hP2_a (by decide), map_neg, neg_neg,
                hP2_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)),
                hP2_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide))]
            have hP3_P1' : ∀ x, P3 (P1' x) = P1' (P3 x) := fun x ↦ by
              dsimp only [P1', prod4, LinearMap.comp_apply]
              rw [hP3_a (by decide),
                hP3_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)),
                hP3_a (by decide), map_neg, map_neg, neg_neg,
                hP3_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide))]
            have hP4_sq : ∀ x, P4 (P4 x) = x := fun x ↦ by
              dsimp only [P4, LinearMap.comp_apply]
              rw [hP1_P1', hP1_sq, hP1'_sq]
            have hP1_P4 : ∀ x, P1 (P4 x) = P4 (P1 x) := fun x ↦ by
              dsimp only [P4, LinearMap.comp_apply]
              rw [hP1_P1']
            have hP2_P4 : ∀ x, P2 (P4 x) = P4 (P2 x) := fun x ↦ by
              dsimp only [P4, LinearMap.comp_apply]
              rw [← hP1_P2, hP2_P1']
            have hP3_P4 : ∀ x, P3 (P4 x) = P4 (P3 x) := fun x ↦ by
              dsimp only [P4, LinearMap.comp_apply]
              rw [← hP1_P3, hP3_P1']
            have hP4_J7 : ∀ x, P4 (J (f 7) x) = -J (f 7) (P4 x) := fun x ↦ by
              dsimp only [P4, LinearMap.comp_apply]
              rw [hP1'_a (by decide), map_neg,
                hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide))]
            -- Four nested eigenspaces U1 ≥ U2 ≥ U3 ≥ U4
            set U1 : Submodule ℝ E := ⊤ ⊓ LinearMap.ker (P1 - LinearMap.id)
            set U2 : Submodule ℝ E := U1 ⊓ LinearMap.ker (P2 - LinearMap.id)
            set U3 : Submodule ℝ E := U2 ⊓ LinearMap.ker (P3 - LinearMap.id)
            set U4 : Submodule ℝ E := U3 ⊓ LinearMap.ker (P4 - LinearMap.id)
            have hker : ∀ (A : E →ₗ[ℝ] E) (x : E),
                x ∈ LinearMap.ker (A - LinearMap.id) ↔ A x = x := fun A x ↦ by
              simp [sub_eq_zero]
            have hfr1 : Module.finrank ℝ E = 2 * Module.finrank ℝ U1 := by
              have h := finrank_eq_two_mul_inf_ker (⊤ : Submodule ℝ E) P1 (J (f 3))
                (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hP1_sq (hJ.sq_eq_neg (f 3))
                (hP1_a (by decide))
              simpa [U1] using h
            have hfr2 : Module.finrank ℝ U1 = 2 * Module.finrank ℝ U2 := by
              refine finrank_eq_two_mul_inf_ker U1 P2 (J (f 5)) ?_ ?_ hP2_sq (hJ.sq_eq_neg (f 5))
                (hP2_a (by decide))
              · intro x hx
                refine ⟨trivial, (hker P1 _).mpr ?_⟩
                rw [hP1_P2, (hker P1 x).mp hx.2]
              · intro x hx
                refine ⟨trivial, (hker P1 _).mpr ?_⟩
                rw [hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                  (hf_ne (by decide)), (hker P1 x).mp hx.2]
            have hfr3 : Module.finrank ℝ U2 = 2 * Module.finrank ℝ U3 := by
              refine finrank_eq_two_mul_inf_ker U2 P3 (J (f 6)) ?_ ?_ hP3_sq (hJ.sq_eq_neg (f 6))
                (hP3_a (by decide))
              · intro x hx
                refine ⟨⟨trivial, (hker P1 _).mpr ?_⟩, (hker P2 _).mpr ?_⟩
                · rw [hP1_P3, (hker P1 x).mp hx.1.2]
                · rw [hP2_P3, (hker P2 x).mp hx.2]
              · intro x hx
                refine ⟨⟨trivial, (hker P1 _).mpr ?_⟩, (hker P2 _).mpr ?_⟩
                · rw [hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                    (hf_ne (by decide)), (hker P1 x).mp hx.1.2]
                · rw [hP2_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                    (hf_ne (by decide)), (hker P2 x).mp hx.2]
            have hfr4 : Module.finrank ℝ U3 = 2 * Module.finrank ℝ U4 := by
              refine finrank_eq_two_mul_inf_ker U3 P4 (J (f 7)) ?_ ?_ hP4_sq (hJ.sq_eq_neg (f 7))
                hP4_J7
              · intro x hx
                refine ⟨⟨⟨trivial, (hker P1 _).mpr ?_⟩, (hker P2 _).mpr ?_⟩, (hker P3 _).mpr ?_⟩
                · rw [hP1_P4, (hker P1 x).mp hx.1.1.2]
                · rw [hP2_P4, (hker P2 x).mp hx.1.2]
                · rw [hP3_P4, (hker P3 x).mp hx.2]
              · intro x hx
                refine ⟨⟨⟨trivial, (hker P1 _).mpr ?_⟩, (hker P2 _).mpr ?_⟩, (hker P3 _).mpr ?_⟩
                · rw [hP1_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                    (hf_ne (by decide)), (hker P1 x).mp hx.1.1.2]
                · rw [hP2_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                    (hf_ne (by decide)), (hker P2 x).mp hx.1.2]
                · rw [hP3_c (hf_ne (by decide)) (hf_ne (by decide)) (hf_ne (by decide))
                    (hf_ne (by decide)), (hker P3 x).mp hx.2]
            -- Tail operators J 8, ..., J (k - 1) restrict to U4
            let tailIdx : Fin (k - 8) → Fin k := fun a ↦ ⟨a.val + 8, by omega⟩
            have htail_ne : ∀ (a : Fin (k - 8)) (b : Fin 8), tailIdx a ≠ f b := by
              intro a b heq
              have := congrArg Fin.val heq
              dsimp [tailIdx, f] at this
              omega
            have htail_inv : ∀ a : Fin (k - 8), ∀ x ∈ U4, J (tailIdx a) x ∈ U4 := by
              intro a x hx
              refine ⟨⟨⟨⟨trivial, (hker P1 _).mpr ?_⟩, (hker P2 _).mpr ?_⟩, (hker P3 _).mpr ?_⟩,
                (hker P4 _).mpr ?_⟩
              · rw [hP1_c (htail_ne a 0) (htail_ne a 1) (htail_ne a 2) (htail_ne a 3),
                  (hker P1 x).mp hx.1.1.1.2]
              · rw [hP2_c (htail_ne a 0) (htail_ne a 1) (htail_ne a 4) (htail_ne a 5),
                  (hker P2 x).mp hx.1.1.2]
              · rw [hP3_c (htail_ne a 0) (htail_ne a 2) (htail_ne a 4) (htail_ne a 6),
                  (hker P3 x).mp hx.1.2]
              · dsimp only [P4, LinearMap.comp_apply]
                rw [hP1'_c (htail_ne a 4) (htail_ne a 5) (htail_ne a 6) (htail_ne a 7),
                  hP1_c (htail_ne a 0) (htail_ne a 1) (htail_ne a 2) (htail_ne a 3)]
                exact congrArg (J (tailIdx a)) ((hker P4 x).mp hx.2)
            have htail_fam : TauCeti.IsHurwitzRadonFamily (k - 8) (fun a ↦ J (tailIdx a)) := by
              refine TauCeti.isHurwitzRadonFamily_iff.mpr
                ⟨fun a x y ↦ hJ.skew_adjoint (tailIdx a) x y,
                 fun a x ↦ hJ.sq_eq_neg (tailIdx a) x,
                 fun a b hab x ↦ hJ.anticomm (fun heq ↦ hab (by
                   ext; have := congrArg Fin.val heq; dsimp [tailIdx] at this; omega)) x⟩
            have hih : 2 ^ TauCeti.adamsCliffordExp (k - 8) ∣ Module.finrank ℝ U4 :=
              ih (k - 8) (by omega) (isHurwitzRadonFamily_restrict htail_fam U4 htail_inv)
            have hk_eq : k = (k - 8) + 8 := by omega
            have hexp : TauCeti.adamsCliffordExp k = TauCeti.adamsCliffordExp (k - 8) + 4 := by
              conv_lhs => rw [hk_eq]
              exact TauCeti.adamsCliffordExp_add_eight (k - 8)
            rw [hexp, pow_add, show (2 : ℕ) ^ 4 = 16 by decide, hfr1, hfr2, hfr3, hfr4]
            obtain ⟨q, hq⟩ := hih
            exact ⟨q, by rw [hq]; ring⟩

/-- Hurwitz–Radon necessity bound on the size of any Hurwitz–Radon family on a nontrivial
finite-dimensional real inner product space. -/
theorem radonHurwitz_ge_of_isHurwitzRadonFamily {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {J : Fin k → E →ₗ[ℝ] E}
    (hJ : TauCeti.IsHurwitzRadonFamily k J) (hn : 0 < Module.finrank ℝ E) :
    k < TauCeti.radonHurwitz (Module.finrank ℝ E) :=
  (TauCeti.two_pow_adamsCliffordExp_dvd_iff hn.ne' k).mp (two_pow_adamsCliffordExp_dvd_finrank hJ)

end Necessity

/-! ### Hurwitz–Radon sufficiency via Bott period-16 block-Kronecker doubling -/

section Sufficiency

private lemma reindex_mul {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix α α ℝ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private lemma reindex_neg {α β : Type*} (e : α ≃ β) (A : Matrix α α ℝ) :
    Matrix.reindex e e (-A) = -Matrix.reindex e e A := by
  ext i j; simp [Matrix.reindex_apply]

private lemma reindex_add {α β : Type*} (e : α ≃ β) (A B : Matrix α α ℝ) :
    Matrix.reindex e e (A + B) = Matrix.reindex e e A + Matrix.reindex e e B := by
  ext i j; simp [Matrix.reindex_apply]

private lemma reindex_zero {α β : Type*} (e : α ≃ β) :
    Matrix.reindex e e (0 : Matrix α α ℝ) = 0 := by
  ext i j; simp [Matrix.reindex_apply]

private lemma reindex_one {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℝ) = 1 := by
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma neg_kronecker {l m n p : Type*} (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply]

private lemma kronecker_neg {l m n p : Type*} (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply]

/-- Reindexing a Hurwitz–Radon matrix family by an equivalence preserves the Hurwitz–Radon
relations. -/
private lemma isHRMatrixFamily_reindex {k : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {M : Fin k → Matrix α α ℝ}
    (h1 : ∀ i, (M i)ᵀ = -M i) (h2 : ∀ i, M i * M i = -1)
    (h3 : ∀ i j, i ≠ j → M i * M j + M j * M i = 0) :
    (∀ i, (Matrix.reindex e e (M i))ᵀ = -Matrix.reindex e e (M i)) ∧
      (∀ i, Matrix.reindex e e (M i) * Matrix.reindex e e (M i) = -1) ∧
      (∀ i j, i ≠ j →
        Matrix.reindex e e (M i) * Matrix.reindex e e (M j) +
          Matrix.reindex e e (M j) * Matrix.reindex e e (M i) = 0) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Matrix.transpose_reindex, h1 i, reindex_neg]
  · rw [← reindex_mul, h2 i, reindex_neg, reindex_one]
  · rw [← reindex_mul, ← reindex_mul, ← reindex_add, h3 i j hij, reindex_zero]

/-- Scaling the dimension by any positive factor `d`: tensoring with `I_d` lifts a Hurwitz–Radon
matrix family on `ℝ^m` to one of the same size on `ℝ^(d * m)`. -/
private lemma exists_isHRMatrixFamily_mul_left {k m : ℕ} (d : ℕ)
    (h : ∃ M : Fin k → Matrix (Fin m) (Fin m) ℝ, IsHRMatrixFamily k m M) :
    ∃ N : Fin k → Matrix (Fin (d * m)) (Fin (d * m)) ℝ, IsHRMatrixFamily k (d * m) N := by
  obtain ⟨M, hM⟩ := h
  refine ⟨fun i ↦ Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ M i), ?_⟩
  refine isHRMatrixFamily_reindex finProdFinEquiv (fun i ↦ ?_) (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, hM.1 i, kronecker_neg]
  · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hM.2.1 i, kronecker_neg,
      Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.kronecker_add, hM.2.2 i j hij, Matrix.kronecker_zero]

/-- Bott period-16 doubling: a size-`k` Hurwitz–Radon matrix family on `ℝ^m` yields a
size-`(k + 8)` Hurwitz–Radon matrix family on `ℝ^(16 * m)`. -/
private lemma exists_isHRMatrixFamily_sixteen_mul {k m : ℕ}
    (h : ∃ K : Fin k → Matrix (Fin m) (Fin m) ℝ, IsHRMatrixFamily k m K) :
    ∃ L : Fin (k + 8) → Matrix (Fin (16 * m)) (Fin (16 * m)) ℝ,
      IsHRMatrixFamily (k + 8) (16 * m) L := by
  obtain ⟨K, hK⟩ := h
  let O : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ :=
    fun i ↦ euclideanLinToMatrix (TauCeti.octonionHurwitzRadonFamily i)
  have hO : IsHRMatrixFamily 7 8 O :=
    isHRMatrixFamily_of_isHurwitzRadonFamily TauCeti.isHurwitzRadonFamily_octonion
  let Ab : Fin 8 → Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ := fun a ↦
    if ha : a.val < 7 then Matrix.fromBlocks (O ⟨a.val, ha⟩) 0 0 (-O ⟨a.val, ha⟩)
    else Matrix.fromBlocks 0 1 (-1) 0
  let Sb : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ := Matrix.fromBlocks 0 1 1 0
  have hSb_sym : Sbᵀ = Sb := by
    simp [Sb, Matrix.fromBlocks_transpose]
  have hSb_sq : Sb * Sb = 1 := by
    simp [Sb, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hAb_skew : ∀ a, (Ab a)ᵀ = -Ab a := by
    intro a
    dsimp only [Ab]
    split_ifs with ha
    · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hO.1]
    · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  have hAb_sq : ∀ a, Ab a * Ab a = -1 := by
    intro a
    dsimp only [Ab]
    split_ifs with ha
    · simp [Matrix.fromBlocks_multiply, hO.2.1, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
    · simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  have hAb_anti : ∀ a b, a ≠ b → Ab a * Ab b + Ab b * Ab a = 0 := by
    intro a b hab
    dsimp only [Ab]
    split_ifs with ha hb
    · have hne : (⟨a.val, ha⟩ : Fin 7) ≠ ⟨b.val, hb⟩ := fun heq ↦ by
        have hval := congrArg Fin.val heq
        exact hab (Fin.ext hval)
      have h0 := hO.2.2 ⟨a.val, ha⟩ ⟨b.val, hb⟩ hne
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, h0, ← Matrix.fromBlocks_zero]
    · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero]
    · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero]
    · exact absurd (Fin.ext (by omega)) hab
  have hSb_anti : ∀ a, Sb * Ab a + Ab a * Sb = 0 := by
    intro a
    dsimp only [Sb, Ab]
    split_ifs with ha
    · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero]
    · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero]
  let e16 : Fin 8 ⊕ Fin 8 ≃ Fin 16 := finSumFinEquiv
  let A : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ := fun a ↦ Matrix.reindex e16 e16 (Ab a)
  let S : Matrix (Fin 16) (Fin 16) ℝ := Matrix.reindex e16 e16 Sb
  have hA : IsHRMatrixFamily 8 16 A := isHRMatrixFamily_reindex e16 hAb_skew hAb_sq hAb_anti
  have hS_sym : Sᵀ = S := by rw [Matrix.transpose_reindex, hSb_sym]
  have hS_sq : S * S = 1 := by rw [← reindex_mul, hSb_sq, reindex_one]
  have hS_anti : ∀ a, S * A a + A a * S = 0 := fun a ↦ by
    rw [← reindex_mul, ← reindex_mul, ← reindex_add, hSb_anti a, reindex_zero]
  let Lb : Fin (k + 8) → Matrix (Fin 16 × Fin m) (Fin 16 × Fin m) ℝ := fun i ↦
    if hi : i.val < 8 then A ⟨i.val, hi⟩ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)
    else S ⊗ₖ K ⟨i.val - 8, by omega⟩
  refine ⟨fun i ↦ Matrix.reindex finProdFinEquiv finProdFinEquiv (Lb i), ?_⟩
  refine isHRMatrixFamily_reindex finProdFinEquiv (fun i ↦ ?_) (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · dsimp only [Lb]
    split_ifs with hi
    · rw [← Matrix.kroneckerMap_transpose, hA.1, Matrix.transpose_one, neg_kronecker]
    · rw [← Matrix.kroneckerMap_transpose, hS_sym, hK.1, kronecker_neg]
  · dsimp only [Lb]
    split_ifs with hi
    · rw [← Matrix.mul_kronecker_mul, hA.2.1, Matrix.one_mul, neg_kronecker,
        Matrix.one_kronecker_one]
    · rw [← Matrix.mul_kronecker_mul, hS_sq, hK.2.1, kronecker_neg,
        Matrix.one_kronecker_one]
  · dsimp only [Lb]
    split_ifs with hi hj
    · have hne : (⟨i.val, hi⟩ : Fin 8) ≠ ⟨j.val, hj⟩ := fun heq ↦ by
        have hval := congrArg Fin.val heq
        exact hij (Fin.ext hval)
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← Matrix.add_kronecker, hA.2.2 _ _ hne, Matrix.zero_kronecker]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.add_kronecker, add_comm, hS_anti, Matrix.zero_kronecker]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.add_kronecker, hS_anti, Matrix.zero_kronecker]
    · have hne : (⟨i.val - 8, by omega⟩ : Fin k) ≠ ⟨j.val - 8, by omega⟩ := fun heq ↦
        hij (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hS_sq,
        ← Matrix.kronecker_add, hK.2.2 _ _ hne, Matrix.kronecker_zero]

/-- Existence of a maximal Hurwitz–Radon matrix family of size `radonHurwitzOfVal b - 1` on
`ℝ^(2 ^ b)`. -/
private lemma exists_isHRMatrixFamily_two_pow :
    ∀ b : ℕ, ∃ M : Fin (TauCeti.radonHurwitzOfVal b - 1) → Matrix (Fin (2 ^ b)) (Fin (2 ^ b)) ℝ,
      IsHRMatrixFamily (TauCeti.radonHurwitzOfVal b - 1) (2 ^ b) M := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b < 4
    · interval_cases b
      · rw [TauCeti.radonHurwitzOfVal_zero]
        exact ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
      · rw [TauCeti.radonHurwitzOfVal_one]
        exact ⟨_, isHRMatrixFamily_of_isHurwitzRadonFamily TauCeti.isHurwitzRadonFamily_complex⟩
      · rw [TauCeti.radonHurwitzOfVal_two]
        exact ⟨_, isHRMatrixFamily_of_isHurwitzRadonFamily TauCeti.isHurwitzRadonFamily_quaternion⟩
      · rw [TauCeti.radonHurwitzOfVal_three]
        exact ⟨_, isHRMatrixFamily_of_isHurwitzRadonFamily TauCeti.isHurwitzRadonFamily_octonion⟩
    · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hb)
      have hrec : TauCeti.radonHurwitzOfVal (4 + b') - 1 =
          (TauCeti.radonHurwitzOfVal b' - 1) + 8 := by
        rw [Nat.add_comm 4 b', TauCeti.radonHurwitzOfVal_add_four]
        have hpos := TauCeti.radonHurwitzOfVal_pos b'
        omega
      have hpow : 2 ^ (4 + b') = 16 * 2 ^ b' := by
        rw [pow_add]
        norm_num
      rw [hrec, hpow]
      exact exists_isHRMatrixFamily_sixteen_mul (ih b' (by omega))

/-- Hurwitz–Radon sufficiency: for any `0 < n` and `k < TauCeti.radonHurwitz n`, there exists a
Hurwitz–Radon family of `k` linear operators on `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_isHurwitzRadonFamily_of_lt_radonHurwitz {n k : ℕ} (hn : 0 < n)
    (hk : k < TauCeti.radonHurwitz n) :
    ∃ J : Fin k → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      TauCeti.IsHurwitzRadonFamily k J := by
  set b := padicValNat 2 n
  have hdvd : 2 ^ b ∣ n := by
    rw [show b = multiplicity 2 n from Nat.padicValNat_def]
    exact pow_multiplicity_dvd 2 n
  obtain ⟨d, hd⟩ := hdvd
  have hmul : d * 2 ^ b = n := by rw [Nat.mul_comm, ← hd]
  have hrh : TauCeti.radonHurwitz n = TauCeti.radonHurwitzOfVal b :=
    TauCeti.radonHurwitz_of_ne_zero hn.ne'
  have hex : ∃ M : Fin (TauCeti.radonHurwitzOfVal b - 1) → Matrix (Fin n) (Fin n) ℝ,
      IsHRMatrixFamily (TauCeti.radonHurwitzOfVal b - 1) n M := by
    rw [← hmul]
    exact exists_isHRMatrixFamily_mul_left d (exists_isHRMatrixFamily_two_pow b)
  obtain ⟨M, hM⟩ := hex
  have hle : k ≤ TauCeti.radonHurwitzOfVal b - 1 := by omega
  let N : Fin k → Matrix (Fin n) (Fin n) ℝ := fun i ↦ M (Fin.castLE hle i)
  have hN : IsHRMatrixFamily k n N :=
    ⟨fun i ↦ hM.1 _, fun i ↦ hM.2.1 _,
     fun i j hij ↦ hM.2.2 _ _ (fun h ↦ hij (Fin.castLE_injective hle h))⟩
  exact ⟨fun i ↦ matrixToEuclideanLin (N i), isHurwitzRadonFamily_of_isHRMatrixFamily hN⟩

end Sufficiency

/-! ### Main Hurwitz–Radon theorems -/

section MainTheorems

/-- The Hurwitz–Radon theorem: for `0 < r` and `0 < n`, there exists a real bilinear
sum-of-squares formula of size `(r, n, n)` if and only if `r ≤ TauCeti.radonHurwitz n`. -/
theorem isHurwitzAdmissible_self_iff {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    IsHurwitzAdmissible r n n ↔ r ≤ TauCeti.radonHurwitz n := by
  rw [isHurwitzAdmissible_self_iff_exists_hurwitzRadonFamily hr]
  constructor
  · rintro ⟨J, hJ⟩
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have hlt := radonHurwitz_ge_of_isHurwitzRadonFamily hJ (hfin.symm ▸ hn)
    rw [hfin] at hlt
    omega
  · intro hle
    exact exists_isHurwitzRadonFamily_of_lt_radonHurwitz hn (by omega)

/-- Hurwitz's `1, 2, 4, 8` theorem: for `0 < n`, there exists a real bilinear sum-of-squares
composition formula of size `(n, n, n)` if and only if `n ∈ {1, 2, 4, 8}`. -/
theorem isHurwitzAdmissible_triple_eq_iff {n : ℕ} (hn : 0 < n) :
    IsHurwitzAdmissible n n n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  rw [isHurwitzAdmissible_self_iff hn hn, ← TauCeti.radonHurwitz_eq_self_iff hn.ne']
  exact ⟨fun h ↦ le_antisymm (TauCeti.radonHurwitz_le_self n) h, fun h ↦ h.ge⟩

end MainTheorems

end HurwitzRadon

end
