/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.Optimization.NonlinearProgramming.LagrangeNewton.KKTEnvelope

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Lower-Trapezoidal LQ Factorizations and Equality-Constrained Minimum-Norm Quadratic Steps

This module develops rectangular lower-trapezoidal and unitary-row matrix predicates, full and
full-row-rank LQ factorizations derived from Householder QR (`Matrix.exists_qr_factorization`),
normal-equation and economy LQ formulas for equality-constrained strongly convex quadratic-linear
minimization via `Optimization.IsEqKKTPoint`, and single-hyperplane constrained quadratic
programming.

## Main declarations

* `Matrix.IsLowerTrapezoidal`, `Matrix.isLowerTrapezoidal_def`, `Matrix.isLowerTrapezoidal_iff`,
  `Matrix.isLowerTrapezoidal_iff_isLowerTriangular`, `Matrix.isLowerTrapezoidal_conjTranspose_iff`,
  `Matrix.IsUnitaryRows`, `Matrix.isUnitaryRows_def`, `Matrix.isUnitaryRows_iff`,
  `Matrix.isUnitaryRows_iff_conjTranspose_isUnitaryCols`,
  `Matrix.IsUnitaryRows.norm_toLp_conjTranspose_mulVec`: rectangular lower-trapezoidal and
  unitary-row predicates, duality with upper-trapezoidal and unitary-column matrices, and
  Euclidean norm preservation.
* `Matrix.exists_lq_factorization`, `Matrix.exists_full_row_rank_lq_factorization`: rectangular
  LQ factorization `A = L * Q` with `L` lower trapezoidal and nonnegative diagonal, and full
  row-rank LQ factorization `A = L₁ * Q₁` with invertible positive-diagonal lower-triangular `L₁`
  and complementary orthonormal row blocks `Q₁`, `Q₂` spanning `(ker A)ᗮ` and `ker A`.
* `Optimization.posDef_mul_transpose_of_rank_eq`, `Optimization.isUnit_mul_transpose_of_rank_eq`,
  `Optimization.normalEqMinNormStep`, `Optimization.normalEqMinNormStep_def`,
  `Optimization.normalEqNullProjStep`, `Optimization.normalEqNullProjStep_def`,
  `Optimization.inner_normalEqMinNormStep_normalEqNullProjStep`,
  `Optimization.toEuclideanLin_normalEqNullProjStep`,
  `Optimization.strongConvexOn_quadLinear`, `Optimization.isEqKKTPoint_quadLinear`,
  `Optimization.existsUnique_isEqKKTPoint_quadLinear`,
  `Optimization.isMinOn_quadLinear_eqFeasibleSet_iff`: Gram positive definiteness, orthogonal
  decomposition into normal-equation minimum-norm and nullspace-projected steps, and unique KKT
  and global minimization characterization.
* `Optimization.mul_transpose_eq_of_eq_mul_isUnitaryRows`, `Optimization.normalEqMinNormStep_eq_lq`,
  `Optimization.normalEqNullProjStep_eq_lq`: economy LQ simplifications of the normal-equation
  minimum-norm and nullspace-projected steps.
* `Optimization.hyperplaneMinNormStep`, `Optimization.hyperplaneMinNormStep_def`,
  `Optimization.hyperplaneNullProjStep`, `Optimization.hyperplaneNullProjStep_def`,
  `Optimization.inner_hyperplaneMinNormStep_hyperplaneNullProjStep`,
  `Optimization.isEqKKTPoint_quadLinear_hyperplane`,
  `Optimization.existsUnique_isEqKKTPoint_quadLinear_hyperplane`,
  `Optimization.isMinOn_quadLinear_hyperplane_iff`: single-hyperplane constrained quadratic
  minimization solver and orthogonality.
* `Optimization.exists_full_row_rank_lq_kkt_fin_two_three_witness`,
  `Optimization.rank_deficient_lq_kkt_fin_two_three_witness`,
  `Optimization.hyperplane_qp_fin_three_witness`: explicit `2 × 3` full-row-rank LQ + KKT
  witness, rank-deficient negative witness, and `Fin 3` hyperplane positive/negative witnesses.

## References

* Arkadijs Slobodkins, Johannes Tausch, *A Node Elimination Algorithm for Cubature of
  High-Dimensional Polytopes*, arXiv:2207.10737 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Lower-trapezoidal and unitary-row predicates -/

section LowerTrapezoidal

variable {m n : ℕ} {R : Type*}

/-- A rectangular matrix `A : Matrix (Fin m) (Fin n) R` is *lower trapezoidal* if `A i j = 0`
whenever `(i : ℕ) < (j : ℕ)`. -/
def IsLowerTrapezoidal [Zero R] (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃i : Fin m⦄ ⦃j : Fin n⦄, (i : ℕ) < (j : ℕ) → A i j = 0

/-- Definitional unfolding of `Matrix.IsLowerTrapezoidal`. -/
theorem isLowerTrapezoidal_def [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    A.IsLowerTrapezoidal ↔ ∀ ⦃i : Fin m⦄ ⦃j : Fin n⦄, (i : ℕ) < (j : ℕ) → A i j = 0 := by rfl

/-- Simplification characterization of `Matrix.IsLowerTrapezoidal`. -/
@[simp, grind =]
theorem isLowerTrapezoidal_iff [Zero R] {A : Matrix (Fin m) (Fin n) R} :
    A.IsLowerTrapezoidal ↔ ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) < (j : ℕ) → A i j = 0 := by rfl

/-- For square `Fin n × Fin n` matrices, `Matrix.IsLowerTrapezoidal` coincides with
`Matrix.IsLowerTriangular`. -/
theorem isLowerTrapezoidal_iff_isLowerTriangular [Zero R] {A : Matrix (Fin n) (Fin n) R} :
    A.IsLowerTrapezoidal ↔ A.IsLowerTriangular := by rfl

/-- The zero matrix is lower trapezoidal. -/
theorem isLowerTrapezoidal_zero [Zero R] : (0 : Matrix (Fin m) (Fin n) R).IsLowerTrapezoidal :=
  fun _ _ _ ↦ rfl

/-- The identity matrix is lower trapezoidal. -/
theorem isLowerTrapezoidal_one [Zero R] [One R] :
    (1 : Matrix (Fin n) (Fin n) R).IsLowerTrapezoidal :=
  isLowerTrapezoidal_iff_isLowerTriangular.mpr blockTriangular_one

/-- Conjugate transposition turns upper-trapezoidal matrices into lower-trapezoidal matrices. -/
theorem isLowerTrapezoidal_conjTranspose_iff [AddMonoid R] [StarAddMonoid R]
    {A : Matrix (Fin m) (Fin n) R} :
    Aᴴ.IsLowerTrapezoidal ↔ A.IsUpperTrapezoidal := by
  rw [isLowerTrapezoidal_iff, isUpperTrapezoidal_iff]
  refine ⟨fun h i j hji ↦ ?_, fun h j i hji ↦ ?_⟩
  · simpa using h j i hji
  · simp [h i j hji]

/-- Conjugate transposition turns lower-trapezoidal matrices into upper-trapezoidal matrices. -/
theorem isUpperTrapezoidal_conjTranspose_iff [AddMonoid R] [StarAddMonoid R]
    {A : Matrix (Fin m) (Fin n) R} :
    Aᴴ.IsUpperTrapezoidal ↔ A.IsLowerTrapezoidal := by
  rw [isUpperTrapezoidal_iff, isLowerTrapezoidal_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h j i hij ↦ ?_⟩
  · simpa using h j i hij
  · simp [h i j hij]

end LowerTrapezoidal

section IsUnitaryRowsSemiring

variable {m n p 𝕜 : Type*} [Fintype n] [Semiring 𝕜] [StarRing 𝕜]

/-- A rectangular matrix `Q : Matrix m n 𝕜` has *unitary* (orthonormal) rows if `Q * Qᴴ = 1`. -/
def IsUnitaryRows [DecidableEq m] (Q : Matrix m n 𝕜) : Prop := Q * Qᴴ = 1

/-- Definitional unfolding of `Matrix.IsUnitaryRows`. -/
theorem isUnitaryRows_def [DecidableEq m] (Q : Matrix m n 𝕜) :
    Q.IsUnitaryRows ↔ Q * Qᴴ = 1 := by rfl

/-- Simplification characterization of `Matrix.IsUnitaryRows`. -/
@[simp, grind =]
theorem isUnitaryRows_iff [DecidableEq m] {Q : Matrix m n 𝕜} :
    Q.IsUnitaryRows ↔ Q * Qᴴ = 1 := by rfl

/-- A matrix has unitary rows if and only if its conjugate transpose has unitary columns. -/
theorem isUnitaryRows_iff_conjTranspose_isUnitaryCols [DecidableEq m] (Q : Matrix m n 𝕜) :
    Q.IsUnitaryRows ↔ Qᴴ.IsUnitaryCols := by
  rw [isUnitaryRows_iff, isUnitaryCols_iff, conjTranspose_conjTranspose]

/-- The identity matrix has unitary rows. -/
theorem isUnitaryRows_one [DecidableEq n] : (1 : Matrix n n 𝕜).IsUnitaryRows := by simp

/-- Unitary-row matrices are closed under matrix multiplication. -/
theorem IsUnitaryRows.mul [Fintype p] [DecidableEq m] [DecidableEq n]
    {Q₁ : Matrix m n 𝕜} {Q₂ : Matrix n p 𝕜}
    (h₁ : Q₁.IsUnitaryRows) (h₂ : Q₂.IsUnitaryRows) : (Q₁ * Q₂).IsUnitaryRows := by
  rw [isUnitaryRows_iff, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Q₁ Q₂ Q₂ᴴ,
    isUnitaryRows_iff.mp h₂, Matrix.mul_one, isUnitaryRows_iff.mp h₁]

/-- If `Q` has unitary rows, then `Q.mulVec` is surjective with right inverse `Qᴴ.mulVec`. -/
theorem IsUnitaryRows.mulVec_surjective [Finite m] [DecidableEq m] {Q : Matrix m n 𝕜}
    (hQ : Q.IsUnitaryRows) : Function.Surjective Q.mulVec := fun y ↦ by
  let : Fintype m := Fintype.ofFinite m
  exact ⟨Qᴴ *ᵥ y, by rw [mulVec_mulVec, isUnitaryRows_iff.mp hQ, one_mulVec]⟩

end IsUnitaryRowsSemiring

section IsUnitaryRowsComm

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- If `Q` has unitary rows, right-multiplying row vectors by `Q` is injective. -/
theorem IsUnitaryRows.vecMul_injective [Semiring 𝕜] [StarRing 𝕜] {Q : Matrix m n 𝕜}
    (hQ : Q.IsUnitaryRows) : Function.Injective Q.vecMul := fun x y hxy ↦ by
  have hxy' : x ᵥ* Q = y ᵥ* Q := hxy
  have hmul : (x ᵥ* Q) ᵥ* Qᴴ = (y ᵥ* Q) ᵥ* Qᴴ := congrArg (· ᵥ* Qᴴ) hxy'
  simpa only [vecMul_vecMul, isUnitaryRows_iff.mp hQ, vecMul_one] using hmul

/-- A square matrix in `unitaryGroup m 𝕜` has unitary rows. -/
theorem IsUnitaryRows.of_mem_unitaryGroup [CommRing 𝕜] [StarRing 𝕜]
    {Q : Matrix m m 𝕜} (hQ : Q ∈ unitaryGroup m 𝕜) : Q.IsUnitaryRows := by
  rwa [isUnitaryRows_iff, ← star_eq_conjTranspose, ← mem_unitaryGroup_iff]

/-- Over a field with star ring structure, `Q.IsUnitaryRows` implies `Q.rank = Fintype.card m`. -/
theorem IsUnitaryRows.rank_eq_card [Field 𝕜] [StarRing 𝕜]
    {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryRows) : Q.rank = Fintype.card m := by
  rw [← rank_conjTranspose_of_field]
  exact ((isUnitaryRows_iff_conjTranspose_isUnitaryCols Q).mp hQ).rank_eq_card

end IsUnitaryRowsComm

section IsUnitaryNorm

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma toLp_inner_eq_star_dotProduct {p : Type*} [Fintype p] (a b : p → 𝕜) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_𝕜 = star a ⬝ᵥ b := by
  rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]

private lemma isUnitaryCols_inner_toLp_mulVec [DecidableEq n] {U : Matrix m n 𝕜}
    (hU : U.IsUnitaryCols) (x y : n → 𝕜) :
    ⟪WithLp.toLp 2 (U *ᵥ x), WithLp.toLp 2 (U *ᵥ y)⟫_𝕜 =
      ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_𝕜 := by
  rw [toLp_inner_eq_star_dotProduct, toLp_inner_eq_star_dotProduct, star_mulVec, dotProduct_mulVec,
    vecMul_vecMul, isUnitaryCols_iff.mp hU, vecMul_one]

private lemma isUnitaryCols_norm_toLp_mulVec [DecidableEq n] {U : Matrix m n 𝕜}
    (hU : U.IsUnitaryCols) (y : n → 𝕜) :
    ‖WithLp.toLp 2 (U *ᵥ y)‖ = ‖WithLp.toLp 2 y‖ := by
  have hsq : ((‖WithLp.toLp 2 (U *ᵥ y)‖ ^ 2 : ℝ) : 𝕜) = ((‖WithLp.toLp 2 y‖ ^ 2 : ℝ) : 𝕜) := by
    push_cast
    rw [← @inner_self_eq_norm_sq_to_K 𝕜, ← @inner_self_eq_norm_sq_to_K 𝕜,
      isUnitaryCols_inner_toLp_mulVec hU y y]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_injective hsq)

/-- A matrix with unitary rows preserves the Euclidean `ℓ²` norm under `Qᴴ *ᵥ ·`. -/
theorem IsUnitaryRows.norm_toLp_conjTranspose_mulVec [DecidableEq m]
    {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryRows) (y : m → 𝕜) :
    ‖WithLp.toLp 2 (Qᴴ *ᵥ y)‖ = ‖WithLp.toLp 2 y‖ :=
  isUnitaryCols_norm_toLp_mulVec ((isUnitaryRows_iff_conjTranspose_isUnitaryCols Q).mp hQ) y

end IsUnitaryNorm

/-! ### 2. Rectangular and full-row-rank LQ factorizations -/

section LQFactorizations

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Full rectangular LQ factorization**: every matrix `A : Matrix (Fin m) (Fin n) 𝕜` over `ℝ` or
`ℂ` factors as `A = L * Q` with `L` lower trapezoidal having nonnegative real diagonal entries
(`0 ≤ L i j` whenever `(i : ℕ) = (j : ℕ)`) and `Q ∈ unitaryGroup (Fin n) 𝕜`. -/
theorem exists_lq_factorization {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ L : Matrix (Fin m) (Fin n) 𝕜, ∃ Q ∈ unitaryGroup (Fin n) 𝕜,
      L.IsLowerTrapezoidal ∧
      (∀ i : Fin m, ∀ j : Fin n, (i : ℕ) = (j : ℕ) → 0 ≤ L i j) ∧ A = L * Q := by
  obtain ⟨U, hU, R, hR_trap, hR_diag, hAt⟩ := exists_qr_factorization Aᴴ
  refine ⟨Rᴴ, Uᴴ, Unitary.star_mem hU, isLowerTrapezoidal_conjTranspose_iff.mpr hR_trap,
    fun i j hij ↦ ?_, ?_⟩
  · simp only [conjTranspose_apply, star_nonneg_iff]
    exact hR_diag j i hij.symm
  · calc A = (Aᴴ)ᴴ := (conjTranspose_conjTranspose A).symm
      _ = (U * R)ᴴ := by rw [hAt]
      _ = Rᴴ * Uᴴ := conjTranspose_mul U R

/-- **Full-row-rank LQ factorization**: when `m ≤ n` and `A : Matrix (Fin m) (Fin n) 𝕜` has full
row rank `A.rank = m`, `A` factors as `A = L₁ * Q₁` where `L₁` is invertible lower triangular with
strictly positive diagonal, `Q₁` and `Q₂` have unitary rows satisfying `Q₁ * Q₂ᴴ = 0`,
`Q₁ᴴ * Q₁ + Q₂ᴴ * Q₂ = 1`, `A * Q₂ᴴ = 0`, `ker A = range Q₂ᴴ`, and `Q₂ᴴ` is isometric on
`ℓ²`. -/
theorem exists_full_row_rank_lq_factorization {m n : ℕ} (hmn : m ≤ n)
    {A : Matrix (Fin m) (Fin n) 𝕜} (hrank : A.rank = m) :
    ∃ (L₁ : Matrix (Fin m) (Fin m) 𝕜) (Q₁ : Matrix (Fin m) (Fin n) 𝕜)
      (Q₂ : Matrix (Fin (n - m)) (Fin n) 𝕜),
      L₁.IsLowerTriangular ∧ (∀ i : Fin m, 0 < L₁ i i) ∧ IsUnit L₁ ∧
      Q₁.IsUnitaryRows ∧ Q₂.IsUnitaryRows ∧
      Q₁ * Q₂ᴴ = 0 ∧ Q₁ᴴ * Q₁ + Q₂ᴴ * Q₂ = 1 ∧
      A = L₁ * Q₁ ∧ A * Q₂ᴴ = 0 ∧
      LinearMap.ker A.mulVecLin = LinearMap.range Q₂ᴴ.mulVecLin ∧
      (∀ y : Fin (n - m) → 𝕜, ‖WithLp.toLp 2 (Q₂ᴴ *ᵥ y)‖ = ‖WithLp.toLp 2 y‖) := by
  obtain ⟨L, Q, hQ, hL_trap, hL_diag, hA⟩ := exists_lq_factorization A
  let e₁ : Fin m → Fin n := Fin.castLE hmn
  let e₂ : Fin (n - m) → Fin n := fun k ↦ (Fin.natAdd m k).cast (Nat.add_sub_of_le hmn)
  have he₁ : Function.Injective e₁ := Fin.castLE_injective hmn
  have he₂ : Function.Injective e₂ := fun a b hab ↦ by
    have hv : m + (a : ℕ) = m + (b : ℕ) := by simpa [e₂] using congrArg Fin.val hab
    exact Fin.ext (Nat.add_left_cancel hv)
  have he₁₂ : ∀ i k, e₁ i ≠ e₂ k := fun i k h ↦ by
    have hv : (i : ℕ) = m + (k : ℕ) := by simpa [e₁, e₂] using congrArg Fin.val h
    omega
  let L₁ : Matrix (Fin m) (Fin m) 𝕜 := L.submatrix id e₁
  let Q₁ : Matrix (Fin m) (Fin n) 𝕜 := Q.submatrix e₁ id
  let Q₂ : Matrix (Fin (n - m)) (Fin n) 𝕜 := Q.submatrix e₂ id
  have hQQh : Q * Qᴴ = 1 := by rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hQ]
  have hQhQ : Qᴴ * Q = 1 := by rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hQ]
  have hL₁_tri : L₁.IsLowerTriangular := fun i j hij ↦ hL_trap (by simpa [e₁] using hij)
  have hL₁_nonneg : ∀ i : Fin m, 0 ≤ L₁ i i := fun i ↦ hL_diag i (e₁ i) rfl
  have hA_eq : A = L₁ * Q₁ := by
    rw [hA]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e₁))]
    · rw [Finset.sum_image fun a _ b _ hab ↦ he₁ hab]; rfl
    · intro k _ hk
      have hmk : m ≤ (k : ℕ) := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [hL_trap (lt_of_lt_of_le i.isLt hmk), zero_mul]
  have hL₁_rank : L₁.rank = m := by
    have hle1 : A.rank ≤ L₁.rank := hA_eq ▸ rank_mul_le_left L₁ Q₁
    have hle2 : L₁.rank ≤ m := by simpa using L₁.rank_le_card_height
    omega
  have hL₁_surj : L₁.mulVec.Surjective :=
    mulVec_surjective_iff_rank_eq_card.mpr (hL₁_rank.trans (Fintype.card_fin m).symm)
  have hL₁_unit : IsUnit L₁ := mulVec_surjective_iff_isUnit.mp hL₁_surj
  have hL₁_det : L₁.det ≠ 0 := ((isUnit_iff_isUnit_det L₁).mp hL₁_unit).ne_zero
  have hL₁_pos : ∀ i : Fin m, 0 < L₁ i i := fun i ↦ by
    rw [det_of_isLowerTriangular L₁ hL₁_tri] at hL₁_det
    exact lt_of_le_of_ne (hL₁_nonneg i)
      ((Finset.prod_ne_zero_iff.mp hL₁_det) i (Finset.mem_univ i)).symm
  have hQ₁ : Q₁.IsUnitaryRows := by
    rw [isUnitaryRows_iff]; ext i₁ i₂
    have h := congrFun (congrFun hQQh (e₁ i₁)) (e₁ i₂)
    simpa [Q₁, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, he₁.eq_iff] using h
  have hQ₂ : Q₂.IsUnitaryRows := by
    rw [isUnitaryRows_iff]; ext k₁ k₂
    have h := congrFun (congrFun hQQh (e₂ k₁)) (e₂ k₂)
    simpa [Q₂, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, he₂.eq_iff] using h
  have hQ₁₂ : Q₁ * Q₂ᴴ = 0 := by
    ext i k
    have h := congrFun (congrFun hQQh (e₁ i)) (e₂ k)
    simpa [Q₁, Q₂, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, he₁₂ i k] using h
  have hcompl : Q₁ᴴ * Q₁ + Q₂ᴴ * Q₂ = 1 := by
    let eSum : Fin m ⊕ Fin (n - m) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
    have h_inl : ∀ i : Fin m, eSum (Sum.inl i) = e₁ i := fun _ ↦ Fin.ext rfl
    have h_inr : ∀ k : Fin (n - m), eSum (Sum.inr k) = e₂ k := fun _ ↦ Fin.ext rfl
    ext j₁ j₂
    have h := congrFun (congrFun hQhQ j₁) j₂
    rw [Matrix.mul_apply, ← Fintype.sum_equiv eSum _ (fun r ↦ Qᴴ j₁ r * Q r j₂)
      (fun _ ↦ rfl)] at h
    simpa [Q₁, Q₂, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, h_inl, h_inr]
      using h
  have hAQ₂ : A * Q₂ᴴ = 0 := by rw [hA_eq, Matrix.mul_assoc, hQ₁₂, Matrix.mul_zero]
  have hker : LinearMap.ker A.mulVecLin = LinearMap.range Q₂ᴴ.mulVecLin := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [LinearMap.mem_ker, mulVecLin_apply, hA_eq, ← mulVec_mulVec] at hx
      have hQ₁x : Q₁ *ᵥ x = 0 := (mulVec_injective_of_isUnit hL₁_unit) (by simpa using hx)
      refine ⟨Q₂ *ᵥ x, ?_⟩
      calc Q₂ᴴ *ᵥ (Q₂ *ᵥ x)
          = Q₁ᴴ *ᵥ (Q₁ *ᵥ x) + Q₂ᴴ *ᵥ (Q₂ *ᵥ x) := by rw [hQ₁x, mulVec_zero, zero_add]
        _ = (Q₁ᴴ * Q₁ + Q₂ᴴ * Q₂) *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec, add_mulVec]
        _ = x := by rw [hcompl, one_mulVec]
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hAQ₂, zero_mulVec]
  exact ⟨L₁, Q₁, Q₂, hL₁_tri, hL₁_pos, hL₁_unit, hQ₁, hQ₂, hQ₁₂, hcompl, hA_eq, hAQ₂, hker,
    hQ₂.norm_toLp_conjTranspose_mulVec⟩

end LQFactorizations

end Matrix

namespace Optimization

open PaperLib.Optimization (IsEqKKTPoint eqFeasibleSet eqFeasibleSet_def isEqKKTPoint_iff
  isMinOn_eqFeasibleSet_iff_exists_isEqKKTPoint existsUnique_isMinOn_eqFeasibleSet
  existsUnique_isEqKKTPoint)

/-! ### 3. Equality-constrained minimum-norm quadratic minimization via normal equations & LQ -/

private lemma hasFDerivAt_quadLinear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E) (t : ℝ) (x : E) :
    HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + t * ⟪g, z⟫_ℝ) (innerSL ℝ (x + t • g)) x := by
  have h1 : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x := by
    have h0 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt x
    convert h0 using 1 <;> [ext z; ext z] <;> [ring; simp]
  have h2 : HasFDerivAt (fun z : E ↦ t * ⟪g, z⟫_ℝ) (innerSL ℝ (t • g)) x := by
    have h0 := (t • innerSL ℝ g).hasFDerivAt (x := x)
    convert h0 using 1 <;> [ext z; ext z] <;> simp [smul_eq_mul]
  convert h1.add h2 using 1
  ext z
  simp

/-- The quadratic-linear objective `z ↦ (1 / 2) * ‖z‖ ^ 2 + t * ⟪g, z⟫_ℝ` is strongly convex
with modulus `1` on any real inner product space. -/
theorem strongConvexOn_quadLinear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E) (t : ℝ) :
    StrongConvexOn Set.univ (1 : ℝ) (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + t * ⟪g, z⟫_ℝ) := by
  rw [strongConvexOn_iff_convex]
  have hlin : (fun z : E ↦ ((1 / 2 : ℝ) * ‖z‖ ^ 2 + t * ⟪g, z⟫_ℝ) - 1 / 2 * ‖z‖ ^ 2) =
      fun z ↦ t * ⟪g, z⟫_ℝ := by
    ext z
    ring
  rw [hlin]
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
  linarith

private lemma isMinOn_quadLinear_iff_of_isEqKKTPoint {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {L : E →L[ℝ] Y} (hL : Function.Surjective L) {B : Y} {g : E} {t : ℝ}
    {sol : E} {lam : Y}
    (hkkt : IsEqKKTPoint (fun z ↦ z + t • g) L B sol lam) (x : E) :
    (x ∈ eqFeasibleSet L B ∧
      IsMinOn (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + t * ⟪g, z⟫_ℝ) (eqFeasibleSet L B) x) ↔
      x = sol := by
  have hconv := strongConvexOn_quadLinear g t
  have hconv0 : ConvexOn ℝ Set.univ (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + t * ⟪g, z⟫_ℝ) :=
    hconv.convexOn (fun _ ↦ by positivity)
  have hfd := hasFDerivAt_quadLinear g t
  have hlsc : LowerSemicontinuous (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + t * ⟪g, z⟫_ℝ) :=
    (continuous_iff_continuousAt.2 fun z ↦ (hfd z).continuousAt).lowerSemicontinuous
  have hsol_min : sol ∈ eqFeasibleSet L B ∧
      IsMinOn (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + t * ⟪g, z⟫_ℝ) (eqFeasibleSet L B) sol :=
    (isMinOn_eqFeasibleSet_iff_exists_isEqKKTPoint hconv0 hfd hL sol).mpr ⟨lam, hkkt⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_eqFeasibleSet zero_lt_one hconv hlsc hL B
  exact ⟨fun hx ↦ (huniq x hx).trans (huniq sol hsol_min).symm, fun h ↦ h ▸ hsol_min⟩

private lemma existsUnique_isEqKKTPoint_of_quadLinear {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {L : E →L[ℝ] Y} (hL : Function.Surjective L) (B : Y) (g : E) (t : ℝ) :
    ∃! p : E × Y, IsEqKKTPoint (fun z ↦ z + t • g) L B p.1 p.2 :=
  existsUnique_isEqKKTPoint zero_lt_one (strongConvexOn_quadLinear g t)
    (hasFDerivAt_quadLinear g t) hL B

section NormalEquations

variable {M N : ℕ}

/-- When `J : Matrix (Fin M) (Fin N) ℝ` has full row rank `J.rank = M`, the row Gram matrix
`J * Jᵀ` is positive definite. -/
theorem posDef_mul_transpose_of_rank_eq {J : Matrix (Fin M) (Fin N) ℝ} (hrank : J.rank = M) :
    (J * Jᵀ).PosDef := by
  have hvec : Function.Injective J.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective J).mp (hrank.trans (Fintype.card_fin M).symm)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self J hvec

/-- When `J : Matrix (Fin M) (Fin N) ℝ` has full row rank `J.rank = M`, the row Gram matrix
`J * Jᵀ` is invertible. -/
theorem isUnit_mul_transpose_of_rank_eq {J : Matrix (Fin M) (Fin N) ℝ} (hrank : J.rank = M) :
    IsUnit (J * Jᵀ) :=
  (posDef_mul_transpose_of_rank_eq hrank).isUnit

/-- Surjectivity of `J.toEuclideanLin` when `J : Matrix (Fin M) (Fin N) ℝ` has full row rank. -/
theorem surjective_toEuclideanLin_of_rank_eq {J : Matrix (Fin M) (Fin N) ℝ} (hrank : J.rank = M) :
    Function.Surjective J.toEuclideanLin := fun y ↦ by
  have hdet : IsUnit (J * Jᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_of_rank_eq hrank)
  refine ⟨WithLp.toLp 2 (Jᵀ *ᵥ (J * Jᵀ)⁻¹ *ᵥ y.ofLp), WithLp.ofLp_injective 2 ?_⟩
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Minimum-norm normal-equation Newton step `-Jᵀ (J Jᵀ)⁻¹ f` solving `J Δz = -f`. -/
noncomputable def normalEqMinNormStep (J : Matrix (Fin M) (Fin N) ℝ)
    (f : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (-(Jᵀ *ᵥ (J * Jᵀ)⁻¹ *ᵥ f.ofLp))

/-- Definitional formula for `Optimization.normalEqMinNormStep`. -/
theorem normalEqMinNormStep_def (J : Matrix (Fin M) (Fin N) ℝ)
    (f : EuclideanSpace ℝ (Fin M)) :
    normalEqMinNormStep J f = WithLp.toLp 2 (-(Jᵀ *ᵥ (J * Jᵀ)⁻¹ *ᵥ f.ofLp)) := rfl

@[simp, grind =]
theorem normalEqMinNormStep_zero (J : Matrix (Fin M) (Fin N) ℝ) :
    normalEqMinNormStep J 0 = 0 := by simp [normalEqMinNormStep]

/-- Nullspace-projected gradient step `-(g - Jᵀ (J Jᵀ)⁻¹ J g)` lying in `ker J`. -/
noncomputable def normalEqNullProjStep (J : Matrix (Fin M) (Fin N) ℝ)
    (g : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  -(g - WithLp.toLp 2 (Jᵀ *ᵥ (J * Jᵀ)⁻¹ *ᵥ (J *ᵥ g.ofLp)))

/-- Definitional formula for `Optimization.normalEqNullProjStep`. -/
theorem normalEqNullProjStep_def (J : Matrix (Fin M) (Fin N) ℝ)
    (g : EuclideanSpace ℝ (Fin N)) :
    normalEqNullProjStep J g = -(g - WithLp.toLp 2 (Jᵀ *ᵥ (J * Jᵀ)⁻¹ *ᵥ (J *ᵥ g.ofLp))) := rfl

@[simp, grind =]
theorem normalEqNullProjStep_zero (J : Matrix (Fin M) (Fin N) ℝ) :
    normalEqNullProjStep J 0 = 0 := by simp [normalEqNullProjStep]

private lemma inner_toLp_transpose_mulVec (J : Matrix (Fin M) (Fin N) ℝ)
    (u : EuclideanSpace ℝ (Fin M)) (v : EuclideanSpace ℝ (Fin N)) :
    ⟪WithLp.toLp 2 (Jᵀ *ᵥ u.ofLp), v⟫_ℝ = ⟪u, J.toEuclideanLin v⟫_ℝ := by
  have hinner : ∀ {p : ℕ} (a b : Fin p → ℝ),
      ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = a ⬝ᵥ b := fun a b ↦ by
    rw [PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  calc ⟪WithLp.toLp 2 (Jᵀ *ᵥ u.ofLp), v⟫_ℝ
      = (Jᵀ *ᵥ u.ofLp) ⬝ᵥ v.ofLp := hinner (Jᵀ *ᵥ u.ofLp) v.ofLp
    _ = (u.ofLp ᵥ* J) ⬝ᵥ v.ofLp := by rw [Matrix.mulVec_transpose]
    _ = u.ofLp ⬝ᵥ (J *ᵥ v.ofLp) := (Matrix.dotProduct_mulVec u.ofLp J v.ofLp).symm
    _ = ⟪u, J.toEuclideanLin v⟫_ℝ := (hinner u.ofLp (J *ᵥ v.ofLp)).symm

/-- When `J.rank = M`, `normalEqMinNormStep J f` solves the constraint `J Δz = -f`. -/
theorem toEuclideanLin_normalEqMinNormStep {J : Matrix (Fin M) (Fin N) ℝ} (hrank : J.rank = M)
    (f : EuclideanSpace ℝ (Fin M)) :
    J.toEuclideanLin (normalEqMinNormStep J f) = -f := by
  have hdet : IsUnit (J * Jᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_of_rank_eq hrank)
  apply WithLp.ofLp_injective 2
  rw [normalEqMinNormStep_def, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
    WithLp.ofLp_neg]

/-- When `J.rank = M`, `normalEqNullProjStep J g` lies in `ker J.toEuclideanLin`. -/
theorem toEuclideanLin_normalEqNullProjStep {J : Matrix (Fin M) (Fin N) ℝ} (hrank : J.rank = M)
    (g : EuclideanSpace ℝ (Fin N)) :
    J.toEuclideanLin (normalEqNullProjStep J g) = 0 := by
  have hdet : IsUnit (J * Jᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_of_rank_eq hrank)
  apply WithLp.ofLp_injective 2
  rw [normalEqNullProjStep_def, map_neg, map_sub, WithLp.ofLp_neg, WithLp.ofLp_sub,
    Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
    sub_self, neg_zero, WithLp.ofLp_zero]

/-- When `J.rank = M`, the normal-equation minimum-norm step is orthogonal to the
nullspace-projected gradient step. -/
theorem inner_normalEqMinNormStep_normalEqNullProjStep {J : Matrix (Fin M) (Fin N) ℝ}
    (hrank : J.rank = M) (f : EuclideanSpace ℝ (Fin M)) (g : EuclideanSpace ℝ (Fin N)) :
    ⟪normalEqMinNormStep J f, normalEqNullProjStep J g⟫_ℝ = 0 := by
  have hneg : normalEqMinNormStep J f =
      -WithLp.toLp 2 (Jᵀ *ᵥ ((J * Jᵀ)⁻¹ *ᵥ f.ofLp)) := rfl
  rw [hneg, inner_neg_left,
    inner_toLp_transpose_mulVec J (WithLp.toLp 2 ((J * Jᵀ)⁻¹ *ᵥ f.ofLp))
      (normalEqNullProjStep J g),
    toEuclideanLin_normalEqNullProjStep hrank g, inner_zero_right, neg_zero]

/-- Explicit KKT pair for the equality-constrained quadratic-linear problem when `J.rank = M`. -/
theorem isEqKKTPoint_quadLinear {J : Matrix (Fin M) (Fin N) ℝ} (hrank : J.rank = M)
    (f : EuclideanSpace ℝ (Fin M)) (g : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    IsEqKKTPoint (fun Δz ↦ Δz + t • g) J.toEuclideanLin.toContinuousLinearMap (-f)
      (normalEqMinNormStep J f + t • normalEqNullProjStep J g)
      (WithLp.toLp 2 ((J * Jᵀ)⁻¹ *ᵥ (t • (J *ᵥ g.ofLp) - f.ofLp))) := by
  set sol := normalEqMinNormStep J f + t • normalEqNullProjStep J g
  set lam := WithLp.toLp 2 ((J * Jᵀ)⁻¹ *ᵥ (t • (J *ᵥ g.ofLp) - f.ofLp))
  rw [isEqKKTPoint_iff]
  refine ⟨fun v ↦ ?_, ?_⟩
  · have hgrad : sol + t • g = WithLp.toLp 2 (Jᵀ *ᵥ lam.ofLp) := by
      apply WithLp.ofLp_injective 2
      simp only [sol, lam, normalEqMinNormStep_def, normalEqNullProjStep_def,
        WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, WithLp.ofLp_sub,
        Matrix.mulVec_sub, Matrix.mulVec_smul]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hgrad, inner_toLp_transpose_mulVec J lam v]
    simp [sub_self]
  · change J.toEuclideanLin sol = -f
    dsimp only [sol]
    rw [map_add, map_smul, toEuclideanLin_normalEqMinNormStep hrank f,
      toEuclideanLin_normalEqNullProjStep hrank g, smul_zero, add_zero]

/-- **Existence and uniqueness of the KKT pair** for the equality-constrained quadratic-linear
problem when `J.rank = M`. -/
theorem existsUnique_isEqKKTPoint_quadLinear {J : Matrix (Fin M) (Fin N) ℝ} (hrank : J.rank = M)
    (f : EuclideanSpace ℝ (Fin M)) (g : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    ∃! p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M),
      IsEqKKTPoint (fun Δz ↦ Δz + t • g) J.toEuclideanLin.toContinuousLinearMap (-f) p.1 p.2 :=
  existsUnique_isEqKKTPoint_of_quadLinear
    (fun y ↦ surjective_toEuclideanLin_of_rank_eq hrank y) (-f) g t

/-- **Unique global minimizer of equality-constrained quadratic-linear optimization**: when
`J.rank = M`, `normalEqMinNormStep J f + t • normalEqNullProjStep J g` is the unique global
minimizer of `Δz ↦ (1 / 2 : ℝ) * ‖Δz‖ ^ 2 + t * ⟪g, Δz⟫_ℝ` on
`{Δz : EuclideanSpace ℝ (Fin N) | J.toEuclideanLin Δz = -f}`. -/
theorem isMinOn_quadLinear_eqFeasibleSet_iff {J : Matrix (Fin M) (Fin N) ℝ} (hrank : J.rank = M)
    (f : EuclideanSpace ℝ (Fin M)) (g : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (Δz : EuclideanSpace ℝ (Fin N)) :
    (Δz ∈ {z : EuclideanSpace ℝ (Fin N) | J.toEuclideanLin z = -f} ∧
      IsMinOn (fun z : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + t * ⟪g, z⟫_ℝ)
        {z : EuclideanSpace ℝ (Fin N) | J.toEuclideanLin z = -f} Δz) ↔
      Δz = normalEqMinNormStep J f + t • normalEqNullProjStep J g := by
  have hsurj : Function.Surjective J.toEuclideanLin.toContinuousLinearMap :=
    surjective_toEuclideanLin_of_rank_eq hrank
  simpa only [eqFeasibleSet_def, LinearMap.coe_toContinuousLinearMap'] using
    isMinOn_quadLinear_iff_of_isEqKKTPoint hsurj (isEqKKTPoint_quadLinear hrank f g t) Δz

/-- **Economy LQ Gram formula**: if `J = L * Q₁` with `Q₁.IsUnitaryRows`, then `J * Jᵀ = L * Lᵀ`. -/
theorem mul_transpose_eq_of_eq_mul_isUnitaryRows
    {J : Matrix (Fin M) (Fin N) ℝ} {L : Matrix (Fin M) (Fin M) ℝ}
    {Q₁ : Matrix (Fin M) (Fin N) ℝ}
    (hJ : J = L * Q₁) (hQ₁ : Q₁.IsUnitaryRows) :
    J * Jᵀ = L * Lᵀ := by
  have hQ₁t : Q₁ * Q₁ᵀ = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryRows_iff.mp hQ₁
  calc J * Jᵀ = (L * Q₁) * (L * Q₁)ᵀ := by rw [hJ]
    _ = L * (Q₁ * Q₁ᵀ) * Lᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = L * Lᵀ := by rw [hQ₁t, Matrix.mul_one]

private lemma transpose_mul_inv_mul_transpose_eq_lq
    {J : Matrix (Fin M) (Fin N) ℝ} {L : Matrix (Fin M) (Fin M) ℝ}
    {Q₁ : Matrix (Fin M) (Fin N) ℝ}
    (hJ : J = L * Q₁) (hL : IsUnit L) (hQ₁ : Q₁.IsUnitaryRows) :
    Jᵀ * (J * Jᵀ)⁻¹ = Q₁ᵀ * L⁻¹ := by
  have hJJt : J * Jᵀ = L * Lᵀ := mul_transpose_eq_of_eq_mul_isUnitaryRows hJ hQ₁
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hLt_det : IsUnit Lᵀ.det := by simpa only [Matrix.det_transpose] using hL_det
  have hinv : (L * Lᵀ)⁻¹ = (Lᵀ)⁻¹ * L⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (L * Lᵀ) * ((Lᵀ)⁻¹ * L⁻¹) = L * (Lᵀ * (Lᵀ)⁻¹) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * 1 * L⁻¹ := by rw [Matrix.mul_nonsing_inv Lᵀ hLt_det]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv L hL_det]
  rw [hJJt, hinv, hJ, Matrix.transpose_mul]
  calc (Q₁ᵀ * Lᵀ) * ((Lᵀ)⁻¹ * L⁻¹) = Q₁ᵀ * (Lᵀ * (Lᵀ)⁻¹) * L⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Q₁ᵀ * L⁻¹ := by rw [Matrix.mul_nonsing_inv Lᵀ hLt_det, Matrix.mul_one]

/-- **Economy LQ formula for `normalEqMinNormStep`**: if `J = L * Q₁` with `IsUnit L` and
`Q₁.IsUnitaryRows`, then `normalEqMinNormStep J f = WithLp.toLp 2 (-(Q₁ᵀ *ᵥ L⁻¹ *ᵥ f.ofLp))`. -/
theorem normalEqMinNormStep_eq_lq
    {J : Matrix (Fin M) (Fin N) ℝ} {L : Matrix (Fin M) (Fin M) ℝ}
    {Q₁ : Matrix (Fin M) (Fin N) ℝ}
    (hJ : J = L * Q₁) (hL : IsUnit L) (hQ₁ : Q₁.IsUnitaryRows)
    (f : EuclideanSpace ℝ (Fin M)) :
    normalEqMinNormStep J f = WithLp.toLp 2 (-(Q₁ᵀ *ᵥ L⁻¹ *ᵥ f.ofLp)) := by
  rw [normalEqMinNormStep_def, Matrix.mulVec_mulVec,
    transpose_mul_inv_mul_transpose_eq_lq hJ hL hQ₁, ← Matrix.mulVec_mulVec]

/-- **Economy LQ formula for `normalEqNullProjStep`**: if `J = L * Q₁` with `IsUnit L` and
`Q₁.IsUnitaryRows`, then
`normalEqNullProjStep J g = -(g - WithLp.toLp 2 (Q₁ᵀ *ᵥ (Q₁ *ᵥ g.ofLp)))`. -/
theorem normalEqNullProjStep_eq_lq
    {J : Matrix (Fin M) (Fin N) ℝ} {L : Matrix (Fin M) (Fin M) ℝ}
    {Q₁ : Matrix (Fin M) (Fin N) ℝ}
    (hJ : J = L * Q₁) (hL : IsUnit L) (hQ₁ : Q₁.IsUnitaryRows)
    (g : EuclideanSpace ℝ (Fin N)) :
    normalEqNullProjStep J g = -(g - WithLp.toLp 2 (Q₁ᵀ *ᵥ (Q₁ *ᵥ g.ofLp))) := by
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  rw [normalEqNullProjStep_def, Matrix.mulVec_mulVec,
    transpose_mul_inv_mul_transpose_eq_lq hJ hL hQ₁, Matrix.mulVec_mulVec, hJ,
    ← Matrix.mul_assoc (Q₁ᵀ * L⁻¹) L Q₁, Matrix.mul_assoc Q₁ᵀ L⁻¹ L,
    Matrix.nonsing_inv_mul L hL_det, Matrix.mul_one, ← Matrix.mulVec_mulVec]

end NormalEquations

/-! ### 4. Single-hyperplane constrained QP solver -/

section HyperplaneQP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minimum-norm hyperplane step `-((w / ‖m‖ ^ 2) • m)` solving `⟪m, Δy⟫_ℝ = -w`. -/
noncomputable def hyperplaneMinNormStep (m : E) (w : ℝ) : E :=
  -((w / ‖m‖ ^ 2) • m)

/-- Definitional formula for `Optimization.hyperplaneMinNormStep`. -/
theorem hyperplaneMinNormStep_def (m : E) (w : ℝ) :
    hyperplaneMinNormStep m w = -((w / ‖m‖ ^ 2) • m) := rfl

@[simp, grind =]
theorem hyperplaneMinNormStep_zero_right (m : E) :
    hyperplaneMinNormStep m 0 = 0 := by simp [hyperplaneMinNormStep]

@[simp, grind =]
theorem hyperplaneMinNormStep_zero_left (w : ℝ) :
    hyperplaneMinNormStep (0 : E) w = 0 := by simp [hyperplaneMinNormStep]

/-- Hyperplane nullspace-projected gradient step `-(gHat - ((⟪m, gHat⟫_ℝ / ‖m‖ ^ 2) • m))`
orthogonal to `m`. -/
noncomputable def hyperplaneNullProjStep (m gHat : E) : E :=
  -(gHat - ((⟪m, gHat⟫_ℝ / ‖m‖ ^ 2) • m))

/-- Definitional formula for `Optimization.hyperplaneNullProjStep`. -/
theorem hyperplaneNullProjStep_def (m gHat : E) :
    hyperplaneNullProjStep m gHat = -(gHat - ((⟪m, gHat⟫_ℝ / ‖m‖ ^ 2) • m)) := rfl

@[simp, grind =]
theorem hyperplaneNullProjStep_zero_right (m : E) :
    hyperplaneNullProjStep m 0 = 0 := by simp [hyperplaneNullProjStep]

@[simp, grind =]
theorem hyperplaneNullProjStep_zero_left (gHat : E) :
    hyperplaneNullProjStep (0 : E) gHat = -gHat := by simp [hyperplaneNullProjStep]

/-- For `m ≠ 0`, `hyperplaneMinNormStep m w` satisfies `⟪m, hyperplaneMinNormStep m w⟫_ℝ = -w`. -/
theorem inner_hyperplaneMinNormStep_eq {m : E} (hm : m ≠ 0) (w : ℝ) :
    ⟪m, hyperplaneMinNormStep m w⟫_ℝ = -w := by
  have hnorm : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  rw [hyperplaneMinNormStep_def, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm]

/-- For `m ≠ 0`, `hyperplaneNullProjStep m gHat` is orthogonal to `m`. -/
theorem inner_hyperplaneNullProjStep_eq_zero {m : E} (hm : m ≠ 0) (gHat : E) :
    ⟪m, hyperplaneNullProjStep m gHat⟫_ℝ = 0 := by
  have hnorm : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  rw [hyperplaneNullProjStep_def, inner_neg_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm, sub_self, neg_zero]

/-- Orthogonality `⟪hyperplaneMinNormStep m w, hyperplaneNullProjStep m gHat⟫_ℝ = 0`. -/
theorem inner_hyperplaneMinNormStep_hyperplaneNullProjStep (m gHat : E) (w : ℝ) :
    ⟪hyperplaneMinNormStep m w, hyperplaneNullProjStep m gHat⟫_ℝ = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [hyperplaneMinNormStep_def, inner_neg_left, real_inner_smul_left,
      inner_hyperplaneNullProjStep_eq_zero hm gHat, mul_zero, neg_zero]

/-- Explicit KKT pair for single-hyperplane equality-constrained quadratic-linear minimization. -/
theorem isEqKKTPoint_quadLinear_hyperplane {m : E} (hm : m ≠ 0) (gHat : E) (w t : ℝ) :
    IsEqKKTPoint (fun Δy ↦ Δy + t • gHat) (innerSL ℝ m) (-w)
      (hyperplaneMinNormStep m w + t • hyperplaneNullProjStep m gHat)
      ((t * ⟪m, gHat⟫_ℝ - w) / ‖m‖ ^ 2) := by
  set sol := hyperplaneMinNormStep m w + t • hyperplaneNullProjStep m gHat
  set lam : ℝ := (t * ⟪m, gHat⟫_ℝ - w) / ‖m‖ ^ 2
  rw [isEqKKTPoint_iff]
  refine ⟨fun v ↦ ?_, ?_⟩
  · have hgrad : sol + t • gHat = lam • m := by
      dsimp only [sol, lam]
      rw [hyperplaneMinNormStep_def, hyperplaneNullProjStep_def, smul_neg, smul_sub, smul_smul]
      have hsc : -(w / ‖m‖ ^ 2) + t * (⟪m, gHat⟫_ℝ / ‖m‖ ^ 2) = lam := by dsimp only [lam]; ring
      calc -((w / ‖m‖ ^ 2) • m) + -(t • gHat - (t * (⟪m, gHat⟫_ℝ / ‖m‖ ^ 2)) • m) + t • gHat
          = (-(w / ‖m‖ ^ 2) + t * (⟪m, gHat⟫_ℝ / ‖m‖ ^ 2)) • m := by module
        _ = lam • m := by rw [hsc]
    rw [hgrad, real_inner_smul_left, innerSL_apply_apply, real_inner_comm]
    simp [mul_comm, sub_self]
  · change ⟪m, sol⟫_ℝ = -w
    dsimp only [sol]
    rw [inner_add_right, real_inner_smul_right, inner_hyperplaneMinNormStep_eq hm w,
      inner_hyperplaneNullProjStep_eq_zero hm gHat, mul_zero, add_zero]

private lemma surjective_innerSL {m : E} (hm : m ≠ 0) :
    Function.Surjective (innerSL ℝ m) := fun y ↦
  ⟨(y / ‖m‖ ^ 2) • m, by
    have hnorm : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
    simp [div_mul_cancel₀ _ hnorm]⟩

/-- **Existence and uniqueness of the KKT pair** for single-hyperplane quadratic-linear
minimization when `m ≠ 0`. -/
theorem existsUnique_isEqKKTPoint_quadLinear_hyperplane [CompleteSpace E]
    {m : E} (hm : m ≠ 0) (gHat : E) (w t : ℝ) :
    ∃! p : E × ℝ, IsEqKKTPoint (fun Δy ↦ Δy + t • gHat) (innerSL ℝ m) (-w) p.1 p.2 :=
  existsUnique_isEqKKTPoint_of_quadLinear (surjective_innerSL hm) (-w) gHat t

/-- **Unique global minimizer of single-hyperplane constrained quadratic-linear optimization**:
when `m ≠ 0`, `hyperplaneMinNormStep m w + t • hyperplaneNullProjStep m gHat` is the unique global
minimizer of `Δy ↦ (1 / 2 : ℝ) * ‖Δy‖ ^ 2 + t * ⟪gHat, Δy⟫_ℝ` on `{Δy : E | ⟪m, Δy⟫_ℝ = -w}`. -/
theorem isMinOn_quadLinear_hyperplane_iff [CompleteSpace E]
    {m : E} (hm : m ≠ 0) (gHat : E) (w t : ℝ) (Δy : E) :
    (Δy ∈ {y : E | ⟪m, y⟫_ℝ = -w} ∧
      IsMinOn (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + t * ⟪gHat, y⟫_ℝ)
        {y : E | ⟪m, y⟫_ℝ = -w} Δy) ↔
      Δy = hyperplaneMinNormStep m w + t • hyperplaneNullProjStep m gHat := by
  simpa only [eqFeasibleSet_def, innerSL_apply_apply] using
    isMinOn_quadLinear_iff_of_isEqKKTPoint (surjective_innerSL hm)
      (isEqKKTPoint_quadLinear_hyperplane hm gHat w t) Δy

end HyperplaneQP

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma finTwoThreeFullRowRank_eq :
    let J : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) ∨ (i = 1 ∧ j = 0) then 1 else 0
    J.rank = 2 := by
  intro J
  have hvec : Function.Injective J.vecMul := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [J, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two] at h0 h1
    norm_num at h0 h1
    ext i
    fin_cases i <;> dsimp <;> linarith
  exact ((Matrix.rank_eq_card_iff_vecMul_injective J).mpr hvec).trans (Fintype.card_fin 2)

/-- Explicit `2 × 3` full-row-rank LQ factorization, economy normal-equation step, orthogonality,
and unique KKT global minimizer witness. -/
theorem exists_full_row_rank_lq_kkt_fin_two_three_witness :
    let J : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) ∨ (i = 1 ∧ j = 0) then 1 else 0
    let L₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (j : ℕ) ≤ (i : ℕ) then 1 else 0
    let Q₁ : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let Q₂ : Matrix (Fin 1) (Fin 3) ℝ :=
      Matrix.of fun _ j ↦ if j = 2 then 1 else 0
    let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3]
    let g : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 5]
    let t : ℝ := 2
    let ΔzStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, -2, -10]
    J.rank = 2 ∧ (J * Jᵀ).PosDef ∧ IsUnit (J * Jᵀ) ∧
      L₁.IsLowerTriangular ∧ (∀ i, 0 < L₁ i i) ∧ IsUnit L₁ ∧
      Q₁.IsUnitaryRows ∧ Q₂.IsUnitaryRows ∧
      Q₁ * Q₂ᴴ = 0 ∧ Q₁ᴴ * Q₁ + Q₂ᴴ * Q₂ = 1 ∧
      J = L₁ * Q₁ ∧ J * Q₂ᴴ = 0 ∧
      normalEqMinNormStep J f = WithLp.toLp 2 ![-1, -2, 0] ∧
      normalEqNullProjStep J g = WithLp.toLp 2 ![0, 0, -5] ∧
      ⟪normalEqMinNormStep J f, normalEqNullProjStep J g⟫_ℝ = 0 ∧
      (ΔzStar ∈ {z : EuclideanSpace ℝ (Fin 3) | J.toEuclideanLin z = -f} ∧
        IsMinOn (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + t * ⟪g, z⟫_ℝ)
          {z : EuclideanSpace ℝ (Fin 3) | J.toEuclideanLin z = -f} ΔzStar) := by
  intro J L₁ Q₁ Q₂ f g t ΔzStar
  have hrank : J.rank = 2 := finTwoThreeFullRowRank_eq
  have hL₁_tri : L₁.IsLowerTriangular := fun i j hij ↦ by
    simp only [L₁, Matrix.of_apply, ite_eq_right_iff]
    intro hle
    exact absurd hij (not_lt_of_ge hle)
  have hL₁_pos : ∀ i : Fin 2, 0 < L₁ i i := fun i ↦ by simp [L₁]
  have hL₁_det : L₁.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L₁ hL₁_tri, Fin.prod_univ_two]
    simp [L₁]
  have hL₁_unit : IsUnit L₁ :=
    (Matrix.isUnit_iff_isUnit_det L₁).mpr (by rw [hL₁_det]; exact isUnit_one)
  have hQ₁ : Q₁.IsUnitaryRows := by
    rw [Matrix.isUnitaryRows_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hQ₂ : Q₂.IsUnitaryRows := by
    rw [Matrix.isUnitaryRows_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Q₂, Matrix.mul_apply]
  have hQ₁₂ : Q₁ * Q₂ᴴ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q₁, Q₂, Matrix.mul_apply]
  have hcompl : Q₁ᴴ * Q₁ + Q₂ᴴ * Q₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q₁, Q₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hJ_eq : J = L₁ * Q₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, L₁, Q₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hJQ₂ : J * Q₂ᴴ = 0 := by
    rw [hJ_eq, Matrix.mul_assoc, hQ₁₂, Matrix.mul_zero]
  have hL₁_inv : L₁⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hmin : normalEqMinNormStep J f = WithLp.toLp 2 ![-1, -2, 0] := by
    rw [normalEqMinNormStep_eq_lq hJ_eq hL₁_unit hQ₁ f, hL₁_inv]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
          Matrix.of_apply, Pi.neg_apply, Q₁, f, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue]
        norm_num
  have hnull : normalEqNullProjStep J g = WithLp.toLp 2 ![0, 0, -5] := by
    rw [normalEqNullProjStep_eq_lq hJ_eq hL₁_unit hQ₁ g]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
          Matrix.transpose_apply, Matrix.of_apply, WithLp.ofLp_neg, WithLp.ofLp_sub,
          Pi.neg_apply, Pi.sub_apply, Q₁, g, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
        norm_num
  have hsol_eq : ΔzStar = normalEqMinNormStep J f + t • normalEqNullProjStep J g := by
    rw [hmin, hnull]
    apply WithLp.ofLp_injective 2
    ext i
    (fin_cases i <;> simp [ΔzStar, t]); norm_num
  exact ⟨hrank, posDef_mul_transpose_of_rank_eq hrank, isUnit_mul_transpose_of_rank_eq hrank,
    hL₁_tri, hL₁_pos, hL₁_unit, hQ₁, hQ₂, hQ₁₂, hcompl, hJ_eq, hJQ₂, hmin, hnull,
    inner_normalEqMinNormStep_normalEqNullProjStep hrank f g,
    (isMinOn_quadLinear_eqFeasibleSet_iff hrank f g t ΔzStar).mpr hsol_eq⟩

/-- Negative sharpness witness: a rank-`1` matrix `J : Matrix (Fin 2) (Fin 3) ℝ` fails full row
rank, has singular `J * Jᵀ`, admits an empty feasible set for incompatible `f`, admits no KKT
point, and forces every LQ factor `L` to vanish on the second diagonal entry. -/
theorem rank_deficient_lq_kkt_fin_two_three_witness :
    let J : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let g : EuclideanSpace ℝ (Fin 3) := 0
    J.rank ≠ 2 ∧ ¬ (J * Jᵀ).PosDef ∧ ¬ IsUnit (J * Jᵀ) ∧
      {z : EuclideanSpace ℝ (Fin 3) | J.toEuclideanLin z = -f} = ∅ ∧
      (∀ Δz lam, ¬ IsEqKKTPoint (fun z ↦ z + g) J.toEuclideanLin.toContinuousLinearMap (-f)
        Δz lam) ∧
      (∃ L : Matrix (Fin 2) (Fin 3) ℝ, ∃ Q ∈ Matrix.unitaryGroup (Fin 3) ℝ,
        L.IsLowerTrapezoidal ∧ J = L * Q ∧ L 1 1 = 0) := by
  intro J f g
  have hJJt : J * Jᵀ = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]
  have hdet0 : (J * Jᵀ).det = 0 := by rw [hJJt, Matrix.det_fin_two]; norm_num
  have hnot_unit : ¬ IsUnit (J * Jᵀ) := fun hu ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hdet0
  have hnot_pos : ¬ (J * Jᵀ).PosDef := fun hp ↦ hnot_unit hp.isUnit
  have hnot_rank : J.rank ≠ 2 := fun hr ↦ hnot_unit (isUnit_mul_transpose_of_rank_eq hr)
  have hemp : {z : EuclideanSpace ℝ (Fin 3) | J.toEuclideanLin z = -f} = ∅ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hz
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hz
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, J,
      Matrix.of_apply, Fin.sum_univ_three, WithLp.ofLp_neg, Pi.neg_apply, f] at h1
    norm_num at h1
  have hno_kkt : ∀ Δz lam,
      ¬ IsEqKKTPoint (fun z ↦ z + g) J.toEuclideanLin.toContinuousLinearMap (-f) Δz lam := by
    intro Δz lam hkkt
    have hmem : Δz ∈ {z : EuclideanSpace ℝ (Fin 3) | J.toEuclideanLin z = -f} := hkkt.feasible
    rwa [hemp] at hmem
  obtain ⟨L, Q, hQ, hL_trap, _, hJ_eq⟩ := Matrix.exists_lq_factorization J
  have hL11 : L 1 1 = 0 := by
    have hQQh : Q * Qᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hQ]
    have hL_eq : L = J * Qᴴ := by rw [hJ_eq, Matrix.mul_assoc, hQQh, Matrix.mul_one]
    have hrow : L 1 1 = (J * Qᴴ) 1 1 := by rw [hL_eq]
    simpa [J, Matrix.mul_apply, Fin.sum_univ_three] using hrow
  exact ⟨hnot_rank, hnot_pos, hnot_unit, hemp, hno_kkt, ⟨L, Q, hQ, hL_trap, hJ_eq, hL11⟩⟩

/-- Positive and negative witnesses for the single-hyperplane constrained QP solver on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem hyperplane_qp_fin_three_witness :
    let m : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 2]
    let gHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
    let w : ℝ := 9
    let t : ℝ := 3
    let ΔyStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-3, 0, -3]
    m ≠ 0 ∧
      hyperplaneMinNormStep m w = WithLp.toLp 2 ![-1, -2, -2] ∧
      ⟪hyperplaneMinNormStep m w, hyperplaneNullProjStep m gHat⟫_ℝ = 0 ∧
      (ΔyStar ∈ {y : EuclideanSpace ℝ (Fin 3) | ⟪m, y⟫_ℝ = -w} ∧
        IsMinOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + t * ⟪gHat, y⟫_ℝ)
          {y : EuclideanSpace ℝ (Fin 3) | ⟪m, y⟫_ℝ = -w} ΔyStar) ∧
      {y : EuclideanSpace ℝ (Fin 3) | ⟪(0 : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ = -(1 : ℝ)} = ∅ := by
  intro m gHat w t ΔyStar
  have hm : m ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
    simp [m] at h0
  have hnorm : ‖m‖ ^ 2 = 9 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [m]; norm_num
  have hinner_mg : ⟪m, gHat⟫_ℝ = 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [m, gHat]; norm_num
  have hmin : hyperplaneMinNormStep m w = WithLp.toLp 2 ![-1, -2, -2] := by
    rw [hyperplaneMinNormStep_def, hnorm]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [m, w]
  have hnull : hyperplaneNullProjStep m gHat = WithLp.toLp 2 ![-(2 / 3 : ℝ), 2 / 3, -(1 / 3)] := by
    rw [hyperplaneNullProjStep_def, hnorm, hinner_mg]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [m, gHat] <;> norm_num
  have hsol : ΔyStar = hyperplaneMinNormStep m w + t • hyperplaneNullProjStep m gHat := by
    rw [hmin, hnull]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [ΔyStar, t] <;> norm_num
  have hemp :
      {y : EuclideanSpace ℝ (Fin 3) | ⟪(0 : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ = -(1 : ℝ)} = ∅ := by
    ext y; simp
  exact ⟨hm, hmin, inner_hyperplaneMinNormStep_hyperplaneNullProjStep m gHat w,
    (isMinOn_quadLinear_hyperplane_iff hm gHat w t ΔyStar).mpr hsol, hemp⟩

end Witnesses

end Optimization
