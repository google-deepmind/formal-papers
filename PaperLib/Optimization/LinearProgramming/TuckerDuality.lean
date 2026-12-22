module

public import PaperLib.Optimization.IntegerProgramming.Farkas

import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Tucker's Skew-Symmetric Duality Theorem and Homogeneous Alternatives

This module develops A. W. Tucker's (1956) skew-symmetric linear programming duality theorem and
its homogeneous theorems of the alternative over arbitrary linearly ordered fields `K`:

1. **Skew-symmetric bilinear vanishing and transpose decomposition (`namespace Matrix`)**:
   vanishing of the quadratic form `x ⬝ᵥ (M *ᵥ x) = 0` for skew-symmetric matrices `Mᵀ = -M`
   (`Matrix.dotProduct_mulVec_eq_zero_of_transpose_eq_neg`), coordinatewise orthogonality of
   nonnegative `x` and `M *ᵥ x` (`Matrix.mul_mulVec_eq_zero_of_transpose_eq_neg_of_nonneg`,
   `Matrix.xor_pos_of_transpose_eq_neg_of_nonneg_of_add_pos`), and the symmetric/skew-symmetric
   transpose splitting `M = M.transposeSymmPart + M.transposeSkewPart` over fields of
   characteristic zero (`Matrix.transposeSymmPart`, `Matrix.transposeSkewPart`).
2. **Tucker's skew-symmetric duality theorem (`namespace Matrix`)**: via the nonnegative Farkas
   lemma `Matrix.exists_nonneg_mulVec_le_iff`, every skew-symmetric matrix `M : Matrix n n K` over
   a linearly ordered field admits per-coordinate nonnegative witnesses with strictly positive
   `i₀`-th coordinate of `x + M *ᵥ x`
   (`Matrix.exists_nonneg_mulVec_nonneg_and_coord_pos_of_transpose_eq_neg`), and summing these
   coordinate witnesses yields a global vector `x ≥ 0` with `M *ᵥ x ≥ 0` and strict positivity
   `(x + M *ᵥ x) i > 0` for all `i : n`
   (`Matrix.exists_nonneg_mulVec_nonneg_and_add_pos_of_transpose_eq_neg`), together with the
   `Fin n → ℝ` specialization `Matrix.exists_tucker_skewSymmetric_real`.
3. **Tucker's homogeneous theorems of the alternative (`namespace LinearProgramming`)**: applying
   skew-symmetric Tucker duality to the `2 × 2` skew-symmetric block matrix
   `Matrix.fromBlocks 0 (-A) Aᵀ 0` yields strictly complementary primal–dual inequality pairs
   (`LinearProgramming.exists_tucker_ineq_pair`), and row-stacking `Matrix.fromRows A (-A)` yields
   Tucker's homogeneous alternative `x ≥ 0`, `A *ᵥ x = 0`, `Aᵀ *ᵥ u ≥ 0`, and `x + Aᵀ *ᵥ u > 0`
   (`LinearProgramming.exists_tucker_homogeneous`,
   `LinearProgramming.exists_tucker_homogeneous_xor_pos`).
4. **Nontrivial benchmarks and hypothesis sharpness (`namespace Matrix`)**: the `3 × 3`
   Rock–Paper–Scissors skew-symmetric payoff matrix `Matrix.rpsMatrix` on `Fin 3 → ℝ`, for which no
   standard basis vector `Pi.single i 1` satisfies `0 ≤ rpsMatrix *ᵥ Pi.single i 1` whereas the
   all-ones vector `fun _ ↦ 1` witnesses Tucker's conclusion, alongside the symmetric negative
   identity `-(1 : Matrix (Fin 2) (Fin 2) ℝ)` demonstrating sharpness of `Mᵀ = -M`.

## Main declarations

- `Matrix.dotProduct_mulVec_eq_zero_of_transpose_eq_neg`,
  `Matrix.mul_mulVec_eq_zero_of_transpose_eq_neg_of_nonneg`,
  `Matrix.xor_pos_of_transpose_eq_neg_of_nonneg_of_add_pos`,
  `Matrix.transposeSymmPart`, `Matrix.transposeSkewPart`,
  `Matrix.transpose_transposeSymmPart`, `Matrix.isSymm_transposeSymmPart`,
  `Matrix.transpose_transposeSkewPart`, `Matrix.transposeSkewPart_eq_half_sub`,
  `Matrix.transposeSymmPart_add_transposeSkewPart`,
  `Matrix.transposeSkewPart_add_transposeSymmPart`.
- `Matrix.exists_nonneg_mulVec_nonneg_and_coord_pos_of_transpose_eq_neg`,
  `Matrix.exists_nonneg_mulVec_nonneg_and_add_pos_of_transpose_eq_neg`,
  `Matrix.exists_tucker_skewSymmetric_real`.
- `LinearProgramming.exists_tucker_ineq_pair`,
  `LinearProgramming.exists_tucker_homogeneous`,
  `LinearProgramming.exists_tucker_homogeneous_xor_pos`.
- `Matrix.rpsMatrix`, `Matrix.transpose_rpsMatrix`,
  `Matrix.not_nonneg_rpsMatrix_mulVec_single`, `Matrix.rpsMatrix_mulVec_ones`,
  `Matrix.rpsMatrix_tucker_ones_witness`,
  `Matrix.neg_one_fin2_not_skew_and_not_exists_tucker`.

## References

* Christian Elbracht, Jay Lilian Kneip, Maximilian Teegen, *Tangles are Decided by Weighted
  Vertex Sets*, arXiv:1811.06821 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Skew-symmetric bilinear vanishing and transpose decomposition -/

section SkewBilinear

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : Type*} [Fintype n]

/-- Over any linearly ordered field `K`, the quadratic form `x ⬝ᵥ (M *ᵥ x)` of a skew-symmetric
matrix `Mᵀ = -M` vanishes identically. -/
theorem dotProduct_mulVec_eq_zero_of_transpose_eq_neg {M : Matrix n n K} (hM : Mᵀ = -M)
    (x : n → K) :
    x ⬝ᵥ (M *ᵥ x) = 0 := by
  have hself : x ⬝ᵥ (M *ᵥ x) = -(x ⬝ᵥ (M *ᵥ x)) := by
    calc x ⬝ᵥ (M *ᵥ x)
        = (x ᵥ* M) ⬝ᵥ x := dotProduct_mulVec x M x
      _ = (Mᵀ *ᵥ x) ⬝ᵥ x := by rw [mulVec_transpose]
      _ = (-(M *ᵥ x)) ⬝ᵥ x := by rw [hM, neg_mulVec]
      _ = -(x ⬝ᵥ (M *ᵥ x)) := by rw [neg_dotProduct, dotProduct_comm]
  linarith

/-- If `Mᵀ = -M`, `0 ≤ M *ᵥ x`, and `0 ≤ x`, then `x` and `M *ᵥ x` are coordinatewise orthogonal:
`x i * (M *ᵥ x) i = 0` for every `i : n`. -/
theorem mul_mulVec_eq_zero_of_transpose_eq_neg_of_nonneg {M : Matrix n n K} (hM : Mᵀ = -M)
    {x : n → K} (hMx : 0 ≤ M *ᵥ x) (hx : 0 ≤ x) (i : n) :
    x i * (M *ᵥ x) i = 0 := by
  have hsum : ∑ j : n, x j * (M *ᵥ x) j = 0 :=
    dotProduct_mulVec_eq_zero_of_transpose_eq_neg hM x
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hx j) (hMx j)).mp hsum i
    (Finset.mem_univ i)

/-- Strict complementary slackness for skew-symmetric systems: if `Mᵀ = -M`, `0 ≤ M *ᵥ x`,
`0 ≤ x`, and `0 < (x + M *ᵥ x) i`, then at coordinate `i` strictly one of `0 < x i` and
`0 < (M *ᵥ x) i` holds. -/
theorem xor_pos_of_transpose_eq_neg_of_nonneg_of_add_pos {M : Matrix n n K} (hM : Mᵀ = -M)
    {x : n → K} (hMx : 0 ≤ M *ᵥ x) (hx : 0 ≤ x) {i : n} (hpos : 0 < (x + M *ᵥ x) i) :
    Xor (0 < x i) (0 < (M *ᵥ x) i) := by
  have horth : x i * (M *ᵥ x) i = 0 :=
    mul_mulVec_eq_zero_of_transpose_eq_neg_of_nonneg hM hMx hx i
  rcases mul_eq_zero.mp horth with hxi | hMxi
  · right
    refine ⟨?_, by simp [hxi]⟩
    have hsum : 0 < x i + (M *ᵥ x) i := hpos
    rwa [hxi, zero_add] at hsum
  · left
    refine ⟨?_, by simp [hMxi]⟩
    have hsum : 0 < x i + (M *ᵥ x) i := hpos
    rwa [hMxi, add_zero] at hsum

end SkewBilinear

section TransposeSymmSkew

variable {K : Type*} [Field K] {n : Type*}

/-- The transpose-symmetric part `(2 : K)⁻¹ • (M + Mᵀ)` of a square matrix `M : Matrix n n K`. -/
def transposeSymmPart (M : Matrix n n K) : Matrix n n K :=
  (2 : K)⁻¹ • (M + Mᵀ)

/-- Definitional unfolding of `Matrix.transposeSymmPart`. -/
theorem transposeSymmPart_def (M : Matrix n n K) :
    M.transposeSymmPart = (2 : K)⁻¹ • (M + Mᵀ) :=
  rfl

@[simp, grind =]
theorem transposeSymmPart_apply (M : Matrix n n K) (i j : n) :
    M.transposeSymmPart i j = (2 : K)⁻¹ * (M i j + M j i) :=
  rfl

/-- The transpose of `M.transposeSymmPart` equals `M.transposeSymmPart`. -/
@[simp]
theorem transpose_transposeSymmPart (M : Matrix n n K) :
    M.transposeSymmPartᵀ = M.transposeSymmPart := by
  rw [transposeSymmPart_def, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- `M.transposeSymmPart` is a symmetric matrix (`Matrix.IsSymm`). -/
theorem isSymm_transposeSymmPart (M : Matrix n n K) : M.transposeSymmPart.IsSymm :=
  M.transpose_transposeSymmPart

/-- The transpose-skew-symmetric part `M - M.transposeSymmPart` of a square matrix
`M : Matrix n n K`. -/
def transposeSkewPart (M : Matrix n n K) : Matrix n n K :=
  M - M.transposeSymmPart

/-- Definitional unfolding of `Matrix.transposeSkewPart`. -/
theorem transposeSkewPart_def (M : Matrix n n K) :
    M.transposeSkewPart = M - M.transposeSymmPart :=
  rfl

@[simp, grind =]
theorem transposeSkewPart_apply (M : Matrix n n K) (i j : n) :
    M.transposeSkewPart i j = M i j - (2 : K)⁻¹ * (M i j + M j i) :=
  rfl

/-- Additive decomposition `M.transposeSymmPart + M.transposeSkewPart = M`. -/
@[simp]
theorem transposeSymmPart_add_transposeSkewPart (M : Matrix n n K) :
    M.transposeSymmPart + M.transposeSkewPart = M :=
  add_sub_cancel _ _

/-- Additive decomposition `M.transposeSkewPart + M.transposeSymmPart = M`. -/
@[simp]
theorem transposeSkewPart_add_transposeSymmPart (M : Matrix n n K) :
    M.transposeSkewPart + M.transposeSymmPart = M :=
  sub_add_cancel _ _

end TransposeSymmSkew

section TransposeSymmSkewCharZero

variable {K : Type*} [Field K] [CharZero K] {n : Type*}

/-- Over a field of characteristic zero, `M.transposeSkewPart` equals `(2 : K)⁻¹ • (M - Mᵀ)`. -/
theorem transposeSkewPart_eq_half_sub (M : Matrix n n K) :
    M.transposeSkewPart = (2 : K)⁻¹ • (M - Mᵀ) := by
  ext i j
  rw [transposeSkewPart_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    smul_eq_mul]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  field_simp [h2]
  ring

/-- Over a field of characteristic zero, `M.transposeSkewPart` is skew-symmetric:
`M.transposeSkewPartᵀ = -M.transposeSkewPart`. -/
@[simp]
theorem transpose_transposeSkewPart (M : Matrix n n K) :
    M.transposeSkewPartᵀ = -M.transposeSkewPart := by
  rw [transposeSkewPart_eq_half_sub, transpose_smul, transpose_sub, transpose_transpose,
    ← smul_neg, neg_sub]

/-- Over a field of characteristic zero, every diagonal entry of `M.transposeSkewPart` vanishes. -/
theorem transposeSkewPart_diag (M : Matrix n n K) (i : n) :
    M.transposeSkewPart i i = 0 := by
  rw [transposeSkewPart_eq_half_sub]
  simp

end TransposeSymmSkewCharZero

/-! ### 2. Tucker's skew-symmetric duality theorem (Tucker 1956) -/

section TuckerSkewSymmetric

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : Type*} [Fintype n]

/-- **Per-coordinate Tucker existence lemma (Tucker 1956).** Over any linearly ordered field `K`,
for every skew-symmetric matrix `M : Matrix n n K` (`Mᵀ = -M`) and every coordinate `i₀ : n`,
there exists `x : n → K` satisfying `0 ≤ M *ᵥ x`, `0 ≤ x`, and `0 < (x + M *ᵥ x) i₀`. -/
theorem exists_nonneg_mulVec_nonneg_and_coord_pos_of_transpose_eq_neg
    {M : Matrix n n K} (hM : Mᵀ = -M) (i₀ : n) :
    ∃ x : n → K, 0 ≤ M *ᵥ x ∧ 0 ≤ x ∧ 0 < (x + M *ᵥ x) i₀ := by
  classical
  let e₀ : n → K := Pi.single i₀ 1
  let A : Matrix (n ⊕ Unit) n K :=
    Matrix.of fun r c ↦ Sum.elim (fun j ↦ -M j c) (fun _ ↦ -(e₀ c) - M i₀ c) r
  let b : n ⊕ Unit → K := Sum.elim 0 fun _ ↦ (-1 : K)
  have hskew (j c : n) : -M j c = M c j := by
    have hjc : Mᵀ j c = (-M) j c := congrFun (congrFun hM j) c
    rw [Matrix.transpose_apply, Matrix.neg_apply] at hjc
    exact hjc.symm
  have hfeas : ∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b := by
    rw [A.exists_nonneg_mulVec_le_iff b]
    intro y hy hAy
    let lam : n → K := fun j ↦ y (Sum.inl j)
    let mu : K := y (Sum.inr ())
    let w : n → K := lam + mu • e₀
    have hlam : ∀ j : n, 0 ≤ lam j := fun j ↦ hy (Sum.inl j)
    have hmu : 0 ≤ mu := hy (Sum.inr ())
    have he₀ : ∀ c : n, 0 ≤ e₀ c := fun c ↦ by
      simp only [e₀, Pi.single_apply]
      split_ifs <;> norm_num
    have hw : ∀ c : n, 0 ≤ w c := fun c ↦
      add_nonneg (hlam c) (mul_nonneg hmu (he₀ c))
    have hAt_eq (c : n) : (Aᵀ *ᵥ y) c = (M *ᵥ w) c - mu * e₀ c := by
      have hMe₀ : (M *ᵥ (mu • e₀)) c = M c i₀ * mu := by
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, e₀, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hMlam : (M *ᵥ lam) c = ∑ j : n, -M j c * lam j := by
        simp only [mulVec, dotProduct, hskew]
      have hAt_lhs : (Aᵀ *ᵥ y) c = (∑ j : n, -M j c * lam j) + (-e₀ c - M i₀ c) * mu := by
        simp [A, lam, mu, mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hAt_lhs, show w = lam + mu • e₀ from rfl, mulVec_add, Pi.add_apply, hMlam, hMe₀,
        ← hskew i₀ c]
      ring
    have hle (c : n) : mu * e₀ c ≤ (M *ᵥ w) c := by
      have hc : 0 ≤ (Aᵀ *ᵥ y) c := hAy c
      rw [hAt_eq c] at hc
      exact sub_nonneg.mp hc
    have hsum_le : ∑ c : n, w c * (mu * e₀ c) ≤ ∑ c : n, w c * (M *ᵥ w) c :=
      Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hle c) (hw c)
    have hwMw : ∑ c : n, w c * (M *ᵥ w) c = 0 :=
      dotProduct_mulVec_eq_zero_of_transpose_eq_neg hM w
    have hsum_lhs : ∑ c : n, w c * (mu * e₀ c) = lam i₀ * mu + mu * mu := by
      simp only [e₀, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hwMw, hsum_lhs] at hsum_le
    have hlam_mu : 0 ≤ lam i₀ * mu := mul_nonneg (hlam i₀) hmu
    have hmu_sq_nonpos : mu * mu ≤ 0 := by linarith
    have hmu_zero : mu = 0 :=
      mul_self_eq_zero.mp (le_antisymm hmu_sq_nonpos (mul_self_nonneg mu))
    have hby : b ⬝ᵥ y = -mu := by
      simp [b, mu, dotProduct, Fintype.sum_sum_type]
    rw [hby, hmu_zero, neg_zero]
  obtain ⟨x, hx0, hAx⟩ := hfeas
  refine ⟨x, fun j ↦ ?_, hx0, ?_⟩
  · have hj : (A *ᵥ x) (Sum.inl j) ≤ 0 := by simpa [b] using hAx (Sum.inl j)
    have hAj : (A *ᵥ x) (Sum.inl j) = -(M *ᵥ x) j := by
      simp [A, mulVec, dotProduct, Finset.sum_neg_distrib]
    rw [hAj] at hj
    exact neg_nonpos.mp hj
  · have hr : (A *ᵥ x) (Sum.inr ()) ≤ -1 := by simpa [b] using hAx (Sum.inr ())
    have hAr : (A *ᵥ x) (Sum.inr ()) = -(x i₀ + (M *ᵥ x) i₀) := by
      simp only [A, mulVec, dotProduct, of_apply, Sum.elim_inr, e₀, Pi.single_apply, sub_mul,
        neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hAr] at hr
    have hone : (1 : K) ≤ x i₀ + (M *ᵥ x) i₀ := neg_le_neg_iff.mp hr
    exact zero_lt_one.trans_le hone

/-- **Tucker's Skew-Symmetric Duality Theorem (Tucker 1956).** Over any linearly ordered field `K`,
every skew-symmetric matrix `M : Matrix n n K` (`Mᵀ = -M`) admits a vector `x : n → K` such that
`0 ≤ M *ᵥ x`, `0 ≤ x`, and `0 < (x + M *ᵥ x) i` for every `i : n`. -/
theorem exists_nonneg_mulVec_nonneg_and_add_pos_of_transpose_eq_neg
    {M : Matrix n n K} (hM : Mᵀ = -M) :
    ∃ x : n → K, 0 ≤ M *ᵥ x ∧ 0 ≤ x ∧ ∀ i : n, 0 < (x + M *ᵥ x) i := by
  choose xk hxk using exists_nonneg_mulVec_nonneg_and_coord_pos_of_transpose_eq_neg hM
  let x : n → K := ∑ k : n, xk k
  have hMx : M *ᵥ x = ∑ k : n, M *ᵥ xk k := by
    ext i
    simp only [x, mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [hMx]
    intro i
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ (hxk k).1 i
  · intro i
    simp only [x, Finset.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ (hxk k).2.1 i
  · intro i
    have hadd : (x + M *ᵥ x) i = ∑ k : n, (xk k + M *ᵥ xk k) i := by
      simp only [Pi.add_apply, x, hMx, Finset.sum_apply, Finset.sum_add_distrib]
    rw [hadd]
    exact Finset.sum_pos'
      (fun k _ ↦ add_nonneg ((hxk k).2.1 i) ((hxk k).1 i))
      ⟨i, Finset.mem_univ i, (hxk i).2.2⟩

end TuckerSkewSymmetric

/-- **Tucker's Skew-Symmetric Duality Theorem over `ℝ` (`Fin n` coordinates).** For every `n : ℕ`
and every real skew-symmetric matrix `M : Matrix (Fin n) (Fin n) ℝ` (`Mᵀ = -M`), there exists
`x : Fin n → ℝ` such that `0 ≤ M *ᵥ x`, `0 ≤ x`, and `0 < (x + M *ᵥ x) i` for all `i : Fin n`. -/
theorem exists_tucker_skewSymmetric_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = -M) :
    ∃ x : Fin n → ℝ, 0 ≤ M *ᵥ x ∧ 0 ≤ x ∧ ∀ i : Fin n, 0 < (x + M *ᵥ x) i :=
  exists_nonneg_mulVec_nonneg_and_add_pos_of_transpose_eq_neg hM

end Matrix

/-! ### 3. Tucker's homogeneous theorems of the alternative -/

namespace LinearProgramming

section HomogeneousAlternatives

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Tucker's strictly complementary inequality pair theorem.** Over any linearly ordered field
`K`, for every matrix `A : Matrix m n K`, there exist `x : n → K` and `y : m → K` satisfying
`0 ≤ x`, `0 ≤ y`, `A *ᵥ x ≤ 0`, `0 ≤ Aᵀ *ᵥ y`, `0 < (y - A *ᵥ x) i` for all `i : m`, and
`0 < (x + Aᵀ *ᵥ y) j` for all `j : n`. -/
theorem exists_tucker_ineq_pair (A : Matrix m n K) :
    ∃ (x : n → K) (y : m → K),
      0 ≤ x ∧ 0 ≤ y ∧ A *ᵥ x ≤ 0 ∧ 0 ≤ Aᵀ *ᵥ y ∧
      (∀ i : m, 0 < (y - A *ᵥ x) i) ∧ ∀ j : n, 0 < (x + Aᵀ *ᵥ y) j := by
  let M : Matrix (m ⊕ n) (m ⊕ n) K := Matrix.fromBlocks 0 (-A) Aᵀ 0
  have hM : Mᵀ = -M := by
    simp [M, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  obtain ⟨z, hMz, hz, hpos⟩ :=
    Matrix.exists_nonneg_mulVec_nonneg_and_add_pos_of_transpose_eq_neg hM
  let y : m → K := z ∘ Sum.inl
  let x : n → K := z ∘ Sum.inr
  have hMz_eq : M *ᵥ z = Sum.elim (-(A *ᵥ x)) (Aᵀ *ᵥ y) := by
    simp [M, y, x, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
  refine ⟨x, y, fun j ↦ hz (Sum.inr j), fun i ↦ hz (Sum.inl i), fun i ↦ ?_, fun j ↦ ?_,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi : 0 ≤ (M *ᵥ z) (Sum.inl i) := hMz (Sum.inl i)
    rw [hMz_eq, Sum.elim_inl, Pi.neg_apply] at hi
    exact neg_nonneg.mp hi
  · have hj : 0 ≤ (M *ᵥ z) (Sum.inr j) := hMz (Sum.inr j)
    rwa [hMz_eq, Sum.elim_inr] at hj
  · have hi : 0 < (z + M *ᵥ z) (Sum.inl i) := hpos (Sum.inl i)
    simpa [y, hMz_eq, sub_eq_add_neg] using hi
  · have hj : 0 < (z + M *ᵥ z) (Sum.inr j) := hpos (Sum.inr j)
    simpa [x, hMz_eq] using hj

/-- **Tucker's Homogeneous Theorem of the Alternative (Tucker 1956).** Over any linearly ordered
field `K`, for every matrix `A : Matrix m n K`, there exist `x : n → K` and `u : m → K` such that
`0 ≤ x`, `A *ᵥ x = 0`, `0 ≤ Aᵀ *ᵥ u`, and `0 < (x + Aᵀ *ᵥ u) j` for every `j : n`. -/
theorem exists_tucker_homogeneous (A : Matrix m n K) :
    ∃ (x : n → K) (u : m → K),
      0 ≤ x ∧ A *ᵥ x = 0 ∧ 0 ≤ Aᵀ *ᵥ u ∧ ∀ j : n, 0 < (x + Aᵀ *ᵥ u) j := by
  obtain ⟨x, y, hx, -, hAx_le, hAty, -, hpos⟩ :=
    exists_tucker_ineq_pair (Matrix.fromRows A (-A))
  let u : m → K := (y ∘ Sum.inl) - (y ∘ Sum.inr)
  have hAt_eq : (Matrix.fromRows A (-A))ᵀ *ᵥ y = Aᵀ *ᵥ u := by
    rw [Matrix.transpose_fromRows, Matrix.transpose_neg, Matrix.fromCols_mulVec,
      Matrix.neg_mulVec, ← sub_eq_add_neg, ← Matrix.mulVec_sub]
  have hAx_zero : A *ᵥ x = 0 := by
    ext i
    have hle : (A *ᵥ x) i ≤ 0 := by
      simpa [Matrix.fromRows_mulVec] using hAx_le (Sum.inl i)
    have hge : 0 ≤ (A *ᵥ x) i := by
      have hinr := hAx_le (Sum.inr i)
      rw [Matrix.fromRows_mulVec, Sum.elim_inr, Matrix.neg_mulVec, Pi.neg_apply] at hinr
      exact neg_nonpos.mp hinr
    exact le_antisymm hle hge
  rw [hAt_eq] at hAty hpos
  exact ⟨x, u, hx, hAx_zero, hAty, hpos⟩

/-- **Strict complementary orthogonality form of Tucker's homogeneous theorem.** Over any linearly
ordered field `K`, for every matrix `A : Matrix m n K`, there exist `x : n → K` and `u : m → K`
satisfying `0 ≤ x`, `A *ᵥ x = 0`, `0 ≤ Aᵀ *ᵥ u`, and `Xor (0 < x j) (0 < (Aᵀ *ᵥ u) j)` for every
column index `j : n`. -/
theorem exists_tucker_homogeneous_xor_pos (A : Matrix m n K) :
    ∃ (x : n → K) (u : m → K),
      0 ≤ x ∧ A *ᵥ x = 0 ∧ 0 ≤ Aᵀ *ᵥ u ∧ ∀ j : n, Xor (0 < x j) (0 < (Aᵀ *ᵥ u) j) := by
  obtain ⟨x, u, hx, hAx, hAtu, hpos⟩ := exists_tucker_homogeneous A
  refine ⟨x, u, hx, hAx, hAtu, fun j ↦ ?_⟩
  have hdot : x ⬝ᵥ (Aᵀ *ᵥ u) = 0 := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, hAx, dotProduct_zero]
  have hj_zero : x j * (Aᵀ *ᵥ u) j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hx k) (hAtu k)).mp hdot j
      (Finset.mem_univ j)
  rcases mul_eq_zero.mp hj_zero with hxj | hAtuj
  · right
    refine ⟨?_, by simp [hxj]⟩
    have hsum : 0 < x j + (Aᵀ *ᵥ u) j := hpos j
    rwa [hxj, zero_add] at hsum
  · left
    refine ⟨?_, by simp [hAtuj]⟩
    have hsum : 0 < x j + (Aᵀ *ᵥ u) j := hpos j
    rwa [hAtuj, add_zero] at hsum

end HomogeneousAlternatives

end LinearProgramming

/-! ### 4. Nontrivial Rock–Paper–Scissors benchmark and hypothesis sharpness -/

namespace Matrix

/-- The `3 × 3` Rock–Paper–Scissors skew-symmetric payoff matrix on `Fin 3 → ℝ` with rows
`(0, 1, -1)`, `(-1, 0, 1)`, and `(1, -1, 0)`. -/
noncomputable def rpsMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -1
    else 0

/-- Definitional unfolding of `Matrix.rpsMatrix`. -/
theorem rpsMatrix_def :
    rpsMatrix = Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (1 : ℝ)
      else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -1
      else 0 :=
  rfl

@[simp, grind =]
theorem rpsMatrix_apply (i j : Fin 3) :
    rpsMatrix i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -1
      else 0 :=
  rfl

/-- `Matrix.rpsMatrix` is skew-symmetric: `rpsMatrixᵀ = -rpsMatrix`. -/
@[simp]
theorem transpose_rpsMatrix : rpsMatrixᵀ = -rpsMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- No standard basis vector `Pi.single i 1` (`i : Fin 3`) satisfies
`0 ≤ rpsMatrix *ᵥ Pi.single i 1`: every pure strategy incurs a strictly negative payoff `-1`
against its counter-strategy, so Tucker witnesses for `rpsMatrix` cannot be supported on a single
coordinate. -/
theorem not_nonneg_rpsMatrix_mulVec_single (i : Fin 3) :
    ¬ 0 ≤ rpsMatrix *ᵥ Pi.single i (1 : ℝ) := by
  intro h
  fin_cases i
  · have h1 := h 1
    norm_num [mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] at h1
  · have h2 := h 2
    norm_num [mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] at h2
  · have h0 := h 0
    norm_num [mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] at h0

/-- The equal-weight vector `fun _ ↦ 1` lies in the kernel of `rpsMatrix`. -/
@[simp]
theorem rpsMatrix_mulVec_ones : rpsMatrix *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
  ext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three]

/-- Explicit positive Tucker witness for `Matrix.rpsMatrix`: the all-ones vector `fun _ ↦ 1`
satisfies `0 ≤ rpsMatrix *ᵥ (fun _ ↦ 1)`, `0 ≤ (fun _ ↦ 1)`, and
`0 < ((fun _ ↦ 1) + rpsMatrix *ᵥ (fun _ ↦ 1)) i` for every `i : Fin 3`. -/
theorem rpsMatrix_tucker_ones_witness :
    0 ≤ rpsMatrix *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) ∧
      0 ≤ (fun _ : Fin 3 ↦ (1 : ℝ)) ∧
      ∀ i : Fin 3, 0 < ((fun _ : Fin 3 ↦ (1 : ℝ)) + rpsMatrix *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ))) i := by
  rw [rpsMatrix_mulVec_ones]
  exact ⟨le_rfl, fun _ ↦ zero_le_one, fun _ ↦ by norm_num⟩

/-- **Sharpness of skew-symmetry (`Mᵀ = -M`) in Tucker's theorem on `Fin 2 → ℝ`.** For the
symmetric negative identity matrix `M = -(1 : Matrix (Fin 2) (Fin 2) ℝ)`, `Mᵀ ≠ -M` and there is
no `x : Fin 2 → ℝ` satisfying `0 ≤ M *ᵥ x`, `0 ≤ x`, and `0 < (x + M *ᵥ x) i` for all
`i : Fin 2`. -/
theorem neg_one_fin2_not_skew_and_not_exists_tucker :
    (-(1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ ≠ -(-(1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ¬ ∃ x : Fin 2 → ℝ,
          0 ≤ (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x ∧
          0 ≤ x ∧
          ∀ i : Fin 2, 0 < (x + (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) i := by
  refine ⟨?_, ?_⟩
  · intro hskew
    have h00 := congrFun (congrFun hskew 0) 0
    norm_num at h00
  · rintro ⟨x, -, -, hpos⟩
    have h0 := hpos 0
    simp [neg_mulVec, one_mulVec] at h0

end Matrix
