module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Block Matrices, Full Row Rank, Inverse Square Roots, and Double Saddle-Point Systems

Reusable block-matrix and saddle-point infrastructure for numerical linear algebra:

1. **Full row rank (`Matrix.HasFullRowRank`)**: surjectivity of `B.mulVecLin`, equivalence with
   injectivity of `Bᵀ.mulVec` over `ℝ`, positive-definiteness of `B * A * Bᵀ`, `B * Bᵀ`, and
   `B * A⁻¹ * Bᵀ`, block-column and invertible-factor preservation, and `Fin 2` witnesses.
2. **3×3 block vectors and matrices (`Matrix.vec3`, `Matrix.fromBlocks3`)**: component evaluation,
   algebraic operations, matrix multiplication, block matrix-vector products, block-triangular and
   block-diagonal determinants, unit criteria, and explicit block-diagonal inverses.
3. **SPD inverse square roots and nested Schur complements (`Matrix.PosDef.invSqrt`,
   `Matrix.schurComplement1`, `Matrix.schurComplement2`)**: symmetry, invertibility,
   positive-definiteness, congruence preservation, nested Schur complement positive-definiteness,
   and row-orthonormalization of normalized coupling blocks.
4. **Generalized and double saddle-point matrices (`Matrix.generalizedSaddleMatrix`,
   `Matrix.doubleSaddleMatrix`, `Matrix.symmDoubleSaddleMatrix`)**: sign-diagonal symmetrization,
   explicit block LDU factorization, determinant formula, nonsingularity and unique solvability
   under SPD and full-row-rank hypotheses, and a concrete `Fin 2` / `Fin 1` / `Fin 1` witness.

## Main declarations

- Full row rank: `Matrix.HasFullRowRank`, `Matrix.hasFullRowRank_def`,
  `Matrix.hasFullRowRank_iff_surjective_mulVec`, `Matrix.HasFullRowRank.surjective_mulVec`,
  `Matrix.HasFullRowRank.transpose_mulVec_injective`,
  `Matrix.HasFullRowRank.transpose_mulVec_eq_zero_iff`,
  `Matrix.hasFullRowRank_iff_transpose_mulVec_injective`,
  `Matrix.HasFullRowRank.posDef_mul_mul_transpose`, `Matrix.HasFullRowRank.posDef_mul_transpose`,
  `Matrix.HasFullRowRank.posDef_mul_inv_mul_transpose`, `Matrix.HasFullRowRank.fromCols_left`,
  `Matrix.HasFullRowRank.mul_left_of_isUnit`, `Matrix.HasFullRowRank.mul_right_of_isUnit`,
  `Matrix.exists_hasFullRowRank_fin_two`, `Matrix.exists_not_hasFullRowRank_fin_two`.
- 3×3 block vectors & matrices: `Matrix.vec3`, `Matrix.vec3_def`, `Matrix.vec3_add_vec3`,
  `Matrix.vec3_ext_iff`, `Matrix.vec3_eq_zero_iff`, `Matrix.vec3_map`, `Matrix.dotProduct_vec3`,
  `Matrix.vec3_surjective`, `Matrix.fromBlocks3`, `Matrix.fromBlocks3_def`,
  `Matrix.fromBlocks3_ext_iff`, `Matrix.fromBlocks3_add`, `Matrix.fromBlocks3_sub`,
  `Matrix.fromBlocks3_neg`, `Matrix.fromBlocks3_smul`, `Matrix.fromBlocks3_zero`,
  `Matrix.fromBlocks3_one`, `Matrix.fromBlocks3_transpose`, `Matrix.fromBlocks3_conjTranspose`,
  `Matrix.fromBlocks3_map`, `Matrix.fromBlocks3_mul`, `Matrix.fromBlocks3_mulVec_vec3`,
  `Matrix.det_fromBlocks3_lowerTriangular`, `Matrix.det_fromBlocks3_upperTriangular`,
  `Matrix.det_fromBlocks3_diagonal`, `Matrix.isUnit_fromBlocks3_lowerTriangular_iff`,
  `Matrix.isUnit_fromBlocks3_upperTriangular_iff`, `Matrix.isUnit_fromBlocks3_diagonal_iff`,
  `Matrix.fromBlocks3_diagonal_inv`.
- SPD inverse square roots & nested Schur complements: `Matrix.PosDef.invSqrt`,
  `Matrix.PosDef.invSqrt_def`, `Matrix.PosDef.isUnit_invSqrt`, `Matrix.PosDef.isSymm_invSqrt`,
  `Matrix.PosDef.posDef_invSqrt`, `Matrix.PosDef.invSqrt_mul_invSqrt`,
  `Matrix.PosDef.invSqrt_mul_self_mul_invSqrt`, `Matrix.PosDef.sqrt_mul_invSqrt`,
  `Matrix.PosDef.invSqrt_mul_sqrt`, `Matrix.PosDef.isSymm_invSqrt_mul_mul_invSqrt`,
  `Matrix.PosDef.posDef_invSqrt_mul_mul_invSqrt`, `Matrix.schurComplement1`,
  `Matrix.schurComplement2`, `Matrix.schurComplement1_def`, `Matrix.schurComplement2_def`,
  `Matrix.PosDef.posDef_schurComplement1`, `Matrix.PosDef.posDef_schurComplement2`,
  `Matrix.PosDef.isUnit_schurComplement1`, `Matrix.PosDef.isUnit_schurComplement2`,
  `Matrix.PosDef.normalizedBlock_mul_transpose`.
- Generalized & double saddle-point matrices: `Matrix.generalizedSaddleMatrix`,
  `Matrix.doubleSaddleMatrix`, `Matrix.symmDoubleSaddleMatrix`,
  `Matrix.generalizedSaddleMatrix_def`, `Matrix.doubleSaddleMatrix_def`,
  `Matrix.symmDoubleSaddleMatrix_def`, `Matrix.doubleSaddleMatrix_eq_fromBlocks3`,
  `Matrix.symmDoubleSaddleMatrix_eq_signDiag_mul_doubleSaddleMatrix`,
  `Matrix.isSymm_symmDoubleSaddleMatrix`, `Matrix.doubleSaddleMatrix_eq_ldu`,
  `Matrix.det_doubleSaddleMatrix`, `Matrix.isUnit_doubleSaddleMatrix_of_isUnit_schur`,
  `Matrix.isUnit_doubleSaddleMatrix_of_posDef`,
  `Matrix.existsUnique_doubleSaddleMatrix_mulVec_of_posDef`,
  `Matrix.exists_doubleSaddleMatrix_posDef_witness`.

## References

* Filippo Zanetti, Jacek Gondzio, *A new stopping criterion for Krylov solvers applied in
  Interior Point Methods*, arXiv:2106.16090 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped MatrixOrder

namespace Matrix

/-! ### 1. Full Row Rank -/

section FullRowRank

variable {m n R : Type*} [CommRing R]

/-- A matrix `B : Matrix m n R` has full row rank if its matrix-vector linear map `B.mulVecLin`
is surjective. -/
def HasFullRowRank [Fintype n] (B : Matrix m n R) : Prop :=
  Function.Surjective B.mulVecLin

/-- Definitional unfolding of `Matrix.HasFullRowRank`. -/
theorem hasFullRowRank_def [Fintype n] (B : Matrix m n R) :
    B.HasFullRowRank ↔ Function.Surjective B.mulVecLin := by rfl

/-- `B` has full row rank if and only if `B.mulVec` is surjective. -/
theorem hasFullRowRank_iff_surjective_mulVec [Fintype n] {B : Matrix m n R} :
    B.HasFullRowRank ↔ Function.Surjective B.mulVec := by rfl

/-- If `B` has full row rank, then `B.mulVec` is surjective. -/
theorem HasFullRowRank.surjective_mulVec [Fintype n] {B : Matrix m n R} (hB : B.HasFullRowRank) :
    Function.Surjective B.mulVec :=
  hB

/-- If `B₁` has full row rank, then horizontal concatenation `fromCols B₁ B₂` has full row rank. -/
theorem HasFullRowRank.fromCols_left {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {B₁ : Matrix m n₁ R} (hB₁ : B₁.HasFullRowRank) (B₂ : Matrix m n₂ R) :
    (fromCols B₁ B₂).HasFullRowRank := by
  intro y
  obtain ⟨x, hx⟩ := hB₁.surjective_mulVec y
  refine ⟨Sum.elim x 0, ?_⟩
  change fromCols B₁ B₂ *ᵥ Sum.elim x 0 = y
  rw [fromCols_mulVec_sumElim, hx, mulVec_zero, add_zero]

/-- Left multiplication by an invertible matrix preserves full row rank. -/
theorem HasFullRowRank.mul_left_of_isUnit [Fintype m] [Fintype n] [DecidableEq m]
    {P : Matrix m m R} {B : Matrix m n R} (hP : IsUnit P) (hB : B.HasFullRowRank) :
    (P * B).HasFullRowRank := by
  obtain ⟨u, rfl⟩ := hP
  intro y
  obtain ⟨x, hx⟩ := hB.surjective_mulVec ((↑u⁻¹ : Matrix m m R) *ᵥ y)
  refine ⟨x, ?_⟩
  change ((↑u : Matrix m m R) * B) *ᵥ x = y
  rw [← mulVec_mulVec, hx, mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- Right multiplication by an invertible matrix preserves full row rank. -/
theorem HasFullRowRank.mul_right_of_isUnit [Fintype n] [DecidableEq n]
    {B : Matrix m n R} {Q : Matrix n n R} (hB : B.HasFullRowRank) (hQ : IsUnit Q) :
    (B * Q).HasFullRowRank := by
  obtain ⟨u, rfl⟩ := hQ
  intro y
  obtain ⟨x, hx⟩ := hB.surjective_mulVec y
  refine ⟨(↑u⁻¹ : Matrix n n R) *ᵥ x, ?_⟩
  change (B * (↑u : Matrix n n R)) *ᵥ ((↑u⁻¹ : Matrix n n R) *ᵥ x) = y
  rw [mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, hx]

end FullRowRank

section FullRowRankReal

variable {m n : Type*} [Fintype n]

/-- Over `ℝ`, if `B` has full row rank then `Bᵀ.mulVec` is injective. -/
theorem HasFullRowRank.transpose_mulVec_injective [Fintype m] {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank) : Function.Injective Bᵀ.mulVec := by
  intro y₁ y₂ hy
  have hsub : Bᵀ *ᵥ (y₁ - y₂) = 0 := by rw [mulVec_sub, hy, sub_self]
  obtain ⟨x, hx⟩ := hB.surjective_mulVec (y₁ - y₂)
  have hdot : (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = 0 := by
    calc (y₁ - y₂) ⬝ᵥ (y₁ - y₂)
        = (y₁ - y₂) ⬝ᵥ (B *ᵥ x) := by rw [hx]
      _ = ((y₁ - y₂) ᵥ* B) ⬝ᵥ x := by rw [dotProduct_mulVec]
      _ = (Bᵀ *ᵥ (y₁ - y₂)) ⬝ᵥ x := by rw [mulVec_transpose]
      _ = 0 := by rw [hsub, zero_dotProduct]
  have hstar : star (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = 0 := by simpa using hdot
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hstar)

/-- Over `ℝ`, if `B` has full row rank then `Bᵀ *ᵥ y = 0` holds if and only if `y = 0`. -/
theorem HasFullRowRank.transpose_mulVec_eq_zero_iff [Fintype m] {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank) {y : m → ℝ} : Bᵀ *ᵥ y = 0 ↔ y = 0 :=
  ⟨fun hy ↦ hB.transpose_mulVec_injective (by simpa only [mulVec_zero] using hy),
    fun hy ↦ by rw [hy, mulVec_zero]⟩

/-- Over `ℝ`, `B` has full row rank if and only if `Bᵀ.mulVec` is injective. -/
theorem hasFullRowRank_iff_transpose_mulVec_injective [Fintype m] {B : Matrix m n ℝ} :
    B.HasFullRowRank ↔ Function.Injective Bᵀ.mulVec := by
  refine ⟨HasFullRowRank.transpose_mulVec_injective, fun hinj ↦ ?_⟩
  classical
  have hpos : (B * Bᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      PosDef.conjTranspose_mul_self Bᵀ hinj
  obtain ⟨u, hu⟩ := hpos.isUnit
  intro y
  refine ⟨Bᵀ *ᵥ ((↑u⁻¹ : Matrix m m ℝ) *ᵥ y), ?_⟩
  change B *ᵥ (Bᵀ *ᵥ ((↑u⁻¹ : Matrix m m ℝ) *ᵥ y)) = y
  rw [mulVec_mulVec, mulVec_mulVec, ← hu, Units.mul_inv, one_mulVec]

/-- Over `ℝ`, conjugating a positive-definite matrix `A` by a full-row-rank matrix `B` yields a
positive-definite matrix `B * A * Bᵀ`. -/
theorem HasFullRowRank.posDef_mul_mul_transpose [Finite m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank) (hA : A.PosDef) : (B * A * Bᵀ).PosDef := by
  have := Fintype.ofFinite m
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hA.conjTranspose_mul_mul_same hB.transpose_mulVec_injective

/-- Over `ℝ`, if `B` has full row rank then the Gram matrix `B * Bᵀ` is positive definite. -/
theorem HasFullRowRank.posDef_mul_transpose [Finite m] {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank) : (B * Bᵀ).PosDef := by
  classical
  simpa only [Matrix.mul_one] using hB.posDef_mul_mul_transpose PosDef.one

/-- Over `ℝ`, if `A` is positive definite and `B` has full row rank then `B * A⁻¹ * Bᵀ` is
positive definite. -/
theorem HasFullRowRank.posDef_mul_inv_mul_transpose [Finite m] [DecidableEq n] {A : Matrix n n ℝ}
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) (hA : A.PosDef) :
    (B * A⁻¹ * Bᵀ).PosDef :=
  hB.posDef_mul_mul_transpose hA.inv

/-- Non-vacuity witness: there exists a full-row-rank `2 × 2` real matrix. -/
theorem exists_hasFullRowRank_fin_two : ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.HasFullRowRank :=
  ⟨1, fun y ↦ ⟨y, by change (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y = y; rw [one_mulVec]⟩⟩

/-- Non-tautology witness: there exists a `2 × 2` real matrix without full row rank. -/
theorem exists_not_hasFullRowRank_fin_two : ∃ B : Matrix (Fin 2) (Fin 2) ℝ, ¬ B.HasFullRowRank := by
  refine ⟨0, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.surjective_mulVec (fun _ ↦ (1 : ℝ))
  have h0 : ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) 0 = 1 := congrFun hx 0
  simp only [zero_mulVec, Pi.zero_apply, zero_ne_one] at h0

end FullRowRankReal

/-! ### 2. 3×3 Block Vectors and Matrices -/

section Vec3

variable {n m l α : Type*}

/-- Concatenate three vectors `x : n → α`, `y : m → α`, and `z : l → α` into a 3-block vector on
`(n ⊕ m) ⊕ l`. -/
def vec3 (x : n → α) (y : m → α) (z : l → α) : (n ⊕ m) ⊕ l → α :=
  Sum.elim (Sum.elim x y) z

/-- Definitional unfolding of `Matrix.vec3`. -/
theorem vec3_def (x : n → α) (y : m → α) (z : l → α) :
    vec3 x y z = Sum.elim (Sum.elim x y) z := by rfl

@[simp, grind =] theorem vec3_inl_inl (x : n → α) (y : m → α) (z : l → α) (i : n) :
    vec3 x y z (Sum.inl (Sum.inl i)) = x i := by rfl

@[simp, grind =] theorem vec3_inl_inr (x : n → α) (y : m → α) (z : l → α) (j : m) :
    vec3 x y z (Sum.inl (Sum.inr j)) = y j := by rfl

@[simp, grind =] theorem vec3_inr (x : n → α) (y : m → α) (z : l → α) (k : l) :
    vec3 x y z (Sum.inr k) = z k := by rfl

@[simp, grind =] theorem vec3_zero [Zero α] : vec3 (0 : n → α) (0 : m → α) (0 : l → α) = 0 := by
  ext ((i | j) | k) <;> rfl

@[simp, grind =] theorem vec3_add_vec3 [Add α] (x₁ x₂ : n → α) (y₁ y₂ : m → α) (z₁ z₂ : l → α) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext ((i | j) | k) <;> rfl

@[simp, grind =] theorem vec3_sub [Sub α] (x₁ x₂ : n → α) (y₁ y₂ : m → α) (z₁ z₂ : l → α) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext ((i | j) | k) <;> rfl

@[simp, grind =] theorem vec3_neg [Neg α] (x : n → α) (y : m → α) (z : l → α) :
    -vec3 x y z = vec3 (-x) (-y) (-z) := by
  ext ((i | j) | k) <;> rfl

@[simp, grind =] theorem vec3_smul {R : Type*} [SMul R α] (c : R) (x : n → α) (y : m → α)
    (z : l → α) : c • vec3 x y z = vec3 (c • x) (c • y) (c • z) := by
  ext ((i | j) | k) <;> rfl

/-- Two 3-block vectors are equal if and only if each of their three blocks are equal. -/
@[simp]
theorem vec3_ext_iff {x₁ x₂ : n → α} {y₁ y₂ : m → α} {z₁ z₂ : l → α} :
    vec3 x₁ y₁ z₁ = vec3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hx, hy, hz⟩ ↦ by rw [hx, hy, hz]⟩
  · ext i; exact congrFun h (Sum.inl (Sum.inl i))
  · ext j; exact congrFun h (Sum.inl (Sum.inr j))
  · ext k; exact congrFun h (Sum.inr k)

/-- A 3-block vector vanishes if and only if all three of its blocks vanish. -/
@[simp]
theorem vec3_eq_zero_iff [Zero α] {x : n → α} {y : m → α} {z : l → α} :
    vec3 x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [← vec3_zero, vec3_ext_iff]

/-- Composing a function with a 3-block vector acts blockwise. -/
theorem vec3_map {β : Type*} (f : α → β) (x : n → α) (y : m → α) (z : l → α) :
    f ∘ vec3 x y z = vec3 (f ∘ x) (f ∘ y) (f ∘ z) := by
  ext ((i | j) | k) <;> rfl

/-- The dot product of two 3-block vectors is the sum of the three block dot products. -/
theorem dotProduct_vec3 [Fintype n] [Fintype m] [Fintype l] [Mul α] [AddCommMonoid α]
    (x₁ x₂ : n → α) (y₁ y₂ : m → α) (z₁ z₂ : l → α) :
    vec3 x₁ y₁ z₁ ⬝ᵥ vec3 x₂ y₂ z₂ = x₁ ⬝ᵥ x₂ + y₁ ⬝ᵥ y₂ + z₁ ⬝ᵥ z₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, vec3_inl_inl, vec3_inl_inr, vec3_inr]

/-- Every vector on `(n ⊕ m) ⊕ l` decomposes canonically as a `Matrix.vec3`. -/
theorem vec3_surjective (v : (n ⊕ m) ⊕ l → α) :
    vec3 (fun i ↦ v (Sum.inl (Sum.inl i))) (fun j ↦ v (Sum.inl (Sum.inr j)))
      (fun k ↦ v (Sum.inr k)) = v := by
  ext ((i | j) | k) <;> rfl

end Vec3

section FromBlocks3

variable {n₁ m₁ l₁ n₂ m₂ l₂ α : Type*}

/-- Form a 3×3 block matrix on `((n₁ ⊕ m₁) ⊕ l₁) × ((n₂ ⊕ m₂) ⊕ l₂)` from nine blocks. -/
def fromBlocks3
    (A₁₁ : Matrix n₁ n₂ α) (A₁₂ : Matrix n₁ m₂ α) (A₁₃ : Matrix n₁ l₂ α)
    (A₂₁ : Matrix m₁ n₂ α) (A₂₂ : Matrix m₁ m₂ α) (A₂₃ : Matrix m₁ l₂ α)
    (A₃₁ : Matrix l₁ n₂ α) (A₃₂ : Matrix l₁ m₂ α) (A₃₃ : Matrix l₁ l₂ α) :
    Matrix ((n₁ ⊕ m₁) ⊕ l₁) ((n₂ ⊕ m₂) ⊕ l₂) α :=
  fromBlocks (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (fromRows A₁₃ A₂₃) (fromCols A₃₁ A₃₂) A₃₃

section FromBlocks3Unary

variable (A₁₁ : Matrix n₁ n₂ α) (A₁₂ : Matrix n₁ m₂ α) (A₁₃ : Matrix n₁ l₂ α)
variable (A₂₁ : Matrix m₁ n₂ α) (A₂₂ : Matrix m₁ m₂ α) (A₂₃ : Matrix m₁ l₂ α)
variable (A₃₁ : Matrix l₁ n₂ α) (A₃₂ : Matrix l₁ m₂ α) (A₃₃ : Matrix l₁ l₂ α)

/-- Definitional unfolding of `Matrix.fromBlocks3`. -/
theorem fromBlocks3_def :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ =
      fromBlocks (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (fromRows A₁₃ A₂₃) (fromCols A₃₁ A₃₂) A₃₃ := by
  rfl

@[simp, grind =] theorem fromBlocks3_apply₁₁ (i : n₁) (j : n₂) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = A₁₁ i j := by rfl

@[simp, grind =] theorem fromBlocks3_apply₁₂ (i : n₁) (j : m₂) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = A₁₂ i j := by rfl

@[simp, grind =] theorem fromBlocks3_apply₁₃ (i : n₁) (j : l₂) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inl i)) (Sum.inr j) = A₁₃ i j := by rfl

@[simp, grind =] theorem fromBlocks3_apply₂₁ (i : m₁) (j : n₂) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) = A₂₁ i j := by rfl

@[simp, grind =] theorem fromBlocks3_apply₂₂ (i : m₁) (j : m₂) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) = A₂₂ i j := by rfl

@[simp, grind =] theorem fromBlocks3_apply₂₃ (i : m₁) (j : l₂) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inr i)) (Sum.inr j) = A₂₃ i j := by rfl

@[simp, grind =] theorem fromBlocks3_apply₃₁ (i : l₁) (j : n₂) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr i) (Sum.inl (Sum.inl j)) = A₃₁ i j := by rfl

@[simp, grind =] theorem fromBlocks3_apply₃₂ (i : l₁) (j : m₂) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr i) (Sum.inl (Sum.inr j)) = A₃₂ i j := by rfl

@[simp, grind =] theorem fromBlocks3_apply₃₃ (i : l₁) (j : l₂) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr i) (Sum.inr j) = A₃₃ i j := by rfl

/-- Negation of a 3×3 block matrix acts blockwise. -/
theorem fromBlocks3_neg [Neg α] :
    -fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ =
      fromBlocks3 (-A₁₁) (-A₁₂) (-A₁₃) (-A₂₁) (-A₂₂) (-A₂₃) (-A₃₁) (-A₃₂) (-A₃₃) := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl

/-- Scalar multiplication of a 3×3 block matrix acts blockwise. -/
theorem fromBlocks3_smul {R : Type*} [SMul R α] (c : R) :
    c • fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ =
      fromBlocks3 (c • A₁₁) (c • A₁₂) (c • A₁₃)
        (c • A₂₁) (c • A₂₂) (c • A₂₃) (c • A₃₁) (c • A₃₂) (c • A₃₃) := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl

/-- The transpose of a 3×3 block matrix transposes both the block grid and each block. -/
theorem fromBlocks3_transpose :
    (fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃)ᵀ =
      fromBlocks3 A₁₁ᵀ A₂₁ᵀ A₃₁ᵀ A₁₂ᵀ A₂₂ᵀ A₃₂ᵀ A₁₃ᵀ A₂₃ᵀ A₃₃ᵀ := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl

/-- The conjugate transpose of a 3×3 block matrix acts by transposing the block grid and taking
conjugate transposes of each block. -/
theorem fromBlocks3_conjTranspose [Star α] :
    (fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃)ᴴ =
      fromBlocks3 A₁₁ᴴ A₂₁ᴴ A₃₁ᴴ A₁₂ᴴ A₂₂ᴴ A₃₂ᴴ A₁₃ᴴ A₂₃ᴴ A₃₃ᴴ := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl

/-- Entrywise mapping of a 3×3 block matrix maps each block. -/
theorem fromBlocks3_map {β : Type*} (f : α → β) :
    (fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃).map f =
      fromBlocks3 (A₁₁.map f) (A₁₂.map f) (A₁₃.map f)
        (A₂₁.map f) (A₂₂.map f) (A₂₃.map f) (A₃₁.map f) (A₃₂.map f) (A₃₃.map f) := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl

/-- Matrix-vector product of a 3×3 block matrix with a 3-block vector. -/
theorem fromBlocks3_mulVec_vec3
    [Fintype n₂] [Fintype m₂] [Fintype l₂] [NonUnitalNonAssocSemiring α]
    (x : n₂ → α) (y : m₂ → α) (z : l₂ → α) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *ᵥ vec3 x y z =
      vec3 (A₁₁ *ᵥ x + A₁₂ *ᵥ y + A₁₃ *ᵥ z)
        (A₂₁ *ᵥ x + A₂₂ *ᵥ y + A₂₃ *ᵥ z)
        (A₃₁ *ᵥ x + A₃₂ *ᵥ y + A₃₃ *ᵥ z) := by
  ext ((i | i) | i) <;>
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Pi.add_apply,
      vec3_inl_inl, vec3_inl_inr, vec3_inr,
      fromBlocks3_apply₁₁, fromBlocks3_apply₁₂, fromBlocks3_apply₁₃,
      fromBlocks3_apply₂₁, fromBlocks3_apply₂₂, fromBlocks3_apply₂₃,
      fromBlocks3_apply₃₁, fromBlocks3_apply₃₂, fromBlocks3_apply₃₃]

end FromBlocks3Unary

/-- Two 3×3 block matrices are equal if and only if all nine blocks are equal. -/
@[simp]
theorem fromBlocks3_ext_iff
    {A₁₁ B₁₁ : Matrix n₁ n₂ α} {A₁₂ B₁₂ : Matrix n₁ m₂ α} {A₁₃ B₁₃ : Matrix n₁ l₂ α}
    {A₂₁ B₂₁ : Matrix m₁ n₂ α} {A₂₂ B₂₂ : Matrix m₁ m₂ α} {A₂₃ B₂₃ : Matrix m₁ l₂ α}
    {A₃₁ B₃₁ : Matrix l₁ n₂ α} {A₃₂ B₃₂ : Matrix l₁ m₂ α} {A₃₃ B₃₃ : Matrix l₁ l₂ α} :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ =
      fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ ↔
      A₁₁ = B₁₁ ∧ A₁₂ = B₁₂ ∧ A₁₃ = B₁₃ ∧
      A₂₁ = B₂₁ ∧ A₂₂ = B₂₂ ∧ A₂₃ = B₂₃ ∧
      A₃₁ = B₃₁ ∧ A₃₂ = B₃₂ ∧ A₃₃ = B₃₃ := by
  rw [fromBlocks3_def, fromBlocks3_def, fromBlocks_inj, fromBlocks_inj,
    fromRows_ext_iff, fromCols_ext_iff]
  tauto

/-- Addition of 3×3 block matrices acts blockwise. -/
theorem fromBlocks3_add [Add α]
    (A₁₁ B₁₁ : Matrix n₁ n₂ α) (A₁₂ B₁₂ : Matrix n₁ m₂ α) (A₁₃ B₁₃ : Matrix n₁ l₂ α)
    (A₂₁ B₂₁ : Matrix m₁ n₂ α) (A₂₂ B₂₂ : Matrix m₁ m₂ α) (A₂₃ B₂₃ : Matrix m₁ l₂ α)
    (A₃₁ B₃₁ : Matrix l₁ n₂ α) (A₃₂ B₃₂ : Matrix l₁ m₂ α) (A₃₃ B₃₃ : Matrix l₁ l₂ α) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ +
      fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ =
      fromBlocks3 (A₁₁ + B₁₁) (A₁₂ + B₁₂) (A₁₃ + B₁₃)
        (A₂₁ + B₂₁) (A₂₂ + B₂₂) (A₂₃ + B₂₃) (A₃₁ + B₃₁) (A₃₂ + B₃₂) (A₃₃ + B₃₃) := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl

/-- Subtraction of 3×3 block matrices acts blockwise. -/
theorem fromBlocks3_sub [Sub α]
    (A₁₁ B₁₁ : Matrix n₁ n₂ α) (A₁₂ B₁₂ : Matrix n₁ m₂ α) (A₁₃ B₁₃ : Matrix n₁ l₂ α)
    (A₂₁ B₂₁ : Matrix m₁ n₂ α) (A₂₂ B₂₂ : Matrix m₁ m₂ α) (A₂₃ B₂₃ : Matrix m₁ l₂ α)
    (A₃₁ B₃₁ : Matrix l₁ n₂ α) (A₃₂ B₃₂ : Matrix l₁ m₂ α) (A₃₃ B₃₃ : Matrix l₁ l₂ α) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ -
      fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ =
      fromBlocks3 (A₁₁ - B₁₁) (A₁₂ - B₁₂) (A₁₃ - B₁₃)
        (A₂₁ - B₂₁) (A₂₂ - B₂₂) (A₂₃ - B₂₃) (A₃₁ - B₃₁) (A₃₂ - B₃₂) (A₃₃ - B₃₃) := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl

/-- A 3×3 block matrix whose blocks are all zero equals `0`. -/
@[simp]
theorem fromBlocks3_zero [Zero α] :
    fromBlocks3 (0 : Matrix n₁ n₂ α) (0 : Matrix n₁ m₂ α) (0 : Matrix n₁ l₂ α)
      (0 : Matrix m₁ n₂ α) (0 : Matrix m₁ m₂ α) (0 : Matrix m₁ l₂ α)
      (0 : Matrix l₁ n₂ α) (0 : Matrix l₁ m₂ α) (0 : Matrix l₁ l₂ α) = 0 := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl

/-- A 3×3 block-diagonal identity matrix equals `1`. -/
@[simp]
theorem fromBlocks3_one {n m l : Type*} [DecidableEq n] [DecidableEq m] [DecidableEq l]
    [Zero α] [One α] :
    fromBlocks3 (1 : Matrix n n α) 0 0 0 (1 : Matrix m m α) 0 0 0 (1 : Matrix l l α) = 1 := by
  ext ((i | i) | i) ((j | j) | j) <;> simp [Matrix.one_apply]

/-- Product of two compatible 3×3 block matrices. -/
theorem fromBlocks3_mul {n₃ m₃ l₃ : Type*}
    [Fintype n₂] [Fintype m₂] [Fintype l₂] [NonUnitalNonAssocSemiring α]
    (A₁₁ : Matrix n₁ n₂ α) (A₁₂ : Matrix n₁ m₂ α) (A₁₃ : Matrix n₁ l₂ α)
    (A₂₁ : Matrix m₁ n₂ α) (A₂₂ : Matrix m₁ m₂ α) (A₂₃ : Matrix m₁ l₂ α)
    (A₃₁ : Matrix l₁ n₂ α) (A₃₂ : Matrix l₁ m₂ α) (A₃₃ : Matrix l₁ l₂ α)
    (B₁₁ : Matrix n₂ n₃ α) (B₁₂ : Matrix n₂ m₃ α) (B₁₃ : Matrix n₂ l₃ α)
    (B₂₁ : Matrix m₂ n₃ α) (B₂₂ : Matrix m₂ m₃ α) (B₂₃ : Matrix m₂ l₃ α)
    (B₃₁ : Matrix l₂ n₃ α) (B₃₂ : Matrix l₂ m₃ α) (B₃₃ : Matrix l₂ l₃ α) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *
      fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ =
      fromBlocks3
        (A₁₁ * B₁₁ + A₁₂ * B₂₁ + A₁₃ * B₃₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂ + A₁₃ * B₃₂)
        (A₁₁ * B₁₃ + A₁₂ * B₂₃ + A₁₃ * B₃₃) (A₂₁ * B₁₁ + A₂₂ * B₂₁ + A₂₃ * B₃₁)
        (A₂₁ * B₁₂ + A₂₂ * B₂₂ + A₂₃ * B₃₂) (A₂₁ * B₁₃ + A₂₂ * B₂₃ + A₂₃ * B₃₃)
        (A₃₁ * B₁₁ + A₃₂ * B₂₁ + A₃₃ * B₃₁) (A₃₁ * B₁₂ + A₃₂ * B₂₂ + A₃₃ * B₃₂)
        (A₃₁ * B₁₃ + A₃₂ * B₂₃ + A₃₃ * B₃₃) := by
  ext ((i | i) | i) ((j | j) | j) <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply,
      fromBlocks3_apply₁₁, fromBlocks3_apply₁₂, fromBlocks3_apply₁₃,
      fromBlocks3_apply₂₁, fromBlocks3_apply₂₂, fromBlocks3_apply₂₃,
      fromBlocks3_apply₃₁, fromBlocks3_apply₃₂, fromBlocks3_apply₃₃]

end FromBlocks3

section FromBlocks3DetUnit

variable {n m l R : Type*} [Fintype n] [Fintype m] [Fintype l]
variable [DecidableEq n] [DecidableEq m] [DecidableEq l] [CommRing R]

/-- Determinant of a 3×3 lower block-triangular matrix. -/
theorem det_fromBlocks3_lowerTriangular (A₁₁ : Matrix n n R) (A₂₁ : Matrix m n R)
    (A₂₂ : Matrix m m R) (A₃₁ : Matrix l n R) (A₃₂ : Matrix l m R) (A₃₃ : Matrix l l R) :
    (fromBlocks3 A₁₁ 0 0 A₂₁ A₂₂ 0 A₃₁ A₃₂ A₃₃).det = A₁₁.det * A₂₂.det * A₃₃.det := by
  rw [fromBlocks3_def, fromRows_zero, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂]

/-- Determinant of a 3×3 upper block-triangular matrix. -/
theorem det_fromBlocks3_upperTriangular (A₁₁ : Matrix n n R) (A₁₂ : Matrix n m R)
    (A₁₃ : Matrix n l R) (A₂₂ : Matrix m m R) (A₂₃ : Matrix m l R) (A₃₃ : Matrix l l R) :
    (fromBlocks3 A₁₁ A₁₂ A₁₃ 0 A₂₂ A₂₃ 0 0 A₃₃).det = A₁₁.det * A₂₂.det * A₃₃.det := by
  rw [fromBlocks3_def, fromCols_zero, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]

/-- Determinant of a 3×3 block-diagonal matrix. -/
theorem det_fromBlocks3_diagonal (A₁₁ : Matrix n n R) (A₂₂ : Matrix m m R) (A₃₃ : Matrix l l R) :
    (fromBlocks3 A₁₁ 0 0 0 A₂₂ 0 0 0 A₃₃).det = A₁₁.det * A₂₂.det * A₃₃.det :=
  det_fromBlocks3_lowerTriangular A₁₁ 0 A₂₂ 0 0 A₃₃

/-- A 3×3 lower block-triangular matrix is a unit if and only if all three diagonal blocks are
units. -/
theorem isUnit_fromBlocks3_lowerTriangular_iff {A₁₁ : Matrix n n R} {A₂₁ : Matrix m n R}
    {A₂₂ : Matrix m m R} {A₃₁ : Matrix l n R} {A₃₂ : Matrix l m R} {A₃₃ : Matrix l l R} :
    IsUnit (fromBlocks3 A₁₁ 0 0 A₂₁ A₂₂ 0 A₃₁ A₃₂ A₃₃) ↔
      IsUnit A₁₁ ∧ IsUnit A₂₂ ∧ IsUnit A₃₃ := by
  rw [fromBlocks3_def, fromRows_zero, isUnit_fromBlocks_zero₁₂, isUnit_fromBlocks_zero₁₂,
    and_assoc]

/-- A 3×3 upper block-triangular matrix is a unit if and only if all three diagonal blocks are
units. -/
theorem isUnit_fromBlocks3_upperTriangular_iff {A₁₁ : Matrix n n R} {A₁₂ : Matrix n m R}
    {A₁₃ : Matrix n l R} {A₂₂ : Matrix m m R} {A₂₃ : Matrix m l R} {A₃₃ : Matrix l l R} :
    IsUnit (fromBlocks3 A₁₁ A₁₂ A₁₃ 0 A₂₂ A₂₃ 0 0 A₃₃) ↔
      IsUnit A₁₁ ∧ IsUnit A₂₂ ∧ IsUnit A₃₃ := by
  rw [fromBlocks3_def, fromCols_zero, isUnit_fromBlocks_zero₂₁, isUnit_fromBlocks_zero₂₁,
    and_assoc]

/-- A 3×3 block-diagonal matrix is a unit if and only if all three diagonal blocks are units. -/
theorem isUnit_fromBlocks3_diagonal_iff {A₁₁ : Matrix n n R} {A₂₂ : Matrix m m R}
    {A₃₃ : Matrix l l R} :
    IsUnit (fromBlocks3 A₁₁ 0 0 0 A₂₂ 0 0 0 A₃₃) ↔ IsUnit A₁₁ ∧ IsUnit A₂₂ ∧ IsUnit A₃₃ :=
  isUnit_fromBlocks3_lowerTriangular_iff

/-- Explicit inverse of a 3×3 block-diagonal matrix whose diagonal blocks are units. -/
theorem fromBlocks3_diagonal_inv {A₁₁ : Matrix n n R} {A₂₂ : Matrix m m R} {A₃₃ : Matrix l l R}
    (h₁ : IsUnit A₁₁) (h₂ : IsUnit A₂₂) (h₃ : IsUnit A₃₃) :
    (fromBlocks3 A₁₁ 0 0 0 A₂₂ 0 0 0 A₃₃)⁻¹ =
      fromBlocks3 A₁₁⁻¹ 0 0 0 A₂₂⁻¹ 0 0 0 A₃₃⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [fromBlocks3_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.nonsing_inv_mul _ (A₁₁.isUnit_iff_isUnit_det.mp h₁),
    Matrix.nonsing_inv_mul _ (A₂₂.isUnit_iff_isUnit_det.mp h₂),
    Matrix.nonsing_inv_mul _ (A₃₃.isUnit_iff_isUnit_det.mp h₃),
    fromBlocks3_one]

end FromBlocks3DetUnit

/-! ### 3. SPD Inverse Square Roots and Nested Schur Complements -/

section InvSqrt

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inverse square root `A^{-1/2}` of a real positive-definite matrix `A`, defined via the
invertibility of the continuous-functional-calculus square root `CFC.sqrt A`. -/
noncomputable def PosDef.invSqrt {A : Matrix n n ℝ} (hA : A.PosDef) : Matrix n n ℝ :=
  ↑(hA.isStrictlyPositive.isUnit_cfcSqrt A).unit⁻¹

/-- `CFC.sqrt A * hA.invSqrt = 1` for positive-definite `A`. -/
theorem PosDef.sqrt_mul_invSqrt {A : Matrix n n ℝ} (hA : A.PosDef) :
    CFC.sqrt A * hA.invSqrt = 1 := by
  calc CFC.sqrt A * hA.invSqrt
      = (↑(hA.isStrictlyPositive.isUnit_cfcSqrt A).unit : Matrix n n ℝ) *
          ↑(hA.isStrictlyPositive.isUnit_cfcSqrt A).unit⁻¹ := by
        rw [PosDef.invSqrt, (hA.isStrictlyPositive.isUnit_cfcSqrt A).unit_spec]
    _ = 1 := Units.mul_inv _

/-- `hA.invSqrt * CFC.sqrt A = 1` for positive-definite `A`. -/
theorem PosDef.invSqrt_mul_sqrt {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.invSqrt * CFC.sqrt A = 1 := by
  calc hA.invSqrt * CFC.sqrt A
      = (↑(hA.isStrictlyPositive.isUnit_cfcSqrt A).unit⁻¹ : Matrix n n ℝ) *
          ↑(hA.isStrictlyPositive.isUnit_cfcSqrt A).unit := by
        rw [PosDef.invSqrt, (hA.isStrictlyPositive.isUnit_cfcSqrt A).unit_spec]
    _ = 1 := Units.inv_mul _

/-- Definitional formula relating `PosDef.invSqrt` to `(CFC.sqrt A)⁻¹`. -/
theorem PosDef.invSqrt_def {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.invSqrt = (CFC.sqrt A)⁻¹ :=
  (Matrix.inv_eq_left_inv hA.invSqrt_mul_sqrt).symm

/-- The inverse square root of a positive-definite real matrix is invertible. -/
theorem PosDef.isUnit_invSqrt {A : Matrix n n ℝ} (hA : A.PosDef) : IsUnit hA.invSqrt :=
  Units.isUnit _

/-- The inverse square root of a positive-definite real matrix is symmetric. -/
theorem PosDef.isSymm_invSqrt {A : Matrix n n ℝ} (hA : A.PosDef) : hA.invSqrt.IsSymm := by
  have hsqrt_symm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [hA.invSqrt_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsqrt_symm]

/-- The inverse square root of a positive-definite real matrix is positive definite. -/
theorem PosDef.posDef_invSqrt {A : Matrix n n ℝ} (hA : A.PosDef) : hA.invSqrt.PosDef := by
  have hsqrt_pos : (CFC.sqrt A).PosDef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr
      (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  rw [hA.invSqrt_def]
  exact hsqrt_pos.inv

/-- Squaring `A^{-1/2}` recovers `A⁻¹`. -/
theorem PosDef.invSqrt_mul_invSqrt {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.invSqrt * hA.invSqrt = A⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  calc (hA.invSqrt * hA.invSqrt) * A
      = (hA.invSqrt * hA.invSqrt) * (CFC.sqrt A * CFC.sqrt A) := by
        rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    _ = hA.invSqrt * (hA.invSqrt * CFC.sqrt A) * CFC.sqrt A := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA.invSqrt_mul_sqrt, Matrix.mul_one, hA.invSqrt_mul_sqrt]

/-- Congruence of `A` by `A^{-1/2}` equals the identity matrix. -/
theorem PosDef.invSqrt_mul_self_mul_invSqrt {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.invSqrt * A * hA.invSqrt = 1 := by
  calc hA.invSqrt * A * hA.invSqrt
      = hA.invSqrt * (CFC.sqrt A * CFC.sqrt A) * hA.invSqrt := by
        rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    _ = (hA.invSqrt * CFC.sqrt A) * (CFC.sqrt A * hA.invSqrt) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA.invSqrt_mul_sqrt, hA.sqrt_mul_invSqrt, Matrix.one_mul]

/-- Sandwiching a symmetric matrix by `hA.invSqrt` preserves symmetry. -/
theorem PosDef.isSymm_invSqrt_mul_mul_invSqrt {A M : Matrix n n ℝ} (hA : A.PosDef)
    (hM : M.IsSymm) : (hA.invSqrt * M * hA.invSqrt).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    hA.isSymm_invSqrt.eq, hM.eq, Matrix.mul_assoc]

/-- Sandwiching a positive-definite matrix by `hA.invSqrt` preserves positive definiteness. -/
theorem PosDef.posDef_invSqrt_mul_mul_invSqrt {A M : Matrix n n ℝ} (hA : A.PosDef)
    (hM : M.PosDef) : (hA.invSqrt * M * hA.invSqrt).PosDef := by
  have hstar : star hA.invSqrt = hA.invSqrt := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      hA.isSymm_invSqrt.eq]
  have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := M) hA.isUnit_invSqrt).mpr hM
  rwa [hstar] at hconj

end InvSqrt

section NestedSchur

variable {n m l R : Type*} [Fintype n] [DecidableEq n]

/-- First Schur complement `S₁ = B * A⁻¹ * Bᵀ` of a saddle-point block pair `(A, B)`. -/
noncomputable def schurComplement1 [CommRing R] (A : Matrix n n R) (B : Matrix m n R) :
    Matrix m m R :=
  B * A⁻¹ * Bᵀ

/-- Second nested Schur complement `S₂ = C * (B * A⁻¹ * Bᵀ)⁻¹ * Cᵀ`. -/
noncomputable def schurComplement2 [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) : Matrix l l R :=
  C * (schurComplement1 A B)⁻¹ * Cᵀ

/-- Definitional unfolding of `Matrix.schurComplement1`. -/
theorem schurComplement1_def [CommRing R] (A : Matrix n n R) (B : Matrix m n R) :
    schurComplement1 A B = B * A⁻¹ * Bᵀ := by rfl

/-- Definitional unfolding of `Matrix.schurComplement2`. -/
theorem schurComplement2_def [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    schurComplement2 A B C = C * (schurComplement1 A B)⁻¹ * Cᵀ := by rfl

/-- Over `ℝ`, if `A` is positive definite and `B` has full row rank then `schurComplement1 A B`
is positive definite. -/
theorem PosDef.posDef_schurComplement1 [Finite m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) : (schurComplement1 A B).PosDef := by
  rw [schurComplement1_def]; exact hB.posDef_mul_inv_mul_transpose hA

/-- Over `ℝ`, if `A` is positive definite and `B`, `C` have full row rank then
`schurComplement2 A B C` is positive definite. -/
theorem PosDef.posDef_schurComplement2 [Fintype m] [DecidableEq m] [Finite l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    (schurComplement2 A B C).PosDef := by
  rw [schurComplement2_def]; exact hC.posDef_mul_inv_mul_transpose (hA.posDef_schurComplement1 hB)

/-- Over `ℝ`, if `A` is positive definite and `B` has full row rank then `schurComplement1 A B`
is invertible. -/
theorem PosDef.isUnit_schurComplement1 [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    {B : Matrix m n ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) : IsUnit (schurComplement1 A B) :=
  (hA.posDef_schurComplement1 hB).isUnit

/-- Over `ℝ`, if `A` is positive definite and `B`, `C` have full row rank then
`schurComplement2 A B C` is invertible. -/
theorem PosDef.isUnit_schurComplement2 [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    IsUnit (schurComplement2 A B C) :=
  (hA.posDef_schurComplement2 hB hC).isUnit

/-- The normalized coupling block `S₁^{-1/2} * B * A^{-1/2}` has orthonormal rows, i.e., its
product with its transpose is the identity matrix. -/
theorem PosDef.normalizedBlock_mul_transpose [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    {B : Matrix m n ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) :
    let hS := hA.posDef_schurComplement1 hB
    (hS.invSqrt * B * hA.invSqrt) * (hS.invSqrt * B * hA.invSqrt)ᵀ = 1 := by
  intro hS
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hA.isSymm_invSqrt.eq, hS.isSymm_invSqrt.eq]
  have hassoc :
      (hS.invSqrt * B * hA.invSqrt) * (hA.invSqrt * (Bᵀ * hS.invSqrt)) =
        hS.invSqrt * (B * (hA.invSqrt * hA.invSqrt) * Bᵀ) * hS.invSqrt := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hA.invSqrt_mul_invSqrt, ← schurComplement1_def, hS.invSqrt_mul_self_mul_invSqrt]

end NestedSchur

/-! ### 4. Generalized and Double Saddle-Point Matrices -/

section SaddleMatrices

variable {n m l R : Type*}

/-- Generalized 3×3 saddle-point matrix `[[A, Bᵀ, 0], [-B, D, Cᵀ], [0, -C, E]]`. -/
def generalizedSaddleMatrix [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) (D : Matrix m m R) (E : Matrix l l R) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  fromBlocks3 A Bᵀ 0 (-B) D Cᵀ 0 (-C) E

/-- Unsymmetric double saddle-point matrix `[[A, Bᵀ, 0], [-B, 0, Cᵀ], [0, -C, 0]]`. -/
def doubleSaddleMatrix [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  generalizedSaddleMatrix A B C 0 0

/-- Symmetric form of the double saddle-point matrix `[[A, Bᵀ, 0], [B, 0, -Cᵀ], [0, -C, 0]]`. -/
def symmDoubleSaddleMatrix [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  fromBlocks3 A Bᵀ 0 B 0 (-Cᵀ) 0 (-C) 0

/-- Definitional unfolding of `Matrix.generalizedSaddleMatrix`. -/
theorem generalizedSaddleMatrix_def [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) (D : Matrix m m R) (E : Matrix l l R) :
    generalizedSaddleMatrix A B C D E = fromBlocks3 A Bᵀ 0 (-B) D Cᵀ 0 (-C) E := by rfl

/-- Definitional unfolding of `Matrix.doubleSaddleMatrix`. -/
theorem doubleSaddleMatrix_def [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) : doubleSaddleMatrix A B C = generalizedSaddleMatrix A B C 0 0 := by rfl

/-- Definitional unfolding of `Matrix.symmDoubleSaddleMatrix`. -/
theorem symmDoubleSaddleMatrix_def [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) :
    symmDoubleSaddleMatrix A B C = fromBlocks3 A Bᵀ 0 B 0 (-Cᵀ) 0 (-C) 0 := by rfl

/-- Explicit 3×3 block representation of `Matrix.doubleSaddleMatrix`. -/
theorem doubleSaddleMatrix_eq_fromBlocks3 [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) :
    doubleSaddleMatrix A B C = fromBlocks3 A Bᵀ 0 (-B) 0 Cᵀ 0 (-C) 0 := by rfl

/-- Multiplying `doubleSaddleMatrix A B C` on the left by `diag(I, -I, I)` gives the symmetric
double saddle-point matrix `symmDoubleSaddleMatrix A B C`. -/
theorem symmDoubleSaddleMatrix_eq_signDiag_mul_doubleSaddleMatrix
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    symmDoubleSaddleMatrix A B C =
      fromBlocks3 (1 : Matrix n n R) 0 0 0 (-1 : Matrix m m R) 0 0 0 (1 : Matrix l l R) *
        doubleSaddleMatrix A B C := by
  rw [symmDoubleSaddleMatrix_def, doubleSaddleMatrix_eq_fromBlocks3, fromBlocks3_mul]
  simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]

/-- If `A` is symmetric, then `symmDoubleSaddleMatrix A B C` is symmetric. -/
theorem isSymm_symmDoubleSaddleMatrix [Zero R] [Neg R] {A : Matrix n n R} (hA : A.IsSymm)
    (B : Matrix m n R) (C : Matrix l m R) : (symmDoubleSaddleMatrix A B C).IsSymm := by
  simp only [Matrix.IsSymm, symmDoubleSaddleMatrix_def, fromBlocks3_transpose, hA.eq,
    transpose_zero, transpose_neg, transpose_transpose]

section SaddleLDU

variable [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]

/-- Block LDU factorization of `doubleSaddleMatrix A B C` over a commutative ring when `A` and
the first Schur complement `S₁ = B * A⁻¹ * Bᵀ` are invertible. -/
theorem doubleSaddleMatrix_eq_ldu [CommRing R] {A : Matrix n n R} {B : Matrix m n R}
    {C : Matrix l m R} (hA : IsUnit A) (hS : IsUnit (schurComplement1 A B)) :
    doubleSaddleMatrix A B C =
      fromBlocks3 1 0 0 (-B * A⁻¹) 1 0 0 (-C * (schurComplement1 A B)⁻¹) 1 *
      fromBlocks3 A 0 0 0 (schurComplement1 A B) 0 0 0 (schurComplement2 A B C) *
      fromBlocks3 1 (A⁻¹ * Bᵀ) 0 0 1 ((schurComplement1 A B)⁻¹ * Cᵀ) 0 0 1 := by
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)
  have hS_mul : schurComplement1 A B * (schurComplement1 A B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((schurComplement1 A B).isUnit_iff_isUnit_det.mp hS)
  have hS_inv : (schurComplement1 A B)⁻¹ * schurComplement1 A B = 1 :=
    Matrix.nonsing_inv_mul _ ((schurComplement1 A B).isUnit_iff_isUnit_det.mp hS)
  rw [doubleSaddleMatrix_eq_fromBlocks3, fromBlocks3_mul, fromBlocks3_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_assoc, hA_inv, hS_inv]
  rw [fromBlocks3_ext_iff]
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · rw [← Matrix.mul_assoc, hA_mul, Matrix.one_mul]
  · rw [Matrix.neg_mul, ← Matrix.mul_assoc, ← schurComplement1_def, neg_add_cancel]
  · rw [← Matrix.mul_assoc, hS_mul, Matrix.one_mul]
  · rw [Matrix.neg_mul, ← Matrix.mul_assoc, ← schurComplement2_def, neg_add_cancel]

/-- Determinant formula for `doubleSaddleMatrix A B C` in terms of `A` and its two nested Schur
complements. -/
theorem det_doubleSaddleMatrix [CommRing R] {A : Matrix n n R} {B : Matrix m n R}
    {C : Matrix l m R} (hA : IsUnit A) (hS : IsUnit (schurComplement1 A B)) :
    (doubleSaddleMatrix A B C).det =
      A.det * (schurComplement1 A B).det * (schurComplement2 A B C).det := by
  rw [doubleSaddleMatrix_eq_ldu hA hS, Matrix.det_mul, Matrix.det_mul,
    det_fromBlocks3_lowerTriangular, det_fromBlocks3_diagonal, det_fromBlocks3_upperTriangular,
    Matrix.det_one, Matrix.det_one, Matrix.det_one, one_mul, one_mul, one_mul, mul_one]

/-- `doubleSaddleMatrix A B C` is a unit whenever `A` and both nested Schur complements are
units. -/
theorem isUnit_doubleSaddleMatrix_of_isUnit_schur [CommRing R] {A : Matrix n n R}
    {B : Matrix m n R} {C : Matrix l m R} (hA : IsUnit A) (hS₁ : IsUnit (schurComplement1 A B))
    (hS₂ : IsUnit (schurComplement2 A B C)) :
    IsUnit (doubleSaddleMatrix A B C) := by
  rw [doubleSaddleMatrix_eq_ldu hA hS₁]
  refine IsUnit.mul (IsUnit.mul ?_ ?_) ?_
  · exact isUnit_fromBlocks3_lowerTriangular_iff.mpr ⟨isUnit_one, isUnit_one, isUnit_one⟩
  · exact isUnit_fromBlocks3_diagonal_iff.mpr ⟨hA, hS₁, hS₂⟩
  · exact isUnit_fromBlocks3_upperTriangular_iff.mpr ⟨isUnit_one, isUnit_one, isUnit_one⟩

/-- Over `ℝ`, `doubleSaddleMatrix A B C` is invertible whenever `A` is positive definite and
`B`, `C` have full row rank. -/
theorem isUnit_doubleSaddleMatrix_of_posDef {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C : Matrix l m ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    IsUnit (doubleSaddleMatrix A B C) :=
  isUnit_doubleSaddleMatrix_of_isUnit_schur hA.isUnit
    (hA.isUnit_schurComplement1 hB) (hA.isUnit_schurComplement2 hB hC)

end SaddleLDU

/-- Over `ℝ`, a double saddle-point linear system has a unique solution whenever `A` is positive
definite and `B`, `C` have full row rank. -/
theorem existsUnique_doubleSaddleMatrix_mulVec_of_posDef [Fintype n] [Fintype m] [Fintype l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (rhs : (n ⊕ m) ⊕ l → ℝ) :
    ∃! u : (n ⊕ m) ⊕ l → ℝ, doubleSaddleMatrix A B C *ᵥ u = rhs := by
  classical
  obtain ⟨M, hM⟩ := isUnit_doubleSaddleMatrix_of_posDef hA hB hC
  refine ⟨(↑M⁻¹ : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) ℝ) *ᵥ rhs, ?_, fun u hu ↦ ?_⟩
  · dsimp only
    rw [← hM, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [← hu, ← hM, mulVec_mulVec, Units.inv_mul, one_mulVec]

/-- Concrete non-vacuity witness on `Fin 2`, `Fin 1`, `Fin 1` satisfying positive definiteness of
`A`, full row rank of `B` and `C`, nonsingularity of `doubleSaddleMatrix A B C`, and the inverse
square-root identity `A^{-1/2} * A * A^{-1/2} = 1`. -/
theorem exists_doubleSaddleMatrix_posDef_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.PosDef),
      B.HasFullRowRank ∧ C.HasFullRowRank ∧
        IsUnit (doubleSaddleMatrix A B C) ∧ hA.invSqrt * A * hA.invSqrt = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA : A.PosDef := PosDef.one
  have hB : B.HasFullRowRank := by
    intro y
    refine ⟨fun j ↦ if j = 0 then y 0 else 0, ?_⟩
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    change (B *ᵥ fun j ↦ if j = 0 then y 0 else 0) 0 = y 0
    simp [B, mulVec, dotProduct]
  have hC : C.HasFullRowRank := fun y ↦
    ⟨y, by change (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y = y; rw [one_mulVec]⟩
  exact ⟨A, B, C, hA, hB, hC,
    isUnit_doubleSaddleMatrix_of_posDef hA hB hC, hA.invSqrt_mul_self_mul_invSqrt⟩

end SaddleMatrices

end Matrix
