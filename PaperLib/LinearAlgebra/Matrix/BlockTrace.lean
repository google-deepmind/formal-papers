module

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.Optimization.Conic.SProcedure
import TauCeti.Analysis.Matrix.Order

/-!
# Block Traces, Kronecker Block-Sandwiching, and Gram–Cogram Loewner Duality

Reusable rectangular block-trace and Kronecker Loewner infrastructure over semirings, rings,
commutative rings, star-ordered rings, and `ℝ`:

1. **Rectangular block trace (`Matrix.blockTrace`)**: sums the diagonal blocks
   `(blockTrace A) i j = ∑ a : r, A (a, i) (a, j)` of a block matrix `A : Matrix (r × m) (r × n) R`,
   with `_def`, `@[simp, grind =]` entry evaluation, algebraic linearity, transpose and
   conjugate-transpose commutation, trace preservation, identification with
   `Matrix.partialTraceLeft` on square blocks, and inheritance of `IsHermitian`, `IsSymm`,
   `PosSemidef`, and `PosDef`.
2. **Kronecker block-sandwiching and outer products**: evaluation on `B ⊗ₖ C` and `1 ⊗ₖ C`,
   left/right/two-sided `1 ⊗ₖ ·` commutation, stacked block-sandwiching along `Equiv.prodAssoc`,
   and the Gram/cogram block-sum identity `blockTrace (X * Xᵀ) = ∑ a, X_a * X_aᵀ`.
3. **Kronecker inversion, square roots, and Loewner congruence**: `Matrix.inv_one_kronecker`,
   `Matrix.PosSemidef.cfcSqrt_one_kronecker`, `Matrix.PosDef.invSqrt_one_kronecker`, rectangular
   Loewner congruence monotonicity, and invertible congruence equivalences.
4. **Rectangular Gram–Cogram Loewner duality**: the scaled Schur-complement equivalences
   `Xᵀ * C * X ≤ c • B ↔ X * B⁻¹ * Xᵀ ≤ c • C⁻¹` and `Xᵀ * X ≤ c • 1 ↔ X * Xᵀ ≤ c • 1`.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses for non-commutativity of
   `blockTrace`, bidirectional Loewner gap between `Xᵀ * X` and `blockTrace (X * Xᵀ)`, and
   weighted Gram–Cogram duality with non-identity positive definite weights.

## Main declarations

- `Matrix.blockTrace`, `Matrix.blockTrace_def`, `Matrix.blockTrace_apply`,
  `Matrix.blockTrace_zero`, `Matrix.blockTrace_add`, `Matrix.blockTrace_sub`,
  `Matrix.blockTrace_neg`, `Matrix.blockTrace_smul`, `Matrix.blockTrace_sum`,
  `Matrix.blockTrace_transpose`, `Matrix.blockTrace_conjTranspose`, `Matrix.trace_blockTrace`,
  `Matrix.blockTrace_eq_partialTraceLeft`, `Matrix.IsHermitian.blockTrace`,
  `Matrix.IsSymm.blockTrace`, `Matrix.PosSemidef.blockTrace`, `Matrix.PosDef.blockTrace`.
- `Matrix.blockTrace_kronecker`, `Matrix.blockTrace_one_kronecker`,
  `Matrix.blockTrace_one_kronecker_mul`, `Matrix.blockTrace_mul_one_kronecker`,
  `Matrix.blockTrace_one_kronecker_mul_mul_transpose`,
  `Matrix.blockTrace_reindex_one_kronecker_mul_mul_transpose`,
  `Matrix.blockTrace_reindex_one_kronecker_of_mul_mul_transpose`,
  `Matrix.blockTrace_mul_transpose_self`.
- `Matrix.inv_one_kronecker`, `Matrix.PosSemidef.cfcSqrt_one_kronecker`,
  `Matrix.PosDef.invSqrt_one_kronecker`, `Matrix.mul_mul_transpose_le_mul_mul_transpose`,
  `Matrix.transpose_mul_mul_le_iff_of_isUnit`, `Matrix.mul_mul_transpose_le_iff_of_isUnit`.
- `Matrix.transpose_mul_mul_le_smul_iff`, `Matrix.transpose_mul_self_le_smul_one_iff`.
- `Matrix.exists_blockTrace_mul_ne_comm`,
  `Matrix.exists_blockTrace_mul_transpose_self_loewner_gap`,
  `Matrix.exists_transpose_mul_mul_le_smul_witness_fin_two`.

## References

* Tianliang Zhang, Feiqi Deng, Peng Shi, *Non-fragile Finite-time Stabilization for Discrete
  Mean-field Stochastic Systems*, arXiv:2208.01414 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Rectangular Block Trace and Algebraic / Positivity API -/

section BlockTraceDefs

variable {r m n R : Type*} [Fintype r]

/-- The rectangular block trace of `A : Matrix (r × m) (r × n) R`, summing its diagonal `m × n`
blocks `a ∈ r`: `(blockTrace A) i j = ∑ a : r, A (a, i) (a, j)`. -/
def blockTrace [AddCommMonoid R] (A : Matrix (r × m) (r × n) R) : Matrix m n R :=
  of fun i j ↦ ∑ a : r, A (a, i) (a, j)

/-- Definitional expansion of `Matrix.blockTrace`. -/
theorem blockTrace_def [AddCommMonoid R] (A : Matrix (r × m) (r × n) R) :
    blockTrace A = of fun i j ↦ ∑ a : r, A (a, i) (a, j) := by rfl

/-- Entrywise evaluation of `Matrix.blockTrace`. -/
@[simp, grind =]
theorem blockTrace_apply [AddCommMonoid R] (A : Matrix (r × m) (r × n) R) (i : m) (j : n) :
    blockTrace A i j = ∑ a : r, A (a, i) (a, j) := by rfl

@[simp]
theorem blockTrace_zero [AddCommMonoid R] :
    blockTrace (0 : Matrix (r × m) (r × n) R) = 0 := by
  ext i j; simp

@[simp]
theorem blockTrace_add [AddCommMonoid R] (A B : Matrix (r × m) (r × n) R) :
    blockTrace (A + B) = blockTrace A + blockTrace B := by
  ext i j; simp [Finset.sum_add_distrib]

@[simp]
theorem blockTrace_sub [AddCommGroup R] (A B : Matrix (r × m) (r × n) R) :
    blockTrace (A - B) = blockTrace A - blockTrace B := by
  ext i j; simp [Finset.sum_sub_distrib]

@[simp]
theorem blockTrace_neg [AddCommGroup R] (A : Matrix (r × m) (r × n) R) :
    blockTrace (-A) = -blockTrace A := by
  ext i j; simp

@[simp]
theorem blockTrace_smul {S : Type*} [AddCommMonoid R] [DistribSMul S R] (c : S)
    (A : Matrix (r × m) (r × n) R) :
    blockTrace (c • A) = c • blockTrace A := by
  ext i j; simp [Finset.smul_sum]

/-- `Matrix.blockTrace` commutes with finite sums. -/
theorem blockTrace_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (r × m) (r × n) R) :
    blockTrace (∑ x ∈ s, f x) = ∑ x ∈ s, blockTrace (f x) := by
  ext i j
  simp only [blockTrace_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- `Matrix.blockTrace` commutes with transposition: `(blockTrace A)ᵀ = blockTrace Aᵀ`. -/
theorem blockTrace_transpose [AddCommMonoid R] (A : Matrix (r × m) (r × n) R) :
    (blockTrace A)ᵀ = blockTrace Aᵀ := by
  ext j i; rfl

/-- `Matrix.blockTrace` commutes with conjugate transposition:
`(blockTrace A)ᴴ = blockTrace Aᴴ`. -/
theorem blockTrace_conjTranspose [AddCommMonoid R] [StarAddMonoid R]
    (A : Matrix (r × m) (r × n) R) :
    (blockTrace A)ᴴ = blockTrace Aᴴ := by
  ext j i; simp [star_sum]

/-- On square block matrices, `Matrix.blockTrace` preserves the matrix trace. -/
theorem trace_blockTrace [Fintype n] [AddCommMonoid R] (A : Matrix (r × n) (r × n) R) :
    (blockTrace A).trace = A.trace := by
  simp [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm (γ := n)]

/-- On square block matrices, `Matrix.blockTrace` coincides with `Matrix.partialTraceLeft`. -/
theorem blockTrace_eq_partialTraceLeft [AddCommMonoid R] (A : Matrix (r × n) (r × n) R) :
    blockTrace A = partialTraceLeft A := by
  ext i j; rw [blockTrace_apply, partialTraceLeft_apply]

/-- Block trace preserves Hermitian symmetry. -/
theorem IsHermitian.blockTrace [AddCommMonoid R] [StarAddMonoid R]
    {A : Matrix (r × n) (r × n) R} (hA : A.IsHermitian) : (blockTrace A).IsHermitian := by
  rw [IsHermitian, blockTrace_conjTranspose, hA.eq]

/-- Block trace preserves symmetry. -/
theorem IsSymm.blockTrace [AddCommMonoid R] {A : Matrix (r × n) (r × n) R}
    (hA : A.IsSymm) : (blockTrace A).IsSymm := by
  rw [IsSymm, blockTrace_transpose, hA.eq]

/-- Block trace preserves positive semidefiniteness. -/
theorem PosSemidef.blockTrace [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    {A : Matrix (r × n) (r × n) R} (hA : A.PosSemidef) : (blockTrace A).PosSemidef := by
  rw [blockTrace_eq_partialTraceLeft]
  exact hA.partialTraceLeft

/-- Block trace over a nonempty block index preserves positive definiteness. -/
theorem PosDef.blockTrace [Nonempty r] [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    {A : Matrix (r × n) (r × n) R} (hA : A.PosDef) : (blockTrace A).PosDef := by
  rw [blockTrace_eq_partialTraceLeft]
  exact hA.partialTraceLeft

end BlockTraceDefs

/-! ### 2. Kronecker Products, Block-Sandwiching, and Outer Products -/

section KroneckerBlockTrace

variable {r k m n p q R : Type*}

/-- Block trace of a Kronecker product: `blockTrace (B ⊗ₖ C) = B.trace • C`. -/
theorem blockTrace_kronecker [Fintype r] [NonUnitalNonAssocSemiring R]
    (B : Matrix r r R) (C : Matrix m n R) :
    blockTrace (B ⊗ₖ C) = B.trace • C := by
  ext i j
  simp [Matrix.trace, Finset.sum_mul]

/-- Block trace of `1 ⊗ₖ C` scales `C` by the cardinality of the first index type. -/
theorem blockTrace_one_kronecker [Fintype r] [DecidableEq r] [Semiring R] (C : Matrix m n R) :
    blockTrace ((1 : Matrix r r R) ⊗ₖ C) = (Fintype.card r : R) • C := by
  rw [blockTrace_kronecker, trace_one]

/-- Left multiplication by `1 ⊗ₖ C` commutes past `Matrix.blockTrace`. -/
theorem blockTrace_one_kronecker_mul [Fintype r] [DecidableEq r] [Fintype m] [Semiring R]
    (C : Matrix p m R) (A : Matrix (r × m) (r × n) R) :
    blockTrace (((1 : Matrix r r R) ⊗ₖ C) * A) = C * blockTrace A := by
  ext i j
  simp only [blockTrace_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  calc ∑ a : r, ∑ b : r, ∑ u : m, (if a = b then C i u * A (b, u) (a, j) else 0)
      = ∑ a : r, ∑ u : m, ∑ b : r, (if a = b then C i u * A (b, u) (a, j) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : r, ∑ u : m, C i u * A (a, u) (a, j) := by simp
    _ = ∑ u : m, ∑ a : r, C i u * A (a, u) (a, j) := Finset.sum_comm
    _ = (C * blockTrace A) i j := by simp [Matrix.mul_apply, Finset.mul_sum]

/-- Right multiplication by `1 ⊗ₖ D` commutes past `Matrix.blockTrace`. -/
theorem blockTrace_mul_one_kronecker [Fintype r] [DecidableEq r] [Fintype n] [Semiring R]
    (A : Matrix (r × m) (r × n) R) (D : Matrix n q R) :
    blockTrace (A * ((1 : Matrix r r R) ⊗ₖ D)) = blockTrace A * D := by
  ext i j
  simp only [blockTrace_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  calc ∑ a : r, ∑ b : r, ∑ v : n, (if b = a then A (a, i) (b, v) * D v j else 0)
      = ∑ a : r, ∑ v : n, ∑ b : r, (if b = a then A (a, i) (b, v) * D v j else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : r, ∑ v : n, A (a, i) (a, v) * D v j := by simp
    _ = ∑ v : n, ∑ a : r, A (a, i) (a, v) * D v j := Finset.sum_comm
    _ = (blockTrace A * D) i j := by simp [Matrix.mul_apply, Finset.sum_mul]

/-- Two-sided Kronecker sandwiching
`blockTrace (((1 ⊗ₖ C) * A) * (1 ⊗ₖ D)ᵀ) = C * blockTrace A * Dᵀ`. -/
theorem blockTrace_one_kronecker_mul_mul_transpose [Fintype r] [DecidableEq r]
    [Fintype m] [Fintype n] [Semiring R]
    (A : Matrix (r × m) (r × n) R) (C : Matrix p m R) (D : Matrix q n R) :
    blockTrace (((1 : Matrix r r R) ⊗ₖ C) * A * ((1 : Matrix r r R) ⊗ₖ D)ᵀ) =
      C * blockTrace A * Dᵀ := by
  rw [← kroneckerMap_transpose, transpose_one, blockTrace_mul_one_kronecker,
    blockTrace_one_kronecker_mul]

/-- **Kronecker block-sandwiching identity**: reindexing `((1 ⊗ₖ C) * A * (1 ⊗ₖ D)ᵀ)` by
`Equiv.prodAssoc` and taking the `(r × k)`-block trace yields the sum of block-row sandwiches
`∑ j : k, C_j * blockTrace A * D_jᵀ`. -/
theorem blockTrace_reindex_one_kronecker_mul_mul_transpose
    [Fintype r] [DecidableEq r] [Fintype k] [Fintype m] [Fintype n] [Semiring R]
    (A : Matrix (r × m) (r × n) R) (C : Matrix (k × p) m R) (D : Matrix (k × q) n R) :
    blockTrace (reindex (Equiv.prodAssoc r k p).symm (Equiv.prodAssoc r k q).symm
      (((1 : Matrix r r R) ⊗ₖ C) * A * ((1 : Matrix r r R) ⊗ₖ D)ᵀ)) =
      ∑ j : k, (of fun a b ↦ C (j, a) b) * blockTrace A * (of fun a b ↦ D (j, a) b)ᵀ := by
  have hL : ∀ (a : r) (j : k) (x : p) (b : r) (v : n),
      (((1 : Matrix r r R) ⊗ₖ C) * A) (a, (j, x)) (b, v) =
        ∑ u : m, C (j, x) u * A (a, u) (b, v) := by
    intro a j x b v
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  ext x y
  simp only [blockTrace_apply, Fintype.sum_prod_type, reindex_apply, submatrix_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.sum_apply]
  calc ∑ a : r, ∑ j : k,
        ((((1 : Matrix r r R) ⊗ₖ C) * A) * ((1 : Matrix r r R) ⊗ₖ D)ᵀ) (a, (j, x)) (a, (j, y))
      = ∑ a : r, ∑ j : k, ∑ v : n, ∑ b : r,
          (if a = b then (((1 : Matrix r r R) ⊗ₖ C) * A) (a, (j, x)) (b, v) * D (j, y) v
            else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, kronecker_apply,
            Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
          exact Finset.sum_comm
    _ = ∑ j : k, ∑ a : r, ∑ v : n, (∑ u : m, C (j, x) u * A (a, u) (a, v)) * D (j, y) v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun v _ ↦ ?_
          simp [hL]
    _ = ∑ j : k, ((of fun a b ↦ C (j, a) b) * blockTrace A * (of fun a b ↦ D (j, a) b)ᵀ) x y := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mul_apply, transpose_apply, of_apply, blockTrace_apply,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm

/-- Stacked-family form of `Matrix.blockTrace_reindex_one_kronecker_mul_mul_transpose` for indexed
block families `C : k → Matrix p m R` and `D : k → Matrix q n R`. -/
theorem blockTrace_reindex_one_kronecker_of_mul_mul_transpose
    [Fintype r] [DecidableEq r] [Fintype k] [Fintype m] [Fintype n] [Semiring R]
    (A : Matrix (r × m) (r × n) R) (C : k → Matrix p m R) (D : k → Matrix q n R) :
    blockTrace (reindex (Equiv.prodAssoc r k p).symm (Equiv.prodAssoc r k q).symm
      (((1 : Matrix r r R) ⊗ₖ of fun (j, a) b ↦ C j a b) * A *
        ((1 : Matrix r r R) ⊗ₖ of fun (j, a) b ↦ D j a b)ᵀ)) =
      ∑ j : k, C j * blockTrace A * (D j)ᵀ := by
  have h := blockTrace_reindex_one_kronecker_mul_mul_transpose A
    (of fun (j, a) b ↦ C j a b) (of fun (j, a) b ↦ D j a b)
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hC : (of fun a b ↦ (of fun (j, a) b ↦ C j a b) (j, a) b) = C j := by ext a b; rfl
  have hD : (of fun a b ↦ (of fun (j, a) b ↦ D j a b) (j, a) b) = D j := by ext a b; rfl
  rw [hC, hD]

/-- Block trace of the cogram matrix `X * Xᵀ` for a block-column matrix `X : Matrix (r × m) n R`
equals the sum of block outer products `∑ a : r, X_a * X_aᵀ`. -/
theorem blockTrace_mul_transpose_self [Fintype r] [Fintype n] [NonUnitalNonAssocSemiring R]
    (X : Matrix (r × m) n R) :
    blockTrace (X * Xᵀ) = ∑ a : r, (of fun i j ↦ X (a, i) j) * (of fun i j ↦ X (a, i) j)ᵀ := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply]

end KroneckerBlockTrace

/-! ### 3. Kronecker Inversion, `CFC.sqrt`, `PosDef.invSqrt`, and Loewner Congruence -/

section KroneckerCongruence

/-- Inversion commutes with left Kronecker tensoring by the identity over any commutative ring
(without assuming invertibility of `A`). -/
theorem inv_one_kronecker {r n R : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) :
    ((1 : Matrix r r R) ⊗ₖ A)⁻¹ = (1 : Matrix r r R) ⊗ₖ A⁻¹ := by
  rw [inv_kronecker, inv_one]

/-- The continuous-functional-calculus square root of `1 ⊗ₖ R` for a real positive semidefinite
matrix `R` equals `1 ⊗ₖ CFC.sqrt R`. -/
theorem PosSemidef.cfcSqrt_one_kronecker {r n : Type*} [Fintype r] [DecidableEq r]
    [Fintype n] {R : Matrix n n ℝ} (hR : R.PosSemidef) :
    open scoped Classical in
    CFC.sqrt ((1 : Matrix r r ℝ) ⊗ₖ R) = (1 : Matrix r r ℝ) ⊗ₖ CFC.sqrt R := by
  classical
  have hsqrt_psd : ((1 : Matrix r r ℝ) ⊗ₖ CFC.sqrt R).PosSemidef :=
    PosSemidef.one.kronecker (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R))
  refine CFC.sqrt_unique ?_ hsqrt_psd.nonneg
  rw [← mul_kronecker_mul, Matrix.one_mul, CFC.sqrt_mul_sqrt_self R hR.nonneg]

/-- The inverse square root of `1 ⊗ₖ R` for a real positive definite matrix `R` equals
`1 ⊗ₖ hR.invSqrt`. -/
theorem PosDef.invSqrt_one_kronecker {r n : Type*} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {R : Matrix n n ℝ} (hR : R.PosDef) :
    (hR.one_kronecker (m := r)).invSqrt = (1 : Matrix r r ℝ) ⊗ₖ hR.invSqrt := by
  have hmul : CFC.sqrt ((1 : Matrix r r ℝ) ⊗ₖ R) * ((1 : Matrix r r ℝ) ⊗ₖ hR.invSqrt) = 1 := by
    rw [hR.posSemidef.cfcSqrt_one_kronecker, ← mul_kronecker_mul, Matrix.one_mul,
      hR.sqrt_mul_invSqrt, one_kronecker_one]
  rw [PosDef.invSqrt_def, Matrix.inv_eq_right_inv hmul]

/-- Congruence monotonicity in the Loewner order (`≤`) on the left: if `A ≤ B`, then
`T * A * Tᵀ ≤ T * B * Tᵀ`. -/
theorem mul_mul_transpose_le_mul_mul_transpose {m n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (h : A ≤ B) (T : Matrix m n ℝ) :
    T * A * Tᵀ ≤ T * B * Tᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    conjTranspose_mul_mul_le_conjTranspose_mul_mul Tᵀ h

/-- Congruence invariance in the Loewner order (`≤`) for invertible `T`:
`Tᵀ * A * T ≤ Tᵀ * B * T ↔ A ≤ B`. -/
theorem transpose_mul_mul_le_iff_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {T A B : Matrix n n ℝ} (hT : IsUnit T) :
    Tᵀ * A * T ≤ Tᵀ * B * T ↔ A ≤ B := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let : Invertible T := hT.invertible
    have hinv : (T⁻¹)ᵀ * (Tᵀ * A * T) * T⁻¹ ≤ (T⁻¹)ᵀ * (Tᵀ * B * T) * T⁻¹ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        conjTranspose_mul_mul_le_conjTranspose_mul_mul T⁻¹ h
    have hsimpl : ∀ M : Matrix n n ℝ, (T⁻¹)ᵀ * (Tᵀ * M * T) * T⁻¹ = M := fun M ↦ by
      calc (T⁻¹)ᵀ * (Tᵀ * M * T) * T⁻¹
          = ((T⁻¹)ᵀ * Tᵀ) * M * (T * T⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (T * T⁻¹)ᵀ * M * (T * T⁻¹) := by rw [← Matrix.transpose_mul]
        _ = M := by simp
    rwa [hsimpl A, hsimpl B] at hinv
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      conjTranspose_mul_mul_le_conjTranspose_mul_mul T h

/-- Left congruence invariance in the Loewner order (`≤`) for invertible `T`:
`T * A * Tᵀ ≤ T * B * Tᵀ ↔ A ≤ B`. -/
theorem mul_mul_transpose_le_iff_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {T A B : Matrix n n ℝ} (hT : IsUnit T) :
    T * A * Tᵀ ≤ T * B * Tᵀ ↔ A ≤ B := by
  simpa only [transpose_transpose] using
    transpose_mul_mul_le_iff_of_isUnit ((isUnit_transpose T).2 hT)

end KroneckerCongruence

/-! ### 4. Rectangular Gram–Cogram Loewner Duality -/

section GramCogramDuality

private lemma smul_le_zero_of_pos {m : Type*} {M : Matrix m m ℝ} {c : ℝ} (hc : 0 < c)
    (h : M ≤ 0) : c • M ≤ 0 := by
  rw [Matrix.le_iff, zero_sub] at h ⊢
  rw [← smul_neg]
  exact h.smul hc.le

private lemma smul_le_zero_iff_of_pos {m : Type*} {M : Matrix m m ℝ} {c : ℝ} (hc : 0 < c) :
    c • M ≤ 0 ↔ M ≤ 0 := by
  refine ⟨fun h ↦ ?_, smul_le_zero_of_pos hc⟩
  have hinv := smul_le_zero_of_pos (inv_pos.mpr hc) h
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hinv

/-- **Weighted rectangular Gram–Cogram Loewner equivalence**: for positive definite
`B : Matrix n n ℝ`, `C : Matrix m m ℝ`, arbitrary rectangular `X : Matrix m n ℝ`, and `c > 0`,
`Xᵀ * C * X ≤ c • B ↔ X * B⁻¹ * Xᵀ ≤ c • C⁻¹`. -/
theorem transpose_mul_mul_le_smul_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {B : Matrix n n ℝ} (hB : B.PosDef)
    {C : Matrix m m ℝ} (hC : C.PosDef) (X : Matrix m n ℝ) {c : ℝ} (hc : 0 < c) :
    Xᵀ * C * X ≤ c • B ↔ X * B⁻¹ * Xᵀ ≤ c • C⁻¹ := by
  let : Invertible C := hC.isUnit.invertible
  let : Invertible c := invertibleOfNonzero hc.ne'
  have h1 : Xᵀ * C * X ≤ c • B ↔ fromBlocks (-C⁻¹) X Xᵀ (-(c • B)) ≤ 0 := by
    rw [fromBlocks_le_zero_iff_of_posDef₁₁ hC.inv X (-(c • B)), Matrix.inv_inv_of_invertible,
      add_comm, ← sub_eq_add_neg, sub_nonpos]
  have h2 : fromBlocks (-C⁻¹) X Xᵀ (-(c • B)) ≤ 0 ↔ X * B⁻¹ * Xᵀ ≤ c • C⁻¹ := by
    rw [fromBlocks_le_zero_iff_of_posDef₂₂ (-C⁻¹) X (hB.smul hc),
      Matrix.inv_smul B c ((isUnit_iff_isUnit_det B).mp hB.isUnit), invOf_eq_inv,
      Matrix.mul_smul, Matrix.smul_mul, ← smul_le_zero_iff_of_pos hc, smul_add, smul_neg,
      smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_comm, ← sub_eq_add_neg, sub_nonpos]
  exact h1.trans h2

/-- **Unweighted rectangular Gram–Cogram Loewner equivalence**: for `X : Matrix m n ℝ` and `c > 0`,
`Xᵀ * X ≤ c • 1 ↔ X * Xᵀ ≤ c • 1`. -/
theorem transpose_mul_self_le_smul_one_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) {c : ℝ} (hc : 0 < c) :
    Xᵀ * X ≤ c • 1 ↔ X * Xᵀ ≤ c • 1 := by
  simpa only [Matrix.mul_one, inv_one] using
    transpose_mul_mul_le_smul_iff (B := (1 : Matrix n n ℝ)) PosDef.one
      (C := (1 : Matrix m m ℝ)) PosDef.one X hc

end GramCogramDuality

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Non-commutativity witness for `Matrix.blockTrace`: there exist `A, B` of size
`(Fin 2 × Fin 2) × (Fin 2 × Fin 2)` with `blockTrace (A * B) ≠ blockTrace (B * A)`. -/
theorem exists_blockTrace_mul_ne_comm :
    ∃ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      blockTrace (A * B) ≠ blockTrace (B * A) := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := single (0, 0) (1, 0) 1
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := single (1, 0) (0, 1) 1
  refine ⟨A, B, fun h ↦ ?_⟩
  have h01 := congr_fun₂ h 0 1
  have hAB : blockTrace (A * B) 0 1 = 1 := by
    simp [A, B, blockTrace_apply, single_apply]
  have hBA : blockTrace (B * A) 0 1 = 0 := by
    simp [A, B, blockTrace_apply]
  rw [hAB, hBA] at h01
  exact one_ne_zero h01

/-- Bidirectional Loewner gap between `Xᵀ * X` and `blockTrace (X * Xᵀ)` on `Fin 2 × Fin 2`:
neither `Xᵀ * X ≤ 1` nor `blockTrace (X * Xᵀ) ≤ 1` implies the other. -/
theorem exists_blockTrace_mul_transpose_self_loewner_gap :
    (∃ X : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ, Xᵀ * X ≤ 1 ∧ ¬ blockTrace (X * Xᵀ) ≤ 1) ∧
      (∃ Y : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ, blockTrace (Y * Yᵀ) ≤ 1 ∧ ¬ Yᵀ * Y ≤ 1) := by
  let X : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := of fun (a, i) j ↦ if i = 0 ∧ a = j then 1 else 0
  let Y : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := of fun (a, i) j ↦ if j = 0 ∧ a = i then 1 else 0
  refine ⟨⟨X, ?_, ?_⟩, ⟨Y, ?_, ?_⟩⟩
  · have hXX : Xᵀ * X = 1 := by
      ext j₁ j₂
      fin_cases j₁ <;> fin_cases j₂ <;>
        simp [X, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [hXX]
  · intro hle
    have hdiag : 0 ≤ ((1 : Matrix (Fin 2) (Fin 2) ℝ) - blockTrace (X * Xᵀ)) 0 0 :=
      (Matrix.le_iff.mp hle).diag_nonneg
    have h2 : blockTrace (X * Xᵀ) 0 0 = 2 := by
      simp [X, blockTrace_apply, Matrix.mul_apply]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, h2] at hdiag
    linarith
  · have hYY : blockTrace (Y * Yᵀ) = 1 := by
      ext i₁ i₂
      fin_cases i₁ <;> fin_cases i₂ <;>
        simp [Y, blockTrace_apply, Matrix.mul_apply]
    rw [hYY]
  · intro hle
    have hdiag : 0 ≤ ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Yᵀ * Y) 0 0 :=
      (Matrix.le_iff.mp hle).diag_nonneg
    have h2 : (Yᵀ * Y) 0 0 = 2 := by
      simp [Y, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, h2] at hdiag
    linarith

/-- Non-vacuity witness for `Matrix.transpose_mul_mul_le_smul_iff` on `Fin 2` with non-identity
positive definite weights `B, C` and non-diagonal coupling `X`. -/
theorem exists_transpose_mul_mul_le_smul_witness_fin_two :
    ∃ (B C X : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ),
      B.PosDef ∧ C.PosDef ∧ B ≠ 1 ∧ C ≠ 1 ∧ 0 < c ∧
        Xᵀ * C * X ≤ c • B ∧ X * B⁻¹ * Xᵀ ≤ c • C⁻¹ := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
  let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 9]
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    of fun i j ↦ if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then 1 else 0
  have hB : B.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hC : C.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hBne : B ≠ 1 := fun h ↦ by
    have h0 := congr_fun₂ h 0 0
    simp [B] at h0
  have hCne : C ≠ 1 := fun h ↦ by
    have h0 := congr_fun₂ h 0 0
    simp [C] at h0
  have hle : Xᵀ * C * X ≤ (6 : ℝ) • B := by
    rw [Matrix.le_iff]
    have hdiff : (6 : ℝ) • B - Xᵀ * C * X = diagonal ![3, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, C, X, Matrix.mul_apply] <;> norm_num
    rw [hdiff]
    exact posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  exact ⟨B, C, X, 6, hB, hC, hBne, hCne, by norm_num, hle,
    (transpose_mul_mul_le_smul_iff hB hC X (by norm_num)).mp hle⟩

end Witnesses

end Matrix
