module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Row-Constant Matrices, Characteristic Polynomials, and Rank-One Power Iteration

This module develops the algebraic, spectral, and power-iteration theory of square row-constant
matrices `Matrix.rowConstant m`, whose `(i, j)`-entry equals `m i` for all `i, j`:

1. **Definition and algebraic closure**: `Matrix.rowConstant m` equals the rank-at-most-one outer
   product `Matrix.vecMulVec m (fun _ ↦ 1)` (`Matrix.rowConstant_eq_vecMulVec`) and Mathlib's
   `Matrix.replicateCol n m` (`Matrix.rowConstant_eq_replicateCol`). Left multiplication by any
   matrix `A` preserves the row-constant family via `A * rowConstant b = rowConstant (A *ᵥ b)`
   (`Matrix.mul_rowConstant`), yielding explicit formulas for matrix-vector action
   (`Matrix.rowConstant_mulVec`), products (`Matrix.rowConstant_mul_rowConstant`), powers
   (`Matrix.rowConstant_sq`, `Matrix.rowConstant_pow`, `Matrix.mul_rowConstant_pow`), and traces
   (`Matrix.trace_rowConstant`).
2. **Characteristic polynomial and determinant**: over any commutative ring, the characteristic
   polynomial satisfies `(rowConstant m).charpoly = X ^ card n - C (∑ i, m i) * X ^ (card n - 1)`
   (`Matrix.charpoly_rowConstant_eq_sub`), factoring as
   `X ^ (card n - 1) * (X - C (∑ i, m i))` whenever `n` is nonempty (`Matrix.charpoly_rowConstant`),
   with explicit evaluation (`Matrix.eval_charpoly_rowConstant`) and determinant formula
   `det (z • 1 - rowConstant m) = z ^ card n - (∑ i, m i) * z ^ (card n - 1)`
   (`Matrix.det_smul_one_sub_rowConstant`).
3. **Left-multiplied and inverted rank-one matrices**: explicit double-sum trace formulas for
   `A * rowConstant b` (`Matrix.trace_mul_rowConstant`) and `A⁻¹ * rowConstant b`
   (`Matrix.trace_inv_mul_rowConstant`), together with exact column-cancellation identities when
   `IsUnit A.det`: `A⁻¹ * rowConstant (fun i ↦ A i j) = rowConstant (Pi.single j 1)`
   (`Matrix.inv_mul_rowConstant_col`), eigenvector fixation
   (`Matrix.inv_mul_rowConstant_col_mulVec_single`), and unit trace
   (`Matrix.trace_inv_mul_rowConstant_col_eq_one`).
4. **Nilpotency and real power-iteration convergence**: vanishing trace implies square-zero
   nilpotency (`Matrix.rowConstant_sq_eq_zero_of_sum_eq_zero`,
   `Matrix.isNilpotent_rowConstant_of_sum_eq_zero`), which is an exact characterization over
   integral domains (`Matrix.isNilpotent_rowConstant_iff`). Over `ℝ`, power-iteration convergence
   `(rowConstant m ^ k) *ᵥ v → 0` for all `v` is equivalent to `|∑ i, m i| < 1`
   (`Matrix.tendsto_rowConstant_pow_mulVec_iff`), extending directly to `A * rowConstant b`
   (`Matrix.tendsto_mul_rowConstant_pow_mulVec_iff`) and `A⁻¹ * rowConstant b`
   (`Matrix.tendsto_inv_mul_rowConstant_pow_mulVec_iff`), illustrated by concrete `Fin 2` witnesses
   for converging nonzero-trace, nilpotent nonzero, and diverging matrices.

## Main declarations

* `Matrix.rowConstant`, `Matrix.rowConstant_def`, `Matrix.rowConstant_apply`,
  `Matrix.rowConstant_eq_replicateCol`, `Matrix.rowConstant_eq_vecMulVec`,
  `Matrix.rowConstant_zero`, `Matrix.rowConstant_add`, `Matrix.rowConstant_neg`,
  `Matrix.rowConstant_sub`, `Matrix.rowConstant_smul`, `Matrix.rowConstant_injective`,
  `Matrix.rowConstant_inj`, `Matrix.rowConstant_eq_zero_iff`
* `Matrix.rowConstant_mulVec`, `Matrix.mul_rowConstant`, `Matrix.rowConstant_mul_rowConstant`,
  `Matrix.rowConstant_sq`, `Matrix.rowConstant_pow`, `Matrix.trace_rowConstant`,
  `Matrix.mul_rowConstant_pow`
* `Matrix.charpoly_rowConstant_eq_sub`, `Matrix.charpoly_rowConstant`,
  `Matrix.eval_charpoly_rowConstant`, `Matrix.det_smul_one_sub_rowConstant`,
  `Matrix.det_rowConstant`, `Matrix.charpoly_mul_rowConstant`
* `Matrix.trace_mul_rowConstant`, `Matrix.trace_inv_mul_rowConstant`,
  `Matrix.inv_mul_rowConstant_col`, `Matrix.inv_mul_rowConstant_col_mulVec_single`,
  `Matrix.trace_inv_mul_rowConstant_col_eq_one`
* `Matrix.rowConstant_sq_eq_zero_of_sum_eq_zero`,
  `Matrix.isNilpotent_rowConstant_of_sum_eq_zero`, `Matrix.isNilpotent_rowConstant_iff`,
  `Matrix.tendsto_rowConstant_pow_mulVec_iff`, `Matrix.tendsto_mul_rowConstant_pow_mulVec_iff`,
  `Matrix.tendsto_inv_mul_rowConstant_pow_mulVec_iff`
* `Matrix.rowConstant_converging_witness`, `Matrix.rowConstant_nilpotent_witness`,
  `Matrix.rowConstant_diverging_witness`

## References

* Francis Appiah, Daniel Appelö, Jeffrey W. Banks, Cassandra Carrick, William D. Henshaw, et
  al., *A Multi-Frequency Helmholtz Solver Based on the WaveHoltz Algorithm*, arXiv:2507.23613
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Definition and basic algebraic API -/

section Basic

variable {n R : Type*}

/-- The square matrix over `n` whose `i`-th row is constantly equal to `m i`. -/
def rowConstant (m : n → R) : Matrix n n R :=
  Matrix.of fun i _ ↦ m i

/-- Definitional unfolding lemma for `Matrix.rowConstant`. -/
theorem rowConstant_def (m : n → R) : rowConstant m = Matrix.of fun i _ ↦ m i :=
  rfl

@[simp, grind =]
theorem rowConstant_apply (m : n → R) (i j : n) : rowConstant m i j = m i :=
  rfl

/-- `Matrix.rowConstant m` coincides with `Matrix.replicateCol n m`. -/
theorem rowConstant_eq_replicateCol (m : n → R) : rowConstant m = replicateCol n m :=
  rfl

/-- Over any `MulOneClass`, `rowConstant m` is the rank-at-most-one outer product
`vecMulVec m (fun _ ↦ 1)`. -/
theorem rowConstant_eq_vecMulVec [MulOneClass R] (m : n → R) :
    rowConstant m = vecMulVec m (fun _ ↦ 1) := by
  ext i j
  simp [vecMulVec_apply]

@[simp]
theorem rowConstant_zero [Zero R] : rowConstant (0 : n → R) = 0 :=
  rfl

@[simp]
theorem rowConstant_add [Add R] (m₁ m₂ : n → R) :
    rowConstant (m₁ + m₂) = rowConstant m₁ + rowConstant m₂ :=
  rfl

@[simp]
theorem rowConstant_neg [Neg R] (m : n → R) : rowConstant (-m) = -rowConstant m :=
  rfl

@[simp]
theorem rowConstant_sub [Sub R] (m₁ m₂ : n → R) :
    rowConstant (m₁ - m₂) = rowConstant m₁ - rowConstant m₂ :=
  rfl

@[simp]
theorem rowConstant_smul {S : Type*} [SMul S R] (c : S) (m : n → R) :
    rowConstant (c • m) = c • rowConstant m :=
  rfl

/-- When `n` is nonempty, `Matrix.rowConstant` is injective on `n → R`. -/
theorem rowConstant_injective [Nonempty n] :
    Function.Injective (rowConstant : (n → R) → Matrix n n R) :=
  replicateCol_injective

@[simp]
theorem rowConstant_inj [Nonempty n] {m₁ m₂ : n → R} :
    rowConstant m₁ = rowConstant m₂ ↔ m₁ = m₂ :=
  rowConstant_injective.eq_iff

@[simp]
theorem rowConstant_eq_zero_iff [Zero R] [Nonempty n] {m : n → R} :
    rowConstant m = 0 ↔ m = 0 :=
  rowConstant_inj

@[simp]
theorem trace_rowConstant [Fintype n] [AddCommMonoid R] (m : n → R) :
    (rowConstant m).trace = ∑ i, m i :=
  rfl

end Basic

/-! ### 2. Products, powers, and left multiplication -/

section Algebra

variable {n R : Type*} [Fintype n]

/-- Left multiplication by any matrix `A` preserves row-constant matrices:
`A * rowConstant b = rowConstant (A *ᵥ b)`. -/
theorem mul_rowConstant [NonUnitalNonAssocSemiring R] (A : Matrix n n R) (b : n → R) :
    A * rowConstant b = rowConstant (A *ᵥ b) := by
  ext i j
  rfl

/-- The trace of `A * rowConstant b` equals the weighted column-sum dot product
`∑ k, (∑ i, A i k) * b k`. -/
theorem trace_mul_rowConstant [NonUnitalNonAssocSemiring R] (A : Matrix n n R) (b : n → R) :
    (A * rowConstant b).trace = ∑ k, (∑ i, A i k) * b k := by
  rw [mul_rowConstant, trace_rowConstant]
  simp_rw [mulVec, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul ..).symm

/-- Action of a row-constant matrix on a vector scales `m` by the sum of entries of `v`. -/
theorem rowConstant_mulVec [CommSemiring R] (m v : n → R) :
    rowConstant m *ᵥ v = (∑ j, v j) • m := by
  ext i
  simp [mulVec, dotProduct, ← Finset.mul_sum, mul_comm]

/-- Product of two row-constant matrices scales the left factor by the trace of the right factor. -/
theorem rowConstant_mul_rowConstant [CommSemiring R] (m b : n → R) :
    rowConstant m * rowConstant b = (∑ j, b j) • rowConstant m := by
  rw [mul_rowConstant, rowConstant_mulVec, rowConstant_smul]

/-- The square of a row-constant matrix scales it by its trace `∑ i, m i`. -/
theorem rowConstant_sq [DecidableEq n] [CommSemiring R] (m : n → R) :
    rowConstant m ^ 2 = (∑ i, m i) • rowConstant m := by
  rw [sq, rowConstant_mul_rowConstant]

/-- Positive powers of a row-constant matrix satisfy
`rowConstant m ^ (k + 1) = (∑ i, m i) ^ k • rowConstant m`. -/
theorem rowConstant_pow [DecidableEq n] [CommSemiring R] (m : n → R) (k : ℕ) :
    rowConstant m ^ (k + 1) = (∑ i, m i) ^ k • rowConstant m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, rowConstant_mul_rowConstant, smul_smul, ← pow_succ]

/-- Positive powers of any left-multiplied row-constant matrix `A * rowConstant b` satisfy
`(A * rowConstant b) ^ (k + 1) = (A * rowConstant b).trace ^ k • (A * rowConstant b)`. -/
theorem mul_rowConstant_pow [DecidableEq n] [CommSemiring R]
    (A : Matrix n n R) (b : n → R) (k : ℕ) :
    (A * rowConstant b) ^ (k + 1) = (A * rowConstant b).trace ^ k • (A * rowConstant b) := by
  rw [mul_rowConstant, rowConstant_pow, trace_rowConstant]

/-- A row-constant matrix with vanishing entry sum has zero square. -/
theorem rowConstant_sq_eq_zero_of_sum_eq_zero [DecidableEq n] [CommSemiring R]
    {m : n → R} (hm : ∑ i, m i = 0) : rowConstant m ^ 2 = 0 := by
  rw [rowConstant_sq, hm, zero_smul]

/-- A row-constant matrix with vanishing entry sum is nilpotent. -/
theorem isNilpotent_rowConstant_of_sum_eq_zero [DecidableEq n] [CommSemiring R]
    {m : n → R} (hm : ∑ i, m i = 0) : IsNilpotent (rowConstant m) :=
  ⟨2, rowConstant_sq_eq_zero_of_sum_eq_zero hm⟩

end Algebra

/-! ### 3. Characteristic polynomial, determinant, and inverse left multiplication -/

section CharpolyAndInv

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Unconditional formula for the characteristic polynomial of a row-constant matrix over a
commutative ring. -/
theorem charpoly_rowConstant_eq_sub (m : n → R) :
    (rowConstant m).charpoly =
      Polynomial.X ^ Fintype.card n -
        Polynomial.C (∑ i, m i) * Polynomial.X ^ (Fintype.card n - 1) := by
  rw [rowConstant_eq_vecMulVec, charpoly_vecMulVec, Polynomial.smul_eq_C_mul]
  simp [dotProduct]

/-- Factored characteristic polynomial of a row-constant matrix on a nonempty finite index type:
`(rowConstant m).charpoly = X ^ (card n - 1) * (X - C (∑ i, m i))`. -/
theorem charpoly_rowConstant [Nonempty n] (m : n → R) :
    (rowConstant m).charpoly =
      Polynomial.X ^ (Fintype.card n - 1) * (Polynomial.X - Polynomial.C (∑ i, m i)) := by
  rw [charpoly_rowConstant_eq_sub, mul_sub, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos,
    mul_comm (Polynomial.X ^ (Fintype.card n - 1))]

/-- Factored characteristic polynomial of a left-multiplied row-constant matrix `A * rowConstant b`
on a nonempty finite index type. -/
theorem charpoly_mul_rowConstant [Nonempty n] (A : Matrix n n R) (b : n → R) :
    (A * rowConstant b).charpoly =
      Polynomial.X ^ (Fintype.card n - 1) *
        (Polynomial.X - Polynomial.C (A * rowConstant b).trace) := by
  rw [mul_rowConstant, charpoly_rowConstant, trace_rowConstant]

/-- Evaluation of the characteristic polynomial of a row-constant matrix at `z : R`. -/
theorem eval_charpoly_rowConstant (m : n → R) (z : R) :
    (rowConstant m).charpoly.eval z =
      z ^ Fintype.card n - (∑ i, m i) * z ^ (Fintype.card n - 1) := by
  rw [charpoly_rowConstant_eq_sub]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]

/-- Explicit determinant of `z • 1 - rowConstant m` over any commutative ring. -/
theorem det_smul_one_sub_rowConstant (m : n → R) (z : R) :
    (z • (1 : Matrix n n R) - rowConstant m).det =
      z ^ Fintype.card n - (∑ i, m i) * z ^ (Fintype.card n - 1) := by
  have hscalar : z • (1 : Matrix n n R) = scalar n z := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hscalar, ← eval_charpoly, eval_charpoly_rowConstant]

/-- Any row-constant matrix of size at least `2` has zero determinant. -/
theorem det_rowConstant [Nontrivial n] (m : n → R) : (rowConstant m).det = 0 := by
  rw [rowConstant_eq_vecMulVec]
  exact det_vecMulVec m (fun _ ↦ 1)

/-- Trace of `A⁻¹ * rowConstant b` expanded by column sums of `A⁻¹`. -/
theorem trace_inv_mul_rowConstant (A : Matrix n n R) (b : n → R) :
    (A⁻¹ * rowConstant b).trace = ∑ k, (∑ i, A⁻¹ i k) * b k :=
  trace_mul_rowConstant A⁻¹ b

/-- When `A` has unit determinant, left-multiplying the row-constant matrix formed from the `j`-th
column of `A` by `A⁻¹` yields `rowConstant (Pi.single j 1)`. -/
theorem inv_mul_rowConstant_col {A : Matrix n n R} (hA : IsUnit A.det) (j : n) :
    A⁻¹ * rowConstant (fun i ↦ A i j) = rowConstant (Pi.single j 1) := by
  rw [mul_rowConstant]
  congr 1
  have hcol : (fun i ↦ A i j) = A *ᵥ Pi.single j 1 := by
    ext i
    simp [mulVec_single]
  rw [hcol, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]

/-- When `A` has unit determinant, `Pi.single j 1` is a fixed vector of
`A⁻¹ * rowConstant (fun i ↦ A i j)`. -/
theorem inv_mul_rowConstant_col_mulVec_single {A : Matrix n n R} (hA : IsUnit A.det) (j : n) :
    (A⁻¹ * rowConstant (fun i ↦ A i j)) *ᵥ Pi.single j 1 = Pi.single j 1 := by
  rw [inv_mul_rowConstant_col hA, rowConstant_mulVec]
  simp

/-- When `A` has unit determinant, `A⁻¹ * rowConstant (fun i ↦ A i j)` has trace `1`. -/
theorem trace_inv_mul_rowConstant_col_eq_one {A : Matrix n n R} (hA : IsUnit A.det) (j : n) :
    (A⁻¹ * rowConstant (fun i ↦ A i j)).trace = 1 := by
  rw [inv_mul_rowConstant_col hA, trace_rowConstant]
  simp

/-- Over an integral domain, a row-constant matrix is nilpotent if and only if its entry sum
vanishes. -/
theorem isNilpotent_rowConstant_iff [IsDomain R] {m : n → R} :
    IsNilpotent (rowConstant m) ↔ ∑ i, m i = 0 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, isNilpotent_rowConstant_of_sum_eq_zero⟩
  by_contra hsum
  obtain ⟨i₀, -, hm₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  cases k with
  | zero =>
    have h1 : (1 : Matrix n n R) i₀ i₀ = 0 := by
      simpa using congr_fun (congr_fun hk i₀) i₀
    simp at h1
  | succ r =>
    have hr : ((rowConstant m) ^ (r + 1)) i₀ i₀ = 0 := by
      simpa using congr_fun (congr_fun hk i₀) i₀
    rw [rowConstant_pow, Matrix.smul_apply, rowConstant_apply, smul_eq_mul, mul_eq_zero] at hr
    exact hsum (eq_zero_of_pow_eq_zero (hr.resolve_right hm₀))

end CharpolyAndInv

/-! ### 4. Real power-iteration convergence and concrete separation witnesses -/

section RealConvergence

open Filter
open scoped Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Power iteration `(rowConstant m ^ k) *ᵥ v` converges to `0` for every vector `v : n → ℝ`
if and only if `|∑ i, m i| < 1`. -/
theorem tendsto_rowConstant_pow_mulVec_iff (m : n → ℝ) :
    (∀ v : n → ℝ, Tendsto (fun k ↦ (rowConstant m ^ k) *ᵥ v) atTop (𝓝 0)) ↔
      |∑ i, m i| < 1 := by
  constructor
  · intro h
    by_cases hsum : ∑ i, m i = 0
    · simp [hsum]
    · obtain ⟨i₀, -, hm₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      have hcoord : Tendsto (fun k ↦ ((rowConstant m ^ (k + 1)) *ᵥ Pi.single i₀ (1 : ℝ)) i₀)
          atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).mpr ((tendsto_pi_nhds.mp (h (Pi.single i₀ 1))) i₀)
      have hscaled : Tendsto (fun k ↦ (∑ i, m i) ^ k * m i₀) atTop (𝓝 0) := by
        refine hcoord.congr fun k ↦ ?_
        rw [rowConstant_pow, smul_mulVec, rowConstant_mulVec]
        simp [smul_eq_mul]
      have hpow : Tendsto (fun k ↦ (∑ i, m i) ^ k) atTop (𝓝 0) := by
        simpa [mul_inv_cancel_right₀ hm₀] using hscaled.mul_const (m i₀)⁻¹
      exact tendsto_pow_atTop_nhds_zero_iff.mp hpow
  · intro hlt v
    rw [← tendsto_add_atTop_iff_nat 1]
    have hpow : Tendsto (fun k : ℕ ↦ (∑ i, m i) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_iff.mpr hlt
    have hsmul : Tendsto (fun k : ℕ ↦ (∑ i, m i) ^ k • (rowConstant m *ᵥ v)) atTop (𝓝 0) := by
      simpa using hpow.smul_const (rowConstant m *ᵥ v)
    refine hsmul.congr fun k ↦ ?_
    rw [rowConstant_pow, smul_mulVec]

/-- Power iteration `((A * rowConstant b) ^ k) *ᵥ v` converges to `0` for every `v : n → ℝ`
if and only if `|(A * rowConstant b).trace| < 1`. -/
theorem tendsto_mul_rowConstant_pow_mulVec_iff (A : Matrix n n ℝ) (b : n → ℝ) :
    (∀ v : n → ℝ, Tendsto (fun k ↦ ((A * rowConstant b) ^ k) *ᵥ v) atTop (𝓝 0)) ↔
      |(A * rowConstant b).trace| < 1 := by
  rw [mul_rowConstant, trace_rowConstant, tendsto_rowConstant_pow_mulVec_iff]

/-- Power iteration `((A⁻¹ * rowConstant b) ^ k) *ᵥ v` converges to `0` for every `v : n → ℝ`
if and only if `|(A⁻¹ * rowConstant b).trace| < 1`. -/
theorem tendsto_inv_mul_rowConstant_pow_mulVec_iff (A : Matrix n n ℝ) (b : n → ℝ) :
    (∀ v : n → ℝ, Tendsto (fun k ↦ ((A⁻¹ * rowConstant b) ^ k) *ᵥ v) atTop (𝓝 0)) ↔
      |(A⁻¹ * rowConstant b).trace| < 1 :=
  tendsto_mul_rowConstant_pow_mulVec_iff A⁻¹ b

/-- Concrete `Fin 2` witness over `ℝ`: `m = ![1 / 4, 1 / 4]` gives a row-constant matrix of nonzero
trace `1 / 2` whose power iterations converge to `0` from every initial vector. -/
theorem rowConstant_converging_witness :
    (rowConstant (![1 / 4, 1 / 4] : Fin 2 → ℝ)).trace = 1 / 2 ∧
      (rowConstant (![1 / 4, 1 / 4] : Fin 2 → ℝ)).trace ≠ 0 ∧
      (∀ v : Fin 2 → ℝ,
        Tendsto (fun k ↦ (rowConstant (![1 / 4, 1 / 4] : Fin 2 → ℝ) ^ k) *ᵥ v) atTop (𝓝 0)) := by
  have hsum : ∑ i : Fin 2, (![1 / 4, 1 / 4] : Fin 2 → ℝ) i = 1 / 2 := by
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [trace_rowConstant, hsum]
  · rw [trace_rowConstant, hsum]
    norm_num
  · rw [tendsto_rowConstant_pow_mulVec_iff, hsum]
    norm_num

/-- Concrete `Fin 2` witness over `ℝ`: `m = ![1, -1]` produces a nonzero row-constant matrix whose
square vanishes, hence is nilpotent. -/
theorem rowConstant_nilpotent_witness :
    rowConstant (![1, -1] : Fin 2 → ℝ) ≠ 0 ∧
      rowConstant (![1, -1] : Fin 2 → ℝ) ^ 2 = 0 ∧
      IsNilpotent (rowConstant (![1, -1] : Fin 2 → ℝ)) := by
  have hsum : ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = 0 := by
    simp [Fin.sum_univ_two]
  refine ⟨?_, rowConstant_sq_eq_zero_of_sum_eq_zero hsum,
    isNilpotent_rowConstant_of_sum_eq_zero hsum⟩
  intro h0
  have h00 : rowConstant (![1, -1] : Fin 2 → ℝ) 0 0 = 0 := by
    simpa using congr_fun (congr_fun h0 0) 0
  simp at h00

/-- Concrete `Fin 2` witness over `ℝ`: `m = ![1, 1]` has trace `2 ≥ 1`, so its power iterations do
not converge to `0` for all initial vectors. -/
theorem rowConstant_diverging_witness :
    ¬ ∀ v : Fin 2 → ℝ,
      Tendsto (fun k ↦ (rowConstant (![1, 1] : Fin 2 → ℝ) ^ k) *ᵥ v) atTop (𝓝 0) := by
  rw [tendsto_rowConstant_pow_mulVec_iff, Fin.sum_univ_two]
  norm_num

end RealConvergence

end Matrix
