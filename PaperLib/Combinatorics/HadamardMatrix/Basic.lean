module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import PaperLib.LinearAlgebra.Matrix.HadamardMatrix.Conjecture
public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
public import PaperLib.Combinatorics.BooleanFunction.BentDuality

/-!
# Real Hadamard Matrices, Regularity, Bush Type, and Sylvester Construction

This module develops the foundational theory of real Hadamard matrices on top of
`Mathlib.LinearAlgebra.Matrix.HadamardMatrix`,
`PaperLib.LinearAlgebra.Matrix.HadamardMatrix.Conjecture`, `Matrix.sylvesterMatrix`, and
`BooleanFunction.walshHadamardTransform`:

1. **Real Hadamard entry and orthogonality API**: `±1` entry dichotomy
   (`Matrix.IsHadamard.apply_eq_one_or_neg_one_of_trivialStar`), entrywise unit-square identity
   (`Matrix.IsHadamard.entry_sq_eq_one`), real orthogonality $H H^{\top} = |n| I$ and
   $H^{\top} H = |n| I$ (`Matrix.IsHadamard.mul_transpose`, `Matrix.IsHadamard.transpose_mul`),
   and invertibility (`Matrix.IsHadamard.det_ne_zero_real`), complementing
   `PaperLib.Matrix.IsHadamard.four_dvd_card_of_real`.
2. **Normalized Hadamard matrices**: `Matrix.IsNormalizedRealHadamard` on pointed finite
   index types, transpose invariance, orthogonality vanishing of nonzero row/column sums, and
   non-regularity for order $> 1$.
3. **Regular Hadamard matrices**: `Matrix.IsRegularHadamard` with constant line sum $\sigma$,
   closure under negation, transposition, reindexing, and Kronecker products, the order-square
   identity $|n| = \sigma^2$, the all-ones eigenvector property, and the $4u^2$ / $\pm 2u$
   classification (`Matrix.IsRegularHadamard.exists_sq_eq`) for order $> 2$.
4. **Bush-type Hadamard matrices**: `Matrix.IsBushTypeHadamard` of order $4u^2$, transposition,
   regularity with line sum $2u$, and the block-constant $2u$-eigenvector property
   (`Matrix.IsBushTypeHadamard.mulVec_blockConst`).
5. **Sylvester Hadamard matrices on $\mathrm{Fin}\,h \to \mathrm{ZMod}\,2$**:
   `Matrix.sylvesterZMod2`, symmetry, normalization, the recursive binary enumeration equivalence
   `Matrix.zmodTwoFunEquivFin` identifying `Matrix.sylvesterZMod2 h` with
   `Matrix.sylvesterMatrix h`, and the matrix-vector bridge `Matrix.sylvesterZMod2_mulVec_boolSign`
   to `BooleanFunction.walshHadamardTransform`.
6. **Concrete nontrivial witnesses**: the $4 \times 4$ and $16 \times 16$ regular Hadamard matrices
   `Matrix.hadamardFourRegular` and `Matrix.hadamardSixteenRegular`, a Bush-type witness of order
   $4$, and non-regularity of `Matrix.sylvesterMatrix 2`.

## Main declarations

- `Matrix.IsHadamard.apply_eq_one_or_neg_one_of_trivialStar`, `Matrix.IsHadamard.entry_sq_eq_one`,
  `Matrix.IsHadamard.mul_transpose`, `Matrix.IsHadamard.transpose_mul`,
  `Matrix.IsHadamard.det_ne_zero_real`: basic real Hadamard properties.
- `Matrix.IsNormalizedRealHadamard`, `Matrix.IsNormalizedRealHadamard.not_isRegularHadamard`:
  normalized Hadamard matrices and non-regularity for order $> 1$.
- `Matrix.IsRegularHadamard`, `Matrix.IsRegularHadamard.card_eq_sq`,
  `Matrix.IsRegularHadamard.mulVec_const_one`, `Matrix.IsRegularHadamard.exists_sq_eq`,
  `Matrix.IsRegularHadamard.kronecker`: regular Hadamard matrices, order classification, and
  closures.
- `Matrix.IsBushTypeHadamard`, `Matrix.IsBushTypeHadamard.isRegularHadamard`,
  `Matrix.IsBushTypeHadamard.mulVec_blockConst`: Bush-type Hadamard matrices and block-constant
  eigenvectors.
- `Matrix.sylvesterZMod2`, `Matrix.zmodTwoFunEquivFin`,
  `Matrix.sylvesterZMod2_reindex_eq_sylvesterMatrix`, `Matrix.sylvesterZMod2_mulVec_boolSign`:
  Sylvester Hadamard matrix over $\mathbb{F}_2^h$, equivalence with `Matrix.sylvesterMatrix h`,
  and Walsh–Hadamard transform bridge.
- `Matrix.hadamardFourRegular`, `Matrix.isBushTypeHadamard_hadamardFourRegular`,
  `Matrix.hadamardSixteenRegular`, `Matrix.isRegularHadamard_hadamardSixteenRegular`,
  `Matrix.not_isRegularHadamard_sylvesterMatrix_two`: concrete witnesses.

## References

* Minjia Shi, Yaya Li, Wei Cheng, Dean Crnković, Denis Krotov, et al., *Self-dual Hadamard bent
  sequences*, arXiv:2203.16439 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Basic Real Hadamard Properties -/

section RealHadamard

/-- Every entry of a Hadamard matrix over a ring without zero divisors and with trivial star
equals $1$ or $-1$. -/
theorem IsHadamard.apply_eq_one_or_neg_one_of_trivialStar {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [StarRing R] [TrivialStar R] [NoZeroDivisors R]
    {H : Matrix n n R} (hH : H.IsHadamard) (i j : n) :
    H i j = 1 ∨ H i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j)

/-- Every entry of a Hadamard matrix over a semiring with trivial star squares to $1$. -/
theorem IsHadamard.entry_sq_eq_one {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [StarRing R] [TrivialStar R]
    {H : Matrix n n R} (hH : H.IsHadamard) (i j : n) :
    H i j ^ 2 = 1 := by
  have hmem := (Unitary.mem_iff.mp (hH.apply_mem i j)).1
  rw [star_trivial, ← sq] at hmem
  exact hmem

/-- Row-orthogonality of a Hadamard matrix over a semiring with trivial star:
$H H^{\top} = |n|\,I$. -/
theorem IsHadamard.mul_transpose {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [StarRing R] [TrivialStar R]
    {H : Matrix n n R} (hH : H.IsHadamard) :
    H * Hᵀ = (Fintype.card n : R) • (1 : Matrix n n R) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.mul_conjTranspose

/-- Column-orthogonality of a Hadamard matrix over a semiring with trivial star:
$H^{\top} H = |n|\,I$. -/
theorem IsHadamard.transpose_mul {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [StarRing R] [TrivialStar R]
    {H : Matrix n n R} (hH : H.IsHadamard) :
    Hᵀ * H = (Fintype.card n : R) • (1 : Matrix n n R) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul

/-- Every real Hadamard matrix has nonzero determinant. -/
theorem IsHadamard.det_ne_zero_real {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) : H.det ≠ 0 := by
  by_cases hn : Nonempty n
  · exact hH.det_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · rw [not_nonempty_iff] at hn
    rw [Matrix.det_isEmpty]
    exact one_ne_zero

end RealHadamard

/-! ### 2. Normalized Hadamard Matrices -/

section NormalizedHadamard

/-- A real Hadamard matrix $H \in M_{n \times n}(\mathbb{R})$ on a pointed finite index type
`n` is *normalized* if every entry of its zeroth row and zeroth column equals $1$. -/
@[expose] def IsNormalizedRealHadamard {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (H : Matrix n n ℝ) : Prop :=
  H.IsHadamard ∧ (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1)

/-- Definitional unfolding of `Matrix.IsNormalizedRealHadamard`. -/
theorem isNormalizedRealHadamard_def {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (H : Matrix n n ℝ) :
    H.IsNormalizedRealHadamard = (H.IsHadamard ∧ (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1)) := by
  rfl

/-- Logical characterization of `Matrix.IsNormalizedRealHadamard`. -/
@[simp, grind =]
theorem isNormalizedRealHadamard_iff {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    {H : Matrix n n ℝ} :
    H.IsNormalizedRealHadamard ↔ H.IsHadamard ∧ (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) := by
  rfl

namespace IsNormalizedRealHadamard

variable {n : Type*} [Fintype n] [DecidableEq n] [Zero n] {H : Matrix n n ℝ}

/-- Underlying `Matrix.IsHadamard` witness of a normalized Hadamard matrix. -/
theorem isHadamard (hH : H.IsNormalizedRealHadamard) : H.IsHadamard :=
  hH.1

/-- Every entry in the zeroth row of a normalized Hadamard matrix equals $1$. -/
theorem row_zero (hH : H.IsNormalizedRealHadamard) (j : n) : H 0 j = 1 :=
  hH.2.1 j

/-- Every entry in the zeroth column of a normalized Hadamard matrix equals $1$. -/
theorem col_zero (hH : H.IsNormalizedRealHadamard) (i : n) : H i 0 = 1 :=
  hH.2.2 i

/-- The transpose of a normalized Hadamard matrix is normalized Hadamard. -/
theorem transpose (hH : H.IsNormalizedRealHadamard) : Hᵀ.IsNormalizedRealHadamard :=
  ⟨hH.isHadamard.transpose, fun j ↦ hH.col_zero j, fun i ↦ hH.row_zero i⟩

/-- Every nonzero row of a normalized Hadamard matrix sums to zero. -/
theorem sum_row_of_ne_zero (hH : H.IsNormalizedRealHadamard) {i : n} (hi : i ≠ 0) :
    ∑ j : n, H i j = 0 := by
  have hmul := congrFun (congrFun hH.isHadamard.mul_transpose i) 0
  simpa [Matrix.mul_apply, hH.row_zero, hi] using hmul

/-- Every nonzero column of a normalized Hadamard matrix sums to zero. -/
theorem sum_col_of_ne_zero (hH : H.IsNormalizedRealHadamard) {j : n} (hj : j ≠ 0) :
    ∑ i : n, H i j = 0 :=
  hH.transpose.sum_row_of_ne_zero hj

end IsNormalizedRealHadamard

end NormalizedHadamard

/-! ### 3. Regular Hadamard Matrices -/

section RegularHadamard

/-- A real Hadamard matrix $H \in M_{n \times n}(\mathbb{R})$ is *regular* with constant line
sum $\sigma \in \mathbb{R}$ if every row sum and every column sum of $H$ equals $\sigma$. -/
@[expose] def IsRegularHadamard {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (σ : ℝ) : Prop :=
  H.IsHadamard ∧ (∀ i, ∑ j, H i j = σ) ∧ (∀ j, ∑ i, H i j = σ)

/-- Definitional unfolding of `Matrix.IsRegularHadamard`. -/
theorem isRegularHadamard_def {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (σ : ℝ) :
    H.IsRegularHadamard σ =
      (H.IsHadamard ∧ (∀ i, ∑ j, H i j = σ) ∧ (∀ j, ∑ i, H i j = σ)) :=
  rfl

/-- Logical characterization of `Matrix.IsRegularHadamard`. -/
@[simp, grind =]
theorem isRegularHadamard_iff {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} {σ : ℝ} :
    H.IsRegularHadamard σ ↔
      H.IsHadamard ∧ (∀ i, ∑ j, H i j = σ) ∧ (∀ j, ∑ i, H i j = σ) :=
  Iff.rfl

namespace IsRegularHadamard

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {H : Matrix n n ℝ} {σ : ℝ}

/-- Underlying `Matrix.IsHadamard` witness of a regular Hadamard matrix. -/
theorem isHadamard (hH : H.IsRegularHadamard σ) : H.IsHadamard :=
  hH.1

/-- Constant row-sum identity for a regular Hadamard matrix. -/
theorem row_sum (hH : H.IsRegularHadamard σ) (i : n) : ∑ j : n, H i j = σ :=
  hH.2.1 i

/-- Constant column-sum identity for a regular Hadamard matrix. -/
theorem col_sum (hH : H.IsRegularHadamard σ) (j : n) : ∑ i : n, H i j = σ :=
  hH.2.2 j

/-- Negating a regular Hadamard matrix negates its line sum $\sigma$. -/
theorem neg (hH : H.IsRegularHadamard σ) : (-H).IsRegularHadamard (-σ) :=
  ⟨hH.isHadamard.neg,
    fun i ↦ by simp [Finset.sum_neg_distrib, hH.row_sum i],
    fun j ↦ by simp [Finset.sum_neg_distrib, hH.col_sum j]⟩

/-- The transpose of a regular Hadamard matrix with line sum $\sigma$ is regular with line sum
$\sigma$. -/
theorem transpose (hH : H.IsRegularHadamard σ) : Hᵀ.IsRegularHadamard σ :=
  ⟨hH.isHadamard.transpose, fun i ↦ hH.col_sum i, fun j ↦ hH.row_sum j⟩

/-- Reindexing rows and columns of a regular Hadamard matrix preserves regularity and the line
sum $\sigma$. -/
theorem reindex (e₁ e₂ : n ≃ m) (hH : H.IsRegularHadamard σ) :
    (Matrix.reindex e₁ e₂ H).IsRegularHadamard σ := by
  refine ⟨hH.isHadamard.reindex e₁ e₂, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [Matrix.reindex_apply] using Equiv.sum_comp e₂.symm (fun k ↦ H (e₁.symm i) k) |>.trans
      (hH.row_sum (e₁.symm i))
  · simpa [Matrix.reindex_apply] using Equiv.sum_comp e₁.symm (fun k ↦ H k (e₂.symm j)) |>.trans
      (hH.col_sum (e₂.symm j))

/-- The Kronecker product of regular Hadamard matrices with line sums $\sigma_1$ and $\sigma_2$
is regular with line sum $\sigma_1 \sigma_2$. -/
theorem kronecker {H₁ : Matrix m m ℝ} {H₂ : Matrix n n ℝ} {σ₁ σ₂ : ℝ}
    (h₁ : H₁.IsRegularHadamard σ₁) (h₂ : H₂.IsRegularHadamard σ₂) :
    (H₁ ⊗ₖ H₂).IsRegularHadamard (σ₁ * σ₂) := by
  refine ⟨h₁.isHadamard.kronecker h₂.isHadamard, ?_, ?_⟩
  · intro ⟨i₁, i₂⟩
    rw [Fintype.sum_prod_type]
    simp_rw [Matrix.kronecker_apply, ← Finset.mul_sum, h₂.row_sum i₂, ← Finset.sum_mul,
      h₁.row_sum i₁]
  · intro ⟨j₁, j₂⟩
    rw [Fintype.sum_prod_type]
    simp_rw [Matrix.kronecker_apply, ← Finset.mul_sum, h₂.col_sum j₂, ← Finset.sum_mul,
      h₁.col_sum j₁]

/-- For a nonempty index type `n`, a regular Hadamard matrix with line sum $\sigma$ satisfies
$|n| = \sigma^2$. -/
theorem card_eq_sq [Nonempty n] (hH : H.IsRegularHadamard σ) :
    (Fintype.card n : ℝ) = σ ^ 2 := by
  have hreg : IsRegular (Fintype.card n : ℝ) :=
    isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hmul := hH.isHadamard.card_eq_mul_star_of_const_col_sum hreg hH.col_sum
  simpa [star_trivial, sq] using hmul

/-- The all-ones vector is an eigenvector of any regular Hadamard matrix with eigenvalue
$\sigma$. -/
theorem mulVec_const_one (hH : H.IsRegularHadamard σ) :
    H *ᵥ (fun _ : n ↦ (1 : ℝ)) = σ • (fun _ : n ↦ (1 : ℝ)) := by
  ext i
  simp [Matrix.mulVec, dotProduct, hH.row_sum i]

/-- If $H \in M_{n \times n}(\mathbb{R})$ is regular with line sum $\sigma$ and $|n| > 2$, then
$|n| = 4u^2$ for some positive natural number $u$ and $\sigma = 2u$ or $\sigma = -2u$. -/
theorem exists_sq_eq (hH : H.IsRegularHadamard σ) (hcard : 2 < Fintype.card n) :
    ∃ u : ℕ, 0 < u ∧ Fintype.card n = 4 * u ^ 2 ∧ (σ = 2 * (u : ℝ) ∨ σ = -2 * (u : ℝ)) := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty n := hne
  obtain ⟨i₀⟩ := hne
  have hsq : (Fintype.card n : ℝ) = σ ^ 2 := hH.card_eq_sq
  let k : ℤ := ∑ j : n, if H i₀ j = 1 then 1 else -1
  have hk_cast : (k : ℝ) = σ := by
    have hterm : ∀ j : n, ((if H i₀ j = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) = H i₀ j := by
      intro j
      rcases hH.isHadamard.apply_eq_one_or_neg_one_of_trivialStar i₀ j with h | h
      · simp [h]
      · simp [h, show (-1 : ℝ) ≠ 1 by norm_num]
    simpa [k, hterm] using hH.row_sum i₀
  have hcard_natAbs : Fintype.card n = k.natAbs ^ 2 := by
    have hk_sq : (Fintype.card n : ℤ) = k ^ 2 := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      rw [hsq, hk_cast]
    rw [← Int.natAbs_sq k] at hk_sq
    exact Int.ofNat.inj (by simpa using hk_sq)
  have h4 : 4 ∣ Fintype.card n :=
    PaperLib.Matrix.IsHadamard.four_dvd_card_of_real hH.isHadamard hcard
  have h2_sq : 2 ∣ k.natAbs ^ 2 := dvd_trans (by decide : 2 ∣ 4) (hcard_natAbs ▸ h4)
  have h2 : 2 ∣ k.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_sq
  obtain ⟨u, hu⟩ := h2
  have hcard_eq : Fintype.card n = 4 * u ^ 2 := by
    rw [hcard_natAbs, hu]
    ring
  have hu_pos : 0 < u := by
    by_contra hu0
    have h0 : u = 0 := Nat.eq_zero_of_not_pos hu0
    rw [h0] at hcard_eq
    omega
  have hσ_sq : σ ^ 2 = (2 * (u : ℝ)) ^ 2 := by
    rw [← hsq, hcard_eq]
    push_cast
    ring
  refine ⟨u, hu_pos, hcard_eq, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσ_sq with hpos | hneg
  · exact Or.inl hpos
  · exact Or.inr (by linarith)

end IsRegularHadamard

/-- A normalized Hadamard matrix of order greater than $1$ cannot be regular for any line sum
$\sigma \in \mathbb{R}$. -/
theorem IsNormalizedRealHadamard.not_isRegularHadamard {n : Type*} [Fintype n] [DecidableEq n]
    [Zero n] {H : Matrix n n ℝ} (hH : H.IsNormalizedRealHadamard) (hcard : 1 < Fintype.card n)
    (σ : ℝ) : ¬ H.IsRegularHadamard σ := by
  intro hreg
  have hex : ∃ i : n, i ≠ 0 := by
    by_contra! hall
    have hsub : Subsingleton n := ⟨fun a b ↦ by rw [hall a, hall b]⟩
    have hle : Fintype.card n ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨i, hi⟩ := hex
  have h0 : σ = (Fintype.card n : ℝ) := by
    simpa [hH.row_zero] using (hreg.row_sum 0).symm
  have hi0 : σ = 0 := (hreg.row_sum i).symm.trans (hH.sum_row_of_ne_zero hi)
  have hcard_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card n)
  linarith

end RegularHadamard

/-! ### 4. Bush-Type Hadamard Matrices -/

section BushTypeHadamard

/-- A real Hadamard matrix $H$ of order $4u^2$, indexed by
$\mathrm{Fin}\,(2u) \times \mathrm{Fin}\,(2u)$, is of *Bush type* if every diagonal $2u \times 2u$
block is all-ones and every off-diagonal $2u \times 2u$ block has all row and column sums equal
to zero. -/
@[expose] def IsBushTypeHadamard (u : ℕ)
    (H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ) : Prop :=
  H.IsHadamard ∧ (∀ i r s, H (i, r) (i, s) = 1) ∧
    (∀ i j, i ≠ j → (∀ r, ∑ s, H (i, r) (j, s) = 0) ∧ (∀ s, ∑ r, H (i, r) (j, s) = 0))

/-- Definitional unfolding of `Matrix.IsBushTypeHadamard`. -/
theorem isBushTypeHadamard_def (u : ℕ)
    (H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ) :
    H.IsBushTypeHadamard u =
      (H.IsHadamard ∧ (∀ i r s, H (i, r) (i, s) = 1) ∧
        (∀ i j, i ≠ j → (∀ r, ∑ s, H (i, r) (j, s) = 0) ∧ (∀ s, ∑ r, H (i, r) (j, s) = 0))) :=
  rfl

/-- Logical characterization of `Matrix.IsBushTypeHadamard`. -/
@[simp, grind =]
theorem isBushTypeHadamard_iff {u : ℕ}
    {H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ} :
    H.IsBushTypeHadamard u ↔
      H.IsHadamard ∧ (∀ i r s, H (i, r) (i, s) = 1) ∧
        (∀ i j, i ≠ j → (∀ r, ∑ s, H (i, r) (j, s) = 0) ∧ (∀ s, ∑ r, H (i, r) (j, s) = 0)) :=
  Iff.rfl

namespace IsBushTypeHadamard

variable {u : ℕ} {H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ}

/-- Underlying `Matrix.IsHadamard` witness of a Bush-type Hadamard matrix. -/
theorem isHadamard (hH : H.IsBushTypeHadamard u) : H.IsHadamard :=
  hH.1

/-- Every entry in a diagonal $2u \times 2u$ block of a Bush-type Hadamard matrix equals $1$. -/
theorem diag_block (hH : H.IsBushTypeHadamard u) (i r s : Fin (2 * u)) :
    H (i, r) (i, s) = 1 :=
  hH.2.1 i r s

/-- Every row of an off-diagonal $2u \times 2u$ block of a Bush-type Hadamard matrix sums to
zero. -/
theorem offDiag_row_sum (hH : H.IsBushTypeHadamard u) {i j : Fin (2 * u)} (hij : i ≠ j)
    (r : Fin (2 * u)) : ∑ s : Fin (2 * u), H (i, r) (j, s) = 0 :=
  (hH.2.2 i j hij).1 r

/-- Every column of an off-diagonal $2u \times 2u$ block of a Bush-type Hadamard matrix sums to
zero. -/
theorem offDiag_col_sum (hH : H.IsBushTypeHadamard u) {i j : Fin (2 * u)} (hij : i ≠ j)
    (s : Fin (2 * u)) : ∑ r : Fin (2 * u), H (i, r) (j, s) = 0 :=
  (hH.2.2 i j hij).2 s

/-- The transpose of a Bush-type Hadamard matrix is Bush-type. -/
theorem transpose (hH : H.IsBushTypeHadamard u) : Hᵀ.IsBushTypeHadamard u :=
  ⟨hH.isHadamard.transpose,
    fun i r s ↦ hH.diag_block i s r,
    fun _ _ hij ↦ ⟨fun r ↦ hH.offDiag_col_sum hij.symm r,
      fun s ↦ hH.offDiag_row_sum hij.symm s⟩⟩

/-- Every Bush-type Hadamard matrix of order $4u^2$ is regular with line sum $2u$. -/
theorem isRegularHadamard (hH : H.IsBushTypeHadamard u) :
    H.IsRegularHadamard (2 * (u : ℝ)) := by
  refine ⟨hH.isHadamard, ?_, ?_⟩
  · intro ⟨i, r⟩
    rw [Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∑ s : Fin (2 * u), H (i, r) (i, s) = 2 * (u : ℝ) := by
      simp [hH.diag_block]
    have hoff : ∑ j ∈ Finset.univ.erase i, ∑ s : Fin (2 * u), H (i, r) (j, s) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact hH.offDiag_row_sum (Finset.ne_of_mem_erase hj).symm r
    rw [hdiag, hoff, add_zero]
  · intro ⟨j, s⟩
    rw [Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiag : ∑ r : Fin (2 * u), H (j, r) (j, s) = 2 * (u : ℝ) := by
      simp [hH.diag_block]
    have hoff : ∑ i ∈ Finset.univ.erase j, ∑ r : Fin (2 * u), H (i, r) (j, s) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact hH.offDiag_col_sum (Finset.ne_of_mem_erase hi) s
    rw [hdiag, hoff, add_zero]

/-- Every block-constant vector $(i, r) \mapsto \varepsilon(i)$ is an eigenvector of a Bush-type
Hadamard matrix with eigenvalue $2u$. -/
theorem mulVec_blockConst (hH : H.IsBushTypeHadamard u) (ε : Fin (2 * u) → ℝ) :
    H *ᵥ (fun p ↦ ε p.1) = (2 * (u : ℝ)) • (fun p ↦ ε p.1) := by
  ext ⟨i, r⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · have hdiag : ∑ s : Fin (2 * u), H (i, r) (i, s) = 2 * (u : ℝ) := by
      simp [hH.diag_block]
    simp [hdiag]
  · intro j _ hji
    rw [hH.offDiag_row_sum hji.symm r, zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

end IsBushTypeHadamard

end BushTypeHadamard

/-! ### 5. Sylvester Hadamard Matrices on `Fin h → ZMod 2` -/

section SylvesterZMod2

/-- The Sylvester Hadamard matrix $S_{2^h}$ indexed by $\mathrm{Fin}\,h \to \mathrm{ZMod}\,2$,
whose $(x, y)$-entry is $1$ if $x \cdot y = 0$ and $-1$ otherwise. -/
@[expose] def sylvesterZMod2 (h : ℕ) : Matrix (Fin h → ZMod 2) (Fin h → ZMod 2) ℝ :=
  Matrix.of fun x y ↦ if x ⬝ᵥ y = 0 then 1 else -1

/-- Definitional unfolding of `Matrix.sylvesterZMod2`. -/
theorem sylvesterZMod2_def (h : ℕ) :
    sylvesterZMod2 h = Matrix.of fun x y ↦ if x ⬝ᵥ y = 0 then 1 else -1 :=
  rfl

/-- Entrywise evaluation of `Matrix.sylvesterZMod2`. -/
@[simp, grind =]
theorem sylvesterZMod2_apply (h : ℕ) (x y : Fin h → ZMod 2) :
    sylvesterZMod2 h x y = if x ⬝ᵥ y = 0 then 1 else -1 :=
  rfl

/-- Every `Matrix.sylvesterZMod2 h` is symmetric. -/
theorem isSymm_sylvesterZMod2 (h : ℕ) : (sylvesterZMod2 h).IsSymm := by
  ext x y
  simp [dotProduct_comm]

/-- Canonical binary enumeration equivalence $(\mathrm{Fin}\,h \to \mathrm{ZMod}\,2) \simeq
\mathrm{Fin}(2^h)$, recursively matching the Kronecker block structure of
`Matrix.sylvesterMatrix h`. -/
@[expose] def zmodTwoFunEquivFin : (h : ℕ) → (Fin h → ZMod 2) ≃ Fin (2 ^ h)
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ i ↦ i.elim0
      left_inv := fun _ ↦ funext fun i ↦ i.elim0
      right_inv := fun ⟨v, hv⟩ ↦ by ext; exact (Nat.lt_one_iff.mp hv).symm }
  | h + 1 =>
    { toFun := fun x ↦
        finCongr (@Nat.pow_succ 2 h).symm
          ((@finProdFinEquiv (2 ^ h) 2)
            (zmodTwoFunEquivFin h (fun i ↦ x i.castSucc),
              ⟨(x (Fin.last h)).val, ZMod.val_lt _⟩))
      invFun := fun k ↦
        Fin.snoc
          ((zmodTwoFunEquivFin h).symm
            ((@finProdFinEquiv (2 ^ h) 2).symm (finCongr (@Nat.pow_succ 2 h) k)).1)
          ((((@finProdFinEquiv (2 ^ h) 2).symm (finCongr (@Nat.pow_succ 2 h) k)).2 : ℕ) : ZMod 2)
      left_inv := fun x ↦ by
        dsimp only
        have hcast :
            finCongr (@Nat.pow_succ 2 h)
                (finCongr (@Nat.pow_succ 2 h).symm
                  ((@finProdFinEquiv (2 ^ h) 2)
                    (zmodTwoFunEquivFin h (fun i ↦ x i.castSucc),
                      ⟨(x (Fin.last h)).val, ZMod.val_lt (x (Fin.last h))⟩))) =
              (@finProdFinEquiv (2 ^ h) 2)
                (zmodTwoFunEquivFin h (fun i ↦ x i.castSucc),
                  ⟨(x (Fin.last h)).val, ZMod.val_lt (x (Fin.last h))⟩) := by
          ext
          rfl
        rw [hcast, Equiv.symm_apply_apply]
        simp only [Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
        ext i
        refine Fin.lastCases ?_ ?_ i
        · exact Fin.snoc_last _ _
        · intro j
          exact Fin.snoc_castSucc _ _ j
      right_inv := fun k ↦ by
        dsimp only
        let q := (@finProdFinEquiv (2 ^ h) 2).symm (finCongr (@Nat.pow_succ 2 h) k)
        have h1 : (fun i : Fin h ↦ @Fin.snoc h (fun _ ↦ ZMod 2) ((zmodTwoFunEquivFin h).symm q.1)
            ((q.2 : ℕ) : ZMod 2) i.castSucc) = (zmodTwoFunEquivFin h).symm q.1 := by
          ext i
          simp
        have h2 : @Fin.snoc h (fun _ ↦ ZMod 2) ((zmodTwoFunEquivFin h).symm q.1)
            ((q.2 : ℕ) : ZMod 2) (Fin.last h) = ((q.2 : ℕ) : ZMod 2) := by
          simp
        have hval :
            (⟨((q.2 : ℕ) : ZMod 2).val, ZMod.val_lt ((q.2 : ℕ) : ZMod 2)⟩ : Fin 2) = q.2 := by
          apply Fin.ext
          simp [ZMod.val_natCast, Nat.mod_eq_of_lt q.2.isLt]
        change finCongr (@Nat.pow_succ 2 h).symm
          ((@finProdFinEquiv (2 ^ h) 2)
            (zmodTwoFunEquivFin h
                (fun i ↦ @Fin.snoc h (fun _ ↦ ZMod 2) ((zmodTwoFunEquivFin h).symm q.1)
                  ((q.2 : ℕ) : ZMod 2) i.castSucc),
              ⟨(@Fin.snoc h (fun _ ↦ ZMod 2) ((zmodTwoFunEquivFin h).symm q.1)
                  ((q.2 : ℕ) : ZMod 2) (Fin.last h)).val,
                ZMod.val_lt _⟩)) = k
        rw [h1, h2, Equiv.apply_symm_apply, hval]
        have hq : (@finProdFinEquiv (2 ^ h) 2) q = finCongr (@Nat.pow_succ 2 h) k :=
          (@finProdFinEquiv (2 ^ h) 2).apply_symm_apply _
        rw [hq]
        ext
        rfl }

/-- Evaluation of `Matrix.zmodTwoFunEquivFin 0`. -/
theorem zmodTwoFunEquivFin_zero_apply (x : Fin 0 → ZMod 2) :
    zmodTwoFunEquivFin 0 x = 0 :=
  rfl

/-- Inverse evaluation of `Matrix.zmodTwoFunEquivFin 0`. -/
theorem zmodTwoFunEquivFin_zero_symm_apply (k : Fin (2 ^ 0)) (i : Fin 0) :
    (zmodTwoFunEquivFin 0).symm k i = i.elim0 :=
  rfl

/-- Recursive forward evaluation of `Matrix.zmodTwoFunEquivFin` at dimension $h + 1$. -/
theorem zmodTwoFunEquivFin_succ_apply (h : ℕ) (x : Fin (h + 1) → ZMod 2) :
    zmodTwoFunEquivFin (h + 1) x =
      finCongr (@Nat.pow_succ 2 h).symm
        ((@finProdFinEquiv (2 ^ h) 2)
          (zmodTwoFunEquivFin h (fun i ↦ x i.castSucc),
            ⟨(x (Fin.last h)).val, ZMod.val_lt _⟩)) :=
  rfl

/-- Recursive inverse evaluation of `Matrix.zmodTwoFunEquivFin` at dimension $h + 1$. -/
theorem zmodTwoFunEquivFin_succ_symm_apply (h : ℕ) (k : Fin (2 ^ (h + 1))) :
    (zmodTwoFunEquivFin (h + 1)).symm k =
      Fin.snoc
        ((zmodTwoFunEquivFin h).symm
          ((@finProdFinEquiv (2 ^ h) 2).symm (finCongr (@Nat.pow_succ 2 h) k)).1)
        ((((@finProdFinEquiv (2 ^ h) 2).symm (finCongr (@Nat.pow_succ 2 h) k)).2 : ℕ) : ZMod 2) :=
  rfl

/-- Reindexing `Matrix.sylvesterZMod2 h` along `Matrix.zmodTwoFunEquivFin h` recovers
`Matrix.sylvesterMatrix h`. -/
theorem sylvesterZMod2_reindex_eq_sylvesterMatrix (h : ℕ) :
    Matrix.reindex (zmodTwoFunEquivFin h) (zmodTwoFunEquivFin h) (sylvesterZMod2 h) =
      Matrix.sylvesterMatrix h := by
  induction h with
  | zero =>
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.sylvesterMatrix_zero_apply]
  | succ h ih =>
    ext i j
    obtain ⟨x, rfl⟩ := (zmodTwoFunEquivFin (h + 1)).surjective i
    obtain ⟨y, rfl⟩ := (zmodTwoFunEquivFin (h + 1)).surjective j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, sylvesterZMod2_apply, Matrix.sylvesterMatrix_succ_apply,
      zmodTwoFunEquivFin_succ_apply, zmodTwoFunEquivFin_succ_apply]
    have hcast_eq : ∀ p : Fin (2 ^ h) × Fin 2,
        (finCongr (@Nat.pow_succ 2 h).symm ((@finProdFinEquiv (2 ^ h) 2) p) :
          Fin (2 ^ h * 2)) = (@finProdFinEquiv (2 ^ h) 2) p := fun p ↦ by
      ext
      rfl
    rw [hcast_eq, hcast_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    dsimp only
    have hih :
        Matrix.sylvesterMatrix h (zmodTwoFunEquivFin h (fun a ↦ x a.castSucc))
            (zmodTwoFunEquivFin h (fun a ↦ y a.castSucc)) =
          sylvesterZMod2 h (fun a ↦ x a.castSucc) (fun a ↦ y a.castSucc) := by
      have hsub := congrFun (congrFun ih (zmodTwoFunEquivFin h (fun a ↦ x a.castSucc)))
        (zmodTwoFunEquivFin h (fun a ↦ y a.castSucc))
      simpa [Matrix.reindex_apply] using hsub.symm
    rw [hih, sylvesterZMod2_apply]
    have hdot :
        x ⬝ᵥ y =
          (fun a : Fin h ↦ x a.castSucc) ⬝ᵥ (fun a : Fin h ↦ y a.castSucc) +
            x (Fin.last h) * y (Fin.last h) :=
      Fin.sum_univ_castSucc (fun a ↦ x a * y a)
    rw [hdot]
    generalize (fun a : Fin h ↦ x a.castSucc) ⬝ᵥ (fun a : Fin h ↦ y a.castSucc) = d
    generalize x (Fin.last h) = a
    generalize y (Fin.last h) = b
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz d with rfl | rfl <;> rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;>
      simp [ZMod.val_zero, ZMod.val_one, show (1 + 1 : ZMod 2) = 0 by decide]

/-- Every `Matrix.sylvesterZMod2 h` is a real Hadamard matrix. -/
theorem isHadamard_sylvesterZMod2 (h : ℕ) : (sylvesterZMod2 h).IsHadamard := by
  have hsub :
      (Matrix.sylvesterMatrix h).submatrix (zmodTwoFunEquivFin h) (zmodTwoFunEquivFin h) =
        sylvesterZMod2 h := by
    rw [← sylvesterZMod2_reindex_eq_sylvesterMatrix h]
    ext x y
    simp
  rw [← hsub, Matrix.isHadamard_submatrix_equiv_iff]
  exact Matrix.isHadamard_sylvesterMatrix h

/-- Every `Matrix.sylvesterZMod2 h` is a normalized real Hadamard matrix. -/
theorem isNormalizedRealHadamard_sylvesterZMod2 (h : ℕ) :
    (sylvesterZMod2 h).IsNormalizedRealHadamard :=
  ⟨isHadamard_sylvesterZMod2 h, fun y ↦ by simp, fun x ↦ by simp⟩

/-- Multiplying `Matrix.sylvesterZMod2 h` by the $\pm 1$ sign vector of a Boolean function
$f : (\mathrm{Fin}\,h \to \mathrm{Bool}) \to \mathrm{Bool}$ (transported along
`BooleanFunction.boolVecEquivZMod2 h`) computes the unnormalized Walsh–Hadamard transform
$2^{h/2}\,\mathcal{W}_f$. -/
theorem sylvesterZMod2_mulVec_boolSign (h : ℕ) (f : (Fin h → Bool) → Bool) :
    sylvesterZMod2 h *ᵥ
        (fun u ↦ CommunicationComplexity.boolSign
          (f ((BooleanFunction.boolVecEquivZMod2 h).symm u))) =
      fun y ↦ (2 : ℝ) ^ ((h : ℝ) / 2) *
        BooleanFunction.walshHadamardTransform f
          ((BooleanFunction.boolVecEquivZMod2 h).symm y) := by
  have hxor : ∀ a b : ZMod 2, bne (a == 1) (b == 1) = ((a + b) == 1) := by decide
  have hprod : ∀ (s : Finset (Fin h)) (g : Fin h → ZMod 2),
      (∏ i ∈ s, CommunicationComplexity.boolSign (g i == 1)) =
        CommunicationComplexity.boolSign ((∑ i ∈ s, g i) == 1) := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, show ((0 : ZMod 2) == 1) = false by decide,
        CommunicationComplexity.boolSign_false]
    | @insert j t hjt ih =>
      rw [Finset.prod_insert hjt, Finset.sum_insert hjt, ih,
        ← CommunicationComplexity.boolSign_bne, hxor]
  have hsign : ∀ z : ZMod 2,
      (if z = 0 then (1 : ℝ) else -1) = CommunicationComplexity.boolSign (z == 1) := by
    intro z
    rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) z with rfl | rfl
    · simp [show ((0 : ZMod 2) == 1) = false by decide]
    · simp
  ext y
  rw [Matrix.mulVec, dotProduct, ← (BooleanFunction.boolVecEquivZMod2 h).sum_comp]
  set ω : Fin h → Bool := (BooleanFunction.boolVecEquivZMod2 h).symm y
  have hy : y = BooleanFunction.boolVecEquivZMod2 h ω :=
    ((BooleanFunction.boolVecEquivZMod2 h).apply_symm_apply y).symm
  have hsum :
      (∑ x : Fin h → Bool,
          sylvesterZMod2 h y (BooleanFunction.boolVecEquivZMod2 h x) *
            CommunicationComplexity.boolSign
              (f ((BooleanFunction.boolVecEquivZMod2 h).symm
                (BooleanFunction.boolVecEquivZMod2 h x)))) =
        ∑ x : Fin h → Bool,
          CommunicationComplexity.boolSign (f x) *
            CommunicationComplexity.walshChar (BooleanFunction.boolSupport x) ω := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Equiv.symm_apply_apply, sylvesterZMod2_apply, hsign, hy,
      BooleanFunction.walshChar_boolSupport_eq_prod, dotProduct, ← hprod, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    rw [BooleanFunction.boolVecEquivZMod2_apply, BooleanFunction.boolVecEquivZMod2_apply]
    cases x i <;> cases ω i <;> rfl
  rw [hsum, BooleanFunction.walshHadamardTransform_def, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show (h : ℝ) / 2 + -(h : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

/-- Pointwise evaluation of `Matrix.sylvesterZMod2_mulVec_boolSign` at
`BooleanFunction.boolVecEquivZMod2 h ω`. -/
theorem sylvesterZMod2_mulVec_boolSign_apply (h : ℕ) (f : (Fin h → Bool) → Bool)
    (ω : Fin h → Bool) :
    (sylvesterZMod2 h *ᵥ
        (fun u ↦ CommunicationComplexity.boolSign
          (f ((BooleanFunction.boolVecEquivZMod2 h).symm u))))
        (BooleanFunction.boolVecEquivZMod2 h ω) =
      (2 : ℝ) ^ ((h : ℝ) / 2) * BooleanFunction.walshHadamardTransform f ω := by
  simpa using congrFun (sylvesterZMod2_mulVec_boolSign h f) (BooleanFunction.boolVecEquivZMod2 h ω)

end SylvesterZMod2

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

/-- The $4 \times 4$ regular symmetric Hadamard matrix $H_4$ with $-1$ on the diagonal and $1$
off the diagonal, having constant row and column sums equal to $2$. -/
@[expose] def hadamardFourRegular : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else 1

/-- Definitional unfolding of `Matrix.hadamardFourRegular`. -/
theorem hadamardFourRegular_def :
    hadamardFourRegular = Matrix.of fun i j ↦ if i = j then -1 else 1 :=
  rfl

/-- Entrywise evaluation of `Matrix.hadamardFourRegular`. -/
@[simp, grind =]
theorem hadamardFourRegular_apply (i j : Fin 4) :
    hadamardFourRegular i j = if i = j then -1 else 1 :=
  rfl

/-- `Matrix.hadamardFourRegular` is symmetric. -/
theorem isSymm_hadamardFourRegular : hadamardFourRegular.IsSymm := by
  ext i j
  simp [eq_comm]

/-- `Matrix.hadamardFourRegular` is a real Hadamard matrix. -/
theorem isHadamard_hadamardFourRegular : hadamardFourRegular.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- `Matrix.hadamardFourRegular` is a regular Hadamard matrix with line sum $2$. -/
theorem isRegularHadamard_hadamardFourRegular : hadamardFourRegular.IsRegularHadamard 2 := by
  refine ⟨isHadamard_hadamardFourRegular, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> norm_num [Fin.sum_univ_four]
  · fin_cases j <;> norm_num [Fin.sum_univ_four]

/-- Reindexing `Matrix.hadamardFourRegular` along `finProdFinEquiv` (with a block swap on the
columns) produces a Bush-type Hadamard matrix of order $4$ ($u = 1$). -/
theorem isBushTypeHadamard_hadamardFourRegular :
    (Matrix.reindex
        ((@finProdFinEquiv (2 * 1) (2 * 1)).symm : Fin 4 ≃ Fin (2 * 1) × Fin (2 * 1))
        ((@finProdFinEquiv (2 * 1) (2 * 1)).symm.trans
          (Equiv.prodCongr (Equiv.swap (0 : Fin (2 * 1)) 1) (Equiv.refl (Fin (2 * 1)))))
        hadamardFourRegular).IsBushTypeHadamard 1 := by
  refine ⟨isHadamard_hadamardFourRegular.reindex _ _, fun i r s ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases r <;> fin_cases s <;> norm_num
  · refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_two] at hij ⊢
    · fin_cases i <;> fin_cases j <;> fin_cases s <;>
        simp [Fin.sum_univ_two] at hij ⊢

/-- The $16 \times 16$ regular symmetric Hadamard matrix $H_{16}$ obtained by reindexing the
Kronecker square `hadamardFourRegular ⊗ₖ hadamardFourRegular` along `finProdFinEquiv`, having
constant row and column sums equal to $4$. -/
@[expose] def hadamardSixteenRegular : Matrix (Fin 16) (Fin 16) ℝ :=
  (hadamardFourRegular ⊗ₖ hadamardFourRegular).reindex
    (@finProdFinEquiv 4 4) (@finProdFinEquiv 4 4)

/-- Definitional unfolding of `Matrix.hadamardSixteenRegular`. -/
theorem hadamardSixteenRegular_def :
    hadamardSixteenRegular =
      (hadamardFourRegular ⊗ₖ hadamardFourRegular).reindex
        (@finProdFinEquiv 4 4) (@finProdFinEquiv 4 4) :=
  rfl

/-- Entrywise evaluation of `Matrix.hadamardSixteenRegular`. -/
theorem hadamardSixteenRegular_apply (i j : Fin 16) :
    hadamardSixteenRegular i j =
      hadamardFourRegular ((@finProdFinEquiv 4 4).symm i).1
          ((@finProdFinEquiv 4 4).symm j).1 *
        hadamardFourRegular ((@finProdFinEquiv 4 4).symm i).2
          ((@finProdFinEquiv 4 4).symm j).2 :=
  rfl

/-- `Matrix.hadamardSixteenRegular` is symmetric. -/
theorem isSymm_hadamardSixteenRegular : hadamardSixteenRegular.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hadamardSixteenRegular_apply, hadamardSixteenRegular_apply]
  simp [eq_comm, mul_comm]

/-- `Matrix.hadamardSixteenRegular` is a regular Hadamard matrix with line sum $4$. -/
theorem isRegularHadamard_hadamardSixteenRegular :
    hadamardSixteenRegular.IsRegularHadamard 4 := by
  have hkr := isRegularHadamard_hadamardFourRegular.kronecker isRegularHadamard_hadamardFourRegular
  have hre := hkr.reindex (@finProdFinEquiv 4 4) (@finProdFinEquiv 4 4)
  simpa [hadamardSixteenRegular_def, show (2 : ℝ) * 2 = 4 by norm_num] using hre

/-- The $4 \times 4$ Sylvester Hadamard matrix `Matrix.sylvesterMatrix 2` is not regular for any
line sum $\sigma \in \mathbb{R}$. -/
theorem not_isRegularHadamard_sylvesterMatrix_two (σ : ℝ) :
    ¬ (Matrix.sylvesterMatrix 2).IsRegularHadamard σ := by
  intro hreg
  have hre : (sylvesterZMod2 2).IsRegularHadamard σ := by
    have h0 := hreg.reindex (zmodTwoFunEquivFin 2).symm (zmodTwoFunEquivFin 2).symm
    rw [← sylvesterZMod2_reindex_eq_sylvesterMatrix 2] at h0
    simpa [Matrix.reindex_apply] using h0
  exact (isNormalizedRealHadamard_sylvesterZMod2 2).not_isRegularHadamard
    (by simp) σ hre

end Witnesses

end Matrix
