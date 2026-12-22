module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.NumericalAnalysis.LinearAlgebra.SemiseparableExt
import Mathlib.Tactic

/-!
# Semiseparable and Diagonal-Plus-Semiseparable Matrices

This module develops the algebraic and low-rank block structure of triangular diagonal-offset
truncations, `(p, q)`-semiseparable matrices, and diagonal-plus-`(p, q)`-semiseparable matrices
over commutative semirings and rings satisfying the strong rank condition, following Bebendorf
(*Hierarchical Matrices*, Definition 1.10) and Vandebril, Van Barel, and Mastronardi
(*Matrix Computations and Semiseparable Matrices*, Vol. 1).

The diagonal-plus-`(p, q)`-semiseparable predicate `Matrix.IsDiagPlusSemiseparable` factors
directly onto the canonical `Matrix.IsStrictlyUpperSemiseparable` and
`Matrix.IsStrictlyLowerSemiseparable` (and `Matrix.IsOffDiagSemiseparable` when `p = q`)
predicates from `PaperLib.NumericalAnalysis.LinearAlgebra.SemiseparableExt`.

## Main declarations

- `Matrix.upperTriPart`: upper triangular truncation keeping entries on and above the `k`-th
  superdiagonal (`k ≤ j - i`).
- `Matrix.lowerTriPart`: lower triangular truncation keeping entries on and below the `k`-th
  subdiagonal (`k ≤ i - j`).
- `Matrix.IsSemiseparable`: predicate that `A = (U * Vᵀ).upperTriPart 0 + (W * Zᵀ).lowerTriPart 1`
  for generators `U, V` of width `p` and `W, Z` of width `q`.
- `Matrix.IsDiagPlusSemiseparable`: predicate that `A` is strictly upper semiseparable of rank `p`
  and strictly lower semiseparable of rank `q`, equivalently
  `A = Matrix.diagonal d + (U * Vᵀ).upperTriPart 1 + (W * Zᵀ).lowerTriPart 1` for a diagonal `d`
  and generators `U, V` of width `p` and `W, Z` of width `q`.
- `Matrix.isDiagPlusSemiseparable_iff_strictlyUpper_and_strictlyLower`,
  `Matrix.isDiagPlusSemiseparable_self_iff_isOffDiagSemiseparable`: bridges to
  `SemiseparableExt`.
- `Matrix.IsSemiseparable.isDiagPlusSemiseparable`, `Matrix.IsDiagPlusSemiseparable.transpose`,
  `Matrix.IsSemiseparable.add`, `Matrix.IsDiagPlusSemiseparable.add`: structural inclusions,
  transpose duality, monotonicity, and additive rank subadditivity.
- `Matrix.IsSemiseparable.rank_submatrix_upper_le`,
  `Matrix.IsDiagPlusSemiseparable.rank_submatrix_strictUpper_le`,
  `Matrix.IsDiagPlusSemiseparable.rank_submatrix_strictLower_le`: off-diagonal rectangular block
  rank bounds.

## References

* Tan M. Nguyen, Vai Suliafu, Stanley J. Osher, Long Chen, Bao Wang, *FMMformer: Efficient and
  Flexible Transformer via Decomposed Near-field and Far-field Attention*, arXiv:2108.02347
  (2021) (source licensed under CC0 1.0).
-/

public section

namespace Matrix

section TriPart

/-- Upper triangular truncation of a square matrix `A` keeping entries `(i, j)` on and above the
`k`-th superdiagonal (`k ≤ j - i`) and zeroing entries strictly below it. -/
def upperTriPart {n : ℕ} {R : Type*} [Zero R] (k : ℤ)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ if k ≤ (j.val : ℤ) - (i.val : ℤ) then A i j else 0

theorem upperTriPart_def {n : ℕ} {R : Type*} [Zero R] (k : ℤ)
    (A : Matrix (Fin n) (Fin n) R) :
    A.upperTriPart k =
      Matrix.of fun (i j : Fin n) ↦ if k ≤ (j.val : ℤ) - (i.val : ℤ) then A i j else 0 := by
  rfl

@[simp]
theorem upperTriPart_apply {n : ℕ} {R : Type*} [Zero R] (k : ℤ)
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    A.upperTriPart k i j = if k ≤ (j.val : ℤ) - (i.val : ℤ) then A i j else 0 := by
  rfl

theorem upperTriPart_apply_of_le {n : ℕ} {R : Type*} [Zero R] {k : ℤ}
    (A : Matrix (Fin n) (Fin n) R) {i j : Fin n} (h : k ≤ (j.val : ℤ) - (i.val : ℤ)) :
    A.upperTriPart k i j = A i j := by
  rw [upperTriPart_apply]
  split_ifs
  rfl

theorem upperTriPart_apply_of_lt {n : ℕ} {R : Type*} [Zero R] {k : ℤ}
    (A : Matrix (Fin n) (Fin n) R) {i j : Fin n} (h : (j.val : ℤ) - (i.val : ℤ) < k) :
    A.upperTriPart k i j = 0 := by
  rw [upperTriPart_apply]
  split_ifs
  · omega
  · rfl

@[simp]
theorem upperTriPart_zero {n : ℕ} {R : Type*} [Zero R] (k : ℤ) :
    (0 : Matrix (Fin n) (Fin n) R).upperTriPart k = 0 := by
  ext i j
  simp

theorem upperTriPart_add {n : ℕ} {R : Type*} [AddZeroClass R] (k : ℤ)
    (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).upperTriPart k = A.upperTriPart k + B.upperTriPart k := by
  ext i j
  simp only [upperTriPart_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem upperTriPart_smul {n : ℕ} {S R : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) (k : ℤ) (A : Matrix (Fin n) (Fin n) R) :
    (c • A).upperTriPart k = c • A.upperTriPart k := by
  ext i j
  simp only [upperTriPart_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- Lower triangular truncation of a square matrix `A` keeping entries `(i, j)` on and below the
`k`-th subdiagonal (`k ≤ i - j`) and zeroing entries strictly above it. -/
def lowerTriPart {n : ℕ} {R : Type*} [Zero R] (k : ℤ)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ if k ≤ (i.val : ℤ) - (j.val : ℤ) then A i j else 0

theorem lowerTriPart_def {n : ℕ} {R : Type*} [Zero R] (k : ℤ)
    (A : Matrix (Fin n) (Fin n) R) :
    A.lowerTriPart k =
      Matrix.of fun (i j : Fin n) ↦ if k ≤ (i.val : ℤ) - (j.val : ℤ) then A i j else 0 := by
  rfl

@[simp]
theorem lowerTriPart_apply {n : ℕ} {R : Type*} [Zero R] (k : ℤ)
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    A.lowerTriPart k i j = if k ≤ (i.val : ℤ) - (j.val : ℤ) then A i j else 0 := by
  rfl

theorem lowerTriPart_apply_of_le {n : ℕ} {R : Type*} [Zero R] {k : ℤ}
    (A : Matrix (Fin n) (Fin n) R) {i j : Fin n} (h : k ≤ (i.val : ℤ) - (j.val : ℤ)) :
    A.lowerTriPart k i j = A i j := by
  rw [lowerTriPart_apply]
  split_ifs
  rfl

theorem lowerTriPart_apply_of_lt {n : ℕ} {R : Type*} [Zero R] {k : ℤ}
    (A : Matrix (Fin n) (Fin n) R) {i j : Fin n} (h : (i.val : ℤ) - (j.val : ℤ) < k) :
    A.lowerTriPart k i j = 0 := by
  rw [lowerTriPart_apply]
  split_ifs
  · omega
  · rfl

@[simp]
theorem lowerTriPart_zero {n : ℕ} {R : Type*} [Zero R] (k : ℤ) :
    (0 : Matrix (Fin n) (Fin n) R).lowerTriPart k = 0 := by
  ext i j
  simp

theorem lowerTriPart_add {n : ℕ} {R : Type*} [AddZeroClass R] (k : ℤ)
    (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).lowerTriPart k = A.lowerTriPart k + B.lowerTriPart k := by
  ext i j
  simp only [lowerTriPart_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem lowerTriPart_smul {n : ℕ} {S R : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) (k : ℤ) (A : Matrix (Fin n) (Fin n) R) :
    (c • A).lowerTriPart k = c • A.lowerTriPart k := by
  ext i j
  simp only [lowerTriPart_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- Transposing the `k`-th upper triangular truncation yields the `k`-th lower triangular
truncation of the transpose. -/
theorem transpose_upperTriPart {n : ℕ} {R : Type*} [Zero R] (k : ℤ)
    (A : Matrix (Fin n) (Fin n) R) :
    (A.upperTriPart k)ᵀ = Aᵀ.lowerTriPart k := by
  ext i j
  simp

/-- Transposing the `k`-th lower triangular truncation yields the `k`-th upper triangular
truncation of the transpose. -/
theorem transpose_lowerTriPart {n : ℕ} {R : Type*} [Zero R] (k : ℤ)
    (A : Matrix (Fin n) (Fin n) R) :
    (A.lowerTriPart k)ᵀ = Aᵀ.upperTriPart k := by
  ext i j
  simp

/-- Every square matrix decomposes disjointly into its weak upper triangular part (`k = 0`) and
its strict lower triangular part (`k = 1`). -/
theorem upperTriPart_zero_add_lowerTriPart_one {n : ℕ} {R : Type*} [AddZeroClass R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.upperTriPart 0 + A.lowerTriPart 1 = A := by
  ext i j
  simp only [Matrix.add_apply, upperTriPart_apply, lowerTriPart_apply]
  split_ifs <;> first | omega | simp only [add_zero, zero_add]

/-- The weak upper triangular part (`k = 0`) splits into the main diagonal plus the strict upper
triangular part (`k = 1`). -/
theorem upperTriPart_zero_eq_diagonal_diag_add_upperTriPart_one {n : ℕ} {R : Type*}
    [AddZeroClass R] (A : Matrix (Fin n) (Fin n) R) :
    A.upperTriPart 0 = Matrix.diagonal A.diag + A.upperTriPart 1 := by
  ext i j
  by_cases heq : i = j
  · subst heq
    simp
  · have hne : (j.val : ℤ) ≠ (i.val : ℤ) := by
      intro h
      exact heq (Fin.ext (Int.ofNat.inj h.symm))
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ heq, zero_add, upperTriPart_apply]
    split_ifs <;> first | rfl | omega

/-- Every square matrix decomposes disjointly into its main diagonal, its strict upper triangular
part (`k = 1`), and its strict lower triangular part (`k = 1`). -/
theorem diagonal_diag_add_upperTriPart_one_add_lowerTriPart_one {n : ℕ} {R : Type*}
    [AddMonoid R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix.diagonal A.diag + A.upperTriPart 1 + A.lowerTriPart 1 = A := by
  rw [← upperTriPart_zero_eq_diagonal_diag_add_upperTriPart_one,
    upperTriPart_zero_add_lowerTriPart_one]

end TriPart

section Semiseparable

/-- Pad an `n × p₁` generator matrix with trailing zero columns to width `p₂` when `p₁ ≤ p₂`. -/
private def padCols {n p₁ p₂ : ℕ} {R : Type*} [Zero R] (U : Matrix (Fin n) (Fin p₁) R) :
    Matrix (Fin n) (Fin p₂) R :=
  Matrix.of fun i j ↦ if hj : j.val < p₁ then U i ⟨j.val, hj⟩ else 0

private theorem padCols_mul_transpose {n p₁ p₂ : ℕ} {R : Type*} [CommSemiring R]
    (hp : p₁ ≤ p₂) (U V : Matrix (Fin n) (Fin p₁) R) :
    (padCols U : Matrix (Fin n) (Fin p₂) R) * (padCols V)ᵀ = U * Vᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, padCols, Matrix.of_apply]
  let f : Fin p₂ → R := fun k ↦
    (if hj : k.val < p₁ then U i ⟨k.val, hj⟩ else 0) *
      (if hj : k.val < p₁ then V j ⟨k.val, hj⟩ else 0)
  change ∑ k : Fin p₂, f k = ∑ l : Fin p₁, U i l * V j l
  let e : Fin p₁ ↪ Fin p₂ := Fin.castLEEmb hp
  have hmap : ∑ k ∈ Finset.univ.map e, f k = ∑ k : Fin p₂, f k := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hge : ¬ k.val < p₁ := by
      intro hlt
      exact hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [f, hge]
  rw [← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp [f, e]
  have hl : l.val < p₁ := l.isLt
  split_ifs
  rfl

/-- Concatenate an `n × p₁` matrix and an `n × p₂` matrix horizontally to width `p₁ + p₂`. -/
private def hcatCols {n p₁ p₂ : ℕ} {R : Type*}
    (U₁ : Matrix (Fin n) (Fin p₁) R) (U₂ : Matrix (Fin n) (Fin p₂) R) :
    Matrix (Fin n) (Fin (p₁ + p₂)) R :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm j with
    | Sum.inl l₁ => U₁ i l₁
    | Sum.inr l₂ => U₂ i l₂

private theorem hcatCols_mul_transpose {n p₁ p₂ : ℕ} {R : Type*} [CommSemiring R]
    (U₁ V₁ : Matrix (Fin n) (Fin p₁) R) (U₂ V₂ : Matrix (Fin n) (Fin p₂) R) :
    hcatCols U₁ U₂ * (hcatCols V₁ V₂)ᵀ = U₁ * V₁ᵀ + U₂ * V₂ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [hcatCols]

/-- A matrix `A ∈ R^{n × n}` is `(p, q)`-semiseparable (Bebendorf, Definition 1.10) if there exist
generator matrices `U, V ∈ R^{n × p}` and `W, Z ∈ R^{n × q}` such that the weak upper triangle of
`A` agrees with `U * Vᵀ` and the strict lower triangle agrees with `W * Zᵀ`. -/
def IsSemiseparable {n : ℕ} {R : Type*} [CommSemiring R] (p q : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (U V : Matrix (Fin n) (Fin p) R) (W Z : Matrix (Fin n) (Fin q) R),
    A = (U * Vᵀ).upperTriPart 0 + (W * Zᵀ).lowerTriPart 1

theorem isSemiseparable_def {n : ℕ} {R : Type*} [CommSemiring R] (p q : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    A.IsSemiseparable p q =
      ∃ (U V : Matrix (Fin n) (Fin p) R) (W Z : Matrix (Fin n) (Fin q) R),
        A = (U * Vᵀ).upperTriPart 0 + (W * Zᵀ).lowerTriPart 1 := by
  rfl

theorem isSemiseparable_iff {n : ℕ} {R : Type*} [CommSemiring R] {p q : ℕ}
    {A : Matrix (Fin n) (Fin n) R} :
    A.IsSemiseparable p q ↔
      ∃ (U V : Matrix (Fin n) (Fin p) R) (W Z : Matrix (Fin n) (Fin q) R),
        A = (U * Vᵀ).upperTriPart 0 + (W * Zᵀ).lowerTriPart 1 := by
  rfl

/-- A matrix `A ∈ R^{n × n}` is diagonal-plus-`(p, q)`-semiseparable (Bebendorf, Definition 1.10)
if it is strictly upper semiseparable of rank `p` and strictly lower semiseparable of rank `q`,
equivalently the sum of a diagonal matrix, the strict upper triangle of a `p`-generator outer
product `U * Vᵀ`, and the strict lower triangle of a `q`-generator outer product `W * Zᵀ`. -/
def IsDiagPlusSemiseparable {n : ℕ} {R : Type*} [CommSemiring R] (p q : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  IsStrictlyUpperSemiseparable p A ∧ IsStrictlyLowerSemiseparable q A

/-- Bridge between `IsDiagPlusSemiseparable` and the canonical `SemiseparableExt` predicates. -/
theorem isDiagPlusSemiseparable_iff_strictlyUpper_and_strictlyLower {n : ℕ} {R : Type*}
    [CommSemiring R] {p q : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A.IsDiagPlusSemiseparable p q ↔
      IsStrictlyUpperSemiseparable p A ∧ IsStrictlyLowerSemiseparable q A :=
  Iff.rfl

/-- Equal-width `IsDiagPlusSemiseparable s s` coincides with `IsOffDiagSemiseparable s`. -/
theorem isDiagPlusSemiseparable_self_iff_isOffDiagSemiseparable {n : ℕ} {R : Type*}
    [CommSemiring R] {s : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A.IsDiagPlusSemiseparable s s ↔ IsOffDiagSemiseparable s A :=
  Iff.rfl

theorem isDiagPlusSemiseparable_iff {n : ℕ} {R : Type*} [CommSemiring R] {p q : ℕ}
    {A : Matrix (Fin n) (Fin n) R} :
    A.IsDiagPlusSemiseparable p q ↔
      ∃ (d : Fin n → R) (U V : Matrix (Fin n) (Fin p) R) (W Z : Matrix (Fin n) (Fin q) R),
        A = Matrix.diagonal d + (U * Vᵀ).upperTriPart 1 + (W * Zᵀ).lowerTriPart 1 := by
  constructor
  · rintro ⟨⟨uU, vU, hU⟩, ⟨uL, vL, hL⟩⟩
    refine ⟨A.diag, Matrix.of uU, Matrix.of vU, Matrix.of uL, Matrix.of vL, ?_⟩
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 : 1 ≤ (j.val : ℤ) - (i.val : ℤ) := by have : i.val < j.val := hij; omega
      have h2 : (i.val : ℤ) - (j.val : ℤ) < 1 := by have : i.val < j.val := hij; omega
      simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (ne_of_lt hij), zero_add,
        upperTriPart_apply_of_le _ h1, lowerTriPart_apply_of_lt _ h2, add_zero,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact hU hij
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.diag_apply,
        upperTriPart_apply, lowerTriPart_apply, sub_self]
      norm_num
    · have h1 : (j.val : ℤ) - (i.val : ℤ) < 1 := by have : j.val < i.val := hji; omega
      have h2 : 1 ≤ (i.val : ℤ) - (j.val : ℤ) := by have : j.val < i.val := hji; omega
      simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (ne_of_gt hji), zero_add,
        upperTriPart_apply_of_lt _ h1, add_zero, lowerTriPart_apply_of_le _ h2,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact hL hji
  · rintro ⟨d, U, V, W, Z, rfl⟩
    refine ⟨⟨U, V, fun i j hij ↦ ?_⟩, ⟨W, Z, fun i j hji ↦ ?_⟩⟩
    · have h1 : 1 ≤ (j.val : ℤ) - (i.val : ℤ) := by have : i.val < j.val := hij; omega
      have h2 : (i.val : ℤ) - (j.val : ℤ) < 1 := by have : i.val < j.val := hij; omega
      simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (ne_of_lt hij), zero_add,
        upperTriPart_apply_of_le _ h1, lowerTriPart_apply_of_lt _ h2, add_zero,
        Matrix.mul_apply, Matrix.transpose_apply]
    · have h1 : (j.val : ℤ) - (i.val : ℤ) < 1 := by have : j.val < i.val := hji; omega
      have h2 : 1 ≤ (i.val : ℤ) - (j.val : ℤ) := by have : j.val < i.val := hji; omega
      simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (ne_of_gt hji), zero_add,
        upperTriPart_apply_of_lt _ h1, add_zero, lowerTriPart_apply_of_le _ h2,
        Matrix.mul_apply, Matrix.transpose_apply]

theorem isDiagPlusSemiseparable_def {n : ℕ} {R : Type*} [CommSemiring R] (p q : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    A.IsDiagPlusSemiseparable p q =
      ∃ (d : Fin n → R) (U V : Matrix (Fin n) (Fin p) R) (W Z : Matrix (Fin n) (Fin q) R),
        A = Matrix.diagonal d + (U * Vᵀ).upperTriPart 1 + (W * Zᵀ).lowerTriPart 1 :=
  propext isDiagPlusSemiseparable_iff

/-- The zero matrix is `(p, q)`-semiseparable for all generator widths `p, q`. -/
theorem isSemiseparable_zero {n : ℕ} {R : Type*} [CommSemiring R] (p q : ℕ) :
    (0 : Matrix (Fin n) (Fin n) R).IsSemiseparable p q :=
  ⟨0, 0, 0, 0, by simp⟩

/-- The zero matrix is diagonal-plus-`(p, q)`-semiseparable for all generator widths `p, q`. -/
theorem isDiagPlusSemiseparable_zero {n : ℕ} {R : Type*} [CommSemiring R] (p q : ℕ) :
    (0 : Matrix (Fin n) (Fin n) R).IsDiagPlusSemiseparable p q :=
  ⟨isStrictlyUpperSemiseparable_zero p, isStrictlyLowerSemiseparable_zero q⟩

/-- Every diagonal matrix is diagonal-plus-`(p, q)`-semiseparable for all `p, q` (in particular
for `p = q = 0`). -/
theorem isDiagPlusSemiseparable_diagonal {n : ℕ} {R : Type*} [CommSemiring R]
    (d : Fin n → R) (p q : ℕ) :
    (Matrix.diagonal d).IsDiagPlusSemiseparable p q :=
  ⟨isStrictlyUpperSemiseparable_diagonal p d, isStrictlyLowerSemiseparable_diagonal q d⟩

/-- The identity matrix is diagonal-plus-`(p, q)`-semiseparable for all `p, q`. -/
theorem isDiagPlusSemiseparable_one {n : ℕ} {R : Type*} [CommSemiring R] (p q : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R).IsDiagPlusSemiseparable p q := by
  rw [← Matrix.diagonal_one]
  exact isDiagPlusSemiseparable_diagonal _ p q

/-- A matrix is `(0, 0)`-semiseparable if and only if it is the zero matrix. -/
@[simp]
theorem isSemiseparable_zero_zero_iff {n : ℕ} {R : Type*} [CommSemiring R]
    {A : Matrix (Fin n) (Fin n) R} :
    A.IsSemiseparable 0 0 ↔ A = 0 := by
  constructor
  · rintro ⟨U, V, W, Z, rfl⟩
    have hUV : U * Vᵀ = 0 := by
      ext i j
      simp [Matrix.mul_apply]
    have hWZ : W * Zᵀ = 0 := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hUV, hWZ]
    simp
  · rintro rfl
    exact isSemiseparable_zero 0 0

/-- Concrete separation between `IsDiagPlusSemiseparable` and `IsSemiseparable`: for `n ≥ 1` over
a nontrivial commutative semiring, the identity matrix is diagonal-plus-`(0, 0)`-semiseparable
but not `(0, 0)`-semiseparable. -/
theorem not_isSemiseparable_zero_zero_one {n : ℕ} [NeZero n] {R : Type*}
    [CommSemiring R] [Nontrivial R] :
    ¬ (1 : Matrix (Fin n) (Fin n) R).IsSemiseparable 0 0 := by
  rw [isSemiseparable_zero_zero_iff]
  intro h
  have h0 : (1 : Matrix (Fin n) (Fin n) R) ⟨0, NeZero.pos n⟩ ⟨0, NeZero.pos n⟩ = 0 := by
    rw [h]
    rfl
  exact one_ne_zero h0

/-- Every `(p, q)`-semiseparable matrix is diagonal-plus-`(p, q)`-semiseparable, obtained by
splitting the diagonal `(U * Vᵀ).diag` off `(U * Vᵀ).upperTriPart 0`. -/
theorem IsSemiseparable.isDiagPlusSemiseparable {n : ℕ} {R : Type*} [CommSemiring R]
    {p q : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSemiseparable p q) :
    A.IsDiagPlusSemiseparable p q := by
  rcases hA with ⟨U, V, W, Z, rfl⟩
  refine ⟨⟨U, V, fun i j hij ↦ ?_⟩, ⟨W, Z, fun i j hji ↦ ?_⟩⟩
  · have h1 : 0 ≤ (j.val : ℤ) - (i.val : ℤ) := by have : i.val < j.val := hij; omega
    have h2 : (i.val : ℤ) - (j.val : ℤ) < 1 := by have : i.val < j.val := hij; omega
    simp only [Matrix.add_apply, upperTriPart_apply_of_le _ h1,
      lowerTriPart_apply_of_lt _ h2, add_zero, Matrix.mul_apply, Matrix.transpose_apply]
  · have h1 : (j.val : ℤ) - (i.val : ℤ) < 0 := by have : j.val < i.val := hji; omega
    have h2 : 1 ≤ (i.val : ℤ) - (j.val : ℤ) := by have : j.val < i.val := hji; omega
    simp only [Matrix.add_apply, upperTriPart_apply_of_lt _ h1,
      lowerTriPart_apply_of_le _ h2, zero_add, Matrix.mul_apply, Matrix.transpose_apply]

/-- Every factored low-rank matrix `U * Vᵀ` with `r` columns is `(r, r)`-semiseparable. -/
theorem isSemiseparable_mul_transpose {n r : ℕ} {R : Type*} [CommSemiring R]
    (U V : Matrix (Fin n) (Fin r) R) :
    (U * Vᵀ).IsSemiseparable r r :=
  ⟨U, V, U, V, (upperTriPart_zero_add_lowerTriPart_one (U * Vᵀ)).symm⟩

/-- Semiseparability is monotone in both generator widths `p` and `q`. -/
theorem IsSemiseparable.mono {n : ℕ} {R : Type*} [CommSemiring R]
    {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂)
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSemiseparable p₁ q₁) :
    A.IsSemiseparable p₂ q₂ := by
  rcases hA with ⟨U, V, W, Z, rfl⟩
  refine ⟨padCols U, padCols V, padCols W, padCols Z, ?_⟩
  rw [padCols_mul_transpose hp, padCols_mul_transpose hq]

/-- Diagonal-plus-semiseparability is monotone in both generator widths `p` and `q`. -/
theorem IsDiagPlusSemiseparable.mono {n : ℕ} {R : Type*} [CommSemiring R]
    {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂)
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsDiagPlusSemiseparable p₁ q₁) :
    A.IsDiagPlusSemiseparable p₂ q₂ :=
  ⟨hA.1.mono hp, hA.2.mono hq⟩

/-- Transposing a diagonal-plus-`(p, q)`-semiseparable matrix yields a
diagonal-plus-`(q, p)`-semiseparable matrix. -/
theorem IsDiagPlusSemiseparable.transpose {n : ℕ} {R : Type*} [CommSemiring R]
    {p q : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsDiagPlusSemiseparable p q) :
    Aᵀ.IsDiagPlusSemiseparable q p :=
  ⟨hA.2.transpose, hA.1.transpose⟩

/-- Adding a `(p₁, q₁)`-semiseparable matrix and a `(p₂, q₂)`-semiseparable matrix yields a
`(p₁ + p₂, q₁ + q₂)`-semiseparable matrix. -/
theorem IsSemiseparable.add {n : ℕ} {R : Type*} [CommSemiring R]
    {p₁ q₁ p₂ q₂ : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsSemiseparable p₁ q₁) (hB : B.IsSemiseparable p₂ q₂) :
    (A + B).IsSemiseparable (p₁ + p₂) (q₁ + q₂) := by
  rcases hA with ⟨U₁, V₁, W₁, Z₁, rfl⟩
  rcases hB with ⟨U₂, V₂, W₂, Z₂, rfl⟩
  refine ⟨hcatCols U₁ U₂, hcatCols V₁ V₂, hcatCols W₁ W₂, hcatCols Z₁ Z₂, ?_⟩
  rw [hcatCols_mul_transpose, hcatCols_mul_transpose, upperTriPart_add, lowerTriPart_add]
  abel

/-- Adding two diagonal-plus-semiseparable matrices adds their generator widths. -/
theorem IsDiagPlusSemiseparable.add {n : ℕ} {R : Type*} [CommSemiring R]
    {p₁ q₁ p₂ q₂ : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsDiagPlusSemiseparable p₁ q₁) (hB : B.IsDiagPlusSemiseparable p₂ q₂) :
    (A + B).IsDiagPlusSemiseparable (p₁ + p₂) (q₁ + q₂) :=
  ⟨hA.1.add hB.1, hA.2.add hB.2⟩

/-- Scaling a `(p, q)`-semiseparable matrix preserves `(p, q)`-semiseparability. -/
theorem IsSemiseparable.smul {n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) {p q : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSemiseparable p q) :
    (c • A).IsSemiseparable p q := by
  rcases hA with ⟨U, V, W, Z, rfl⟩
  refine ⟨c • U, V, c • W, Z, ?_⟩
  rw [Matrix.smul_mul, Matrix.smul_mul, upperTriPart_smul, lowerTriPart_smul, smul_add]

/-- Scaling a diagonal-plus-`(p, q)`-semiseparable matrix preserves
diagonal-plus-`(p, q)`-semiseparability. -/
theorem IsDiagPlusSemiseparable.smul {n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) {p q : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsDiagPlusSemiseparable p q) :
    (c • A).IsDiagPlusSemiseparable p q :=
  ⟨hA.1.smul c, hA.2.smul c⟩

/-- Every rectangular submatrix of a `(p, q)`-semiseparable matrix supported in the weak upper
triangle (`r i ≤ c j` for all `i, j`) has rank at most `p`. -/
theorem IsSemiseparable.rank_submatrix_upper_le {n p q : ℕ} {ι κ R : Type*}
    [Finite κ] [CommRing R] [StrongRankCondition R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSemiseparable p q)
    (r : ι → Fin n) (c : κ → Fin n) (hrc : ∀ i j, r i ≤ c j) :
    (A.submatrix r c).rank ≤ p := by
  rcases hA with ⟨U, V, W, Z, rfl⟩
  have heq : (((U * Vᵀ).upperTriPart 0 + (W * Zᵀ).lowerTriPart 1).submatrix r c) =
      U.submatrix r id * (V.submatrix c id)ᵀ := by
    ext i j
    have hle : (r i).val ≤ (c j).val := hrc i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, upperTriPart_apply, lowerTriPart_apply,
      Matrix.mul_apply, Matrix.transpose_apply, id_eq]
    split_ifs <;> first | omega | exact add_zero _
  rw [heq]
  exact (Matrix.rank_mul_le_left (U.submatrix r id) (V.submatrix c id)ᵀ).trans
    ((Matrix.rank_le_card_width (U.submatrix r id)).trans_eq (Fintype.card_fin p))

/-- Every rectangular submatrix of a diagonal-plus-`(p, q)`-semiseparable matrix supported in the
strict upper triangle (`r i < c j` for all `i, j`) has rank at most `p`. -/
theorem IsDiagPlusSemiseparable.rank_submatrix_strictUpper_le {n p q : ℕ} {ι κ R : Type*}
    [Finite κ] [CommRing R] [StrongRankCondition R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsDiagPlusSemiseparable p q)
    (r : ι → Fin n) (c : κ → Fin n) (hrc : ∀ i j, r i < c j) :
    (A.submatrix r c).rank ≤ p :=
  hA.1.rank_submatrix_le r c hrc

/-- Every rectangular submatrix of a diagonal-plus-`(p, q)`-semiseparable matrix supported in the
strict lower triangle (`c j < r i` for all `i, j`) has rank at most `q`. -/
theorem IsDiagPlusSemiseparable.rank_submatrix_strictLower_le {n p q : ℕ} {ι κ R : Type*}
    [Finite κ] [CommRing R] [StrongRankCondition R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsDiagPlusSemiseparable p q)
    (r : ι → Fin n) (c : κ → Fin n) (hrc : ∀ i j, c j < r i) :
    (A.submatrix r c).rank ≤ q :=
  hA.2.rank_submatrix_le r c hrc

end Semiseparable

end Matrix
