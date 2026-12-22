module

public import PaperLib.Combinatorics.Graph.Biadjacency
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Hall.Basic

/-!
# König's Decomposition of Regular Nonnegative Integer Matrices

This module establishes **König's regular matrix decomposition theorem** (König, 1916;
König, 1936, Ch. XI, Theorem B) under standard Lean axioms via Hall's marriage theorem
(`Fintype.all_card_le_filter_rel_iff_exists_injective`):
every nonnegative integer matrix `A : Matrix X X ℕ` whose row sums and column sums all equal `k`
decomposes as a sum of `k` permutation matrices, and conversely every sum of `k` permutation
matrices has all row and column sums equal to `k`.

We develop:

1. **Permutation and bijection matrix sum API (`Matrix`)**: entrywise formulas, row sums,
   column sums, and all-ones vector products (`*ᵥ 1`, `1 ᵥ*`) for single bijection matrices
   `e.toPEquiv.toMatrix`, permutation matrices `σ.permMatrix R`, and finite sums thereof over
   arbitrary additive commutative monoids with one and non-associative semirings (including `ℕ`).
2. **Line-sum regularity (`Matrix.IsLineSumRegular`)**: predicate and algebraic closure laws
   (transpose, zero, identity, addition, finite sums, scalar multiplication, permutation matrices,
   `*ᵥ 1` / `1 ᵥ*` characterization, and equivalence with `Matrix.doublyStochastic` at `k = 1`).
3. **Biadjacency regularity correspondence (`Graph`)**: equivalence between
   `A.IsLineSumRegular k` and `(Graph.ofBiadjMatrix A).IsRegularOfDegree k`.
4. **König's regular matrix decomposition (`Matrix`)**: rectangular bijection decomposition,
   square permutation-matrix decomposition (`Matrix.exists_eq_sum_permMatrix_of_sum_eq`,
   `Matrix.exists_eq_sum_permMatrix_iff`, `Matrix.exists_eq_sum_permMatrix_iff_mulVec_one`,
   `Matrix.exists_eq_sum_permMatrix_iff_forall_apply`), `k = 1` doubly stochastic characterization,
   subregular integer matrix completion and domination by a sum of `k` permutation matrices, and
   rational/semiring uniform-average scaling.
5. **Non-vacuity and sharpness witnesses on `Fin 2` and `Fin 2 × Fin 3`**: positive decomposition
   of a `3`-regular `2 × 2` matrix with multiplicity entry `2`, negative witnesses showing that
   neither unequal row sums nor unequal column sums (even when all row sums match) admit a
   permutation-matrix sum decomposition, and the rectangular `k = 0` vs `k ≥ 1` dichotomy.

## Main declarations

* `Matrix.toPEquiv_toMatrix_apply`, `Matrix.sum_permMatrix_apply`,
  `Matrix.sum_permMatrix_apply_nat`, `Matrix.sum_row_sum_permMatrix_nat`,
  `Matrix.sum_col_sum_permMatrix_nat`: entrywise and line-sum formulas for permutation-matrix sums.
* `Matrix.IsLineSumRegular`, `Matrix.isLineSumRegular_iff`,
  `Matrix.isLineSumRegular_iff_mulVec_one`, `Matrix.mem_doublyStochastic_iff_isLineSumRegular`:
  constant row-and-column-sum predicate and equivalences.
* `Graph.isLineSumRegular_iff_isRegularOfDegree_ofBiadjMatrix`:
  regularity equivalence between `A` and `Graph.ofBiadjMatrix A`.
* `Matrix.exists_eq_sum_toPEquiv_toMatrix_of_sum_eq`,
  `Matrix.exists_eq_sum_toPEquiv_toMatrix_iff`, `Matrix.exists_eq_sum_permMatrix_of_sum_eq`,
  `Matrix.exists_eq_sum_permMatrix_iff`, `Matrix.exists_eq_sum_permMatrix_iff_isLineSumRegular`,
  `Matrix.exists_eq_sum_permMatrix_iff_mulVec_one`,
  `Matrix.exists_eq_sum_permMatrix_iff_forall_apply`,
  `Matrix.mem_doublyStochastic_nat_iff_exists_permMatrix`,
  `Matrix.exists_isLineSumRegular_le_of_sum_le`, `Matrix.exists_le_sum_permMatrix_of_sum_le`,
  `Matrix.exists_eq_sum_permMatrix_map_of_isLineSumRegular`,
  `Matrix.exists_eq_sum_permMatrix_smul_of_isLineSumRegular`:
  König's regular matrix decomposition theorems and corollaries.
* `Matrix.exists_eq_sum_permMatrix_fin_two`,
  `Matrix.not_exists_eq_sum_permMatrix_unequal_row_fin_two`,
  `Matrix.not_exists_eq_sum_permMatrix_row_regular_col_unequal_fin_two`,
  `Matrix.exists_eq_sum_toPEquiv_toMatrix_zero_fin_two_three`,
  `Matrix.not_isLineSumRegular_pos_fin_two_three`: non-vacuity and sharpness witnesses.

## References

* D. Kőnig, *Gráfok és alkalmazásuk a determinánsok és a halmazok elméletére*, Mat. Természett.
  Ért. 34 (1916), 104--119; German translation: *Über Graphen und ihre Anwendung auf
  Determinantentheorie und Mengenlehre*, Math. Ann. 77 (1916), 453--465.
* D. Kőnig, *Theorie der endlichen und unendlichen Graphen*, Akademische Verlagsgesellschaft,
  Leipzig, 1936, Chapter XI, Theorem B.
* Wenjie Huo, Guangjun Zhu, Jiaxin Li, *The $\mathrm{v}$-number of powers of ideals associated
  with chessboard complexes*, arXiv:2609.37112 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped Matrix

universe u v

/-! ### Entrywise and Line-Sum Formulas for Permutation and Bijection Matrices -/

namespace Matrix

section PermSums

variable {X : Type u} {Y : Type v} {R : Type*}

/-- Entrywise evaluation of the matrix `(e.toPEquiv.toMatrix : Matrix X Y R)` of a bijection
`e : X ≃ Y`. -/
theorem toPEquiv_toMatrix_apply [DecidableEq Y] [Zero R] [One R]
    (e : X ≃ Y) (i : X) (j : Y) :
    (e.toPEquiv.toMatrix : Matrix X Y R) i j = if e i = j then 1 else 0 := by
  simp only [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply, eq_comm]

private theorem permMatrix_apply [DecidableEq X] [Zero R] [One R]
    (σ : Equiv.Perm X) (i j : X) :
    σ.permMatrix R i j = if σ i = j then 1 else 0 :=
  toPEquiv_toMatrix_apply σ i j

/-- Every row sum of the matrix of a bijection `e : X ≃ Y` equals `1`. -/
theorem sum_toPEquiv_toMatrix_row [Fintype Y] [DecidableEq Y] [AddCommMonoidWithOne R]
    (e : X ≃ Y) (i : X) :
    ∑ j : Y, (e.toPEquiv.toMatrix : Matrix X Y R) i j = 1 := by
  simp [Equiv.toPEquiv_apply]

/-- Every column sum of the matrix of a bijection `e : X ≃ Y` equals `1`. -/
theorem sum_toPEquiv_toMatrix_col [Fintype X] [DecidableEq Y] [AddCommMonoidWithOne R]
    (e : X ≃ Y) (j : Y) :
    ∑ i : X, (e.toPEquiv.toMatrix : Matrix X Y R) i j = 1 := by
  rw [Finset.sum_eq_single (e.symm j)]
  · simp
  · intro i _ hi
    rw [toPEquiv_toMatrix_apply]
    exact ite_eq_right_iff.mpr fun hij ↦ absurd (e.eq_symm_apply.2 hij) hi
  · intro h
    exact absurd (Finset.mem_univ (e.symm j)) h

/-- Every row sum of a permutation matrix `σ.permMatrix R` equals `1`. -/
theorem sum_permMatrix_row [Fintype X] [DecidableEq X] [AddCommMonoidWithOne R]
    (σ : Equiv.Perm X) (i : X) :
    ∑ j : X, σ.permMatrix R i j = 1 :=
  sum_toPEquiv_toMatrix_row σ i

/-- Every column sum of a permutation matrix `σ.permMatrix R` equals `1`. -/
theorem sum_permMatrix_col [Fintype X] [DecidableEq X] [AddCommMonoidWithOne R]
    (σ : Equiv.Perm X) (j : X) :
    ∑ i : X, σ.permMatrix R i j = 1 :=
  sum_toPEquiv_toMatrix_col σ j

/-- Right multiplication of `e.toPEquiv.toMatrix` by the all-ones vector equals `1` over any
non-associative semiring (in particular `ℕ`). -/
theorem toPEquiv_toMatrix_mulVec_one [Fintype Y] [DecidableEq Y] [NonAssocSemiring R]
    (e : X ≃ Y) :
    (e.toPEquiv.toMatrix : Matrix X Y R) *ᵥ 1 = 1 := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Left multiplication of `e.toPEquiv.toMatrix` by the all-ones vector equals `1` over any
non-associative semiring (in particular `ℕ`). -/
theorem one_vecMul_toPEquiv_toMatrix [Fintype X] [DecidableEq Y] [NonAssocSemiring R]
    (e : X ≃ Y) :
    1 ᵥ* (e.toPEquiv.toMatrix : Matrix X Y R) = 1 := by
  rw [PEquiv.vecMul_toMatrix_toPEquiv]
  rfl

/-- Right multiplication of a permutation matrix by the all-ones vector equals `1` over any
non-associative semiring (in particular `ℕ`). -/
theorem permMatrix_mulVec_one [Fintype X] [DecidableEq X] [NonAssocSemiring R]
    (σ : Equiv.Perm X) :
    σ.permMatrix R *ᵥ 1 = 1 :=
  toPEquiv_toMatrix_mulVec_one σ

/-- Left multiplication of a permutation matrix by the all-ones vector equals `1` over any
non-associative semiring (in particular `ℕ`). -/
theorem one_vecMul_permMatrix [Fintype X] [DecidableEq X] [NonAssocSemiring R]
    (σ : Equiv.Perm X) :
    1 ᵥ* σ.permMatrix R = 1 :=
  one_vecMul_toPEquiv_toMatrix σ

/-- Entrywise evaluation of a finite sum of bijection matrices: the `(i, j)`-entry counts the
indices `r ∈ s` with `σ r i = j`. -/
theorem sum_toPEquiv_toMatrix_apply [DecidableEq Y] [AddCommMonoidWithOne R]
    {ι : Type*} (s : Finset ι) (σ : ι → X ≃ Y) (i : X) (j : Y) :
    (∑ r ∈ s, (σ r).toPEquiv.toMatrix : Matrix X Y R) i j = (#{r ∈ s | σ r i = j} : R) := by
  simp only [Matrix.sum_apply, toPEquiv_toMatrix_apply, Finset.sum_boole]

/-- Entrywise evaluation over `ℕ` of a `Fin k`-indexed sum of bijection matrices. -/
theorem sum_toPEquiv_toMatrix_apply_nat [DecidableEq Y] {k : ℕ}
    (σ : Fin k → X ≃ Y) (i : X) (j : Y) :
    (∑ r : Fin k, (σ r).toPEquiv.toMatrix : Matrix X Y ℕ) i j = #{r : Fin k | σ r i = j} := by
  simp

/-- Entrywise evaluation of a finite sum of permutation matrices: the `(i, j)`-entry counts the
indices `r ∈ s` with `σ r i = j`. -/
theorem sum_permMatrix_apply [DecidableEq X] [AddCommMonoidWithOne R]
    {ι : Type*} (s : Finset ι) (σ : ι → Equiv.Perm X) (i j : X) :
    (∑ r ∈ s, (σ r).permMatrix R) i j = (#{r ∈ s | σ r i = j} : R) :=
  sum_toPEquiv_toMatrix_apply s σ i j

/-- Entrywise evaluation over `ℕ` of a `Fin k`-indexed sum of permutation matrices. -/
theorem sum_permMatrix_apply_nat [DecidableEq X] {k : ℕ}
    (σ : Fin k → Equiv.Perm X) (i j : X) :
    (∑ r : Fin k, (σ r).permMatrix ℕ) i j = #{r : Fin k | σ r i = j} :=
  sum_toPEquiv_toMatrix_apply_nat σ i j

/-- Every row sum of a finite sum of bijection matrices over `s` equals `(s.card : R)`. -/
theorem sum_row_sum_toPEquiv_toMatrix [Fintype Y] [DecidableEq Y] [AddCommMonoidWithOne R]
    {ι : Type*} (s : Finset ι) (σ : ι → X ≃ Y) (i : X) :
    ∑ j : Y, (∑ r ∈ s, (σ r).toPEquiv.toMatrix : Matrix X Y R) i j = (s.card : R) := by
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun r _ ↦ sum_toPEquiv_toMatrix_row (σ r) i]
  simp

/-- Every column sum of a finite sum of bijection matrices over `s` equals `(s.card : R)`. -/
theorem sum_col_sum_toPEquiv_toMatrix [Fintype X] [DecidableEq Y] [AddCommMonoidWithOne R]
    {ι : Type*} (s : Finset ι) (σ : ι → X ≃ Y) (j : Y) :
    ∑ i : X, (∑ r ∈ s, (σ r).toPEquiv.toMatrix : Matrix X Y R) i j = (s.card : R) := by
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun r _ ↦ sum_toPEquiv_toMatrix_col (σ r) j]
  simp

/-- Every row sum of a finite sum of permutation matrices over `s` equals `(s.card : R)`. -/
theorem sum_row_sum_permMatrix [Fintype X] [DecidableEq X] [AddCommMonoidWithOne R]
    {ι : Type*} (s : Finset ι) (σ : ι → Equiv.Perm X) (i : X) :
    ∑ j : X, (∑ r ∈ s, (σ r).permMatrix R) i j = (s.card : R) :=
  sum_row_sum_toPEquiv_toMatrix s σ i

/-- Every column sum of a finite sum of permutation matrices over `s` equals `(s.card : R)`. -/
theorem sum_col_sum_permMatrix [Fintype X] [DecidableEq X] [AddCommMonoidWithOne R]
    {ι : Type*} (s : Finset ι) (σ : ι → Equiv.Perm X) (j : X) :
    ∑ i : X, (∑ r ∈ s, (σ r).permMatrix R) i j = (s.card : R) :=
  sum_col_sum_toPEquiv_toMatrix s σ j

/-- Every row sum of a sum of `k` permutation matrices over `ℕ` equals `k`. -/
theorem sum_row_sum_permMatrix_nat [Fintype X] [DecidableEq X] {k : ℕ}
    (σ : Fin k → Equiv.Perm X) (i : X) :
    ∑ j : X, (∑ r : Fin k, (σ r).permMatrix ℕ) i j = k := by
  simpa using sum_row_sum_permMatrix (R := ℕ) Finset.univ σ i

/-- Every column sum of a sum of `k` permutation matrices over `ℕ` equals `k`. -/
theorem sum_col_sum_permMatrix_nat [Fintype X] [DecidableEq X] {k : ℕ}
    (σ : Fin k → Equiv.Perm X) (j : X) :
    ∑ i : X, (∑ r : Fin k, (σ r).permMatrix ℕ) i j = k := by
  simpa using sum_col_sum_permMatrix (R := ℕ) Finset.univ σ j

/-- Right multiplication of a sum of bijection matrices by the all-ones vector equals
`((s.card : R)) • 1`. -/
theorem sum_toPEquiv_toMatrix_mulVec_one [Fintype Y] [DecidableEq Y] [NonAssocSemiring R]
    {ι : Type*} (s : Finset ι) (σ : ι → X ≃ Y) :
    (∑ r ∈ s, (σ r).toPEquiv.toMatrix : Matrix X Y R) *ᵥ 1 = (s.card : R) • 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  exact sum_row_sum_toPEquiv_toMatrix s σ i

/-- Left multiplication of a sum of bijection matrices by the all-ones vector equals
`((s.card : R)) • 1`. -/
theorem one_vecMul_sum_toPEquiv_toMatrix [Fintype X] [DecidableEq Y] [NonAssocSemiring R]
    {ι : Type*} (s : Finset ι) (σ : ι → X ≃ Y) :
    1 ᵥ* (∑ r ∈ s, (σ r).toPEquiv.toMatrix : Matrix X Y R) = (s.card : R) • 1 := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.smul_apply, smul_eq_mul,
    mul_one]
  exact sum_col_sum_toPEquiv_toMatrix s σ j

/-- Right multiplication of a sum of permutation matrices by the all-ones vector equals
`((s.card : R)) • 1`. -/
theorem sum_permMatrix_mulVec_one [Fintype X] [DecidableEq X] [NonAssocSemiring R]
    {ι : Type*} (s : Finset ι) (σ : ι → Equiv.Perm X) :
    (∑ r ∈ s, (σ r).permMatrix R) *ᵥ 1 = (s.card : R) • 1 :=
  sum_toPEquiv_toMatrix_mulVec_one s σ

/-- Left multiplication of a sum of permutation matrices by the all-ones vector equals
`((s.card : R)) • 1`. -/
theorem one_vecMul_sum_permMatrix [Fintype X] [DecidableEq X] [NonAssocSemiring R]
    {ι : Type*} (s : Finset ι) (σ : ι → Equiv.Perm X) :
    1 ᵥ* (∑ r ∈ s, (σ r).permMatrix R) = (s.card : R) • 1 :=
  one_vecMul_sum_toPEquiv_toMatrix s σ

end PermSums

/-! ### Line-Sum Regularity Predicate and Calculus -/

section LineSumRegular

variable {X : Type u} {Y : Type v} {R : Type*}

/-- A matrix `A : Matrix X Y R` is `k`-line-sum regular (or `k`-regular) when every row sum and
every column sum of `A` equals `k`. -/
@[expose] def IsLineSumRegular [Fintype X] [Fintype Y] [AddCommMonoid R]
    (A : Matrix X Y R) (k : R) : Prop :=
  (∀ i : X, ∑ j : Y, A i j = k) ∧ (∀ j : Y, ∑ i : X, A i j = k)

/-- Unfolding characterization of `Matrix.IsLineSumRegular`. -/
theorem isLineSumRegular_def [Fintype X] [Fintype Y] [AddCommMonoid R]
    (A : Matrix X Y R) (k : R) :
    A.IsLineSumRegular k ↔ (∀ i : X, ∑ j : Y, A i j = k) ∧ (∀ j : Y, ∑ i : X, A i j = k) :=
  Iff.rfl

/-- Characterization of `Matrix.IsLineSumRegular`. -/
@[grind =]
theorem isLineSumRegular_iff [Fintype X] [Fintype Y] [AddCommMonoid R]
    (A : Matrix X Y R) (k : R) :
    A.IsLineSumRegular k ↔ (∀ i : X, ∑ j : Y, A i j = k) ∧ (∀ j : Y, ∑ i : X, A i j = k) :=
  Iff.rfl

/-- Every row sum of a `k`-line-sum regular matrix equals `k`. -/
theorem IsLineSumRegular.row_sum [Fintype X] [Fintype Y] [AddCommMonoid R]
    {A : Matrix X Y R} {k : R} (h : A.IsLineSumRegular k) (i : X) :
    ∑ j : Y, A i j = k :=
  h.1 i

/-- Every column sum of a `k`-line-sum regular matrix equals `k`. -/
theorem IsLineSumRegular.col_sum [Fintype X] [Fintype Y] [AddCommMonoid R]
    {A : Matrix X Y R} {k : R} (h : A.IsLineSumRegular k) (j : Y) :
    ∑ i : X, A i j = k :=
  h.2 j

/-- Transposing a matrix preserves `k`-line-sum regularity. -/
@[simp, grind =]
theorem isLineSumRegular_transpose_iff [Fintype X] [Fintype Y] [AddCommMonoid R]
    (A : Matrix X Y R) (k : R) :
    Aᵀ.IsLineSumRegular k ↔ A.IsLineSumRegular k := by
  simp only [isLineSumRegular_def, transpose_apply, and_comm]

/-- The zero matrix is `0`-line-sum regular. -/
@[simp]
theorem isLineSumRegular_zero [Fintype X] [Fintype Y] [AddCommMonoid R] :
    (0 : Matrix X Y R).IsLineSumRegular 0 := by
  simp [isLineSumRegular_def]

/-- The identity matrix is `1`-line-sum regular. -/
@[simp]
theorem isLineSumRegular_one [Fintype X] [DecidableEq X] [AddCommMonoidWithOne R] :
    (1 : Matrix X X R).IsLineSumRegular 1 := by
  simp [isLineSumRegular_def, Matrix.one_apply]

/-- Line-sum regularity is additive. -/
theorem isLineSumRegular_add [Fintype X] [Fintype Y] [AddCommMonoid R]
    {A B : Matrix X Y R} {k₁ k₂ : R}
    (hA : A.IsLineSumRegular k₁) (hB : B.IsLineSumRegular k₂) :
    (A + B).IsLineSumRegular (k₁ + k₂) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [Finset.sum_add_distrib, hA.row_sum i, hB.row_sum i]
  · simp [Finset.sum_add_distrib, hA.col_sum j, hB.col_sum j]

/-- Line-sum regularity is closed under finite sums. -/
theorem isLineSumRegular_sum [Fintype X] [Fintype Y] [AddCommMonoid R]
    {ι : Type*} (s : Finset ι) (f : ι → Matrix X Y R) (c : ι → R)
    (hf : ∀ r ∈ s, (f r).IsLineSumRegular (c r)) :
    (∑ r ∈ s, f r).IsLineSumRegular (∑ r ∈ s, c r) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r hr ↦ (hf r hr).row_sum i
  · simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r hr ↦ (hf r hr).col_sum j

/-- Scaling a `k`-line-sum regular matrix by `c` scales the line sum to `c * k`. -/
theorem isLineSumRegular_smul [Fintype X] [Fintype Y] [NonUnitalNonAssocSemiring R]
    {A : Matrix X Y R} {k : R} (c : R) (hA : A.IsLineSumRegular k) :
    (c • A).IsLineSumRegular (c * k) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [← Finset.mul_sum, hA.row_sum i]
  · simp [← Finset.mul_sum, hA.col_sum j]

/-- Every bijection matrix `e.toPEquiv.toMatrix` is `1`-line-sum regular. -/
theorem isLineSumRegular_toPEquiv_toMatrix [Fintype X] [Fintype Y] [DecidableEq Y]
    [AddCommMonoidWithOne R] (e : X ≃ Y) :
    (e.toPEquiv.toMatrix : Matrix X Y R).IsLineSumRegular 1 :=
  ⟨sum_toPEquiv_toMatrix_row e, sum_toPEquiv_toMatrix_col e⟩

/-- Every permutation matrix `σ.permMatrix R` is `1`-line-sum regular. -/
theorem isLineSumRegular_permMatrix [Fintype X] [DecidableEq X] [AddCommMonoidWithOne R]
    (σ : Equiv.Perm X) :
    (σ.permMatrix R).IsLineSumRegular 1 :=
  isLineSumRegular_toPEquiv_toMatrix σ

/-- Any sum of `k` bijection matrices is `(k : R)`-line-sum regular. -/
theorem isLineSumRegular_sum_toPEquiv_toMatrix [Fintype X] [Fintype Y] [DecidableEq Y]
    [AddCommMonoidWithOne R] {k : ℕ} (σ : Fin k → X ≃ Y) :
    (∑ r : Fin k, (σ r).toPEquiv.toMatrix : Matrix X Y R).IsLineSumRegular (k : R) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa using sum_row_sum_toPEquiv_toMatrix (R := R) Finset.univ σ i
  · simpa using sum_col_sum_toPEquiv_toMatrix (R := R) Finset.univ σ j

/-- Any sum of `k` permutation matrices is `(k : R)`-line-sum regular. -/
theorem isLineSumRegular_sum_permMatrix [Fintype X] [DecidableEq X]
    [AddCommMonoidWithOne R] {k : ℕ} (σ : Fin k → Equiv.Perm X) :
    (∑ r : Fin k, (σ r).permMatrix R).IsLineSumRegular (k : R) :=
  isLineSumRegular_sum_toPEquiv_toMatrix σ

/-- Over any non-associative semiring, `A.IsLineSumRegular k` is equivalent to `A *ᵥ 1 = k • 1`
and `1 ᵥ* A = k • 1`. -/
theorem isLineSumRegular_iff_mulVec_one [Fintype X] [Fintype Y] [NonAssocSemiring R]
    (A : Matrix X Y R) (k : R) :
    A.IsLineSumRegular k ↔ A *ᵥ 1 = k • 1 ∧ 1 ᵥ* A = k • 1 := by
  simp [isLineSumRegular_def, funext_iff, Matrix.mulVec, Matrix.vecMul, dotProduct]

/-- A `k`-line-sum regular matrix over `ℕ` with `k ≠ 0` forces `Fintype.card X = Fintype.card Y`. -/
theorem IsLineSumRegular.card_eq_of_ne_zero [Fintype X] [Fintype Y]
    {A : Matrix X Y ℕ} {k : ℕ} (hA : A.IsLineSumRegular k) (hk : k ≠ 0) :
    Fintype.card X = Fintype.card Y := by
  have hsum : Fintype.card X * k = Fintype.card Y * k := by
    calc
      Fintype.card X * k = ∑ _ : X, k := by simp
      _ = ∑ i : X, ∑ j : Y, A i j := Finset.sum_congr rfl fun i _ ↦ (hA.row_sum i).symm
      _ = ∑ j : Y, ∑ i : X, A i j := Finset.sum_comm
      _ = ∑ _ : Y, k := Finset.sum_congr rfl fun j _ ↦ hA.col_sum j
      _ = Fintype.card Y * k := by simp
  exact Nat.mul_right_cancel (Nat.pos_of_ne_zero hk) hsum

/-- Doubly stochastic matrices are precisely entrywise nonnegative `1`-line-sum regular matrices. -/
theorem mem_doublyStochastic_iff_isLineSumRegular [Fintype X] [DecidableEq X]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] (A : Matrix X X R) :
    A ∈ doublyStochastic R X ↔ (∀ i j : X, 0 ≤ A i j) ∧ A.IsLineSumRegular 1 := by
  rw [mem_doublyStochastic_iff_sum, isLineSumRegular_def]

end LineSumRegular

end Matrix

/-! ### Biadjacency Regularity Correspondence -/

namespace Graph

section RegularityBridge

variable {X : Type u} {Y : Type v}

/-- Regularity of `Graph.ofBiadjMatrix A` is equivalent to `A.IsLineSumRegular k`. -/
theorem isLineSumRegular_iff_isRegularOfDegree_ofBiadjMatrix [Fintype X] [Fintype Y]
    (A : Matrix X Y ℕ) (k : ℕ) :
    A.IsLineSumRegular k ↔ (ofBiadjMatrix A).IsRegularOfDegree k :=
  (isRegularOfDegree_ofBiadjMatrix_iff A k).symm

end RegularityBridge

end Graph

/-! ### König's Regular Nonnegative Integer Matrix Decomposition -/

namespace Matrix

section KoenigDecomposition

variable {X : Type u} {Y : Type v}

private theorem exists_equiv_one_le_of_sum_eq_succ [Fintype X] [Fintype Y]
    (A : Matrix X Y ℕ) (k : ℕ)
    (hrow : ∀ i : X, ∑ j : Y, A i j = k + 1)
    (hcol : ∀ j : Y, ∑ i : X, A i j = k + 1) :
    ∃ e : X ≃ Y, ∀ i : X, 1 ≤ A i (e i) := by
  let : DecidableRel (fun i j ↦ 0 < A i j) := fun i j ↦ inferInstance
  have hcard : Fintype.card X = Fintype.card Y :=
    IsLineSumRegular.card_eq_of_ne_zero ⟨hrow, hcol⟩ (Nat.succ_ne_zero k)
  obtain ⟨f, hfinj, hfpos⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective (fun i j ↦ 0 < A i j)).1 fun S ↦ by
      set T : Finset Y := {j : Y | ∃ i ∈ S, 0 < A i j}
      have hmul : S.card * (k + 1) ≤ T.card * (k + 1) := by
        calc
          S.card * (k + 1) = ∑ _ ∈ S, (k + 1) := by simp
          _ = ∑ i ∈ S, ∑ j : Y, A i j := Finset.sum_congr rfl fun i _ ↦ (hrow i).symm
          _ = ∑ i ∈ S, ∑ j ∈ T, A i j := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            symm
            refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT ↦ ?_
            by_contra hne
            exact hjT (Finset.mem_filter.2 ⟨Finset.mem_univ j, i, hi, Nat.pos_of_ne_zero hne⟩)
          _ = ∑ j ∈ T, ∑ i ∈ S, A i j := Finset.sum_comm
          _ ≤ ∑ j ∈ T, ∑ i : X, A i j :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset (Finset.subset_univ S)
          _ = ∑ _ ∈ T, (k + 1) := Finset.sum_congr rfl fun j _ ↦ hcol j
          _ = T.card * (k + 1) := by simp
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, hcard⟩
  exact ⟨Equiv.ofBijective f hfbij, fun i ↦ Nat.succ_le_of_lt (hfpos i)⟩

/-- **König's regular matrix decomposition (rectangular bijection form)**: every nonnegative
integer matrix `A : Matrix X Y ℕ` whose row sums and column sums all equal `k` decomposes as a
sum of `k` bijection matrices `(σ r).toPEquiv.toMatrix`. -/
theorem exists_eq_sum_toPEquiv_toMatrix_of_sum_eq [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y ℕ) (k : ℕ)
    (hrow : ∀ i : X, ∑ j : Y, A i j = k)
    (hcol : ∀ j : Y, ∑ i : X, A i j = k) :
    ∃ σ : Fin k → X ≃ Y, A = ∑ r : Fin k, (σ r).toPEquiv.toMatrix := by
  induction k generalizing A with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    ext i j
    have h0 : A i j = 0 :=
      (Finset.sum_eq_zero_iff.1 (hrow i)) j (Finset.mem_univ j)
    simp [h0]
  | succ k ih =>
    obtain ⟨e, he⟩ := exists_equiv_one_le_of_sum_eq_succ A k hrow hcol
    let P : Matrix X Y ℕ := e.toPEquiv.toMatrix
    have hPle : ∀ i j, P i j ≤ A i j := by
      intro i j
      rw [show P i j = if e i = j then 1 else 0 from toPEquiv_toMatrix_apply e i j]
      split_ifs with hij
      · simpa only [hij] using he i
      · exact Nat.zero_le _
    let A' : Matrix X Y ℕ := Matrix.of fun i j ↦ A i j - P i j
    have hA'add : ∀ i j, A' i j + P i j = A i j := fun i j ↦ Nat.sub_add_cancel (hPle i j)
    have hrow' : ∀ i : X, ∑ j : Y, A' i j = k := by
      intro i
      have hsum : (∑ j : Y, A' i j) + 1 = k + 1 := by
        calc
          (∑ j : Y, A' i j) + 1 = (∑ j : Y, A' i j) + ∑ j : Y, P i j := by
            rw [sum_toPEquiv_toMatrix_row]
          _ = ∑ j : Y, (A' i j + P i j) := (Finset.sum_add_distrib).symm
          _ = ∑ j : Y, A i j := Finset.sum_congr rfl fun j _ ↦ hA'add i j
          _ = k + 1 := hrow i
      omega
    have hcol' : ∀ j : Y, ∑ i : X, A' i j = k := by
      intro j
      have hsum : (∑ i : X, A' i j) + 1 = k + 1 := by
        calc
          (∑ i : X, A' i j) + 1 = (∑ i : X, A' i j) + ∑ i : X, P i j := by
            rw [sum_toPEquiv_toMatrix_col]
          _ = ∑ i : X, (A' i j + P i j) := (Finset.sum_add_distrib).symm
          _ = ∑ i : X, A i j := Finset.sum_congr rfl fun i _ ↦ hA'add i j
          _ = k + 1 := hcol j
      omega
    obtain ⟨σ, hσ⟩ := ih A' hrow' hcol'
    refine ⟨Fin.cons e σ, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ext i j
    have hA'ij : A' i j = (∑ r : Fin k, (σ r).toPEquiv.toMatrix : Matrix X Y ℕ) i j :=
      congrFun (congrFun hσ i) j
    have hadd := hA'add i j
    rw [Matrix.add_apply, ← hA'ij, add_comm]
    exact hadd.symm

/-- **König's regular matrix decomposition (rectangular equivalence)**: a matrix `A : Matrix X Y ℕ`
is a sum of `k` bijection matrices if and only if every row sum and every column sum of `A` equals
`k`. -/
theorem exists_eq_sum_toPEquiv_toMatrix_iff [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y ℕ) (k : ℕ) :
    (∃ σ : Fin k → X ≃ Y, A = ∑ r : Fin k, (σ r).toPEquiv.toMatrix) ↔
      (∀ i : X, ∑ j : Y, A i j = k) ∧ (∀ j : Y, ∑ i : X, A i j = k) := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨fun i ↦ by simpa using sum_row_sum_toPEquiv_toMatrix (R := ℕ) Finset.univ σ i,
      fun j ↦ by simpa using sum_col_sum_toPEquiv_toMatrix (R := ℕ) Finset.univ σ j⟩
  · rintro ⟨hrow, hcol⟩
    exact exists_eq_sum_toPEquiv_toMatrix_of_sum_eq A k hrow hcol

/-- Line-sum characterization of sums of `k` bijection matrices. -/
theorem exists_eq_sum_toPEquiv_toMatrix_iff_isLineSumRegular
    [Fintype X] [Fintype Y] [DecidableEq Y] (A : Matrix X Y ℕ) (k : ℕ) :
    (∃ σ : Fin k → X ≃ Y, A = ∑ r : Fin k, (σ r).toPEquiv.toMatrix) ↔
      A.IsLineSumRegular k :=
  (exists_eq_sum_toPEquiv_toMatrix_iff A k).trans (isLineSumRegular_def A k).symm

/-- Matrix-vector characterization of sums of `k` bijection matrices. -/
theorem exists_eq_sum_toPEquiv_toMatrix_iff_mulVec_one
    [Fintype X] [Fintype Y] [DecidableEq Y] (A : Matrix X Y ℕ) (k : ℕ) :
    (∃ σ : Fin k → X ≃ Y, A = ∑ r : Fin k, (σ r).toPEquiv.toMatrix) ↔
      A *ᵥ 1 = k • 1 ∧ 1 ᵥ* A = k • 1 :=
  (exists_eq_sum_toPEquiv_toMatrix_iff_isLineSumRegular A k).trans
    (isLineSumRegular_iff_mulVec_one A k)

/-- **König's regular matrix decomposition** (König, 1916; König, 1936, Ch. XI, Theorem B): every
nonnegative integer square matrix `A : Matrix X X ℕ` with all row sums and all column sums equal to
`k` decomposes as a sum of `k` permutation matrices `∑ r : Fin k, (σ r).permMatrix ℕ`. -/
theorem exists_eq_sum_permMatrix_of_sum_eq [Fintype X] [DecidableEq X]
    (A : Matrix X X ℕ) (k : ℕ)
    (hrow : ∀ i : X, ∑ j : X, A i j = k)
    (hcol : ∀ j : X, ∑ i : X, A i j = k) :
    ∃ σ : Fin k → Equiv.Perm X, A = ∑ r : Fin k, (σ r).permMatrix ℕ :=
  exists_eq_sum_toPEquiv_toMatrix_of_sum_eq A k hrow hcol

/-- **König's regular matrix decomposition (`iff` form)**: a matrix `A : Matrix X X ℕ` is a sum of
`k` permutation matrices if and only if every row sum and every column sum of `A` equals `k`. -/
theorem exists_eq_sum_permMatrix_iff [Fintype X] [DecidableEq X]
    (A : Matrix X X ℕ) (k : ℕ) :
    (∃ σ : Fin k → Equiv.Perm X, A = ∑ r : Fin k, (σ r).permMatrix ℕ) ↔
      (∀ i : X, ∑ j : X, A i j = k) ∧ (∀ j : X, ∑ i : X, A i j = k) :=
  exists_eq_sum_toPEquiv_toMatrix_iff A k

/-- Line-sum regularity characterization of sums of `k` permutation matrices. -/
theorem exists_eq_sum_permMatrix_iff_isLineSumRegular [Fintype X] [DecidableEq X]
    (A : Matrix X X ℕ) (k : ℕ) :
    (∃ σ : Fin k → Equiv.Perm X, A = ∑ r : Fin k, (σ r).permMatrix ℕ) ↔
      A.IsLineSumRegular k :=
  exists_eq_sum_toPEquiv_toMatrix_iff_isLineSumRegular A k

/-- Matrix-vector characterization of sums of `k` permutation matrices. -/
theorem exists_eq_sum_permMatrix_iff_mulVec_one [Fintype X] [DecidableEq X]
    (A : Matrix X X ℕ) (k : ℕ) :
    (∃ σ : Fin k → Equiv.Perm X, A = ∑ r : Fin k, (σ r).permMatrix ℕ) ↔
      A *ᵥ 1 = k • 1 ∧ 1 ᵥ* A = k • 1 :=
  exists_eq_sum_toPEquiv_toMatrix_iff_mulVec_one A k

/-- Entrywise counting characterization of sums of `k` permutation matrices. -/
theorem exists_eq_sum_permMatrix_iff_forall_apply [Fintype X] [DecidableEq X]
    (A : Matrix X X ℕ) (k : ℕ) :
    (∃ σ : Fin k → Equiv.Perm X, ∀ i j : X, A i j = #{r : Fin k | σ r i = j}) ↔
      (∀ i : X, ∑ j : X, A i j = k) ∧ (∀ j : X, ∑ i : X, A i j = k) := by
  rw [← exists_eq_sum_permMatrix_iff A k]
  refine exists_congr fun σ ↦ ⟨fun h ↦ ?_, fun h i j ↦ ?_⟩
  · ext i j
    simpa only [sum_permMatrix_apply_nat] using h i j
  · simpa only [sum_permMatrix_apply_nat] using congrFun (congrFun h i) j

/-- A matrix `A : Matrix X X ℕ` is a single permutation matrix if and only if it is `1`-line-sum
regular. -/
theorem exists_permMatrix_eq_iff_isLineSumRegular_one [Fintype X] [DecidableEq X]
    (A : Matrix X X ℕ) :
    (∃ σ : Equiv.Perm X, A = σ.permMatrix ℕ) ↔ A.IsLineSumRegular 1 := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact isLineSumRegular_permMatrix σ
  · intro hA
    obtain ⟨σ, hσ⟩ := (exists_eq_sum_permMatrix_iff_isLineSumRegular A 1).2 hA
    rw [Fin.sum_univ_one] at hσ
    exact ⟨σ 0, hσ⟩

/-- Over `ℕ`, doubly stochastic matrices are precisely the permutation matrices. -/
theorem mem_doublyStochastic_nat_iff_exists_permMatrix [Fintype X] [DecidableEq X]
    (A : Matrix X X ℕ) :
    A ∈ doublyStochastic ℕ X ↔ ∃ σ : Equiv.Perm X, A = σ.permMatrix ℕ := by
  rw [mem_doublyStochastic_iff_isLineSumRegular, exists_permMatrix_eq_iff_isLineSumRegular_one]
  exact and_iff_right fun _ _ ↦ Nat.zero_le _

/-- Every nonnegative integer matrix `A : Matrix X X ℕ` with all row and column sums at most `k`
is entrywise dominated by a `k`-line-sum regular matrix `B : Matrix X X ℕ`. -/
theorem exists_isLineSumRegular_le_of_sum_le [Fintype X]
    (A : Matrix X X ℕ) (k : ℕ)
    (hrow : ∀ i : X, ∑ j : X, A i j ≤ k)
    (hcol : ∀ j : X, ∑ i : X, A i j ≤ k) :
    ∃ B : Matrix X X ℕ, (∀ i j : X, A i j ≤ B i j) ∧ B.IsLineSumRegular k := by
  classical
  have hle_tot : ∑ i : X, ∑ j : X, A i j ≤ Fintype.card X * k := by
    calc
      ∑ i : X, ∑ j : X, A i j ≤ ∑ _ : X, k := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = Fintype.card X * k := by simp
  set d : ℕ := Fintype.card X * k - ∑ i : X, ∑ j : X, A i j with hd
  clear_value d
  induction d generalizing A with
  | zero =>
    have hsum_row : ∑ i : X, ∑ j : X, A i j = ∑ _ : X, k := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      omega
    have hsum_col : ∑ j : X, ∑ i : X, A i j = ∑ _ : X, k := by
      rw [Finset.sum_comm]
      exact hsum_row
    have hrow' : ∀ i : X, ∑ j : X, A i j = k := fun i ↦
      (Finset.sum_eq_sum_iff_of_le (fun a _ ↦ hrow a)).1 hsum_row i (Finset.mem_univ i)
    have hcol' : ∀ j : X, ∑ i : X, A i j = k := fun j ↦
      (Finset.sum_eq_sum_iff_of_le (fun a _ ↦ hcol a)).1 hsum_col j (Finset.mem_univ j)
    exact ⟨A, fun _ _ ↦ le_rfl, hrow', hcol'⟩
  | succ d ih =>
    have hlt_row : ∑ i : X, ∑ j : X, A i j < ∑ _ : X, k := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      omega
    have hlt_col : ∑ j : X, ∑ i : X, A i j < ∑ _ : X, k := by
      rw [Finset.sum_comm]
      exact hlt_row
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_lt_of_sum_lt hlt_row
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_lt_of_sum_lt hlt_col
    let A' : Matrix X X ℕ :=
      Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then A i j + 1 else A i j
    have hAA' : ∀ i j : X, A i j ≤ A' i j := fun i j ↦ by
      simp only [A', Matrix.of_apply]
      split_ifs <;> omega
    have hrow' : ∀ i : X, ∑ j : X, A' i j ≤ k := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hsum : ∑ j : X, A' i j = (∑ j : X, A i j) + 1 := by
          simp only [A', Matrix.of_apply, true_and]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase Finset.univ (A i) (Finset.mem_univ j₀)]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ Finset.univ.erase j₀, (if x = j₀ then A i x + 1 else A i x) =
              ∑ x ∈ Finset.univ.erase j₀, A i x := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)
          rw [hrest]
          omega
        omega
      · have hsum : ∑ j : X, A' i j = ∑ j : X, A i j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [A', hi]
        rw [hsum]
        exact hrow i
    have hcol' : ∀ j : X, ∑ i : X, A' i j ≤ k := by
      intro j
      by_cases hj : j = j₀
      · subst hj
        have hsum : ∑ i : X, A' i j = (∑ i : X, A i j) + 1 := by
          simp only [A', Matrix.of_apply, and_true]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ (fun i ↦ A i j) (Finset.mem_univ i₀)]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ Finset.univ.erase i₀, (if x = i₀ then A x j + 1 else A x j) =
              ∑ x ∈ Finset.univ.erase i₀, A x j := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)
          rw [hrest]
          omega
        omega
      · have hsum : ∑ i : X, A' i j = ∑ i : X, A i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [A', hj]
        rw [hsum]
        exact hcol j
    have htot' : ∑ i : X, ∑ j : X, A' i j = (∑ i : X, ∑ j : X, A i j) + 1 := by
      have hrow_i₀ : ∑ j : X, A' i₀ j = (∑ j : X, A i₀ j) + 1 := by
        simp only [A', Matrix.of_apply, true_and]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase Finset.univ (A i₀) (Finset.mem_univ j₀)]
        simp only [↓reduceIte]
        have hrest : ∑ x ∈ Finset.univ.erase j₀, (if x = j₀ then A i₀ x + 1 else A i₀ x) =
            ∑ x ∈ Finset.univ.erase j₀, A i₀ x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)
        rw [hrest]
        omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : X, A i j) (Finset.mem_univ i₀),
        hrow_i₀]
      have hrest : ∑ x ∈ Finset.univ.erase i₀, ∑ j : X, A' x j =
          ∑ x ∈ Finset.univ.erase i₀, ∑ j : X, A x j := by
        refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [A', Finset.ne_of_mem_erase hx]
      rw [hrest]
      omega
    have hle_tot' : ∑ i : X, ∑ j : X, A' i j ≤ Fintype.card X * k := by omega
    have hd' : d = Fintype.card X * k - ∑ i : X, ∑ j : X, A' i j := by omega
    obtain ⟨B, hA'B, hB⟩ := ih A' hrow' hcol' hle_tot' hd'
    exact ⟨B, fun i j ↦ (hAA' i j).trans (hA'B i j), hB⟩

/-- **Subregular domination by permutation matrices**: every `A : Matrix X X ℕ` with all row and
column sums at most `k` is entrywise bounded by a sum of `k` permutation matrices. -/
theorem exists_le_sum_permMatrix_of_sum_le [Fintype X] [DecidableEq X]
    (A : Matrix X X ℕ) (k : ℕ)
    (hrow : ∀ i : X, ∑ j : X, A i j ≤ k)
    (hcol : ∀ j : X, ∑ i : X, A i j ≤ k) :
    ∃ σ : Fin k → Equiv.Perm X, ∀ i j : X, A i j ≤ (∑ r : Fin k, (σ r).permMatrix ℕ) i j := by
  obtain ⟨B, hAB, hB⟩ := exists_isLineSumRegular_le_of_sum_le A k hrow hcol
  obtain ⟨σ, rfl⟩ := (exists_eq_sum_permMatrix_iff_isLineSumRegular B k).2 hB
  exact ⟨σ, hAB⟩

/-- Scalar-transported König decomposition: if `A : Matrix X X ℕ` satisfies `A.IsLineSumRegular k`,
then over any additive commutative monoid with `1`, `A.map Nat.cast` decomposes as the sum of
`k` permutation matrices over `R`. -/
theorem exists_eq_sum_permMatrix_map_of_isLineSumRegular [Fintype X] [DecidableEq X]
    {R : Type*} [AddCommMonoidWithOne R] {A : Matrix X X ℕ} {k : ℕ}
    (hA : A.IsLineSumRegular k) :
    ∃ σ : Fin k → Equiv.Perm X,
      A.map (Nat.cast : ℕ → R) = ∑ r : Fin k, (σ r).permMatrix R := by
  obtain ⟨σ, hσ⟩ := (exists_eq_sum_permMatrix_iff_isLineSumRegular A k).2 hA
  refine ⟨σ, ?_⟩
  ext i j
  have hij : A i j = #{r : Fin k | σ r i = j} := by
    have h' := congrFun (congrFun hσ i) j
    simpa only [sum_permMatrix_apply_nat] using h'
  rw [Matrix.map_apply, hij, sum_permMatrix_apply]

/-- Uniform scalar-scaled König decomposition: if `A : Matrix X X ℕ` satisfies
`A.IsLineSumRegular k`, then over any division semiring `R` with `(k : R) ≠ 0`,
`(k : R)⁻¹ • A.map Nat.cast` is a uniform average of `k` permutation matrices whose weights sum
to `1`. -/
theorem exists_eq_sum_permMatrix_smul_of_isLineSumRegular [Fintype X] [DecidableEq X]
    {R : Type*} [DivisionSemiring R] {A : Matrix X X ℕ} {k : ℕ}
    (hA : A.IsLineSumRegular k) (hk : (k : R) ≠ 0) :
    ∃ σ : Fin k → Equiv.Perm X,
      (∑ _ : Fin k, (k : R)⁻¹) = 1 ∧
        (k : R)⁻¹ • A.map (Nat.cast : ℕ → R) =
          ∑ r : Fin k, (k : R)⁻¹ • (σ r).permMatrix R := by
  obtain ⟨σ, hσ⟩ := exists_eq_sum_permMatrix_map_of_isLineSumRegular (R := R) hA
  refine ⟨σ, ?_, ?_⟩
  · simp [mul_inv_cancel₀ hk]
  · rw [hσ, Finset.smul_sum]

end KoenigDecomposition

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` and `Fin 2 × Fin 3` -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 2`: the `3`-line-sum regular matrix with diagonal `2`
and off-diagonal `1` decomposes as a sum of `3` permutation matrices (explicitly `1 + 1 + swap`). -/
theorem exists_eq_sum_permMatrix_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℕ,
      A.IsLineSumRegular 3 ∧ A 0 0 = 2 ∧
      ∃ σ : Fin 3 → Equiv.Perm (Fin 2), A = ∑ r : Fin 3, (σ r).permMatrix ℕ := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hA : A.IsLineSumRegular 3 := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩ <;>
      [fin_cases i; fin_cases j] <;> simp [A, Fin.sum_univ_two]
  have h00 : A 0 0 = 2 := by simp [A]
  let σ : Fin 3 → Equiv.Perm (Fin 2) := fun r ↦ if r.val = 2 then Equiv.swap 0 1 else 1
  have hdec : A = ∑ r : Fin 3, (σ r).permMatrix ℕ := by
    ext i j
    rw [sum_permMatrix_apply_nat]
    fin_cases i <;> fin_cases j <;> dsimp [A, σ] <;> decide
  exact ⟨A, hA, h00, σ, hdec⟩

/-- Negative sharpness witness on `Fin 2`: a nonnegative integer matrix with unequal row sums
`3 ≠ 2` cannot equal a sum of `k` permutation matrices for any `k : ℕ`. -/
theorem not_exists_eq_sum_permMatrix_unequal_row_fin_two :
    ∃ B : Matrix (Fin 2) (Fin 2) ℕ,
      (∑ j : Fin 2, B 0 j = 3) ∧ (∑ j : Fin 2, B 1 j = 2) ∧
      ∀ k : ℕ, ¬ ∃ σ : Fin k → Equiv.Perm (Fin 2), B = ∑ r : Fin k, (σ r).permMatrix ℕ := by
  let B : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1
  refine ⟨B, ?_, ?_, fun k h ↦ ?_⟩
  · simp [B]
  · simp [B]
  · rw [exists_eq_sum_permMatrix_iff] at h
    have h0 : (3 : ℕ) = k := by simpa [B, Fin.sum_univ_two] using h.1 0
    have h1 : (2 : ℕ) = k := by simpa [B, Fin.sum_univ_two] using h.1 1
    omega

/-- Negative sharpness witness on `Fin 2`: a nonnegative integer matrix whose row sums all equal
`2` yet whose column sums are `4 ≠ 0` cannot equal a sum of `k` permutation matrices for any
`k : ℕ`, showing the column-sum hypothesis is indispensable. -/
theorem not_exists_eq_sum_permMatrix_row_regular_col_unequal_fin_two :
    ∃ C : Matrix (Fin 2) (Fin 2) ℕ,
      (∀ i : Fin 2, ∑ j : Fin 2, C i j = 2) ∧
      (∑ i : Fin 2, C i 0 = 4) ∧ (∑ i : Fin 2, C i 1 = 0) ∧
      ∀ k : ℕ, ¬ ∃ σ : Fin k → Equiv.Perm (Fin 2), C = ∑ r : Fin k, (σ r).permMatrix ℕ := by
  let C : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then 2 else 0
  refine ⟨C, fun i ↦ ?_, ?_, ?_, fun k h ↦ ?_⟩
  · fin_cases i <;> simp [C]
  · simp [C]
  · simp [C]
  · rw [exists_eq_sum_permMatrix_iff] at h
    have h0 : (4 : ℕ) = k := by simpa [C, Fin.sum_univ_two] using h.2 0
    have h1 : (0 : ℕ) = k := by simpa [C, Fin.sum_univ_two] using h.2 1
    omega

/-- Rectangular `k = 0` non-vacuity witness on `Fin 2 × Fin 3`: the zero matrix is `0`-line-sum
regular and decomposes as the empty sum over `Fin 0` even though `Fin 2` and `Fin 3` have unequal
cardinalities. -/
theorem exists_eq_sum_toPEquiv_toMatrix_zero_fin_two_three :
    (0 : Matrix (Fin 2) (Fin 3) ℕ).IsLineSumRegular 0 ∧
      ∃ σ : Fin 0 → Fin 2 ≃ Fin 3,
        (0 : Matrix (Fin 2) (Fin 3) ℕ) = ∑ r : Fin 0, (σ r).toPEquiv.toMatrix :=
  ⟨isLineSumRegular_zero, (exists_eq_sum_toPEquiv_toMatrix_iff_isLineSumRegular _ 0).2
    isLineSumRegular_zero⟩

/-- Rectangular `k ≠ 0` sharpness witness on `Fin 2 × Fin 3`: no `2 × 3` nonnegative integer
matrix is `k`-line-sum regular for any `k ≠ 0`. -/
theorem not_isLineSumRegular_pos_fin_two_three (A : Matrix (Fin 2) (Fin 3) ℕ)
    {k : ℕ} (hk : k ≠ 0) :
    ¬ A.IsLineSumRegular k := fun hA ↦ by
  have hcard := hA.card_eq_of_ne_zero hk
  simp at hcard

end Witnesses

end Matrix
