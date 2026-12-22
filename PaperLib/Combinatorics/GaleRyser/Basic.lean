/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Combinatorics.StructuralDecomposition.SudokuPermMatrix

/-!
# Line Sums, Conjugate Tuples, Ferrers Matrices, and Discrete Majorization

Reusable combinatorial matrix infrastructure underlying the Gale--Ryser theorem on `{0, 1}`-valued
matrices with prescribed row and column sums:

1. **Row and column sums (`Matrix.rowSum`, `Matrix.colSum`)**: basic algebraic, transpose, and
   permutation-invariance API on general `Matrix α β R` (`[AddCommMonoid R]`), plus `{0, 1}`-matrix
   cardinality bounds over `ℕ`.
2. **Monotone line sums (`Matrix.IsMonotoneLineSum`, `Matrix.monotoneSubmatrix`)**: nonincreasing
   row and column sums (`Antitone A.rowSum ∧ Antitone A.colSum`), canonical row/column sorting
   permutations via `Tuple.sortDesc`, and existence of a monotone-line-sum permutation for every
   matrix over a linearly ordered additive commutative monoid.
3. **Conjugate tuples and Ferrers matrices (`Matrix.conjugateTuple`, `Matrix.ferrersMatrix`)**:
   the conjugate partition tuple $c^*_i = |\{j : i < c_j\}|$ and its canonical `{0, 1}` Ferrers
   matrix, involutivity $(c^*)^* = c$ for antitone bounded $c$, the prefix-sum identity
   $\sum_{i < k} c^*_i = \sum_j \min(k, c_j)$, and the necessity subset-sum inequality for any
   `{0, 1}`-valued matrix.
4. **Discrete majorization (`Matrix.NatMajorizedBy`) and bridge to `TauCeti.MajorizedBy`**:
   discrete majorization on `Fin m → ℕ`, antitone characterization, equivalence with real
   majorization `TauCeti.MajorizedBy`, necessity half of Gale--Ryser, and nontrivial witnesses.

## Main declarations

* `Matrix.rowSum`, `Matrix.colSum`, `Matrix.sum_rowSum_eq_sum_colSum`,
  `Matrix.isZeroOneValued_nat_iff_le_one`, `Matrix.IsZeroOneValued.rowSum_le_card`,
  `Matrix.IsZeroOneValued.colSum_le_card`
* `Matrix.IsMonotoneLineSum`, `Matrix.monotonePermRows`, `Matrix.monotonePermCols`,
  `Matrix.monotoneSubmatrix`, `Matrix.isMonotoneLineSum_monotoneSubmatrix`,
  `Matrix.IsZeroOneValued.monotoneSubmatrix`, `Matrix.exists_perm_submatrix_isMonotoneLineSum`
* `Matrix.conjugateTuple`, `Matrix.ferrersMatrix`, `Matrix.antitone_conjugateTuple`,
  `Matrix.conjugateTuple_le`, `Matrix.conjugateTuple_comp_perm`,
  `Matrix.isZeroOneValued_ferrersMatrix`, `Matrix.rowSum_ferrersMatrix`,
  `Matrix.colSum_ferrersMatrix`, `Matrix.sum_conjugateTuple`,
  `Matrix.prefixSum_conjugateTuple_eq_sum_min`, `Matrix.conjugateTuple_conjugateTuple`,
  `Matrix.sum_rowSum_le_prefixSum_conjugateTuple`
* `Matrix.NatMajorizedBy`, `Matrix.natMajorizedBy_iff_of_antitone`,
  `Matrix.natMajorizedBy_iff_real_majorizedBy`,
  `Matrix.IsZeroOneValued.natMajorizedBy_conjugateTuple`,
  `Matrix.exists_isMonotoneLineSum_fin2`, `Matrix.exists_not_isMonotoneLineSum_fin2`,
  `Matrix.exists_natMajorizedBy_fin3`, `Matrix.exists_not_natMajorizedBy_same_sum_fin3`
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Row sums, column sums, and zero-one bounds -/

section LineSums

variable {α β α' β' R : Type*}

/-- The row-sum vector of a matrix `A : Matrix α β R`, given by `A.rowSum i = ∑ j, A i j`. -/
def rowSum [Fintype β] [AddCommMonoid R] (A : Matrix α β R) (i : α) : R :=
  ∑ j, A i j

/-- The column-sum vector of a matrix `A : Matrix α β R`, given by `A.colSum j = ∑ i, A i j`. -/
def colSum [Fintype α] [AddCommMonoid R] (A : Matrix α β R) (j : β) : R :=
  ∑ i, A i j

lemma rowSum_def [Fintype β] [AddCommMonoid R] (A : Matrix α β R) :
    A.rowSum = fun i ↦ ∑ j, A i j := rfl

lemma colSum_def [Fintype α] [AddCommMonoid R] (A : Matrix α β R) :
    A.colSum = fun j ↦ ∑ i, A i j := rfl

lemma rowSum_apply [Fintype β] [AddCommMonoid R] (A : Matrix α β R) (i : α) :
    A.rowSum i = ∑ j, A i j := rfl

lemma colSum_apply [Fintype α] [AddCommMonoid R] (A : Matrix α β R) (j : β) :
    A.colSum j = ∑ i, A i j := rfl

@[simp, grind =] lemma rowSum_zero [Fintype β] [AddCommMonoid R] :
    (0 : Matrix α β R).rowSum = 0 := by ext i; simp [rowSum_apply]

@[simp, grind =] lemma colSum_zero [Fintype α] [AddCommMonoid R] :
    (0 : Matrix α β R).colSum = 0 := by ext j; simp [colSum_apply]

@[simp, grind =] lemma rowSum_add [Fintype β] [AddCommMonoid R] (A B : Matrix α β R) :
    (A + B).rowSum = A.rowSum + B.rowSum := by ext i; simp [rowSum_apply, sum_add_distrib]

@[simp, grind =] lemma colSum_add [Fintype α] [AddCommMonoid R] (A B : Matrix α β R) :
    (A + B).colSum = A.colSum + B.colSum := by ext j; simp [colSum_apply, sum_add_distrib]

@[simp, grind =] lemma rowSum_transpose [Fintype α] [AddCommMonoid R] (A : Matrix α β R) :
    Aᵀ.rowSum = A.colSum := rfl

@[simp, grind =] lemma colSum_transpose [Fintype β] [AddCommMonoid R] (A : Matrix α β R) :
    Aᵀ.colSum = A.rowSum := rfl

@[simp, grind =] lemma rowSum_submatrix_equiv [Fintype β] [Fintype β'] [AddCommMonoid R]
    (A : Matrix α β R) (σ : α' → α) (τ : β' ≃ β) (i : α') :
    (A.submatrix σ τ).rowSum i = A.rowSum (σ i) := by
  simpa [rowSum_apply, submatrix_apply] using Equiv.sum_comp τ (fun j ↦ A (σ i) j)

@[simp, grind =] lemma colSum_submatrix_equiv [Fintype α] [Fintype α'] [AddCommMonoid R]
    (A : Matrix α β R) (σ : α' ≃ α) (τ : β' → β) (j : β') :
    (A.submatrix σ τ).colSum j = A.colSum (τ j) := by
  simpa [colSum_apply, submatrix_apply] using Equiv.sum_comp σ (fun i ↦ A i (τ j))

/-- The sum of all row sums equals the sum of all column sums. -/
theorem sum_rowSum_eq_sum_colSum [Fintype α] [Fintype β] [AddCommMonoid R] (A : Matrix α β R) :
    ∑ i, A.rowSum i = ∑ j, A.colSum j := by
  simp only [rowSum_apply, colSum_apply]; exact Finset.sum_comm

/-- A `ℕ`-valued matrix is `{0, 1}`-valued if and only if every entry is at most `1`. -/
theorem isZeroOneValued_nat_iff_le_one (A : Matrix α β ℕ) :
    A.IsZeroOneValued ↔ ∀ i j, A i j ≤ 1 := by
  simp only [isZeroOneValued_iff]
  exact ⟨fun h i j ↦ by rcases h i j with h0 | h1 <;> omega, fun h i j ↦ by have := h i j; omega⟩

/-- Every row sum of a `{0, 1}`-valued `ℕ`-matrix is at most the number of columns. -/
theorem IsZeroOneValued.rowSum_le_card [Fintype β] {A : Matrix α β ℕ}
    (hA : A.IsZeroOneValued) (i : α) : A.rowSum i ≤ Fintype.card β := by
  rw [rowSum_apply]
  calc ∑ j, A i j ≤ ∑ _j : β, 1 :=
        sum_le_sum fun j _ ↦ (isZeroOneValued_nat_iff_le_one A).mp hA i j
    _ = Fintype.card β := by simp

/-- Every column sum of a `{0, 1}`-valued `ℕ`-matrix is at most the number of rows. -/
theorem IsZeroOneValued.colSum_le_card [Fintype α] {A : Matrix α β ℕ}
    (hA : A.IsZeroOneValued) (j : β) : A.colSum j ≤ Fintype.card α := by
  have hAT : Aᵀ.IsZeroOneValued := fun i k ↦ hA k i
  simpa only [rowSum_transpose] using hAT.rowSum_le_card j

end LineSums

/-! ### 2. Monotone line-sum matrices -/

section MonotoneLineSum

variable {m n : ℕ} {R : Type*}

/-- A matrix `A : Matrix (Fin m) (Fin n) R` has *monotone line sums* if both its row-sum vector
and its column-sum vector are antitone (nonincreasing). -/
def IsMonotoneLineSum [AddCommMonoid R] [Preorder R] (A : Matrix (Fin m) (Fin n) R) : Prop :=
  Antitone A.rowSum ∧ Antitone A.colSum

lemma isMonotoneLineSum_def [AddCommMonoid R] [Preorder R] (A : Matrix (Fin m) (Fin n) R) :
    A.IsMonotoneLineSum ↔ Antitone A.rowSum ∧ Antitone A.colSum := Iff.rfl

@[simp, grind =] lemma isMonotoneLineSum_iff [AddCommMonoid R] [Preorder R]
    (A : Matrix (Fin m) (Fin n) R) :
    A.IsMonotoneLineSum ↔ Antitone A.rowSum ∧ Antitone A.colSum := Iff.rfl

/-- Transposition preserves the monotone line-sum property. -/
theorem isMonotoneLineSum_transpose_iff [AddCommMonoid R] [Preorder R]
    (A : Matrix (Fin m) (Fin n) R) : Aᵀ.IsMonotoneLineSum ↔ A.IsMonotoneLineSum := by
  simp [isMonotoneLineSum_iff, and_comm]

/-- Canonical row permutation sorting the row sums of `A` into nonincreasing order. -/
noncomputable def monotonePermRows [AddCommMonoid R] [LinearOrder R]
    (A : Matrix (Fin m) (Fin n) R) : Equiv.Perm (Fin m) :=
  Tuple.sortDesc A.rowSum

/-- Canonical column permutation sorting the column sums of `A` into nonincreasing order. -/
noncomputable def monotonePermCols [AddCommMonoid R] [LinearOrder R]
    (A : Matrix (Fin m) (Fin n) R) : Equiv.Perm (Fin n) :=
  Tuple.sortDesc A.colSum

/-- The row- and column-permuted submatrix of `A` with nonincreasing row and column sums. -/
noncomputable def monotoneSubmatrix [AddCommMonoid R] [LinearOrder R]
    (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  A.submatrix A.monotonePermRows A.monotonePermCols

lemma monotonePermRows_def [AddCommMonoid R] [LinearOrder R] (A : Matrix (Fin m) (Fin n) R) :
    A.monotonePermRows = Tuple.sortDesc A.rowSum := rfl

lemma monotonePermCols_def [AddCommMonoid R] [LinearOrder R] (A : Matrix (Fin m) (Fin n) R) :
    A.monotonePermCols = Tuple.sortDesc A.colSum := rfl

lemma monotoneSubmatrix_def [AddCommMonoid R] [LinearOrder R] (A : Matrix (Fin m) (Fin n) R) :
    A.monotoneSubmatrix = A.submatrix A.monotonePermRows A.monotonePermCols := rfl

@[simp, grind =] lemma monotoneSubmatrix_apply [AddCommMonoid R] [LinearOrder R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    A.monotoneSubmatrix i j = A (A.monotonePermRows i) (A.monotonePermCols j) := rfl

@[simp, grind =] lemma rowSum_monotoneSubmatrix [AddCommMonoid R] [LinearOrder R]
    (A : Matrix (Fin m) (Fin n) R) :
    A.monotoneSubmatrix.rowSum = A.rowSum ∘ A.monotonePermRows := by
  ext i; exact rowSum_submatrix_equiv A A.monotonePermRows A.monotonePermCols i

@[simp, grind =] lemma colSum_monotoneSubmatrix [AddCommMonoid R] [LinearOrder R]
    (A : Matrix (Fin m) (Fin n) R) :
    A.monotoneSubmatrix.colSum = A.colSum ∘ A.monotonePermCols := by
  ext j; exact colSum_submatrix_equiv A A.monotonePermRows A.monotonePermCols j

/-- Permuting rows and columns by `monotonePermRows` and `monotonePermCols` yields a matrix with
monotone (nonincreasing) row and column sums. -/
theorem isMonotoneLineSum_monotoneSubmatrix [AddCommMonoid R] [LinearOrder R]
    (A : Matrix (Fin m) (Fin n) R) : A.monotoneSubmatrix.IsMonotoneLineSum := by
  rw [isMonotoneLineSum_iff, rowSum_monotoneSubmatrix, colSum_monotoneSubmatrix]
  exact ⟨Tuple.antitone_sortDesc A.rowSum, Tuple.antitone_sortDesc A.colSum⟩

/-- Sorting rows and columns into monotone line-sum order preserves `{0, 1}`-valuedness. -/
theorem IsZeroOneValued.monotoneSubmatrix [AddCommMonoid R] [One R] [LinearOrder R]
    {A : Matrix (Fin m) (Fin n) R} (hA : A.IsZeroOneValued) :
    A.monotoneSubmatrix.IsZeroOneValued :=
  hA.submatrix A.monotonePermRows A.monotonePermCols

/-- Every matrix over a linearly ordered additive commutative monoid admits row and column
permutations making its line sums monotone while preserving `{0, 1}`-valuedness. -/
theorem exists_perm_submatrix_isMonotoneLineSum [AddCommMonoid R] [One R] [LinearOrder R]
    (A : Matrix (Fin m) (Fin n) R) :
    ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      (A.submatrix σ τ).IsMonotoneLineSum ∧
        ((A.submatrix σ τ).IsZeroOneValued ↔ A.IsZeroOneValued) :=
  ⟨A.monotonePermRows, A.monotonePermCols, A.isMonotoneLineSum_monotoneSubmatrix,
    isZeroOneValued_submatrix_equiv_iff A.monotonePermRows A.monotonePermCols⟩

end MonotoneLineSum

/-! ### 3. Conjugate tuples and Ferrers matrices -/

section ConjugateFerrers

variable {m n : ℕ}

/-- The conjugate tuple `c* : Fin m → ℕ` of `c : Fin n → ℕ`, whose `i`-th entry counts the
coordinates of `c` strictly exceeding `i`. -/
def conjugateTuple (m : ℕ) (c : Fin n → ℕ) : Fin m → ℕ :=
  fun i ↦ (univ.filter fun j : Fin n ↦ i.val < c j).card

lemma conjugateTuple_def (m : ℕ) (c : Fin n → ℕ) :
    conjugateTuple m c = fun i ↦ (univ.filter fun j : Fin n ↦ i.val < c j).card := rfl

@[simp, grind =]
lemma conjugateTuple_apply (m : ℕ) (c : Fin n → ℕ) (i : Fin m) :
    conjugateTuple m c i = (univ.filter fun j : Fin n ↦ i.val < c j).card := rfl

/-- The canonical `m × n` `{0, 1}`-valued Ferrers matrix with `1` in the top `c j` rows of each
column `j`. -/
def ferrersMatrix (m : ℕ) (c : Fin n → ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if i.val < c j then 1 else 0

lemma ferrersMatrix_def (m : ℕ) (c : Fin n → ℕ) :
    ferrersMatrix m c = Matrix.of fun i j ↦ if i.val < c j then 1 else 0 := rfl

@[simp, grind =]
lemma ferrersMatrix_apply (m : ℕ) (c : Fin n → ℕ) (i : Fin m) (j : Fin n) :
    ferrersMatrix m c i j = if i.val < c j then 1 else 0 := rfl

/-- The conjugate tuple `conjugateTuple m c` is always antitone (nonincreasing). -/
theorem antitone_conjugateTuple (m : ℕ) (c : Fin n → ℕ) : Antitone (conjugateTuple m c) := by
  intro i₁ i₂ hle
  refine card_le_card fun j hj ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact lt_of_le_of_lt hle hj

/-- Every entry of `conjugateTuple m c` is at most the length `n` of `c`. -/
theorem conjugateTuple_le (m : ℕ) (c : Fin n → ℕ) (i : Fin m) : conjugateTuple m c i ≤ n := by
  simpa only [conjugateTuple_apply, Fintype.card_fin] using
    card_le_univ (univ.filter fun j : Fin n ↦ i.val < c j)

/-- The conjugate tuple is invariant under permutations of `c`. -/
@[simp, grind =]
theorem conjugateTuple_comp_perm (m : ℕ) (c : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    conjugateTuple m (c ∘ σ) = conjugateTuple m c := by
  ext i
  exact card_equiv σ fun j ↦ by simp

/-- Every Ferrers matrix is `{0, 1}`-valued. -/
theorem isZeroOneValued_ferrersMatrix (m : ℕ) (c : Fin n → ℕ) :
    (ferrersMatrix m c).IsZeroOneValued := by
  intro i j
  simp only [ferrersMatrix_apply]
  split_ifs <;> simp

/-- The row sums of the Ferrers matrix `ferrersMatrix m c` equal `conjugateTuple m c`. -/
@[simp, grind =]
theorem rowSum_ferrersMatrix (m : ℕ) (c : Fin n → ℕ) :
    (ferrersMatrix m c).rowSum = conjugateTuple m c := by
  ext i
  simp [rowSum_apply, ferrersMatrix_apply, conjugateTuple_apply]

private lemma card_filter_fin_lt (m k : ℕ) :
    (univ.filter fun i : Fin m ↦ i.val < k).card = min m k := by
  have hbij : (univ.filter fun i : Fin m ↦ i.val < k) =
      univ.map (Fin.castLEEmb (min_le_left m k)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩, rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ (Nat.lt_min.mp j.isLt).2⟩
  rw [hbij, card_map, card_fin]

/-- The `j`-th column sum of `ferrersMatrix m c` equals `min m (c j)`. -/
@[simp, grind =]
theorem colSum_ferrersMatrix_apply (m : ℕ) (c : Fin n → ℕ) (j : Fin n) :
    (ferrersMatrix m c).colSum j = min m (c j) := by
  simp [colSum_apply, ferrersMatrix_apply, card_filter_fin_lt]

/-- When every entry of `c` is at most `m`, the column sums of `ferrersMatrix m c` recover `c`. -/
theorem colSum_ferrersMatrix {c : Fin n → ℕ} (hc : ∀ j, c j ≤ m) :
    (ferrersMatrix m c).colSum = c := by
  ext j
  rw [colSum_ferrersMatrix_apply, min_eq_right (hc j)]

/-- When every entry of `c` is at most `m`, the total sum of `conjugateTuple m c` equals
the total sum of `c`. -/
theorem sum_conjugateTuple {c : Fin n → ℕ} (hc : ∀ j, c j ≤ m) :
    ∑ i : Fin m, conjugateTuple m c i = ∑ j : Fin n, c j := by
  rw [← rowSum_ferrersMatrix m c, sum_rowSum_eq_sum_colSum, colSum_ferrersMatrix hc]

/-- For every `k ≤ m`, the `k`-th prefix sum of `conjugateTuple m c` equals `∑ j, min k (c j)`. -/
theorem prefixSum_conjugateTuple_eq_sum_min (c : Fin n → ℕ) {k : ℕ} (hk : k ≤ m) :
    TauCeti.prefixSum k (conjugateTuple m c) = ∑ j : Fin n, min k (c j) := by
  rw [TauCeti.prefixSum_def]
  have hrow : ∀ i : Fin m, conjugateTuple m c i = ∑ j : Fin n, if i.val < c j then 1 else 0 := by
    intro i; simp [conjugateTuple_apply]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_boole, Nat.cast_id, filter_filter]
  have hset : (univ.filter fun i : Fin m ↦ i.val < k ∧ i.val < c j) =
      univ.filter fun i : Fin m ↦ i.val < min k (c j) := by
    ext i; simp
  rw [hset, card_filter_fin_lt, min_eq_right ((min_le_left k (c j)).trans hk)]

/-- Peeling off the last coordinate of `c : Fin (n + 1) → ℕ` in `conjugateTuple`. -/
theorem conjugateTuple_succ (m : ℕ) (c : Fin (n + 1) → ℕ) (i : Fin m) :
    conjugateTuple m c i =
      conjugateTuple m (Fin.init c) i + if i.val < c (Fin.last n) then 1 else 0 := by
  have hsum : conjugateTuple m c i = ∑ j : Fin (n + 1), if i.val < c j then 1 else 0 := by
    simp [conjugateTuple_apply]
  rw [hsum, Fin.sum_univ_castSucc]
  simp [conjugateTuple_apply, Fin.init_def]

/-- Peeling off the last coordinate of `c : Fin (n + 1) → ℕ` in prefix sums of `conjugateTuple`. -/
theorem prefixSum_conjugateTuple_succ (c : Fin (n + 1) → ℕ) {k : ℕ} (hk : k ≤ m) :
    TauCeti.prefixSum k (conjugateTuple m c) =
      TauCeti.prefixSum k (conjugateTuple m (Fin.init c)) + min k (c (Fin.last n)) := by
  rw [prefixSum_conjugateTuple_eq_sum_min c hk,
    prefixSum_conjugateTuple_eq_sum_min (Fin.init c) hk, Fin.sum_univ_castSucc]
  rfl

/-- Conjugation is an involution on antitone tuples bounded by `m`. -/
theorem conjugateTuple_conjugateTuple {c : Fin n → ℕ} (hc_anti : Antitone c)
    (hc_le : ∀ j, c j ≤ m) : conjugateTuple n (conjugateTuple m c) = c := by
  ext j
  rw [conjugateTuple_apply]
  have hfilt : (univ.filter fun i : Fin m ↦ j.val < conjugateTuple m c i) =
      univ.filter fun i : Fin m ↦ i.val < c j := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [conjugateTuple_apply]
    exact Tuple.lt_card_gt_iff_apply_gt_of_antitone hc_anti
  rw [hfilt, card_filter_fin_lt, min_eq_right (hc_le j)]

/-- For any `{0, 1}`-valued matrix `A` and any subset `I` of rows, the sum of row sums over `I`
is bounded above by the `|I|`-th prefix sum of the conjugate of `A.colSum`. -/
theorem sum_rowSum_le_prefixSum_conjugateTuple {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) (I : Finset (Fin m)) :
    ∑ i ∈ I, A.rowSum i ≤ TauCeti.prefixSum I.card (conjugateTuple m A.colSum) := by
  have hI : I.card ≤ m := by simpa using card_le_univ I
  rw [prefixSum_conjugateTuple_eq_sum_min A.colSum hI]
  simp only [rowSum_apply]
  rw [Finset.sum_comm (f := fun i j ↦ A i j)]
  refine sum_le_sum fun j _ ↦ le_min ?_ ?_
  · calc ∑ i ∈ I, A i j ≤ ∑ _i ∈ I, 1 :=
          sum_le_sum fun i _ ↦ (isZeroOneValued_nat_iff_le_one A).mp hA i j
      _ = I.card := by simp
  · rw [colSum_apply]
    exact sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

end ConjugateFerrers

/-! ### 4. Discrete majorization on `Fin m → ℕ` and bridge to `TauCeti.MajorizedBy` -/

section NatMajorization

variable {m n : ℕ}

/-- Discrete majorization `r ≺ s` on `Fin m → ℕ`: for every `k ≤ m`, the sum of the `k` largest
entries of `r` is at most the sum of the `k` largest entries of `s`, with equality of total sums. -/
def NatMajorizedBy (r s : Fin m → ℕ) : Prop :=
  (∀ k ≤ m, TauCeti.prefixSum k (r ∘ Tuple.sortDesc r) ≤
      TauCeti.prefixSum k (s ∘ Tuple.sortDesc s)) ∧
    ∑ i, r i = ∑ i, s i

lemma natMajorizedBy_def (r s : Fin m → ℕ) :
    NatMajorizedBy r s ↔
      (∀ k ≤ m, TauCeti.prefixSum k (r ∘ Tuple.sortDesc r) ≤
          TauCeti.prefixSum k (s ∘ Tuple.sortDesc s)) ∧
        ∑ i, r i = ∑ i, s i := Iff.rfl

@[simp, grind =]
lemma natMajorizedBy_iff (r s : Fin m → ℕ) :
    NatMajorizedBy r s ↔
      (∀ k ≤ m, TauCeti.prefixSum k (r ∘ Tuple.sortDesc r) ≤
          TauCeti.prefixSum k (s ∘ Tuple.sortDesc s)) ∧
        ∑ i, r i = ∑ i, s i := Iff.rfl

namespace NatMajorizedBy

/-- Discrete majorization is reflexive. -/
theorem refl (r : Fin m → ℕ) : NatMajorizedBy r r :=
  ⟨fun _ _ ↦ le_rfl, rfl⟩

/-- Discrete majorization is transitive. -/
@[trans]
theorem trans {r s t : Fin m → ℕ} (hrs : NatMajorizedBy r s) (hst : NatMajorizedBy s t) :
    NatMajorizedBy r t :=
  ⟨fun k hk ↦ (hrs.1 k hk).trans (hst.1 k hk), hrs.2.trans hst.2⟩

/-- Discretely majorized tuples have equal total sums. -/
theorem sum_eq {r s : Fin m → ℕ} (h : NatMajorizedBy r s) : ∑ i, r i = ∑ i, s i := h.2

end NatMajorizedBy

/-- Permuting coordinates of the left tuple preserves discrete majorization. -/
theorem natMajorizedBy_comp_perm_left_iff (r s : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    NatMajorizedBy (r ∘ σ) s ↔ NatMajorizedBy r s := by
  simp only [natMajorizedBy_iff, Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc,
    Function.comp_apply, Equiv.sum_comp]

/-- Permuting coordinates of the right tuple preserves discrete majorization. -/
theorem natMajorizedBy_comp_perm_right_iff (r s : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    NatMajorizedBy r (s ∘ σ) ↔ NatMajorizedBy r s := by
  simp only [natMajorizedBy_iff, Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc,
    Function.comp_apply, Equiv.sum_comp]

/-- On antitone tuples, discrete majorization reduces directly to prefix-sum comparison without
re-sorting. -/
theorem natMajorizedBy_iff_of_antitone {r s : Fin m → ℕ} (hr : Antitone r) (hs : Antitone s) :
    NatMajorizedBy r s ↔
      (∀ k ≤ m, TauCeti.prefixSum k r ≤ TauCeti.prefixSum k s) ∧ ∑ i, r i = ∑ i, s i := by
  have hr' : r ∘ Tuple.sortDesc r = r := by
    rw [← TauCeti.decSort_eq_comp_sortDesc, TauCeti.decSort_eq_self_of_antitone hr]
  have hs' : s ∘ Tuple.sortDesc s = s := by
    rw [← TauCeti.decSort_eq_comp_sortDesc, TauCeti.decSort_eq_self_of_antitone hs]
  simp only [natMajorizedBy_iff, hr', hs']

/-- Bridge theorem: discrete majorization `NatMajorizedBy` on `Fin m → ℕ` is equivalent to
real majorization `TauCeti.MajorizedBy` on the cast tuples `Fin m → ℝ`. -/
theorem natMajorizedBy_iff_real_majorizedBy (r s : Fin m → ℕ) :
    NatMajorizedBy r s ↔
      TauCeti.MajorizedBy (fun i ↦ (r i : ℝ)) (fun i ↦ (s i : ℝ)) := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff, natMajorizedBy_iff]
  have hcast (u : Fin m → ℕ) (k : ℕ) :
      TauCeti.prefixSum k (TauCeti.decSort (fun i ↦ (u i : ℝ))) =
        ((TauCeti.prefixSum k (u ∘ Tuple.sortDesc u) : ℕ) : ℝ) := by
    have hsort : TauCeti.decSort (fun i ↦ (u i : ℝ)) =
        fun i ↦ ((u (Tuple.sortDesc u i) : ℕ) : ℝ) := by
      have h1 := TauCeti.decSort_comp_monotone (β := ℝ) Nat.mono_cast u
      rw [TauCeti.decSort_eq_comp_sortDesc u] at h1
      exact h1
    rw [hsort]
    exact (TauCeti.map_prefixSum (Nat.castAddMonoidHom ℝ) k (u ∘ Tuple.sortDesc u)).symm
  have hsum : (∑ i : Fin m, (r i : ℝ) = ∑ i : Fin m, (s i : ℝ)) ↔
      ∑ i : Fin m, r i = ∑ i : Fin m, s i := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj]
  rw [hsum]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h k
    rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort _),
      hcast r, hcast s, Nat.cast_le]
    exact h (min k m) (min_le_right k m)
  · intro h k _
    have hk := h k
    rwa [hcast r, hcast s, Nat.cast_le] at hk

/-- Necessity half of Gale--Ryser: the row-sum vector of any `{0, 1}`-valued matrix is discretely
majorized by the conjugate of its column-sum vector. -/
theorem IsZeroOneValued.natMajorizedBy_conjugateTuple {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) :
    NatMajorizedBy A.rowSum (conjugateTuple m A.colSum) := by
  have hcol : ∀ j, A.colSum j ≤ m := fun j ↦ by simpa using hA.colSum_le_card j
  have hsort_c : conjugateTuple m A.colSum ∘ Tuple.sortDesc (conjugateTuple m A.colSum) =
      conjugateTuple m A.colSum := by
    rw [← TauCeti.decSort_eq_comp_sortDesc,
      TauCeti.decSort_eq_self_of_antitone (antitone_conjugateTuple m A.colSum)]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [hsort_c]
    let I : Finset (Fin m) :=
      (univ.filter fun i : Fin m ↦ i.val < k).map (Tuple.sortDesc A.rowSum).toEmbedding
    have hIcard : I.card = k := by
      simp [I, card_filter_fin_lt, min_eq_right hk]
    have hIsum : ∑ i ∈ I, A.rowSum i =
        TauCeti.prefixSum k (A.rowSum ∘ Tuple.sortDesc A.rowSum) := by
      rw [TauCeti.prefixSum_def, sum_map]
      rfl
    simpa only [hIsum, hIcard] using sum_rowSum_le_prefixSum_conjugateTuple hA I
  · rw [sum_rowSum_eq_sum_colSum, sum_conjugateTuple hcol]

end NatMajorization

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness: there exists a `{0, 1}`-valued `2 × 2` matrix with monotone line sums. -/
theorem exists_isMonotoneLineSum_fin2 :
    ∃ A : Matrix (Fin 2) (Fin 2) ℕ, A.IsZeroOneValued ∧ A.IsMonotoneLineSum := by
  refine ⟨Matrix.of fun i j ↦ if i.val = 0 ∨ j.val = 0 then 1 else 0, ?_, ?_⟩
  · intro i j; simp only [of_apply]; split_ifs <;> simp
  · refine ⟨fun i₁ i₂ h ↦ ?_, fun j₁ j₂ h ↦ ?_⟩
    · fin_cases i₁ <;> fin_cases i₂ <;> simp_all [rowSum_apply]
    · fin_cases j₁ <;> fin_cases j₂ <;> simp_all [colSum_apply]

/-- Negative witness: there exists a `{0, 1}`-valued `2 × 2` matrix whose line sums are not
monotone. -/
theorem exists_not_isMonotoneLineSum_fin2 :
    ∃ A : Matrix (Fin 2) (Fin 2) ℕ, A.IsZeroOneValued ∧ ¬ A.IsMonotoneLineSum := by
  refine ⟨Matrix.of fun i j ↦ if i.val = 1 ∧ j.val = 1 then 1 else 0, ?_, ?_⟩
  · intro i j; simp only [of_apply]; split_ifs <;> simp
  · intro h
    have h01 : (Matrix.of fun i j : Fin 2 ↦ if i.val = 1 ∧ j.val = 1 then 1 else 0).rowSum 1 ≤
        (Matrix.of fun i j : Fin 2 ↦ if i.val = 1 ∧ j.val = 1 then 1 else 0).rowSum 0 :=
      h.1 (Fin.zero_le 1)
    simp [rowSum_apply] at h01

/-- Positive witness: `(2, 2, 1)` is discretely majorized by `(3, 2, 0)` on `Fin 3`. -/
theorem exists_natMajorizedBy_fin3 :
    ∃ r s : Fin 3 → ℕ, r ≠ s ∧ NatMajorizedBy r s := by
  refine ⟨![2, 2, 1], ![3, 2, 0], ?_, ?_⟩
  · intro h; have := congr_fun h 0; simp at this
  · have hr : Antitone (![2, 2, 1] : Fin 3 → ℕ) := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    have hs : Antitone (![3, 2, 0] : Fin 3 → ℕ) := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    rw [natMajorizedBy_iff_of_antitone hr hs]
    refine ⟨fun k hk ↦ ?_, by simp [Fin.sum_univ_three]⟩
    interval_cases k <;> simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three]

/-- Negative witness: `(3, 2, 0)` is not discretely majorized by `(3, 1, 1)` despite having the
same total sum `5`. -/
theorem exists_not_natMajorizedBy_same_sum_fin3 :
    ∃ r s : Fin 3 → ℕ, ∑ i, r i = ∑ i, s i ∧ ¬ NatMajorizedBy r s := by
  refine ⟨![3, 2, 0], ![3, 1, 1], by simp [Fin.sum_univ_three], ?_⟩
  have hr : Antitone (![3, 2, 0] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hs : Antitone (![3, 1, 1] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [natMajorizedBy_iff_of_antitone hr hs]
  intro h
  have h2 := h.1 2 (by omega)
  simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three] at h2

end Witnesses

end Matrix
