module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Equitable Bicoloring and Ghouila–Houri's Total Unimodularity Criterion

This module formalizes equitable row and column bicolorings of integer matrices and proves
Ghouila–Houri's characterization of totally unimodular integer matrices (Ghouila–Houri, 1962;
Schrijver, *Theory of Linear and Integer Programming*, 1986; Conforti, Cornuéjols, and Zambelli,
*Integer Programming*, 2014) under standard Lean axioms:

- **Equitable row and column bicolorings**: for an integer matrix `A : Matrix m n ℤ` and a finite
  row subset `I : Finset m`, `A.HasEquitableRowBicoloringOn I` asserts the existence of a
  `{0, ±1}` row signing `s : m → ℤ` supported on `I` (`s i ∈ {1, -1}` on `I` and `s i = 0` outside
  `I`) whose signed column sums satisfy `|∑ i ∈ I, s i * A i j| ≤ 1` for every column `j : n`.
  We prove equivalences with `{-1, 0, 1}` set membership, unrestricted `{±1}` signings on `I`,
  disjoint bipartitions `I = R ∪ B`, transpose duality with `Matrix.HasEquitableColBicoloringOn`,
  and submatrix restriction.
- **Ghouila–Houri sufficiency**: if every finite row subset `I : Finset m` of `A : Matrix m n ℤ`
  admits an equitable row bicoloring, then `A.IsTotallyUnimodular` over arbitrary index types
  `m` and `n`, proved by induction on minor size via adjugate columns and parity.
- **Ghouila–Houri necessity and full equivalence**: conversely, if `A : Matrix m n ℤ` is totally
  unimodular, then every `I : Finset m` admits an equitable row bicoloring over arbitrary index
  types `m` and `n`, proved on finite column sets via Hoffman–Kruskal integer-hull exactness on
  the half-integer vector `(1/2, ..., 1/2)` and extended to general column index types by finite
  compactness of `{±1}^I`.
- **Non-vacuity and sharpness witnesses**: concrete `2 × 2` `{0, ±1}` matrices separating matrices
  satisfying Ghouila–Houri's equitable bicoloring criterion from `Matrix.of ![![1, 1], ![1, -1]]`
  (`det = -2`).

## Main declarations

- `Matrix.HasEquitableRowBicoloringOn`, `Matrix.HasEquitableColBicoloringOn`: equitable row and
  column bicolorings on finite index subsets.
- `Matrix.hasEquitableRowBicoloringOn_iff_exists_partition`,
  `Matrix.hasEquitableColBicoloringOn_iff_exists_partition`,
  `Matrix.hasEquitableColBicoloringOn_iff_transpose`,
  `Matrix.submatrix_coe_hasEquitableRowBicoloringOn_univ_iff`: bipartition, transpose, and
  row-submatrix characterizations.
- `Matrix.isTotallyUnimodular_of_forall_hasEquitableRowBicoloringOn`,
  `Matrix.isTotallyUnimodular_of_forall_hasEquitableColBicoloringOn`: Ghouila–Houri sufficiency.
- `Matrix.IsTotallyUnimodular.hasEquitableRowBicoloringOn`,
  `Matrix.IsTotallyUnimodular.hasEquitableColBicoloringOn`: Ghouila–Houri necessity.
- `Matrix.isTotallyUnimodular_iff_forall_hasEquitableRowBicoloringOn`,
  `Matrix.isTotallyUnimodular_iff_forall_hasEquitableColBicoloringOn`,
  `Matrix.isTotallyUnimodular_iff_forall_exists_row_partition`,
  `Matrix.isTotallyUnimodular_iff_forall_exists_col_partition`: Ghouila–Houri equivalences in
  signing and bipartition forms.
- `Matrix.exists_nontrivial_equitableRowBicoloring_separation`: concrete `2 × 2` positive and
  negative separation witnesses.

## References

* Moritz Stargalla, Friedrich Wagner, *Optimized Qubit Routing for Commuting Gates via Integer
  Programming*, arXiv:2507.12199 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Equitable row and column bicolorings -/

section Definitions

variable {m n : Type*}

/-- An integer matrix `A : Matrix m n ℤ` has an equitable row bicoloring on a finite subset of
rows `I : Finset m` if there exists a signing `s : m → ℤ` taking values in `{1, -1}` on `I` and
`0` outside `I` such that every signed column sum over `I` lies in `{-1, 0, 1}`. -/
def HasEquitableRowBicoloringOn (A : Matrix m n ℤ) (I : Finset m) : Prop :=
  ∃ s : m → ℤ, (∀ i ∈ I, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ I, s i = 0) ∧
    ∀ j : n, |∑ i ∈ I, s i * A i j| ≤ 1

/-- Definitional equality for `Matrix.HasEquitableRowBicoloringOn`. -/
theorem hasEquitableRowBicoloringOn_def (A : Matrix m n ℤ) (I : Finset m) :
    A.HasEquitableRowBicoloringOn I =
      (∃ s : m → ℤ, (∀ i ∈ I, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ I, s i = 0) ∧
        ∀ j : n, |∑ i ∈ I, s i * A i j| ≤ 1) :=
  propext Iff.rfl

/-- Unfolding equivalence for `Matrix.HasEquitableRowBicoloringOn`. -/
@[grind =]
theorem hasEquitableRowBicoloringOn_iff {A : Matrix m n ℤ} {I : Finset m} :
    A.HasEquitableRowBicoloringOn I ↔
      ∃ s : m → ℤ, (∀ i ∈ I, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ I, s i = 0) ∧
        ∀ j : n, |∑ i ∈ I, s i * A i j| ≤ 1 :=
  Iff.rfl

/-- An integer matrix `A : Matrix m n ℤ` has an equitable column bicoloring on a finite subset of
columns `J : Finset n` if there exists a signing `s : n → ℤ` taking values in `{1, -1}` on `J`
and `0` outside `J` such that every signed row sum over `J` lies in `{-1, 0, 1}`. -/
def HasEquitableColBicoloringOn (A : Matrix m n ℤ) (J : Finset n) : Prop :=
  ∃ s : n → ℤ, (∀ j ∈ J, s j = 1 ∨ s j = -1) ∧ (∀ j ∉ J, s j = 0) ∧
    ∀ i : m, |∑ j ∈ J, A i j * s j| ≤ 1

/-- Definitional equality for `Matrix.HasEquitableColBicoloringOn`. -/
theorem hasEquitableColBicoloringOn_def (A : Matrix m n ℤ) (J : Finset n) :
    A.HasEquitableColBicoloringOn J =
      (∃ s : n → ℤ, (∀ j ∈ J, s j = 1 ∨ s j = -1) ∧ (∀ j ∉ J, s j = 0) ∧
        ∀ i : m, |∑ j ∈ J, A i j * s j| ≤ 1) :=
  propext Iff.rfl

/-- Unfolding equivalence for `Matrix.HasEquitableColBicoloringOn`. -/
@[grind =]
theorem hasEquitableColBicoloringOn_iff {A : Matrix m n ℤ} {J : Finset n} :
    A.HasEquitableColBicoloringOn J ↔
      ∃ s : n → ℤ, (∀ j ∈ J, s j = 1 ∨ s j = -1) ∧ (∀ j ∉ J, s j = 0) ∧
        ∀ i : m, |∑ j ∈ J, A i j * s j| ≤ 1 :=
  Iff.rfl

/-- Equitable column bicoloring of `A` on `J` is equivalent to equitable row bicoloring of `Aᵀ`
on `J`. -/
@[simp, grind =]
theorem hasEquitableColBicoloringOn_iff_transpose {A : Matrix m n ℤ} {J : Finset n} :
    A.HasEquitableColBicoloringOn J ↔ Aᵀ.HasEquitableRowBicoloringOn J := by
  simp only [hasEquitableColBicoloringOn_iff, hasEquitableRowBicoloringOn_iff, transpose_apply,
    mul_comm]

/-- Equitable row bicoloring of `Aᵀ` on `J` is equivalent to equitable column bicoloring of `A`
on `J`. -/
theorem transpose_hasEquitableRowBicoloringOn_iff {A : Matrix m n ℤ} {J : Finset n} :
    Aᵀ.HasEquitableRowBicoloringOn J ↔ A.HasEquitableColBicoloringOn J :=
  hasEquitableColBicoloringOn_iff_transpose.symm

/-- Equitable column bicoloring of `Aᵀ` on `I` is equivalent to equitable row bicoloring of `A`
on `I`. -/
theorem transpose_hasEquitableColBicoloringOn_iff {A : Matrix m n ℤ} {I : Finset m} :
    Aᵀ.HasEquitableColBicoloringOn I ↔ A.HasEquitableRowBicoloringOn I := by
  rw [hasEquitableColBicoloringOn_iff_transpose, transpose_transpose]

/-- Every integer matrix has an equitable row bicoloring on the empty row subset. -/
@[simp]
theorem hasEquitableRowBicoloringOn_empty (A : Matrix m n ℤ) :
    A.HasEquitableRowBicoloringOn ∅ :=
  ⟨0, by simp, by simp, by simp⟩

/-- Every integer matrix has an equitable column bicoloring on the empty column subset. -/
theorem hasEquitableColBicoloringOn_empty (A : Matrix m n ℤ) :
    A.HasEquitableColBicoloringOn ∅ := by
  simp

/-- The zero matrix has an equitable row bicoloring on every finite row subset. -/
@[simp]
theorem zero_hasEquitableRowBicoloringOn (I : Finset m) :
    (0 : Matrix m n ℤ).HasEquitableRowBicoloringOn I := by
  classical
  refine ⟨fun i ↦ if i ∈ I then 1 else 0, fun i hi ↦ Or.inl ?_, fun i hi ↦ ?_, fun _ ↦ by simp⟩
  · simp [hi]
  · simp [hi]

/-- The zero matrix has an equitable column bicoloring on every finite column subset. -/
theorem zero_hasEquitableColBicoloringOn (J : Finset n) :
    (0 : Matrix m n ℤ).HasEquitableColBicoloringOn J := by
  simp

/-- Negating a matrix preserves and reflects equitable row bicolorings. -/
@[simp]
theorem neg_hasEquitableRowBicoloringOn_iff {A : Matrix m n ℤ} {I : Finset m} :
    (-A).HasEquitableRowBicoloringOn I ↔ A.HasEquitableRowBicoloringOn I := by
  have hneg {B : Matrix m n ℤ} (h : B.HasEquitableRowBicoloringOn I) :
      (-B).HasEquitableRowBicoloringOn I := by
    obtain ⟨s, hs_on, hs_off, hs_col⟩ := h
    refine ⟨s, hs_on, hs_off, fun j ↦ ?_⟩
    have hsum : (∑ i ∈ I, s i * (-B) i j) = -∑ i ∈ I, s i * B i j := by
      simp [Finset.sum_neg_distrib]
    rw [hsum, abs_neg]
    exact hs_col j
  exact ⟨fun h ↦ neg_neg A ▸ hneg h, hneg⟩

/-- Negating a matrix preserves and reflects equitable column bicolorings. -/
theorem neg_hasEquitableColBicoloringOn_iff {A : Matrix m n ℤ} {J : Finset n} :
    (-A).HasEquitableColBicoloringOn J ↔ A.HasEquitableColBicoloringOn J := by
  simp

private lemma abs_le_one_iff_mem_three {z : ℤ} :
    |z| ≤ 1 ↔ z ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [abs_le]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Characterization of `Matrix.HasEquitableRowBicoloringOn` with signed column sums lying in the
explicit three-element set `{-1, 0, 1}`. -/
theorem hasEquitableRowBicoloringOn_iff_mem_set {A : Matrix m n ℤ} {I : Finset m} :
    A.HasEquitableRowBicoloringOn I ↔
      ∃ s : m → ℤ, (∀ i ∈ I, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ I, s i = 0) ∧
        ∀ j : n, ∑ i ∈ I, s i * A i j ∈ ({-1, 0, 1} : Set ℤ) := by
  simp only [hasEquitableRowBicoloringOn_iff, abs_le_one_iff_mem_three]

/-- Characterization of `Matrix.HasEquitableRowBicoloringOn` omitting the support condition outside
`I`, since values outside `I` can be zeroed without changing sums over `I`. -/
theorem hasEquitableRowBicoloringOn_iff_exists_signing_on {A : Matrix m n ℤ} {I : Finset m} :
    A.HasEquitableRowBicoloringOn I ↔
      ∃ s : m → ℤ, (∀ i ∈ I, s i = 1 ∨ s i = -1) ∧
        ∀ j : n, |∑ i ∈ I, s i * A i j| ≤ 1 := by
  classical
  refine ⟨fun ⟨s, hs_on, _, hs_col⟩ ↦ ⟨s, hs_on, hs_col⟩, fun ⟨s, hs_on, hs_col⟩ ↦ ?_⟩
  refine ⟨fun i ↦ if i ∈ I then s i else 0, fun i hi ↦ ?_, fun i hi ↦ ?_, fun j ↦ ?_⟩
  · simp only [hi, ↓reduceIte]
    exact hs_on i hi
  · simp [hi]
  · have hsum : (∑ i ∈ I, (if i ∈ I then s i else 0) * A i j) = ∑ i ∈ I, s i * A i j := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [hi]
    rw [hsum]
    exact hs_col j

/-- Partition characterization of `Matrix.HasEquitableRowBicoloringOn`: a finite row subset `I` has
an equitable row bicoloring if and only if `I` splits into disjoint color classes `R` and `B` with
`R ∪ B = I` whose column sums differ by at most `1` in every column. -/
theorem hasEquitableRowBicoloringOn_iff_exists_partition [DecidableEq m] {A : Matrix m n ℤ}
    {I : Finset m} :
    A.HasEquitableRowBicoloringOn I ↔
      ∃ R B : Finset m, Disjoint R B ∧ R ∪ B = I ∧
        ∀ j : n, |(∑ i ∈ R, A i j) - (∑ i ∈ B, A i j)| ≤ 1 := by
  rw [hasEquitableRowBicoloringOn_iff_exists_signing_on]
  constructor
  · rintro ⟨s, hs_on, hs_col⟩
    let R := I.filter fun i ↦ s i = 1
    let B := I.filter fun i ↦ s i = -1
    have hdisj : Disjoint R B := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
    have hunion : R ∪ B = I := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, R, B]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
      rcases hs_on i hi with h1 | h2
      · exact Or.inl ⟨hi, h1⟩
      · exact Or.inr ⟨hi, h2⟩
    refine ⟨R, B, hdisj, hunion, fun j ↦ ?_⟩
    have hsum : (∑ i ∈ I, s i * A i j) = (∑ i ∈ R, A i j) - ∑ i ∈ B, A i j := by
      rw [← hunion, Finset.sum_union hdisj]
      have hR : (∑ i ∈ R, s i * A i j) = ∑ i ∈ R, A i j := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2, one_mul]
      have hB : (∑ i ∈ B, s i * A i j) = -∑ i ∈ B, A i j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2, neg_one_mul]
      rw [hR, hB, sub_eq_add_neg]
    rw [← hsum]
    exact hs_col j
  · rintro ⟨R, B, hdisj, hunion, hcol⟩
    refine ⟨fun i ↦ if i ∈ R then 1 else -1, fun i _ ↦ ?_, fun j ↦ ?_⟩
    · dsimp only
      split_ifs <;> simp
    · have hsum : (∑ i ∈ I, (if i ∈ R then 1 else -1) * A i j) =
          (∑ i ∈ R, A i j) - ∑ i ∈ B, A i j := by
        rw [← hunion, Finset.sum_union hdisj]
        have hR : (∑ i ∈ R, (if i ∈ R then (1 : ℤ) else -1) * A i j) = ∑ i ∈ R, A i j := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [hi]
        have hB : (∑ i ∈ B, (if i ∈ R then (1 : ℤ) else -1) * A i j) = -∑ i ∈ B, A i j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiR : i ∉ R := Finset.disjoint_right.mp hdisj hi
          simp [hiR]
        rw [hR, hB, sub_eq_add_neg]
      rw [hsum]
      exact hcol j

/-- Partition characterization of `Matrix.HasEquitableColBicoloringOn`: a finite column subset `J`
has an equitable column bicoloring if and only if `J` splits into disjoint color classes `R` and
`B` with `R ∪ B = J` whose row sums differ by at most `1` in every row. -/
theorem hasEquitableColBicoloringOn_iff_exists_partition [DecidableEq n] {A : Matrix m n ℤ}
    {J : Finset n} :
    A.HasEquitableColBicoloringOn J ↔
      ∃ R B : Finset n, Disjoint R B ∧ R ∪ B = J ∧
        ∀ i : m, |(∑ j ∈ R, A i j) - (∑ j ∈ B, A i j)| ≤ 1 := by
  rw [hasEquitableColBicoloringOn_iff_transpose, hasEquitableRowBicoloringOn_iff_exists_partition]
  simp only [transpose_apply]

/-- Over a finite row index type `m`, `A.HasEquitableRowBicoloringOn I` is equivalent to the
existence of a `{0, ±1}` vector `s : m → ℤ` with support `I` satisfying `|(Aᵀ *ᵥ s) j| ≤ 1` for
all `j : n`. -/
theorem hasEquitableRowBicoloringOn_iff_mulVec [Fintype m] {A : Matrix m n ℤ} {I : Finset m} :
    A.HasEquitableRowBicoloringOn I ↔
      ∃ s : m → ℤ, (∀ i ∈ I, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ I, s i = 0) ∧
        ∀ j : n, |(Aᵀ *ᵥ s) j| ≤ 1 := by
  rw [hasEquitableRowBicoloringOn_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ and_congr_right fun hs_off ↦ ?_
  refine forall_congr' fun j ↦ ?_
  have hmv : (Aᵀ *ᵥ s) j = ∑ i ∈ I, s i * A i j := by
    simp only [mulVec, dotProduct, transpose_apply, mul_comm (A _ j)]
    exact (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by rw [hs_off i hi, zero_mul]).symm
  rw [hmv]

/-- Over a finite column index type `n`, `A.HasEquitableColBicoloringOn J` is equivalent to the
existence of a `{0, ±1}` vector `s : n → ℤ` with support `J` satisfying `|(A *ᵥ s) i| ≤ 1` for
all `i : m`. -/
theorem hasEquitableColBicoloringOn_iff_mulVec [Fintype n] {A : Matrix m n ℤ} {J : Finset n} :
    A.HasEquitableColBicoloringOn J ↔
      ∃ s : n → ℤ, (∀ j ∈ J, s j = 1 ∨ s j = -1) ∧ (∀ j ∉ J, s j = 0) ∧
        ∀ i : m, |(A *ᵥ s) i| ≤ 1 := by
  rw [hasEquitableColBicoloringOn_iff_transpose, hasEquitableRowBicoloringOn_iff_mulVec,
    transpose_transpose]

/-- Pulling back an equitable row bicoloring along an injective row map `f` and an arbitrary
column map `g`. -/
theorem HasEquitableRowBicoloringOn.submatrix {m' n' : Type*} {A : Matrix m n ℤ}
    {f : m' → m} (hf : Function.Injective f) (g : n' → n) {I' : Finset m'}
    (h : A.HasEquitableRowBicoloringOn (I'.map ⟨f, hf⟩)) :
    (A.submatrix f g).HasEquitableRowBicoloringOn I' := by
  rw [hasEquitableRowBicoloringOn_iff_exists_signing_on] at h ⊢
  obtain ⟨s, hs_on, hs_col⟩ := h
  refine ⟨fun i' ↦ s (f i'), fun i' hi' ↦ hs_on (f i') (Finset.mem_map_of_mem ⟨f, hf⟩ hi'),
    fun j' ↦ ?_⟩
  simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, submatrix_apply] using hs_col (g j')

/-- Pulling back an equitable column bicoloring along an arbitrary row map `f` and an injective
column map `g`. -/
theorem HasEquitableColBicoloringOn.submatrix {m' n' : Type*} {A : Matrix m n ℤ}
    (f : m' → m) {g : n' → n} (hg : Function.Injective g) {J' : Finset n'}
    (h : A.HasEquitableColBicoloringOn (J'.map ⟨g, hg⟩)) :
    (A.submatrix f g).HasEquitableColBicoloringOn J' := by
  rw [hasEquitableColBicoloringOn_iff_transpose] at h ⊢
  exact h.submatrix hg f

/-- Equitable row bicoloring of `A` on `I` is equivalent to equitable row bicoloring of all rows
(`Finset.univ`) of the row-submatrix `A.submatrix Subtype.val id` indexed by `↥I`. -/
theorem submatrix_coe_hasEquitableRowBicoloringOn_univ_iff (A : Matrix m n ℤ) (I : Finset m) :
    (A.submatrix (Subtype.val : ↥I → m) id).HasEquitableRowBicoloringOn Finset.univ ↔
      A.HasEquitableRowBicoloringOn I := by
  constructor
  · intro h
    rw [hasEquitableRowBicoloringOn_iff_exists_signing_on] at h ⊢
    obtain ⟨s, hs_on, hs_col⟩ := h
    classical
    refine ⟨fun i ↦ if hi : i ∈ I then s ⟨i, hi⟩ else 1, fun i hi ↦ ?_, fun j ↦ ?_⟩
    · simp only [hi, ↓reduceDIte]
      exact hs_on ⟨i, hi⟩ (Finset.mem_univ _)
    · have hsum : (∑ i ∈ I, (if hi : i ∈ I then s ⟨i, hi⟩ else 1) * A i j) =
          ∑ i : ↥I, s i * (A.submatrix (Subtype.val : ↥I → m) id) i j := by
        rw [← Finset.sum_coe_sort I]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.property]
      rw [hsum]
      exact hs_col j
  · intro h
    have hmap : (Finset.univ : Finset ↥I).map ⟨Subtype.val, Subtype.val_injective⟩ = I := by
      ext i
      simp
    rw [← hmap] at h
    exact h.submatrix Subtype.val_injective id

/-- Equitable column bicoloring of `A` on `J` is equivalent to equitable column bicoloring of all
columns (`Finset.univ`) of the column-submatrix `A.submatrix id Subtype.val` indexed by `↥J`. -/
theorem submatrix_coe_hasEquitableColBicoloringOn_univ_iff (A : Matrix m n ℤ) (J : Finset n) :
    (A.submatrix id (Subtype.val : ↥J → n)).HasEquitableColBicoloringOn Finset.univ ↔
      A.HasEquitableColBicoloringOn J := by
  rw [hasEquitableColBicoloringOn_iff_transpose, hasEquitableColBicoloringOn_iff_transpose]
  exact submatrix_coe_hasEquitableRowBicoloringOn_univ_iff Aᵀ J

end Definitions

/-! ### Ghouila–Houri sufficiency -/

section Sufficiency

private lemma abs_le_one_iff_mem_range_signType_cast {z : ℤ} :
    |z| ≤ 1 ↔ z ∈ Set.range (SignType.cast : SignType → ℤ) := by
  constructor
  · intro hz
    rw [abs_le] at hz
    have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨SignType.neg, rfl⟩
    · exact ⟨SignType.zero, rfl⟩
    · exact ⟨SignType.pos, rfl⟩
  · rintro ⟨s, rfl⟩
    cases s <;> simp

private lemma abs_det_submatrix_le_one_of_forall_hasEquitableRowBicoloringOn {m n : Type*}
    {A : Matrix m n ℤ} (h : ∀ I : Finset m, A.HasEquitableRowBicoloringOn I) :
    ∀ (k : ℕ) (f : Fin k → m) (g : Fin k → n), |(A.submatrix f g).det| ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro f g
    simp
  | succ k ih =>
    intro f g
    classical
    let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := A.submatrix f g
    by_cases hf : Function.Injective f
    · by_cases hdet : N.det = 0
      · simp [N, hdet]
      · let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Nᵀ
        have hBdet : B.det = N.det := det_transpose N
        let y : Fin (k + 1) → ℤ := fun i ↦ B.adjugate i 0
        have hBy (j : Fin (k + 1)) : (B *ᵥ y) j = if j = 0 then N.det else 0 := by
          have hmul :
              (B * B.adjugate) j (0 : Fin (k + 1)) =
                (B.det • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)) j (0 : Fin (k + 1)) := by
            rw [mul_adjugate]
          simpa [Matrix.mul_apply, mulVec, dotProduct, y, hBdet, Matrix.one_apply] using hmul
        have hy_abs (i : Fin (k + 1)) : |y i| ≤ 1 := by
          have hadj : y i = (-1 : ℤ) ^ (0 + i : ℕ) *
              (B.submatrix (Fin.succAbove 0) (Fin.succAbove i)).det := by
            simpa [y] using adjugate_fin_succ_eq_det_submatrix B i 0
          have hsub : (B.submatrix (Fin.succAbove 0) (Fin.succAbove i)).det =
              (A.submatrix (f ∘ Fin.succAbove i) (g ∘ Fin.succAbove 0)).det := by
            rw [← det_transpose]
            rfl
          rw [hadj, hsub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact ih (f ∘ Fin.succAbove i) (g ∘ Fin.succAbove 0)
        let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ y i ≠ 0
        have hS_ne : S.Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro hS0
          have hy0 : y = 0 := by
            ext i
            by_contra hyi
            have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩
            rw [hS0] at hi
            exact Finset.notMem_empty i hi
          have h0 : N.det = 0 := by
            have h := hBy 0
            simp [hy0] at h
            exact h.symm
          exact hdet h0
        have hNS : N.HasEquitableRowBicoloringOn S :=
          (h (S.map ⟨f, hf⟩)).submatrix hf g
        obtain ⟨z, hz_on, hz_off, hz_col⟩ := hNS
        have hzy_even (i : Fin (k + 1)) : (2 : ℤ) ∣ z i - y i := by
          by_cases hi : i ∈ S
          · have hyi_ne : y i ≠ 0 := (Finset.mem_filter.mp hi).2
            have hyi_abs : |y i| ≤ 1 := hy_abs i
            rw [abs_le] at hyi_abs
            rcases hz_on i hi with hzi | hzi <;> omega
          · have hyi0 : y i = 0 := by
              by_contra hyi
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩)
            rw [hz_off i hi, hyi0, sub_self]
            exact dvd_zero 2
        have hBz_abs (j : Fin (k + 1)) : |(B *ᵥ z) j| ≤ 1 := by
          have hmv : (B *ᵥ z) j = ∑ i ∈ S, z i * N i j := by
            simp only [B, mulVec, dotProduct, transpose_apply, mul_comm (N _ j)]
            exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
              rw [hz_off i hi, zero_mul]).symm
          rw [hmv]
          exact hz_col j
        have hB_diff_even (j : Fin (k + 1)) : (2 : ℤ) ∣ (B *ᵥ z) j - (B *ᵥ y) j := by
          have hsub : (B *ᵥ z) j - (B *ᵥ y) j = ∑ i : Fin (k + 1), B j i * (z i - y i) := by
            rw [← Pi.sub_apply, ← mulVec_sub]
            rfl
          rw [hsub]
          exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hzy_even i) (B j i)
        have hBz_ne0 (j : Fin (k + 1)) (hj : j ≠ 0) : (B *ᵥ z) j = 0 := by
          have hdvd := hB_diff_even j
          simp only [hBy j, hj, ↓reduceIte, sub_zero] at hdvd
          have habs := hBz_abs j
          rw [abs_le] at habs
          omega
        obtain ⟨i₀, hi₀⟩ := hS_ne
        have hdet_odd : ¬ ((2 : ℤ) ∣ N.det) := by
          intro hdvd_det
          have hdvd0 : (2 : ℤ) ∣ (B *ᵥ z) 0 := by
            have hd := hB_diff_even 0
            simp only [hBy 0, ↓reduceIte] at hd
            simpa only [sub_add_cancel] using dvd_add hd hdvd_det
          have hBz0 : (B *ᵥ z) 0 = 0 := by
            have habs0 := hBz_abs 0
            rw [abs_le] at habs0
            omega
          have hBz_zero : B *ᵥ z = 0 := by
            ext j
            by_cases hj : j = 0
            · subst hj; exact hBz0
            · exact hBz_ne0 j hj
          have hadj_z : N.det • z = 0 := by
            calc
              N.det • z = (B.det • (1 : Matrix _ _ ℤ)) *ᵥ z := by
                rw [hBdet, smul_mulVec, one_mulVec]
              _ = (B.adjugate * B) *ᵥ z := by rw [adjugate_mul]
              _ = B.adjugate *ᵥ (B *ᵥ z) := (mulVec_mulVec z B.adjugate B).symm
              _ = 0 := by rw [hBz_zero, mulVec_zero]
          have hmul0 : N.det * z i₀ = 0 := congrFun hadj_z i₀
          have hzi₀ : z i₀ = 0 := (mul_eq_zero.mp hmul0).resolve_left hdet
          rcases hz_on i₀ hi₀ with h1 | h2 <;> omega
        let ε : ℤ := (B *ᵥ z) 0
        have hε_ne : ε ≠ 0 := by
          intro hε0
          have hd := hB_diff_even 0
          simp only [hBy 0, ↓reduceIte, show (B *ᵥ z) 0 = 0 from hε0, zero_sub, dvd_neg] at hd
          exact hdet_odd hd
        have hε_abs : |ε| = 1 := by
          have habs0 : |ε| ≤ 1 := hBz_abs 0
          rw [abs_le] at habs0
          rcases (by omega : ε = 1 ∨ ε = -1) with h1 | h2
          · simp [h1]
          · simp [h2]
        have hB_comb : B *ᵥ (ε • y - N.det • z) = 0 := by
          ext j
          rw [mulVec_sub, mulVec_smul, mulVec_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
            Pi.zero_apply, smul_eq_mul, smul_eq_mul, hBy j]
          by_cases hj : j = 0
          · subst hj
            simp [ε, mul_comm]
          · simp [hj, hBz_ne0 j hj]
        have hadj_comb : N.det • (ε • y - N.det • z) = 0 := by
          calc
            N.det • (ε • y - N.det • z) =
                (B.det • (1 : Matrix _ _ ℤ)) *ᵥ (ε • y - N.det • z) := by
              rw [hBdet, smul_mulVec, one_mulVec]
            _ = (B.adjugate * B) *ᵥ (ε • y - N.det • z) := by rw [adjugate_mul]
            _ = B.adjugate *ᵥ (B *ᵥ (ε • y - N.det • z)) :=
              (mulVec_mulVec _ B.adjugate B).symm
            _ = 0 := by rw [hB_comb, mulVec_zero]
        have hi₀_eq : ε * y i₀ = N.det * z i₀ := by
          have h0 : N.det * (ε * y i₀ - N.det * z i₀) = 0 := congrFun hadj_comb i₀
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet)
        have hyi₀_abs : |y i₀| = 1 := by
          have hyi_ne : y i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
          have hyi_le : |y i₀| ≤ 1 := hy_abs i₀
          rw [abs_le] at hyi_le
          rcases (by omega : y i₀ = 1 ∨ y i₀ = -1) with h1 | h2
          · simp [h1]
          · simp [h2]
        have hzi₀_abs : |z i₀| = 1 := by
          rcases hz_on i₀ hi₀ with h1 | h2
          · simp [h1]
          · simp [h2]
        have habs_eq : |ε * y i₀| = |N.det * z i₀| := congrArg abs hi₀_eq
        rw [abs_mul, abs_mul, hε_abs, hyi₀_abs, hzi₀_abs, mul_one, mul_one] at habs_eq
        exact habs_eq.symm.le
    · simp only [Function.Injective, not_forall] at hf
      obtain ⟨i₁, i₂, hfi, hne⟩ := hf
      have h0 : N.det = 0 := by
        refine det_zero_of_row_eq hne ?_
        ext j
        simp [N, hfi]
      simp [N, h0]

/-- **Ghouila–Houri sufficiency (row form).** If every finite subset of rows `I : Finset m` of an
integer matrix `A : Matrix m n ℤ` admits an equitable row bicoloring, then `A` is totally
unimodular. -/
theorem isTotallyUnimodular_of_forall_hasEquitableRowBicoloringOn {m n : Type*}
    {A : Matrix m n ℤ} (h : ∀ I : Finset m, A.HasEquitableRowBicoloringOn I) :
    A.IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff]
  intro k f g
  exact abs_le_one_iff_mem_range_signType_cast.mp
    (abs_det_submatrix_le_one_of_forall_hasEquitableRowBicoloringOn h k f g)

/-- **Ghouila–Houri sufficiency (column form).** If every finite subset of columns `J : Finset n`
of an integer matrix `A : Matrix m n ℤ` admits an equitable column bicoloring, then `A` is totally
unimodular. -/
theorem isTotallyUnimodular_of_forall_hasEquitableColBicoloringOn {m n : Type*}
    {A : Matrix m n ℤ} (h : ∀ J : Finset n, A.HasEquitableColBicoloringOn J) :
    A.IsTotallyUnimodular := by
  rw [← transpose_isTotallyUnimodular_iff]
  exact isTotallyUnimodular_of_forall_hasEquitableRowBicoloringOn fun J ↦
    (hasEquitableColBicoloringOn_iff_transpose.mp (h J))

end Sufficiency

/-! ### Ghouila–Houri necessity and full characterization -/

section Necessity

private lemma hasEquitableRowBicoloringOn_of_finite_cols {m n : Type*} [Finite n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (I : Finset m) :
    A.HasEquitableRowBicoloringOn I := by
  classical
  cases nonempty_fintype n
  let B : Matrix n ↥I ℤ := of fun j i ↦ A i.val j
  have hB : B.IsTotallyUnimodular := by
    have hBeq : B = (A.submatrix (Subtype.val : ↥I → m) id)ᵀ := by
      ext j i
      rfl
    rw [hBeq]
    exact (hA.submatrix Subtype.val id).transpose
  let σ : n → ℤ := fun j ↦ ∑ i : ↥I, B j i
  let b₁ : n → ℤ := fun j ↦ σ j / 2
  let b₂ : n → ℤ := fun j ↦ (σ j + 1) / 2
  let ℓ : ↥I → ℤ := fun _ ↦ 0
  let u : ↥I → ℤ := fun _ ↦ 1
  let P : Set (↥I → ℝ) :=
    {x : ↥I → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
      (fun j ↦ (b₁ j : ℝ)) ≤ B.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      B.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun j ↦ (b₂ j : ℝ))}
  have hhalf_mem : (fun _ : ↥I ↦ (1 / 2 : ℝ)) ∈ P := by
    have hmv (j : n) :
        (B.map (Int.cast : ℤ → ℝ) *ᵥ fun _ : ↥I ↦ (1 / 2 : ℝ)) j = (σ j : ℝ) / 2 := by
      simp only [mulVec, dotProduct, map_apply, ← Finset.sum_mul, σ]
      push_cast
      ring
    refine ⟨fun _ ↦ by norm_num [ℓ], fun _ ↦ by norm_num [u], fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [hmv j]
      have hlo : (2 : ℝ) * (b₁ j : ℝ) ≤ (σ j : ℝ) := by
        exact_mod_cast (show 2 * (σ j / 2) ≤ σ j by omega)
      linarith
    · rw [hmv j]
      have hhi : (σ j : ℝ) ≤ (2 : ℝ) * (b₂ j : ℝ) := by
        exact_mod_cast (show σ j ≤ 2 * ((σ j + 1) / 2) by omega)
      linarith
  have hhull : integerHull P = P := hB.integerHull_box_inter_eq ℓ u b₁ b₂
  have hne : (P ∩ intPoints ↥I).Nonempty := by
    rw [← integerHull_nonempty_iff, hhull]
    exact ⟨_, hhalf_mem⟩
  obtain ⟨x, ⟨hx_lo, hx_hi, hBx_lo, hBx_hi⟩, hxZ⟩ := hne
  choose c hc using mem_intPoints_iff.mp hxZ
  have hc_lo (i : ↥I) : 0 ≤ c i := by
    have h : (0 : ℝ) ≤ (c i : ℝ) := by simpa only [ℓ, Int.cast_zero, ← hc i] using hx_lo i
    exact_mod_cast h
  have hc_hi (i : ↥I) : c i ≤ 1 := by
    have h : (c i : ℝ) ≤ (1 : ℝ) := by simpa only [u, Int.cast_one, ← hc i] using hx_hi i
    exact_mod_cast h
  have hBc_abs (j : n) : |2 * (B *ᵥ c) j - σ j| ≤ 1 := by
    have hmv : (B.map (Int.cast : ℤ → ℝ) *ᵥ x) j = ((B *ᵥ c) j : ℝ) := by
      have hxeq : x = fun i ↦ (c i : ℝ) := funext fun i ↦ (hc i).symm
      rw [hxeq]
      simp [mulVec, dotProduct]
    have h1 : b₁ j ≤ (B *ᵥ c) j := by
      have h : (b₁ j : ℝ) ≤ ((B *ᵥ c) j : ℝ) := by simpa only [hmv] using hBx_lo j
      exact_mod_cast h
    have h2 : (B *ᵥ c) j ≤ b₂ j := by
      have h : ((B *ᵥ c) j : ℝ) ≤ (b₂ j : ℝ) := by simpa only [hmv] using hBx_hi j
      exact_mod_cast h
    change σ j / 2 ≤ (B *ᵥ c) j at h1
    change (B *ᵥ c) j ≤ (σ j + 1) / 2 at h2
    rw [abs_le]
    omega
  refine ⟨fun i ↦ if hi : i ∈ I then 2 * c ⟨i, hi⟩ - 1 else 0,
    fun i hi ↦ ?_, fun i hi ↦ ?_, fun j ↦ ?_⟩
  · simp only [hi, ↓reduceDIte]
    have h0 := hc_lo ⟨i, hi⟩
    have h1 := hc_hi ⟨i, hi⟩
    omega
  · simp [hi]
  · have hsum : (∑ i ∈ I, (if hi : i ∈ I then 2 * c ⟨i, hi⟩ - 1 else 0) * A i j) =
        2 * (B *ᵥ c) j - σ j := by
      rw [← Finset.sum_coe_sort I]
      have hterm : (∑ i : ↥I, (if hi : i.val ∈ I then 2 * c ⟨i.val, hi⟩ - 1 else 0) * A i.val j) =
          ∑ i : ↥I, (2 * (B j i * c i) - B j i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [i.property, ↓reduceDIte]
        change (2 * c i - 1) * B j i = 2 * (B j i * c i) - B j i
        ring
      rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hsum]
    exact hBc_abs j

/-- **Ghouila–Houri necessity (row form).** Every totally unimodular integer matrix
`A : Matrix m n ℤ` admits an equitable row bicoloring on every finite subset of rows
`I : Finset m`, over arbitrary index types `m` and `n`. -/
theorem IsTotallyUnimodular.hasEquitableRowBicoloringOn {m n : Type*} {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (I : Finset m) :
    A.HasEquitableRowBicoloringOn I := by
  classical
  by_contra hnot
  let signOf : (↥I → Bool) → m → ℤ :=
    fun φ i ↦ if hi : i ∈ I then (if φ ⟨i, hi⟩ then 1 else -1) else 0
  have hex_bad (φ : ↥I → Bool) : ∃ j : n, ¬ |∑ i ∈ I, signOf φ i * A i j| ≤ 1 := by
    by_contra hgood
    push Not at hgood
    refine hnot ⟨signOf φ, fun i hi ↦ ?_, fun i hi ↦ ?_, hgood⟩
    · simp only [signOf, hi, ↓reduceDIte]
      split_ifs <;> simp
    · simp [signOf, hi]
  choose bad hbad using hex_bad
  obtain ⟨s, hs_on, _, hs_col⟩ :=
    hasEquitableRowBicoloringOn_of_finite_cols (hA.submatrix id bad) I
  let φ₀ : ↥I → Bool := fun i ↦ decide (s i.val = 1)
  have hsum_eq : (∑ i ∈ I, signOf φ₀ i * A i (bad φ₀)) = ∑ i ∈ I, s i * A i (bad φ₀) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hs_i : signOf φ₀ i = s i := by
      simp only [signOf, φ₀, hi, ↓reduceDIte]
      rcases hs_on i hi with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [hs_i]
  exact hbad φ₀ (hsum_eq ▸ hs_col φ₀)

/-- **Ghouila–Houri necessity (column form).** Every totally unimodular integer matrix
`A : Matrix m n ℤ` admits an equitable column bicoloring on every finite subset of columns
`J : Finset n`, over arbitrary index types `m` and `n`. -/
theorem IsTotallyUnimodular.hasEquitableColBicoloringOn {m n : Type*} {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (J : Finset n) :
    A.HasEquitableColBicoloringOn J := by
  rw [hasEquitableColBicoloringOn_iff_transpose]
  exact hA.transpose.hasEquitableRowBicoloringOn J

/-- **Ghouila–Houri theorem (row form).** An integer matrix `A : Matrix m n ℤ` is totally
unimodular if and only if every finite subset of rows `I : Finset m` admits an equitable row
bicoloring. -/
theorem isTotallyUnimodular_iff_forall_hasEquitableRowBicoloringOn {m n : Type*}
    {A : Matrix m n ℤ} :
    A.IsTotallyUnimodular ↔ ∀ I : Finset m, A.HasEquitableRowBicoloringOn I :=
  ⟨fun hA I ↦ hA.hasEquitableRowBicoloringOn I,
    isTotallyUnimodular_of_forall_hasEquitableRowBicoloringOn⟩

/-- **Ghouila–Houri theorem (column form).** An integer matrix `A : Matrix m n ℤ` is totally
unimodular if and only if every finite subset of columns `J : Finset n` admits an equitable column
bicoloring. -/
theorem isTotallyUnimodular_iff_forall_hasEquitableColBicoloringOn {m n : Type*}
    {A : Matrix m n ℤ} :
    A.IsTotallyUnimodular ↔ ∀ J : Finset n, A.HasEquitableColBicoloringOn J :=
  ⟨fun hA J ↦ hA.hasEquitableColBicoloringOn J,
    isTotallyUnimodular_of_forall_hasEquitableColBicoloringOn⟩

/-- **Ghouila–Houri sufficiency via row bipartitions.** If every finite row subset `I : Finset m`
splits into disjoint subsets `R` and `B` with `R ∪ B = I` whose column sums differ by at most `1`
in every column, then `A` is totally unimodular. -/
theorem isTotallyUnimodular_of_forall_exists_row_partition {m n : Type*} [DecidableEq m]
    {A : Matrix m n ℤ}
    (h : ∀ I : Finset m, ∃ R B : Finset m, Disjoint R B ∧ R ∪ B = I ∧
      ∀ j : n, |(∑ i ∈ R, A i j) - (∑ i ∈ B, A i j)| ≤ 1) :
    A.IsTotallyUnimodular :=
  isTotallyUnimodular_of_forall_hasEquitableRowBicoloringOn fun I ↦
    hasEquitableRowBicoloringOn_iff_exists_partition.mpr (h I)

/-- **Ghouila–Houri theorem in row-bipartition form.** An integer matrix `A : Matrix m n ℤ` is
totally unimodular if and only if every finite row subset `I : Finset m` partitions into disjoint
color classes `R` and `B` with `R ∪ B = I` whose column sums differ by at most `1` in every
column. -/
theorem isTotallyUnimodular_iff_forall_exists_row_partition {m n : Type*} [DecidableEq m]
    {A : Matrix m n ℤ} :
    A.IsTotallyUnimodular ↔
      ∀ I : Finset m, ∃ R B : Finset m, Disjoint R B ∧ R ∪ B = I ∧
        ∀ j : n, |(∑ i ∈ R, A i j) - (∑ i ∈ B, A i j)| ≤ 1 := by
  rw [isTotallyUnimodular_iff_forall_hasEquitableRowBicoloringOn]
  exact forall_congr' fun _ ↦ hasEquitableRowBicoloringOn_iff_exists_partition

/-- **Ghouila–Houri sufficiency via column bipartitions.** If every finite column subset
`J : Finset n` splits into disjoint subsets `R` and `B` with `R ∪ B = J` whose row sums differ by
at most `1` in every row, then `A` is totally unimodular. -/
theorem isTotallyUnimodular_of_forall_exists_col_partition {m n : Type*} [DecidableEq n]
    {A : Matrix m n ℤ}
    (h : ∀ J : Finset n, ∃ R B : Finset n, Disjoint R B ∧ R ∪ B = J ∧
      ∀ i : m, |(∑ j ∈ R, A i j) - (∑ j ∈ B, A i j)| ≤ 1) :
    A.IsTotallyUnimodular :=
  isTotallyUnimodular_of_forall_hasEquitableColBicoloringOn fun J ↦
    hasEquitableColBicoloringOn_iff_exists_partition.mpr (h J)

/-- **Ghouila–Houri theorem in column-bipartition form.** An integer matrix `A : Matrix m n ℤ` is
totally unimodular if and only if every finite column subset `J : Finset n` partitions into
disjoint color classes `R` and `B` with `R ∪ B = J` whose row sums differ by at most `1` in every
row. -/
theorem isTotallyUnimodular_iff_forall_exists_col_partition {m n : Type*} [DecidableEq n]
    {A : Matrix m n ℤ} :
    A.IsTotallyUnimodular ↔
      ∀ J : Finset n, ∃ R B : Finset n, Disjoint R B ∧ R ∪ B = J ∧
        ∀ i : m, |(∑ j ∈ R, A i j) - (∑ j ∈ B, A i j)| ≤ 1 := by
  rw [isTotallyUnimodular_iff_forall_hasEquitableColBicoloringOn]
  exact forall_congr' fun _ ↦ hasEquitableColBicoloringOn_iff_exists_partition

end Necessity

/-! ### Concrete positive and negative separation witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness: the `2 × 2` integer identity matrix admits an equitable row bicoloring on
every subset of rows. -/
theorem forall_hasEquitableRowBicoloringOn_one_fin_two :
    ∀ I : Finset (Fin 2), (1 : Matrix (Fin 2) (Fin 2) ℤ).HasEquitableRowBicoloringOn I :=
  one_isTotallyUnimodular.hasEquitableRowBicoloringOn

/-- Positive witness: the `2 × 2` upper-triangular `{0, 1}` matrix `Matrix.of ![![1, 1], ![0, 1]]`
is totally unimodular (requiring opposite signs `(1, -1)` on `Finset.univ`). -/
theorem isTotallyUnimodular_upperTri_fin_two :
    (of ![![(1 : ℤ), 1], ![0, 1]]).IsTotallyUnimodular := by
  refine isTotallyUnimodular_of_forall_hasEquitableRowBicoloringOn fun I ↦ ?_
  rw [hasEquitableRowBicoloringOn_iff_exists_signing_on]
  refine ⟨![1, -1], fun i _ ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp
  · by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · have hI : I = Finset.univ := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hI]
      fin_cases j <;> decide
    · have hI : I = {0} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hI]
      fin_cases j <;> decide
    · have hI : I = {1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hI]
      fin_cases j <;> decide
    · have hI : I = ∅ := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hI]
      simp

/-- Positive witness: every row subset of `Matrix.of ![![1, 1], ![0, 1]]` admits an equitable row
bicoloring. -/
theorem forall_hasEquitableRowBicoloringOn_upperTri_fin_two :
    ∀ I : Finset (Fin 2), (of ![![(1 : ℤ), 1], ![0, 1]]).HasEquitableRowBicoloringOn I :=
  isTotallyUnimodular_upperTri_fin_two.hasEquitableRowBicoloringOn

/-- Negative witness: the `{±1}` matrix `Matrix.of ![![1, 1], ![1, -1]]` has no equitable row
bicoloring on `Finset.univ : Finset (Fin 2)`. -/
theorem not_hasEquitableRowBicoloringOn_hadamard_fin_two :
    ¬ (of ![![(1 : ℤ), 1], ![1, -1]]).HasEquitableRowBicoloringOn Finset.univ := by
  rintro ⟨s, hs_on, -, hs_col⟩
  have hs0 := hs_on 0 (Finset.mem_univ 0)
  have hs1 := hs_on 1 (Finset.mem_univ 1)
  have hc0 := hs_col 0
  have hc1 := hs_col 1
  rw [Fin.sum_univ_two] at hc0 hc1
  simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, mul_neg, abs_le] at hc0 hc1
  rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1 <;> omega

/-- Negative witness: `Matrix.of ![![1, 1], ![1, -1]]` is not totally unimodular. -/
theorem not_isTotallyUnimodular_hadamard_fin_two :
    ¬ (of ![![(1 : ℤ), 1], ![1, -1]]).IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff_forall_hasEquitableRowBicoloringOn]
  intro h
  exact not_hasEquitableRowBicoloringOn_hadamard_fin_two (h Finset.univ)

/-- Non-vacuity and sharpness separation witness: two `2 × 2` matrices with entries in `{-1, 0, 1}`
such that the first is totally unimodular and admits equitable row bicolorings on all row subsets,
whereas the second fails equitable row bicoloring on `Finset.univ` and is not totally
unimodular. -/
theorem exists_nontrivial_equitableRowBicoloring_separation :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℤ),
      (∀ i j, |A i j| ≤ 1) ∧ (∀ i j, |B i j| ≤ 1) ∧
      A.IsTotallyUnimodular ∧ (∀ I : Finset (Fin 2), A.HasEquitableRowBicoloringOn I) ∧
      ¬ B.IsTotallyUnimodular ∧ ¬ B.HasEquitableRowBicoloringOn Finset.univ := by
  refine ⟨of ![![1, 1], ![0, 1]], of ![![1, 1], ![1, -1]], ?_, ?_,
    isTotallyUnimodular_upperTri_fin_two, forall_hasEquitableRowBicoloringOn_upperTri_fin_two,
    not_isTotallyUnimodular_hadamard_fin_two, not_hasEquitableRowBicoloringOn_hadamard_fin_two⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

end Witnesses

end Matrix
