module

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized

/-!
# Rectangular Matrix Bandwidth, Structural Rank, and Compressed Sparse Row (CSR) Storage

Layer 3 reusable numerical linear algebra infrastructure for matrix bandwidth on rectangular and
square matrices, structural rank and permutation reindexing, and Compressed Sparse Row (CSR)
storage with algebraic Sparse Matrix-Vector Multiplication (SpMV):

1. **Rectangular Matrix Bandwidth (`Matrix.HasRectBandwidth`, `Matrix.rectBandwidth`)**:
   entrywise rectangular half-bandwidth predicates, exact rectangular bandwidth
   `rectBandwidth A`, attainment on nonzero matrices, dimensional upper bounds, closure under
   transposition, addition, negation, subtraction, and scalar multiplication, and exact square
   equivalences with `Matrix.HasBandwidth`, `Matrix.IsBanded bw bw`, and
   `Matrix.nonzeroDiagSet`.
2. **Structural Rank & Permutation Reindexing (`Matrix.HasFullStructuralRank`)**:
   zero-free transversals `∃ σ : Equiv.Perm n, ∀ i, A i (σ i) ≠ 0`, bijective invariance of
   `Matrix.nnz` (`Matrix.nnz_submatrix_equiv`), invariance of `HasFullStructuralRank` under
   transposition and row/column reindexings, symmetric permutation covariance of linear systems over
   arbitrary semirings, Leibniz determinant and unit bridges, strict separation from nonsingularity,
   and strict bandwidth reduction via symmetric permutations.
3. **Compressed Sparse Row Storage & SpMV (`Matrix.CSR`, `Matrix.StrictCSR`)**:
   general CSR storage (`rowptr`, `colids`, `values`, monotonicity, and row-wise duplicate-free
   column indices), disjoint row-slice partition `rowSlice`, computable owning row map `rowOfIdx`,
   matrix reconstruction `toMatrix`, strictness characterization `isStrict_iff_nnz_toMatrix_eq`,
   direct CSR bandwidth formula `CSR.IsStrict.rectBandwidth_toMatrix`, canonical strict
   row-sorted CSR representation `StrictCSR` with explicit equivalence
   `StrictCSR.equivMatrix : StrictCSR m n R ≃ Matrix (Fin m) (Fin n) R`, exact SpMV identities
   `CSR.mulVec_eq_toMatrix_mulVec` and `CSR.spmv_eq` over arbitrary (not necessarily commutative)
   semirings, and a `3 × 4` benchmark witness with an empty middle row.

## Main declarations

- **Rectangular bandwidth**: `Matrix.HasRectBandwidth`, `Matrix.hasRectBandwidth_def`,
  `Matrix.hasRectBandwidth_iff`, `Matrix.HasRectBandwidth.mono`, `Matrix.hasRectBandwidth_zero`,
  `Matrix.HasRectBandwidth.add`, `Matrix.HasRectBandwidth.neg`, `Matrix.HasRectBandwidth.sub`,
  `Matrix.HasRectBandwidth.smul`, `Matrix.hasRectBandwidth_transpose_iff`, `Matrix.rectBandwidth`,
  `Matrix.rectBandwidth_def`, `Matrix.hasRectBandwidth_iff_rectBandwidth_le`,
  `Matrix.hasRectBandwidth_rectBandwidth`, `Matrix.natAbs_sub_le_rectBandwidth_of_ne_zero`,
  `Matrix.abs_sub_le_rectBandwidth_of_ne_zero`, `Matrix.sub_mem_Icc_rectBandwidth_of_ne_zero`,
  `Matrix.apply_eq_zero_of_rectBandwidth_lt`, `Matrix.exists_ne_zero_natAbs_sub_eq_rectBandwidth`,
  `Matrix.rectBandwidth_zero`, `Matrix.rectBandwidth_diagonal`, `Matrix.rectBandwidth_one`,
  `Matrix.rectBandwidth_transpose`, `Matrix.rectBandwidth_neg`, `Matrix.rectBandwidth_add_le`,
  `Matrix.rectBandwidth_smul_le`, `Matrix.rectBandwidth_smul`, `Matrix.rectBandwidth_le_max_pred`,
  `Matrix.rectBandwidth_lt_max_of_ne_zero`, `Matrix.hasRectBandwidth_iff_hasBandwidth`,
  `Matrix.hasBandwidth_iff_rectBandwidth_le`, `Matrix.hasBandwidth_rectBandwidth`,
  `Matrix.isBanded_symm_iff_rectBandwidth_le`, `Matrix.isBanded_rectBandwidth`,
  `Matrix.nonzeroDiagSet_subset_Icc_rectBandwidth`.
- **Structural rank & permutation reindexing**: `Matrix.HasFullStructuralRank`,
  `Matrix.hasFullStructuralRank_def`, `Matrix.HasFullStructuralRank.transpose`,
  `Matrix.hasFullStructuralRank_transpose_iff`,
  `Matrix.hasFullStructuralRank_submatrix_equiv_iff`,
  `Matrix.hasFullStructuralRank_submatrix_perm_iff`, `Matrix.nnz_submatrix_equiv`,
  `Matrix.submatrix_perm_mulVec`, `Matrix.submatrix_perm_mulVec_eq_iff`,
  `Matrix.hasFullStructuralRank_of_det_ne_zero`, `Matrix.IsUnit.hasFullStructuralRank`,
  `Matrix.exists_hasFullStructuralRank_not_isUnit_fin_two`,
  `Matrix.exists_perm_rectBandwidth_lt_fin_four`.
- **Compressed Sparse Row & SpMV**: `Matrix.CSR`, `Matrix.CSR.ext`, `Matrix.CSR.rowptr_le_nnz`,
  `Matrix.CSR.rowptr_castSucc_le_succ`, `Matrix.CSR.rowptr_lt_nnz_iff`, `Matrix.CSR.rowSlice`,
  `Matrix.CSR.rowOfIdx`, `Matrix.CSR.toMatrix`, `Matrix.CSR.nnz_toMatrix_le`, `Matrix.CSR.IsStrict`,
  `Matrix.CSR.IsRowSorted`, `Matrix.CSR.isStrict_iff_nnz_toMatrix_eq`,
  `Matrix.CSR.IsStrict.rectBandwidth_toMatrix`, `Matrix.StrictCSR`, `Matrix.StrictCSR.toMatrix`,
  `Matrix.StrictCSR.toMatrix_injective`, `Matrix.toStrictCSR`, `Matrix.StrictCSR.equivMatrix`,
  `Matrix.CSR.mulVec`, `Matrix.CSR.mulVec_eq_toMatrix_mulVec`, `Matrix.CSR.spmv`,
  `Matrix.CSR.spmv_eq`, `Matrix.exists_csr_witness_three_four`.

## References

* Jens Saak, Jonas Schulze, *Diagonally-Addressed Matrix Nicknack: How to improve SpMV
  performance*, arXiv:2307.06305 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Rectangular Matrix Bandwidth -/

section RectBandwidth

variable {R : Type*}

/-- A rectangular matrix `A : Matrix (Fin m) (Fin n) R` has rectangular half-bandwidth at most
`bw` if every entry `A r c` with `|c - r| > bw` vanishes. -/
def HasRectBandwidth [Zero R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (bw : ℕ) : Prop :=
  ∀ (r : Fin m) (c : Fin n), bw < Int.natAbs ((c : ℤ) - (r : ℤ)) → A r c = 0

/-- Definitional unfolding of `Matrix.HasRectBandwidth`. -/
theorem hasRectBandwidth_def [Zero R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (bw : ℕ) :
    A.HasRectBandwidth bw ↔
      ∀ (r : Fin m) (c : Fin n), bw < Int.natAbs ((c : ℤ) - (r : ℤ)) → A r c = 0 :=
  Iff.rfl

/-- Contrapositive characterization of `Matrix.HasRectBandwidth`: every nonzero entry satisfies
`|c - r| ≤ bw`. -/
theorem hasRectBandwidth_iff [Zero R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (bw : ℕ) :
    A.HasRectBandwidth bw ↔
      ∀ (r : Fin m) (c : Fin n), A r c ≠ 0 → Int.natAbs ((c : ℤ) - (r : ℤ)) ≤ bw := by
  refine ⟨fun h r c hrc ↦ not_lt.mp fun hlt ↦ hrc (h r c hlt), fun h r c hlt ↦ ?_⟩
  by_contra hrc
  exact (not_le_of_gt hlt) (h r c hrc)

/-- Monotonicity of `Matrix.HasRectBandwidth` in the bandwidth bound. -/
theorem HasRectBandwidth.mono [Zero R] {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} {bw₁ bw₂ : ℕ}
    (hA : A.HasRectBandwidth bw₁) (hle : bw₁ ≤ bw₂) : A.HasRectBandwidth bw₂ :=
  fun r c hrc ↦ hA r c (lt_of_le_of_lt hle hrc)

/-- The zero matrix has rectangular half-bandwidth at most `bw` for every `bw : ℕ`. -/
theorem hasRectBandwidth_zero [Zero R] {m n : ℕ} (bw : ℕ) :
    (0 : Matrix (Fin m) (Fin n) R).HasRectBandwidth bw :=
  fun _ _ _ ↦ rfl

/-- Closure of `Matrix.HasRectBandwidth` under matrix addition. -/
theorem HasRectBandwidth.add [AddZeroClass R] {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R} {bw : ℕ}
    (hA : A.HasRectBandwidth bw) (hB : B.HasRectBandwidth bw) :
    (A + B).HasRectBandwidth bw := fun r c hrc ↦ by
  simp only [Matrix.add_apply, hA r c hrc, hB r c hrc, add_zero]

/-- Closure of `Matrix.HasRectBandwidth` under negation. -/
theorem HasRectBandwidth.neg [NegZeroClass R] {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} {bw : ℕ}
    (hA : A.HasRectBandwidth bw) : (-A).HasRectBandwidth bw := fun r c hrc ↦ by
  simp only [Matrix.neg_apply, hA r c hrc, neg_zero]

/-- Closure of `Matrix.HasRectBandwidth` under subtraction. -/
theorem HasRectBandwidth.sub [SubNegZeroMonoid R] {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R}
    {bw : ℕ} (hA : A.HasRectBandwidth bw) (hB : B.HasRectBandwidth bw) :
    (A - B).HasRectBandwidth bw := fun r c hrc ↦ by
  simp only [Matrix.sub_apply, hA r c hrc, hB r c hrc, sub_zero]

/-- Closure of `Matrix.HasRectBandwidth` under scalar multiplication. -/
theorem HasRectBandwidth.smul {α : Type*} [Zero R] [SMulZeroClass α R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {bw : ℕ} (c : α) (hA : A.HasRectBandwidth bw) :
    (c • A).HasRectBandwidth bw := fun r i hri ↦ by
  simp only [Matrix.smul_apply, hA r i hri, smul_zero]

/-- A rectangular matrix has half-bandwidth `bw` iff its transpose has half-bandwidth `bw`. -/
theorem hasRectBandwidth_transpose_iff [Zero R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (bw : ℕ) : Aᵀ.HasRectBandwidth bw ↔ A.HasRectBandwidth bw :=
  ⟨fun h r c hrc ↦ h c r (by rwa [← Int.natAbs_neg, neg_sub]),
    fun h r c hrc ↦ h c r (by rwa [← Int.natAbs_neg, neg_sub])⟩

/-- The exact rectangular bandwidth of `A : Matrix (Fin m) (Fin n) R`: the maximum of `|c - r|`
over all nonzero entries `A r c ≠ 0`, defaulting to `0` on the zero matrix. -/
noncomputable def rectBandwidth [Zero R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0).sup
    fun p ↦ Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ))

/-- Definitional unfolding of `Matrix.rectBandwidth`. -/
theorem rectBandwidth_def [Zero R] [DecidableEq R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    A.rectBandwidth =
      (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0).sup
        fun p ↦ Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ)) := by
  classical
  unfold rectBandwidth
  convert rfl

/-- `A` has rectangular half-bandwidth at most `bw` if and only if `A.rectBandwidth ≤ bw`. -/
@[simp]
theorem hasRectBandwidth_iff_rectBandwidth_le [Zero R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (bw : ℕ) :
    A.HasRectBandwidth bw ↔ A.rectBandwidth ≤ bw := by
  classical
  rw [hasRectBandwidth_iff, rectBandwidth_def, Finset.sup_le_iff]
  refine ⟨fun h p hp ↦ ?_, fun h r c hrc ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact h p.1 p.2 hp
  · exact h (r, c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩)

/-- Every matrix has rectangular half-bandwidth bounded by its own `rectBandwidth`. -/
theorem hasRectBandwidth_rectBandwidth [Zero R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    A.HasRectBandwidth A.rectBandwidth :=
  (hasRectBandwidth_iff_rectBandwidth_le A A.rectBandwidth).mpr le_rfl

/-- Every nonzero entry `A r c ≠ 0` satisfies `|c - r| ≤ A.rectBandwidth`. -/
theorem natAbs_sub_le_rectBandwidth_of_ne_zero [Zero R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {r : Fin m} {c : Fin n} (hrc : A r c ≠ 0) :
    Int.natAbs ((c : ℤ) - (r : ℤ)) ≤ A.rectBandwidth :=
  (hasRectBandwidth_iff A A.rectBandwidth).mp (hasRectBandwidth_rectBandwidth A) r c hrc

/-- Signed integer bound `|(c : ℤ) - (r : ℤ)| ≤ A.rectBandwidth` for any nonzero entry `A r c`. -/
theorem abs_sub_le_rectBandwidth_of_ne_zero [Zero R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {r : Fin m} {c : Fin n} (hrc : A r c ≠ 0) :
    |(c : ℤ) - (r : ℤ)| ≤ (A.rectBandwidth : ℤ) := by
  calc
    |(c : ℤ) - (r : ℤ)| = (Int.natAbs ((c : ℤ) - (r : ℤ)) : ℤ) := (Int.natCast_natAbs _).symm
    _ ≤ (A.rectBandwidth : ℤ) := Int.ofNat_le.mpr (natAbs_sub_le_rectBandwidth_of_ne_zero hrc)

/-- Every nonzero entry `A r c ≠ 0` has diagonal offset `c - r` in
`[-A.rectBandwidth, A.rectBandwidth]`. -/
theorem sub_mem_Icc_rectBandwidth_of_ne_zero [Zero R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {r : Fin m} {c : Fin n} (hrc : A r c ≠ 0) :
    (c : ℤ) - (r : ℤ) ∈ Finset.Icc (-(A.rectBandwidth : ℤ)) (A.rectBandwidth : ℤ) :=
  Finset.mem_Icc.mpr (abs_le.mp (abs_sub_le_rectBandwidth_of_ne_zero hrc))

/-- Any entry strictly outside `A.rectBandwidth` vanishes. -/
theorem apply_eq_zero_of_rectBandwidth_lt [Zero R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {r : Fin m} {c : Fin n}
    (hlt : A.rectBandwidth < Int.natAbs ((c : ℤ) - (r : ℤ))) : A r c = 0 :=
  hasRectBandwidth_rectBandwidth A r c hlt

/-- Every nonzero matrix attains its rectangular bandwidth at some nonzero entry. -/
theorem exists_ne_zero_natAbs_sub_eq_rectBandwidth [Zero R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hA : A ≠ 0) :
    ∃ (r : Fin m) (c : Fin n), A r c ≠ 0 ∧ Int.natAbs ((c : ℤ) - (r : ℤ)) = A.rectBandwidth := by
  classical
  let s : Finset (Fin m × Fin n) := Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hA
    ext r c
    by_contra hrc
    have hmem : (r, c) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨⟨r, c⟩, hmem, hmax⟩ := s.exists_mem_eq_sup hne fun p ↦ Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ))
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact ⟨r, c, hmem, by rw [rectBandwidth_def]; exact hmax.symm⟩

/-- The zero matrix has rectangular bandwidth `0`. -/
@[simp]
theorem rectBandwidth_zero [Zero R] (m n : ℕ) :
    (0 : Matrix (Fin m) (Fin n) R).rectBandwidth = 0 :=
  Nat.eq_zero_of_le_zero <| (hasRectBandwidth_iff_rectBandwidth_le _ 0).mp (hasRectBandwidth_zero 0)

/-- Every square diagonal matrix has rectangular bandwidth `0`. -/
@[simp]
theorem rectBandwidth_diagonal [Zero R] {n : ℕ} (d : Fin n → R) :
    (diagonal d).rectBandwidth = 0 := by
  refine Nat.eq_zero_of_le_zero ((hasRectBandwidth_iff_rectBandwidth_le _ 0).mp ?_)
  intro r c hrc
  exact diagonal_apply_ne d fun heq ↦ by subst heq; simp at hrc

/-- The identity matrix has rectangular bandwidth `0`. -/
@[simp]
theorem rectBandwidth_one [Zero R] [One R] (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R).rectBandwidth = 0 := by
  rw [← diagonal_one]
  exact rectBandwidth_diagonal (fun _ ↦ (1 : R))

/-- Transposing a rectangular matrix preserves `rectBandwidth`. -/
@[simp]
theorem rectBandwidth_transpose [Zero R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    Aᵀ.rectBandwidth = A.rectBandwidth :=
  le_antisymm
    ((hasRectBandwidth_iff_rectBandwidth_le _ _).mp
      ((hasRectBandwidth_transpose_iff A _).mpr (hasRectBandwidth_rectBandwidth A)))
    ((hasRectBandwidth_iff_rectBandwidth_le _ _).mp
      ((hasRectBandwidth_transpose_iff A _).mp (hasRectBandwidth_rectBandwidth Aᵀ)))

/-- Negation preserves `rectBandwidth`. -/
@[simp]
theorem rectBandwidth_neg [AddGroup R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    (-A).rectBandwidth = A.rectBandwidth := by
  refine le_antisymm ((hasRectBandwidth_iff_rectBandwidth_le _ _).mp
    (hasRectBandwidth_rectBandwidth A).neg) ?_
  have h : (-(-A)).rectBandwidth ≤ (-A).rectBandwidth :=
    (hasRectBandwidth_iff_rectBandwidth_le _ _).mp (hasRectBandwidth_rectBandwidth (-A)).neg
  simpa only [neg_neg] using h

/-- Subadditivity of `rectBandwidth` under matrix addition. -/
theorem rectBandwidth_add_le [AddZeroClass R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) :
    (A + B).rectBandwidth ≤ max A.rectBandwidth B.rectBandwidth := by
  rw [← hasRectBandwidth_iff_rectBandwidth_le]
  exact ((hasRectBandwidth_rectBandwidth A).mono (le_max_left _ _)).add
    ((hasRectBandwidth_rectBandwidth B).mono (le_max_right _ _))

/-- Scalar multiplication does not increase `rectBandwidth`. -/
theorem rectBandwidth_smul_le {α : Type*} [Zero R] [SMulZeroClass α R] {m n : ℕ}
    (c : α) (A : Matrix (Fin m) (Fin n) R) :
    (c • A).rectBandwidth ≤ A.rectBandwidth :=
  (hasRectBandwidth_iff_rectBandwidth_le _ _).mp ((hasRectBandwidth_rectBandwidth A).smul c)

/-- Scaling by a nonzero scalar preserves `rectBandwidth` when there are no zero scalar divisors. -/
theorem rectBandwidth_smul {α : Type*} [Zero α] [Zero R] [SMulZeroClass α R]
    [NoZeroSMulDivisors α R] {m n : ℕ} {c : α} (hc : c ≠ 0) (A : Matrix (Fin m) (Fin n) R) :
    (c • A).rectBandwidth = A.rectBandwidth := by
  refine le_antisymm (rectBandwidth_smul_le c A) ?_
  rw [← hasRectBandwidth_iff_rectBandwidth_le, hasRectBandwidth_iff]
  intro r i hri
  exact natAbs_sub_le_rectBandwidth_of_ne_zero fun h0 ↦
    (eq_zero_or_eq_zero_of_smul_eq_zero h0).elim hc hri

/-- Dimension upper bound `A.rectBandwidth ≤ max (m - 1) (n - 1)`. -/
theorem rectBandwidth_le_max_pred [Zero R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    A.rectBandwidth ≤ max (m - 1) (n - 1) := by
  rw [← hasRectBandwidth_iff_rectBandwidth_le, hasRectBandwidth_iff]
  intro r c _
  omega

/-- For any nonzero matrix `A : Matrix (Fin m) (Fin n) R`, `A.rectBandwidth < max m n`. -/
theorem rectBandwidth_lt_max_of_ne_zero [Zero R] {m n : ℕ} {A : Matrix (Fin m) (Fin n) R}
    (hA : A ≠ 0) : A.rectBandwidth < max m n := by
  obtain ⟨r, c, -, -⟩ := exists_ne_zero_natAbs_sub_eq_rectBandwidth hA
  have hm : 0 < m := r.pos
  have hn : 0 < n := c.pos
  have hle := rectBandwidth_le_max_pred A
  omega

/-- On square matrices, `HasRectBandwidth` coincides with `Matrix.HasBandwidth`. -/
theorem hasRectBandwidth_iff_hasBandwidth [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (bw : ℕ) : A.HasRectBandwidth bw ↔ A.HasBandwidth bw := by
  rw [hasRectBandwidth_def, hasBandwidth_def]
  exact ⟨fun h i j hij ↦ h i j (by rwa [← Int.natAbs_neg, neg_sub]),
    fun h i j hij ↦ h i j (by rwa [← Int.natAbs_neg, neg_sub])⟩

/-- On square matrices, `A.HasBandwidth bw ↔ A.rectBandwidth ≤ bw`. -/
theorem hasBandwidth_iff_rectBandwidth_le [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (bw : ℕ) : A.HasBandwidth bw ↔ A.rectBandwidth ≤ bw :=
  (hasRectBandwidth_iff_hasBandwidth A bw).symm.trans (hasRectBandwidth_iff_rectBandwidth_le A bw)

/-- Every square matrix satisfies `A.HasBandwidth A.rectBandwidth`. -/
theorem hasBandwidth_rectBandwidth [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.HasBandwidth A.rectBandwidth :=
  (hasBandwidth_iff_rectBandwidth_le A A.rectBandwidth).mpr le_rfl

/-- On square matrices, symmetric `(bw, bw)`-bandedness `A.IsBanded bw bw` is equivalent to
`A.rectBandwidth ≤ bw`. -/
theorem isBanded_symm_iff_rectBandwidth_le [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (bw : ℕ) : A.IsBanded bw bw ↔ A.rectBandwidth ≤ bw := by
  rw [← hasRectBandwidth_iff_rectBandwidth_le, hasRectBandwidth_def, isBanded_def]
  refine ⟨fun h r c hrc ↦ h r c ?_, fun h r c hrc ↦ h r c ?_⟩ <;> omega

/-- Every square matrix is `(A.rectBandwidth, A.rectBandwidth)`-banded. -/
theorem isBanded_rectBandwidth [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.IsBanded A.rectBandwidth A.rectBandwidth :=
  (isBanded_symm_iff_rectBandwidth_le A A.rectBandwidth).mpr le_rfl

/-- The nonzero diagonal set `A.nonzeroDiagSet` lies in `[-A.rectBandwidth, A.rectBandwidth]`. -/
theorem nonzeroDiagSet_subset_Icc_rectBandwidth [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.nonzeroDiagSet ⊆ Finset.Icc (-(A.rectBandwidth : ℤ)) (A.rectBandwidth : ℤ) :=
  isBanded_iff_nonzeroDiagSet_subset.mp (isBanded_rectBandwidth A)

end RectBandwidth

/-! ### 2. Structural Rank and Permutation Reindexing -/

section StructuralRank

variable {R : Type*}

/-- A square matrix `A : Matrix n n R` has full structural rank if it admits a zero-free
transversal, i.e. a permutation `σ : Equiv.Perm n` with `A i (σ i) ≠ 0` for all `i : n`. -/
def HasFullStructuralRank [Zero R] {n : Type*} (A : Matrix n n R) : Prop :=
  ∃ σ : Equiv.Perm n, ∀ i : n, A i (σ i) ≠ 0

/-- Definitional unfolding of `Matrix.HasFullStructuralRank`. -/
theorem hasFullStructuralRank_def [Zero R] {n : Type*} (A : Matrix n n R) :
    A.HasFullStructuralRank ↔ ∃ σ : Equiv.Perm n, ∀ i : n, A i (σ i) ≠ 0 :=
  Iff.rfl

/-- Transposition preserves full structural rank. -/
theorem HasFullStructuralRank.transpose [Zero R] {n : Type*} {A : Matrix n n R}
    (hA : A.HasFullStructuralRank) : Aᵀ.HasFullStructuralRank := by
  obtain ⟨σ, hσ⟩ := hA
  exact ⟨σ.symm, fun j ↦ by
    simpa only [transpose_apply, Equiv.apply_symm_apply] using hσ (σ.symm j)⟩

/-- A square matrix has full structural rank if and only if its transpose does. -/
@[simp]
theorem hasFullStructuralRank_transpose_iff [Zero R] {n : Type*} (A : Matrix n n R) :
    Aᵀ.HasFullStructuralRank ↔ A.HasFullStructuralRank :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using h.transpose, HasFullStructuralRank.transpose⟩

/-- Bijective row and column reindexing preserves full structural rank. -/
theorem hasFullStructuralRank_submatrix_equiv_iff [Zero R] {n n' : Type*} (A : Matrix n n R)
    (ρ κ : n' ≃ n) : (A.submatrix ρ κ).HasFullStructuralRank ↔ A.HasFullStructuralRank := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨ρ.symm.trans (τ.trans κ), fun i ↦ by
      simpa only [submatrix_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using hτ (ρ.symm i)⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨ρ.trans (σ.trans κ.symm), fun i' ↦ by
      simpa only [submatrix_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using hσ (ρ i')⟩

/-- Row and column permutations preserve full structural rank. -/
@[simp]
theorem hasFullStructuralRank_submatrix_perm_iff [Zero R] {n : Type*} (A : Matrix n n R)
    (ρ κ : Equiv.Perm n) : (A.submatrix ρ κ).HasFullStructuralRank ↔ A.HasFullStructuralRank :=
  hasFullStructuralRank_submatrix_equiv_iff A ρ κ

/-- Bijective row and column reindexing preserves the number of nonzero entries `Matrix.nnz`. -/
@[simp]
theorem nnz_submatrix_equiv [Zero R] {m n m' n' : Type*} (A : Matrix m n R)
    (ρ : m' ≃ m) (κ : n' ≃ n) : (A.submatrix ρ κ).nnz = A.nnz := by
  rw [nnz_def, nnz_def]
  have himg : Prod.map ρ κ '' (A.submatrix ρ κ).sparsityPattern = A.sparsityPattern := by
    ext ⟨i, j⟩
    simp only [Set.mem_image, mem_sparsityPattern_iff, submatrix_apply, Prod.map_apply, Prod.exists]
    refine ⟨fun ⟨a, b, hab, h⟩ ↦ ?_, fun hij ↦ ⟨ρ.symm i, κ.symm j, ?_, by simp⟩⟩
    · cases h; exact hab
    · simpa only [Equiv.apply_symm_apply] using hij
  rw [← himg, Set.ncard_image_of_injective _ (ρ.injective.prodMap κ.injective)]

/-- Symmetric permutation covariance of matrix-vector multiplication over any semiring. -/
theorem submatrix_perm_mulVec [Semiring R] {n : Type*} [Fintype n] (A : Matrix n n R)
    (σ : Equiv.Perm n) (x : n → R) :
    (A.submatrix σ σ) *ᵥ (x ∘ σ) = (A *ᵥ x) ∘ σ := by
  ext i
  simp only [mulVec, submatrix_apply, Function.comp_apply, dotProduct]
  exact Fintype.sum_equiv σ _ (fun j ↦ A (σ i) j * x j) fun _ ↦ rfl

/-- Solving a linear system after symmetric permutation reindexing is equivalent to solving the
original linear system. -/
theorem submatrix_perm_mulVec_eq_iff [Semiring R] {n : Type*} [Fintype n] (A : Matrix n n R)
    (σ : Equiv.Perm n) (x b : n → R) :
    (A.submatrix σ σ) *ᵥ (x ∘ σ) = b ∘ σ ↔ A *ᵥ x = b := by
  rw [submatrix_perm_mulVec]
  exact ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (σ.symm i), fun h ↦ by rw [h]⟩

/-- By the Leibniz determinant expansion, any matrix over a commutative ring with `A.det ≠ 0` has
full structural rank. -/
theorem hasFullStructuralRank_of_det_ne_zero [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (h : A.det ≠ 0) : A.HasFullStructuralRank := by
  rw [det_apply'] at h
  obtain ⟨τ, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨τ.symm, fun j h0 ↦ hterm ?_⟩
  have hprod0 : (∏ i : n, A (τ i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (τ.symm j)) (by simpa using h0)
  rw [hprod0, mul_zero]

/-- Over a nontrivial commutative ring, every invertible matrix has full structural rank. -/
theorem IsUnit.hasFullStructuralRank [CommRing R] [Nontrivial R] {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n R} (h : IsUnit A) : A.HasFullStructuralRank :=
  hasFullStructuralRank_of_det_ne_zero (A.isUnit_iff_isUnit_det.mp h).ne_zero

/-- Strict separation from nonsingularity: the `2 × 2` all-ones integer matrix has full structural
rank but is not invertible. -/
theorem exists_hasFullStructuralRank_not_isUnit_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.HasFullStructuralRank ∧ ¬ IsUnit A := by
  refine ⟨Matrix.of fun _ _ ↦ 1, ⟨1, fun i ↦ by simp⟩, fun hunit ↦ ?_⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have h0 : (Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℤ))).det = 0 := by rw [det_fin_two]; simp
  rw [h0] at hdet
  exact not_isUnit_zero hdet

/-- Bandwidth reduction witness on `Fin 4`: there exists a matrix with full structural rank and
rectangular bandwidth `3` whose symmetric permutation by `(0 2)` has bandwidth `1`. -/
theorem exists_perm_rectBandwidth_lt_fin_four :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (σ : Equiv.Perm (Fin 4)),
      A.HasFullStructuralRank ∧ A.rectBandwidth = 3 ∧ (A.submatrix σ σ).rectBandwidth = 1 := by
  let A : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun i j ↦ if i = j ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1 else 0
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  refine ⟨A, σ, ⟨1, fun i ↦ by simp [A]⟩, ?_, ?_⟩
  · refine le_antisymm (le_trans (rectBandwidth_le_max_pred A) (by decide)) ?_
    have h03 : A 0 3 ≠ 0 := by simp [A]
    simpa using natAbs_sub_le_rectBandwidth_of_ne_zero h03
  · refine le_antisymm ?_ ?_
    · rw [← hasRectBandwidth_iff_rectBandwidth_le]
      intro r c hrc
      simp only [A, σ, submatrix_apply, Matrix.of_apply, Equiv.swap_apply_def]
      revert r c hrc
      decide
    · have h23 : (A.submatrix σ σ) 2 3 ≠ 0 := by
        have hσ2 : σ 2 = 0 := by decide
        have hσ3 : σ 3 = 3 := by decide
        simp [A, hσ2, hσ3]
      simpa using natAbs_sub_le_rectBandwidth_of_ne_zero h23

end StructuralRank

/-! ### 3. Compressed Sparse Row (CSR) Storage and Sparse Matrix-Vector Multiplication -/

section CompressedSparseRow

/-- General Compressed Sparse Row (CSR) representation of an `m × n` matrix with `nnz` stored
slots over `R`, consisting of monotone row pointers `rowptr : Fin (m + 1) → ℕ` from `0` to `nnz`,
column indices `colids : Fin nnz → Fin n` injective on each row slice, and values
`values : Fin nnz → R`. -/
@[ext]
structure CSR (m n nnz : ℕ) (R : Type*) where
  /-- Row pointer offsets of length `m + 1`, with `rowptr 0 = 0` and `rowptr (Fin.last m) = nnz`. -/
  rowptr : Fin (m + 1) → ℕ
  /-- Column indices for the `nnz` stored entries. -/
  colids : Fin nnz → Fin n
  /-- Matrix entry values corresponding to each stored slot. -/
  values : Fin nnz → R
  /-- Initial row pointer vanishes. -/
  rowptr_zero : rowptr 0 = 0
  /-- Terminal row pointer equals the slot count `nnz`. -/
  rowptr_last : rowptr (Fin.last m) = nnz
  /-- Row pointers are monotone nondecreasing. -/
  rowptr_mono : Monotone rowptr
  /-- Column indices are duplicate-free within every row slice. -/
  colids_nodup_per_row :
    ∀ (r : Fin m) (i j : Fin nnz),
      rowptr r.castSucc ≤ i.val → i.val < rowptr r.succ →
      rowptr r.castSucc ≤ j.val → j.val < rowptr r.succ →
      colids i = colids j → i = j

namespace CSR

section Basic

variable {m n nnz : ℕ} {R : Type*}

/-- Every row pointer is bounded above by `nnz`. -/
theorem rowptr_le_nnz (C : CSR m n nnz R) (r : Fin (m + 1)) : C.rowptr r ≤ nnz :=
  (C.rowptr_mono (Fin.le_last r)).trans_eq C.rowptr_last

/-- Adjacent row pointers satisfy `C.rowptr r.castSucc ≤ C.rowptr r.succ`. -/
theorem rowptr_castSucc_le_succ (C : CSR m n nnz R) (r : Fin m) :
    C.rowptr r.castSucc ≤ C.rowptr r.succ :=
  C.rowptr_mono (Fin.castSucc_le_succ r)

/-- A row pointer `C.rowptr r` is strictly less than `nnz` if and only if some row `r' ≥ r`
contains at least one stored slot. -/
theorem rowptr_lt_nnz_iff (C : CSR m n nnz R) (r : Fin (m + 1)) :
    C.rowptr r < nnz ↔
      ∃ r' : Fin m, r ≤ r'.castSucc ∧ C.rowptr r'.castSucc < C.rowptr r'.succ := by
  constructor
  · intro hr
    by_contra hnone
    push Not at hnone
    have hconst : ∀ k : ℕ, (hk : k ≤ m) → r.val ≤ k →
        C.rowptr r = C.rowptr ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k hk hrk
      induction k with
      | zero =>
        have hr0 : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hrk)
        subst hr0; rfl
      | succ k ih =>
        by_cases heq : r.val = k + 1
        · exact congrArg C.rowptr (Fin.ext heq)
        · have hle_k : r.val ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hrk heq)
          let rk : Fin m := ⟨k, hk⟩
          have hstep := le_antisymm (C.rowptr_castSucc_le_succ rk) (hnone rk hle_k)
          exact (ih (Nat.le_of_succ_le hk) hle_k).trans hstep
    have hlast := hconst m le_rfl (Nat.le_of_lt_succ r.isLt)
    rw [show (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m from rfl,
      C.rowptr_last] at hlast
    omega
  · rintro ⟨r', hr, hlt⟩
    exact lt_of_le_of_lt (C.rowptr_mono hr) (lt_of_lt_of_le hlt (C.rowptr_le_nnz r'.succ))

/-- The finite set of CSR storage indices belonging to row `r : Fin m`. -/
def rowSlice (C : CSR m n nnz R) (r : Fin m) : Finset (Fin nnz) :=
  Finset.univ.filter fun i : Fin nnz ↦ C.rowptr r.castSucc ≤ i.val ∧ i.val < C.rowptr r.succ

/-- Definitional unfolding of `CSR.rowSlice`. -/
theorem rowSlice_def (C : CSR m n nnz R) (r : Fin m) :
    C.rowSlice r =
      Finset.univ.filter fun i : Fin nnz ↦ C.rowptr r.castSucc ≤ i.val ∧ i.val < C.rowptr r.succ :=
  rfl

/-- Membership characterization for `CSR.rowSlice`. -/
@[simp, grind =]
theorem mem_rowSlice_iff (C : CSR m n nnz R) (r : Fin m) (i : Fin nnz) :
    i ∈ C.rowSlice r ↔ C.rowptr r.castSucc ≤ i.val ∧ i.val < C.rowptr r.succ := by
  simp [rowSlice_def]

/-- The cardinality of the `r`-th row slice equals `C.rowptr r.succ - C.rowptr r.castSucc`. -/
@[simp]
theorem card_rowSlice (C : CSR m n nnz R) (r : Fin m) :
    (C.rowSlice r).card = C.rowptr r.succ - C.rowptr r.castSucc := by
  have hle : C.rowptr r.succ ≤ nnz := C.rowptr_le_nnz r.succ
  let e : C.rowSlice r ≃ Finset.Ico (C.rowptr r.castSucc) (C.rowptr r.succ) :=
    { toFun := fun i ↦ ⟨i.val.val, Finset.mem_Ico.mpr ((mem_rowSlice_iff C r i.val).mp i.property)⟩
      invFun := fun k ↦
        ⟨⟨k.val, lt_of_lt_of_le (Finset.mem_Ico.mp k.property).2 hle⟩,
          (mem_rowSlice_iff C r _).mpr (Finset.mem_Ico.mp k.property)⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, Nat.card_Ico]

private theorem rowSlice_disjoint_aux (C : CSR m n nnz R) {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂)
    {i : Fin nnz} (h₁ : i ∈ C.rowSlice r₁) (h₂ : i ∈ C.rowSlice r₂) : False := by
  rw [mem_rowSlice_iff] at h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : C.rowptr r₁.succ ≤ C.rowptr r₂.castSucc := C.rowptr_mono hlt
    omega
  · have hmono : C.rowptr r₂.succ ≤ C.rowptr r₁.castSucc := C.rowptr_mono hgt
    omega

/-- Distinct rows have disjoint row slices. -/
theorem disjoint_rowSlice (C : CSR m n nnz R) {r₁ r₂ : Fin m} (h : r₁ ≠ r₂) :
    Disjoint (C.rowSlice r₁) (C.rowSlice r₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ rowSlice_disjoint_aux C h h₁ h₂

/-- The unique owning row `r : Fin m` of a CSR storage index `i : Fin nnz`, computed as the
largest row index `r` with `C.rowptr r.castSucc ≤ i.val`. -/
def rowOfIdx (C : CSR m n nnz R) (i : Fin nnz) : Fin m :=
  (Finset.univ.filter fun r : Fin m ↦ C.rowptr r.castSucc ≤ i.val).max' <| by
    have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
      subst hm0
      have h0 := C.rowptr_last
      rw [show Fin.last 0 = 0 from rfl, C.rowptr_zero] at h0
      exact absurd i.isLt (by omega)
    refine ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [show (⟨0, hm⟩ : Fin m).castSucc = 0 from rfl, C.rowptr_zero]
    exact Nat.zero_le _

/-- Definitional unfolding of `CSR.rowOfIdx`. -/
theorem rowOfIdx_def (C : CSR m n nnz R) (i : Fin nnz) :
    C.rowOfIdx i =
      (Finset.univ.filter fun r : Fin m ↦ C.rowptr r.castSucc ≤ i.val).max' (by
        have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
          subst hm0; have h0 := C.rowptr_last
          rw [show Fin.last 0 = 0 from rfl, C.rowptr_zero] at h0
          exact absurd i.isLt (by omega)
        refine ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [show (⟨0, hm⟩ : Fin m).castSucc = 0 from rfl, C.rowptr_zero]
        exact Nat.zero_le _) :=
  rfl

/-- Lower row-pointer bound for the owning row `C.rowOfIdx i`. -/
theorem rowptr_castSucc_le_rowOfIdx (C : CSR m n nnz R) (i : Fin nnz) :
    C.rowptr (C.rowOfIdx i).castSucc ≤ i.val := by
  rw [rowOfIdx_def]
  exact (Finset.mem_filter.mp
    (Finset.max'_mem (Finset.univ.filter fun r : Fin m ↦ C.rowptr r.castSucc ≤ i.val) _)).2

/-- Strict upper row-pointer bound for the owning row `C.rowOfIdx i`. -/
theorem lt_rowptr_succ_rowOfIdx (C : CSR m n nnz R) (i : Fin nnz) :
    i.val < C.rowptr (C.rowOfIdx i).succ := by
  by_cases hlast : (C.rowOfIdx i).val + 1 = m
  · have hsucc : (C.rowOfIdx i).succ = Fin.last m := Fin.ext hlast
    rw [hsucc, C.rowptr_last]
    exact i.isLt
  · have hm : (C.rowOfIdx i).val + 1 < m := Nat.lt_of_le_of_ne (C.rowOfIdx i).isLt hlast
    let r' : Fin m := ⟨(C.rowOfIdx i).val + 1, hm⟩
    by_contra hle
    push Not at hle
    have hmem : r' ∈ Finset.univ.filter fun r : Fin m ↦ C.rowptr r.castSucc ≤ i.val :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    exact (not_le_of_gt (Nat.lt_succ_self (C.rowOfIdx i))) (Finset.le_max' _ r' hmem)

/-- Every storage slot `i` belongs to the row slice of `C.rowOfIdx i`. -/
theorem mem_rowSlice_rowOfIdx (C : CSR m n nnz R) (i : Fin nnz) :
    i ∈ C.rowSlice (C.rowOfIdx i) :=
  (mem_rowSlice_iff C (C.rowOfIdx i) i).mpr
    ⟨C.rowptr_castSucc_le_rowOfIdx i, C.lt_rowptr_succ_rowOfIdx i⟩

/-- Characterization of `C.rowOfIdx i = r`: it holds iff `i` lies in row `r`'s pointer range. -/
@[simp]
theorem rowOfIdx_eq_iff (C : CSR m n nnz R) (i : Fin nnz) (r : Fin m) :
    C.rowOfIdx i = r ↔ C.rowptr r.castSucc ≤ i.val ∧ i.val < C.rowptr r.succ := by
  refine ⟨fun h ↦ h ▸ ⟨C.rowptr_castSucc_le_rowOfIdx i, C.lt_rowptr_succ_rowOfIdx i⟩, fun hr ↦ ?_⟩
  by_contra hne
  exact rowSlice_disjoint_aux C hne (C.mem_rowSlice_rowOfIdx i) ((C.mem_rowSlice_iff r i).mpr hr)

/-- Every storage slot `i : Fin nnz` belongs to a unique row slice `C.rowSlice r`. -/
theorem existsUnique_mem_rowSlice (C : CSR m n nnz R) (i : Fin nnz) :
    ∃! r : Fin m, i ∈ C.rowSlice r :=
  ⟨C.rowOfIdx i, C.mem_rowSlice_rowOfIdx i, fun r hr ↦
    ((C.rowOfIdx_eq_iff i r).mpr ((C.mem_rowSlice_iff r i).mp hr)).symm⟩

/-- The row slices partition `Finset.univ : Finset (Fin nnz)`. -/
@[simp]
theorem biUnion_rowSlice (C : CSR m n nnz R) :
    Finset.univ.biUnion C.rowSlice = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨C.rowOfIdx i, C.mem_rowSlice_rowOfIdx i⟩

/-- The row-slice cardinalities sum to `nnz`. -/
theorem sum_card_rowSlice (C : CSR m n nnz R) :
    ∑ r : Fin m, (C.rowSlice r).card = nnz := by
  rw [← Finset.card_biUnion (fun r₁ _ r₂ _ h ↦ C.disjoint_rowSlice h), C.biUnion_rowSlice,
    Finset.card_univ, Fintype.card_fin]

/-- The row-pointer increments `rowptr (r + 1) - rowptr r` sum to `nnz`. -/
@[simp]
theorem sum_rowptr_succ_sub_castSucc (C : CSR m n nnz R) :
    ∑ r : Fin m, (C.rowptr r.succ - C.rowptr r.castSucc) = nnz := by
  simpa only [C.card_rowSlice] using C.sum_card_rowSlice

end Basic

section ToMatrix

variable {m n nnz : ℕ} {R : Type*}

/-- Matrix reconstruction from a CSR representation over any additive commutative monoid. -/
def toMatrix [AddCommMonoid R] (C : CSR m n nnz R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun r c ↦ ∑ i ∈ C.rowSlice r, if C.colids i = c then C.values i else 0

/-- Definitional unfolding of `CSR.toMatrix`. -/
theorem toMatrix_def [AddCommMonoid R] (C : CSR m n nnz R) :
    C.toMatrix =
      Matrix.of fun r c ↦ ∑ i ∈ C.rowSlice r, if C.colids i = c then C.values i else 0 :=
  rfl

/-- Entrywise formula for `CSR.toMatrix`. -/
theorem toMatrix_apply [AddCommMonoid R] (C : CSR m n nnz R) (r : Fin m) (c : Fin n) :
    C.toMatrix r c = ∑ i ∈ C.rowSlice r, if C.colids i = c then C.values i else 0 :=
  rfl

/-- Evaluating `C.toMatrix` at `(r, C.colids i)` for `i ∈ C.rowSlice r` recovers `C.values i`. -/
@[simp, grind =]
theorem toMatrix_apply_colids_of_mem_rowSlice [AddCommMonoid R] (C : CSR m n nnz R)
    {r : Fin m} {i : Fin nnz} (hi : i ∈ C.rowSlice r) :
    C.toMatrix r (C.colids i) = C.values i := by
  rw [toMatrix_apply, Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    have hi' := (C.mem_rowSlice_iff r i).mp hi
    have hj' := (C.mem_rowSlice_iff r j).mp hj
    have hcol : C.colids j ≠ C.colids i := fun heq ↦
      hne (C.colids_nodup_per_row r j i hj'.1 hj'.2 hi'.1 hi'.2 heq)
    simp [hcol]
  · intro hnot
    exact (hnot hi).elim

/-- Evaluating `C.toMatrix` at `(C.rowOfIdx i, C.colids i)` recovers `C.values i`. -/
theorem toMatrix_rowOfIdx_colids [AddCommMonoid R] (C : CSR m n nnz R) (i : Fin nnz) :
    C.toMatrix (C.rowOfIdx i) (C.colids i) = C.values i :=
  C.toMatrix_apply_colids_of_mem_rowSlice (C.mem_rowSlice_rowOfIdx i)

/-- If column `c` does not appear among `C.rowSlice r`, then `C.toMatrix r c = 0`. -/
theorem toMatrix_apply_eq_zero_of_forall_colids_ne [AddCommMonoid R] (C : CSR m n nnz R)
    {r : Fin m} {c : Fin n} (hc : ∀ i ∈ C.rowSlice r, C.colids i ≠ c) :
    C.toMatrix r c = 0 := by
  rw [toMatrix_apply]
  exact Finset.sum_eq_zero fun i hi ↦ by simp [hc i hi]

private lemma idxPair_injective (C : CSR m n nnz R) :
    Function.Injective (fun i : Fin nnz ↦ (C.rowOfIdx i, C.colids i)) := by
  intro i j hij
  rcases Prod.mk.inj hij with ⟨hr, hc⟩
  have hi := C.mem_rowSlice_rowOfIdx i
  have hj := C.mem_rowSlice_rowOfIdx j
  rw [← hr] at hj
  rw [C.mem_rowSlice_iff] at hi hj
  exact C.colids_nodup_per_row (C.rowOfIdx i) i j hi.1 hi.2 hj.1 hj.2 hc

private lemma sparsityPattern_toMatrix_subset [AddCommMonoid R] (C : CSR m n nnz R) :
    C.toMatrix.sparsityPattern ⊆ Set.range fun i : Fin nnz ↦ (C.rowOfIdx i, C.colids i) := by
  rintro ⟨r, c⟩ hrc
  rw [mem_sparsityPattern_iff] at hrc
  by_contra hnot
  apply hrc
  refine C.toMatrix_apply_eq_zero_of_forall_colids_ne fun i hi hcol ↦ hnot ⟨i, ?_⟩
  exact Prod.ext ((C.rowOfIdx_eq_iff i r).mpr ((C.mem_rowSlice_iff r i).mp hi)) hcol

/-- The number of nonzero entries in `C.toMatrix` is at most the CSR slot count `nnz`. -/
theorem nnz_toMatrix_le [AddCommMonoid R] (C : CSR m n nnz R) : C.toMatrix.nnz ≤ nnz := by
  rw [nnz_def]
  have hcard : (Set.range fun i : Fin nnz ↦ (C.rowOfIdx i, C.colids i)).ncard = nnz := by
    rw [Set.ncard_range_of_injective (idxPair_injective C), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  exact (Set.ncard_le_ncard (sparsityPattern_toMatrix_subset C) (Set.toFinite _)).trans_eq hcard

/-- A CSR representation is *strict* (zero-free) if every stored value is nonzero. -/
def IsStrict [Zero R] (C : CSR m n nnz R) : Prop :=
  ∀ i : Fin nnz, C.values i ≠ 0

/-- Definitional unfolding of `CSR.IsStrict`. -/
theorem isStrict_def [Zero R] (C : CSR m n nnz R) :
    C.IsStrict ↔ ∀ i : Fin nnz, C.values i ≠ 0 :=
  Iff.rfl

/-- A CSR representation is *row-sorted* if column indices strictly increase inside each row. -/
def IsRowSorted (C : CSR m n nnz R) : Prop :=
  ∀ (r : Fin m) (i j : Fin nnz),
    C.rowptr r.castSucc ≤ i.val → i.val < j.val → j.val < C.rowptr r.succ →
    C.colids i < C.colids j

/-- Definitional unfolding of `CSR.IsRowSorted`. -/
theorem isRowSorted_def (C : CSR m n nnz R) :
    C.IsRowSorted ↔
      ∀ (r : Fin m) (i j : Fin nnz),
        C.rowptr r.castSucc ≤ i.val → i.val < j.val → j.val < C.rowptr r.succ →
        C.colids i < C.colids j :=
  Iff.rfl

/-- A CSR representation is strict if and only if `C.toMatrix.nnz = nnz`. -/
theorem isStrict_iff_nnz_toMatrix_eq [AddCommMonoid R] (C : CSR m n nnz R) :
    C.IsStrict ↔ C.toMatrix.nnz = nnz := by
  let imgSet : Set (Fin m × Fin n) := Set.range fun i : Fin nnz ↦ (C.rowOfIdx i, C.colids i)
  have hcard : imgSet.ncard = nnz := by
    rw [Set.ncard_range_of_injective (idxPair_injective C), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  constructor
  · intro hstrict
    have heq : C.toMatrix.sparsityPattern = imgSet := by
      refine Set.Subset.antisymm (sparsityPattern_toMatrix_subset C) ?_
      rintro _ ⟨i, rfl⟩
      rw [mem_sparsityPattern_iff, C.toMatrix_rowOfIdx_colids]
      exact hstrict i
    rw [nnz_def, heq, hcard]
  · intro hnnz i
    rw [nnz_def] at hnnz
    have heq : C.toMatrix.sparsityPattern = imgSet :=
      Set.eq_of_subset_of_ncard_le (sparsityPattern_toMatrix_subset C)
        (by rw [hnnz, hcard]) (Set.toFinite _)
    have hmem : (C.rowOfIdx i, C.colids i) ∈ C.toMatrix.sparsityPattern := heq ▸ ⟨i, rfl⟩
    simpa [mem_sparsityPattern_iff, C.toMatrix_rowOfIdx_colids] using hmem

/-- For any strict CSR representation `C`, the rectangular bandwidth of `C.toMatrix` equals the
supremum of `|C.colids i - C.rowOfIdx i|` over all stored slots `i : Fin nnz`. -/
theorem IsStrict.rectBandwidth_toMatrix [AddCommMonoid R] {C : CSR m n nnz R}
    (hC : C.IsStrict) :
    C.toMatrix.rectBandwidth =
      Finset.univ.sup fun i : Fin nnz ↦ Int.natAbs ((C.colids i : ℤ) - (C.rowOfIdx i : ℤ)) := by
  refine le_antisymm ?_ ?_
  · rw [← hasRectBandwidth_iff_rectBandwidth_le, hasRectBandwidth_iff]
    intro r c hrc
    by_contra hnot
    obtain ⟨i, hi, hcol⟩ : ∃ i ∈ C.rowSlice r, C.colids i = c := by
      by_contra hnone
      push Not at hnone
      exact hrc (C.toMatrix_apply_eq_zero_of_forall_colids_ne hnone)
    have hrow : C.rowOfIdx i = r := (C.rowOfIdx_eq_iff i r).mpr ((C.mem_rowSlice_iff r i).mp hi)
    have hle := Finset.le_sup
      (f := fun j : Fin nnz ↦ Int.natAbs ((C.colids j : ℤ) - (C.rowOfIdx j : ℤ)))
      (Finset.mem_univ i)
    rw [hrow, hcol] at hle
    exact hnot hle
  · rw [Finset.sup_le_iff]
    intro i _
    have hne : C.toMatrix (C.rowOfIdx i) (C.colids i) ≠ 0 := by
      rw [C.toMatrix_rowOfIdx_colids]
      exact hC i
    exact natAbs_sub_le_rectBandwidth_of_ne_zero hne

end ToMatrix

section SpMV

variable {m n nnz : ℕ} {R : Type*} [Semiring R]

/-- Sparse matrix-vector product `(C.mulVec x) r = ∑ i ∈ C.rowSlice r, C.values i * x (C.colids i)`
over any (not necessarily commutative) semiring `R`. -/
def mulVec (C : CSR m n nnz R) (x : Fin n → R) : Fin m → R :=
  fun r ↦ ∑ i ∈ C.rowSlice r, C.values i * x (C.colids i)

/-- Definitional unfolding of `CSR.mulVec`. -/
theorem mulVec_def (C : CSR m n nnz R) (x : Fin n → R) :
    C.mulVec x = fun r ↦ ∑ i ∈ C.rowSlice r, C.values i * x (C.colids i) :=
  rfl

/-- Row-wise evaluation of `CSR.mulVec`. -/
theorem mulVec_apply (C : CSR m n nnz R) (x : Fin n → R) (r : Fin m) :
    C.mulVec x r = ∑ i ∈ C.rowSlice r, C.values i * x (C.colids i) :=
  rfl

/-- `CSR.mulVec` coincides identically with dense matrix-vector multiplication `C.toMatrix *ᵥ x`
over any semiring `R`. -/
@[simp]
theorem mulVec_eq_toMatrix_mulVec (C : CSR m n nnz R) (x : Fin n → R) :
    C.mulVec x = C.toMatrix *ᵥ x := by
  ext r
  rw [mulVec_apply, Matrix.mulVec, dotProduct]
  have hsum : ∀ c : Fin n,
      C.toMatrix r c * x c =
        ∑ i ∈ C.rowSlice r, if C.colids i = c then C.values i * x c else 0 := by
    intro c
    rw [C.toMatrix_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rfl
    · exact zero_mul (x c)
  simp_rw [hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (C.colids i)]
  · simp
  · intro c _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Scaled sparse matrix-vector accumulation `α * (C * x) + β * y` over any semiring `R`. -/
def spmv (C : CSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R) : Fin m → R :=
  fun r ↦ α * C.mulVec x r + β * y r

/-- Definitional unfolding of `CSR.spmv`. -/
theorem spmv_def (C : CSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R) :
    C.spmv α x β y = fun r ↦ α * C.mulVec x r + β * y r :=
  rfl

/-- Row-wise evaluation of `CSR.spmv`. -/
theorem spmv_apply (C : CSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R)
    (r : Fin m) : C.spmv α x β y r = α * C.mulVec x r + β * y r :=
  rfl

/-- `CSR.spmv` coincides with `α • (C.toMatrix *ᵥ x) + β • y` over any semiring `R`. -/
@[simp]
theorem spmv_eq (C : CSR m n nnz R) (α : R) (x : Fin n → R) (β : R) (y : Fin m → R) :
    C.spmv α x β y = α • (C.toMatrix *ᵥ x) + β • y := by
  ext r
  simp only [spmv_apply, mulVec_eq_toMatrix_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

end SpMV

end CSR

/-- Canonical strict, row-sorted CSR representation of an `m × n` matrix over `R`. -/
@[ext]
structure StrictCSR (m n : ℕ) (R : Type*) [Zero R] where
  /-- Exact number of nonzero entries stored in the CSR representation. -/
  nnz : ℕ
  /-- Underlying CSR arrays of shape `m × n` and slot count `nnz`. -/
  csr : CSR m n nnz R
  /-- Every stored entry is nonzero. -/
  is_strict : csr.IsStrict
  /-- Column indices are strictly increasing within every row slice. -/
  is_row_sorted : csr.IsRowSorted

namespace StrictCSR

variable {R : Type*}

/-- Matrix reconstructed from a canonical strict CSR representation. -/
def toMatrix [AddCommMonoid R] {m n : ℕ} (S : StrictCSR m n R) : Matrix (Fin m) (Fin n) R :=
  S.csr.toMatrix

/-- Definitional unfolding of `StrictCSR.toMatrix`. -/
theorem toMatrix_def [AddCommMonoid R] {m n : ℕ} (S : StrictCSR m n R) :
    S.toMatrix = S.csr.toMatrix :=
  rfl

private lemma image_colids_rowSlice [AddCommMonoid R] [DecidableEq R] {m n : ℕ}
    (S : StrictCSR m n R) (r : Fin m) :
    (S.csr.rowSlice r).image S.csr.colids =
      Finset.univ.filter fun c : Fin n ↦ S.toMatrix r c ≠ 0 := by
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun hne ↦ ?_⟩
  · rintro ⟨i, hi, rfl⟩
    rw [toMatrix_def, S.csr.toMatrix_apply_colids_of_mem_rowSlice hi]
    exact S.is_strict i
  · by_contra hnone
    push Not at hnone
    exact hne (S.csr.toMatrix_apply_eq_zero_of_forall_colids_ne hnone)

private lemma card_rowSlice_eq [AddCommMonoid R] [DecidableEq R] {m n : ℕ}
    (S : StrictCSR m n R) (r : Fin m) :
    (S.csr.rowSlice r).card = (Finset.univ.filter fun c : Fin n ↦ S.toMatrix r c ≠ 0).card := by
  rw [← image_colids_rowSlice S r, Finset.card_image_of_injOn]
  intro i hi j hj hcol
  simp only [Finset.mem_coe, S.csr.mem_rowSlice_iff] at hi hj
  exact S.csr.colids_nodup_per_row r i j hi.1 hi.2 hj.1 hj.2 hcol

private lemma eq_of_toMatrix_eq [AddCommMonoid R] {m n : ℕ} {S₁ S₂ : StrictCSR m n R}
    (hnnz : S₁.nnz = S₂.nnz) (hmat : S₁.toMatrix = S₂.toMatrix) : S₁ = S₂ := by
  classical
  cases S₁ with
  | mk k₁ C₁ hst₁ hsort₁ =>
  cases S₂ with
  | mk k₂ C₂ hst₂ hsort₂ =>
  dsimp only at hnnz
  subst hnnz
  have hmat' : C₁.toMatrix = C₂.toMatrix := hmat
  let T₁ : StrictCSR m n R := ⟨k₁, C₁, hst₁, hsort₁⟩
  let T₂ : StrictCSR m n R := ⟨k₁, C₂, hst₂, hsort₂⟩
  have hrowptr : C₁.rowptr = C₂.rowptr := by
    ext r
    induction r using Fin.induction with
    | zero => rw [C₁.rowptr_zero, C₂.rowptr_zero]
    | succ r ih =>
      have hcards : (C₁.rowSlice r).card = (C₂.rowSlice r).card := by
        change (T₁.csr.rowSlice r).card = (T₂.csr.rowSlice r).card
        rw [card_rowSlice_eq T₁ r, card_rowSlice_eq T₂ r]
        congr 1; ext c
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, T₁, T₂, toMatrix_def, hmat']
      rw [C₁.card_rowSlice, C₂.card_rowSlice] at hcards
      have hle₁ := C₁.rowptr_castSucc_le_succ r
      have hle₂ := C₂.rowptr_castSucc_le_succ r
      have ih' : C₁.rowptr r.castSucc = C₂.rowptr r.castSucc := ih
      omega
  have hcolids : C₁.colids = C₂.colids := by
    ext i
    let r : Fin m := C₁.rowOfIdx i
    let rowSupp : Finset (Fin n) := Finset.univ.filter fun c : Fin n ↦ C₁.toMatrix r c ≠ 0
    have himg₁ : (C₁.rowSlice r).image C₁.colids = rowSupp := image_colids_rowSlice T₁ r
    have himg₂ : (C₂.rowSlice r).image C₂.colids = rowSupp := by
      have h2 := image_colids_rowSlice T₂ r
      simpa [T₂, toMatrix_def, ← hmat'] using h2
    have hcard : rowSupp.card = C₁.rowptr r.succ - C₁.rowptr r.castSucc :=
      (card_rowSlice_eq T₁ r).symm.trans (C₁.card_rowSlice r)
    have hle_nnz : C₁.rowptr r.succ ≤ k₁ := C₁.rowptr_le_nnz r.succ
    let f₁ : Fin rowSupp.card → Fin n := fun t ↦
      C₁.colids ⟨C₁.rowptr r.castSucc + t.val, by have ht := t.isLt; omega⟩
    let f₂ : Fin rowSupp.card → Fin n := fun t ↦
      C₂.colids ⟨C₁.rowptr r.castSucc + t.val, by have ht := t.isLt; omega⟩
    have hf₁_mem : ∀ t, f₁ t ∈ rowSupp := fun t ↦ by
      rw [← himg₁, Finset.mem_image]
      have ht := t.isLt
      exact ⟨⟨C₁.rowptr r.castSucc + t.val, by omega⟩,
        (C₁.mem_rowSlice_iff r _).mpr ⟨Nat.le_add_right _ _, by dsimp; omega⟩, rfl⟩
    have hf₂_mem : ∀ t, f₂ t ∈ rowSupp := fun t ↦ by
      rw [← himg₂, Finset.mem_image]
      have ht := t.isLt
      exact ⟨⟨C₁.rowptr r.castSucc + t.val, by omega⟩,
        by rw [C₂.mem_rowSlice_iff, ← hrowptr]; exact ⟨Nat.le_add_right _ _, by dsimp; omega⟩,
        rfl⟩
    have hf₁_mono : StrictMono f₁ := fun a b hab ↦ by
      have hb := b.isLt
      exact hsort₁ r _ _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hab _) (by dsimp; omega)
    have hf₂_mono : StrictMono f₂ := fun a b hab ↦ by
      have hb := b.isLt
      exact hsort₂ r _ _ (by rw [← hrowptr]; exact Nat.le_add_right _ _)
        (Nat.add_lt_add_left hab _) (by rw [← hrowptr]; dsimp; omega)
    have heq_fun := (Finset.orderEmbOfFin_unique rfl hf₁_mem hf₁_mono).trans
      (Finset.orderEmbOfFin_unique rfl hf₂_mem hf₂_mono).symm
    have hi_bounds := (C₁.mem_rowSlice_iff r i).mp (C₁.mem_rowSlice_rowOfIdx i)
    let t : Fin rowSupp.card := ⟨i.val - C₁.rowptr r.castSucc, by omega⟩
    have hidx_eq : (⟨C₁.rowptr r.castSucc + t.val, by have ht := t.isLt; omega⟩ : Fin k₁) = i :=
      Fin.ext (Nat.add_sub_of_le hi_bounds.1)
    have hres := congrFun heq_fun t
    dsimp only [f₁, f₂] at hres
    rw [hidx_eq] at hres
    exact Fin.ext_iff.mp hres
  have hvalues : C₁.values = C₂.values := by
    ext i
    have hrow_eq : C₁.rowOfIdx i = C₂.rowOfIdx i := by
      rw [eq_comm, C₂.rowOfIdx_eq_iff, ← hrowptr]
      exact ⟨C₁.rowptr_castSucc_le_rowOfIdx i, C₁.lt_rowptr_succ_rowOfIdx i⟩
    calc
      C₁.values i = C₁.toMatrix (C₁.rowOfIdx i) (C₁.colids i) :=
        (C₁.toMatrix_rowOfIdx_colids i).symm
      _ = C₂.toMatrix (C₂.rowOfIdx i) (C₂.colids i) := by rw [hmat', hrow_eq, hcolids]
      _ = C₂.values i := C₂.toMatrix_rowOfIdx_colids i
  have hC : C₁ = C₂ := CSR.ext hrowptr hcolids hvalues
  subst hC
  rfl

/-- Canonical matrix reconstruction `StrictCSR.toMatrix` is injective. -/
theorem toMatrix_injective [AddCommMonoid R] {m n : ℕ} :
    Function.Injective (StrictCSR.toMatrix : StrictCSR m n R → Matrix (Fin m) (Fin n) R) := by
  intro S₁ S₂ hmat
  have hnnz : S₁.nnz = S₂.nnz := by
    rw [← (S₁.csr.isStrict_iff_nnz_toMatrix_eq).mp S₁.is_strict,
      ← (S₂.csr.isStrict_iff_nnz_toMatrix_eq).mp S₂.is_strict]
    change S₁.toMatrix.nnz = S₂.toMatrix.nnz
    rw [hmat]
  exact eq_of_toMatrix_eq hnnz hmat

end StrictCSR

section ToStrictCSR

variable {m n : ℕ} {R : Type*}

private noncomputable def rowSupp [Zero R] (A : Matrix (Fin m) (Fin n) R) (r : Fin m) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun c : Fin n ↦ A r c ≠ 0

private noncomputable def rowPrefix [Zero R] (A : Matrix (Fin m) (Fin n) R) (k : ℕ) : ℕ :=
  ∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t : Fin m ↦ t.val < k), (rowSupp A t).card

private lemma rowPrefix_zero [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    rowPrefix A 0 = 0 := by
  simp [rowPrefix]

private lemma rowPrefix_succ [Zero R] (A : Matrix (Fin m) (Fin n) R) (r : Fin m) :
    rowPrefix A (r.val + 1) = rowPrefix A r.val + (rowSupp A r).card := by
  have hsplit :
      (Finset.univ : Finset (Fin m)).filter (fun t : Fin m ↦ t.val < r.val + 1) =
        insert r ((Finset.univ : Finset (Fin m)).filter (fun t : Fin m ↦ t.val < r.val)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; omega
  have hnot : r ∉ (Finset.univ : Finset (Fin m)).filter (fun t : Fin m ↦ t.val < r.val) := by
    simp
  rw [rowPrefix, hsplit, Finset.sum_insert hnot, add_comm]
  rfl

private lemma rowPrefix_mono [Zero R] (A : Matrix (Fin m) (Fin n) R) {a b : ℕ} (hab : a ≤ b) :
    rowPrefix A a ≤ rowPrefix A b := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega

private lemma rowPrefix_eq_nnz [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    rowPrefix A m = A.nnz := by
  classical
  have hfilt : (Finset.univ : Finset (Fin m)).filter (fun t : Fin m ↦ t.val < m) = Finset.univ := by
    ext t; simp
  rw [rowPrefix, hfilt, nnz_def]
  let pset : Finset (Fin m × Fin n) := Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0
  have hp_eq : (pset : Set (Fin m × Fin n)) = A.sparsityPattern := by
    ext ⟨r, c⟩; simp [pset, mem_sparsityPattern_iff]
  rw [← hp_eq, Set.ncard_coe_finset]
  let f : Fin m → Finset (Fin m × Fin n) := fun r ↦
    (rowSupp A r).map ⟨fun c ↦ (r, c), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hbi : pset = Finset.univ.biUnion f := by
    ext ⟨r, c⟩
    simp only [pset, f, rowSupp, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_filter, Prod.ext_iff]
    exact ⟨fun h ↦ ⟨r, c, h, rfl, rfl⟩, fun ⟨a, b, hab, ha, hb⟩ ↦ by subst ha hb; exact hab⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ (Finset.card_map _).symm
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨r, c⟩ h₁ h₂
    simp only [f, Finset.mem_map] at h₁ h₂
    rcases h₁ with ⟨_, _, h1⟩; rcases h₂ with ⟨_, _, h2⟩
    exact hne (((Prod.mk.inj h1).1).trans ((Prod.mk.inj h2).1).symm)

private lemma existsUnique_row_of_lt_nnz [Zero R] (A : Matrix (Fin m) (Fin n) R)
    (i : Fin A.nnz) :
    ∃! r : Fin m, rowPrefix A r.val ≤ i.val ∧ i.val < rowPrefix A (r.val + 1) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    subst hm0
    have h0 := rowPrefix_eq_nnz A
    rw [rowPrefix_zero] at h0
    exact absurd i.isLt (by omega)
  let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ rowPrefix A r.val ≤ i.val
  have hS : S.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [show (⟨0, hm⟩ : Fin m).val = 0 from rfl, rowPrefix_zero]; exact Nat.zero_le _⟩⟩
  let r₀ := S.max' hS
  have hr₀_lo : rowPrefix A r₀.val ≤ i.val := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hr₀_hi : i.val < rowPrefix A (r₀.val + 1) := by
    by_cases hlast : r₀.val + 1 = m
    · rw [hlast, rowPrefix_eq_nnz]; exact i.isLt
    · have hm' : r₀.val + 1 < m := Nat.lt_of_le_of_ne r₀.isLt hlast
      let r' : Fin m := ⟨r₀.val + 1, hm'⟩
      by_contra hle
      push Not at hle
      exact (not_le_of_gt (Nat.lt_succ_self r₀.val))
        (S.le_max' r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
  refine ⟨r₀, ⟨hr₀_lo, hr₀_hi⟩, fun r hr ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : r.val + 1 ≤ r₀.val := hlt
    have hmono := rowPrefix_mono A hlt'
    dsimp only [r₀] at hmono hr₀_lo
    omega
  · have hgt' : r₀.val + 1 ≤ r.val := hgt
    have hmono := rowPrefix_mono A hgt'
    dsimp only [r₀] at hmono hr₀_hi
    omega

private noncomputable def ownerRow [Zero R] (A : Matrix (Fin m) (Fin n) R) (i : Fin A.nnz) :
    Fin m :=
  Classical.choose (existsUnique_row_of_lt_nnz A i)

private lemma ownerRow_spec [Zero R] (A : Matrix (Fin m) (Fin n) R) (i : Fin A.nnz) :
    rowPrefix A (ownerRow A i).val ≤ i.val ∧ i.val < rowPrefix A ((ownerRow A i).val + 1) :=
  (Classical.choose_spec (existsUnique_row_of_lt_nnz A i)).1

private lemma ownerRow_eq_of [Zero R] (A : Matrix (Fin m) (Fin n) R) (i : Fin A.nnz)
    {r : Fin m} (hlo : rowPrefix A r.val ≤ i.val) (hhi : i.val < rowPrefix A (r.val + 1)) :
    ownerRow A i = r :=
  ((Classical.choose_spec (existsUnique_row_of_lt_nnz A i)).2 r ⟨hlo, hhi⟩).symm

private noncomputable def strictColId [Zero R] (A : Matrix (Fin m) (Fin n) R)
    (i : Fin A.nnz) : Fin n :=
  have hi := ownerRow_spec A i
  have hs := rowPrefix_succ A (ownerRow A i)
  (rowSupp A (ownerRow A i)).orderEmbOfFin rfl
    ⟨i.val - rowPrefix A (ownerRow A i).val, by omega⟩

private lemma strictColId_eq [Zero R] (A : Matrix (Fin m) (Fin n) R) (i : Fin A.nnz)
    {r : Fin m} (hr : ownerRow A i = r) (hk : i.val - rowPrefix A r.val < (rowSupp A r).card) :
    strictColId A i = (rowSupp A r).orderEmbOfFin rfl ⟨i.val - rowPrefix A r.val, hk⟩ := by
  subst hr
  rfl

private noncomputable def toStrictCSRCore [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    CSR m n A.nnz R where
  rowptr := fun r ↦ rowPrefix A r.val
  colids := strictColId A
  values := fun i ↦ A (ownerRow A i) (strictColId A i)
  rowptr_zero := rowPrefix_zero A
  rowptr_last := rowPrefix_eq_nnz A
  rowptr_mono := fun _ _ hab ↦ rowPrefix_mono A hab
  colids_nodup_per_row := by
    intro r i j hi₁ hi₂ hj₁ hj₂ hcol
    rw [Fin.val_castSucc] at hi₁ hj₁
    rw [Fin.val_succ] at hi₂ hj₂
    have hri : ownerRow A i = r := ownerRow_eq_of A i hi₁ hi₂
    have hrj : ownerRow A j = r := ownerRow_eq_of A j hj₁ hj₂
    have hs := rowPrefix_succ A r
    have hki : i.val - rowPrefix A r.val < (rowSupp A r).card := by omega
    have hkj : j.val - rowPrefix A r.val < (rowSupp A r).card := by omega
    rw [strictColId_eq A i hri hki, strictColId_eq A j hrj hkj] at hcol
    have hval := congrArg Fin.val (((rowSupp A r).orderEmbOfFin rfl).injective hcol)
    dsimp only at hval
    exact Fin.ext (by omega)

/-- Canonical strict row-sorted CSR representation of a matrix `A : Matrix (Fin m) (Fin n) R`. -/
@[no_expose]
noncomputable def toStrictCSR [Zero R] (A : Matrix (Fin m) (Fin n) R) : StrictCSR m n R where
  nnz := A.nnz
  csr := toStrictCSRCore A
  is_strict := fun i ↦ by
    have hmem : strictColId A i ∈ rowSupp A (ownerRow A i) := by
      unfold strictColId
      exact Finset.orderEmbOfFin_mem (rowSupp A (ownerRow A i)) rfl _
    classical
    simpa [toStrictCSRCore, rowSupp] using hmem
  is_row_sorted := fun r i j hi₁ hij hj₂ ↦ by
    dsimp only [toStrictCSRCore] at hi₁ hj₂ ⊢
    rw [Fin.val_castSucc] at hi₁
    rw [Fin.val_succ] at hj₂
    have hri : ownerRow A i = r := ownerRow_eq_of A i hi₁ (lt_trans hij hj₂)
    have hrj : ownerRow A j = r := ownerRow_eq_of A j (le_trans hi₁ hij.le) hj₂
    have hs := rowPrefix_succ A r
    have hki : i.val - rowPrefix A r.val < (rowSupp A r).card := by omega
    have hkj : j.val - rowPrefix A r.val < (rowSupp A r).card := by omega
    rw [strictColId_eq A i hri hki, strictColId_eq A j hrj hkj]
    refine ((rowSupp A r).orderEmbOfFin rfl).strictMono ?_
    change i.val - rowPrefix A r.val < j.val - rowPrefix A r.val
    omega

/-- `(A.toStrictCSR).nnz` equals `A.nnz`. -/
@[simp]
theorem toStrictCSR_nnz [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    (A.toStrictCSR).nnz = A.nnz := by
  unfold toStrictCSR
  rfl

/-- Matrix reconstruction recovers `A` from `A.toStrictCSR`. -/
@[simp]
theorem toStrictCSR_toMatrix [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R) :
    (A.toStrictCSR).toMatrix = A := by
  unfold toStrictCSR
  ext r c
  classical
  by_cases hrc : A r c = 0
  · refine (CSR.toMatrix_apply_eq_zero_of_forall_colids_ne _ fun i hi hcol ↦ ?_).trans hrc.symm
    have hi' := (CSR.mem_rowSlice_iff _ r i).mp hi
    dsimp only [toStrictCSRCore] at hi'
    rw [Fin.val_castSucc, Fin.val_succ] at hi'
    have hri : ownerRow A i = r := ownerRow_eq_of A i hi'.1 hi'.2
    have hs := rowPrefix_succ A r
    have hki : i.val - rowPrefix A r.val < (rowSupp A r).card := by omega
    have hmem : strictColId A i ∈ rowSupp A r := by
      rw [strictColId_eq A i hri hki]
      exact Finset.orderEmbOfFin_mem (rowSupp A r) rfl _
    change strictColId A i = c at hcol
    rw [hcol] at hmem
    simp [rowSupp, hrc] at hmem
  · have hmem : c ∈ rowSupp A r := by simp [rowSupp, hrc]
    let k : Fin (rowSupp A r).card := ((rowSupp A r).orderIsoOfFin rfl).symm ⟨c, hmem⟩
    have hk_eq : (rowSupp A r).orderEmbOfFin rfl k = c := by
      change (((rowSupp A r).orderIsoOfFin rfl k : rowSupp A r) : Fin n) = c
      simp [k]
    have hle_nnz : rowPrefix A (r.val + 1) ≤ A.nnz := by
      rw [← rowPrefix_eq_nnz]; exact rowPrefix_mono A r.isLt
    have hs := rowPrefix_succ A r
    have hk := k.isLt
    let i : Fin A.nnz := ⟨rowPrefix A r.val + k.val, by omega⟩
    have hi_slice : i ∈ (toStrictCSRCore A).rowSlice r := by
      rw [CSR.mem_rowSlice_iff]
      exact ⟨Nat.le_add_right _ _, by
        change rowPrefix A r.val + k.val < rowPrefix A (r.val + 1); omega⟩
    have hri : ownerRow A i = r := by
      rw [CSR.mem_rowSlice_iff] at hi_slice
      exact ownerRow_eq_of A i hi_slice.1 hi_slice.2
    have hki : i.val - rowPrefix A r.val < (rowSupp A r).card := by
      change (rowPrefix A r.val + k.val) - rowPrefix A r.val < (rowSupp A r).card; omega
    have hcol : strictColId A i = c := by
      rw [strictColId_eq A i hri hki]
      have hk_fin : (⟨i.val - rowPrefix A r.val, hki⟩ : Fin (rowSupp A r).card) = k := by
        ext; simp [i]
      simpa only [hk_fin] using hk_eq
    have hcol' : (toStrictCSRCore A).colids i = c := hcol
    change (toStrictCSRCore A).toMatrix r c = A r c
    rw [← hcol', CSR.toMatrix_apply_colids_of_mem_rowSlice _ hi_slice]
    dsimp only [toStrictCSRCore]
    rw [hri, hcol]

end ToStrictCSR

namespace StrictCSR

/-- Canonical bijection between strict row-sorted CSR representations of shape `m × n` over `R`
and `Matrix (Fin m) (Fin n) R`. -/
noncomputable def equivMatrix (m n : ℕ) (R : Type*) [AddCommMonoid R] :
    StrictCSR m n R ≃ Matrix (Fin m) (Fin n) R where
  toFun := StrictCSR.toMatrix
  invFun := Matrix.toStrictCSR
  left_inv S := StrictCSR.toMatrix_injective (Matrix.toStrictCSR_toMatrix S.toMatrix)
  right_inv A := Matrix.toStrictCSR_toMatrix A

@[simp]
theorem equivMatrix_apply (m n : ℕ) (R : Type*) [AddCommMonoid R] (S : StrictCSR m n R) :
    equivMatrix m n R S = S.toMatrix :=
  rfl

@[simp]
theorem equivMatrix_symm_apply (m n : ℕ) (R : Type*) [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin n) R) : (equivMatrix m n R).symm A = A.toStrictCSR :=
  rfl

end StrictCSR

/-! ### 4. Concrete Rectangular CSR Witness -/

/-- Concrete rectangular `3 × 4` CSR witness over `ℤ` with an empty middle row
(`rowptr 1 = rowptr 2`), satisfying `IsStrict`, `IsRowSorted`, `nnz = 3`, `rectBandwidth = 3`,
and exact `spmv`. -/
theorem exists_csr_witness_three_four :
    ∃ C : CSR 3 4 3 ℤ,
      C.IsStrict ∧
      C.IsRowSorted ∧
      C.rowSlice 1 = ∅ ∧
      C.toMatrix =
        Matrix.of (fun (r : Fin 3) (c : Fin 4) ↦
          if r = 0 ∧ c = 0 then (2 : ℤ)
          else if r = 0 ∧ c = 3 then -1
          else if r = 2 ∧ c = 1 then 5
          else 0) ∧
      C.toMatrix.nnz = 3 ∧
      C.toMatrix.rectBandwidth = 3 ∧
      C.spmv 2 ![1, 2, 3, 4] (-3) ![1, 1, 1] = ![-7, -3, 17] := by
  let rowptr : Fin 4 → ℕ := ![0, 2, 2, 3]
  let colids : Fin 3 → Fin 4 := ![0, 3, 1]
  let values : Fin 3 → ℤ := ![2, -1, 5]
  let C : CSR 3 4 3 ℤ :=
    { rowptr := rowptr
      colids := colids
      values := values
      rowptr_zero := rfl
      rowptr_last := rfl
      rowptr_mono := fun a b hab ↦ by revert a b hab; decide
      colids_nodup_per_row := fun r i j hi₁ hi₂ hj₁ hj₂ hcol ↦ by
        revert r i j hi₁ hi₂ hj₁ hj₂ hcol; decide }
  have hstrict : C.IsStrict := fun i ↦ by fin_cases i <;> simp [C, values]
  have hsorted : C.IsRowSorted := fun r i j hi₁ hij hj₂ ↦ by
    revert r i j hi₁ hij hj₂; decide
  have hempty : C.rowSlice 1 = ∅ := by ext i; fin_cases i <;> simp [C, rowptr]
  have hmat :
      C.toMatrix =
        Matrix.of (fun (r : Fin 3) (c : Fin 4) ↦
          if r = 0 ∧ c = 0 then (2 : ℤ)
          else if r = 0 ∧ c = 3 then -1
          else if r = 2 ∧ c = 1 then 5
          else 0) := by
    ext r c
    rw [CSR.toMatrix_apply]
    fin_cases r <;> fin_cases c <;>
      simp [C, CSR.rowSlice_def, Finset.sum_filter, Fin.sum_univ_three, rowptr, colids, values]
  have hnnz : C.toMatrix.nnz = 3 := (C.isStrict_iff_nnz_toMatrix_eq).mp hstrict
  have hbw : C.toMatrix.rectBandwidth = 3 := by
    rw [hstrict.rectBandwidth_toMatrix]
    have h0 : C.rowOfIdx 0 = 0 := (C.rowOfIdx_eq_iff 0 0).mpr (by decide)
    have h1 : C.rowOfIdx 1 = 0 := (C.rowOfIdx_eq_iff 1 0).mpr (by decide)
    have h2 : C.rowOfIdx 2 = 2 := (C.rowOfIdx_eq_iff 2 2).mpr (by decide)
    refine le_antisymm (Finset.sup_le_iff.mpr fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [h0, h1, h2, C, colids]
    · have hle := Finset.le_sup (f := fun i : Fin 3 ↦
        Int.natAbs ((C.colids i : ℤ) - (C.rowOfIdx i : ℤ))) (Finset.mem_univ (1 : Fin 3))
      simpa [h1, C, colids] using hle
  have hspmv : C.spmv 2 ![1, 2, 3, 4] (-3) ![1, 1, 1] = ![-7, -3, 17] := by
    ext r
    rw [CSR.spmv_apply, CSR.mulVec_apply]
    fin_cases r <;>
      simp [C, CSR.rowSlice_def, Finset.sum_filter, Fin.sum_univ_three, rowptr, colids, values]
  exact ⟨C, hstrict, hsorted, hempty, hmat, hnnz, hbw, hspmv⟩

end CompressedSparseRow

end Matrix
