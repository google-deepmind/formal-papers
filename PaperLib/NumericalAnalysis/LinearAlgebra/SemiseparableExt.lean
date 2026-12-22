module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Off-Diagonal Semiseparable Matrices, Block Low-Rank Obstructions, and $\mathcal{O}(N)$ Recurrences

Algebraic, block-rank, parity-alternating skew-symmetric, and linear-time matrix-vector
infrastructure for off-diagonal semiseparable matrices in `namespace Matrix`:

1. **Strict upper, strict lower, and two-sided off-diagonal rank-`s` semiseparability**:
   - `Matrix.IsStrictlyUpperSemiseparable`, `Matrix.IsStrictlyLowerSemiseparable`, and
     `Matrix.IsOffDiagSemiseparable` with `_def`/`_iff` API, rank-`0` characterizations, rank
     monotonicity (`.mono`), `0` and `Matrix.diagonal` membership, and closure under `.smul`,
     `.neg`, `.add_diagonal`, `.add`, `.sub`, `transpose`, and `conjTranspose`.
   - Rank-1 generator matrices `Matrix.symmSemiseparableMatrix` (symmetric and
     `IsOffDiagSemiseparable 1`) and `Matrix.skewSemiseparableMatrix` (skew-symmetric `Aᵀ = -A` and
     `IsOffDiagSemiseparable 1`).
2. **Hackbusch off-diagonal block low-rank characterization**:
   - Explicit rank-`s` factorization `A.submatrix r c = U * V` and strong-rank-condition bound
     `(A.submatrix r c).rank ≤ s` for strictly upper (`r i < c j`) and strictly lower
     (`c j < r i`) submatrices, plus contrapositive determinant obstructions.
3. **Parity-alternating skew-symmetric generator matrices**:
   - `Matrix.paritySkewSemiseparable a b N` with skew-symmetry (`transpose_paritySkewSemiseparable`,
     `conjTranspose_paritySkewSemiseparable_complex`), exact rank-`2` off-diagonal
     semiseparability (`isOffDiagSemiseparable_two_paritySkewSemiseparable`) via mutually exclusive
     parity masks `Matrix.parityEvenFactor` and `Matrix.parityOddFactor`, and exact rank-`2`
     sharpness over integral domains (`4 ≤ N`, `a 2, a 3, b 0, b 1 ≠ 0` refuting rank `s < 2`).
4. **Linear-time $\mathcal{O}(N)$ prefix/suffix recurrences for `mulVec`**:
   - Forward accumulator `Matrix.lowerSemiseparablePrefix` and backward accumulator
     `Matrix.upperSemiseparableSuffix` with single-step recurrences and partial-sum identities,
     combined into `Matrix.semiseparableFastMulVec` with `Matrix.semiseparableFastMulVec_eq_mulVec`
     and specialization to `Matrix.paritySkewSemiseparable a b N *ᵥ x`.
5. **Non-vacuity and sharpness witnesses over `ℝ`**:
   - Concrete `Fin 4` parity-skew rank-2 witness
     (`IsOffDiagSemiseparable 2 ∧ ¬ IsOffDiagSemiseparable 1`), symmetric rank-1 separation from
     rank 0 on `Fin 3`, upper/lower asymmetry separation, and fast-sweep witness.

## Main declarations

- `Matrix.IsStrictlyUpperSemiseparable`, `Matrix.isStrictlyUpperSemiseparable_def`,
  `Matrix.isStrictlyUpperSemiseparable_iff`, `Matrix.IsStrictlyLowerSemiseparable`,
  `Matrix.isStrictlyLowerSemiseparable_def`, `Matrix.isStrictlyLowerSemiseparable_iff`,
  `Matrix.IsOffDiagSemiseparable`, `Matrix.isOffDiagSemiseparable_def`,
  `Matrix.isOffDiagSemiseparable_iff`, `Matrix.isStrictlyUpperSemiseparable_zero_iff`,
  `Matrix.isStrictlyLowerSemiseparable_zero_iff`, `Matrix.isOffDiagSemiseparable_zero_iff`,
  `Matrix.isOffDiagSemiseparable_zero_iff_ne`, `Matrix.IsStrictlyUpperSemiseparable.mono`,
  `Matrix.IsStrictlyLowerSemiseparable.mono`, `Matrix.IsOffDiagSemiseparable.mono`,
  `Matrix.isOffDiagSemiseparable_zero`, `Matrix.isOffDiagSemiseparable_diagonal`,
  `Matrix.IsOffDiagSemiseparable.smul`, `Matrix.IsOffDiagSemiseparable.neg`,
  `Matrix.IsOffDiagSemiseparable.add_diagonal`, `Matrix.IsOffDiagSemiseparable.add`,
  `Matrix.IsOffDiagSemiseparable.sub`, `Matrix.isStrictlyUpperSemiseparable_transpose_iff`,
  `Matrix.isStrictlyLowerSemiseparable_transpose_iff`,
  `Matrix.isOffDiagSemiseparable_transpose_iff`,
  `Matrix.isStrictlyUpperSemiseparable_conjTranspose_iff`,
  `Matrix.isStrictlyLowerSemiseparable_conjTranspose_iff`,
  `Matrix.isOffDiagSemiseparable_conjTranspose_iff`.
- `Matrix.symmSemiseparableMatrix`, `Matrix.isSymm_symmSemiseparableMatrix`,
  `Matrix.isOffDiagSemiseparable_one_symmSemiseparableMatrix`,
  `Matrix.isOffDiagSemiseparable_two_symmSemiseparableMatrix`,
  `Matrix.skewSemiseparableMatrix`, `Matrix.transpose_skewSemiseparableMatrix`,
  `Matrix.isOffDiagSemiseparable_one_skewSemiseparableMatrix`.
- `Matrix.IsStrictlyUpperSemiseparable.exists_submatrix_eq_mul`,
  `Matrix.IsStrictlyLowerSemiseparable.exists_submatrix_eq_mul`,
  `Matrix.IsStrictlyUpperSemiseparable.rank_submatrix_le`,
  `Matrix.IsStrictlyLowerSemiseparable.rank_submatrix_le`,
  `Matrix.not_isStrictlyLowerSemiseparable_of_det_submatrix_ne_zero`,
  `Matrix.not_isStrictlyUpperSemiseparable_of_det_submatrix_ne_zero`.
- `Matrix.paritySkewSemiseparable`, `Matrix.paritySkewSemiseparable_def`,
  `Matrix.paritySkewSemiseparable_apply`, `Matrix.transpose_paritySkewSemiseparable`,
  `Matrix.conjTranspose_paritySkewSemiseparable`,
  `Matrix.conjTranspose_paritySkewSemiseparable_complex`, `Matrix.parityEvenFactor`,
  `Matrix.parityOddFactor`, `Matrix.isOffDiagSemiseparable_two_paritySkewSemiseparable`,
  `Matrix.not_isStrictlyLowerSemiseparable_paritySkewSemiseparable`,
  `Matrix.not_isStrictlyUpperSemiseparable_paritySkewSemiseparable`,
  `Matrix.not_isOffDiagSemiseparable_one_paritySkewSemiseparable`.
- `Matrix.lowerSemiseparablePrefix`, `Matrix.lowerSemiseparablePrefix_zero`,
  `Matrix.lowerSemiseparablePrefix_apply_zero`, `Matrix.lowerSemiseparablePrefix_succ`,
  `Matrix.lowerSemiseparablePrefix_eq_sum`, `Matrix.upperSemiseparableSuffix`,
  `Matrix.upperSemiseparableSuffix_last`, `Matrix.upperSemiseparableSuffix_fin_last`,
  `Matrix.upperSemiseparableSuffix_step`, `Matrix.upperSemiseparableSuffix_eq_sum`,
  `Matrix.semiseparableFastMulVec`, `Matrix.semiseparableFastMulVec_eq_mulVec`,
  `Matrix.paritySkewSemiseparable_mulVec_eq_semiseparableFastMulVec`.
- `Matrix.paritySkewSemiseparable_ones_fin_four`,
  `Matrix.exists_isOffDiagSemiseparable_two_and_not_one_fin_four`,
  `Matrix.exists_symm_isOffDiagSemiseparable_one_and_not_zero_fin_three`,
  `Matrix.exists_strictlyLower_not_strictlyUpper_zero_fin_three`.

## References

* Jing Gao, Arieh Iserles, *A framework for stable spectral methods in $d$-dimensional unit
  balls*, arXiv:2312.13183 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Strict upper, strict lower, and two-sided off-diagonal semiseparability -/

section SemiseparablePredicates

section SemiringCore

variable {n R : Type*} [LT n] [Semiring R]

/-- A matrix `A : Matrix n n R` is *strictly upper semiseparable of rank `s`* if its strictly
upper entries (`i < j`) equal `∑ r : Fin s, u i r * v j r` for some generators `u, v`. -/
@[expose] def IsStrictlyUpperSemiseparable (s : ℕ) (A : Matrix n n R) : Prop :=
  ∃ u v : n → Fin s → R, ∀ ⦃i j : n⦄, i < j → A i j = ∑ r : Fin s, u i r * v j r

/-- Definitional expansion of `Matrix.IsStrictlyUpperSemiseparable`. -/
theorem isStrictlyUpperSemiseparable_def (s : ℕ) (A : Matrix n n R) :
    IsStrictlyUpperSemiseparable s A =
      (∃ u v : n → Fin s → R, ∀ ⦃i j : n⦄, i < j → A i j = ∑ r : Fin s, u i r * v j r) := rfl

/-- Characterization of `Matrix.IsStrictlyUpperSemiseparable`. -/
@[grind =]
theorem isStrictlyUpperSemiseparable_iff {s : ℕ} {A : Matrix n n R} :
    IsStrictlyUpperSemiseparable s A ↔
      ∃ u v : n → Fin s → R, ∀ ⦃i j : n⦄, i < j → A i j = ∑ r : Fin s, u i r * v j r := Iff.rfl

/-- A matrix `A : Matrix n n R` is *strictly lower semiseparable of rank `s`* if its strictly
lower entries (`j < i`) equal `∑ r : Fin s, u i r * v j r` for some generators `u, v`. -/
@[expose] def IsStrictlyLowerSemiseparable (s : ℕ) (A : Matrix n n R) : Prop :=
  ∃ u v : n → Fin s → R, ∀ ⦃i j : n⦄, j < i → A i j = ∑ r : Fin s, u i r * v j r

/-- Definitional expansion of `Matrix.IsStrictlyLowerSemiseparable`. -/
theorem isStrictlyLowerSemiseparable_def (s : ℕ) (A : Matrix n n R) :
    IsStrictlyLowerSemiseparable s A =
      (∃ u v : n → Fin s → R, ∀ ⦃i j : n⦄, j < i → A i j = ∑ r : Fin s, u i r * v j r) := rfl

/-- Characterization of `Matrix.IsStrictlyLowerSemiseparable`. -/
@[grind =]
theorem isStrictlyLowerSemiseparable_iff {s : ℕ} {A : Matrix n n R} :
    IsStrictlyLowerSemiseparable s A ↔
      ∃ u v : n → Fin s → R, ∀ ⦃i j : n⦄, j < i → A i j = ∑ r : Fin s, u i r * v j r := Iff.rfl

/-- A matrix `A : Matrix n n R` is *two-sided off-diagonal semiseparable of rank `s`* if it is both
strictly upper and strictly lower semiseparable of rank `s`. -/
@[expose] def IsOffDiagSemiseparable (s : ℕ) (A : Matrix n n R) : Prop :=
  IsStrictlyUpperSemiseparable s A ∧ IsStrictlyLowerSemiseparable s A

/-- Definitional expansion of `Matrix.IsOffDiagSemiseparable`. -/
theorem isOffDiagSemiseparable_def (s : ℕ) (A : Matrix n n R) :
    IsOffDiagSemiseparable s A =
      (IsStrictlyUpperSemiseparable s A ∧ IsStrictlyLowerSemiseparable s A) := rfl

/-- Characterization of `Matrix.IsOffDiagSemiseparable`. -/
@[simp, grind =]
theorem isOffDiagSemiseparable_iff {s : ℕ} {A : Matrix n n R} :
    IsOffDiagSemiseparable s A ↔
      IsStrictlyUpperSemiseparable s A ∧ IsStrictlyLowerSemiseparable s A := Iff.rfl

/-- Rank-`0` strictly upper semiseparability means vanishing on `i < j`. -/
theorem isStrictlyUpperSemiseparable_zero_iff (A : Matrix n n R) :
    IsStrictlyUpperSemiseparable 0 A ↔ ∀ ⦃i j : n⦄, i < j → A i j = 0 := by
  simp [isStrictlyUpperSemiseparable_iff]

/-- Rank-`0` strictly lower semiseparability means vanishing on `j < i`. -/
theorem isStrictlyLowerSemiseparable_zero_iff (A : Matrix n n R) :
    IsStrictlyLowerSemiseparable 0 A ↔ ∀ ⦃i j : n⦄, j < i → A i j = 0 := by
  simp [isStrictlyLowerSemiseparable_iff]

/-- Rank-`0` off-diagonal semiseparability means vanishing on both strict triangles. -/
theorem isOffDiagSemiseparable_zero_iff (A : Matrix n n R) :
    IsOffDiagSemiseparable 0 A ↔
      (∀ ⦃i j : n⦄, i < j → A i j = 0) ∧ (∀ ⦃i j : n⦄, j < i → A i j = 0) := by
  simp [isOffDiagSemiseparable_iff, isStrictlyUpperSemiseparable_zero_iff,
    isStrictlyLowerSemiseparable_zero_iff]

private lemma sum_fin_extend_zero {s t : ℕ} (hst : s ≤ t) (a b : Fin s → R) :
    ∑ r : Fin t, (if h : r.val < s then a ⟨r.val, h⟩ else 0) *
        (if h : r.val < s then b ⟨r.val, h⟩ else 0) =
      ∑ r : Fin s, a r * b r := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin t ↦ r.val < s)]
  have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ ¬ r.val < s),
      (if h : r.val < s then a ⟨r.val, h⟩ else 0) *
        (if h : r.val < s then b ⟨r.val, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [dite_eq_right (Finset.mem_filter.mp hr).2, zero_mul]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun r _ ↦ Fin.castLE hst r)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_inj.mp h)
    (fun r hr ↦ ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun r _ ↦ by simp [r.isLt]

private lemma sum_elim_finSum {s₁ s₂ : ℕ} (u₁ v₁ : Fin s₁ → R) (u₂ v₂ : Fin s₂ → R) :
    (∑ r : Fin s₁, u₁ r * v₁ r) + ∑ r : Fin s₂, u₂ r * v₂ r =
      ∑ r : Fin (s₁ + s₂), Sum.elim u₁ u₂ (finSumFinEquiv.symm r) *
        Sum.elim v₁ v₂ (finSumFinEquiv.symm r) := by
  symm
  rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun r ↦ Sum.elim u₁ u₂ r * Sum.elim v₁ v₂ r)
    fun _ ↦ rfl, Fintype.sum_sum_type]
  simp

/-- Strict upper semiseparability is monotone in the rank bound `s`. -/
theorem IsStrictlyUpperSemiseparable.mono {s t : ℕ} (hst : s ≤ t) {A : Matrix n n R}
    (hA : IsStrictlyUpperSemiseparable s A) : IsStrictlyUpperSemiseparable t A := by
  rcases hA with ⟨u, v, huv⟩
  refine ⟨fun i r ↦ if h : r.val < s then u i ⟨r.val, h⟩ else 0,
    fun j r ↦ if h : r.val < s then v j ⟨r.val, h⟩ else 0, fun i j hij ↦ ?_⟩
  rw [huv hij, sum_fin_extend_zero hst]

/-- Strict lower semiseparability is monotone in the rank bound `s`. -/
theorem IsStrictlyLowerSemiseparable.mono {s t : ℕ} (hst : s ≤ t) {A : Matrix n n R}
    (hA : IsStrictlyLowerSemiseparable s A) : IsStrictlyLowerSemiseparable t A := by
  rcases hA with ⟨u, v, huv⟩
  refine ⟨fun i r ↦ if h : r.val < s then u i ⟨r.val, h⟩ else 0,
    fun j r ↦ if h : r.val < s then v j ⟨r.val, h⟩ else 0, fun i j hij ↦ ?_⟩
  rw [huv hij, sum_fin_extend_zero hst]

/-- Off-diagonal semiseparability is monotone in the rank bound `s`. -/
theorem IsOffDiagSemiseparable.mono {s t : ℕ} (hst : s ≤ t) {A : Matrix n n R}
    (hA : IsOffDiagSemiseparable s A) : IsOffDiagSemiseparable t A :=
  ⟨hA.1.mono hst, hA.2.mono hst⟩

/-- The zero matrix is strictly upper semiseparable of every rank `s`. -/
theorem isStrictlyUpperSemiseparable_zero (s : ℕ) :
    IsStrictlyUpperSemiseparable s (0 : Matrix n n R) :=
  ((isStrictlyUpperSemiseparable_zero_iff (0 : Matrix n n R)).mpr fun _ _ _ ↦ rfl).mono
    (Nat.zero_le s)

/-- The zero matrix is strictly lower semiseparable of every rank `s`. -/
theorem isStrictlyLowerSemiseparable_zero (s : ℕ) :
    IsStrictlyLowerSemiseparable s (0 : Matrix n n R) :=
  ((isStrictlyLowerSemiseparable_zero_iff (0 : Matrix n n R)).mpr fun _ _ _ ↦ rfl).mono
    (Nat.zero_le s)

/-- The zero matrix is off-diagonal semiseparable of every rank `s`. -/
theorem isOffDiagSemiseparable_zero (s : ℕ) : IsOffDiagSemiseparable s (0 : Matrix n n R) :=
  ⟨isStrictlyUpperSemiseparable_zero s, isStrictlyLowerSemiseparable_zero s⟩

/-- Scalar multiplication preserves strict upper semiseparability. -/
theorem IsStrictlyUpperSemiseparable.smul {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (c : S) {s : ℕ} {A : Matrix n n R} (hA : IsStrictlyUpperSemiseparable s A) :
    IsStrictlyUpperSemiseparable s (c • A) := by
  rcases hA with ⟨u, v, huv⟩
  refine ⟨fun i r ↦ c • u i r, v, fun i j hij ↦ ?_⟩
  rw [Matrix.smul_apply, huv hij, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (smul_mul_assoc c _ _).symm

/-- Scalar multiplication preserves strict lower semiseparability. -/
theorem IsStrictlyLowerSemiseparable.smul {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (c : S) {s : ℕ} {A : Matrix n n R} (hA : IsStrictlyLowerSemiseparable s A) :
    IsStrictlyLowerSemiseparable s (c • A) := by
  rcases hA with ⟨u, v, huv⟩
  refine ⟨fun i r ↦ c • u i r, v, fun i j hij ↦ ?_⟩
  rw [Matrix.smul_apply, huv hij, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (smul_mul_assoc c _ _).symm

/-- Scalar multiplication preserves off-diagonal semiseparability. -/
theorem IsOffDiagSemiseparable.smul {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (c : S) {s : ℕ} {A : Matrix n n R} (hA : IsOffDiagSemiseparable s A) :
    IsOffDiagSemiseparable s (c • A) :=
  ⟨hA.1.smul c, hA.2.smul c⟩

/-- Addition of strictly upper semiseparable matrices adds their rank bounds (`s₁ + s₂`). -/
theorem IsStrictlyUpperSemiseparable.add {s₁ s₂ : ℕ} {A B : Matrix n n R}
    (hA : IsStrictlyUpperSemiseparable s₁ A) (hB : IsStrictlyUpperSemiseparable s₂ B) :
    IsStrictlyUpperSemiseparable (s₁ + s₂) (A + B) := by
  rcases hA with ⟨u₁, v₁, hu₁⟩
  rcases hB with ⟨u₂, v₂, hu₂⟩
  refine ⟨fun i r ↦ Sum.elim (u₁ i) (u₂ i) (finSumFinEquiv.symm r),
    fun j r ↦ Sum.elim (v₁ j) (v₂ j) (finSumFinEquiv.symm r), fun i j hij ↦ ?_⟩
  rw [Matrix.add_apply, hu₁ hij, hu₂ hij, sum_elim_finSum]

/-- Addition of strictly lower semiseparable matrices adds their rank bounds (`s₁ + s₂`). -/
theorem IsStrictlyLowerSemiseparable.add {s₁ s₂ : ℕ} {A B : Matrix n n R}
    (hA : IsStrictlyLowerSemiseparable s₁ A) (hB : IsStrictlyLowerSemiseparable s₂ B) :
    IsStrictlyLowerSemiseparable (s₁ + s₂) (A + B) := by
  rcases hA with ⟨u₁, v₁, hu₁⟩
  rcases hB with ⟨u₂, v₂, hu₂⟩
  refine ⟨fun i r ↦ Sum.elim (u₁ i) (u₂ i) (finSumFinEquiv.symm r),
    fun j r ↦ Sum.elim (v₁ j) (v₂ j) (finSumFinEquiv.symm r), fun i j hij ↦ ?_⟩
  rw [Matrix.add_apply, hu₁ hij, hu₂ hij, sum_elim_finSum]

/-- Addition of off-diagonal semiseparable matrices adds their rank bounds (`s₁ + s₂`). -/
theorem IsOffDiagSemiseparable.add {s₁ s₂ : ℕ} {A B : Matrix n n R}
    (hA : IsOffDiagSemiseparable s₁ A) (hB : IsOffDiagSemiseparable s₂ B) :
    IsOffDiagSemiseparable (s₁ + s₂) (A + B) :=
  ⟨hA.1.add hB.1, hA.2.add hB.2⟩

end SemiringCore

section RingClosure

variable {n R : Type*} [LT n] [Ring R]

/-- Negation preserves strict upper semiseparability. -/
theorem IsStrictlyUpperSemiseparable.neg {s : ℕ} {A : Matrix n n R}
    (hA : IsStrictlyUpperSemiseparable s A) : IsStrictlyUpperSemiseparable s (-A) := by
  rcases hA with ⟨u, v, huv⟩
  refine ⟨fun i r ↦ -u i r, v, fun i j hij ↦ ?_⟩
  simp only [Matrix.neg_apply, huv hij, neg_mul, Finset.sum_neg_distrib]

/-- Negation preserves strict lower semiseparability. -/
theorem IsStrictlyLowerSemiseparable.neg {s : ℕ} {A : Matrix n n R}
    (hA : IsStrictlyLowerSemiseparable s A) : IsStrictlyLowerSemiseparable s (-A) := by
  rcases hA with ⟨u, v, huv⟩
  refine ⟨fun i r ↦ -u i r, v, fun i j hij ↦ ?_⟩
  simp only [Matrix.neg_apply, huv hij, neg_mul, Finset.sum_neg_distrib]

/-- Negation preserves off-diagonal semiseparability. -/
theorem IsOffDiagSemiseparable.neg {s : ℕ} {A : Matrix n n R}
    (hA : IsOffDiagSemiseparable s A) : IsOffDiagSemiseparable s (-A) :=
  ⟨hA.1.neg, hA.2.neg⟩

/-- Subtraction of strictly upper semiseparable matrices adds their rank bounds (`s₁ + s₂`). -/
theorem IsStrictlyUpperSemiseparable.sub {s₁ s₂ : ℕ} {A B : Matrix n n R}
    (hA : IsStrictlyUpperSemiseparable s₁ A) (hB : IsStrictlyUpperSemiseparable s₂ B) :
    IsStrictlyUpperSemiseparable (s₁ + s₂) (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

/-- Subtraction of strictly lower semiseparable matrices adds their rank bounds (`s₁ + s₂`). -/
theorem IsStrictlyLowerSemiseparable.sub {s₁ s₂ : ℕ} {A B : Matrix n n R}
    (hA : IsStrictlyLowerSemiseparable s₁ A) (hB : IsStrictlyLowerSemiseparable s₂ B) :
    IsStrictlyLowerSemiseparable (s₁ + s₂) (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

/-- Subtraction of off-diagonal semiseparable matrices adds their rank bounds (`s₁ + s₂`). -/
theorem IsOffDiagSemiseparable.sub {s₁ s₂ : ℕ} {A B : Matrix n n R}
    (hA : IsOffDiagSemiseparable s₁ A) (hB : IsOffDiagSemiseparable s₂ B) :
    IsOffDiagSemiseparable (s₁ + s₂) (A - B) :=
  ⟨hA.1.sub hB.1, hA.2.sub hB.2⟩

end RingClosure

section DiagonalAndOrder

variable {n R : Type*} [Preorder n] [DecidableEq n] [Semiring R]

/-- Every diagonal matrix is strictly upper semiseparable of every rank `s`. -/
theorem isStrictlyUpperSemiseparable_diagonal (s : ℕ) (d : n → R) :
    IsStrictlyUpperSemiseparable s (diagonal d) :=
  ((isStrictlyUpperSemiseparable_zero_iff (diagonal d)).mpr
    fun _ _ hij ↦ diagonal_apply_ne d (ne_of_lt hij)).mono (Nat.zero_le s)

/-- Every diagonal matrix is strictly lower semiseparable of every rank `s`. -/
theorem isStrictlyLowerSemiseparable_diagonal (s : ℕ) (d : n → R) :
    IsStrictlyLowerSemiseparable s (diagonal d) :=
  ((isStrictlyLowerSemiseparable_zero_iff (diagonal d)).mpr
    fun _ _ hij ↦ diagonal_apply_ne d (ne_of_gt hij)).mono (Nat.zero_le s)

/-- Every diagonal matrix is off-diagonal semiseparable of every rank `s`. -/
theorem isOffDiagSemiseparable_diagonal (s : ℕ) (d : n → R) :
    IsOffDiagSemiseparable s (diagonal d) :=
  ⟨isStrictlyUpperSemiseparable_diagonal s d, isStrictlyLowerSemiseparable_diagonal s d⟩

/-- Adding a diagonal matrix does not change strict upper semiseparability. -/
theorem isStrictlyUpperSemiseparable_add_diagonal_iff (s : ℕ) (A : Matrix n n R) (d : n → R) :
    IsStrictlyUpperSemiseparable s (A + diagonal d) ↔ IsStrictlyUpperSemiseparable s A := by
  simp only [isStrictlyUpperSemiseparable_iff]
  constructor <;> rintro ⟨u, v, huv⟩ <;> refine ⟨u, v, fun i j hij ↦ ?_⟩
  · have h := huv hij; rwa [Matrix.add_apply, diagonal_apply_ne d (ne_of_lt hij), add_zero] at h
  · rw [Matrix.add_apply, diagonal_apply_ne d (ne_of_lt hij), add_zero]; exact huv hij

/-- Adding a diagonal matrix does not change strict lower semiseparability. -/
theorem isStrictlyLowerSemiseparable_add_diagonal_iff (s : ℕ) (A : Matrix n n R) (d : n → R) :
    IsStrictlyLowerSemiseparable s (A + diagonal d) ↔ IsStrictlyLowerSemiseparable s A := by
  simp only [isStrictlyLowerSemiseparable_iff]
  constructor <;> rintro ⟨u, v, huv⟩ <;> refine ⟨u, v, fun i j hij ↦ ?_⟩
  · have h := huv hij; rwa [Matrix.add_apply, diagonal_apply_ne d (ne_of_gt hij), add_zero] at h
  · rw [Matrix.add_apply, diagonal_apply_ne d (ne_of_gt hij), add_zero]; exact huv hij

/-- Adding a diagonal matrix does not change off-diagonal semiseparability. -/
theorem isOffDiagSemiseparable_add_diagonal_iff (s : ℕ) (A : Matrix n n R) (d : n → R) :
    IsOffDiagSemiseparable s (A + diagonal d) ↔ IsOffDiagSemiseparable s A := by
  simp only [isOffDiagSemiseparable_iff, isStrictlyUpperSemiseparable_add_diagonal_iff,
    isStrictlyLowerSemiseparable_add_diagonal_iff]

/-- Adding a diagonal perturbation preserves strict upper semiseparability of the same rank `s`. -/
theorem IsStrictlyUpperSemiseparable.add_diagonal {s : ℕ} {A : Matrix n n R}
    (hA : IsStrictlyUpperSemiseparable s A) (d : n → R) :
    IsStrictlyUpperSemiseparable s (A + diagonal d) :=
  (isStrictlyUpperSemiseparable_add_diagonal_iff s A d).mpr hA

/-- Adding a diagonal perturbation preserves strict lower semiseparability of the same rank `s`. -/
theorem IsStrictlyLowerSemiseparable.add_diagonal {s : ℕ} {A : Matrix n n R}
    (hA : IsStrictlyLowerSemiseparable s A) (d : n → R) :
    IsStrictlyLowerSemiseparable s (A + diagonal d) :=
  (isStrictlyLowerSemiseparable_add_diagonal_iff s A d).mpr hA

/-- Adding a diagonal perturbation preserves off-diagonal semiseparability of the same rank `s`. -/
theorem IsOffDiagSemiseparable.add_diagonal {s : ℕ} {A : Matrix n n R}
    (hA : IsOffDiagSemiseparable s A) (d : n → R) :
    IsOffDiagSemiseparable s (A + diagonal d) :=
  (isOffDiagSemiseparable_add_diagonal_iff s A d).mpr hA

end DiagonalAndOrder

/-- Over a linearly ordered index type, rank-`0` off-diagonal semiseparability is equivalent to
vanishing on all off-diagonal entries `i ≠ j`. -/
theorem isOffDiagSemiseparable_zero_iff_ne {n R : Type*} [LinearOrder n] [Semiring R]
    (A : Matrix n n R) :
    IsOffDiagSemiseparable 0 A ↔ ∀ ⦃i j : n⦄, i ≠ j → A i j = 0 := by
  rw [isOffDiagSemiseparable_zero_iff]
  refine ⟨fun ⟨hu, hl⟩ i j hij ↦ ?_, fun h ↦ ⟨fun _ _ hij ↦ h (ne_of_lt hij),
    fun _ _ hij ↦ h (ne_of_gt hij)⟩⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hu hlt
  · exact hl hgt

section Transpose

variable {n R : Type*} [LT n] [CommSemiring R]

/-- Over a commutative semiring, `Aᵀ` is strictly upper semiseparable of rank `s` if and only if
`A` is strictly lower semiseparable of rank `s`. -/
theorem isStrictlyUpperSemiseparable_transpose_iff (s : ℕ) (A : Matrix n n R) :
    IsStrictlyUpperSemiseparable s Aᵀ ↔ IsStrictlyLowerSemiseparable s A := by
  simp only [isStrictlyUpperSemiseparable_iff, isStrictlyLowerSemiseparable_iff, transpose_apply]
  constructor <;> rintro ⟨u, v, huv⟩ <;> refine ⟨v, u, fun i j hij ↦ ?_⟩ <;>
    · rw [huv hij]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Over a commutative semiring, `Aᵀ` is strictly lower semiseparable of rank `s` if and only if
`A` is strictly upper semiseparable of rank `s`. -/
theorem isStrictlyLowerSemiseparable_transpose_iff (s : ℕ) (A : Matrix n n R) :
    IsStrictlyLowerSemiseparable s Aᵀ ↔ IsStrictlyUpperSemiseparable s A := by
  simpa only [transpose_transpose] using (isStrictlyUpperSemiseparable_transpose_iff s Aᵀ).symm

/-- Over a commutative semiring, `Aᵀ` is off-diagonal semiseparable of rank `s` if and only if `A`
is off-diagonal semiseparable of rank `s`. -/
theorem isOffDiagSemiseparable_transpose_iff (s : ℕ) (A : Matrix n n R) :
    IsOffDiagSemiseparable s Aᵀ ↔ IsOffDiagSemiseparable s A := by
  simp only [isOffDiagSemiseparable_iff, isStrictlyUpperSemiseparable_transpose_iff,
    isStrictlyLowerSemiseparable_transpose_iff, and_comm]

/-- Transposing a strictly lower semiseparable matrix yields a strictly upper semiseparable
matrix of the same rank. -/
theorem IsStrictlyLowerSemiseparable.transpose {s : ℕ} {A : Matrix n n R}
    (hA : IsStrictlyLowerSemiseparable s A) : IsStrictlyUpperSemiseparable s Aᵀ :=
  (isStrictlyUpperSemiseparable_transpose_iff s A).mpr hA

/-- Transposing a strictly upper semiseparable matrix yields a strictly lower semiseparable
matrix of the same rank. -/
theorem IsStrictlyUpperSemiseparable.transpose {s : ℕ} {A : Matrix n n R}
    (hA : IsStrictlyUpperSemiseparable s A) : IsStrictlyLowerSemiseparable s Aᵀ :=
  (isStrictlyLowerSemiseparable_transpose_iff s A).mpr hA

/-- Transposing an off-diagonal semiseparable matrix preserves off-diagonal semiseparability. -/
theorem IsOffDiagSemiseparable.transpose {s : ℕ} {A : Matrix n n R}
    (hA : IsOffDiagSemiseparable s A) : IsOffDiagSemiseparable s Aᵀ :=
  (isOffDiagSemiseparable_transpose_iff s A).mpr hA

end Transpose

section ConjTranspose

variable {n R : Type*} [LT n] [Semiring R] [StarRing R]

/-- Over any star semiring, `Aᴴ` is strictly upper semiseparable of rank `s` if and only if `A`
is strictly lower semiseparable of rank `s`. -/
theorem isStrictlyUpperSemiseparable_conjTranspose_iff (s : ℕ) (A : Matrix n n R) :
    IsStrictlyUpperSemiseparable s Aᴴ ↔ IsStrictlyLowerSemiseparable s A := by
  simp only [isStrictlyUpperSemiseparable_iff, isStrictlyLowerSemiseparable_iff,
    conjTranspose_apply]
  refine ⟨fun ⟨u, v, huv⟩ ↦ ⟨fun i r ↦ star (v i r), fun j r ↦ star (u j r), fun i j hij ↦ ?_⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨fun i r ↦ star (v i r), fun j r ↦ star (u j r), fun i j hij ↦ ?_⟩⟩
  · simpa only [star_star, star_sum, star_mul] using congrArg star (huv hij)
  · rw [huv hij, star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ star_mul _ _

/-- Over any star semiring, `Aᴴ` is strictly lower semiseparable of rank `s` if and only if `A`
is strictly upper semiseparable of rank `s`. -/
theorem isStrictlyLowerSemiseparable_conjTranspose_iff (s : ℕ) (A : Matrix n n R) :
    IsStrictlyLowerSemiseparable s Aᴴ ↔ IsStrictlyUpperSemiseparable s A := by
  simpa only [conjTranspose_conjTranspose] using
    (isStrictlyUpperSemiseparable_conjTranspose_iff s Aᴴ).symm

/-- Over any star semiring, `Aᴴ` is off-diagonal semiseparable of rank `s` if and only if `A` is
off-diagonal semiseparable of rank `s`. -/
theorem isOffDiagSemiseparable_conjTranspose_iff (s : ℕ) (A : Matrix n n R) :
    IsOffDiagSemiseparable s Aᴴ ↔ IsOffDiagSemiseparable s A := by
  simp only [isOffDiagSemiseparable_iff, isStrictlyUpperSemiseparable_conjTranspose_iff,
    isStrictlyLowerSemiseparable_conjTranspose_iff, and_comm]

/-- Conjugate-transposing a strictly lower semiseparable matrix yields a strictly upper
semiseparable matrix of the same rank. -/
theorem IsStrictlyLowerSemiseparable.conjTranspose {s : ℕ} {A : Matrix n n R}
    (hA : IsStrictlyLowerSemiseparable s A) : IsStrictlyUpperSemiseparable s Aᴴ :=
  (isStrictlyUpperSemiseparable_conjTranspose_iff s A).mpr hA

/-- Conjugate-transposing a strictly upper semiseparable matrix yields a strictly lower
semiseparable matrix of the same rank. -/
theorem IsStrictlyUpperSemiseparable.conjTranspose {s : ℕ} {A : Matrix n n R}
    (hA : IsStrictlyUpperSemiseparable s A) : IsStrictlyLowerSemiseparable s Aᴴ :=
  (isStrictlyLowerSemiseparable_conjTranspose_iff s A).mpr hA

/-- Conjugate-transposing an off-diagonal semiseparable matrix preserves off-diagonal
semiseparability. -/
theorem IsOffDiagSemiseparable.conjTranspose {s : ℕ} {A : Matrix n n R}
    (hA : IsOffDiagSemiseparable s A) : IsOffDiagSemiseparable s Aᴴ :=
  (isOffDiagSemiseparable_conjTranspose_iff s A).mpr hA

end ConjTranspose

end SemiseparablePredicates

section RankOneGenerators

/-- Symmetric rank-`1` generator matrix with `(i, j)` entry `u i * v j` for `j ≤ i` and
`u j * v i` for `i < j`. -/
def symmSemiseparableMatrix {n R : Type*} [LE n] [DecidableLE n] [Mul R]
    (u v : n → R) : Matrix n n R :=
  Matrix.of fun i j ↦ if j ≤ i then u i * v j else u j * v i

/-- Definitional expansion of `Matrix.symmSemiseparableMatrix`. -/
theorem symmSemiseparableMatrix_def {n R : Type*} [LE n] [DecidableLE n] [Mul R]
    (u v : n → R) :
    symmSemiseparableMatrix u v = Matrix.of fun i j ↦ if j ≤ i then u i * v j else u j * v i := by
  rfl

/-- Entrywise evaluation of `Matrix.symmSemiseparableMatrix`. -/
@[simp, grind =]
theorem symmSemiseparableMatrix_apply {n R : Type*} [LE n] [DecidableLE n] [Mul R]
    (u v : n → R) (i j : n) :
    symmSemiseparableMatrix u v i j = if j ≤ i then u i * v j else u j * v i := by
  rfl

/-- Lower-triangle and diagonal entry evaluation (`j ≤ i`) of `Matrix.symmSemiseparableMatrix`. -/
theorem symmSemiseparableMatrix_apply_of_le {n R : Type*} [LE n] [DecidableLE n] [Mul R]
    (u v : n → R) {i j : n} (hji : j ≤ i) :
    symmSemiseparableMatrix u v i j = u i * v j := by
  simp only [symmSemiseparableMatrix_apply, hji, ↓reduceIte]

/-- Strictly upper entry evaluation (`i < j`) of `Matrix.symmSemiseparableMatrix`. -/
theorem symmSemiseparableMatrix_apply_of_lt {n R : Type*} [Preorder n] [DecidableLE n] [Mul R]
    (u v : n → R) {i j : n} (hij : i < j) :
    symmSemiseparableMatrix u v i j = u j * v i := by
  simp only [symmSemiseparableMatrix_apply, not_le_of_gt hij, ↓reduceIte]

/-- `Matrix.symmSemiseparableMatrix u v` is symmetric (`Aᵀ = A`). -/
theorem isSymm_symmSemiseparableMatrix {n R : Type*} [LinearOrder n] [Mul R]
    (u v : n → R) : (symmSemiseparableMatrix u v).IsSymm := by
  ext i j
  rw [transpose_apply, symmSemiseparableMatrix_apply, symmSemiseparableMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.le, not_le_of_gt hij, ↓reduceIte]
  · rfl
  · simp only [hji.le, not_le_of_gt hji, ↓reduceIte]

/-- `Matrix.symmSemiseparableMatrix u v` is off-diagonal semiseparable of rank `1`. -/
theorem isOffDiagSemiseparable_one_symmSemiseparableMatrix {n R : Type*} [LinearOrder n]
    [CommSemiring R] (u v : n → R) :
    IsOffDiagSemiseparable 1 (symmSemiseparableMatrix u v) := by
  refine ⟨⟨fun i _ ↦ v i, fun j _ ↦ u j, fun i j hij ↦ ?_⟩,
    ⟨fun i _ ↦ u i, fun j _ ↦ v j, fun i j hij ↦ ?_⟩⟩
  · rw [symmSemiseparableMatrix_apply_of_lt u v hij, Fin.sum_univ_one, mul_comm]
  · rw [symmSemiseparableMatrix_apply_of_le u v hij.le, Fin.sum_univ_one]

/-- `Matrix.symmSemiseparableMatrix u v` is also off-diagonal semiseparable of rank `2`. -/
theorem isOffDiagSemiseparable_two_symmSemiseparableMatrix {n R : Type*} [LinearOrder n]
    [CommSemiring R] (u v : n → R) :
    IsOffDiagSemiseparable 2 (symmSemiseparableMatrix u v) :=
  (isOffDiagSemiseparable_one_symmSemiseparableMatrix u v).mono (by decide)

/-- Skew-symmetric rank-`1` off-diagonal generator matrix with entry `u i * v j` for `j < i`,
`0` on the diagonal, and `-(u j * v i)` for `i < j`. -/
def skewSemiseparableMatrix {n R : Type*} [LT n] [DecidableLT n] [Ring R]
    (u v : n → R) : Matrix n n R :=
  Matrix.of fun i j ↦ if j < i then u i * v j else if i < j then -(u j * v i) else 0

/-- Definitional expansion of `Matrix.skewSemiseparableMatrix`. -/
theorem skewSemiseparableMatrix_def {n R : Type*} [LT n] [DecidableLT n] [Ring R]
    (u v : n → R) :
    skewSemiseparableMatrix u v =
      Matrix.of fun i j ↦ if j < i then u i * v j else if i < j then -(u j * v i) else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.skewSemiseparableMatrix`. -/
@[simp, grind =]
theorem skewSemiseparableMatrix_apply {n R : Type*} [LT n] [DecidableLT n] [Ring R]
    (u v : n → R) (i j : n) :
    skewSemiseparableMatrix u v i j =
      if j < i then u i * v j else if i < j then -(u j * v i) else 0 := by
  rfl

/-- Diagonal entries of `Matrix.skewSemiseparableMatrix u v` vanish. -/
theorem skewSemiseparableMatrix_apply_self {n R : Type*} [Preorder n] [DecidableLT n] [Ring R]
    (u v : n → R) (i : n) : skewSemiseparableMatrix u v i i = 0 := by
  simp [skewSemiseparableMatrix_apply]

/-- Strictly lower entries (`j < i`) of `Matrix.skewSemiseparableMatrix u v` equal `u i * v j`. -/
theorem skewSemiseparableMatrix_apply_lower {n R : Type*} [LT n] [DecidableLT n] [Ring R]
    (u v : n → R) {i j : n} (hji : j < i) :
    skewSemiseparableMatrix u v i j = u i * v j := by
  simp only [skewSemiseparableMatrix_apply, hji, ↓reduceIte]

/-- Strictly upper entries (`i < j`) of `Matrix.skewSemiseparableMatrix u v` equal
`-(u j * v i)`. -/
theorem skewSemiseparableMatrix_apply_upper {n R : Type*} [Preorder n] [DecidableLT n] [Ring R]
    (u v : n → R) {i j : n} (hij : i < j) :
    skewSemiseparableMatrix u v i j = -(u j * v i) := by
  simp only [skewSemiseparableMatrix_apply, lt_asymm hij, hij, ↓reduceIte]

/-- `Matrix.skewSemiseparableMatrix u v` is skew-symmetric (`Aᵀ = -A`). -/
theorem transpose_skewSemiseparableMatrix {n R : Type*} [Preorder n] [DecidableLT n] [Ring R]
    (u v : n → R) : (skewSemiseparableMatrix u v)ᵀ = -skewSemiseparableMatrix u v := by
  ext i j
  rw [transpose_apply, Matrix.neg_apply, skewSemiseparableMatrix_apply,
    skewSemiseparableMatrix_apply]
  by_cases hij : i < j
  · simp only [hij, lt_asymm hij, ↓reduceIte, neg_neg]
  · by_cases hji : j < i
    · simp only [hij, hji, ↓reduceIte]
    · simp only [hij, hji, ↓reduceIte, neg_zero]

/-- `Matrix.skewSemiseparableMatrix u v` is off-diagonal semiseparable of rank `1`. -/
theorem isOffDiagSemiseparable_one_skewSemiseparableMatrix {n R : Type*} [Preorder n]
    [DecidableLT n] [CommRing R] (u v : n → R) :
    IsOffDiagSemiseparable 1 (skewSemiseparableMatrix u v) := by
  refine ⟨⟨fun i _ ↦ v i, fun j _ ↦ -u j, fun i j hij ↦ ?_⟩,
    ⟨fun i _ ↦ u i, fun j _ ↦ v j, fun i j hij ↦ ?_⟩⟩
  · rw [skewSemiseparableMatrix_apply_upper u v hij, Fin.sum_univ_one, mul_neg, mul_comm]
  · rw [skewSemiseparableMatrix_apply_lower u v hij, Fin.sum_univ_one]

end RankOneGenerators

/-! ### 2. Hackbusch off-diagonal block low-rank characterization -/

section SubmatrixRank

/-- **Hackbusch strictly upper off-diagonal factorization**: if `A` is strictly upper semiseparable
of rank `s` and `∀ i j, r i < c j`, then `A.submatrix r c = U * V` factoring through `Fin s`. -/
theorem IsStrictlyUpperSemiseparable.exists_submatrix_eq_mul {n I J R : Type*} [LT n]
    [Semiring R] {s : ℕ} {A : Matrix n n R} (hA : IsStrictlyUpperSemiseparable s A)
    (r : I → n) (c : J → n) (hrc : ∀ i j, r i < c j) :
    ∃ (U : Matrix I (Fin s) R) (V : Matrix (Fin s) J R), A.submatrix r c = U * V := by
  rcases hA with ⟨u, v, huv⟩
  refine ⟨Matrix.of fun i k ↦ u (r i) k, Matrix.of fun k j ↦ v (c j) k, ?_⟩
  ext i j; rw [submatrix_apply, Matrix.mul_apply]; exact huv (hrc i j)

/-- **Hackbusch strictly lower off-diagonal factorization**: if `A` is strictly lower semiseparable
of rank `s` and `∀ i j, c j < r i`, then `A.submatrix r c = U * V` factoring through `Fin s`. -/
theorem IsStrictlyLowerSemiseparable.exists_submatrix_eq_mul {n I J R : Type*} [LT n]
    [Semiring R] {s : ℕ} {A : Matrix n n R} (hA : IsStrictlyLowerSemiseparable s A)
    (r : I → n) (c : J → n) (hcr : ∀ i j, c j < r i) :
    ∃ (U : Matrix I (Fin s) R) (V : Matrix (Fin s) J R), A.submatrix r c = U * V := by
  rcases hA with ⟨u, v, huv⟩
  refine ⟨Matrix.of fun i k ↦ u (r i) k, Matrix.of fun k j ↦ v (c j) k, ?_⟩
  ext i j; rw [submatrix_apply, Matrix.mul_apply]; exact huv (hcr i j)

/-- **Hackbusch strictly upper off-diagonal rank bound**: if `A` is strictly upper semiseparable
of rank `s` and `∀ i j, r i < c j`, then `(A.submatrix r c).rank ≤ s`. -/
theorem IsStrictlyUpperSemiseparable.rank_submatrix_le {n I J K : Type*} [LT n] [Finite J]
    [CommSemiring K] [StrongRankCondition K] {s : ℕ} {A : Matrix n n K}
    (hA : IsStrictlyUpperSemiseparable s A) (r : I → n) (c : J → n) (hrc : ∀ i j, r i < c j) :
    (A.submatrix r c).rank ≤ s := by
  rcases hA.exists_submatrix_eq_mul r c hrc with ⟨U, V, hUV⟩
  rw [hUV]
  exact (rank_mul_le_left U V).trans (rank_le_card_width U |>.trans_eq (Fintype.card_fin s))

/-- **Hackbusch strictly lower off-diagonal rank bound**: if `A` is strictly lower semiseparable
of rank `s` and `∀ i j, c j < r i`, then `(A.submatrix r c).rank ≤ s`. -/
theorem IsStrictlyLowerSemiseparable.rank_submatrix_le {n I J K : Type*} [LT n] [Finite J]
    [CommSemiring K] [StrongRankCondition K] {s : ℕ} {A : Matrix n n K}
    (hA : IsStrictlyLowerSemiseparable s A) (r : I → n) (c : J → n) (hcr : ∀ i j, c j < r i) :
    (A.submatrix r c).rank ≤ s := by
  rcases hA.exists_submatrix_eq_mul r c hcr with ⟨U, V, hUV⟩
  rw [hUV]
  exact (rank_mul_le_left U V).trans (rank_le_card_width U |>.trans_eq (Fintype.card_fin s))

/-- **Contrapositive rank lower-bound obstruction (lower triangle)**: an invertible `m × m`
strictly lower off-diagonal submatrix rules out strict lower semiseparability of rank `s < m`. -/
theorem not_isStrictlyLowerSemiseparable_of_det_submatrix_ne_zero {n K : Type*} [LT n]
    [CommRing K] [IsDomain K] {m : ℕ} {A : Matrix n n K} (r c : Fin m → n)
    (hcr : ∀ i j, c j < r i) (hdet : (A.submatrix r c).det ≠ 0) :
    ∀ s < m, ¬ IsStrictlyLowerSemiseparable s A := by
  intro s hsm hs
  have hle : (A.submatrix r c).rank ≤ s := hs.rank_submatrix_le r c hcr
  have heq : (A.submatrix r c).rank = m := by
    simpa only [Fintype.card_fin] using rank_of_det_ne_zero hdet
  omega

/-- **Contrapositive rank lower-bound obstruction (upper triangle)**: an invertible `m × m`
strictly upper off-diagonal submatrix rules out strict upper semiseparability of rank `s < m`. -/
theorem not_isStrictlyUpperSemiseparable_of_det_submatrix_ne_zero {n K : Type*} [LT n]
    [CommRing K] [IsDomain K] {m : ℕ} {A : Matrix n n K} (r c : Fin m → n)
    (hrc : ∀ i j, r i < c j) (hdet : (A.submatrix r c).det ≠ 0) :
    ∀ s < m, ¬ IsStrictlyUpperSemiseparable s A := by
  intro s hsm hs
  have hle : (A.submatrix r c).rank ≤ s := hs.rank_submatrix_le r c hrc
  have heq : (A.submatrix r c).rank = m := by
    simpa only [Fintype.card_fin] using rank_of_det_ne_zero hdet
  omega

end SubmatrixRank

/-! ### 3. Parity-alternating skew-symmetric generator matrices -/

section ParitySkewSemiseparable

section ParityDef

variable {R : Type*} [Ring R]

/-- Parity-alternating skew-symmetric generator matrix of size `N × N`:
`A i j = a i * b j` when `i + j` is odd and `j < i`, `-(a j * b i)` when `i + j` is odd and
`i < j`, and `0` whenever `i + j` is even. -/
def paritySkewSemiseparable (a b : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    if Odd (i.val +
      j.val) then (if j.val < i.val then a i.val * b j.val else -(a j.val * b i.val)) else 0

/-- Definitional expansion of `Matrix.paritySkewSemiseparable`. -/
theorem paritySkewSemiseparable_def (a b : ℕ → R) (N : ℕ) :
    paritySkewSemiseparable a b N = Matrix.of fun i j ↦
      if Odd (i.val +
        j.val) then (if j.val < i.val then a i.val * b j.val else -(a j.val * b i.val)) else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.paritySkewSemiseparable`. -/
@[simp, grind =]
theorem paritySkewSemiseparable_apply (a b : ℕ → R) (N : ℕ) (i j : Fin N) :
    paritySkewSemiseparable a b N i j =
      if Odd (i.val +
        j.val) then (if j.val < i.val then a i.val * b j.val else -(a j.val * b i.val)) else 0 := by
  rfl

/-- Diagonal entries of `Matrix.paritySkewSemiseparable` vanish. -/
theorem paritySkewSemiseparable_apply_diag (a b : ℕ → R) (N : ℕ) (i : Fin N) :
    paritySkewSemiseparable a b N i i = 0 := by
  have hev : Even (i.val + i.val) := ⟨i.val, rfl⟩
  simp only [paritySkewSemiseparable_apply, Nat.not_odd_iff_even.mpr hev, ↓reduceIte]

/-- Entries of `Matrix.paritySkewSemiseparable` with even index sum `i + j` vanish. -/
theorem paritySkewSemiseparable_apply_even (a b : ℕ → R) (N : ℕ) {i j : Fin N}
    (hev : Even (i.val + j.val)) : paritySkewSemiseparable a b N i j = 0 := by
  simp only [paritySkewSemiseparable_apply, Nat.not_odd_iff_even.mpr hev, ↓reduceIte]

/-- Strictly lower entries (`j < i`) of `Matrix.paritySkewSemiseparable` with odd `i + j` equal
`a i * b j`. -/
theorem paritySkewSemiseparable_apply_lower (a b : ℕ → R) (N : ℕ) {i j : Fin N}
    (hodd : Odd (i.val + j.val)) (hji : j < i) :
    paritySkewSemiseparable a b N i j = a i.val * b j.val := by
  simp only [paritySkewSemiseparable_apply, hodd, show j.val < i.val from hji, ↓reduceIte]

/-- Strictly upper entries (`i < j`) of `Matrix.paritySkewSemiseparable` with odd `i + j` equal
`-(a j * b i)`. -/
theorem paritySkewSemiseparable_apply_upper (a b : ℕ → R) (N : ℕ) {i j : Fin N}
    (hodd : Odd (i.val + j.val)) (hij : i < j) :
    paritySkewSemiseparable a b N i j = -(a j.val * b i.val) := by
  simp only [paritySkewSemiseparable_apply, hodd, not_lt_of_gt (show i.val < j.val from hij),
    ↓reduceIte]

/-- `Matrix.paritySkewSemiseparable a b N` is skew-symmetric: `Aᵀ = -A`. -/
theorem transpose_paritySkewSemiseparable (a b : ℕ → R) (N : ℕ) :
    (paritySkewSemiseparable a b N)ᵀ = -paritySkewSemiseparable a b N := by
  ext i j
  rw [transpose_apply, Matrix.neg_apply, paritySkewSemiseparable_apply,
    paritySkewSemiseparable_apply, add_comm j.val i.val]
  by_cases hodd : Odd (i.val + j.val)
  · rcases lt_trichotomy i.val j.val with hij | _ | hji
    · simp only [hodd, hij, not_lt_of_gt hij, ↓reduceIte, neg_neg]
    · have hev : Even (i.val + j.val) := ⟨i.val, by omega⟩
      exact absurd hodd (Nat.not_odd_iff_even.mpr hev)
    · simp only [hodd, hji, not_lt_of_gt hji, ↓reduceIte]
  · simp only [hodd, ↓reduceIte, neg_zero]

end ParityDef

/-- Over a commutative star ring, if `a` and `b` take star-invariant values, then
`Matrix.paritySkewSemiseparable a b N` is skew-Hermitian (`Aᴴ = -A`). -/
theorem conjTranspose_paritySkewSemiseparable {R : Type*} [CommRing R] [StarRing R]
    (a b : ℕ → R) (N : ℕ) (ha : ∀ k, star (a k) = a k) (hb : ∀ k, star (b k) = b k) :
    (paritySkewSemiseparable a b N)ᴴ = -paritySkewSemiseparable a b N := by
  ext i j
  rw [conjTranspose_apply, Matrix.neg_apply]
  have htr : paritySkewSemiseparable a b N j i = -paritySkewSemiseparable a b N i j := by
    have h := congr_fun (congr_fun (transpose_paritySkewSemiseparable a b N) i) j
    simpa only [transpose_apply, Matrix.neg_apply] using h
  have hstar : star (paritySkewSemiseparable a b N j i) = paritySkewSemiseparable a b N j i := by
    rw [paritySkewSemiseparable_apply]
    by_cases hodd : Odd (j.val + i.val)
    · by_cases hij : i.val < j.val
      · simp only [hodd, hij, ↓reduceIte, star_mul, ha, hb, mul_comm]
      · simp only [hodd, hij, ↓reduceIte, star_neg, star_mul, ha, hb, mul_comm]
    · simp only [hodd, ↓reduceIte, star_zero]
  rw [hstar, htr]

/-- Over `ℂ`, for real-valued sequences `a, b : ℕ → ℝ`, the coerced parity-alternating generator
matrix is skew-Hermitian (`Aᴴ = -A`). -/
theorem conjTranspose_paritySkewSemiseparable_complex (a b : ℕ → ℝ) (N : ℕ) :
    (paritySkewSemiseparable (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) N)ᴴ =
      -paritySkewSemiseparable (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) N :=
  conjTranspose_paritySkewSemiseparable _ _ N
    (fun _ ↦ Complex.conj_ofReal _) (fun _ ↦ Complex.conj_ofReal _)

section ParityFactors

/-- Left parity-splitting mask selecting `f i` on slot `0` when `i` is even and on slot `1` when
`i` is odd. -/
def parityEvenFactor {R : Type*} [Zero R] (f : ℕ → R) (N : ℕ) (i : Fin N) (r : Fin 2) : R :=
  if r = 0 then (if Even i.val then f i.val else 0) else (if Odd i.val then f i.val else 0)

/-- Definitional expansion of `Matrix.parityEvenFactor`. -/
theorem parityEvenFactor_def {R : Type*} [Zero R] (f : ℕ → R) (N : ℕ) (i : Fin N)
    (r : Fin 2) :
    parityEvenFactor f N i r =
      if r = 0 then (if Even i.val then f i.val else 0) else (if Odd i.val then f i.val else 0)
        := by
  rfl

/-- Evaluation of `Matrix.parityEvenFactor`. -/
@[simp, grind =]
theorem parityEvenFactor_apply {R : Type*} [Zero R] (f : ℕ → R) (N : ℕ) (i : Fin N)
    (r : Fin 2) :
    parityEvenFactor f N i r =
      if r = 0 then (if Even i.val then f i.val else 0) else (if Odd i.val then f i.val else 0)
        := by
  rfl

/-- Right parity-splitting mask selecting `f j` on slot `0` when `j` is odd and on slot `1` when
`j` is even. -/
def parityOddFactor {R : Type*} [Zero R] (f : ℕ → R) (N : ℕ) (j : Fin N) (r : Fin 2) : R :=
  if r = 0 then (if Odd j.val then f j.val else 0) else (if Even j.val then f j.val else 0)

/-- Definitional expansion of `Matrix.parityOddFactor`. -/
theorem parityOddFactor_def {R : Type*} [Zero R] (f : ℕ → R) (N : ℕ) (j : Fin N)
    (r : Fin 2) :
    parityOddFactor f N j r =
      if r = 0 then (if Odd j.val then f j.val else 0) else (if Even j.val then f j.val else 0)
        := by
  rfl

/-- Evaluation of `Matrix.parityOddFactor`. -/
@[simp, grind =]
theorem parityOddFactor_apply {R : Type*} [Zero R] (f : ℕ → R) (N : ℕ) (j : Fin N)
    (r : Fin 2) :
    parityOddFactor f N j r =
      if r = 0 then (if Odd j.val then f j.val else 0) else (if Even j.val then f j.val else 0)
        := by
  rfl

private lemma sum_parityEvenFactor_mul_parityOddFactor {R : Type*} [Semiring R]
    (f g : ℕ → R) (N : ℕ) (i j : Fin N) :
    ∑ r : Fin 2, parityEvenFactor f N i r * parityOddFactor g N j r =
      if Odd (i.val + j.val) then f i.val * g j.val else 0 := by
  rw [Fin.sum_univ_two]
  simp only [parityEvenFactor_apply, parityOddFactor_apply, Fin.isValue, ↓reduceIte,
    Fin.one_eq_zero_iff]
  rcases Nat.even_or_odd i.val with hi | hi <;> rcases Nat.even_or_odd j.val with hj | hj
  · have hodd : ¬ Odd (i.val + j.val) := Nat.not_odd_iff_even.mpr (hi.add hj)
    simp [hi, hj, Nat.not_odd_iff_even.mpr hi, Nat.not_odd_iff_even.mpr hj, hodd]
  · have hodd : Odd (i.val + j.val) := hi.add_odd hj
    simp [hi, hj, Nat.not_even_iff_odd.mpr hj, Nat.not_odd_iff_even.mpr hi, hodd]
  · have hodd : Odd (i.val + j.val) := hi.add_even hj
    simp [hi, hj, Nat.not_even_iff_odd.mpr hi, Nat.not_odd_iff_even.mpr hj, hodd]
  · have hodd : ¬ Odd (i.val + j.val) := Nat.not_odd_iff_even.mpr (hi.add_odd hj)
    simp [hi, hj, Nat.not_even_iff_odd.mpr hi, Nat.not_even_iff_odd.mpr hj, hodd]

/-- Explicit rank-`2` lower-triangle outer-product formula (`j < i`) for
`Matrix.paritySkewSemiseparable`. -/
theorem paritySkewSemiseparable_lower_eq_sum {R : Type*} [Ring R] (a b : ℕ → R) (N : ℕ)
    {i j : Fin N} (hji : j < i) :
    paritySkewSemiseparable a b N i j =
      ∑ r : Fin 2, parityEvenFactor a N i r * parityOddFactor b N j r := by
  rw [sum_parityEvenFactor_mul_parityOddFactor, paritySkewSemiseparable_apply]
  by_cases hodd : Odd (i.val + j.val)
  · simp [hodd, show j.val < i.val from hji]
  · simp [hodd]

/-- Explicit rank-`2` upper-triangle outer-product formula (`i < j`) for
`Matrix.paritySkewSemiseparable` over a commutative ring. -/
theorem paritySkewSemiseparable_upper_eq_sum {R : Type*} [CommRing R] (a b : ℕ → R) (N : ℕ)
    {i j : Fin N} (hij : i < j) :
    paritySkewSemiseparable a b N i j =
      ∑ r : Fin 2, parityEvenFactor (fun k ↦ -b k) N i r * parityOddFactor a N j r := by
  rw [sum_parityEvenFactor_mul_parityOddFactor, paritySkewSemiseparable_apply]
  by_cases hodd : Odd (i.val + j.val)
  · simp [hodd, not_lt_of_gt (show i.val < j.val from hij), mul_comm]
  · simp [hodd]

/-- `Matrix.paritySkewSemiseparable a b N` is strictly lower semiseparable of rank `2`. -/
theorem isStrictlyLowerSemiseparable_two_paritySkewSemiseparable {R : Type*} [Ring R]
    (a b : ℕ → R) (N : ℕ) :
    IsStrictlyLowerSemiseparable 2 (paritySkewSemiseparable a b N) :=
  ⟨parityEvenFactor a N, parityOddFactor b N,
    fun _ _ hji ↦ paritySkewSemiseparable_lower_eq_sum a b N hji⟩

/-- `Matrix.paritySkewSemiseparable a b N` is strictly upper semiseparable of rank `2`. -/
theorem isStrictlyUpperSemiseparable_two_paritySkewSemiseparable {R : Type*} [CommRing R]
    (a b : ℕ → R) (N : ℕ) :
    IsStrictlyUpperSemiseparable 2 (paritySkewSemiseparable a b N) :=
  ⟨parityEvenFactor (fun k ↦ -b k) N, parityOddFactor a N,
    fun _ _ hij ↦ paritySkewSemiseparable_upper_eq_sum a b N hij⟩

/-- **Rank-2 off-diagonal semiseparability**: `Matrix.paritySkewSemiseparable a b N` is
two-sided off-diagonal semiseparable of rank `2` for every `N : ℕ`. -/
theorem isOffDiagSemiseparable_two_paritySkewSemiseparable {R : Type*} [CommRing R]
    (a b : ℕ → R) (N : ℕ) :
    IsOffDiagSemiseparable 2 (paritySkewSemiseparable a b N) :=
  ⟨isStrictlyUpperSemiseparable_two_paritySkewSemiseparable a b N,
    isStrictlyLowerSemiseparable_two_paritySkewSemiseparable a b N⟩

end ParityFactors

section ParitySharpness

variable {K : Type*} [CommRing K] [IsDomain K] {a b : ℕ → K} {N : ℕ}

/-- **Exact rank-2 sharpness (lower triangle)**: over an integral domain `K`, whenever `4 ≤ N` and
`a 2, a 3, b 0, b 1 ≠ 0`, `paritySkewSemiseparable a b N` is not strictly lower semiseparable of
any rank `s < 2`. -/
theorem not_isStrictlyLowerSemiseparable_paritySkewSemiseparable (hN : 4 ≤ N) (ha2 : a 2 ≠ 0)
    (ha3 : a 3 ≠ 0) (hb0 : b 0 ≠ 0) (hb1 : b 1 ≠ 0) :
    ∀ s < 2, ¬ IsStrictlyLowerSemiseparable s (paritySkewSemiseparable a b N) := by
  let r : Fin 2 → Fin N := fun i ↦ if i = 0 then ⟨2, by omega⟩ else ⟨3, by omega⟩
  let c : Fin 2 → Fin N := fun j ↦ if j = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hcr : ∀ i j : Fin 2, c j < r i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [c, r, Fin.lt_def]
  have hdet : ((paritySkewSemiseparable a b N).submatrix r c).det ≠ 0 := by
    rw [det_fin_two]
    have h00 : paritySkewSemiseparable a b N (r 0) (c 0) = 0 :=
      paritySkewSemiseparable_apply_even a b N (⟨1, rfl⟩ : Even ((2 : ℕ) + 0))
    have h11 : paritySkewSemiseparable a b N (r 1) (c 1) = 0 :=
      paritySkewSemiseparable_apply_even a b N (⟨2, rfl⟩ : Even ((3 : ℕ) + 1))
    have h01 : paritySkewSemiseparable a b N (r 0) (c 1) = a 2 * b 1 :=
      paritySkewSemiseparable_apply_lower a b N (⟨1, rfl⟩ : Odd ((2 : ℕ) + 1))
        (by simp [c, r, Fin.lt_def])
    have h10 : paritySkewSemiseparable a b N (r 1) (c 0) = a 3 * b 0 :=
      paritySkewSemiseparable_apply_lower a b N (⟨1, rfl⟩ : Odd ((3 : ℕ) + 0))
        (by simp [c, r, Fin.lt_def])
    simp only [submatrix_apply, h00, h11, h01, h10, mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha2 hb1) (mul_ne_zero ha3 hb0))
  exact not_isStrictlyLowerSemiseparable_of_det_submatrix_ne_zero r c hcr hdet

/-- **Exact rank-2 sharpness (upper triangle)**: over an integral domain `K`, whenever `4 ≤ N` and
`a 2, a 3, b 0, b 1 ≠ 0`, `paritySkewSemiseparable a b N` is not strictly upper semiseparable of
any rank `s < 2`. -/
theorem not_isStrictlyUpperSemiseparable_paritySkewSemiseparable (hN : 4 ≤ N) (ha2 : a 2 ≠ 0)
    (ha3 : a 3 ≠ 0) (hb0 : b 0 ≠ 0) (hb1 : b 1 ≠ 0) :
    ∀ s < 2, ¬ IsStrictlyUpperSemiseparable s (paritySkewSemiseparable a b N) := by
  intro s hs hupp
  have hlow : IsStrictlyLowerSemiseparable s (paritySkewSemiseparable a b N) := by
    have ht : IsStrictlyLowerSemiseparable s (paritySkewSemiseparable a b N)ᵀ := hupp.transpose
    rw [transpose_paritySkewSemiseparable] at ht
    simpa only [neg_neg] using ht.neg
  exact not_isStrictlyLowerSemiseparable_paritySkewSemiseparable hN ha2 ha3 hb0 hb1 s hs hlow

/-- Under `4 ≤ N` and `a 2, a 3, b 0, b 1 ≠ 0`, `paritySkewSemiseparable a b N` is not strictly
lower semiseparable of rank `1`. -/
theorem not_isStrictlyLowerSemiseparable_one_paritySkewSemiseparable (hN : 4 ≤ N) (ha2 : a 2 ≠ 0)
    (ha3 : a 3 ≠ 0) (hb0 : b 0 ≠ 0) (hb1 : b 1 ≠ 0) :
    ¬ IsStrictlyLowerSemiseparable 1 (paritySkewSemiseparable a b N) :=
  not_isStrictlyLowerSemiseparable_paritySkewSemiseparable hN ha2 ha3 hb0 hb1 1 (by decide)

/-- Under `4 ≤ N` and `a 2, a 3, b 0, b 1 ≠ 0`, `paritySkewSemiseparable a b N` is not strictly
upper semiseparable of rank `1`. -/
theorem not_isStrictlyUpperSemiseparable_one_paritySkewSemiseparable (hN : 4 ≤ N) (ha2 : a 2 ≠ 0)
    (ha3 : a 3 ≠ 0) (hb0 : b 0 ≠ 0) (hb1 : b 1 ≠ 0) :
    ¬ IsStrictlyUpperSemiseparable 1 (paritySkewSemiseparable a b N) :=
  not_isStrictlyUpperSemiseparable_paritySkewSemiseparable hN ha2 ha3 hb0 hb1 1 (by decide)

/-- Under `4 ≤ N` and `a 2, a 3, b 0, b 1 ≠ 0`, `paritySkewSemiseparable a b N` is not off-diagonal
semiseparable of rank `1`. -/
theorem not_isOffDiagSemiseparable_one_paritySkewSemiseparable (hN : 4 ≤ N) (ha2 : a 2 ≠ 0)
    (ha3 : a 3 ≠ 0) (hb0 : b 0 ≠ 0) (hb1 : b 1 ≠ 0) :
    ¬ IsOffDiagSemiseparable 1 (paritySkewSemiseparable a b N) := fun h ↦
  not_isStrictlyLowerSemiseparable_one_paritySkewSemiseparable hN ha2 ha3 hb0 hb1 h.2

end ParitySharpness

end ParitySkewSemiseparable

/-! ### 4. Linear-time $\mathcal{O}(N)$ prefix/suffix recurrences for `mulVec` -/

section FastMulVec

section SemiringRecurrence

variable {N s : ℕ} {R : Type*} [Semiring R]

/-- Forward lower prefix accumulator `p i r` computed recursively from `0` up to `i - 1`:
`p 0 r = 0` and `p (k + 1) r = p k r + v k r * x k`. -/
def lowerSemiseparablePrefix (v : Fin N → Fin s → R) (x : Fin N → R) (i : Fin N) (r : Fin s) :
    R :=
  Nat.rec (motive := fun _ ↦ R) 0
    (fun k acc ↦ if hk : k < N then acc + v ⟨k, hk⟩ r * x ⟨k, hk⟩ else 0) i.val

/-- Base case of `Matrix.lowerSemiseparablePrefix` at index `⟨0, h0⟩`. -/
theorem lowerSemiseparablePrefix_zero (v : Fin N → Fin s → R) (x : Fin N → R) (h0 : 0 < N)
    (r : Fin s) : lowerSemiseparablePrefix v x ⟨0, h0⟩ r = 0 := by
  rfl

/-- Base case of `Matrix.lowerSemiseparablePrefix` at `0 : Fin N`. -/
@[simp]
theorem lowerSemiseparablePrefix_apply_zero [NeZero N] (v : Fin N → Fin s → R) (x : Fin N → R)
    (r : Fin s) : lowerSemiseparablePrefix v x 0 r = 0 := by
  rfl

/-- Explicit single-step forward recurrence `p (k + 1) r = p k r + v k r * x k`. -/
theorem lowerSemiseparablePrefix_succ (v : Fin N → Fin s → R) (x : Fin N → R) (k : Fin N)
    (hk : k.val + 1 < N) (r : Fin s) :
    lowerSemiseparablePrefix v x ⟨k.val + 1, hk⟩ r =
      lowerSemiseparablePrefix v x k r + v k r * x k := by
  change (if h : k.val < N then lowerSemiseparablePrefix v x ⟨k.val, h⟩ r +
      v ⟨k.val, h⟩ r * x ⟨k.val, h⟩ else 0) = _
  exact dite_eq_left k.isLt

/-- Partial-sum characterization of `Matrix.lowerSemiseparablePrefix`:
`lowerSemiseparablePrefix v x i r = ∑ j : Fin N with j < i, v j r * x j`. -/
theorem lowerSemiseparablePrefix_eq_sum (v : Fin N → Fin s → R) (x : Fin N → R) (i : Fin N)
    (r : Fin s) :
    lowerSemiseparablePrefix v x i r = ∑ j : Fin N with j < i, v j r * x j := by
  let f : ℕ → R := Nat.rec (motive := fun _ ↦ R) 0
    (fun k acc ↦ if hk : k < N then acc + v ⟨k, hk⟩ r * x ⟨k, hk⟩ else 0)
  have haux : ∀ k : ℕ, k < N →
      f k = ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), v j r * x j := by
    intro k hk
    induction k with
    | zero =>
      have h0 : Finset.univ.filter (fun j : Fin N ↦ j.val < 0) = ∅ := by ext j; simp
      rw [h0, Finset.sum_empty]; rfl
    | succ k ih =>
      have hk' : k < N := Nat.lt_of_succ_lt hk
      have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.val < k + 1) =
          insert ⟨k, hk'⟩ (Finset.univ.filter (fun j : Fin N ↦ j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨k, hk'⟩ : Fin N) ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < k) := by simp
      have hfstep : f (k + 1) = f k + v ⟨k, hk'⟩ r * x ⟨k, hk'⟩ := dite_eq_left hk'
      rw [hfstep, ih hk', hfilt, Finset.sum_insert hnot, add_comm]
  change f i.val = _; rw [haux i.val i.isLt]; simp only [Fin.lt_def]

/-- Backward upper suffix accumulator `q i r` computed recursively down from `N - 1`:
`q (N - 1) r = 0` and `q k r = q (k + 1) r + v (k + 1) r * x (k + 1)`. -/
def upperSemiseparableSuffix (v : Fin N → Fin s → R) (x : Fin N → R) (i : Fin N) (r : Fin s) :
    R :=
  Nat.rec (motive := fun _ ↦ ℕ → R) (fun _ ↦ 0)
    (fun _ rec k ↦ if hk : k + 1 < N then rec (k + 1) + v ⟨k + 1, hk⟩ r * x ⟨k + 1, hk⟩ else 0)
    (N - 1 - i.val) i.val

/-- Base case of `Matrix.upperSemiseparableSuffix` at index `N - 1`. -/
theorem upperSemiseparableSuffix_last (v : Fin N → Fin s → R) (x : Fin N → R) (hN : 0 < N)
    (r : Fin s) :
    upperSemiseparableSuffix v x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ r = 0 := by
  simp [upperSemiseparableSuffix]

/-- Base case of `Matrix.upperSemiseparableSuffix` at `Fin.last N`. -/
@[simp]
theorem upperSemiseparableSuffix_fin_last (v : Fin (N + 1) → Fin s → R) (x : Fin (N + 1) → R)
    (r : Fin s) : upperSemiseparableSuffix v x (Fin.last N) r = 0 := by
  simp [upperSemiseparableSuffix]

/-- Explicit single-step backward recurrence
`q k r = q (k + 1) r + v (k + 1) r * x (k + 1)`. -/
theorem upperSemiseparableSuffix_step (v : Fin N → Fin s → R) (x : Fin N → R) (k : Fin N)
    (hk : k.val + 1 < N) (r : Fin s) :
    upperSemiseparableSuffix v x k r =
      upperSemiseparableSuffix v x ⟨k.val + 1, hk⟩ r + v ⟨k.val + 1, hk⟩ r * x ⟨k.val + 1, hk⟩ := by
  let g : ℕ → ℕ → R := Nat.rec (motive := fun _ ↦ ℕ → R) (fun _ ↦ 0)
    (fun _ rec j ↦ if hj : j + 1 < N then rec (j + 1) + v ⟨j + 1, hj⟩ r * x ⟨j + 1, hj⟩ else 0)
  have hd : N - 1 - k.val = (N - 1 - (k.val + 1)) + 1 := by omega
  change g (N - 1 - k.val) k.val =
    g (N - 1 - (k.val + 1)) (k.val + 1) + v ⟨k.val + 1, hk⟩ r * x ⟨k.val + 1, hk⟩
  rw [hd]; exact dite_eq_left hk

/-- Partial-sum characterization of `Matrix.upperSemiseparableSuffix`:
`upperSemiseparableSuffix v x i r = ∑ j : Fin N with i < j, v j r * x j`. -/
theorem upperSemiseparableSuffix_eq_sum (v : Fin N → Fin s → R) (x : Fin N → R) (i : Fin N)
    (r : Fin s) :
    upperSemiseparableSuffix v x i r = ∑ j : Fin N with i < j, v j r * x j := by
  let g : ℕ → ℕ → R := Nat.rec (motive := fun _ ↦ ℕ → R) (fun _ ↦ 0)
    (fun _ rec j ↦ if hj : j + 1 < N then rec (j + 1) + v ⟨j + 1, hj⟩ r * x ⟨j + 1, hj⟩ else 0)
  have haux : ∀ d k : ℕ, k + d < N →
      g d k = ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k < j.val ∧
        j.val ≤ k + d), v j r * x j := by
    intro d
    induction d with
    | zero =>
      intro k _
      have h0 : Finset.univ.filter (fun j : Fin N ↦ k < j.val ∧ j.val ≤ k + 0) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [h0, Finset.sum_empty]; rfl
    | succ d ih =>
      intro k hkd
      have hk1 : k + 1 < N := by omega
      have hstep : g (d + 1) k = g d (k + 1) + v ⟨k + 1, hk1⟩ r * x ⟨k + 1, hk1⟩ :=
        dite_eq_left hk1
      have hfilt : Finset.univ.filter (fun j : Fin N ↦ k < j.val ∧ j.val ≤ k + (d + 1)) =
          insert ⟨k + 1, hk1⟩
            (Finset.univ.filter (fun j : Fin N ↦ k + 1 < j.val ∧ j.val ≤ k + 1 + d)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨k + 1, hk1⟩ : Fin N) ∉
          Finset.univ.filter (fun j : Fin N ↦ k + 1 < j.val ∧ j.val ≤ k + 1 + d) := by simp
      rw [hstep, ih (k + 1) (by omega), hfilt, Finset.sum_insert hnot, add_comm]
  have hfilt' : Finset.univ.filter (fun j : Fin N ↦ i.val < j.val ∧
    j.val ≤ i.val + (N - 1 - i.val)) =
      Finset.univ.filter (fun j : Fin N ↦ i < j) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    have hj : j.val < N := j.isLt; have hi : i.val < N := i.isLt; omega
  have hiN : i.val + (N - 1 - i.val) < N := by have hi : i.val < N := i.isLt; omega
  change g (N - 1 - i.val) i.val = _; rw [haux (N - 1 - i.val) i.val hiN, hfilt']

/-- Fast $\mathcal{O}(N)$ matrix-vector product operator for off-diagonal rank-`s` semiseparable
matrices with diagonal `d`, lower generators `(uL, vL)`, and upper generators `(uU, vU)`. -/
def semiseparableFastMulVec (d : Fin N → R) (uL vL uU vU : Fin N → Fin s → R)
    (x : Fin N → R) (i : Fin N) : R :=
  d i * x i + (∑ r : Fin s, uL i r * lowerSemiseparablePrefix vL x i r) +
    ∑ r : Fin s, uU i r * upperSemiseparableSuffix vU x i r

/-- Definitional expansion of `Matrix.semiseparableFastMulVec`. -/
theorem semiseparableFastMulVec_def (d : Fin N → R) (uL vL uU vU : Fin N → Fin s → R)
    (x : Fin N → R) :
    semiseparableFastMulVec d uL vL uU vU x = fun i ↦
      d i * x i + (∑ r : Fin s, uL i r * lowerSemiseparablePrefix vL x i r) +
        ∑ r : Fin s, uU i r * upperSemiseparableSuffix vU x i r := by
  rfl

/-- Entrywise evaluation of `Matrix.semiseparableFastMulVec`. -/
@[simp, grind =]
theorem semiseparableFastMulVec_apply (d : Fin N → R) (uL vL uU vU : Fin N → Fin s → R)
    (x : Fin N → R) (i : Fin N) :
    semiseparableFastMulVec d uL vL uU vU x i =
      d i * x i + (∑ r : Fin s, uL i r * lowerSemiseparablePrefix vL x i r) +
        ∑ r : Fin s, uU i r * upperSemiseparableSuffix vU x i r := by
  rfl

private lemma sum_outer_mul_filter (p : Fin N → Prop) [DecidablePred p]
    (u v : Fin N → Fin s → R) (f x : Fin N → R) (i : Fin N)
    (h : ∀ j, p j → f j = ∑ r : Fin s, u i r * v j r) :
    ∑ r : Fin s, u i r * ∑ j ∈ Finset.univ.filter p, v j r * x j =
      ∑ j ∈ Finset.univ.filter p, f j * x j := by
  calc ∑ r : Fin s, u i r * ∑ j ∈ Finset.univ.filter p, v j r * x j
      = ∑ r : Fin s, ∑ j ∈ Finset.univ.filter p, u i r * (v j r * x j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j ∈ Finset.univ.filter p, ∑ r : Fin s, u i r * (v j r * x j) := Finset.sum_comm
    _ = ∑ j ∈ Finset.univ.filter p, f j * x j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [h j (Finset.mem_filter.mp hj).2, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- **Correctness of the $\mathcal{O}(N)$ semiseparable matrix-vector sweep**: whenever `A` has
diagonal `d`, lower generators `(uL, vL)`, and upper generators `(uU, vU)`,
`semiseparableFastMulVec d uL vL uU vU x = A *ᵥ x`. -/
theorem semiseparableFastMulVec_eq_mulVec (A : Matrix (Fin N) (Fin N) R) (d : Fin N → R)
    (uL vL uU vU : Fin N → Fin s → R) (x : Fin N → R)
    (hdiag : ∀ i : Fin N, A i i = d i)
    (hlow : ∀ ⦃i j : Fin N⦄, j < i → A i j = ∑ r : Fin s, uL i r * vL j r)
    (hupp : ∀ ⦃i j : Fin N⦄, i < j → A i j = ∑ r : Fin s, uU i r * vU j r) :
    semiseparableFastMulVec d uL vL uU vU x = A *ᵥ x := by
  ext i
  rw [semiseparableFastMulVec_apply, mulVec, dotProduct]
  have hlow_sum : ∑ r : Fin s, uL i r * lowerSemiseparablePrefix vL x i r =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), A i j * x j := by
    simp_rw [lowerSemiseparablePrefix_eq_sum]
    exact sum_outer_mul_filter (· < i) uL vL (A i) x i fun _ hj ↦ hlow hj
  have hupp_sum : ∑ r : Fin s, uU i r * upperSemiseparableSuffix vU x i r =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), A i j * x j := by
    simp_rw [upperSemiseparableSuffix_eq_sum]
    exact sum_outer_mul_filter (i < ·) uU vU (A i) x i fun _ hj ↦ hupp hj
  have hsplit : ∑ j : Fin N, A i j * x j =
      A i i * x i + (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), A i j * x j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), A i j * x j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j ≤ i)]
    have hle : Finset.univ.filter (fun j : Fin N ↦ j ≤ i) =
        insert i (Finset.univ.filter (fun j : Fin N ↦ j < i)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hnot : i ∉ Finset.univ.filter (fun j : Fin N ↦ j < i) := by simp
    have hgt : Finset.univ.filter (fun j : Fin N ↦ ¬ j ≤ i) =
        Finset.univ.filter (fun j : Fin N ↦ i < j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hle, Finset.sum_insert hnot, hgt]
  rw [hlow_sum, hupp_sum, hsplit, hdiag i]

end SemiringRecurrence

/-- **Fast $\mathcal{O}(N)$ parity-skew matrix-vector specialization**:
`paritySkewSemiseparable a b N *ᵥ x` equals the rank-`2` `semiseparableFastMulVec` sweep with
diagonal `0` and parity-split generators. -/
theorem paritySkewSemiseparable_mulVec_eq_semiseparableFastMulVec {R : Type*} [CommRing R]
    (a b : ℕ → R) (N : ℕ) (x : Fin N → R) :
    paritySkewSemiseparable a b N *ᵥ x =
      semiseparableFastMulVec 0 (parityEvenFactor a N) (parityOddFactor b N)
        (parityEvenFactor (fun k ↦ -b k) N) (parityOddFactor a N) x :=
  (semiseparableFastMulVec_eq_mulVec (paritySkewSemiseparable a b N) 0
    (parityEvenFactor a N) (parityOddFactor b N) (parityEvenFactor (fun k ↦ -b k) N)
    (parityOddFactor a N) x
    (paritySkewSemiseparable_apply_diag a b N)
    (fun _ _ hji ↦ paritySkewSemiseparable_lower_eq_sum a b N hji)
    (fun _ _ hij ↦ paritySkewSemiseparable_upper_eq_sum a b N hij)).symm

end FastMulVec

/-! ### 5. Non-vacuity and sharpness witnesses over `ℝ` -/

section Witnesses

/-- **Concrete `Fin 4` parity-skew witness**: `paritySkewSemiseparable (fun _ ↦ 1) (fun _ ↦ 1) 4`
over `ℝ` is skew-symmetric, off-diagonal semiseparable of rank `2`, and NOT off-diagonal
semiseparable of rank `1`. -/
theorem paritySkewSemiseparable_ones_fin_four :
    let A : Matrix (Fin 4) (Fin 4) ℝ := paritySkewSemiseparable (fun _ ↦ 1) (fun _ ↦ 1) 4
    Aᵀ = -A ∧ IsOffDiagSemiseparable 2 A ∧ ¬ IsOffDiagSemiseparable 1 A :=
  ⟨transpose_paritySkewSemiseparable _ _ 4,
    isOffDiagSemiseparable_two_paritySkewSemiseparable _ _ 4,
    not_isOffDiagSemiseparable_one_paritySkewSemiseparable (le_refl 4)
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero⟩

/-- **Existential rank-2 sharpness witness on `Fin 4` over `ℝ`**: there exists a real `4 × 4`
matrix that is off-diagonal semiseparable of rank `2` but not of rank `1`. -/
theorem exists_isOffDiagSemiseparable_two_and_not_one_fin_four :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      IsOffDiagSemiseparable 2 A ∧ ¬ IsOffDiagSemiseparable 1 A :=
  ⟨paritySkewSemiseparable (fun _ ↦ 1) (fun _ ↦ 1) 4,
    paritySkewSemiseparable_ones_fin_four.2.1,
    paritySkewSemiseparable_ones_fin_four.2.2⟩

/-- **Symmetric rank-1 separation witness on `Fin 3` over `ℝ`**: `symmSemiseparableMatrix` with
all-ones generators is symmetric, off-diagonal semiseparable of rank `1`, and not off-diagonal
semiseparable of rank `0`. -/
theorem exists_symm_isOffDiagSemiseparable_one_and_not_zero_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsSymm ∧ IsOffDiagSemiseparable 1 A ∧ ¬ IsOffDiagSemiseparable 0 A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := symmSemiseparableMatrix (fun _ ↦ 1) (fun _ ↦ 1)
  refine ⟨A, isSymm_symmSemiseparableMatrix _ _,
    isOffDiagSemiseparable_one_symmSemiseparableMatrix _ _, fun h0 ↦ ?_⟩
  have h01 := (isOffDiagSemiseparable_zero_iff_ne A).mp h0 (by decide : (0 : Fin 3) ≠ 1)
  simp [A, symmSemiseparableMatrix_apply] at h01

/-- **Directional asymmetry witness on `Fin 3` over `ℝ`**: a nonzero strictly lower rank-1
matrix is strictly upper semiseparable of rank `0` and strictly lower semiseparable of rank `1`,
but not strictly lower semiseparable of rank `0`. -/
theorem exists_strictlyLower_not_strictlyUpper_zero_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      IsStrictlyUpperSemiseparable 0 A ∧ IsStrictlyLowerSemiseparable 1 A ∧
        ¬ IsStrictlyLowerSemiseparable 0 A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if j < i then 1 else 0
  refine ⟨A, (isStrictlyUpperSemiseparable_zero_iff A).mpr fun i j hij ↦ by
      simp [A, not_lt_of_gt hij],
    ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun i j hji ↦ by simp [A, hji]⟩, fun h0 ↦ ?_⟩
  have h10 := (isStrictlyLowerSemiseparable_zero_iff A).mp h0 (by decide : (0 : Fin 3) < 1)
  simp [A] at h10

/-- **Fast `mulVec` specialization witness on `Fin 4` over `ℝ`**: the $\mathcal{O}(N)$ parity-skew
sweep matches `paritySkewSemiseparable (fun k ↦ (k : ℝ) + 1) (fun _ ↦ 1) 4 *ᵥ x` on every
`x : Fin 4 → ℝ`. -/
private theorem exists_paritySkewSemiseparable_fastMulVec_witness :
    ∃ (a b : ℕ → ℝ),
      (∀ x : Fin 4 → ℝ, paritySkewSemiseparable a b 4 *ᵥ x =
        semiseparableFastMulVec 0 (parityEvenFactor a 4) (parityOddFactor b 4)
          (parityEvenFactor (fun k ↦ -b k) 4) (parityOddFactor a 4) x) ∧
      ¬ IsOffDiagSemiseparable 1 (paritySkewSemiseparable a b 4) := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let b : ℕ → ℝ := fun _ ↦ 1
  refine ⟨a, b, fun x ↦ paritySkewSemiseparable_mulVec_eq_semiseparableFastMulVec a b 4 x, ?_⟩
  exact not_isOffDiagSemiseparable_one_paritySkewSemiseparable (le_refl 4)
    (by norm_num [a]) (by norm_num [a]) one_ne_zero one_ne_zero

end Witnesses

end Matrix
