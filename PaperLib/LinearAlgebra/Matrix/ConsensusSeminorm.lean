module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan

import Mathlib.Topology.Instances.Matrix

/-!
# Equal-Row-Sum Matrix Subalgebras and Consensus Seminorms

Rank-one constant-column matrices, the closed real subalgebra of square matrices with equal row
sums, consensus seminorms and submultiplicative consensus seminorms, and the vector and matrix
`ℓ^∞` (Dobrushin span) consensus seminorms together with their operator-seminorm and scrambling
characterizations.

## Main declarations

* `Matrix.constColMatrix`: rank-one constant-column matrix `Matrix.of fun _ j ↦ c j`.
* `Matrix.equalRowSumSubalgebra`: subalgebra of square real matrices whose rows have equal sum,
  together with `Matrix.constColSubalgebraElem`, `Matrix.rowStochastic.toEqualRowSum`,
  `Matrix.doublyStochastic.toEqualRowSum`, and `Matrix.isClosed_equalRowSumSubalgebra`.
* `Matrix.IsConsensusSeminorm`, `Matrix.IsSubmultiplicativeSeminorm`, `Matrix.seminormApply`:
  typeclass of consensus seminorms (seminorms on `Matrix.equalRowSumSubalgebra ι` vanishing
  precisely on constant-column matrices), submultiplicativity, shift invariance, and power and
  list-product estimates.
* `Matrix.vecConsensusInfSeminorm`, `Matrix.consensusInfSeminorm`: vector and matrix `ℓ^∞`
  consensus seminorms, best constant approximation, coincidence with `Matrix.dobrushinCoeff` and
  scrambling on row-stochastic matrices, operator-seminorm characterization on unit balls and
  unit spheres, and submultiplicativity.

## References

* Ron Ofir, A. Stephen Morse, *On Determining the Convergence Rate of an Infinite Product of
  Stochastic Matrices*, arXiv:2607.03623 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Rank-One Constant-Column Matrices -/

section ConstColMatrix

/-- Rank-one constant-column matrix whose `(i, j)` entry equals `c j`. -/
def constColMatrix {ι : Type*} (c : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun _ j ↦ c j

/-- Definitional equation for `Matrix.constColMatrix`. -/
theorem constColMatrix_def {ι : Type*} (c : ι → ℝ) :
    constColMatrix c = Matrix.of fun _ j ↦ c j := by rfl

/-- Entrywise evaluation of `Matrix.constColMatrix`. -/
@[simp, grind =]
theorem constColMatrix_apply {ι : Type*} (c : ι → ℝ) (i j : ι) :
    constColMatrix c i j = c j := by rfl

/-- `Matrix.constColMatrix c` equals the outer product `vecMulVec 1 c`. -/
theorem constColMatrix_eq_vecMulVec {ι : Type*} (c : ι → ℝ) :
    constColMatrix c = vecMulVec 1 c := by
  ext i j; simp [vecMulVec_apply]

/-- The constant-column matrix of `0` is `0`. -/
@[simp]
theorem constColMatrix_zero {ι : Type*} :
    constColMatrix (0 : ι → ℝ) = 0 := by ext i j; simp

/-- Additivity of `Matrix.constColMatrix`. -/
theorem constColMatrix_add {ι : Type*} (c₁ c₂ : ι → ℝ) :
    constColMatrix (c₁ + c₂) = constColMatrix c₁ + constColMatrix c₂ := by ext i j; simp

/-- Subtraction compatibility of `Matrix.constColMatrix`. -/
theorem constColMatrix_sub {ι : Type*} (c₁ c₂ : ι → ℝ) :
    constColMatrix (c₁ - c₂) = constColMatrix c₁ - constColMatrix c₂ := by ext i j; simp

/-- Negation compatibility of `Matrix.constColMatrix`. -/
theorem constColMatrix_neg {ι : Type*} (c : ι → ℝ) :
    constColMatrix (-c) = -constColMatrix c := by ext i j; simp

/-- Scalar multiplication compatibility of `Matrix.constColMatrix`. -/
theorem constColMatrix_smul {ι : Type*} (r : ℝ) (c : ι → ℝ) :
    constColMatrix (r • c) = r • constColMatrix c := by ext i j; simp

/-- Right multiplication of `Matrix.constColMatrix c` by `M` yields `constColMatrix (c ᵥ* M)`. -/
theorem constColMatrix_mul {ι : Type*} [Fintype ι] (c : ι → ℝ) (M : Matrix ι ι ℝ) :
    constColMatrix c * M = constColMatrix (c ᵥ* M) := by
  ext i j; simp [Matrix.mul_apply, vecMul, dotProduct]

/-- Left multiplication of `Matrix.constColMatrix c` by a matrix with constant row sum `r`
scales `c` by `r`. -/
theorem mul_constColMatrix_of_rowSum {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {r : ℝ}
    (hM : ∀ i, ∑ k, M i k = r) (c : ι → ℝ) :
    M * constColMatrix c = constColMatrix (r • c) := by
  ext i j; simp [Matrix.mul_apply, ← Finset.sum_mul, hM i]

/-- Action of `Matrix.constColMatrix c` on a vector `x`. -/
theorem mulVec_constColMatrix {ι : Type*} [Fintype ι] (c x : ι → ℝ) :
    constColMatrix c *ᵥ x = (c ⬝ᵥ x) • (1 : ι → ℝ) := by ext i; simp [mulVec, dotProduct]

/-- On a nonempty index type, `Matrix.constColMatrix` is injective. -/
theorem constColMatrix_injective {ι : Type*} [Nonempty ι] :
    Function.Injective (constColMatrix (ι := ι)) := by
  intro c₁ c₂ h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  ext j
  simpa using congrFun (congrFun h i₀) j

/-- `Matrix.constColMatrix` is continuous. -/
theorem continuous_constColMatrix {ι : Type*} :
    Continuous (constColMatrix (ι := ι)) :=
  continuous_matrix fun _ j ↦ continuous_apply j

end ConstColMatrix

/-! ### 2. Equal-Row-Sum Subalgebra -/

section EqualRowSumSubalgebra

/-- The subalgebra of square real matrices whose rows all have the same sum. -/
def equalRowSumSubalgebra (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subalgebra ℝ (Matrix ι ι ℝ) where
  carrier := {M : Matrix ι ι ℝ | ∀ i j : ι, ∑ k, M i k = ∑ k, M j k}
  mul_mem' {A B} hA hB i j := by
    cases isEmpty_or_nonempty ι with
    | inl _ => exact isEmptyElim i
    | inr hne =>
      obtain ⟨l₀⟩ := hne
      simp only [Matrix.mul_apply]
      have h1 : ∀ m : ι, (∑ k, ∑ x, A m x * B x k) = (∑ x, A m x) * (∑ k, B l₀ k) := fun m ↦ by
        rw [Finset.sum_comm]
        calc ∑ x, ∑ k, A m x * B x k
            = ∑ x, A m x * (∑ k, B x k) :=
              Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
          _ = ∑ x, A m x * (∑ k, B l₀ k) :=
              Finset.sum_congr rfl fun x _ ↦ by rw [hB x l₀]
          _ = (∑ x, A m x) * (∑ k, B l₀ k) := (Finset.sum_mul ..).symm
      rw [h1 i, h1 j, hA i j]
  one_mem' i j := by simp [Matrix.one_apply]
  add_mem' {A B} hA hB i j := by simp [Matrix.add_apply, Finset.sum_add_distrib, hA i j, hB i j]
  zero_mem' i j := by simp
  algebraMap_mem' r i j := by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

/-- Membership in `Matrix.equalRowSumSubalgebra ι`. -/
@[simp, grind =]
theorem mem_equalRowSumSubalgebra_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} :
    M ∈ equalRowSumSubalgebra ι ↔ ∀ i j : ι, ∑ k, M i k = ∑ k, M j k := by rfl

/-- On a nonempty index type, a matrix has equal row sums iff there exists a common row sum. -/
theorem mem_equalRowSumSubalgebra_iff_exists_rowSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} :
    M ∈ equalRowSumSubalgebra ι ↔ ∃ r : ℝ, ∀ i : ι, ∑ k, M i k = r := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ i j ↦ by rw [hr i, hr j]⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨∑ k, M i₀ k, fun i ↦ h i i₀⟩

/-- Every constant-column matrix belongs to `Matrix.equalRowSumSubalgebra ι`. -/
theorem constColMatrix_mem_equalRowSumSubalgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) : constColMatrix c ∈ equalRowSumSubalgebra ι := fun i j ↦ by simp

/-- View a constant-column matrix `constColMatrix c` as an element of `equalRowSumSubalgebra ι`. -/
def constColSubalgebraElem {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    equalRowSumSubalgebra ι :=
  ⟨constColMatrix c, constColMatrix_mem_equalRowSumSubalgebra c⟩

/-- Coercion of `Matrix.constColSubalgebraElem c` to `Matrix ι ι ℝ`. -/
@[simp]
theorem coe_constColSubalgebraElem {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    (constColSubalgebraElem c : Matrix ι ι ℝ) = constColMatrix c := by rfl

/-- Every row-stochastic matrix belongs to `Matrix.equalRowSumSubalgebra ι`. -/
theorem mem_equalRowSumSubalgebra_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ rowStochastic ℝ ι) : S ∈ equalRowSumSubalgebra ι :=
  fun i j ↦ by rw [sum_row_of_mem_rowStochastic hS i, sum_row_of_mem_rowStochastic hS j]

/-- Every doubly stochastic matrix belongs to `Matrix.equalRowSumSubalgebra ι`. -/
theorem mem_equalRowSumSubalgebra_of_mem_doublyStochastic {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S ∈ doublyStochastic ℝ ι) :
    S ∈ equalRowSumSubalgebra ι :=
  fun i j ↦ by rw [sum_row_of_mem_doublyStochastic hS i, sum_row_of_mem_doublyStochastic hS j]

/-- Embed a row-stochastic matrix into `Matrix.equalRowSumSubalgebra ι`. -/
def rowStochastic.toEqualRowSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ rowStochastic ℝ ι) : equalRowSumSubalgebra ι :=
  ⟨S, mem_equalRowSumSubalgebra_of_mem_rowStochastic hS⟩

/-- Coercion of `Matrix.rowStochastic.toEqualRowSum hS` to `Matrix ι ι ℝ`. -/
@[simp]
theorem rowStochastic.coe_toEqualRowSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ rowStochastic ℝ ι) :
    (rowStochastic.toEqualRowSum hS : Matrix ι ι ℝ) = S := by rfl

/-- Embed a doubly stochastic matrix into `Matrix.equalRowSumSubalgebra ι`. -/
def doublyStochastic.toEqualRowSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ doublyStochastic ℝ ι) : equalRowSumSubalgebra ι :=
  ⟨S, mem_equalRowSumSubalgebra_of_mem_doublyStochastic hS⟩

/-- Coercion of `Matrix.doublyStochastic.toEqualRowSum hS` to `Matrix ι ι ℝ`. -/
@[simp]
theorem doublyStochastic.coe_toEqualRowSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ doublyStochastic ℝ ι) :
    (doublyStochastic.toEqualRowSum hS : Matrix ι ι ℝ) = S := by rfl

private lemma continuous_rowSum {ι : Type*} [Fintype ι] (i : ι) :
    Continuous (fun M : Matrix ι ι ℝ ↦ ∑ k, M i k) := by
  classical
  refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun a s has ih ↦ ?_
  simp_rw [Finset.sum_insert has]
  exact ((continuous_apply (A := fun _ ↦ ℝ) a).comp
    (continuous_apply (A := fun _ ↦ ι → ℝ) i)).add ih

/-- `Matrix.equalRowSumSubalgebra ι` is a closed subset of `Matrix ι ι ℝ`. -/
theorem isClosed_equalRowSumSubalgebra (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsClosed (equalRowSumSubalgebra ι : Set (Matrix ι ι ℝ)) := by
  have hset : (equalRowSumSubalgebra ι : Set (Matrix ι ι ℝ)) =
      ⋂ i : ι, ⋂ j : ι, {M : Matrix ι ι ℝ | ∑ k, M i k = ∑ k, M j k} := by
    ext M; simp [mem_equalRowSumSubalgebra_iff]
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (continuous_rowSum i) (continuous_rowSum j)

end EqualRowSumSubalgebra

/-! ### 3. Consensus Seminorms and Submultiplicativity -/

section ConsensusSeminorm

/-- A seminorm on `Matrix.equalRowSumSubalgebra ι` is a consensus seminorm if its kernel
consists precisely of the rank-one constant-column matrices. -/
class IsConsensusSeminorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (equalRowSumSubalgebra ι)) : Prop where
  /-- The kernel of a consensus seminorm consists precisely of constant-column matrices. -/
  eq_zero_iff : ∀ M : equalRowSumSubalgebra ι,
    p M = 0 ↔ ∃ c : ι → ℝ, (M : Matrix ι ι ℝ) = constColMatrix c

/-- A seminorm `p` on `Matrix.equalRowSumSubalgebra ι` is submultiplicative if
`p (M₁ * M₂) ≤ p M₁ * p M₂` for all `M₁, M₂`. -/
def IsSubmultiplicativeSeminorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (equalRowSumSubalgebra ι)) : Prop :=
  ∀ M₁ M₂ : equalRowSumSubalgebra ι, p (M₁ * M₂) ≤ p M₁ * p M₂

/-- Definitional characterization of `Matrix.IsSubmultiplicativeSeminorm`. -/
theorem isSubmultiplicativeSeminorm_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (equalRowSumSubalgebra ι)) :
    IsSubmultiplicativeSeminorm p ↔
      ∀ M₁ M₂ : equalRowSumSubalgebra ι, p (M₁ * M₂) ≤ p M₁ * p M₂ := by rfl

/-- Equivalence characterization of `Matrix.IsSubmultiplicativeSeminorm`. -/
@[simp, grind =]
theorem isSubmultiplicativeSeminorm_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Seminorm ℝ (equalRowSumSubalgebra ι)} :
    IsSubmultiplicativeSeminorm p ↔
      ∀ M₁ M₂ : equalRowSumSubalgebra ι, p (M₁ * M₂) ≤ p M₁ * p M₂ := by rfl

/-- Totalized extension of a seminorm on `Matrix.equalRowSumSubalgebra ι` to `Matrix ι ι ℝ`,
taking value `0` outside the subalgebra. -/
noncomputable def seminormApply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (equalRowSumSubalgebra ι)) (M : Matrix ι ι ℝ) : ℝ := by
  classical
  exact if h : M ∈ equalRowSumSubalgebra ι then p ⟨M, h⟩ else 0

/-- Evaluation of `Matrix.seminormApply` on an element of `Matrix.equalRowSumSubalgebra ι`. -/
@[simp, grind =]
theorem seminormApply_coe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (equalRowSumSubalgebra ι)) (M : equalRowSumSubalgebra ι) :
    seminormApply p (M : Matrix ι ι ℝ) = p M := by
  dsimp only [seminormApply]
  split_ifs with h
  · rfl
  · exact absurd M.property h

/-- Evaluation of `Matrix.seminormApply` on a matrix in `Matrix.equalRowSumSubalgebra ι`. -/
theorem seminormApply_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (equalRowSumSubalgebra ι)) {M : Matrix ι ι ℝ}
    (hM : M ∈ equalRowSumSubalgebra ι) :
    seminormApply p M = p ⟨M, hM⟩ := by
  dsimp only [seminormApply]
  split_ifs
  rfl

/-- `Matrix.seminormApply` is always nonnegative. -/
theorem seminormApply_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (equalRowSumSubalgebra ι)) (M : Matrix ι ι ℝ) :
    0 ≤ seminormApply p M := by
  dsimp only [seminormApply]
  split_ifs with h
  · exact apply_nonneg p ⟨M, h⟩
  · exact le_rfl

/-- `Matrix.seminormApply` vanishes outside `Matrix.equalRowSumSubalgebra ι`. -/
theorem seminormApply_eq_zero_of_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (equalRowSumSubalgebra ι)) {M : Matrix ι ι ℝ}
    (hM : M ∉ equalRowSumSubalgebra ι) :
    seminormApply p M = 0 := by
  dsimp only [seminormApply]
  split_ifs
  rfl

/-- Submultiplicativity of `Matrix.seminormApply` on elements of `equalRowSumSubalgebra ι`. -/
theorem seminormApply_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Seminorm ℝ (equalRowSumSubalgebra ι)} (hp : IsSubmultiplicativeSeminorm p)
    {M₁ M₂ : Matrix ι ι ℝ} (h₁ : M₁ ∈ equalRowSumSubalgebra ι)
    (h₂ : M₂ ∈ equalRowSumSubalgebra ι) :
    seminormApply p (M₁ * M₂) ≤ seminormApply p M₁ * seminormApply p M₂ := by
  rw [seminormApply_of_mem p h₁, seminormApply_of_mem p h₂,
    seminormApply_of_mem p (mul_mem h₁ h₂)]
  exact hp ⟨M₁, h₁⟩ ⟨M₂, h₂⟩

/-- Every consensus seminorm vanishes on constant-column matrices. -/
theorem IsConsensusSeminorm.map_constColMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Seminorm ℝ (equalRowSumSubalgebra ι)} [IsConsensusSeminorm p] (c : ι → ℝ) :
    p (constColSubalgebraElem c) = 0 :=
  (IsConsensusSeminorm.eq_zero_iff (constColSubalgebraElem c)).mpr ⟨c, rfl⟩

/-- Adding a constant-column matrix leaves any consensus seminorm unchanged. -/
theorem IsConsensusSeminorm.map_add_constColMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Seminorm ℝ (equalRowSumSubalgebra ι)} [IsConsensusSeminorm p]
    (M : equalRowSumSubalgebra ι) (c : ι → ℝ) :
    p (M + constColSubalgebraElem c) = p M := by
  refine le_antisymm ?_ ?_
  · simpa [IsConsensusSeminorm.map_constColMatrix c] using
      map_add_le_add p M (constColSubalgebraElem c)
  · have h := map_add_le_add p (M + constColSubalgebraElem c) (-constColSubalgebraElem c)
    have hneg : p (-constColSubalgebraElem c) = 0 := by
      rw [map_neg_eq_map, IsConsensusSeminorm.map_constColMatrix]
    simpa [add_assoc, hneg] using h

/-- Subtracting a constant-column matrix leaves any consensus seminorm unchanged. -/
theorem IsConsensusSeminorm.map_sub_constColMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Seminorm ℝ (equalRowSumSubalgebra ι)} [IsConsensusSeminorm p]
    (M : equalRowSumSubalgebra ι) (c : ι → ℝ) :
    p (M - constColSubalgebraElem c) = p M := by
  rw [sub_eq_add_neg, show -constColSubalgebraElem c = constColSubalgebraElem (-c) by
    ext i j; simp]
  exact IsConsensusSeminorm.map_add_constColMatrix M (-c)

/-- Two elements of `equalRowSumSubalgebra ι` whose difference is a constant-column matrix have
equal consensus seminorm. -/
theorem IsConsensusSeminorm.map_eq_of_sub_eq_constColMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : Seminorm ℝ (equalRowSumSubalgebra ι)} [IsConsensusSeminorm p]
    {M₁ M₂ : equalRowSumSubalgebra ι} {c : ι → ℝ}
    (h : (M₁ : Matrix ι ι ℝ) - M₂ = constColMatrix c) :
    p M₁ = p M₂ := by
  have h1 : M₁ = M₂ + constColSubalgebraElem c := Subtype.ext (eq_add_of_sub_eq' h)
  rw [h1, IsConsensusSeminorm.map_add_constColMatrix]

/-- Shift invariance of `Matrix.seminormApply` under adding a constant-column matrix. -/
theorem IsConsensusSeminorm.seminormApply_add_constColMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : Seminorm ℝ (equalRowSumSubalgebra ι)} [IsConsensusSeminorm p]
    (M : Matrix ι ι ℝ) (c : ι → ℝ) :
    seminormApply p (M + constColMatrix c) = seminormApply p M := by
  by_cases hM : M ∈ equalRowSumSubalgebra ι
  · have hMc : M + constColMatrix c ∈ equalRowSumSubalgebra ι :=
      add_mem hM (constColMatrix_mem_equalRowSumSubalgebra c)
    rw [seminormApply_of_mem p hM, seminormApply_of_mem p hMc]
    exact IsConsensusSeminorm.map_add_constColMatrix ⟨M, hM⟩ c
  · have hMc : M + constColMatrix c ∉ equalRowSumSubalgebra ι := fun h ↦ hM (by
      simpa using sub_mem h (constColMatrix_mem_equalRowSumSubalgebra c))
    rw [seminormApply_eq_zero_of_not_mem p hM, seminormApply_eq_zero_of_not_mem p hMc]

/-- Shift invariance of `Matrix.seminormApply` under subtracting a constant-column matrix. -/
theorem IsConsensusSeminorm.seminormApply_sub_constColMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : Seminorm ℝ (equalRowSumSubalgebra ι)} [IsConsensusSeminorm p]
    (M : Matrix ι ι ℝ) (c : ι → ℝ) :
    seminormApply p (M - constColMatrix c) = seminormApply p M := by
  rw [sub_eq_add_neg, ← constColMatrix_neg]
  exact IsConsensusSeminorm.seminormApply_add_constColMatrix M (-c)

/-- Positive-power submultiplicativity for a submultiplicative seminorm on
`Matrix.equalRowSumSubalgebra ι`. -/
theorem IsSubmultiplicativeSeminorm.pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Seminorm ℝ (equalRowSumSubalgebra ι)} (hp : IsSubmultiplicativeSeminorm p)
    (M : equalRowSumSubalgebra ι) {k : ℕ} (hk : 1 ≤ k) :
    p (M ^ k) ≤ p M ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (hp (M ^ (m + 1)) M).trans
      (mul_le_mul_of_nonneg_right (ih (Nat.le_add_left 1 m)) (apply_nonneg p M))

/-- Nonempty list-product submultiplicativity for a submultiplicative seminorm on
`Matrix.equalRowSumSubalgebra ι`. -/
theorem IsSubmultiplicativeSeminorm.list_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Seminorm ℝ (equalRowSumSubalgebra ι)} (hp : IsSubmultiplicativeSeminorm p)
    (l : List (equalRowSumSubalgebra ι)) (hl : l ≠ []) :
    p l.prod ≤ (l.map p).prod := by
  induction l with
  | nil => exact absurd rfl hl
  | cons M t ih =>
    cases t with
    | nil => simp
    | cons M₂ t₂ =>
      rw [List.prod_cons, List.map_cons, List.prod_cons]
      exact (hp M (M₂ :: t₂).prod).trans
        (mul_le_mul_of_nonneg_left (ih (List.cons_ne_nil M₂ t₂)) (apply_nonneg p M))

end ConsensusSeminorm

/-! ### 4. Vector and Matrix `ℓ^∞` Consensus Seminorms -/

section ConsensusInf

private lemma sup'_const_mul_of_nonneg {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (f : α → ℝ) :
    s.sup' hs (fun x ↦ r * f x) = r * s.sup' hs f := by
  refine le_antisymm
    (Finset.sup'_le _ _ fun x hx ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hr) ?_
  obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hfx]
  exact Finset.le_sup' (fun x ↦ r * f x) hx

/-- The vector `ℓ^∞` consensus seminorm `(1 / 2) * spanSeminorm x` on `ι → ℝ` (`0` when `ι` is
empty). -/
noncomputable def vecConsensusInfSeminorm (ι : Type*) [Fintype ι] : Seminorm ℝ (ι → ℝ) := by
  classical
  exact Seminorm.of
    (fun x ↦ if h : Nonempty ι then (2 : ℝ)⁻¹ * @spanSeminorm ι _ h x else 0)
    (fun x y ↦ by
      split_ifs with h
      · rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (@spanSeminorm_add_le ι _ h x y) (by norm_num)
      · simp)
    (fun a x ↦ by
      split_ifs with h
      · rw [@spanSeminorm_smul ι _ h a x, Real.norm_eq_abs]
        ring
      · simp)

/-- Definitional equation for `Matrix.vecConsensusInfSeminorm`. -/
theorem vecConsensusInfSeminorm_def {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    vecConsensusInfSeminorm ι x = (2 : ℝ)⁻¹ * spanSeminorm x := by
  classical
  dsimp only [vecConsensusInfSeminorm]
  split_ifs
  rfl

/-- Evaluation of `Matrix.vecConsensusInfSeminorm` on a nonempty finite index type. -/
@[simp, grind =]
theorem vecConsensusInfSeminorm_apply {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    vecConsensusInfSeminorm ι x = (2 : ℝ)⁻¹ * spanSeminorm x :=
  vecConsensusInfSeminorm_def x

/-- The kernel of `Matrix.vecConsensusInfSeminorm ι` consists precisely of constant vectors. -/
theorem vecConsensusInfSeminorm_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    vecConsensusInfSeminorm ι x = 0 ↔ ∃ c : ℝ, x = Function.const ι c := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have h0 : vecConsensusInfSeminorm ι x = 0 := by
      classical
      dsimp only [vecConsensusInfSeminorm]
      split_ifs with h
      · exact absurd h (not_nonempty_iff.mpr ‹IsEmpty ι›)
      · rfl
    simp only [h0, true_iff]
    exact ⟨0, funext fun i ↦ isEmptyElim i⟩
  | inr _ =>
    rw [vecConsensusInfSeminorm_apply, mul_eq_zero, inv_eq_zero,
      or_iff_right (by norm_num), spanSeminorm_eq_zero_iff]

/-- Best constant approximation in `ℓ^∞` distance: `vecConsensusInfSeminorm ι x` is the least
`r` for which `∃ c : ℝ, ∀ i, |x i - c| ≤ r`. -/
theorem isLeast_vecConsensusInfSeminorm {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    IsLeast {r : ℝ | ∃ c : ℝ, ∀ i : ι, |x i - c| ≤ r} (vecConsensusInfSeminorm ι x) := by
  set M := Finset.univ.sup' Finset.univ_nonempty x
  set m := Finset.univ.inf' Finset.univ_nonempty x
  have hv : vecConsensusInfSeminorm ι x = (2 : ℝ)⁻¹ * (M - m) := by
    rw [vecConsensusInfSeminorm_apply, spanSeminorm_def]
  refine ⟨⟨(2 : ℝ)⁻¹ * (M + m), fun i ↦ ?_⟩, ?_⟩
  · have hle : x i ≤ M := Finset.le_sup' x (Finset.mem_univ i)
    have hge : m ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
    rw [hv]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro r ⟨c, hc⟩
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    have h1 : M - c ≤ r := by linarith [(abs_le.mp (hc i₁)).2, hi₁]
    have h2 : c - m ≤ r := by linarith [(abs_le.mp (hc i₂)).1, hi₂]
    rw [hv]
    linarith

/-- Infimum characterization of `Matrix.vecConsensusInfSeminorm`. -/
theorem vecConsensusInfSeminorm_eq_sInf {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    vecConsensusInfSeminorm ι x = sInf {r : ℝ | ∃ c : ℝ, ∀ i : ι, |x i - c| ≤ r} :=
  (isLeast_vecConsensusInfSeminorm x).csInf_eq.symm

/-- The matrix `ℓ^∞` consensus seminorm on `Matrix.equalRowSumSubalgebra ι`, given by half the
maximum `ℓ^1` distance between pairs of rows (`0` when `ι` is empty). -/
noncomputable def consensusInfSeminorm (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Seminorm ℝ (equalRowSumSubalgebra ι) := by
  classical
  exact Seminorm.of
    (fun M ↦ if h : Nonempty ι then
      (2 : ℝ)⁻¹ * (@Finset.univ (ι × ι) _).sup'
        (@Finset.univ_nonempty (ι × ι) _ ⟨(h.some, h.some)⟩)
        (fun pq : ι × ι ↦ ∑ k : ι, |M.val pq.1 k - M.val pq.2 k|)
      else 0)
    (fun M₁ M₂ ↦ by
      split_ifs with h
      · have : Nonempty ι := h
        have : Nonempty (ι × ι) := ⟨(h.some, h.some)⟩
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun pq _ ↦ ?_) (by norm_num)
        have hsum : (∑ k : ι, |(M₁ + M₂).val pq.1 k - (M₁ + M₂).val pq.2 k|) ≤
            (∑ k : ι, |M₁.val pq.1 k - M₁.val pq.2 k|) +
              (∑ k : ι, |M₂.val pq.1 k - M₂.val pq.2 k|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [show (M₁ + M₂).val pq.1 k - (M₁ + M₂).val pq.2 k =
            (M₁.val pq.1 k - M₁.val pq.2 k) + (M₂.val pq.1 k - M₂.val pq.2 k) by simp; ring]
          exact abs_add_le _ _
        have h1 := Finset.le_sup'
          (f := fun pq : ι × ι ↦ ∑ k : ι, |M₁.val pq.1 k - M₁.val pq.2 k|) (Finset.mem_univ pq)
        have h2 := Finset.le_sup'
          (f := fun pq : ι × ι ↦ ∑ k : ι, |M₂.val pq.1 k - M₂.val pq.2 k|) (Finset.mem_univ pq)
        exact hsum.trans (add_le_add h1 h2)
      · simp)
    (fun a M ↦ by
      split_ifs with h
      · have : Nonempty ι := h
        have : Nonempty (ι × ι) := ⟨(h.some, h.some)⟩
        rw [Real.norm_eq_abs]
        have hfn : (fun pq : ι × ι ↦ ∑ k : ι, |(a • M).val pq.1 k - (a • M).val pq.2 k|) =
            fun pq : ι × ι ↦ |a| * ∑ k : ι, |M.val pq.1 k - M.val pq.2 k| := by
          ext pq
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show (a • M).val pq.1 k - (a • M).val pq.2 k = a * (M.val pq.1 k - M.val pq.2 k) by
            simp [mul_sub], abs_mul]
        rw [hfn, sup'_const_mul_of_nonneg _ Finset.univ_nonempty (abs_nonneg a)]
        ring
      · simp)

/-- Definitional evaluation of `Matrix.consensusInfSeminorm` on a nonempty finite index type. -/
theorem consensusInfSeminorm_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : equalRowSumSubalgebra ι) :
    consensusInfSeminorm ι M = (2 : ℝ)⁻¹ * Finset.univ.sup' Finset.univ_nonempty
      (fun pq : ι × ι ↦ ∑ k : ι, |M.val pq.1 k - M.val pq.2 k|) := by
  classical
  dsimp only [consensusInfSeminorm]
  split_ifs
  rfl

/-- Evaluation of `Matrix.consensusInfSeminorm` on a nonempty finite index type. -/
@[simp, grind =]
theorem consensusInfSeminorm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : equalRowSumSubalgebra ι) :
    consensusInfSeminorm ι M = (2 : ℝ)⁻¹ * Finset.univ.sup' Finset.univ_nonempty
      (fun pq : ι × ι ↦ ∑ k : ι, |M.val pq.1 k - M.val pq.2 k|) :=
  consensusInfSeminorm_def M

/-- `Matrix.consensusInfSeminorm ι` is a consensus seminorm. -/
instance instIsConsensusSeminormConsensusInfSeminorm {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsConsensusSeminorm (consensusInfSeminorm ι) where
  eq_zero_iff M := by
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      have h0 : consensusInfSeminorm ι M = 0 := by
        classical
        dsimp only [consensusInfSeminorm]
        split_ifs with h
        · exact absurd h (not_nonempty_iff.mpr ‹IsEmpty ι›)
        · rfl
      simp only [h0, true_iff]
      exact ⟨0, Matrix.ext fun i _ ↦ isEmptyElim i⟩
    | inr hne =>
      have : Nonempty ι := hne
      obtain ⟨i₀⟩ := hne
      have : Nonempty (ι × ι) := ⟨(i₀, i₀)⟩
      refine ⟨fun hM ↦ ?_, ?_⟩
      · rw [consensusInfSeminorm_apply, mul_eq_zero, inv_eq_zero,
          or_iff_right (by norm_num)] at hM
        refine ⟨fun k ↦ M.val i₀ k, Matrix.ext fun i k ↦ ?_⟩
        have hle : |M.val i k - M.val i₀ k| ≤ 0 := by
          calc |M.val i k - M.val i₀ k|
              ≤ ∑ l : ι, |M.val i l - M.val i₀ l| :=
                Finset.single_le_sum (f := fun l : ι ↦ |M.val i l - M.val i₀ l|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
            _ ≤ Finset.univ.sup' Finset.univ_nonempty
                  (fun pq : ι × ι ↦ ∑ l : ι, |M.val pq.1 l - M.val pq.2 l|) :=
                Finset.le_sup' (f := fun pq : ι × ι ↦ ∑ l : ι, |M.val pq.1 l - M.val pq.2 l|)
                  (Finset.mem_univ (i, i₀))
            _ = 0 := hM
        rw [constColMatrix_apply]
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
      · rintro ⟨c, hc⟩
        rw [consensusInfSeminorm_apply]
        have hzero : Finset.univ.sup' Finset.univ_nonempty
            (fun pq : ι × ι ↦ ∑ k : ι, |M.val pq.1 k - M.val pq.2 k|) = 0 :=
          le_antisymm (Finset.sup'_le _ _ fun pq _ ↦
            Finset.sum_nonpos fun k _ ↦ by simp [hc])
            (Finset.le_sup'_of_le _ (Finset.mem_univ (i₀, i₀))
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        rw [hzero, mul_zero]

/-- On row-stochastic matrices, `Matrix.consensusInfSeminorm` coincides with Dobrushin's ergodicity
coefficient `Matrix.dobrushinCoeff`. -/
theorem consensusInfSeminorm_eq_dobrushinCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S ∈ rowStochastic ℝ ι) :
    consensusInfSeminorm ι (rowStochastic.toEqualRowSum hS) = dobrushinCoeff S := by
  rw [consensusInfSeminorm_apply, dobrushinCoeff_eq_sup']
  simp only [rowStochastic.coe_toEqualRowSum]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun pq : ι × ι ↦ ∑ k : ι, |S pq.1 k - S pq.2 k|) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun pq : ι × ι ↦ (2 : ℝ) * (1 - ∑ k : ι, min (S pq.1 k) (S pq.2 k))) := by
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun pq ↦ ?_)
    have hpt : ∀ k : ι, |S pq.1 k - S pq.2 k| =
        S pq.1 k + S pq.2 k - 2 * min (S pq.1 k) (S pq.2 k) := fun k ↦ by
      rcases le_total (S pq.1 k) (S pq.2 k) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_row_of_mem_rowStochastic hS pq.1, sum_row_of_mem_rowStochastic hS pq.2]
    ring
  rw [hsup, sup'_const_mul_of_nonneg _ Finset.univ_nonempty (by norm_num)]
  ring

/-- A row-stochastic matrix has `consensusInfSeminorm < 1` if and only if it is scrambling (every
pair of rows shares a strictly positive column). -/
theorem consensusInfSeminorm_lt_one_iff_isScrambling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ rowStochastic ℝ ι) :
    consensusInfSeminorm ι (rowStochastic.toEqualRowSum hS) < 1 ↔
      ∀ i j : ι, ∃ k : ι, 0 < S i k ∧ 0 < S j k := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have h0 : consensusInfSeminorm ι (rowStochastic.toEqualRowSum hS) = 0 := by
      classical
      dsimp only [consensusInfSeminorm]
      split_ifs with h
      · exact absurd h (not_nonempty_iff.mpr ‹IsEmpty ι›)
      · rfl
    simp only [h0, zero_lt_one, true_iff]
    intro i
    exact isEmptyElim i
  | inr _ =>
    rw [consensusInfSeminorm_eq_dobrushinCoeff hS, dobrushinCoeff_eq_sup',
      Finset.sup'_lt_iff]
    constructor
    · intro h i j
      have hij : 0 < ∑ k : ι, min (S i k) (S j k) := by linarith [h (i, j) (Finset.mem_univ _)]
      obtain ⟨k, _, hk⟩ := Finset.sum_pos_iff_of_nonneg (fun k _ ↦
        le_min (nonneg_of_mem_rowStochastic hS) (nonneg_of_mem_rowStochastic hS)) |>.mp hij
      exact ⟨k, lt_min_iff.mp hk⟩
    · intro h ⟨i, j⟩ _
      obtain ⟨k, hik, hjk⟩ := h i j
      have hpos : 0 < ∑ k' : ι, min (S i k') (S j k') :=
        Finset.sum_pos' (fun k' _ ↦
          le_min (nonneg_of_mem_rowStochastic hS) (nonneg_of_mem_rowStochastic hS))
          ⟨k, Finset.mem_univ k, lt_min hik hjk⟩
      linarith

/-- Compatibility bound between `Matrix.consensusInfSeminorm` and
`Matrix.vecConsensusInfSeminorm` under matrix-vector multiplication. -/
theorem vecConsensusInfSeminorm_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : equalRowSumSubalgebra ι) (x : ι → ℝ) :
    vecConsensusInfSeminorm ι (M.val *ᵥ x) ≤
      consensusInfSeminorm ι M * vecConsensusInfSeminorm ι x := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have h0 : vecConsensusInfSeminorm ι (M.val *ᵥ x) = 0 := by
      rw [vecConsensusInfSeminorm_eq_zero_iff]
      exact ⟨0, funext fun i ↦ isEmptyElim i⟩
    rw [h0]
    exact mul_nonneg (apply_nonneg _ M) (apply_nonneg _ x)
  | inr _ =>
    obtain ⟨c, hc⟩ := (isLeast_vecConsensusInfSeminorm x).1
    obtain ⟨r, hr⟩ := mem_equalRowSumSubalgebra_iff_exists_rowSum.mp M.property
    rw [vecConsensusInfSeminorm_apply]
    have hspan : spanSeminorm (M.val *ᵥ x) ≤
        (2 * consensusInfSeminorm ι M) * vecConsensusInfSeminorm ι x := by
      rw [spanSeminorm_le_iff]
      intro p q
      have hdiff : (M.val *ᵥ x) p - (M.val *ᵥ x) q =
          ∑ k : ι, (M.val p k - M.val q k) * (x k - c) := by
        simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib]
        have hzero : ∑ k : ι, (M.val p k - M.val q k) * c = 0 := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hr p, hr q, sub_self, zero_mul]
        rw [← sub_zero (∑ k : ι, (M.val p k * x k - M.val q k * x k)), ← hzero,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      calc (M.val *ᵥ x) p - (M.val *ᵥ x) q
          = ∑ k : ι, (M.val p k - M.val q k) * (x k - c) := hdiff
        _ ≤ ∑ k : ι, |(M.val p k - M.val q k) * (x k - c)| :=
            Finset.sum_le_sum fun k _ ↦ le_abs_self _
        _ ≤ ∑ k : ι, |M.val p k - M.val q k| * vecConsensusInfSeminorm ι x := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hc k) (abs_nonneg _)
        _ = (∑ k : ι, |M.val p k - M.val q k|) * vecConsensusInfSeminorm ι x := by
            rw [← Finset.sum_mul]
        _ ≤ (2 * consensusInfSeminorm ι M) * vecConsensusInfSeminorm ι x := by
            refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ x)
            rw [consensusInfSeminorm_apply]
            have hle := Finset.le_sup'
              (f := fun pq : ι × ι ↦ ∑ k : ι, |M.val pq.1 k - M.val pq.2 k|)
              (Finset.mem_univ (p, q))
            linarith
    linarith

private lemma exists_vecConsensusInfSeminorm_eq_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (M : equalRowSumSubalgebra ι) :
    ∃ x : ι → ℝ, vecConsensusInfSeminorm ι x = 1 ∧
      consensusInfSeminorm ι M ≤ vecConsensusInfSeminorm ι (M.val *ᵥ x) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let x₀ : ι → ℝ := fun k ↦ if k = a then 1 else -1
  have hx₀ : vecConsensusInfSeminorm ι x₀ = 1 := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty x₀ = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by dsimp [x₀]; split_ifs <;> norm_num)
        (Finset.le_sup'_of_le _ (Finset.mem_univ a) (by simp [x₀]))
    have hinf : Finset.univ.inf' Finset.univ_nonempty x₀ = -1 :=
      le_antisymm (Finset.inf'_le_of_le _ (Finset.mem_univ b) (by simp [x₀, hab.symm]))
        (Finset.le_inf' _ _ fun k _ ↦ by dsimp [x₀]; split_ifs <;> norm_num)
    rw [vecConsensusInfSeminorm_apply, spanSeminorm_def, hsup, hinf]
    norm_num
  obtain ⟨⟨p, q⟩, _, hpq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι × ι))
    (fun pq : ι × ι ↦ ∑ k : ι, |M.val pq.1 k - M.val pq.2 k|)
  by_cases hzero : ∑ k : ι, |M.val p k - M.val q k| = 0
  · refine ⟨x₀, hx₀, ?_⟩
    rw [consensusInfSeminorm_apply, hpq, hzero, mul_zero]
    exact apply_nonneg _ (M.val *ᵥ x₀)
  · have hpos : 0 < ∑ k : ι, |M.val p k - M.val q k| :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm hzero)
    let x : ι → ℝ := fun k ↦ if 0 ≤ M.val p k - M.val q k then 1 else -1
    have hsum0 : ∑ k : ι, (M.val p k - M.val q k) = 0 := by
      rw [Finset.sum_sub_distrib, M.property p q, sub_self]
    have hx_eq : vecConsensusInfSeminorm ι x = 1 := by
      have hex_pos : ∃ k₁ : ι, 0 ≤ M.val p k₁ - M.val q k₁ := by
        by_contra hno
        push Not at hno
        have hlt : ∑ k : ι, (M.val p k - M.val q k) < 0 :=
          Finset.sum_neg (fun k _ ↦ hno k) Finset.univ_nonempty
        linarith
      have hex_neg : ∃ k₂ : ι, ¬ (0 ≤ M.val p k₂ - M.val q k₂) := by
        by_contra hno
        push Not at hno
        have heq : ∑ k : ι, |M.val p k - M.val q k| = ∑ k : ι, (M.val p k - M.val q k) :=
          Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hno k)
        linarith
      obtain ⟨k₁, hk₁⟩ := hex_pos
      obtain ⟨k₂, hk₂⟩ := hex_neg
      have hxk₁ : x k₁ = 1 := by dsimp [x]; split_ifs; rfl
      have hxk₂ : x k₂ = -1 := by dsimp [x]; split_ifs; rfl
      have hsup : Finset.univ.sup' Finset.univ_nonempty x = 1 :=
        le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by dsimp [x]; split_ifs <;> norm_num)
          (Finset.le_sup'_of_le _ (Finset.mem_univ k₁) hxk₁.symm.le)
      have hinf : Finset.univ.inf' Finset.univ_nonempty x = -1 :=
        le_antisymm (Finset.inf'_le_of_le _ (Finset.mem_univ k₂) hxk₂.le)
          (Finset.le_inf' _ _ fun k _ ↦ by dsimp [x]; split_ifs <;> norm_num)
      rw [vecConsensusInfSeminorm_apply, spanSeminorm_def, hsup, hinf]
      norm_num
    refine ⟨x, hx_eq, ?_⟩
    have hdiff : (M.val *ᵥ x) p - (M.val *ᵥ x) q = ∑ k : ι, |M.val p k - M.val q k| := by
      simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [x]
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    rw [consensusInfSeminorm_apply, hpq, vecConsensusInfSeminorm_apply]
    exact mul_le_mul_of_nonneg_left (hdiff ▸ sub_le_spanSeminorm (M.val *ᵥ x) p q) (by norm_num)

private lemma consensusInfSeminorm_eq_zero_of_card_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : ¬ 2 ≤ Fintype.card ι) (M : equalRowSumSubalgebra ι) :
    consensusInfSeminorm ι M = 0 := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  rw [IsConsensusSeminorm.eq_zero_iff]
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨0, Matrix.ext fun i _ ↦ isEmptyElim i⟩
  | inr hne =>
    obtain ⟨i₀⟩ := hne
    refine ⟨fun j ↦ M.val i₀ j, Matrix.ext fun i j ↦ ?_⟩
    have hi : i = i₀ := Subsingleton.elim i i₀
    rw [hi, constColMatrix_apply]

/-- Operator-seminorm representation of `Matrix.consensusInfSeminorm` over the unit ball of
`Matrix.vecConsensusInfSeminorm`. -/
theorem consensusInfSeminorm_eq_sSup_unitBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : equalRowSumSubalgebra ι) :
    consensusInfSeminorm ι M =
      sSup ((fun x : ι → ℝ ↦ vecConsensusInfSeminorm ι (M.val *ᵥ x)) ''
        {x | vecConsensusInfSeminorm ι x ≤ 1}) := by
  let S := (fun x : ι → ℝ ↦ vecConsensusInfSeminorm ι (M.val *ᵥ x)) ''
    {x | vecConsensusInfSeminorm ι x ≤ 1}
  have hbdd : BddAbove S := ⟨consensusInfSeminorm ι M, by
    rintro r ⟨x, hx, rfl⟩
    exact (vecConsensusInfSeminorm_mulVec_le M x).trans
      (mul_le_of_le_one_right (apply_nonneg _ M) hx)⟩
  by_cases hcard : 2 ≤ Fintype.card ι
  · obtain ⟨x, hx1, hle⟩ := exists_vecConsensusInfSeminorm_eq_one_mulVec hcard M
    refine le_antisymm (hle.trans (le_csSup hbdd ⟨x, hx1.le, rfl⟩))
      (csSup_le ⟨_, 0, by simp, rfl⟩ ?_)
    rintro r ⟨y, hy, rfl⟩
    exact (vecConsensusInfSeminorm_mulVec_le M y).trans
      (mul_le_of_le_one_right (apply_nonneg _ M) hy)
  · have hM0 : consensusInfSeminorm ι M = 0 :=
      consensusInfSeminorm_eq_zero_of_card_le_one hcard M
    rw [hM0]
    refine le_antisymm (le_csSup hbdd ⟨0, by simp, by simp⟩)
      (csSup_le ⟨_, 0, by simp, rfl⟩ ?_)
    rintro r ⟨y, hy, rfl⟩
    simpa [hM0] using vecConsensusInfSeminorm_mulVec_le M y

/-- Attainment (`IsGreatest`) of `Matrix.consensusInfSeminorm` over the unit sphere of
`Matrix.vecConsensusInfSeminorm` when `2 ≤ Fintype.card ι`. -/
theorem isGreatest_consensusInfSeminorm_unitSphere {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (M : equalRowSumSubalgebra ι) :
    IsGreatest ((fun x : ι → ℝ ↦ vecConsensusInfSeminorm ι (M.val *ᵥ x)) ''
      {x | vecConsensusInfSeminorm ι x = 1}) (consensusInfSeminorm ι M) := by
  obtain ⟨x, hx1, hle⟩ := exists_vecConsensusInfSeminorm_eq_one_mulVec hcard M
  have hupper : ∀ y : ι → ℝ, vecConsensusInfSeminorm ι y = 1 →
      vecConsensusInfSeminorm ι (M.val *ᵥ y) ≤ consensusInfSeminorm ι M := fun y hy ↦
    (vecConsensusInfSeminorm_mulVec_le M y).trans_eq (by rw [hy, mul_one])
  refine ⟨⟨x, hx1, le_antisymm (hupper x hx1) hle⟩, ?_⟩
  rintro r ⟨y, hy, rfl⟩
  exact hupper y hy

/-- Operator-seminorm representation of `Matrix.consensusInfSeminorm` over the unit sphere of
`Matrix.vecConsensusInfSeminorm` when `2 ≤ Fintype.card ι`. -/
theorem consensusInfSeminorm_eq_sSup_unitSphere {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (M : equalRowSumSubalgebra ι) :
    consensusInfSeminorm ι M =
      sSup ((fun x : ι → ℝ ↦ vecConsensusInfSeminorm ι (M.val *ᵥ x)) ''
        {x | vecConsensusInfSeminorm ι x = 1}) :=
  (isGreatest_consensusInfSeminorm_unitSphere hcard M).csSup_eq.symm

/-- `Matrix.consensusInfSeminorm ι` is submultiplicative on `Matrix.equalRowSumSubalgebra ι`. -/
theorem isSubmultiplicativeSeminorm_consensusInfSeminorm {ι : Type*} [Fintype ι]
    [DecidableEq ι] : IsSubmultiplicativeSeminorm (consensusInfSeminorm ι) := by
  intro M₁ M₂
  by_cases hcard : 2 ≤ Fintype.card ι
  · obtain ⟨x, hx1, hle⟩ := exists_vecConsensusInfSeminorm_eq_one_mulVec hcard (M₁ * M₂)
    calc consensusInfSeminorm ι (M₁ * M₂)
        ≤ vecConsensusInfSeminorm ι ((M₁ * M₂).val *ᵥ x) := hle
      _ = vecConsensusInfSeminorm ι (M₁.val *ᵥ (M₂.val *ᵥ x)) := by
          rw [Subalgebra.coe_mul, ← mulVec_mulVec]
      _ ≤ consensusInfSeminorm ι M₁ * vecConsensusInfSeminorm ι (M₂.val *ᵥ x) :=
          vecConsensusInfSeminorm_mulVec_le M₁ (M₂.val *ᵥ x)
      _ ≤ consensusInfSeminorm ι M₁ *
            (consensusInfSeminorm ι M₂ * vecConsensusInfSeminorm ι x) :=
          mul_le_mul_of_nonneg_left (vecConsensusInfSeminorm_mulVec_le M₂ x) (apply_nonneg _ M₁)
      _ = consensusInfSeminorm ι M₁ * consensusInfSeminorm ι M₂ := by rw [hx1, mul_one]
  · rw [consensusInfSeminorm_eq_zero_of_card_le_one hcard (M₁ * M₂)]
    exact mul_nonneg (apply_nonneg _ M₁) (apply_nonneg _ M₂)

end ConsensusInf

end Matrix
