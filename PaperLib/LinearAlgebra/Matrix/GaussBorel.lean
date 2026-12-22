module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Matrix.Basic
import PaperLib.LinearAlgebra.Matrix.FiniteGaussBorel

/-!
# Support-Finite Matrix Algebra, Semi-Infinite Gauss–Borel Factorization, and Bidiagonal Steps
Algebraic infrastructure for rectangular support-finite matrix multiplication, semi-infinite
matrices `ℕ → ℕ → R` with finite row or column support, unitriangular Gauss–Borel factorizations
`M = L⁻¹ D U⁻¹`, left and right normalizations, $(p, q)$-banded recurrence operators, and one-step
Hessenberg-to-bidiagonal Christoffel steps:
1. **Support-finite rectangular matrix products (`Matrix.HasFiniteRows`, `Matrix.HasFiniteCols`,
   `Matrix.supportMul`)**: `finsum`-based rectangular matrix multiplication `Matrix α β R` ×
   `Matrix β γ R → Matrix α γ R`, closure under addition, negation, subtraction, scalar
   multiplication, transposition, ring homomorphisms, three associativity regimes, and a sharpness
   counterexample over `ℤ`.
2. **Semi-infinite matrix algebra (`Matrix.infOne`, `Matrix.infDiag`, `Matrix.infMul`,
   `Matrix.leadingPrincipal`, `Matrix.semiInfTrunc`)**: semi-infinite specialization factored onto
   `Matrix.supportMul`, `IsInfRowBounded` / `IsInfColBounded` bridged to `HasFiniteRows` /
   `HasFiniteCols`, finite-sum reductions, and compatibility with `N × N` leading principal
   submatrices (`Matrix.leadingPrincipal_infMul_of_lower`,
   `Matrix.leadingPrincipal_infMul_of_upper`).
3. **Triangular, unitriangular, bidiagonal, and $(p, q)$-banded predicates and inverses
   (`Matrix.IsInfLowerTriangular`, `Matrix.IsInfUpperTriangular`,
   `Matrix.IsInfUnitLowerTriangular`, `Matrix.IsInfUnitUpperTriangular`,
   `Matrix.IsInfLowerBidiagonal`, `Matrix.IsInfUpperBidiagonal`,
   `Matrix.IsInfUnitLowerBidiagonal`, `Matrix.IsInfUnitUpperBidiagonal`, `Matrix.IsInfBanded`,
   `Matrix.infLowerInv`, `Matrix.infUpperInv`)**: closure under multiplication, diagonal
   conjugation, explicit two-sided triangular inversion over a division ring, and exact
   first-subdiagonal / first-superdiagonal inverse entries.
4. **Gauss–Borel factorization (`Matrix.HasGaussBorel`,
   `Matrix.existsUnique_unitriangular_gaussBorel`, `Matrix.exists_unitriangular_gaussBorel`,
   `Matrix.unique_unitriangular_gaussBorel`, `Matrix.gaussBorel_left_normalization`,
   `Matrix.gaussBorel_right_normalization`)**: over any field `K : Type*`, nonvanishing of all
   leading principal minors implies existence and uniqueness of `M = L_L⁻¹ D U_R⁻¹` with unit
   lower triangular `L_L`, invertible diagonal `D`, and unit upper triangular `U_R`, together with
   left/right normalization bridges.
5. **Shift operators, $(p, q)$-bandedness, and one-step bidiagonal Christoffel steps
   (`Matrix.infShift`, `Matrix.infShiftTranspose`, `Matrix.infShiftPow`,
   `Matrix.infShiftTransposePow`, `Matrix.isInfBanded_of_triangular_conj`,
   `Matrix.lowerBidiagStep`, `Matrix.lowerBidiagStep_props`,
   `Matrix.upperBidiagStep`, `Matrix.upperBidiagStep_props`)**: Hankel intertwining
   `Λ^q M = M (Λ^p)ᵀ` yields a $(p, q)$-banded similarity transform `L Λ^q L⁻¹ = U⁻¹ (Λ^p)ᵀ U`,
   and multiplying `M` on the right by `Λᵀ` or on the left by `Λ` factors out a unit-diagonal
   bidiagonal matrix `L₁` or `U₁` with explicit entry formulas.
## Main declarations
* `Matrix.HasFiniteRows`, `Matrix.HasFiniteCols`, `Matrix.supportMul`,
  `Matrix.supportMul_assoc_of_hasFiniteRows_hasFiniteCols`,
  `Matrix.supportMul_assoc_of_hasFiniteRows_left`, `Matrix.supportMul_assoc_of_hasFiniteCols_right`,
  `Matrix.exists_hasFiniteRows_hasFiniteCols_supportMul_not_assoc_int`
* `Matrix.infOne`, `Matrix.infDiag`, `Matrix.infMul`, `Matrix.leadingPrincipal`,
  `Matrix.semiInfTrunc`, `Matrix.isInfRowBounded_iff_hasFiniteRows`,
  `Matrix.isInfColBounded_iff_hasFiniteCols`
* `Matrix.IsInfLowerTriangular`, `Matrix.IsInfUpperTriangular`,
  `Matrix.IsInfUnitLowerTriangular`, `Matrix.IsInfUnitUpperTriangular`,
  `Matrix.IsInfLowerBidiagonal`, `Matrix.IsInfUpperBidiagonal`,
  `Matrix.IsInfUnitLowerBidiagonal`, `Matrix.IsInfUnitUpperBidiagonal`, `Matrix.IsInfBanded`
* `Matrix.infLowerInv`, `Matrix.infUpperInv`
* `Matrix.HasGaussBorel`, `Matrix.existsUnique_unitriangular_gaussBorel`,
  `Matrix.exists_unitriangular_gaussBorel`, `Matrix.unique_unitriangular_gaussBorel`,
  `Matrix.gaussBorel_left_normalization`, `Matrix.gaussBorel_right_normalization`
* `Matrix.infShift`, `Matrix.infShiftTranspose`, `Matrix.infShiftPow`,
  `Matrix.infShiftTransposePow`, `Matrix.isInfBanded_of_triangular_conj`
* `Matrix.lowerBidiagStep`, `Matrix.lowerBidiagStep_props`,
  `Matrix.upperBidiagStep`, `Matrix.upperBidiagStep_props`

## References

* Amílcar Branquinho, Juan EF Díaz, Ana Foulquié-Moreno, Hélder Lima, Manuel Mañas, *Bidiagonal
  factorization of recurrence banded matrices in mixed multiple orthogonality*, arXiv:2410.15363
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Row/column support finiteness and support-finite rectangular matrix product -/

section SupportFiniteProduct

variable {α β γ R S : Type*}

/-- A rectangular matrix `A : Matrix α β R` *has finite rows* if each row has finite support. -/
@[expose] def HasFiniteRows [Zero R] (A : Matrix α β R) : Prop := ∀ i, {k : β | A i k ≠ 0}.Finite
/-- Definitional unfolding of `Matrix.HasFiniteRows`. -/
theorem hasFiniteRows_def [Zero R] (A : Matrix α β R) :
    A.HasFiniteRows = ∀ i, {k : β | A i k ≠ 0}.Finite := rfl
/-- Logical equivalence unfolding `Matrix.HasFiniteRows`. -/
@[grind =] theorem hasFiniteRows_iff [Zero R] (A : Matrix α β R) :
    A.HasFiniteRows ↔ ∀ i, {k : β | A i k ≠ 0}.Finite := Iff.rfl
/-- A matrix `A : Matrix α β R` *has finite columns* if each column has finite support. -/
@[expose] def HasFiniteCols [Zero R] (A : Matrix α β R) : Prop := ∀ j, {i : α | A i j ≠ 0}.Finite
/-- Definitional unfolding of `Matrix.HasFiniteCols`. -/
theorem hasFiniteCols_def [Zero R] (A : Matrix α β R) :
    A.HasFiniteCols = ∀ j, {i : α | A i j ≠ 0}.Finite := rfl
/-- Logical equivalence unfolding `Matrix.HasFiniteCols`. -/
@[grind =] theorem hasFiniteCols_iff [Zero R] (A : Matrix α β R) :
    A.HasFiniteCols ↔ ∀ j, {i : α | A i j ≠ 0}.Finite := Iff.rfl
/-- Every matrix with finitely many columns has finite rows. -/
theorem hasFiniteRows_of_finite [Zero R] [Finite β] (A : Matrix α β R) : A.HasFiniteRows :=
  fun _ ↦ Set.toFinite _
/-- Every matrix with finitely many rows has finite columns. -/
theorem hasFiniteCols_of_finite [Zero R] [Finite α] (A : Matrix α β R) : A.HasFiniteCols :=
  fun _ ↦ Set.toFinite _
/-- Transposition swaps row-finiteness with column-finiteness. -/
@[simp, grind =] theorem hasFiniteRows_transpose_iff_hasFiniteCols [Zero R] (A : Matrix α β R) :
    Aᵀ.HasFiniteRows ↔ A.HasFiniteCols := Iff.rfl
/-- Transposition swaps column-finiteness with row-finiteness. -/
@[simp, grind =] theorem hasFiniteCols_transpose_iff_hasFiniteRows [Zero R] (A : Matrix α β R) :
    Aᵀ.HasFiniteCols ↔ A.HasFiniteRows := Iff.rfl
/-- The transpose of a row-finite matrix is column-finite. -/
theorem HasFiniteRows.transpose [Zero R] {A : Matrix α β R} (h : A.HasFiniteRows) :
    Aᵀ.HasFiniteCols := h
/-- The transpose of a column-finite matrix is row-finite. -/
theorem HasFiniteCols.transpose [Zero R] {A : Matrix α β R} (h : A.HasFiniteCols) :
    Aᵀ.HasFiniteRows := h
/-- The zero matrix has finite rows. -/
@[simp] theorem hasFiniteRows_zero [Zero R] : (0 : Matrix α β R).HasFiniteRows :=
  fun _ ↦ by simp
/-- The zero matrix has finite columns. -/
@[simp] theorem hasFiniteCols_zero [Zero R] : (0 : Matrix α β R).HasFiniteCols :=
  fun _ ↦ by simp
/-- Every diagonal matrix has finite rows. -/
@[simp] theorem hasFiniteRows_diagonal [DecidableEq α] [Zero R] (d : α → R) :
    (diagonal d).HasFiniteRows := fun i ↦ (Set.finite_singleton i).subset fun _ hk ↦ by
  by_contra h; exact hk (diagonal_apply_ne _ (Ne.symm h))
/-- Every diagonal matrix has finite columns. -/
@[simp] theorem hasFiniteCols_diagonal [DecidableEq α] [Zero R] (d : α → R) :
    (diagonal d).HasFiniteCols := fun j ↦ (Set.finite_singleton j).subset fun _ hi ↦ by
  by_contra h; exact hi (diagonal_apply_ne _ h)
/-- The identity matrix has finite rows. -/
@[simp] theorem hasFiniteRows_one [DecidableEq α] [Zero R] [One R] :
    (1 : Matrix α α R).HasFiniteRows := by rw [← diagonal_one]; exact hasFiniteRows_diagonal _
/-- The identity matrix has finite columns. -/
@[simp] theorem hasFiniteCols_one [DecidableEq α] [Zero R] [One R] :
    (1 : Matrix α α R).HasFiniteCols := by rw [← diagonal_one]; exact hasFiniteCols_diagonal _
/-- Row-finite matrices are closed under addition. -/
theorem HasFiniteRows.add [AddZeroClass R] {A₁ A₂ : Matrix α β R}
    (h₁ : A₁.HasFiniteRows) (h₂ : A₂.HasFiniteRows) : (A₁ + A₂).HasFiniteRows := fun i ↦
  ((h₁ i).union (h₂ i)).subset fun _ hk ↦ by
    by_contra hm
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hm
    push Not at hm; exact hk (by simp [hm.1, hm.2])
/-- Column-finite matrices are closed under addition. -/
theorem HasFiniteCols.add [AddZeroClass R] {A₁ A₂ : Matrix α β R}
    (h₁ : A₁.HasFiniteCols) (h₂ : A₂.HasFiniteCols) : (A₁ + A₂).HasFiniteCols :=
  (h₁.transpose.add h₂.transpose).transpose
/-- Row-finite matrices are closed under negation. -/
theorem HasFiniteRows.neg [NegZeroClass R] {A : Matrix α β R} (h : A.HasFiniteRows) :
    (-A).HasFiniteRows := fun i ↦ (h i).subset fun _ hk h0 ↦ hk (by simp [h0])
/-- Column-finite matrices are closed under negation. -/
theorem HasFiniteCols.neg [NegZeroClass R] {A : Matrix α β R} (h : A.HasFiniteCols) :
    (-A).HasFiniteCols := h.transpose.neg.transpose
/-- Row-finite matrices are closed under subtraction. -/
theorem HasFiniteRows.sub [SubNegZeroMonoid R] {A₁ A₂ : Matrix α β R}
    (h₁ : A₁.HasFiniteRows) (h₂ : A₂.HasFiniteRows) : (A₁ - A₂).HasFiniteRows := fun i ↦
  ((h₁ i).union (h₂ i)).subset fun _ hk ↦ by
    by_contra hm
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hm
    push Not at hm; exact hk (by simp [hm.1, hm.2])
/-- Column-finite matrices are closed under subtraction. -/
theorem HasFiniteCols.sub [SubNegZeroMonoid R] {A₁ A₂ : Matrix α β R}
    (h₁ : A₁.HasFiniteCols) (h₂ : A₂.HasFiniteCols) : (A₁ - A₂).HasFiniteCols :=
  (h₁.transpose.sub h₂.transpose).transpose
/-- Row-finite matrices are closed under zero-preserving scalar multiplication. -/
theorem HasFiniteRows.smul [Zero R] [SMulZeroClass S R] {A : Matrix α β R}
    (h : A.HasFiniteRows) (c : S) : (c • A).HasFiniteRows := fun i ↦
  (h i).subset fun _ hk h0 ↦ hk (by simp [h0])
/-- Column-finite matrices are closed under zero-preserving scalar multiplication. -/
theorem HasFiniteCols.smul [Zero R] [SMulZeroClass S R] {A : Matrix α β R}
    (h : A.HasFiniteCols) (c : S) : (c • A).HasFiniteCols := (h.transpose.smul c).transpose
/-- Applying a zero-preserving map entrywise preserves row-finiteness. -/
theorem HasFiniteRows.map [Zero R] [Zero S] {A : Matrix α β R}
    (h : A.HasFiniteRows) {f : R → S} (hf : f 0 = 0) : (A.map f).HasFiniteRows := fun i ↦
  (h i).subset fun _ hk h0 ↦ hk (by simp [h0, hf])
/-- Applying a zero-preserving map entrywise preserves column-finiteness. -/
theorem HasFiniteCols.map [Zero R] [Zero S] {A : Matrix α β R}
    (h : A.HasFiniteCols) {f : R → S} (hf : f 0 = 0) : (A.map f).HasFiniteCols :=
  (h.transpose.map hf).transpose
/-- The *support-finite matrix product* of `A : Matrix α β R` and `B : Matrix β γ R`. -/
noncomputable def supportMul [AddCommMonoid R] [Mul R]
    (A : Matrix α β R) (B : Matrix β γ R) : Matrix α γ R :=
  Matrix.of fun i j ↦ ∑ᶠ k : β, A i k * B k j
/-- Definitional unfolding of `Matrix.supportMul`. -/
theorem supportMul_def [AddCommMonoid R] [Mul R] (A : Matrix α β R) (B : Matrix β γ R) :
    A.supportMul B = Matrix.of fun i j ↦ ∑ᶠ k : β, A i k * B k j := by rfl
/-- Entrywise formula for `Matrix.supportMul`. -/
@[simp, grind =] theorem supportMul_apply [AddCommMonoid R] [Mul R]
    (A : Matrix α β R) (B : Matrix β γ R) (i : α) (j : γ) :
    (A.supportMul B) i j = ∑ᶠ k : β, A i k * B k j := by rfl
/-- Over a `Fintype` middle index set, `Matrix.supportMul` agrees with `A * B`. -/
theorem supportMul_eq_mul [Fintype β] [AddCommMonoid R] [Mul R]
    (A : Matrix α β R) (B : Matrix β γ R) : A.supportMul B = A * B := by
  ext i j; rw [supportMul_apply, finsum_eq_sum_of_fintype, Matrix.mul_apply]
/-- Left zero annihilation for `Matrix.supportMul`. -/
@[simp] theorem zero_supportMul [NonUnitalNonAssocSemiring R] (B : Matrix β γ R) :
    (0 : Matrix α β R).supportMul B = 0 := by ext i j; simp
/-- Right zero annihilation for `Matrix.supportMul`. -/
@[simp] theorem supportMul_zero [NonUnitalNonAssocSemiring R] (A : Matrix α β R) :
    A.supportMul (0 : Matrix β γ R) = 0 := by ext i j; simp
/-- Left multiplication by a diagonal matrix under `Matrix.supportMul` scales each row. -/
theorem diagonal_supportMul_apply [DecidableEq α] [NonUnitalNonAssocSemiring R]
    (d : α → R) (B : Matrix α γ R) (i : α) (j : γ) :
    ((diagonal d).supportMul B) i j = d i * B i j := by
  rw [supportMul_apply, finsum_eq_single _ i fun _ hki ↦ by
    rw [diagonal_apply_ne _ (Ne.symm hki), zero_mul], diagonal_apply_eq]
/-- Right multiplication by a diagonal matrix under `Matrix.supportMul` scales each column. -/
theorem supportMul_diagonal_apply [DecidableEq β] [NonUnitalNonAssocSemiring R]
    (A : Matrix α β R) (d : β → R) (i : α) (j : β) :
    (A.supportMul (diagonal d)) i j = A i j * d j := by
  rw [supportMul_apply, finsum_eq_single _ j fun _ hkj ↦ by
    rw [diagonal_apply_ne _ hkj, mul_zero], diagonal_apply_eq]
/-- Multiplying two diagonal matrices under `Matrix.supportMul` multiplies their diagonals. -/
@[simp] theorem diagonal_supportMul_diagonal [DecidableEq α] [NonUnitalNonAssocSemiring R]
    (d₁ d₂ : α → R) :
    (diagonal d₁).supportMul (diagonal d₂) = diagonal fun i ↦ d₁ i * d₂ i := by
  ext i j; rw [supportMul_diagonal_apply]; by_cases hij : i = j <;> simp [hij]
/-- Left identity law `1.supportMul B = B`. -/
@[simp] theorem one_supportMul [DecidableEq α] [NonAssocSemiring R] (B : Matrix α γ R) :
    (1 : Matrix α α R).supportMul B = B := by
  ext i j; rw [← diagonal_one, diagonal_supportMul_apply, one_mul]
/-- Right identity law `A.supportMul 1 = A`. -/
@[simp] theorem supportMul_one [DecidableEq β] [NonAssocSemiring R] (A : Matrix α β R) :
    A.supportMul (1 : Matrix β β R) = A := by
  ext i j; rw [← diagonal_one, supportMul_diagonal_apply, mul_one]
/-- Finite-sum reduction of `(A.supportMul B) i j` when row `i` of `A` is supported in `F`. -/
theorem supportMul_apply_eq_sum_of_rowSupport_subset [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} {i : α} {j : γ} {F : Finset β}
    (hF : {k : β | A i k ≠ 0} ⊆ (F : Set β)) : (A.supportMul B) i j = ∑ k ∈ F, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ fun _ hk ↦
    hF (left_ne_zero_of_mul (Function.mem_support.mp hk))
/-- Finite-sum reduction of `(A.supportMul B) i j` when column `j` of `B` is supported in `F`. -/
theorem supportMul_apply_eq_sum_of_colSupport_subset [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} {i : α} {j : γ} {F : Finset β}
    (hF : {k : β | B k j ≠ 0} ⊆ (F : Set β)) : (A.supportMul B) i j = ∑ k ∈ F, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ fun _ hk ↦
    hF (right_ne_zero_of_mul (Function.mem_support.mp hk))
/-- Row-finite matrices are closed under `Matrix.supportMul`. -/
theorem HasFiniteRows.supportMul [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} (hA : A.HasFiniteRows) (hB : B.HasFiniteRows) :
    (A.supportMul B).HasFiniteRows := fun i ↦
  (Set.Finite.biUnion (hA i) fun k _ ↦ hB k).subset fun j hj ↦ by
    have hex : ∃ k, A i k * B k j ≠ 0 := by
      by_contra h0; push Not at h0; exact hj (finsum_eq_zero_of_forall_eq_zero h0)
    obtain ⟨k, hk⟩ := hex
    exact Set.mem_biUnion (left_ne_zero_of_mul hk) (right_ne_zero_of_mul hk)
/-- Column-finite matrices are closed under `Matrix.supportMul`. -/
theorem HasFiniteCols.supportMul [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} (hA : A.HasFiniteCols) (hB : B.HasFiniteCols) :
    (A.supportMul B).HasFiniteCols := fun j ↦
  (Set.Finite.biUnion (hB j) fun k _ ↦ hA k).subset fun i hi ↦ by
    have hex : ∃ k, A i k * B k j ≠ 0 := by
      by_contra h0; push Not at h0; exact hi (finsum_eq_zero_of_forall_eq_zero h0)
    obtain ⟨k, hk⟩ := hex
    exact Set.mem_biUnion (right_ne_zero_of_mul hk) (left_ne_zero_of_mul hk)
/-- Over a commutative semiring, transposition reverses `Matrix.supportMul`. -/
theorem supportMul_transpose [CommSemiring R] (A : Matrix α β R) (B : Matrix β γ R) :
    (A.supportMul B)ᵀ = Bᵀ.supportMul Aᵀ := by
  ext j i; simp only [transpose_apply, supportMul_apply, mul_comm]
/-- Entrywise non-unital ring homomorphisms preserve `A.supportMul B` when `A` has finite rows. -/
theorem map_supportMul_of_hasFiniteRows {F : Type*}
    [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]
    [FunLike F R S] [NonUnitalRingHomClass F R S] (f : F)
    {A : Matrix α β R} {B : Matrix β γ R} (hA : A.HasFiniteRows) :
    (A.supportMul B).map f = (A.map f).supportMul (B.map f) := by
  ext i j
  have hsubA : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  have hsubAf : {k : β | (A.map f) i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := fun _ hk ↦
    (hA i).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])
  rw [Matrix.map_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsubA,
    supportMul_apply_eq_sum_of_rowSupport_subset hsubAf, map_sum]; simp
/-- Entrywise non-unital ring homomorphisms preserve `A.supportMul B` for col-finite `B`. -/
theorem map_supportMul_of_hasFiniteCols {F : Type*}
    [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]
    [FunLike F R S] [NonUnitalRingHomClass F R S] (f : F)
    {A : Matrix α β R} {B : Matrix β γ R} (hB : B.HasFiniteCols) :
    (A.supportMul B).map f = (A.map f).supportMul (B.map f) := by
  ext i j
  have hsubB : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  have hsubBf : {k : β | (B.map f) k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := fun _ hk ↦
    (hB j).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])
  rw [Matrix.map_apply, supportMul_apply_eq_sum_of_colSupport_subset hsubB,
    supportMul_apply_eq_sum_of_colSupport_subset hsubBf, map_sum]; simp

/-! #### Distributivity and scalar linearity -/

private lemma support_add_subset_union_toFinset {ι R : Type*} [AddZeroClass R] {f g : ι → R}
    (hf : {k | f k ≠ 0}.Finite) (hg : {k | g k ≠ 0}.Finite) :
    {k | f k + g k ≠ 0} ⊆ ((hf.union hg).toFinset : Set ι) := fun _ hk ↦ by
  rw [Set.Finite.coe_toFinset, Set.mem_union]
  by_contra hnot; push Not at hnot
  exact hk (by simp [Set.mem_ofPred_eq] at hnot; simp [hnot.1, hnot.2])

section Linearity

variable {α β γ S R : Type*}

private lemma supportMul_neg_left [NonUnitalNonAssocRing R] {A : Matrix α β R} {B : Matrix β γ R}
    (hA : A.HasFiniteRows) : (-A).supportMul B = -(A.supportMul B) := by
  ext i j
  have hsub : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  have hsubN : {k : β | (-A) i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := fun _ hk ↦
    (hA i).mem_toFinset.mpr (by simpa using hk)
  rw [Matrix.neg_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsubN,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ neg_mul _ _
private lemma supportMul_neg_right [NonUnitalNonAssocRing R] {A : Matrix α β R} {B : Matrix β γ R}
    (hB : B.HasFiniteCols) : A.supportMul (-B) = -(A.supportMul B) := by
  ext i j
  have hsub : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  have hsubN : {k : β | (-B) k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := fun _ hk ↦
    (hB j).mem_toFinset.mpr (by simpa using hk)
  rw [Matrix.neg_apply, supportMul_apply_eq_sum_of_colSupport_subset hsubN,
    supportMul_apply_eq_sum_of_colSupport_subset hsub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_neg _ _
/-- Right distributivity `(A₁ + A₂).supportMul B = A₁.supportMul B + A₂.supportMul B` (row-fin). -/
theorem add_supportMul_of_hasFiniteRows [NonUnitalNonAssocSemiring R]
    {A₁ A₂ : Matrix α β R} {B : Matrix β γ R} (h₁ : A₁.HasFiniteRows) (h₂ : A₂.HasFiniteRows) :
    (A₁ + A₂).supportMul B = A₁.supportMul B + A₂.supportMul B := by
  ext i j; let F := ((h₁ i).union (h₂ i)).toFinset
  have hsub₁ : {k : β | A₁ i k ≠ 0} ⊆ (F : Set β) := fun _ hk ↦ by simp [F, hk]
  have hsub₂ : {k : β | A₂ i k ≠ 0} ⊆ (F : Set β) := fun _ hk ↦ by simp [F, hk]
  rw [Matrix.add_apply, supportMul_apply_eq_sum_of_rowSupport_subset
      (support_add_subset_union_toFinset (h₁ i) (h₂ i)),
    supportMul_apply_eq_sum_of_rowSupport_subset hsub₁,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
/-- Right distributivity `(A₁ + A₂).supportMul B = A₁.supportMul B + A₂.supportMul B` (col-fin). -/
theorem add_supportMul_of_hasFiniteCols [NonUnitalNonAssocSemiring R]
    {A₁ A₂ : Matrix α β R} {B : Matrix β γ R} (hB : B.HasFiniteCols) :
    (A₁ + A₂).supportMul B = A₁.supportMul B + A₂.supportMul B := by
  ext i j; have hsub : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  rw [Matrix.add_apply, supportMul_apply_eq_sum_of_colSupport_subset hsub,
    supportMul_apply_eq_sum_of_colSupport_subset hsub,
    supportMul_apply_eq_sum_of_colSupport_subset hsub, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
/-- Left distributivity `A.supportMul (B₁ + B₂) = A.supportMul B₁ + A.supportMul B₂` (row-fin). -/
theorem supportMul_add_of_hasFiniteRows [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B₁ B₂ : Matrix β γ R} (hA : A.HasFiniteRows) :
    A.supportMul (B₁ + B₂) = A.supportMul B₁ + A.supportMul B₂ := by
  ext i j; have hsub : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  rw [Matrix.add_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsub,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
/-- Left distributivity `A.supportMul (B₁ + B₂) = A.supportMul B₁ + A.supportMul B₂` (col-fin). -/
theorem supportMul_add_of_hasFiniteCols [NonUnitalNonAssocSemiring R]
    {A : Matrix α β R} {B₁ B₂ : Matrix β γ R} (h₁ : B₁.HasFiniteCols) (h₂ : B₂.HasFiniteCols) :
    A.supportMul (B₁ + B₂) = A.supportMul B₁ + A.supportMul B₂ := by
  ext i j; let F := ((h₁ j).union (h₂ j)).toFinset
  have hsub₁ : {k : β | B₁ k j ≠ 0} ⊆ (F : Set β) := fun _ hk ↦ by simp [F, hk]
  have hsub₂ : {k : β | B₂ k j ≠ 0} ⊆ (F : Set β) := fun _ hk ↦ by simp [F, hk]
  rw [Matrix.add_apply, supportMul_apply_eq_sum_of_colSupport_subset
      (support_add_subset_union_toFinset (h₁ j) (h₂ j)),
    supportMul_apply_eq_sum_of_colSupport_subset hsub₁,
    supportMul_apply_eq_sum_of_colSupport_subset hsub₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
/-- Right subtraction `(A₁ - A₂).supportMul B = A₁.supportMul B - A₂.supportMul B` (row-finite). -/
theorem sub_supportMul_of_hasFiniteRows [NonUnitalNonAssocRing R]
    {A₁ A₂ : Matrix α β R} {B : Matrix β γ R} (h₁ : A₁.HasFiniteRows) (h₂ : A₂.HasFiniteRows) :
    (A₁ - A₂).supportMul B = A₁.supportMul B - A₂.supportMul B := by
  rw [sub_eq_add_neg, add_supportMul_of_hasFiniteRows h₁ h₂.neg, supportMul_neg_left h₂,
    ← sub_eq_add_neg]
/-- Right subtraction `(A₁ - A₂).supportMul B = A₁.supportMul B - A₂.supportMul B` (col-finite). -/
theorem sub_supportMul_of_hasFiniteCols [NonUnitalNonAssocRing R]
    {A₁ A₂ : Matrix α β R} {B : Matrix β γ R} (hB : B.HasFiniteCols) :
    (A₁ - A₂).supportMul B = A₁.supportMul B - A₂.supportMul B := by
  ext i j; have hsub : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  rw [Matrix.sub_apply, supportMul_apply_eq_sum_of_colSupport_subset hsub,
    supportMul_apply_eq_sum_of_colSupport_subset hsub,
    supportMul_apply_eq_sum_of_colSupport_subset hsub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
/-- Left subtraction `A.supportMul (B₁ - B₂) = A.supportMul B₁ - A.supportMul B₂` (row-finite). -/
theorem supportMul_sub_of_hasFiniteRows [NonUnitalNonAssocRing R]
    {A : Matrix α β R} {B₁ B₂ : Matrix β γ R} (hA : A.HasFiniteRows) :
    A.supportMul (B₁ - B₂) = A.supportMul B₁ - A.supportMul B₂ := by
  ext i j; have hsub : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  rw [Matrix.sub_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsub,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
/-- Left subtraction `A.supportMul (B₁ - B₂) = A.supportMul B₁ - A.supportMul B₂` (col-finite). -/
theorem supportMul_sub_of_hasFiniteCols [NonUnitalNonAssocRing R]
    {A : Matrix α β R} {B₁ B₂ : Matrix β γ R} (h₁ : B₁.HasFiniteCols) (h₂ : B₂.HasFiniteCols) :
    A.supportMul (B₁ - B₂) = A.supportMul B₁ - A.supportMul B₂ := by
  rw [sub_eq_add_neg, supportMul_add_of_hasFiniteCols h₁ h₂.neg, supportMul_neg_right h₂,
    ← sub_eq_add_neg]
/-- Left scalar linearity `(c • A).supportMul B = c • A.supportMul B` for row-finite `A`. -/
theorem smul_supportMul_of_hasFiniteRows [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [IsScalarTower S R R]
    (c : S) {A : Matrix α β R} {B : Matrix β γ R} (hA : A.HasFiniteRows) :
    (c • A).supportMul B = c • A.supportMul B := by
  ext i j; have hsub : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  have hsubS : {k : β | (c • A) i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := fun _ hk ↦
    (hA i).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])
  rw [Matrix.smul_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsubS,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_mul_assoc c _ _
/-- Left scalar linearity `(c • A).supportMul B = c • A.supportMul B` for column-finite `B`. -/
theorem smul_supportMul_of_hasFiniteCols [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [IsScalarTower S R R]
    (c : S) {A : Matrix α β R} {B : Matrix β γ R} (hB : B.HasFiniteCols) :
    (c • A).supportMul B = c • A.supportMul B := by
  ext i j; have hsub : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  rw [Matrix.smul_apply, supportMul_apply_eq_sum_of_colSupport_subset hsub,
    supportMul_apply_eq_sum_of_colSupport_subset hsub, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_mul_assoc c _ _
/-- Right scalar linearity `A.supportMul (c • B) = c • A.supportMul B` for row-finite `A`. -/
theorem supportMul_smul_of_hasFiniteRows [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [SMulCommClass S R R]
    (c : S) {A : Matrix α β R} {B : Matrix β γ R} (hA : A.HasFiniteRows) :
    A.supportMul (c • B) = c • A.supportMul B := by
  ext i j; have hsub : {k : β | A i k ≠ 0} ⊆ ((hA i).toFinset : Set β) := by simp
  rw [Matrix.smul_apply, supportMul_apply_eq_sum_of_rowSupport_subset hsub,
    supportMul_apply_eq_sum_of_rowSupport_subset hsub, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm c _ _
/-- Right scalar linearity `A.supportMul (c • B) = c • A.supportMul B` for column-finite `B`. -/
theorem supportMul_smul_of_hasFiniteCols [NonUnitalNonAssocSemiring R]
    [DistribSMul S R] [SMulCommClass S R R]
    (c : S) {A : Matrix α β R} {B : Matrix β γ R} (hB : B.HasFiniteCols) :
    A.supportMul (c • B) = c • A.supportMul B := by
  ext i j; have hsub : {k : β | B k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := by simp
  have hsubS : {k : β | (c • B) k j ≠ 0} ⊆ ((hB j).toFinset : Set β) := fun _ hk ↦
    (hB j).mem_toFinset.mpr fun h0 ↦ hk (by simp [h0])
  rw [Matrix.smul_apply, supportMul_apply_eq_sum_of_colSupport_subset hsubS,
    supportMul_apply_eq_sum_of_colSupport_subset hsub, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm c _ _

end Linearity

/-! #### Three associativity regimes and sharpness over `ℤ` -/

section Associativity

variable {α β γ δ R : Type*}

private lemma supportMul_assoc_entry_of_finset [NonUnitalSemiring R]
    (A : Matrix α β R) (B : Matrix β γ R) (C : Matrix γ δ R)
    (i : α) (l : δ) (P : Finset β) (Q : Finset γ)
    (hL₁ : ∀ q, (A.supportMul B) i q * C q l ≠ 0 → q ∈ Q)
    (hL₂ : ∀ q ∈ Q, ∀ p, A i p * B p q ≠ 0 → p ∈ P)
    (hR₁ : ∀ p, A i p * (B.supportMul C) p l ≠ 0 → p ∈ P)
    (hR₂ : ∀ p ∈ P, ∀ q, B p q * C q l ≠ 0 → q ∈ Q) :
    ((A.supportMul B).supportMul C) i l = (A.supportMul (B.supportMul C)) i l := by
  have hLHS : ((A.supportMul B).supportMul C) i l = ∑ q ∈ Q, (∑ p ∈ P, A i p * B p q) * C q l := by
    rw [supportMul_apply, finsum_eq_sum_of_support_subset _ hL₁]
    exact Finset.sum_congr rfl fun q hq ↦ by
      rw [supportMul_apply, finsum_eq_sum_of_support_subset _ (hL₂ q hq)]
  have hRHS : (A.supportMul (B.supportMul C)) i l = ∑ p ∈ P, A i p * ∑ q ∈ Q, B p q * C q l := by
    rw [supportMul_apply, finsum_eq_sum_of_support_subset _ hR₁]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [supportMul_apply, finsum_eq_sum_of_support_subset _ (hR₂ p hp)]
  rw [hLHS, hRHS]; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
/-- **Outer-support associativity**:
`(A.supportMul B).supportMul C = A.supportMul (B.supportMul C)` whenever `A` has finite rows and `C`
has finite columns (with `B` completely unrestricted). -/
theorem supportMul_assoc_of_hasFiniteRows_hasFiniteCols [NonUnitalSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} {C : Matrix γ δ R}
    (hA : A.HasFiniteRows) (hC : C.HasFiniteCols) :
    (A.supportMul B).supportMul C = A.supportMul (B.supportMul C) := by
  ext i l; exact supportMul_assoc_entry_of_finset A B C i l (hA i).toFinset (hC l).toFinset
    (fun _ hq ↦ (hC l).mem_toFinset.mpr (right_ne_zero_of_mul hq))
    (fun _ _ _ hp ↦ (hA i).mem_toFinset.mpr (left_ne_zero_of_mul hp))
    (fun _ hp ↦ (hA i).mem_toFinset.mpr (left_ne_zero_of_mul hp))
    (fun _ _ _ hq ↦ (hC l).mem_toFinset.mpr (right_ne_zero_of_mul hq))
/-- **Left row-finite associativity**:
`(A.supportMul B).supportMul C = A.supportMul (B.supportMul C)` whenever `A` and `B` both have
finite rows (with `C` completely unrestricted). -/
theorem supportMul_assoc_of_hasFiniteRows_left [NonUnitalSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} {C : Matrix γ δ R}
    (hA : A.HasFiniteRows) (hB : B.HasFiniteRows) :
    (A.supportMul B).supportMul C = A.supportMul (B.supportMul C) := by
  ext i l
  have hQfin : (⋃ p ∈ {p : β | A i p ≠ 0}, {q : γ | B p q ≠ 0}).Finite :=
    Set.Finite.biUnion (hA i) fun p _ ↦ hB p
  refine supportMul_assoc_entry_of_finset A B C i l (hA i).toFinset hQfin.toFinset (fun q hq ↦ ?_)
    (fun _ _ _ hp ↦ (hA i).mem_toFinset.mpr (left_ne_zero_of_mul hp))
    (fun _ hp ↦ (hA i).mem_toFinset.mpr (left_ne_zero_of_mul hp))
    (fun _ hp _ hq ↦ hQfin.mem_toFinset.mpr
      (Set.mem_biUnion ((hA i).mem_toFinset.mp hp) (left_ne_zero_of_mul hq)))
  have hAB : (A.supportMul B) i q ≠ 0 := left_ne_zero_of_mul hq
  obtain ⟨p, hp⟩ : ∃ p, A i p * B p q ≠ 0 := by
    by_contra h0; push Not at h0; exact hAB (finsum_eq_zero_of_forall_eq_zero h0)
  exact hQfin.mem_toFinset.mpr
    (Set.mem_biUnion (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp))
/-- **Right column-finite associativity**:
`(A.supportMul B).supportMul C = A.supportMul (B.supportMul C)` whenever `B` and `C` both have
finite columns (with `A` completely unrestricted). -/
theorem supportMul_assoc_of_hasFiniteCols_right [NonUnitalSemiring R]
    {A : Matrix α β R} {B : Matrix β γ R} {C : Matrix γ δ R}
    (hB : B.HasFiniteCols) (hC : C.HasFiniteCols) :
    (A.supportMul B).supportMul C = A.supportMul (B.supportMul C) := by
  ext i l
  have hPfin : (⋃ q ∈ {q : γ | C q l ≠ 0}, {p : β | B p q ≠ 0}).Finite :=
    Set.Finite.biUnion (hC l) fun q _ ↦ hB q
  refine supportMul_assoc_entry_of_finset A B C i l hPfin.toFinset (hC l).toFinset
    (fun _ hq ↦ (hC l).mem_toFinset.mpr (right_ne_zero_of_mul hq))
    (fun _ hq _ hp ↦ hPfin.mem_toFinset.mpr
      (Set.mem_biUnion ((hC l).mem_toFinset.mp hq) (right_ne_zero_of_mul hp)))
    (fun p hp ↦ ?_) (fun _ _ _ hq ↦ (hC l).mem_toFinset.mpr (right_ne_zero_of_mul hq))
  have hBC : (B.supportMul C) p l ≠ 0 := right_ne_zero_of_mul hp
  obtain ⟨q, hq⟩ : ∃ q, B p q * C q l ≠ 0 := by
    by_contra h0; push Not at h0; exact hBC (finsum_eq_zero_of_forall_eq_zero h0)
  exact hPfin.mem_toFinset.mpr
    (Set.mem_biUnion (right_ne_zero_of_mul hq) (left_ne_zero_of_mul hq))

end Associativity

/-- **Sharpness of support-compatibility in `Matrix.supportMul` associativity**: there exist
semi-infinite integer matrices `A, B, C : Matrix ℕ ℕ ℤ` such that `B` has both finite rows and
finite columns and every pairwise summand support in `A.supportMul B` and `B.supportMul C` is
finite, yet `((A.supportMul B).supportMul C) 0 0 = 1` whereas
`(A.supportMul (B.supportMul C)) 0 0 = 0`. -/
theorem exists_hasFiniteRows_hasFiniteCols_supportMul_not_assoc_int : ∃ A B C : Matrix ℕ ℕ ℤ,
      B.HasFiniteRows ∧ B.HasFiniteCols ∧
      (∀ i j, {k | A i k * B k j ≠ 0}.Finite) ∧
      (∀ i j, {k | B i k * C k j ≠ 0}.Finite) ∧
      ((A.supportMul B).supportMul C) 0 0 = 1 ∧
      (A.supportMul (B.supportMul C)) 0 0 = 0 ∧
      (A.supportMul B).supportMul C ≠ A.supportMul (B.supportMul C) := by
  let A : Matrix ℕ ℕ ℤ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let B : Matrix ℕ ℕ ℤ := Matrix.of fun p q ↦
    (if p = q then (1 : ℤ) else 0) - (if p + 1 = q then 1 else 0)
  let C : Matrix ℕ ℕ ℤ := Aᵀ
  have hBrow : B.HasFiniteRows := fun p ↦ ((Set.finite_singleton p).insert (p + 1)).subset
    fun _ hq ↦ by simp only [B, of_apply, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq ⊢; omega
  have hBcol : B.HasFiniteCols := fun q ↦ ((Set.finite_singleton q).insert (q - 1)).subset
    fun _ hp ↦ by simp only [B, of_apply, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp ⊢; omega
  have hAB0 : ∀ q, (A.supportMul B) 0 q = if q = 0 then 1 else 0 := fun q ↦ by
    rcases q with _ | m
    · rw [supportMul_apply, finsum_eq_single _ 0 fun _ hk ↦ by simp [A, B, hk]]; simp [A, B]
    · have hsub : {k : ℕ | B k (m + 1) ≠ 0} ⊆ ({m, m + 1} : Finset ℕ) := fun _ hk ↦ by
        simp only [B, of_apply, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hk ⊢; omega
      rw [supportMul_apply_eq_sum_of_colSupport_subset hsub, Finset.sum_pair (by omega : m ≠ m + 1)]
      simp [A, B]
  have hBC : B.supportMul C = 0 := by
    ext p l
    have hsub : {k : ℕ | B p k ≠ 0} ⊆ ({p, p + 1} : Finset ℕ) := fun _ hk ↦ by
      simp only [B, of_apply, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hk ⊢; omega
    rw [supportMul_apply_eq_sum_of_rowSupport_subset hsub, Finset.sum_pair (by omega : p ≠ p + 1)]
    by_cases hl : l = 0 <;> simp [B, C, A, hl]
  have hLHS : ((A.supportMul B).supportMul C) 0 0 = 1 := by
    rw [supportMul_apply, finsum_eq_single _ 0 fun q hq ↦ by
      rw [hAB0 q, ite_eq_right_iff.mpr fun h ↦ False.elim (hq h), zero_mul], hAB0 0]
    simp [C, A]
  have hRHS : (A.supportMul (B.supportMul C)) 0 0 = 0 := by rw [hBC, supportMul_zero]; rfl
  refine ⟨A, B, C, hBrow, hBcol,
    fun _ j ↦ (hBcol j).subset fun _ hk ↦ right_ne_zero_of_mul hk,
    fun i _ ↦ (hBrow i).subset fun _ hk ↦ left_ne_zero_of_mul hk, hLHS, hRHS, fun hEq ↦ ?_⟩
  have h00 := congrFun (congrFun hEq 0) 0; rw [hLHS, hRHS] at h00; exact absurd h00 (by decide)

end SupportFiniteProduct

/-! ### 2. Semi-infinite matrix definitions and finite-support specialization -/

section SemiInfiniteDefs

variable {R : Type*}

/-- The semi-infinite identity matrix `ℕ → ℕ → R`. -/
@[expose] def infOne [Zero R] [One R] : ℕ → ℕ → R := (1 : Matrix ℕ ℕ R)
@[simp] theorem infOne_apply_eq [Zero R] [One R] (i : ℕ) : (infOne : ℕ → ℕ → R) i i = 1 :=
  Matrix.one_apply_eq i
@[simp] theorem infOne_apply_ne [Zero R] [One R] {i j : ℕ} (h : i ≠ j) :
    (infOne : ℕ → ℕ → R) i j = 0 :=
  Matrix.one_apply_ne h
/-- The semi-infinite diagonal matrix with diagonal entries `d : ℕ → R`. -/
@[expose] def infDiag [Zero R] (d : ℕ → R) : ℕ → ℕ → R := Matrix.diagonal d
@[simp] theorem infDiag_apply_eq [Zero R] (d : ℕ → R) (i : ℕ) : infDiag d i i = d i :=
  Matrix.diagonal_apply_eq d i
@[simp] theorem infDiag_apply_ne [Zero R] (d : ℕ → R) {i j : ℕ} (h : i ≠ j) :
    infDiag d i j = 0 :=
  Matrix.diagonal_apply_ne d h
/-- Semi-infinite matrix product via `Matrix.supportMul`, exact whenever each `(i, j)` product
sequence has finite support (in particular when the left factor is row-finite or the right factor
is column-finite). -/
@[expose] noncomputable def infMul [NonUnitalNonAssocSemiring R] (A B : ℕ → ℕ → R) : ℕ → ℕ → R :=
  supportMul A B
/-- Definitional unfolding of `Matrix.infMul` in terms of `Matrix.supportMul`. -/
theorem infMul_def [NonUnitalNonAssocSemiring R] (A B : ℕ → ℕ → R) :
    infMul A B = supportMul A B := rfl
/-- Entrywise formula for `Matrix.infMul`. -/
theorem infMul_apply [NonUnitalNonAssocSemiring R] (A B : ℕ → ℕ → R) (i j : ℕ) :
    infMul A B i j = ∑ᶠ k : ℕ, A i k * B k j := supportMul_apply A B i j
/-- Leading `N × N` principal submatrix of `A : ℕ → ℕ → R`. -/
@[expose] def leadingPrincipal (A : ℕ → ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  fun i j ↦ A i.val j.val
@[simp] theorem leadingPrincipal_apply (A : ℕ → ℕ → R) (N : ℕ) (i j : Fin N) :
    leadingPrincipal A N i j = A i.val j.val := rfl
/-- The order-`(n + 1)` leading principal truncation of `M : Matrix ℕ ℕ R`. -/
@[expose] def semiInfTrunc (M : Matrix ℕ ℕ R) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  leadingPrincipal M (n + 1)
/-- Definitional unfolding of `Matrix.semiInfTrunc`. -/
theorem semiInfTrunc_def (M : Matrix ℕ ℕ R) (n : ℕ) :
    M.semiInfTrunc n = Matrix.of fun i j ↦ M i.val j.val := rfl
/-- Entrywise formula for `Matrix.semiInfTrunc`. -/
@[simp, grind =] theorem semiInfTrunc_apply (M : Matrix ℕ ℕ R) (n : ℕ) (i j : Fin (n + 1)) :
    M.semiInfTrunc n i j = M i.val j.val := rfl
/-- Truncating the semi-infinite identity matrix gives the finite identity matrix. -/
@[simp] theorem semiInfTrunc_one [Zero R] [One R] (n : ℕ) :
    (1 : Matrix ℕ ℕ R).semiInfTrunc n = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, Fin.val_inj, hij]
/-- Truncating a semi-infinite diagonal matrix restricts its diagonal sequence. -/
@[simp] theorem semiInfTrunc_diagonal [Zero R] (d : ℕ → R) (n : ℕ) :
    (diagonal d).semiInfTrunc n = diagonal fun i : Fin (n + 1) ↦ d i.val := by
  ext i j; by_cases hij : i = j <;> simp [Fin.val_inj, hij]
/-- Truncation commutes with transposition. -/
@[simp] theorem semiInfTrunc_transpose (M : Matrix ℕ ℕ R) (n : ℕ) :
    Mᵀ.semiInfTrunc n = (M.semiInfTrunc n)ᵀ := rfl
/-- Two semi-infinite matrices over `ℕ` are equal iff all their finite leading truncations
agree. -/
theorem ext_iff_forall_semiInfTrunc_eq {A B : Matrix ℕ ℕ R} :
    A = B ↔ ∀ n, A.semiInfTrunc n = B.semiInfTrunc n :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Matrix.ext fun i j ↦
    congrFun (congrFun (h (max i j)) ⟨i, by omega⟩) ⟨j, by omega⟩⟩
/-- `A : ℕ → ℕ → R` is *row-bounded* if every row vanishes past some finite column index. -/
@[expose] def IsInfRowBounded [Zero R] (A : ℕ → ℕ → R) : Prop :=
  ∀ i : ℕ, ∃ B : ℕ, ∀ k : ℕ, B ≤ k → A i k = 0
/-- `B : ℕ → ℕ → R` is *column-bounded* if every column vanishes past some finite row index. -/
@[expose] def IsInfColBounded [Zero R] (B : ℕ → ℕ → R) : Prop :=
  ∀ j : ℕ, ∃ C : ℕ, ∀ k : ℕ, C ≤ k → B k j = 0
/-- Equivalence between `Matrix.IsInfRowBounded` and `Matrix.HasFiniteRows` on `ℕ → ℕ → R`. -/
theorem isInfRowBounded_iff_hasFiniteRows [Zero R] (A : ℕ → ℕ → R) :
    IsInfRowBounded A ↔ HasFiniteRows (A : Matrix ℕ ℕ R) :=
  ⟨fun h i ↦ let ⟨B, hB⟩ := h i; (Finset.range B).finite_toSet.subset fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hle; exact hk (hB k hle),
  fun h i ↦ ⟨(h i).toFinset.sup id + 1, fun k hk ↦ by
    by_contra hne
    have hle := Finset.le_sup (f := id) ((h i).mem_toFinset.mpr hne)
    dsimp only [id_eq] at hle; omega⟩⟩
/-- Equivalence between `Matrix.IsInfColBounded` and `Matrix.HasFiniteCols` on `ℕ → ℕ → R`. -/
theorem isInfColBounded_iff_hasFiniteCols [Zero R] (B : ℕ → ℕ → R) :
    IsInfColBounded B ↔ HasFiniteCols (B : Matrix ℕ ℕ R) :=
  ⟨fun h j ↦ let ⟨C, hC⟩ := h j; (Finset.range C).finite_toSet.subset fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hle; exact hk (hC k hle),
  fun h j ↦ ⟨(h j).toFinset.sup id + 1, fun k hk ↦ by
    by_contra hne
    have hle := Finset.le_sup (f := id) ((h j).mem_toFinset.mpr hne)
    dsimp only [id_eq] at hle; omega⟩⟩
/-- `L : ℕ → ℕ → R` is *lower triangular* if `L i j = 0` for `i < j`. -/
@[expose] def IsInfLowerTriangular [Zero R] (L : ℕ → ℕ → R) : Prop :=
  ∀ i j : ℕ, i < j → L i j = 0
/-- `U : ℕ → ℕ → R` is *upper triangular* if `U i j = 0` for `j < i`. -/
@[expose] def IsInfUpperTriangular [Zero R] (U : ℕ → ℕ → R) : Prop :=
  ∀ i j : ℕ, j < i → U i j = 0
/-- `L : ℕ → ℕ → R` is *unit lower triangular* if it is lower triangular with `1`s on the
diagonal. -/
@[expose] def IsInfUnitLowerTriangular [Zero R] [One R] (L : ℕ → ℕ → R) : Prop :=
  IsInfLowerTriangular L ∧ ∀ i : ℕ, L i i = 1
/-- `U : ℕ → ℕ → R` is *unit upper triangular* if it is upper triangular with `1`s on the
diagonal. -/
@[expose] def IsInfUnitUpperTriangular [Zero R] [One R] (U : ℕ → ℕ → R) : Prop :=
  IsInfUpperTriangular U ∧ ∀ i : ℕ, U i i = 1
/-- `L : ℕ → ℕ → R` is *lower bidiagonal* if every entry outside `i = j` and `i = j + 1`
vanishes. -/
@[expose] def IsInfLowerBidiagonal [Zero R] (L : ℕ → ℕ → R) : Prop :=
  ∀ i j : ℕ, i ≠ j ∧ i ≠ j + 1 → L i j = 0
/-- `U : ℕ → ℕ → R` is *upper bidiagonal* if every entry outside `j = i` and `j = i + 1`
vanishes. -/
@[expose] def IsInfUpperBidiagonal [Zero R] (U : ℕ → ℕ → R) : Prop :=
  ∀ i j : ℕ, j ≠ i ∧ j ≠ i + 1 → U i j = 0
/-- `L : ℕ → ℕ → R` is *unit lower bidiagonal* if it is lower bidiagonal with `1`s on the
diagonal. -/
@[expose] def IsInfUnitLowerBidiagonal [Zero R] [One R] (L : ℕ → ℕ → R) : Prop :=
  IsInfLowerBidiagonal L ∧ ∀ i : ℕ, L i i = 1
/-- `U : ℕ → ℕ → R` is *unit upper bidiagonal* if it is upper bidiagonal with `1`s on the
diagonal. -/
@[expose] def IsInfUnitUpperBidiagonal [Zero R] [One R] (U : ℕ → ℕ → R) : Prop :=
  IsInfUpperBidiagonal U ∧ ∀ i : ℕ, U i i = 1
/-- `T : ℕ → ℕ → R` is *(p, q)-banded* (at most `p` subdiagonals and `q` superdiagonals) if
`T i j = 0` whenever `j + p < i` or `i + q < j`. -/
@[expose] def IsInfBanded [Zero R] (p q : ℕ) (T : ℕ → ℕ → R) : Prop :=
  ∀ i j : ℕ, j + p < i ∨ i + q < j → T i j = 0
theorem IsInfLowerTriangular.isInfRowBounded [Zero R] {L : ℕ → ℕ → R}
    (hL : IsInfLowerTriangular L) : IsInfRowBounded L :=
  fun i ↦ ⟨i + 1, fun k hk ↦ hL i k (by omega)⟩
theorem IsInfUpperTriangular.isInfColBounded [Zero R] {U : ℕ → ℕ → R}
    (hU : IsInfUpperTriangular U) : IsInfColBounded U :=
  fun j ↦ ⟨j + 1, fun k hk ↦ hU k j (by omega)⟩
theorem IsInfLowerBidiagonal.isInfLowerTriangular [Zero R] {L : ℕ → ℕ → R}
    (hL : IsInfLowerBidiagonal L) : IsInfLowerTriangular L :=
  fun i j hij ↦ hL i j ⟨by omega, by omega⟩
theorem IsInfUpperBidiagonal.isInfUpperTriangular [Zero R] {U : ℕ → ℕ → R}
    (hU : IsInfUpperBidiagonal U) : IsInfUpperTriangular U :=
  fun i j hij ↦ hU i j ⟨by omega, by omega⟩
theorem IsInfUnitLowerBidiagonal.isInfUnitLowerTriangular [Zero R] [One R] {L : ℕ → ℕ → R}
    (hL : IsInfUnitLowerBidiagonal L) : IsInfUnitLowerTriangular L :=
  ⟨hL.1.isInfLowerTriangular, hL.2⟩
theorem IsInfUnitUpperBidiagonal.isInfUnitUpperTriangular [Zero R] [One R] {U : ℕ → ℕ → R}
    (hU : IsInfUnitUpperBidiagonal U) : IsInfUnitUpperTriangular U :=
  ⟨hU.1.isInfUpperTriangular, hU.2⟩
theorem isInfLowerBidiagonal_iff_isInfBanded [Zero R] (L : ℕ → ℕ → R) :
    IsInfLowerBidiagonal L ↔ IsInfBanded 1 0 L :=
  ⟨fun hL i j hij ↦ hL i j ⟨by omega, by omega⟩, fun hB i j hij ↦ hB i j (by omega)⟩
theorem isInfUpperBidiagonal_iff_isInfBanded [Zero R] (U : ℕ → ℕ → R) :
    IsInfUpperBidiagonal U ↔ IsInfBanded 0 1 U :=
  ⟨fun hU i j hij ↦ hU i j ⟨by omega, by omega⟩, fun hB i j hij ↦ hB i j (by omega)⟩
theorem isInfDiag_isInfLowerTriangular [Zero R] (d : ℕ → R) :
    IsInfLowerTriangular (infDiag d) := fun _ _ hij ↦ infDiag_apply_ne d (by omega)
theorem isInfDiag_isInfUpperTriangular [Zero R] (d : ℕ → R) :
    IsInfUpperTriangular (infDiag d) := fun _ _ hij ↦ infDiag_apply_ne d (by omega)

end SemiInfiniteDefs

/-! ### 3. Finite-sum reductions and associativity for `infMul` -/

section SemiInfiniteAlgebra

open Finset

variable {R : Type*}

/-- Reduction of `infMul` to a finite sum when row `i` of the left factor vanishes from `M`. -/
theorem infMul_eq_sum_range_of_row_bound [NonUnitalNonAssocSemiring R]
    {A B : ℕ → ℕ → R} {i j M : ℕ} (hA : ∀ k, M ≤ k → A i k = 0) :
    infMul A B i j = ∑ k ∈ range M, A i k * B k j :=
  supportMul_apply_eq_sum_of_rowSupport_subset fun k hk ↦ by
    rw [mem_coe, mem_range]; by_contra! hle; exact hk (hA k hle)
/-- Reduction of `infMul` to a finite sum when column `j` of the right factor vanishes from `M`. -/
theorem infMul_eq_sum_range_of_col_bound [NonUnitalNonAssocSemiring R]
    {A B : ℕ → ℕ → R} {i j M : ℕ} (hB : ∀ k, M ≤ k → B k j = 0) :
    infMul A B i j = ∑ k ∈ range M, A i k * B k j :=
  supportMul_apply_eq_sum_of_colSupport_subset fun k hk ↦ by
    rw [mem_coe, mem_range]; by_contra! hle; exact hk (hB k hle)
/-- Finite-sum formula for `infMul L B` when `L` is lower triangular. -/
theorem infMul_eq_sum_of_lower [NonUnitalNonAssocSemiring R]
    {L : ℕ → ℕ → R} (hL : IsInfLowerTriangular L) (B : ℕ → ℕ → R) (i j : ℕ) :
    infMul L B i j = ∑ k ∈ range (i + 1), L i k * B k j :=
  infMul_eq_sum_range_of_row_bound fun k hk ↦ hL i k (by omega)
/-- Finite-sum formula for `infMul A U` when `U` is upper triangular. -/
theorem infMul_eq_sum_of_upper [NonUnitalNonAssocSemiring R]
    (A : ℕ → ℕ → R) {U : ℕ → ℕ → R} (hU : IsInfUpperTriangular U) (i j : ℕ) :
    infMul A U i j = ∑ k ∈ range (j + 1), A i k * U k j :=
  infMul_eq_sum_range_of_col_bound fun k hk ↦ hU k j (by omega)
@[simp] theorem infOne_infMul [NonAssocSemiring R] (A : ℕ → ℕ → R) :
    infMul infOne A = A :=
  one_supportMul A
@[simp] theorem infMul_infOne [NonAssocSemiring R] (A : ℕ → ℕ → R) :
    infMul A infOne = A :=
  supportMul_one A
@[simp] theorem infDiag_infMul [NonAssocSemiring R] (d : ℕ → R) (A : ℕ → ℕ → R) (i j : ℕ) :
    infMul (infDiag d) A i j = d i * A i j :=
  diagonal_supportMul_apply d A i j
@[simp] theorem infMul_infDiag [NonAssocSemiring R] (A : ℕ → ℕ → R) (d : ℕ → R) (i j : ℕ) :
    infMul A (infDiag d) i j = A i j * d j :=
  supportMul_diagonal_apply A d i j
theorem IsInfRowBounded.infMul [NonUnitalNonAssocSemiring R] {A B : ℕ → ℕ → R}
    (hA : IsInfRowBounded A) (hB : IsInfRowBounded B) : IsInfRowBounded (infMul A B) :=
  (isInfRowBounded_iff_hasFiniteRows _).mpr
    (((isInfRowBounded_iff_hasFiniteRows A).mp hA).supportMul
      ((isInfRowBounded_iff_hasFiniteRows B).mp hB))
theorem IsInfColBounded.infMul [NonUnitalNonAssocSemiring R] {A B : ℕ → ℕ → R}
    (hA : IsInfColBounded A) (hB : IsInfColBounded B) : IsInfColBounded (infMul A B) :=
  (isInfColBounded_iff_hasFiniteCols _).mpr
    (((isInfColBounded_iff_hasFiniteCols A).mp hA).supportMul
      ((isInfColBounded_iff_hasFiniteCols B).mp hB))
/-- Associativity of `infMul` when `A` and `B` are row-bounded. -/
theorem infMul_assoc_of_row_bounded [Semiring R] {A B : ℕ → ℕ → R}
    (hA : IsInfRowBounded A) (hB : IsInfRowBounded B) (C : ℕ → ℕ → R) :
    infMul (infMul A B) C = infMul A (infMul B C) :=
  supportMul_assoc_of_hasFiniteRows_left ((isInfRowBounded_iff_hasFiniteRows A).mp hA)
    ((isInfRowBounded_iff_hasFiniteRows B).mp hB)
/-- Associativity of `infMul` when `B` and `C` are column-bounded. -/
theorem infMul_assoc_of_col_bounded [Semiring R] (A : ℕ → ℕ → R) {B C : ℕ → ℕ → R}
    (hB : IsInfColBounded B) (hC : IsInfColBounded C) :
    infMul (infMul A B) C = infMul A (infMul B C) :=
  supportMul_assoc_of_hasFiniteCols_right ((isInfColBounded_iff_hasFiniteCols B).mp hB)
    ((isInfColBounded_iff_hasFiniteCols C).mp hC)
/-- Associativity of `infMul` when `A` is row-bounded and `C` is column-bounded (for example
`L * M * U` with lower triangular `L` and upper triangular `U`). -/
theorem infMul_assoc_of_row_col_bounded [Semiring R] {A : ℕ → ℕ → R}
    (hA : IsInfRowBounded A) (B : ℕ → ℕ → R) {C : ℕ → ℕ → R} (hC : IsInfColBounded C) :
    infMul (infMul A B) C = infMul A (infMul B C) :=
  supportMul_assoc_of_hasFiniteRows_hasFiniteCols ((isInfRowBounded_iff_hasFiniteRows A).mp hA)
    ((isInfColBounded_iff_hasFiniteCols C).mp hC)
/-- Leading principal submatrix of `infMul L B` when `L` is lower triangular. -/
theorem leadingPrincipal_infMul_of_lower [Semiring R] {L : ℕ → ℕ → R}
    (hL : IsInfLowerTriangular L) (B : ℕ → ℕ → R) (N : ℕ) :
    leadingPrincipal (infMul L B) N = leadingPrincipal L N * leadingPrincipal B N := by
  ext i j
  simp only [leadingPrincipal_apply, Matrix.mul_apply,
    sum_fin_eq_sum_range (fun k : Fin N ↦ L i.val k.val * B k.val j.val)]
  have hsub : range (i.val + 1) ⊆ range N := range_mono (Nat.succ_le_of_lt i.isLt)
  rw [infMul_eq_sum_of_lower hL, ← sum_subset hsub]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    have hkN : k < N := by omega
    simp [hkN]
  · intro k hk hknot
    rw [mem_range] at hk hknot; simp [hk, hL i.val k (by omega)]
/-- Leading principal submatrix of `infMul A U` when `U` is upper triangular. -/
theorem leadingPrincipal_infMul_of_upper [Semiring R] (A : ℕ → ℕ → R)
    {U : ℕ → ℕ → R} (hU : IsInfUpperTriangular U) (N : ℕ) :
    leadingPrincipal (infMul A U) N = leadingPrincipal A N * leadingPrincipal U N := by
  ext i j
  simp only [leadingPrincipal_apply, Matrix.mul_apply,
    sum_fin_eq_sum_range (fun k : Fin N ↦ A i.val k.val * U k.val j.val)]
  have hsub : range (j.val + 1) ⊆ range N := range_mono (Nat.succ_le_of_lt j.isLt)
  rw [infMul_eq_sum_of_upper A hU, ← sum_subset hsub]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    have hkN : k < N := by omega
    simp [hkN]
  · intro k hk hknot
    rw [mem_range] at hk hknot; simp [hk, hU k j.val (by omega)]

end SemiInfiniteAlgebra

/-! ### 4. Triangular closure properties and explicit triangular inverses -/

section TriangularInverses

open Finset

variable {R : Type*}

/-- Product of two lower triangular semi-infinite matrices is lower triangular. -/
theorem IsInfLowerTriangular.infMul [Semiring R] {L₁ L₂ : ℕ → ℕ → R}
    (h₁ : IsInfLowerTriangular L₁) (h₂ : IsInfLowerTriangular L₂) :
    IsInfLowerTriangular (Matrix.infMul L₁ L₂) := by
  intro i j hij
  rw [infMul_eq_sum_of_lower h₁]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [mem_range] at hk; rw [h₂ k j (by omega), mul_zero]
/-- Product of two upper triangular semi-infinite matrices is upper triangular. -/
theorem IsInfUpperTriangular.infMul [Semiring R] {U₁ U₂ : ℕ → ℕ → R}
    (h₁ : IsInfUpperTriangular U₁) (h₂ : IsInfUpperTriangular U₂) :
    IsInfUpperTriangular (Matrix.infMul U₁ U₂) := by
  intro i j hij
  rw [infMul_eq_sum_of_upper U₁ h₂]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [mem_range] at hk; rw [h₁ i k (by omega), zero_mul]
@[simp] theorem IsInfLowerTriangular.infMul_diag [Semiring R] {L₁ L₂ : ℕ → ℕ → R}
    (h₁ : IsInfLowerTriangular L₁) (h₂ : IsInfLowerTriangular L₂) (i : ℕ) :
    Matrix.infMul L₁ L₂ i i = L₁ i i * L₂ i i := by
  rw [infMul_eq_sum_of_lower h₁, sum_eq_single i]
  · intro k hk hki; rw [mem_range] at hk; rw [h₂ k i (by omega), mul_zero]
  · intro hi; simp at hi
@[simp] theorem IsInfUpperTriangular.infMul_diag [Semiring R] {U₁ U₂ : ℕ → ℕ → R}
    (h₁ : IsInfUpperTriangular U₁) (h₂ : IsInfUpperTriangular U₂) (i : ℕ) :
    Matrix.infMul U₁ U₂ i i = U₁ i i * U₂ i i := by
  rw [infMul_eq_sum_of_upper U₁ h₂, sum_eq_single i]
  · intro k hk hki; rw [mem_range] at hk; rw [h₁ i k (by omega), zero_mul]
  · intro hi; simp at hi
/-- Product of two unit lower triangular semi-infinite matrices is unit lower triangular. -/
theorem IsInfUnitLowerTriangular.infMul [Semiring R] {L₁ L₂ : ℕ → ℕ → R}
    (h₁ : IsInfUnitLowerTriangular L₁) (h₂ : IsInfUnitLowerTriangular L₂) :
    IsInfUnitLowerTriangular (Matrix.infMul L₁ L₂) :=
  ⟨h₁.1.infMul h₂.1, fun i ↦ by rw [h₁.1.infMul_diag h₂.1, h₁.2, h₂.2, mul_one]⟩
/-- Product of two unit upper triangular semi-infinite matrices is unit upper triangular. -/
theorem IsInfUnitUpperTriangular.infMul [Semiring R] {U₁ U₂ : ℕ → ℕ → R}
    (h₁ : IsInfUnitUpperTriangular U₁) (h₂ : IsInfUnitUpperTriangular U₂) :
    IsInfUnitUpperTriangular (Matrix.infMul U₁ U₂) :=
  ⟨h₁.1.infMul h₂.1, fun i ↦ by rw [h₁.1.infMul_diag h₂.1, h₁.2, h₂.2, mul_one]⟩
private lemma sum_range_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ range b, f k = (∑ k ∈ range a, f k) + ∑ k ∈ Ico a b, f k := by
  simp only [range_eq_Ico]
  rw [← sum_union (disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [mem_Ico] at hx1 hx2; omega),
    Ico_union_Ico_eq_Ico (Nat.zero_le a) hab]
/-- Recursive two-sided inverse of a lower triangular semi-infinite matrix `L : ℕ → ℕ → K` over a
division ring `K` with nonzero diagonal entries. -/
noncomputable def infLowerInv {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) (i j : ℕ) : K :=
  if i < j then 0
  else if i = j then (L i i)⁻¹
  else -(L i i)⁻¹ * ∑ k ∈ (Ico j i).attach, L i k.val * infLowerInv L k.val j
termination_by i
decreasing_by
  exact (mem_Ico.mp k.property).2
theorem infLowerInv_of_lt {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) {i j : ℕ} (h : i < j) :
    infLowerInv L i j = 0 := by
  rw [infLowerInv]; simp only [h, ↓reduceIte]
theorem infLowerInv_isInfLowerTriangular {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) :
    IsInfLowerTriangular (infLowerInv L) :=
  fun _ _ h ↦ infLowerInv_of_lt L h
@[simp] theorem infLowerInv_diag {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) (i : ℕ) :
    infLowerInv L i i = (L i i)⁻¹ := by
  rw [infLowerInv]; simp only [lt_irrefl i, ↓reduceIte]
theorem infLowerInv_of_gt {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) {i j : ℕ} (h : j < i) :
    infLowerInv L i j = -(L i i)⁻¹ * ∑ k ∈ Ico j i, L i k * infLowerInv L k j := by
  rw [infLowerInv]
  simp only [show ¬ i < j by omega, show ¬ i = j by omega, ↓reduceIte,
    sum_attach (Ico j i) (fun k ↦ L i k * infLowerInv L k j)]
/-- Right inverse identity `L * L⁻¹ = I` for lower triangular matrices with nonzero diagonal. -/
theorem infMul_infLowerInv {K : Type*} [DivisionRing K] {L : ℕ → ℕ → K}
    (hL : IsInfLowerTriangular L) (hdiag : ∀ i, L i i ≠ 0) :
    Matrix.infMul L (infLowerInv L) = infOne := by
  ext i j
  rw [infMul_eq_sum_of_lower hL]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [infOne_apply_ne hij.ne]
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range] at hk; rw [infLowerInv_of_lt L (by omega), mul_zero]
  · rw [infOne_apply_eq, sum_eq_single i]
    · rw [infLowerInv_diag, mul_inv_cancel₀ (hdiag i)]
    · intro k hk hki; rw [mem_range] at hk; rw [infLowerInv_of_lt L (by omega), mul_zero]
    · intro hi; simp at hi
  · rw [infOne_apply_ne hij.ne', sum_range_succ, sum_range_split _ hij.le]
    have hzero : ∑ k ∈ range j, L i k * infLowerInv L k j = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      rw [mem_range] at hk; rw [infLowerInv_of_lt L hk, mul_zero]
    rw [hzero, zero_add, infLowerInv_of_gt L hij, neg_mul, mul_neg, ← mul_assoc,
      mul_inv_cancel₀ (hdiag i), one_mul, add_neg_cancel]
/-- Involution `(L⁻¹)⁻¹ = L` for lower triangular matrices with nonzero diagonal. -/
theorem infLowerInv_infLowerInv {K : Type*} [DivisionRing K] {L : ℕ → ℕ → K}
    (hL : IsInfLowerTriangular L) (hdiag : ∀ i, L i i ≠ 0) :
    infLowerInv (infLowerInv L) = L := by
  have h1 := infMul_infLowerInv hL hdiag
  have h2 := infMul_infLowerInv (infLowerInv_isInfLowerTriangular L)
    (fun i ↦ by rw [infLowerInv_diag]; exact inv_ne_zero (hdiag i))
  calc
    infLowerInv (infLowerInv L)
      = Matrix.infMul infOne (infLowerInv (infLowerInv L)) := (infOne_infMul _).symm
    _ = Matrix.infMul (Matrix.infMul L (infLowerInv L)) (infLowerInv (infLowerInv L)) := by rw [h1]
    _ = Matrix.infMul L (Matrix.infMul (infLowerInv L) (infLowerInv (infLowerInv L))) :=
        infMul_assoc_of_row_bounded hL.isInfRowBounded
          (infLowerInv_isInfLowerTriangular L).isInfRowBounded _
    _ = Matrix.infMul L infOne := by rw [h2]
    _ = L := infMul_infOne L
/-- Left inverse identity `L⁻¹ * L = I` for lower triangular matrices with nonzero diagonal. -/
theorem infLowerInv_infMul {K : Type*} [DivisionRing K] {L : ℕ → ℕ → K}
    (hL : IsInfLowerTriangular L) (hdiag : ∀ i, L i i ≠ 0) :
    Matrix.infMul (infLowerInv L) L = infOne := by
  have h2 := infMul_infLowerInv (infLowerInv_isInfLowerTriangular L)
    (fun i ↦ by rw [infLowerInv_diag]; exact inv_ne_zero (hdiag i))
  rwa [infLowerInv_infLowerInv hL hdiag] at h2
theorem IsInfUnitLowerTriangular.infLowerInv {K : Type*} [DivisionRing K] {L : ℕ → ℕ → K}
    (hL : IsInfUnitLowerTriangular L) : IsInfUnitLowerTriangular (infLowerInv L) :=
  ⟨infLowerInv_isInfLowerTriangular L, fun i ↦ by rw [infLowerInv_diag, hL.2, inv_one]⟩
theorem IsInfUnitLowerTriangular.infLowerInv_subdiag {K : Type*} [DivisionRing K] {L : ℕ → ℕ → K}
    (hL : IsInfUnitLowerTriangular L) (n : ℕ) :
    Matrix.infLowerInv L (n + 1) n = -L (n + 1) n := by
  rw [infLowerInv_of_gt L (Nat.lt_succ_self n), hL.2, inv_one,
    Nat.Ico_succ_singleton, sum_singleton, infLowerInv_diag, hL.2, inv_one, mul_one,
    neg_mul, one_mul]
/-- Recursive two-sided inverse of an upper triangular semi-infinite matrix `U : ℕ → ℕ → K` over a
division ring `K` with nonzero diagonal entries. -/
noncomputable def infUpperInv {K : Type*} [DivisionRing K] (U : ℕ → ℕ → K) (i j : ℕ) : K :=
  if j < i then 0
  else if i = j then (U j j)⁻¹
  else -(∑ k ∈ (Ico i j).attach, infUpperInv U i k.val * U k.val j) * (U j j)⁻¹
termination_by j
decreasing_by
  exact (mem_Ico.mp k.property).2
theorem infUpperInv_of_gt {K : Type*} [DivisionRing K] (U : ℕ → ℕ → K) {i j : ℕ} (h : j < i) :
    infUpperInv U i j = 0 := by
  rw [infUpperInv]; simp only [h, ↓reduceIte]
theorem infUpperInv_isInfUpperTriangular {K : Type*} [DivisionRing K] (U : ℕ → ℕ → K) :
    IsInfUpperTriangular (infUpperInv U) :=
  fun _ _ h ↦ infUpperInv_of_gt U h
@[simp] theorem infUpperInv_diag {K : Type*} [DivisionRing K] (U : ℕ → ℕ → K) (i : ℕ) :
    infUpperInv U i i = (U i i)⁻¹ := by
  rw [infUpperInv]; simp only [lt_irrefl i, ↓reduceIte]
theorem infUpperInv_of_lt {K : Type*} [DivisionRing K] (U : ℕ → ℕ → K) {i j : ℕ} (h : i < j) :
    infUpperInv U i j = -(∑ k ∈ Ico i j, infUpperInv U i k * U k j) * (U j j)⁻¹ := by
  rw [infUpperInv]
  simp only [show ¬ j < i by omega, show ¬ i = j by omega, ↓reduceIte,
    sum_attach (Ico i j) (fun k ↦ infUpperInv U i k * U k j)]
/-- Left inverse identity `U⁻¹ * U = I` for upper triangular matrices with nonzero diagonal. -/
theorem infUpperInv_infMul {K : Type*} [DivisionRing K] {U : ℕ → ℕ → K}
    (hU : IsInfUpperTriangular U) (hdiag : ∀ i, U i i ≠ 0) :
    Matrix.infMul (infUpperInv U) U = infOne := by
  ext i j
  rw [infMul_eq_sum_of_upper _ hU]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [infOne_apply_ne hij.ne, sum_range_succ, sum_range_split _ hij.le]
    have hzero : ∑ k ∈ range i, infUpperInv U i k * U k j = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      rw [mem_range] at hk; rw [infUpperInv_of_gt U hk, zero_mul]
    rw [hzero, zero_add, infUpperInv_of_lt U hij, mul_assoc,
      inv_mul_cancel₀ (hdiag j), mul_one, add_neg_cancel]
  · rw [infOne_apply_eq, sum_eq_single i]
    · rw [infUpperInv_diag, inv_mul_cancel₀ (hdiag i)]
    · intro k hk hki; rw [mem_range] at hk; rw [infUpperInv_of_gt U (by omega), zero_mul]
    · intro hi; simp at hi
  · rw [infOne_apply_ne hij.ne']
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range] at hk; rw [infUpperInv_of_gt U (by omega), zero_mul]
/-- Involution `(U⁻¹)⁻¹ = U` for upper triangular matrices with nonzero diagonal. -/
theorem infUpperInv_infUpperInv {K : Type*} [DivisionRing K] {U : ℕ → ℕ → K}
    (hU : IsInfUpperTriangular U) (hdiag : ∀ i, U i i ≠ 0) :
    infUpperInv (infUpperInv U) = U := by
  have h1 := infUpperInv_infMul hU hdiag
  have h2 := infUpperInv_infMul (infUpperInv_isInfUpperTriangular U)
    (fun i ↦ by rw [infUpperInv_diag]; exact inv_ne_zero (hdiag i))
  calc
    infUpperInv (infUpperInv U)
      = Matrix.infMul (infUpperInv (infUpperInv U)) infOne := (infMul_infOne _).symm
    _ = Matrix.infMul (infUpperInv (infUpperInv U)) (Matrix.infMul (infUpperInv U) U) := by rw [h1]
    _ = Matrix.infMul (Matrix.infMul (infUpperInv (infUpperInv U)) (infUpperInv U)) U :=
        (infMul_assoc_of_col_bounded _ (infUpperInv_isInfUpperTriangular U).isInfColBounded
          hU.isInfColBounded).symm
    _ = Matrix.infMul infOne U := by rw [h2]
    _ = U := infOne_infMul U
/-- Right inverse identity `U * U⁻¹ = I` for upper triangular matrices with nonzero diagonal. -/
theorem infMul_infUpperInv {K : Type*} [DivisionRing K] {U : ℕ → ℕ → K}
    (hU : IsInfUpperTriangular U) (hdiag : ∀ i, U i i ≠ 0) :
    Matrix.infMul U (infUpperInv U) = infOne := by
  have h2 := infUpperInv_infMul (infUpperInv_isInfUpperTriangular U)
    (fun i ↦ by rw [infUpperInv_diag]; exact inv_ne_zero (hdiag i))
  rwa [infUpperInv_infUpperInv hU hdiag] at h2
theorem IsInfUnitUpperTriangular.infUpperInv {K : Type*} [DivisionRing K] {U : ℕ → ℕ → K}
    (hU : IsInfUnitUpperTriangular U) : IsInfUnitUpperTriangular (infUpperInv U) :=
  ⟨infUpperInv_isInfUpperTriangular U, fun i ↦ by rw [infUpperInv_diag, hU.2, inv_one]⟩
theorem IsInfUnitUpperTriangular.infUpperInv_superdiag {K : Type*} [DivisionRing K] {U : ℕ → ℕ → K}
    (hU : IsInfUnitUpperTriangular U) (n : ℕ) :
    Matrix.infUpperInv U n (n + 1) = -U n (n + 1) := by
  rw [infUpperInv_of_lt U (Nat.lt_succ_self n), hU.2, inv_one,
    Nat.Ico_succ_singleton, sum_singleton, infUpperInv_diag, hU.2, inv_one, one_mul, mul_one]

end TriangularInverses

/-! ### 5. Gauss–Borel factorization over a field -/

section GaussBorel

open Finset

variable {K : Type*} [Field K]

/-- A semi-infinite matrix `M : ℕ → ℕ → K` admits a *Gauss–Borel factorization* if every leading
`N × N` principal submatrix is nonsingular. -/
@[expose] def HasGaussBorel (M : ℕ → ℕ → K) : Prop :=
  ∀ N : ℕ, (leadingPrincipal M N).det ≠ 0
private lemma existsUnique_unitriangular_gaussBorel_inv {M : ℕ → ℕ → K} (hM : HasGaussBorel M) :
    ∃! triple : (ℕ → ℕ → K) × (ℕ → K) × (ℕ → ℕ → K),
      IsInfUnitLowerTriangular triple.1 ∧ (∀ i, triple.2.1 i ≠ 0) ∧
      IsInfUnitUpperTriangular triple.2.2 ∧
      M = infMul (infMul triple.1 (infDiag triple.2.1)) triple.2.2 := by
  have hex (n : ℕ) : ∃ p : Matrix (Fin (n + 1)) (Fin (n + 1)) K ×
      (Fin (n + 1) → K) × Matrix (Fin (n + 1)) (Fin (n + 1)) K,
      (leadingPrincipal M (n + 1)).IsGaussBorel p.1 p.2.1 p.2.2 := by
    obtain ⟨L, d, U, hGB⟩ :=
      (exists_isGaussBorel_iff_forall_fin_isUnit_leadingPrincipalMinor
        (leadingPrincipal M (n + 1))).mpr fun k ↦ by
          rw [leadingPrincipalMinor_def, isUnit_iff_ne_zero]
          have hsub : (leadingPrincipal M (n + 1)).leadingPrincipalSubmatrix
              (Nat.succ_le_of_lt k.isLt) = leadingPrincipal M (k.val + 1) := by
            ext i j; rfl
          rw [hsub]
          exact hM (k.val + 1)
    exact ⟨⟨L, d, U⟩, hGB⟩
  choose p hp using hex
  have hcoh {m n : ℕ} (hmn : m ≤ n) :
      (p n).1.leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1) = (p m).1 ∧
      (fun i : Fin (m + 1) ↦
        (p n).2.1 (Fin.castLE (Nat.add_le_add_right hmn 1) i)) = (p m).2.1 ∧
      (p n).2.2.leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1) = (p m).2.2 := by
    have hm := (hp n).leadingPrincipalSubmatrix (Nat.add_le_add_right hmn 1)
    have hsub : (leadingPrincipal M (n + 1)).leadingPrincipalSubmatrix
        (Nat.add_le_add_right hmn 1) = leadingPrincipal M (m + 1) := by
      ext i j; rfl
    rw [hsub] at hm
    exact hm.unique (hp m)
  let Linv : ℕ → ℕ → K := fun i j ↦ (p (max i j)).1 ⟨i, by omega⟩ ⟨j, by omega⟩
  let d : ℕ → K := fun i ↦ (p i).2.1 ⟨i, by omega⟩
  let Uinv : ℕ → ℕ → K := fun i j ↦ (p (max i j)).2.2 ⟨i, by omega⟩ ⟨j, by omega⟩
  have hLinv_eval : ∀ (n : ℕ) (i j : Fin (n + 1)), Linv i.val j.val = (p n).1 i j := fun n i j ↦ by
    have h := congrFun (congrFun (hcoh (show max i.val j.val ≤ n by omega)).1
      ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
    simpa [leadingPrincipalSubmatrix_apply] using h.symm
  have hd_eval : ∀ (n : ℕ) (i : Fin (n + 1)), d i.val = (p n).2.1 i := fun n i ↦ by
    have h := congrFun (hcoh (show i.val ≤ n by omega)).2.1 ⟨i.val, by omega⟩
    simpa using h.symm
  have hUinv_eval : ∀ (n : ℕ) (i j : Fin (n + 1)), Uinv i.val j.val = (p n).2.2 i j :=
      fun n i j ↦ by
    have h := congrFun (congrFun (hcoh (show max i.val j.val ≤ n by omega)).2.2
      ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
    simpa [leadingPrincipalSubmatrix_apply] using h.symm
  have hLinv : IsInfUnitLowerTriangular Linv :=
    ⟨fun i j hij ↦ (hp (max i j)).isUnitLowerTriangular.apply_of_lt
        (show (⟨i, by omega⟩ : Fin (max i j + 1)) < ⟨j, by omega⟩ from hij),
      fun i ↦ (hp (max i i)).isUnitLowerTriangular.apply_diag ⟨i, by omega⟩⟩
  have hd : ∀ i, d i ≠ 0 := fun i ↦ ((hp i).isUnit_diag ⟨i, by omega⟩).ne_zero
  have hUinv : IsInfUnitUpperTriangular Uinv :=
    ⟨fun i j hij ↦ (hp (max i j)).isUpperUnitriangular.apply_of_lt
        (show (⟨j, by omega⟩ : Fin (max i j + 1)) < ⟨i, by omega⟩ from hij),
      fun i ↦ (hp (max i i)).isUpperUnitriangular.apply_diag ⟨i, by omega⟩⟩
  have hfac : M = infMul (infMul Linv (infDiag d)) Uinv := by
    ext i j
    let n := max i j
    have hMN := congrFun (congrFun (hp n).eq_mul ⟨i, by omega⟩) ⟨j, by omega⟩
    have hsub : range (j + 1) ⊆ range (n + 1) := range_mono (by omega)
    rw [leadingPrincipal_apply, Matrix.mul_apply] at hMN
    simp only [Matrix.mul_diagonal, sum_fin_eq_sum_range] at hMN
    rw [hMN, infMul_eq_sum_of_upper _ hUinv.1, ← sum_subset hsub]
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_range] at hk; have hkn : k < n + 1 := by omega
      simp only [hkn, ↓reduceDIte, infMul_infDiag, hLinv_eval n ⟨i, by omega⟩ ⟨k, hkn⟩,
        hd_eval n ⟨k, hkn⟩, hUinv_eval n ⟨k, hkn⟩ ⟨j, by omega⟩]
    · intro k hkn hknot
      rw [mem_range] at hkn hknot
      simp only [hkn, ↓reduceDIte, ← hUinv_eval n ⟨k, hkn⟩ ⟨j, by omega⟩,
        hUinv.1 k j (by omega), mul_zero]
  refine ⟨⟨Linv, d, Uinv⟩, ⟨hLinv, hd, hUinv, hfac⟩, ?_⟩
  rintro ⟨L', d', U'⟩ ⟨hL', hd', hU', hfac'⟩
  have hlevel : ∀ n : ℕ,
      (fun i j : Fin (n + 1) ↦ L' i.val j.val) = (p n).1 ∧
      (fun i : Fin (n + 1) ↦ d' i.val) = (p n).2.1 ∧
      (fun i j : Fin (n + 1) ↦ U' i.val j.val) = (p n).2.2 := by
    intro n
    have hlp : leadingPrincipal M (n + 1) =
        leadingPrincipal L' (n + 1) * Matrix.diagonal (fun i : Fin (n + 1) ↦ d' i.val) *
          leadingPrincipal U' (n + 1) := by
      have h := congrArg (fun A ↦ leadingPrincipal A (n + 1)) hfac'
      rwa [leadingPrincipal_infMul_of_upper _ hU'.1 (n + 1),
        leadingPrincipal_infMul_of_lower hL'.1 _ (n + 1),
        show leadingPrincipal (infDiag d') (n + 1) =
            Matrix.diagonal (fun i : Fin (n + 1) ↦ d' i.val)
          from semiInfTrunc_diagonal d' n] at h
    have hGB' : (leadingPrincipal M (n + 1)).IsGaussBorel
        (leadingPrincipal L' (n + 1)) (fun i ↦ d' i.val) (leadingPrincipal U' (n + 1)) := by
      rw [isGaussBorel_iff]
      refine ⟨(isUnitLowerTriangular_def _).mpr
          ⟨fun i j hij ↦ hL'.1 i.val j.val (OrderDual.toDual_lt_toDual.mp hij),
            fun i ↦ hL'.2 i.val⟩,
        (isUpperUnitriangular_def _).mpr ⟨fun i j hij ↦ hU'.1 i.val j.val hij, fun i ↦ hU'.2 i.val⟩,
        fun i ↦ isUnit_iff_ne_zero.mpr (hd' i.val), hlp⟩
    exact hGB'.unique (hp n)
  ext1
  · ext i j; exact congrFun (congrFun (hlevel (max i j)).1 ⟨i, by omega⟩) ⟨j, by omega⟩
  · ext1
    · ext i; exact congrFun (hlevel i).2.1 ⟨i, by omega⟩
    · ext i j; exact congrFun (congrFun (hlevel (max i j)).2.2 ⟨i, by omega⟩) ⟨j, by omega⟩
/-- Existence and uniqueness of the unitriangular Gauss–Borel decomposition
`M = L_L⁻¹ * D * U_R⁻¹` whenever every leading principal submatrix of `M` is nonsingular. -/
theorem existsUnique_unitriangular_gaussBorel {M : ℕ → ℕ → K} (hM : HasGaussBorel M) :
    ∃! triple : (ℕ → ℕ → K) × (ℕ → K) × (ℕ → ℕ → K),
      IsInfUnitLowerTriangular triple.1 ∧ (∀ i, triple.2.1 i ≠ 0) ∧
      IsInfUnitUpperTriangular triple.2.2 ∧
      M = infMul (infMul (infLowerInv triple.1) (infDiag triple.2.1)) (infUpperInv triple.2.2) := by
  obtain ⟨⟨Linv, d, Uinv⟩, ⟨hLinv, hd, hUinv, hfac⟩, huniq⟩ :=
    existsUnique_unitriangular_gaussBorel_inv hM
  refine ⟨⟨infLowerInv Linv, d, infUpperInv Uinv⟩, ?_, ?_⟩
  · refine ⟨hLinv.infLowerInv, hd, hUinv.infUpperInv, ?_⟩
    rw [infLowerInv_infLowerInv hLinv.1 (fun i ↦ by rw [hLinv.2]; exact one_ne_zero),
      infUpperInv_infUpperInv hUinv.1 (fun i ↦ by rw [hUinv.2]; exact one_ne_zero)]
    exact hfac
  · rintro ⟨L', d', U'⟩ ⟨hL', hd', hU', hfac'⟩
    have hinv_eq := huniq ⟨infLowerInv L', d', infUpperInv U'⟩
      ⟨hL'.infLowerInv, hd', hU'.infUpperInv, hfac'⟩
    have h1 : infLowerInv L' = Linv := congr_arg Prod.fst hinv_eq
    have h3 : infUpperInv U' = Uinv := congr_arg (fun p ↦ p.2.2) hinv_eq
    ext1
    · rw [← h1, infLowerInv_infLowerInv hL'.1 (fun i ↦ by rw [hL'.2]; exact one_ne_zero)]
    · ext1
      · exact congr_arg (fun p ↦ p.2.1) hinv_eq
      · rw [← h3, infUpperInv_infUpperInv hU'.1 (fun i ↦ by rw [hU'.2]; exact one_ne_zero)]
/-- Existence of the unitriangular Gauss–Borel decomposition `M = L⁻¹ * D * U⁻¹` whenever every
leading principal submatrix of `M` is nonsingular. -/
theorem exists_unitriangular_gaussBorel {M : ℕ → ℕ → K} (hM : HasGaussBorel M) :
    ∃ (L : ℕ → ℕ → K) (d : ℕ → K) (U : ℕ → ℕ → K),
      IsInfUnitLowerTriangular L ∧
      (∀ i, d i ≠ 0) ∧
      IsInfUnitUpperTriangular U ∧
      M = infMul (infMul (infLowerInv L) (infDiag d)) (infUpperInv U) := by
  obtain ⟨⟨L, d, U⟩, hprops, _⟩ := existsUnique_unitriangular_gaussBorel hM
  exact ⟨L, d, U, hprops⟩
/-- Uniqueness of the unitriangular Gauss–Borel decomposition `M = L⁻¹ * D * U⁻¹`. -/
theorem unique_unitriangular_gaussBorel {M : ℕ → ℕ → K} (hM : HasGaussBorel M)
    {L₁ L₂ : ℕ → ℕ → K} {d₁ d₂ : ℕ → K} {U₁ U₂ : ℕ → ℕ → K}
    (hL₁ : IsInfUnitLowerTriangular L₁) (hd₁ : ∀ i, d₁ i ≠ 0) (hU₁ : IsInfUnitUpperTriangular U₁)
    (hM₁ : M = infMul (infMul (infLowerInv L₁) (infDiag d₁)) (infUpperInv U₁))
    (hL₂ : IsInfUnitLowerTriangular L₂) (hd₂ : ∀ i, d₂ i ≠ 0) (hU₂ : IsInfUnitUpperTriangular U₂)
    (hM₂ : M = infMul (infMul (infLowerInv L₂) (infDiag d₂)) (infUpperInv U₂)) :
    L₁ = L₂ ∧ d₁ = d₂ ∧ U₁ = U₂ := by
  obtain ⟨triple, _, huniq⟩ := existsUnique_unitriangular_gaussBorel hM
  have heq := (huniq ⟨L₁, d₁, U₁⟩ ⟨hL₁, hd₁, hU₁, hM₁⟩).trans
    (huniq ⟨L₂, d₂, U₂⟩ ⟨hL₂, hd₂, hU₂, hM₂⟩).symm
  exact ⟨congr_arg Prod.fst heq, congr_arg (fun p ↦ p.2.1) heq, congr_arg (fun p ↦ p.2.2) heq⟩
/-- Left normalization bridge: absorbs the invertible diagonal `D = infDiag d` into the upper
triangular factor `U_L = U * D⁻¹` so `M = L⁻¹ * U_L⁻¹` with `U_L` upper triangular with nonzero
diagonal. -/
theorem gaussBorel_left_normalization {M L U : ℕ → ℕ → K} {d : ℕ → K}
    (hd : ∀ i, d i ≠ 0) (hU : IsInfUnitUpperTriangular U)
    (hM : M = infMul (infMul (infLowerInv L) (infDiag d)) (infUpperInv U)) :
    let U_L := infMul U (infDiag fun i ↦ (d i)⁻¹)
    IsInfUpperTriangular U_L ∧ (∀ i, U_L i i ≠ 0) ∧
      M = infMul (infLowerInv L) (infUpperInv U_L) := by
  intro U_L
  have hU_L : IsInfUpperTriangular U_L := hU.1.infMul (isInfDiag_isInfUpperTriangular _)
  have hU_L_diag : ∀ i, U_L i i ≠ 0 := fun i ↦ by simp [U_L, hU.2, inv_ne_zero (hd i)]
  have h1 : infMul U_L (infMul (infDiag d) (infUpperInv U)) = infOne := by
    rw [← infMul_assoc_of_col_bounded _ (isInfDiag_isInfUpperTriangular d).isInfColBounded
      (infUpperInv_isInfUpperTriangular U).isInfColBounded,
      show infMul U_L (infDiag d) = U by ext i j; simp [U_L, mul_assoc, inv_mul_cancel₀ (hd j)],
      infMul_infUpperInv hU.1 (fun i ↦ by rw [hU.2]; exact one_ne_zero)]
  have hU_L_inv : infUpperInv U_L = infMul (infDiag d) (infUpperInv U) := by
    rw [← infMul_infOne (infUpperInv U_L), ← h1,
      ← infMul_assoc_of_col_bounded _ hU_L.isInfColBounded
        ((isInfDiag_isInfUpperTriangular d).infMul
          (infUpperInv_isInfUpperTriangular U)).isInfColBounded,
      infUpperInv_infMul hU_L hU_L_diag, infOne_infMul]
  refine ⟨hU_L, hU_L_diag, ?_⟩
  rw [hM, hU_L_inv, ← infMul_assoc_of_row_col_bounded
    (infLowerInv_isInfLowerTriangular L).isInfRowBounded (infDiag d)
    (infUpperInv_isInfUpperTriangular U).isInfColBounded]
/-- Right normalization bridge: absorbs the invertible diagonal `D = infDiag d` into the lower
triangular factor `L_R = D⁻¹ * L` so `M = L_R⁻¹ * U⁻¹` with `L_R` lower triangular with nonzero
diagonal. -/
theorem gaussBorel_right_normalization {M L U : ℕ → ℕ → K} {d : ℕ → K}
    (hL : IsInfUnitLowerTriangular L) (hd : ∀ i, d i ≠ 0)
    (hM : M = infMul (infMul (infLowerInv L) (infDiag d)) (infUpperInv U)) :
    let L_R := infMul (infDiag fun i ↦ (d i)⁻¹) L
    IsInfLowerTriangular L_R ∧ (∀ i, L_R i i ≠ 0) ∧
      M = infMul (infLowerInv L_R) (infUpperInv U) := by
  intro L_R
  have hL_R : IsInfLowerTriangular L_R := (isInfDiag_isInfLowerTriangular _).infMul hL.1
  have hL_R_diag : ∀ i, L_R i i ≠ 0 := fun i ↦ by simp [L_R, hL.2, inv_ne_zero (hd i)]
  have h1 : infMul (infMul (infLowerInv L) (infDiag d)) L_R = infOne := by
    rw [infMul_assoc_of_row_bounded (infLowerInv_isInfLowerTriangular L).isInfRowBounded
      (isInfDiag_isInfLowerTriangular d).isInfRowBounded L_R,
      show infMul (infDiag d) L_R = L by ext i j; simp [L_R, ← mul_assoc, mul_inv_cancel₀ (hd i)],
      infLowerInv_infMul hL.1 (fun i ↦ by rw [hL.2]; exact one_ne_zero)]
  have hL_R_inv : infLowerInv L_R = infMul (infLowerInv L) (infDiag d) := by
    rw [← infOne_infMul (infLowerInv L_R), ← h1,
      infMul_assoc_of_row_bounded ((infLowerInv_isInfLowerTriangular L).infMul
        (isInfDiag_isInfLowerTriangular d)).isInfRowBounded hL_R.isInfRowBounded _,
      infMul_infLowerInv hL_R hL_R_diag, infMul_infOne]
  exact ⟨hL_R, hL_R_diag, by rw [hM, hL_R_inv]⟩

end GaussBorel

/-! ### 6. Shift operators, $(p, q)$-bandedness, and bidiagonal Christoffel steps -/

section ShiftAndBidiagonal

open Finset

variable {R : Type*}

/-- Semi-infinite upper shift matrix `Λ` with `Λ i j = 1` iff `i + 1 = j`. -/
@[expose] def infShift [Zero R] [One R] : ℕ → ℕ → R := fun i j ↦ if i + 1 = j then 1 else 0
@[simp] theorem infShift_apply [Zero R] [One R] (i j : ℕ) :
    (infShift : ℕ → ℕ → R) i j = if i + 1 = j then 1 else 0 := rfl
/-- Semi-infinite lower shift matrix `Λᵀ` with `Λᵀ i j = 1` iff `i = j + 1`. -/
@[expose] def infShiftTranspose [Zero R] [One R] : ℕ → ℕ → R :=
  fun i j ↦ if i = j + 1 then 1 else 0
@[simp] theorem infShiftTranspose_apply [Zero R] [One R] (i j : ℕ) :
    (infShiftTranspose : ℕ → ℕ → R) i j = if i = j + 1 then 1 else 0 := rfl
/-- The `r`-th power `Λ^r` of the semi-infinite upper shift matrix (`Λ^r i j = 1` iff
`i + r = j`). -/
@[expose] def infShiftPow [Zero R] [One R] (r : ℕ) : ℕ → ℕ → R :=
  fun i j ↦ if i + r = j then 1 else 0
@[simp] theorem infShiftPow_apply [Zero R] [One R] (r i j : ℕ) :
    (infShiftPow r : ℕ → ℕ → R) i j = if i + r = j then 1 else 0 := rfl
/-- The `r`-th power `(Λᵀ)^r` of the semi-infinite lower shift matrix (`(Λᵀ)^r i j = 1` iff
`i = j + r`). -/
@[expose] def infShiftTransposePow [Zero R] [One R] (r : ℕ) : ℕ → ℕ → R :=
  fun i j ↦ if i = j + r then 1 else 0
@[simp] theorem infShiftTransposePow_apply [Zero R] [One R] (r i j : ℕ) :
    (infShiftTransposePow r : ℕ → ℕ → R) i j = if i = j + r then 1 else 0 := rfl
@[simp] theorem infShiftPow_zero [Zero R] [One R] :
    (infShiftPow 0 : ℕ → ℕ → R) = infOne := by
  ext i j; by_cases h : i = j <;> simp [infShiftPow, h]
@[simp] theorem infShiftTransposePow_zero [Zero R] [One R] :
    (infShiftTransposePow 0 : ℕ → ℕ → R) = infOne := by
  ext i j; by_cases h : i = j <;> simp [infShiftTransposePow, h]
@[simp] theorem infShiftPow_one [Zero R] [One R] :
    (infShiftPow 1 : ℕ → ℕ → R) = infShift := rfl
@[simp] theorem infShiftTransposePow_one [Zero R] [One R] :
    (infShiftTransposePow 1 : ℕ → ℕ → R) = infShiftTranspose := rfl
theorem infShift_isInfUpperBidiagonal [Zero R] [One R] :
    IsInfUpperBidiagonal (infShift : ℕ → ℕ → R) :=
  fun i j hij ↦ by simp [infShift, show i + 1 ≠ j by omega]
theorem infShiftTranspose_isInfLowerBidiagonal [Zero R] [One R] :
    IsInfLowerBidiagonal (infShiftTranspose : ℕ → ℕ → R) :=
  fun i j hij ↦ by simp [infShiftTranspose, show i ≠ j + 1 by omega]
theorem infShiftPow_isInfRowBounded [Zero R] [One R] (r : ℕ) :
    IsInfRowBounded (infShiftPow r : ℕ → ℕ → R) :=
  fun i ↦ ⟨i + r + 1, fun k hk ↦ by simp [infShiftPow, show i + r ≠ k by omega]⟩
theorem infShiftPow_isInfColBounded [Zero R] [One R] (r : ℕ) :
    IsInfColBounded (infShiftPow r : ℕ → ℕ → R) :=
  fun j ↦ ⟨j + 1, fun k hk ↦ by simp [infShiftPow, show k + r ≠ j by omega]⟩
theorem infShiftTransposePow_isInfRowBounded [Zero R] [One R] (r : ℕ) :
    IsInfRowBounded (infShiftTransposePow r : ℕ → ℕ → R) :=
  fun i ↦ ⟨i + 1, fun k hk ↦ by simp [infShiftTransposePow, show i ≠ k + r by omega]⟩
theorem infShiftTransposePow_isInfColBounded [Zero R] [One R] (r : ℕ) :
    IsInfColBounded (infShiftTransposePow r : ℕ → ℕ → R) :=
  fun j ↦ ⟨j + r + 1, fun k hk ↦ by simp [infShiftTransposePow, show k ≠ j + r by omega]⟩
/-- Left multiplication by `Λ^r` shifts row indices up by `r`: `(Λ^r * A)_{i, j} = A_{i + r, j}`. -/
@[simp] theorem infShiftPow_infMul [NonAssocSemiring R] (r : ℕ) (A : ℕ → ℕ → R) (i j : ℕ) :
    infMul (infShiftPow r) A i j = A (i + r) j := by
  rw [infMul_eq_sum_range_of_row_bound (M := i + r + 1)
    (fun k hk ↦ by simp [infShiftPow, show i + r ≠ k by omega]),
    sum_eq_single_of_mem (i + r) (mem_range.mpr (by omega)) (fun k _ hk ↦ by simp [hk.symm])]
  simp
/-- Left multiplication by `Λ` shifts row indices up by `1`: `(Λ * A)_{i, j} = A_{i + 1, j}`. -/
@[simp] theorem infShift_infMul [NonAssocSemiring R] (A : ℕ → ℕ → R) (i j : ℕ) :
    infMul infShift A i j = A (i + 1) j := infShiftPow_infMul 1 A i j
/-- Right multiplication by `(Λᵀ)^r` shifts column indices up by `r`:
`(A * (Λᵀ)^r)_{i, j} = A_{i, j + r}`. -/
@[simp] theorem infMul_infShiftTransposePow [NonAssocSemiring R] (A : ℕ → ℕ → R) (r i j : ℕ) :
    infMul A (infShiftTransposePow r) i j = A i (j + r) := by
  rw [infMul_eq_sum_range_of_col_bound (M := j + r + 1)
    (fun k hk ↦ by simp [infShiftTransposePow, show k ≠ j + r by omega]),
    sum_eq_single_of_mem (j + r) (mem_range.mpr (by omega)) (fun k _ hk ↦ by simp [hk])]
  simp
/-- Right multiplication by `Λᵀ` shifts column indices up by `1`:
`(A * Λᵀ)_{i, j} = A_{i, j + 1}`. -/
@[simp] theorem infMul_infShiftTranspose [NonAssocSemiring R] (A : ℕ → ℕ → R) (i j : ℕ) :
    infMul A infShiftTranspose i j = A i (j + 1) := infMul_infShiftTransposePow A 1 i j
theorem infShiftPow_succ [NonAssocSemiring R] (r : ℕ) :
    (infShiftPow (r + 1) : ℕ → ℕ → R) = infMul infShift (infShiftPow r) := by
  ext i j; simp only [infShiftPow_apply, infShift_infMul, Nat.add_assoc, Nat.add_comm 1 r]
theorem infShiftTransposePow_succ [NonAssocSemiring R] (r : ℕ) :
    (infShiftTransposePow (r + 1) : ℕ → ℕ → R) =
      infMul infShiftTranspose (infShiftTransposePow r) := by
  ext i j
  rw [infMul_eq_sum_range_of_row_bound (M := i + 1)
    (fun k hk ↦ by simp [infShiftTranspose, show i ≠ k + 1 by omega])]
  cases i with
  | zero => simp [infShiftTranspose]
  | succ i' =>
    rw [sum_eq_single_of_mem i' (mem_range.mpr (by omega))
      (fun k _ hki ↦ by simp [infShiftTranspose, hki.symm])]
    simp only [infShiftTranspose_apply, ↓reduceIte, one_mul, infShiftTransposePow_apply,
      show i' + 1 = j + (r + 1) ↔ i' = j + r by omega]
/-- If `T` simultaneously factors as `L * Λ^q * L'` (with `L, L'` lower triangular) and
`U * (Λᵀ)^p * U'` (with `U, U'` upper triangular), then `T` is `(p, q)`-banded. -/
theorem isInfBanded_of_triangular_conj [Semiring R] {p q : ℕ} {T L L' U U' : ℕ → ℕ → R}
    (hL : IsInfLowerTriangular L) (hL' : IsInfLowerTriangular L')
    (hU : IsInfUpperTriangular U) (hU' : IsInfUpperTriangular U')
    (hTL : T = infMul (infMul L (infShiftPow q)) L')
    (hTU : T = infMul (infMul U (infShiftTransposePow p)) U') : IsInfBanded p q T := by
  intro i j hij
  rcases hij with hp | hq
  · rw [hTU, infMul_eq_sum_of_upper _ hU']
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range] at hk; rw [infMul_infShiftTransposePow, hU i (k + p) (by omega), zero_mul]
  · rw [hTL]
    have hrow : ∀ k, i + q + 1 ≤ k → infMul L (infShiftPow q) i k = 0 := by
      intro k hk; rw [infMul_eq_sum_of_lower hL]
      refine sum_eq_zero fun m hm ↦ ?_
      rw [mem_range] at hm; simp [infShiftPow, show m + q ≠ k by omega]
    rw [infMul_eq_sum_range_of_row_bound hrow]
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range] at hk; rw [hL' k j (by omega), mul_zero]
/-- Diagonal conjugation `D⁻¹ * L * D` preserves unit lower bidiagonality when `∀ i, d i ≠ 0`. -/
theorem IsInfUnitLowerBidiagonal.diag_conj {K : Type*} [DivisionRing K]
    {L : ℕ → ℕ → K} (hL : IsInfUnitLowerBidiagonal L) {d : ℕ → K} (hd : ∀ i, d i ≠ 0) :
    IsInfUnitLowerBidiagonal (infMul (infDiag fun i ↦ (d i)⁻¹) (infMul L (infDiag d))) :=
  ⟨fun i j hij ↦ by simp [hL.1 i j hij], fun i ↦ by simp [hL.2 i, inv_mul_cancel₀ (hd i)]⟩
/-- Diagonal conjugation `D * U * D⁻¹` preserves unit upper bidiagonality when `∀ i, d i ≠ 0`. -/
theorem IsInfUnitUpperBidiagonal.diag_conj {K : Type*} [DivisionRing K]
    {U : ℕ → ℕ → K} (hU : IsInfUnitUpperBidiagonal U) {d : ℕ → K} (hd : ∀ i, d i ≠ 0) :
    IsInfUnitUpperBidiagonal (infMul (infDiag d) (infMul U (infDiag fun i ↦ (d i)⁻¹))) :=
  ⟨fun i j hij ↦ by simp [hU.1 i j hij], fun i ↦ by simp [hU.2 i, mul_inv_cancel₀ (hd i)]⟩
/-- Lower bidiagonal Christoffel factor `L₁ = L_L * (L_L')⁻¹` from right multiplication by `Λᵀ`. -/
noncomputable def lowerBidiagStep {K : Type*} [DivisionRing K] (L_L L_L' : ℕ → ℕ → K) :
    ℕ → ℕ → K := infMul L_L (infLowerInv L_L')
/-- Definitional unfolding of `Matrix.lowerBidiagStep`. -/
theorem lowerBidiagStep_def {K : Type*} [DivisionRing K] (L_L L_L' : ℕ → ℕ → K) :
    lowerBidiagStep L_L L_L' = infMul L_L (infLowerInv L_L') := by rfl
/-- Upper bidiagonal Christoffel factor `U₁ = (U_R')⁻¹ * U_R` from left multiplication by `Λ`. -/
noncomputable def upperBidiagStep {K : Type*} [DivisionRing K] (U_R U_R' : ℕ → ℕ → K) :
    ℕ → ℕ → K := infMul (infUpperInv U_R') U_R
/-- Definitional unfolding of `Matrix.upperBidiagStep`. -/
theorem upperBidiagStep_def {K : Type*} [DivisionRing K] (U_R U_R' : ℕ → ℕ → K) :
    upperBidiagStep U_R U_R' = infMul (infUpperInv U_R') U_R := by rfl
/-- Properties of the lower bidiagonal Christoffel step `L₁ = lowerBidiagStep L_L L_L'` for
`M * Λᵀ = (L_L')⁻¹ * (U_L')⁻¹` from `M = L_L⁻¹ * U_L⁻¹`. -/
theorem lowerBidiagStep_props {K : Type*} [Field K] {M L_L L_L' U_L U_L' : ℕ → ℕ → K}
    (hLL : IsInfUnitLowerTriangular L_L) (hLL' : IsInfUnitLowerTriangular L_L')
    (hUL' : IsInfUpperTriangular U_L') (hUL'_diag : ∀ i, U_L' i i ≠ 0)
    (hM : M = infMul (infLowerInv L_L) (infUpperInv U_L))
    (hM' : infMul M infShiftTranspose = infMul (infLowerInv L_L') (infUpperInv U_L')) :
    let L₁ := lowerBidiagStep L_L L_L'
    IsInfUnitLowerBidiagonal L₁ ∧
    infMul (infUpperInv U_L) infShiftTranspose = infMul L₁ (infUpperInv U_L') ∧
    L_L' = infMul (infLowerInv L₁) L_L ∧
    (∀ n : ℕ, L₁ (n + 1) n = U_L' n n / U_L (n + 1) (n + 1)) ∧
    (∀ n : ℕ, L₁ (n + 1) n = L_L (n + 1) n - L_L' (n + 1) n) := by
  intro L₁
  have hL₁_unit : IsInfUnitLowerTriangular L₁ := hLL.infMul hLL'.infLowerInv
  have hU_step : infMul (infUpperInv U_L) infShiftTranspose = infMul L₁ (infUpperInv U_L') := by
    calc
      infMul (infUpperInv U_L) infShiftTranspose
        = infMul (infMul L_L (infLowerInv L_L)) (infMul (infUpperInv U_L) infShiftTranspose) := by
            rw [infMul_infLowerInv hLL.1 (fun i ↦ by rw [hLL.2]; exact one_ne_zero), infOne_infMul]
      _ = infMul L_L (infMul (infMul (infLowerInv L_L) (infUpperInv U_L)) infShiftTranspose) := by
            rw [infMul_assoc_of_row_bounded hLL.1.isInfRowBounded
                hLL.infLowerInv.1.isInfRowBounded _,
              ← infMul_assoc_of_row_col_bounded hLL.infLowerInv.1.isInfRowBounded (infUpperInv U_L)
                (show IsInfColBounded (infShiftTranspose : ℕ → ℕ → K) from
                  infShiftTransposePow_isInfColBounded 1)]
      _ = infMul L₁ (infUpperInv U_L') := by
            dsimp only [L₁]; rw [lowerBidiagStep_def]
            rw [← hM, hM', ← infMul_assoc_of_row_bounded hLL.1.isInfRowBounded
              hLL'.infLowerInv.1.isInfRowBounded _]
  have hL₁_eq_U : L₁ = infMul (infMul (infUpperInv U_L) infShiftTranspose) U_L' := by
    rw [hU_step, infMul_assoc_of_col_bounded L₁
      (infUpperInv_isInfUpperTriangular U_L').isInfColBounded hUL'.isInfColBounded,
      infUpperInv_infMul hUL' hUL'_diag, infMul_infOne]
  have hL₁_bidiag : IsInfUnitLowerBidiagonal L₁ := by
    refine ⟨fun i j hij ↦ ?_, hL₁_unit.2⟩
    rcases lt_or_gt_of_ne hij.1 with hlt | hgt
    · exact hL₁_unit.1 i j hlt
    · rw [hL₁_eq_U, infMul_eq_sum_of_upper _ hUL']
      refine sum_eq_zero fun k hk ↦ ?_
      rw [mem_range] at hk
      rw [infMul_infShiftTranspose, infUpperInv_of_gt U_L (by omega), zero_mul]
  have hL_recur : L_L' = infMul (infLowerInv L₁) L_L := by
    rw [← infOne_infMul L_L',
      ← infLowerInv_infMul hL₁_unit.1 (fun i ↦ by rw [hL₁_unit.2]; exact one_ne_zero),
      infMul_assoc_of_row_bounded hL₁_unit.infLowerInv.1.isInfRowBounded
        hL₁_unit.1.isInfRowBounded L_L']
    dsimp only [L₁]; rw [lowerBidiagStep_def]
    rw [infMul_assoc_of_row_bounded hLL.1.isInfRowBounded hLL'.infLowerInv.1.isInfRowBounded L_L',
      infLowerInv_infMul hLL'.1 (fun i ↦ by rw [hLL'.2]; exact one_ne_zero), infMul_infOne]
  have hsub_U : ∀ n : ℕ, L₁ (n + 1) n = U_L' n n / U_L (n + 1) (n + 1) := by
    intro n
    rw [hL₁_eq_U, infMul_eq_sum_of_upper _ hUL',
      sum_eq_single_of_mem n (mem_range.mpr (by omega)) (fun k hk _ ↦ by
        rw [mem_range] at hk
        rw [infMul_infShiftTranspose, infUpperInv_of_gt U_L (by omega), zero_mul]),
      infMul_infShiftTranspose, infUpperInv_diag, inv_mul_eq_div]
  have hsub_L : ∀ n : ℕ, L₁ (n + 1) n = L_L (n + 1) n - L_L' (n + 1) n := by
    intro n; change lowerBidiagStep L_L L_L' (n + 1) n = _
    rw [lowerBidiagStep_def, infMul_eq_sum_of_lower hLL.1, sum_range_succ, sum_range_succ,
      sum_eq_zero (fun k hk ↦ by rw [mem_range] at hk; rw [infLowerInv_of_lt L_L' hk, mul_zero]),
      zero_add, infLowerInv_diag, hLL'.2 n, inv_one, mul_one, hLL.2 (n + 1), one_mul,
      hLL'.infLowerInv_subdiag n, sub_eq_add_neg]
  exact ⟨hL₁_bidiag, hU_step, hL_recur, hsub_U, hsub_L⟩
/-- Properties of the upper bidiagonal Christoffel step `U₁ = upperBidiagStep U_R U_R'` for
`Λ * M = (L_R')⁻¹ * (U_R')⁻¹` from `M = L_R⁻¹ * U_R⁻¹`. -/
theorem upperBidiagStep_props {K : Type*} [Field K] {M L_R L_R' U_R U_R' : ℕ → ℕ → K}
    (hLR' : IsInfLowerTriangular L_R') (hLR'_diag : ∀ i, L_R' i i ≠ 0)
    (hUR : IsInfUnitUpperTriangular U_R) (hUR' : IsInfUnitUpperTriangular U_R')
    (hM : M = infMul (infLowerInv L_R) (infUpperInv U_R))
    (hM' : infMul infShift M = infMul (infLowerInv L_R') (infUpperInv U_R')) :
    let U₁ := upperBidiagStep U_R U_R'
    IsInfUnitUpperBidiagonal U₁ ∧
    infMul infShift (infLowerInv L_R) = infMul (infLowerInv L_R') U₁ ∧
    U_R' = infMul U_R (infUpperInv U₁) ∧
    (∀ n : ℕ, U₁ n (n + 1) = L_R' n n / L_R (n + 1) (n + 1)) ∧
    (∀ n : ℕ, U₁ n (n + 1) = U_R n (n + 1) - U_R' n (n + 1)) := by
  intro U₁
  have hU₁_unit : IsInfUnitUpperTriangular U₁ := hUR'.infUpperInv.infMul hUR
  have hL_step : infMul infShift (infLowerInv L_R) = infMul (infLowerInv L_R') U₁ := by
    calc
      infMul infShift (infLowerInv L_R)
        = infMul (infMul infShift (infLowerInv L_R)) (infMul (infUpperInv U_R) U_R) := by
            rw [infUpperInv_infMul hUR.1 (fun i ↦ by rw [hUR.2]; exact one_ne_zero), infMul_infOne]
      _ = infMul (infMul infShift (infMul (infLowerInv L_R) (infUpperInv U_R))) U_R := by
            rw [← infMul_assoc_of_col_bounded _ hUR.infUpperInv.1.isInfColBounded
              hUR.1.isInfColBounded, infMul_assoc_of_row_col_bounded
              (show IsInfRowBounded (infShift : ℕ → ℕ → K) from infShiftPow_isInfRowBounded 1)
              (infLowerInv L_R) hUR.infUpperInv.1.isInfColBounded]
      _ = infMul (infLowerInv L_R') U₁ := by
            dsimp only [U₁]; rw [upperBidiagStep_def]
            rw [← hM, hM', infMul_assoc_of_col_bounded _
              hUR'.infUpperInv.1.isInfColBounded hUR.1.isInfColBounded]
  have hU₁_eq_L : U₁ = infMul L_R' (infMul infShift (infLowerInv L_R)) := by
    rw [hL_step, ← infMul_assoc_of_row_bounded hLR'.isInfRowBounded
      (infLowerInv_isInfLowerTriangular L_R').isInfRowBounded U₁,
      infMul_infLowerInv hLR' hLR'_diag, infOne_infMul]
  have hU₁_bidiag : IsInfUnitUpperBidiagonal U₁ := by
    refine ⟨fun i j hij ↦ ?_, hU₁_unit.2⟩
    rcases lt_or_gt_of_ne hij.1 with hlt | hgt
    · exact hU₁_unit.1 i j hlt
    · rw [hU₁_eq_L, infMul_eq_sum_of_lower hLR']
      refine sum_eq_zero fun k hk ↦ ?_
      rw [mem_range] at hk; rw [infShift_infMul, infLowerInv_of_lt L_R (by omega), mul_zero]
  have hU_recur : U_R' = infMul U_R (infUpperInv U₁) := by
    rw [← infMul_infOne U_R',
      ← infMul_infUpperInv hU₁_unit.1 (fun i ↦ by rw [hU₁_unit.2]; exact one_ne_zero),
      ← infMul_assoc_of_col_bounded U_R' hU₁_unit.1.isInfColBounded
        hU₁_unit.infUpperInv.1.isInfColBounded]
    dsimp only [U₁]; rw [upperBidiagStep_def]
    rw [← infMul_assoc_of_col_bounded U_R' hUR'.infUpperInv.1.isInfColBounded
      hUR.1.isInfColBounded,
      infMul_infUpperInv hUR'.1 (fun i ↦ by rw [hUR'.2]; exact one_ne_zero), infOne_infMul]
  have hsup_L : ∀ n : ℕ, U₁ n (n + 1) = L_R' n n / L_R (n + 1) (n + 1) := by
    intro n
    rw [hU₁_eq_L, infMul_eq_sum_of_lower hLR',
      sum_eq_single_of_mem n (mem_range.mpr (by omega)) (fun k hk _ ↦ by
        rw [mem_range] at hk; rw [infShift_infMul, infLowerInv_of_lt L_R (by omega), mul_zero]),
      infShift_infMul, infLowerInv_diag, div_eq_mul_inv]
  have hsup_U : ∀ n : ℕ, U₁ n (n + 1) = U_R n (n + 1) - U_R' n (n + 1) := by
    intro n; change upperBidiagStep U_R U_R' n (n + 1) = _
    rw [upperBidiagStep_def, infMul_eq_sum_of_upper _ hUR.1, sum_range_succ, sum_range_succ,
      sum_eq_zero (fun k hk ↦ by rw [mem_range] at hk; rw [infUpperInv_of_gt U_R' hk, zero_mul]),
      zero_add, infUpperInv_diag, hUR'.2 n, inv_one, one_mul, hUR.2 (n + 1), mul_one,
      hUR'.infUpperInv_superdiag n, sub_eq_add_neg]
  exact ⟨hU₁_bidiag, hL_step, hU_recur, hsup_L, hsup_U⟩

end ShiftAndBidiagonal

end Matrix
