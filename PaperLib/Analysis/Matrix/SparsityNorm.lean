module

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.LinearAlgebra.KalmanObservability.RankSupport

/-!
# Mixed Row/Column Norms, Entrywise Norms, and Support Counts

Row-support counts, Euclidean and $\ell_q$ row/column norms, mixed $(2,1)$-norms, entrywise sums
and $\ell_1$ norms, and entrywise $\ell_0$ support counts for finite matrices, reusing
`Matrix.maxRowEuclideanNorm` / `Matrix.maxColEuclideanNorm` (`HadamardProduct`) and
`Matrix.nonzeroColFinset` (`RankSupport`).

## Main declarations

- `Matrix.nonzeroRowFinset`, `Matrix.rank_le_card_nonzeroRowFinset`: row support dual to
  `Matrix.nonzeroColFinset` and the row-support rank bound over any commutative semiring with the
  strong rank condition.
- `Matrix.rowL2Norm`, `Matrix.colL2Norm`, `Matrix.maxRowEuclideanNorm_eq_sup_rowL2Norm`,
  `Matrix.rowL2Norm_mul_transpose_orthogonal`, `Matrix.colL2Norm_orthogonal_mul`,
  `Matrix.rowL2Norm_fromCols_sq`, `Matrix.colL2Norm_fromRows_sq`: Euclidean row/column norms,
  bridge to `Matrix.maxRowEuclideanNorm`, orthogonal invariance, and Pythagorean block splitting.
- `Matrix.rowLpNorm`, `Matrix.forall_rowLpNorm_mul_transpose_orthogonal_iff`: inner $\ell_q$ row
  norms for $q \in [0, \infty]$ and exact $q = 2$ characterization of right orthogonal invariance.
- `Matrix.rowL2L1Norm`, `Matrix.colL2L1Norm`, `Matrix.entrySum`, `Matrix.entryL1Norm`,
  `Matrix.entryZeroNorm`: mixed $(2,1)$ norms, entrywise sums and $\ell_1$/$\ell_0$ functionals,
  cocompact coercivity, and two-sided bounds $\|A\|_{2,1} \le \|A\|_1 \le \sqrt{|n|}\,\|A\|_{2,1}$.
- `Matrix.exists_rowL2L1Norm_lt_entryL1Norm`,
  `Matrix.exists_rowLpNorm_one_not_orthogonal_invariant`,
  `Matrix.exists_rank_lt_card_nonzeroRowFinset`, `Matrix.exists_rank_eq_card_nonzeroRowFinset`:
  explicit $2 \times 2$ separation and sharpness witnesses.

## References

* Kaizhao Sun, X. Andy Sun, *A two-level distributed algorithm for nonconvex constrained
  optimization*, arXiv:1902.07654 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal Matrix NNReal

namespace Matrix

/-! ### Nonzero-row support and rank bound -/

section NonzeroRowSupport

variable {m n R : Type*} [Fintype m] [Zero R]

/-- Finset of row indices of `A` having a nonzero entry, defined as `Aᵀ.nonzeroColFinset`. -/
noncomputable def nonzeroRowFinset (A : Matrix m n R) : Finset m := Aᵀ.nonzeroColFinset

theorem nonzeroRowFinset_def (A : Matrix m n R) : A.nonzeroRowFinset = Aᵀ.nonzeroColFinset := by
  rfl

/-- A row index belongs to `A.nonzeroRowFinset` iff some entry in that row is nonzero. -/
@[simp, grind =] theorem mem_nonzeroRowFinset_iff (A : Matrix m n R) (i : m) :
    i ∈ A.nonzeroRowFinset ↔ ∃ j, A i j ≠ 0 := by simp [nonzeroRowFinset_def]

/-- A row index belongs to `A.nonzeroRowFinset` iff its row vector `A.row i` is nonzero. -/
theorem mem_nonzeroRowFinset_iff_row_ne_zero (A : Matrix m n R) (i : m) :
    i ∈ A.nonzeroRowFinset ↔ A.row i ≠ 0 := by
  rw [mem_nonzeroRowFinset_iff, ne_eq, funext_iff]; push Not; rfl

@[simp, norm_cast] theorem coe_nonzeroRowFinset (A : Matrix m n R) :
    (A.nonzeroRowFinset : Set m) = Function.support A.row := by
  ext i; simp only [Finset.mem_coe, mem_nonzeroRowFinset_iff_row_ne_zero, Function.mem_support]

@[simp] theorem nonzeroColFinset_transpose (A : Matrix m n R) :
    Aᵀ.nonzeroColFinset = A.nonzeroRowFinset := by rfl

@[simp] theorem nonzeroRowFinset_zero : (0 : Matrix m n R).nonzeroRowFinset = ∅ := by ext i; simp

theorem nonzeroRowFinset_eq_empty_iff (A : Matrix m n R) : A.nonzeroRowFinset = ∅ ↔ A = 0 := by
  rw [nonzeroRowFinset_def, nonzeroColFinset_eq_empty_iff, transpose_eq_zero]

/-- The number of nonzero rows of `A` is at most the total number of rows `|m|`. -/
theorem card_nonzeroRowFinset_le (A : Matrix m n R) : A.nonzeroRowFinset.card ≤ Fintype.card m :=
  Finset.card_le_univ _

@[simp] theorem nonzeroRowFinset_one [DecidableEq m] [One R] [NeZero (1 : R)] :
    (1 : Matrix m m R).nonzeroRowFinset = Finset.univ := by
  rw [nonzeroRowFinset_def, transpose_one, nonzeroColFinset_one]

/-- Vertical block concatenation has row support equal to the disjoint sum of block supports. -/
theorem nonzeroRowFinset_fromRows {p : Type*} [Fintype p] (A : Matrix p n R) (B : Matrix m n R) :
    (Matrix.fromRows A B).nonzeroRowFinset = A.nonzeroRowFinset.disjSum B.nonzeroRowFinset := by
  ext (i | i) <;> simp

/-- Vertical block concatenation adds the nonzero-row counts of the two blocks. -/
theorem card_nonzeroRowFinset_fromRows {p : Type*} [Fintype p]
    (A : Matrix p n R) (B : Matrix m n R) :
    (Matrix.fromRows A B).nonzeroRowFinset.card =
      A.nonzeroRowFinset.card + B.nonzeroRowFinset.card := by
  rw [nonzeroRowFinset_fromRows, Finset.card_disjSum]

/-- Reindexing rows and columns by equivalences maps the nonzero-row support accordingly. -/
theorem nonzeroRowFinset_submatrix_equiv {m₀ n₀ : Type*} [Fintype m₀] (A : Matrix m n R)
    (em : m₀ ≃ m) (en : n₀ ≃ n) :
    (A.submatrix em en).nonzeroRowFinset = A.nonzeroRowFinset.map em.symm.toEmbedding := by
  rw [nonzeroRowFinset_def, transpose_submatrix, nonzeroColFinset_submatrix_equiv]; rfl

end NonzeroRowSupport

section NonzeroRowSupportAlgebra

@[simp] theorem nonzeroRowFinset_transpose {m n R : Type*} [Fintype n] [Zero R]
    (A : Matrix m n R) : Aᵀ.nonzeroRowFinset = A.nonzeroColFinset := by
  rw [nonzeroRowFinset_def, transpose_transpose]

@[simp] theorem nonzeroRowFinset_neg {m n R : Type*} [Fintype m] [AddGroup R]
    (A : Matrix m n R) : (-A).nonzeroRowFinset = A.nonzeroRowFinset := by ext i; simp

/-- Right multiplication cannot create nonzero rows outside the left factor's row support. -/
theorem nonzeroRowFinset_mul_subset {m k n R : Type*} [Fintype m] [Fintype k]
    [NonUnitalNonAssocSemiring R] (A : Matrix m k R) (B : Matrix k n R) :
    (A * B).nonzeroRowFinset ⊆ A.nonzeroRowFinset := by
  intro i hi
  rw [mem_nonzeroRowFinset_iff] at hi ⊢
  obtain ⟨j, hj⟩ := hi
  rw [Matrix.mul_apply] at hj
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  exact ⟨l, left_ne_zero_of_mul hl⟩

/-- Over any commutative semiring with the strong rank condition, `A.rank` is at most the number
of nonzero rows of `A`. -/
theorem rank_le_card_nonzeroRowFinset {m n R : Type*} [CommSemiring R] [StrongRankCondition R]
    [Fintype m] [Finite n] (A : Matrix m n R) : A.rank ≤ A.nonzeroRowFinset.card :=
  A.rank_le_card_of_support_subset A.nonzeroRowFinset (by rw [coe_nonzeroRowFinset])

end NonzeroRowSupportAlgebra

/-! ### Row and column Euclidean norms -/

section RowColL2Norm

noncomputable section

/-- Euclidean $\ell_2$ norm of row `i` of `A`: $\|A_{i\cdot}\|_2 = (\sum_j A_{ij}^2)^{1/2}$. -/
def rowL2Norm {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) : ℝ :=
  Real.sqrt (∑ j : n, A i j ^ 2)

/-- Euclidean $\ell_2$ norm of the $j$-th column of `A`, defined as `Aᵀ.rowL2Norm j`. -/
def colL2Norm {m n : Type*} [Fintype m] (A : Matrix m n ℝ) (j : n) : ℝ := Aᵀ.rowL2Norm j

theorem rowL2Norm_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    A.rowL2Norm i = Real.sqrt (∑ j : n, A i j ^ 2) := by rfl

theorem colL2Norm_def {m n : Type*} [Fintype m] (A : Matrix m n ℝ) (j : n) :
    A.colL2Norm j = Aᵀ.rowL2Norm j := by rfl

section BasicRowL2

variable {m n : Type*} [Fintype n]

theorem rowL2Norm_nonneg (A : Matrix m n ℝ) (i : m) : 0 ≤ A.rowL2Norm i := Real.sqrt_nonneg _

/-- Squared Euclidean row norm: $\|A_{i\cdot}\|_2^2 = \sum_j A_{ij}^2$. -/
theorem rowL2Norm_sq (A : Matrix m n ℝ) (i : m) : A.rowL2Norm i ^ 2 = ∑ j : n, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Identification of `Matrix.rowL2Norm` with the `PiLp 2` norm of the row vector `A i`. -/
theorem rowL2Norm_eq_norm_toLp (A : Matrix m n ℝ) (i : m) :
    A.rowL2Norm i = ‖WithLp.toLp 2 (A i)‖ := by
  rw [PiLp.norm_eq_of_L2, rowL2Norm_def]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs])

@[simp] theorem rowL2Norm_eq_zero_iff (A : Matrix m n ℝ) (i : m) : A.rowL2Norm i = 0 ↔ A i = 0 := by
  rw [rowL2Norm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

@[simp] theorem rowL2Norm_zero (i : m) : (0 : Matrix m n ℝ).rowL2Norm i = 0 := by
  simp [rowL2Norm_def]

@[simp] theorem rowL2Norm_neg (A : Matrix m n ℝ) (i : m) : (-A).rowL2Norm i = A.rowL2Norm i := by
  simp [rowL2Norm_def]

@[simp] theorem rowL2Norm_smul (c : ℝ) (A : Matrix m n ℝ) (i : m) :
    (c • A).rowL2Norm i = |c| * A.rowL2Norm i := by
  rw [rowL2Norm_def, rowL2Norm_def]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for the Euclidean row norm. -/
theorem rowL2Norm_add_le (A B : Matrix m n ℝ) (i : m) :
    (A + B).rowL2Norm i ≤ A.rowL2Norm i + B.rowL2Norm i := by
  rw [rowL2Norm_eq_norm_toLp, rowL2Norm_eq_norm_toLp, rowL2Norm_eq_norm_toLp]
  exact norm_add_le (WithLp.toLp 2 (A i)) (WithLp.toLp 2 (B i))

/-- Continuity of the $i$-th Euclidean row norm on `Matrix m n ℝ`. -/
theorem continuous_rowL2Norm (i : m) : Continuous fun A : Matrix m n ℝ ↦ A.rowL2Norm i := by
  unfold rowL2Norm; fun_prop

/-- Every entry in row `i` is bounded in absolute value by `A.rowL2Norm i`. -/
theorem abs_entry_le_rowL2Norm (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ A.rowL2Norm i := by
  rw [rowL2Norm_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun k : n ↦ A i k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

end BasicRowL2

section BasicColL2

variable {m n : Type*} [Fintype m]

/-- Explicit square-root formula for the Euclidean norm of column `j` of `A`. -/
theorem colL2Norm_eq_sqrt_sum (A : Matrix m n ℝ) (j : n) :
    A.colL2Norm j = Real.sqrt (∑ i : m, A i j ^ 2) := by rfl

theorem colL2Norm_nonneg (A : Matrix m n ℝ) (j : n) : 0 ≤ A.colL2Norm j := Aᵀ.rowL2Norm_nonneg j

/-- Squared Euclidean column norm: $\|A_{\cdot j}\|_2^2 = \sum_i A_{ij}^2$. -/
theorem colL2Norm_sq (A : Matrix m n ℝ) (j : n) : A.colL2Norm j ^ 2 = ∑ i : m, A i j ^ 2 :=
  Aᵀ.rowL2Norm_sq j

@[simp] theorem colL2Norm_eq_zero_iff (A : Matrix m n ℝ) (j : n) :
    A.colL2Norm j = 0 ↔ A.col j = 0 := Aᵀ.rowL2Norm_eq_zero_iff j

@[simp] theorem colL2Norm_zero (j : n) : (0 : Matrix m n ℝ).colL2Norm j = 0 := by
  simp [colL2Norm_def]

@[simp] theorem colL2Norm_neg (A : Matrix m n ℝ) (j : n) : (-A).colL2Norm j = A.colL2Norm j := by
  simp [colL2Norm_def]

@[simp] theorem colL2Norm_smul (c : ℝ) (A : Matrix m n ℝ) (j : n) :
    (c • A).colL2Norm j = |c| * A.colL2Norm j := by simp [colL2Norm_def]

/-- Triangle inequality for the Euclidean column norm. -/
theorem colL2Norm_add_le (A B : Matrix m n ℝ) (j : n) :
    (A + B).colL2Norm j ≤ A.colL2Norm j + B.colL2Norm j := by
  simpa only [colL2Norm_def, transpose_add] using Aᵀ.rowL2Norm_add_le Bᵀ j

@[simp] theorem rowL2Norm_transpose (A : Matrix m n ℝ) (j : n) :
    Aᵀ.rowL2Norm j = A.colL2Norm j := by rfl

/-- Continuity of the $j$-th Euclidean column norm on `Matrix m n ℝ`. -/
theorem continuous_colL2Norm (j : n) : Continuous fun A : Matrix m n ℝ ↦ A.colL2Norm j := by
  unfold colL2Norm rowL2Norm; fun_prop

/-- Every entry in column `j` is bounded in absolute value by `A.colL2Norm j`. -/
theorem abs_entry_le_colL2Norm (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ A.colL2Norm j :=
  Aᵀ.abs_entry_le_rowL2Norm j i

end BasicColL2

@[simp] theorem colL2Norm_transpose {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    Aᵀ.colL2Norm i = A.rowL2Norm i := by rfl

/-! ### Bridge to `Matrix.maxRowEuclideanNorm` and `Matrix.maxColEuclideanNorm` -/

section EnvelopeBridge

variable {m n : Type*} [Fintype m] [Fintype n]

/-- `Matrix.maxRowEuclideanNorm` equals the `Finset.sup` of the nonnegative Euclidean row norms. -/
theorem maxRowEuclideanNorm_eq_sup_rowL2Norm (A : Matrix m n ℝ) :
    A.maxRowEuclideanNorm = ↑(Finset.univ.sup fun i : m ↦ Real.toNNReal (A.rowL2Norm i)) := by
  rw [maxRowEuclideanNorm_def]
  congr 1; refine Finset.sup_congr rfl fun i _ ↦ ?_
  ext; rw [coe_nnNorm, Real.coe_toNNReal _ (A.rowL2Norm_nonneg i), rowL2Norm_eq_norm_toLp]

/-- `Matrix.maxRowEuclideanNorm` equals the real supremum of `A.rowL2Norm` over `Set.univ`. -/
theorem maxRowEuclideanNorm_eq_sSup_rowL2Norm (A : Matrix m n ℝ) :
    A.maxRowEuclideanNorm = sSup ((fun i : m ↦ A.rowL2Norm i) '' Set.univ) := by
  rw [maxRowEuclideanNorm_eq_sSup]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_univ, true_and]
  exact exists_congr fun i ↦ by rw [rowL2Norm_def]; simp [Real.norm_eq_abs, sq_abs]

/-- Every Euclidean row norm is bounded above by `A.maxRowEuclideanNorm`. -/
theorem rowL2Norm_le_maxRowEuclideanNorm (A : Matrix m n ℝ) (i : m) :
    A.rowL2Norm i ≤ A.maxRowEuclideanNorm := by
  simpa only [rowL2Norm_def, Real.norm_eq_abs, sq_abs] using
    A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i

/-- Upper-bound characterization of `Matrix.maxRowEuclideanNorm` via `Matrix.rowL2Norm`. -/
theorem maxRowEuclideanNorm_le_iff_rowL2Norm (A : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) :
    A.maxRowEuclideanNorm ≤ c ↔ ∀ i : m, A.rowL2Norm i ≤ c := by
  simpa only [rowL2Norm_def, Real.norm_eq_abs, sq_abs] using A.maxRowEuclideanNorm_le_iff hc

/-- Every Euclidean column norm is bounded above by `A.maxColEuclideanNorm`. -/
theorem colL2Norm_le_maxColEuclideanNorm (A : Matrix m n ℝ) (j : n) :
    A.colL2Norm j ≤ A.maxColEuclideanNorm := by
  simpa only [← maxRowEuclideanNorm_transpose, ← rowL2Norm_transpose] using
    Aᵀ.rowL2Norm_le_maxRowEuclideanNorm j

/-- Upper-bound characterization of `Matrix.maxColEuclideanNorm` via `Matrix.colL2Norm`. -/
theorem maxColEuclideanNorm_le_iff_colL2Norm (A : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) :
    A.maxColEuclideanNorm ≤ c ↔ ∀ j : n, A.colL2Norm j ≤ c := by
  simpa only [← maxRowEuclideanNorm_transpose, ← rowL2Norm_transpose] using
    Aᵀ.maxRowEuclideanNorm_le_iff_rowL2Norm hc

end EnvelopeBridge

/-! ### Orthogonal invariance and Pythagorean block splitting -/

section OrthogonalAndBlock

/-- Right multiplication by $U^{\mathsf{T}}$ for orthogonal $U$ preserves Euclidean row norms. -/
theorem rowL2Norm_mul_transpose_orthogonal {m n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ Matrix.orthogonalGroup n ℝ) (A : Matrix m n ℝ) (i : m) :
    (A * Uᵀ).rowL2Norm i = A.rowL2Norm i := by
  refine (sq_eq_sq₀ (rowL2Norm_nonneg _ _) (rowL2Norm_nonneg _ _)).mp ?_
  rw [rowL2Norm_sq, rowL2Norm_sq]; rw [Matrix.mem_orthogonalGroup_iff'] at hU
  calc ∑ k : n, (A * Uᵀ) i k ^ 2
      = ∑ k : n, ∑ j : n, ∑ l : n, A i j * A i l * (U k j * U k l) :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [sq, Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ j : n, ∑ l : n, A i j * A i l * (∑ k : n, U k j * U k l) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j : n, ∑ l : n, A i j * A i l * (if j = l then 1 else 0) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            have hjl : ∑ k : n, U k j * U k l = (1 : Matrix n n ℝ) j l := by
              simpa only [Matrix.mul_apply, transpose_apply] using congr_fun (congr_fun hU j) l
            rw [hjl, Matrix.one_apply]
    _ = ∑ j : n, A i j ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_eq_single j]
          · simp [sq]
          · intro l _ hlj; simp [hlj.symm]
          · exact fun h ↦ absurd (Finset.mem_univ j) h

/-- Right multiplication by an orthogonal matrix preserves every Euclidean row norm. -/
theorem rowL2Norm_mul_orthogonal {m n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ Matrix.orthogonalGroup n ℝ) (A : Matrix m n ℝ) (i : m) :
    (A * U).rowL2Norm i = A.rowL2Norm i := by
  have hUt : Uᵀ ∈ Matrix.orthogonalGroup n ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU
  simpa only [transpose_transpose] using rowL2Norm_mul_transpose_orthogonal hUt A i

/-- Left multiplication by an orthogonal matrix preserves every Euclidean column norm. -/
theorem colL2Norm_orthogonal_mul {m n : Type*} [Fintype m] [DecidableEq m]
    {V : Matrix m m ℝ} (hV : V ∈ Matrix.orthogonalGroup m ℝ) (A : Matrix m n ℝ) (j : n) :
    (V * A).colL2Norm j = A.colL2Norm j := by
  rw [colL2Norm_def, transpose_mul, rowL2Norm_mul_transpose_orthogonal hV, colL2Norm_def]

/-- Left multiplication by $V^{\mathsf{T}}$ for orthogonal $V$ preserves Euclidean column norms. -/
theorem colL2Norm_transpose_orthogonal_mul {m n : Type*} [Fintype m] [DecidableEq m]
    {V : Matrix m m ℝ} (hV : V ∈ Matrix.orthogonalGroup m ℝ) (A : Matrix m n ℝ) (j : n) :
    (Vᵀ * A).colL2Norm j = A.colL2Norm j := by
  rw [colL2Norm_def, transpose_mul, transpose_transpose, rowL2Norm_mul_orthogonal hV, colL2Norm_def]

/-- Reindexing columns by an equivalence preserves Euclidean row norms. -/
theorem rowL2Norm_submatrix_equiv_right {m m' n n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) (f : m' → m) (e : n' ≃ n) (i : m') :
    (A.submatrix f e).rowL2Norm i = A.rowL2Norm (f i) := by
  rw [rowL2Norm_def, rowL2Norm_def]; exact congrArg Real.sqrt (e.sum_comp fun j ↦ A (f i) j ^ 2)

/-- Reindexing rows by an equivalence preserves Euclidean column norms. -/
theorem colL2Norm_submatrix_equiv_left {m m' n n' : Type*} [Fintype m] [Fintype m']
    (A : Matrix m n ℝ) (e : m' ≃ m) (g : n' → n) (j : n') :
    (A.submatrix e g).colL2Norm j = A.colL2Norm (g j) := by
  rw [colL2Norm_def, transpose_submatrix, rowL2Norm_submatrix_equiv_right, colL2Norm_def]

/-- Pythagorean block splitting for horizontal concatenation. -/
theorem rowL2Norm_fromCols_sq {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (B : Matrix m n₁ ℝ) (C : Matrix m n₂ ℝ) (i : m) :
    (Matrix.fromCols B C).rowL2Norm i ^ 2 = B.rowL2Norm i ^ 2 + C.rowL2Norm i ^ 2 := by
  rw [rowL2Norm_sq, rowL2Norm_sq, rowL2Norm_sq, Fintype.sum_sum_type]; simp

/-- Dropping a right column block can only decrease Euclidean row norms. -/
theorem rowL2Norm_le_rowL2Norm_fromCols_left {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (B : Matrix m n₁ ℝ) (C : Matrix m n₂ ℝ) (i : m) :
    B.rowL2Norm i ≤ (Matrix.fromCols B C).rowL2Norm i := by
  refine (sq_le_sq₀ (rowL2Norm_nonneg _ _) (rowL2Norm_nonneg _ _)).mp ?_
  rw [rowL2Norm_fromCols_sq]; linarith [sq_nonneg (C.rowL2Norm i)]

/-- Pythagorean block splitting for vertical concatenation. -/
theorem colL2Norm_fromRows_sq {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (B : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (j : n) :
    (Matrix.fromRows B C).colL2Norm j ^ 2 = B.colL2Norm j ^ 2 + C.colL2Norm j ^ 2 := by
  rw [colL2Norm_def, transpose_fromRows, rowL2Norm_fromCols_sq, colL2Norm_def, colL2Norm_def]

/-- Dropping a bottom row block can only decrease Euclidean column norms. -/
theorem colL2Norm_le_colL2Norm_fromRows_left {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (B : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (j : n) :
    B.colL2Norm j ≤ (Matrix.fromRows B C).colL2Norm j := by
  refine (sq_le_sq₀ (colL2Norm_nonneg _ _) (colL2Norm_nonneg _ _)).mp ?_
  rw [colL2Norm_fromRows_sq]; linarith [sq_nonneg (C.colL2Norm j)]

end OrthogonalAndBlock

/-! ### Inner $\ell_q$ row norms and exact $q = 2$ characterization of orthogonal invariance -/

section RowLpNorm

/-- Inner $\ell_q$ row norm (quasi-norm for $0 < q < 1$, support count for $q = 0$) of row `i` of
`A`, defined via `PiLp q`. -/
def rowLpNorm {m n : Type*} [Fintype n] (q : ℝ≥0∞) (A : Matrix m n ℝ) (i : m) : ℝ :=
  ‖WithLp.toLp q (A i)‖

theorem rowLpNorm_def {m n : Type*} [Fintype n] (q : ℝ≥0∞) (A : Matrix m n ℝ) (i : m) :
    A.rowLpNorm q i = ‖WithLp.toLp q (A i)‖ := by rfl

theorem rowLpNorm_nonneg {m n : Type*} [Fintype n] (q : ℝ≥0∞) (A : Matrix m n ℝ) (i : m) :
    0 ≤ A.rowLpNorm q i := by
  rw [rowLpNorm_def]
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · rcases eq_or_ne q ⊤ with rfl | hqtop
    · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
    · rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hq0 hqtop)]
      exact Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- At $q = 2$, `Matrix.rowLpNorm 2` coincides with `Matrix.rowL2Norm`. -/
theorem rowLpNorm_two_eq_rowL2Norm {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    A.rowLpNorm 2 i = A.rowL2Norm i := (A.rowL2Norm_eq_norm_toLp i).symm

/-- At $q = 1$, `Matrix.rowLpNorm 1` equals the row $\ell_1$ sum $\sum_j |A_{ij}|$. -/
theorem rowLpNorm_one_eq_sum_abs {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    A.rowLpNorm 1 i = ∑ j : n, |A i j| := by
  rw [rowLpNorm_def, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

/-- At $q = \infty$, `Matrix.rowLpNorm ⊤` equals $\sup_j |A_{ij}|$. -/
theorem rowLpNorm_top_eq_sup_abs {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    A.rowLpNorm ⊤ i = ⨆ j : n, |A i j| := by
  rw [rowLpNorm_def, PiLp.norm_eq_ciSup]; simp [Real.norm_eq_abs]

private def swapReflection {n : Type*} [DecidableEq n] (a b : n) : Matrix n n ℝ :=
  Matrix.of fun i j ↦
    if i = a ∧ j = a then (Real.sqrt 2)⁻¹ else if i = a ∧ j = b then (Real.sqrt 2)⁻¹
    else if i = b ∧ j = a then (Real.sqrt 2)⁻¹ else if i = b ∧ j = b then -(Real.sqrt 2)⁻¹
    else if i = j then 1 else 0

private theorem swapReflection_transpose {n : Type*} [DecidableEq n] {a b : n} (hab : a ≠ b) :
    (swapReflection a b)ᵀ = swapReflection a b := by
  ext i j; simp only [transpose_apply, swapReflection, of_apply]
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [eq_comm]

private theorem swapReflection_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {a b : n} (hab : a ≠ b) : swapReflection a b ∈ Matrix.orthogonalGroup n ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, swapReflection_transpose hab]
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hc2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  by_cases hia : i = a
  · rw [hia, Finset.sum_eq_add a b hab _ (by simp) (by simp)]
    · by_cases hja : j = a
      · rw [hja]; simp only [swapReflection, of_apply, hab, hab.symm, and_self, and_true,
          and_false, ↓reduceIte]; linarith [hc2]
      · by_cases hjb : j = b
        · rw [hjb]; simp only [swapReflection, of_apply, hab, hab.symm, and_self, and_true,
            and_false, ↓reduceIte]; ring
        · simp [swapReflection, hja, hjb, Ne.symm hja, Ne.symm hjb, hab, hab.symm]
    · rintro k _ ⟨hka, hkb⟩; simp [swapReflection, hka, hkb, hka.symm, hab]
  · by_cases hib : i = b
    · rw [hib, Finset.sum_eq_add a b hab _ (by simp) (by simp)]
      · by_cases hja : j = a
        · rw [hja]; simp only [swapReflection, of_apply, hab, hab.symm, and_self, and_true,
            and_false, ↓reduceIte]; ring
        · by_cases hjb : j = b
          · rw [hjb]; simp only [swapReflection, of_apply, hab, hab.symm, and_self, and_true,
              and_false, ↓reduceIte]; linarith [hc2]
          · simp [swapReflection, hja, hjb, Ne.symm hja, Ne.symm hjb, hab, hab.symm]
      · rintro k _ ⟨hka, hkb⟩; simp [swapReflection, hka, hkb, hkb.symm, hab.symm]
    · rw [Finset.sum_eq_single i]
      · simp [swapReflection, hia, hib]
      · intro k _ hki; simp [swapReflection, hia, hib, hki.symm]
      · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- **Exact $q = 2$ characterization of orthogonal invariance of inner $\ell_q$ row norms.**
When $|n| \ge 2$, `Matrix.rowLpNorm q` ($q \in [0, \infty]$) is invariant under right
multiplication by all orthogonal matrices $U^{\mathsf{T}}$ iff $q = 2$. -/
theorem forall_rowLpNorm_mul_transpose_orthogonal_iff {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (q : ℝ≥0∞) :
    (∀ (A : Matrix (Fin 1) n ℝ) (U : Matrix n n ℝ),
      U ∈ Matrix.orthogonalGroup n ℝ → (A * Uᵀ).rowLpNorm q 0 = A.rowLpNorm q 0) ↔ q = 2 := by
  constructor
  · intro hinv
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card n)
    have : Nonempty n := ⟨a⟩
    let A : Matrix (Fin 1) n ℝ := Matrix.of fun _ j ↦ if j = a then 1 else 0
    let U : Matrix n n ℝ := swapReflection a b
    have hAU (j : n) : (A * Uᵀ) 0 j =
        if j = a then (Real.sqrt 2)⁻¹ else if j = b then (Real.sqrt 2)⁻¹ else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [A, U, transpose_apply, swapReflection, of_apply, ↓reduceIte, one_mul]
        by_cases hja : j = a
        · simp [hja]
        · by_cases hjb : j = b <;> simp [hja, hjb]
      · intro k _ hka; simp [A, hka]
      · exact fun h ↦ absurd (Finset.mem_univ a) h
    have heq := hinv A U (swapReflection_mem_orthogonalGroup hab)
    have hc_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    rcases eq_or_ne q 0 with rfl | hq0
    · exfalso
      rw [rowLpNorm_def, rowLpNorm_def, PiLp.norm_eq_card, PiLp.norm_eq_card] at heq
      have hsetA : {j : n | ‖(WithLp.toLp 0 (A 0)) j‖ ≠ 0}.toFinite.toFinset = {a} := by
        ext j; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton, A,
          of_apply]
        by_cases hja : j = a <;> simp [hja]
      have hsetAU : {j : n | ‖(WithLp.toLp 0 ((A * Uᵀ) 0)) j‖ ≠ 0}.toFinite.toFinset = {a, b} := by
        ext j; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
          Finset.mem_singleton, hAU j]
        by_cases hja : j = a
        · simp [hja]
        · by_cases hjb : j = b <;> simp [hja, hjb]
      rw [hsetA, hsetAU, Finset.card_pair hab, Finset.card_singleton] at heq; norm_num at heq
    · rcases eq_or_ne q ⊤ with rfl | hqtop
      · exfalso
        rw [rowLpNorm_top_eq_sup_abs, rowLpNorm_top_eq_sup_abs] at heq
        have hsupA : (⨆ j : n, |A 0 j|) = 1 := le_antisymm
          (ciSup_le fun j ↦ by simp only [A, of_apply]; split_ifs <;> norm_num)
          (le_ciSup_of_le (Set.finite_range _).bddAbove a (by simp [A]))
        have hsupAU : (⨆ j : n, |(A * Uᵀ) 0 j|) = (Real.sqrt 2)⁻¹ := le_antisymm
          (ciSup_le fun j ↦ by rw [hAU j]; split_ifs <;> simp [abs_of_pos hc_pos, hc_pos.le])
          (le_ciSup_of_le (Set.finite_range _).bddAbove a
            (by rw [hAU a, ite_eq_left rfl, abs_of_pos hc_pos]))
        rw [hsupA, hsupAU] at heq
        have h2 : (2 : ℝ) = 1 := by
          calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
            _ = 1 := by rw [inv_eq_one.mp heq]; norm_num
        norm_num at h2
      · have hr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
        rw [rowLpNorm_def, rowLpNorm_def, PiLp.norm_eq_sum hr_pos, PiLp.norm_eq_sum hr_pos] at heq
        have hsumA : (∑ j : n, ‖(WithLp.toLp q (A 0)) j‖ ^ q.toReal) = 1 := by
          rw [Finset.sum_eq_single a]
          · simp [A]
          · intro j _ hja; simp [A, hja, Real.zero_rpow hr_pos.ne']
          · exact fun h ↦ absurd (Finset.mem_univ a) h
        have hsumAU : (∑ j : n, ‖(WithLp.toLp q ((A * Uᵀ) 0)) j‖ ^ q.toReal) =
            2 * (Real.sqrt 2)⁻¹ ^ q.toReal := by
          rw [Finset.sum_eq_add a b hab _ (by simp) (by simp)]
          · simp only [hAU a, hAU b, ↓reduceIte, hab.symm, Real.norm_eq_abs, abs_of_pos hc_pos]
            ring
          · rintro k _ ⟨hka, hkb⟩; simp [hAU k, hka, hkb, Real.zero_rpow hr_pos.ne']
        rw [hsumA, hsumAU, Real.one_rpow] at heq
        have hpow : 2 * (Real.sqrt 2)⁻¹ ^ q.toReal = 1 := by
          have h1 := congrArg (fun x : ℝ ↦ x ^ q.toReal) heq
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', Real.rpow_one,
            Real.one_rpow] at h1
          exact h1
        have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        have hsqrt_pos : 0 < Real.sqrt 2 := by linarith
        have hpow_eq : (Real.sqrt 2) ^ q.toReal = (Real.sqrt 2) ^ (2 : ℝ) := by
          rw [Real.rpow_two, Real.sq_sqrt (by norm_num)]
          rw [Real.inv_rpow hsqrt_pos.le] at hpow
          have hne : (Real.sqrt 2) ^ q.toReal ≠ 0 := (Real.rpow_pos_of_pos hsqrt_pos _).ne'
          field_simp [hne] at hpow; linarith
        rw [← ENNReal.ofReal_toReal hqtop,
          (Real.rpow_right_inj hsqrt_pos hsqrt_gt.ne').mp hpow_eq]; norm_num
  · rintro rfl A U hU
    rw [rowLpNorm_two_eq_rowL2Norm, rowLpNorm_two_eq_rowL2Norm,
      rowL2Norm_mul_transpose_orthogonal hU]

end RowLpNorm

end

end RowColL2Norm

/-! ### Mixed $(2,1)$ norms, entry sum, entrywise $\ell_1$ norm, and entrywise $\ell_0$ support -/

section MixedAndEntryNorms

section EntrySum

/-- Sum of all entries of a finite matrix `A`: $\Sigma(A) = \sum_{i, j} A_{ij}$. -/
def entrySum {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R] (A : Matrix m n R) : R :=
  ∑ i : m, ∑ j : n, A i j

theorem entrySum_def {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix m n R) : A.entrySum = ∑ i : m, ∑ j : n, A i j := by rfl

@[simp] theorem entrySum_zero {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R] :
    (0 : Matrix m n R).entrySum = 0 := by simp [entrySum_def]

@[simp] theorem entrySum_add {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (A B : Matrix m n R) : (A + B).entrySum = A.entrySum + B.entrySum := by
  simp [entrySum_def, Finset.sum_add_distrib]

@[simp] theorem entrySum_neg {m n R : Type*} [Fintype m] [Fintype n] [AddCommGroup R]
    (A : Matrix m n R) : (-A).entrySum = -A.entrySum := by simp [entrySum_def]

@[simp] theorem entrySum_sub {m n R : Type*} [Fintype m] [Fintype n] [AddCommGroup R]
    (A B : Matrix m n R) : (A - B).entrySum = A.entrySum - B.entrySum := by
  simp [entrySum_def, Finset.sum_sub_distrib]

@[simp] theorem entrySum_smul {m n S R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    [Monoid S] [DistribMulAction S R] (c : S) (A : Matrix m n R) :
    (c • A).entrySum = c • A.entrySum := by simp [entrySum_def, Finset.smul_sum]

@[simp] theorem entrySum_transpose {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix m n R) : Aᵀ.entrySum = A.entrySum := by
  rw [entrySum_def, entrySum_def]; simp only [transpose_apply]; exact Finset.sum_comm

/-- Continuity of `Matrix.entrySum` on finite matrices over a topological additive monoid. -/
theorem continuous_entrySum {m n R : Type*} [Fintype m] [Fintype n] [TopologicalSpace R]
    [AddCommMonoid R] [ContinuousAdd R] : Continuous (Matrix.entrySum : Matrix m n R → R) := by
  unfold entrySum; fun_prop

end EntrySum

noncomputable section RowWiseComparison

/-- Row-wise norm comparison: $\|A_{i\cdot}\|_2 \le \sum_j |A_{ij}|$. -/
theorem rowL2Norm_le_rowLpNorm_one {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    A.rowL2Norm i ≤ A.rowLpNorm 1 i := by
  rw [rowLpNorm_one_eq_sum_abs]
  refine (sq_le_sq₀ (A.rowL2Norm_nonneg i) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [rowL2Norm_sq]
  calc ∑ j : n, A i j ^ 2 = ∑ j : n, |A i j| * |A i j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← sq, sq_abs]
    _ ≤ ∑ j : n, |A i j| * (∑ k : n, |A i k|) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun k : n ↦ |A i k|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ j)) (abs_nonneg _)
    _ = (∑ j : n, |A i j|) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- Row-wise Cauchy--Schwarz comparison: $\sum_j |A_{ij}| \le \sqrt{|n|}\,\|A_{i\cdot}\|_2$. -/
theorem rowLpNorm_one_le_sqrt_card_mul_rowL2Norm {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (i : m) :
    A.rowLpNorm 1 i ≤ Real.sqrt (Fintype.card n) * A.rowL2Norm i := by
  rw [rowLpNorm_one_eq_sum_abs]
  have hnn : 0 ≤ Real.sqrt (Fintype.card n) * A.rowL2Norm i :=
    mul_nonneg (Real.sqrt_nonneg _) (A.rowL2Norm_nonneg i)
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hnn).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), rowL2Norm_sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |A i j|)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] using hcs

end RowWiseComparison

noncomputable section MixedL2L1AndEntryL1

private theorem tendsto_cocompact_of_abs_entry_le {m n : Type*} {f : Matrix m n ℝ → ℝ}
    (hdom : ∀ (A : Matrix m n ℝ) (i : m) (j : n), |A i j| ≤ f A) :
    Filter.Tendsto f (Filter.cocompact (Matrix m n ℝ)) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M
  let r : ℝ := max M 0
  have hK : IsCompact ((Set.Icc (-r) r).matrix : Set (Matrix m n ℝ)) := isCompact_Icc.matrix
  refine Filter.mem_of_superset hK.compl_mem_cocompact fun A hA ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_matrix, not_forall] at hA
  obtain ⟨i, j, hij⟩ := hA
  have hgt : r < |A i j| := by by_contra hle; push Not at hle; exact hij (abs_le.mp hle)
  exact (le_max_left M 0).trans (hgt.le.trans (hdom A i j))

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Mixed $(2,1)$ row norm $\|A\|_{2,1} = \sum_i \|A_{i\cdot}\|_2$ of a real matrix `A`. -/
def rowL2L1Norm (A : Matrix m n ℝ) : ℝ := ∑ i : m, A.rowL2Norm i

/-- Mixed $(2,1)$ column norm $\|A\|_{2,1}^{\mathrm{col}} = \sum_j \|A_{\cdot j}\|_2$, defined as
`Aᵀ.rowL2L1Norm`. -/
def colL2L1Norm (A : Matrix m n ℝ) : ℝ := Aᵀ.rowL2L1Norm

theorem rowL2L1Norm_def (A : Matrix m n ℝ) : A.rowL2L1Norm = ∑ i : m, A.rowL2Norm i := by rfl

theorem colL2L1Norm_def (A : Matrix m n ℝ) : A.colL2L1Norm = Aᵀ.rowL2L1Norm := by rfl

/-- The mixed $(2,1)$ column norm equals the sum of Euclidean column norms. -/
theorem colL2L1Norm_eq_sum_colL2Norm (A : Matrix m n ℝ) :
    A.colL2L1Norm = ∑ j : n, A.colL2Norm j := by rfl

theorem rowL2L1Norm_nonneg (A : Matrix m n ℝ) : 0 ≤ A.rowL2L1Norm :=
  Finset.sum_nonneg fun i _ ↦ A.rowL2Norm_nonneg i

@[simp] theorem rowL2L1Norm_zero : (0 : Matrix m n ℝ).rowL2L1Norm = 0 := by simp [rowL2L1Norm_def]

@[simp] theorem rowL2L1Norm_eq_zero_iff (A : Matrix m n ℝ) : A.rowL2L1Norm = 0 ↔ A = 0 := by
  rw [rowL2L1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ A.rowL2Norm_nonneg i)]
  simp [funext_iff, ← Matrix.ext_iff]

@[simp] theorem rowL2L1Norm_neg (A : Matrix m n ℝ) : (-A).rowL2L1Norm = A.rowL2L1Norm := by
  simp [rowL2L1Norm_def]

@[simp] theorem rowL2L1Norm_smul (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).rowL2L1Norm = |c| * A.rowL2L1Norm := by simp [rowL2L1Norm_def, Finset.mul_sum]

@[simp] theorem rowL2L1Norm_transpose (A : Matrix m n ℝ) : Aᵀ.rowL2L1Norm = A.colL2L1Norm := by rfl

/-- Triangle inequality for `Matrix.rowL2L1Norm`. -/
theorem rowL2L1Norm_add_le (A B : Matrix m n ℝ) :
    (A + B).rowL2L1Norm ≤ A.rowL2L1Norm + B.rowL2L1Norm := by
  rw [rowL2L1Norm_def, rowL2L1Norm_def, rowL2L1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ A.rowL2Norm_add_le B i

/-- Right multiplication by $U^{\mathsf{T}}$ for orthogonal $U$ preserves `Matrix.rowL2L1Norm`. -/
theorem rowL2L1Norm_mul_transpose_orthogonal [DecidableEq n] {U : Matrix n n ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) (A : Matrix m n ℝ) :
    (A * Uᵀ).rowL2L1Norm = A.rowL2L1Norm := by
  simp [rowL2L1Norm_def, rowL2Norm_mul_transpose_orthogonal hU]

/-- Right multiplication by an orthogonal matrix preserves `Matrix.rowL2L1Norm`. -/
theorem rowL2L1Norm_mul_orthogonal [DecidableEq n] {U : Matrix n n ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) (A : Matrix m n ℝ) :
    (A * U).rowL2L1Norm = A.rowL2L1Norm := by
  simp [rowL2L1Norm_def, rowL2Norm_mul_orthogonal hU]

/-- Continuity of `Matrix.rowL2L1Norm` on `Matrix m n ℝ`. -/
theorem continuous_rowL2L1Norm : Continuous (Matrix.rowL2L1Norm : Matrix m n ℝ → ℝ) := by
  unfold rowL2L1Norm rowL2Norm; fun_prop

/-- Every entry absolute value is bounded by `Matrix.rowL2L1Norm`. -/
theorem abs_entry_le_rowL2L1Norm (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ A.rowL2L1Norm :=
  (A.abs_entry_le_rowL2Norm i j).trans
    (Finset.single_le_sum (f := fun r : m ↦ A.rowL2Norm r)
      (fun r _ ↦ A.rowL2Norm_nonneg r) (Finset.mem_univ i))

/-- Coercivity of `Matrix.rowL2L1Norm` along `Filter.cocompact`. -/
theorem tendsto_rowL2L1Norm_cocompact :
    Filter.Tendsto (Matrix.rowL2L1Norm : Matrix m n ℝ → ℝ)
      (Filter.cocompact (Matrix m n ℝ)) Filter.atTop :=
  tendsto_cocompact_of_abs_entry_le abs_entry_le_rowL2L1Norm

theorem colL2L1Norm_nonneg (A : Matrix m n ℝ) : 0 ≤ A.colL2L1Norm := Aᵀ.rowL2L1Norm_nonneg

@[simp] theorem colL2L1Norm_zero : (0 : Matrix m n ℝ).colL2L1Norm = 0 := by simp [colL2L1Norm_def]

@[simp] theorem colL2L1Norm_eq_zero_iff (A : Matrix m n ℝ) : A.colL2L1Norm = 0 ↔ A = 0 := by
  rw [colL2L1Norm_def, rowL2L1Norm_eq_zero_iff, transpose_eq_zero]

@[simp] theorem colL2L1Norm_transpose (A : Matrix m n ℝ) : Aᵀ.colL2L1Norm = A.rowL2L1Norm := by rfl

/-- Left multiplication by an orthogonal matrix preserves `Matrix.colL2L1Norm`. -/
theorem colL2L1Norm_orthogonal_mul [DecidableEq m] {V : Matrix m m ℝ}
    (hV : V ∈ Matrix.orthogonalGroup m ℝ) (A : Matrix m n ℝ) :
    (V * A).colL2L1Norm = A.colL2L1Norm := by
  rw [colL2L1Norm_def, transpose_mul, rowL2L1Norm_mul_transpose_orthogonal hV, colL2L1Norm_def]

/-- Continuity of `Matrix.colL2L1Norm` on `Matrix m n ℝ`. -/
theorem continuous_colL2L1Norm : Continuous (Matrix.colL2L1Norm : Matrix m n ℝ → ℝ) := by
  unfold colL2L1Norm rowL2L1Norm rowL2Norm; fun_prop

/-- Every entry absolute value is bounded by `Matrix.colL2L1Norm`. -/
theorem abs_entry_le_colL2L1Norm (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ A.colL2L1Norm :=
  Aᵀ.abs_entry_le_rowL2L1Norm j i

/-- Coercivity of `Matrix.colL2L1Norm` along `Filter.cocompact`. -/
theorem tendsto_colL2L1Norm_cocompact :
    Filter.Tendsto (Matrix.colL2L1Norm : Matrix m n ℝ → ℝ)
      (Filter.cocompact (Matrix m n ℝ)) Filter.atTop :=
  tendsto_cocompact_of_abs_entry_le abs_entry_le_colL2L1Norm

/-- Entrywise $\ell_1$ norm $\|A\|_1 = \sum_{i, j} |A_{ij}|$ of a real matrix `A`. -/
def entryL1Norm (A : Matrix m n ℝ) : ℝ := ∑ i : m, ∑ j : n, |A i j|

theorem entryL1Norm_def (A : Matrix m n ℝ) : A.entryL1Norm = ∑ i : m, ∑ j : n, |A i j| := by rfl

theorem entryL1Norm_nonneg (A : Matrix m n ℝ) : 0 ≤ A.entryL1Norm :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp] theorem entryL1Norm_zero : (0 : Matrix m n ℝ).entryL1Norm = 0 := by simp [entryL1Norm_def]

@[simp] theorem entryL1Norm_eq_zero_iff (A : Matrix m n ℝ) : A.entryL1Norm = 0 ↔ A = 0 := by
  rw [entryL1Norm_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  simp only [Finset.mem_univ, true_implies]
  have hrow (i : m) : (∑ j : n, |A i j|) = 0 ↔ ∀ j : n, A i j = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]; simp
  simp [hrow, ← Matrix.ext_iff]

@[simp] theorem entryL1Norm_neg (A : Matrix m n ℝ) : (-A).entryL1Norm = A.entryL1Norm := by
  simp [entryL1Norm_def]

@[simp] theorem entryL1Norm_smul (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).entryL1Norm = |c| * A.entryL1Norm := by simp [entryL1Norm_def, abs_mul, Finset.mul_sum]

@[simp] theorem entryL1Norm_transpose (A : Matrix m n ℝ) : Aᵀ.entryL1Norm = A.entryL1Norm := by
  rw [entryL1Norm_def, entryL1Norm_def]; simp only [transpose_apply]; exact Finset.sum_comm

/-- `Matrix.entryL1Norm` equals the entry sum of the entrywise absolute value matrix. -/
theorem entryL1Norm_eq_entrySum_of_abs (A : Matrix m n ℝ) :
    A.entryL1Norm = (Matrix.of fun i j ↦ |A i j|).entrySum := by rfl

/-- For an entrywise nonnegative matrix, `Matrix.entryL1Norm` equals `Matrix.entrySum`. -/
theorem entryL1Norm_eq_entrySum_of_nonneg {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.entryL1Norm = A.entrySum :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hA i j)

/-- LP epigraph bound: if $|A_{ij}| \le F_{ij}$ entrywise, then $\|A\|_1 \le \Sigma(F)$. -/
theorem entryL1Norm_le_entrySum_of_abs_le {A F : Matrix m n ℝ} (h : ∀ i j, |A i j| ≤ F i j) :
    A.entryL1Norm ≤ F.entrySum :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j

/-- Triangle inequality for `Matrix.entryL1Norm`. -/
theorem entryL1Norm_add_le (A B : Matrix m n ℝ) :
    (A + B).entryL1Norm ≤ A.entryL1Norm + B.entryL1Norm := by
  rw [entryL1Norm_def, entryL1Norm_def, entryL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ ↦ abs_add_le (A i j) (B i j)

/-- Continuity of `Matrix.entryL1Norm` on `Matrix m n ℝ`. -/
theorem continuous_entryL1Norm : Continuous (Matrix.entryL1Norm : Matrix m n ℝ → ℝ) := by
  unfold entryL1Norm; fun_prop

/-- Every entry absolute value is bounded by `Matrix.entryL1Norm`. -/
theorem abs_entry_le_entryL1Norm (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ A.entryL1Norm :=
  (Finset.single_le_sum (f := fun k : n ↦ |A i k|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun r : m ↦ ∑ k : n, |A r k|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- Coercivity of `Matrix.entryL1Norm` along `Filter.cocompact`. -/
theorem tendsto_entryL1Norm_cocompact :
    Filter.Tendsto (Matrix.entryL1Norm : Matrix m n ℝ → ℝ)
      (Filter.cocompact (Matrix m n ℝ)) Filter.atTop :=
  tendsto_cocompact_of_abs_entry_le abs_entry_le_entryL1Norm

/-- Lower comparison between $(2,1)$ row norm and $\ell_1$ norm: $\|A\|_{2,1} \le \|A\|_1$. -/
theorem rowL2L1Norm_le_entryL1Norm (A : Matrix m n ℝ) : A.rowL2L1Norm ≤ A.entryL1Norm :=
  Finset.sum_le_sum fun i _ ↦ by
    simpa only [rowLpNorm_one_eq_sum_abs] using A.rowL2Norm_le_rowLpNorm_one i

/-- Lower comparison between mixed $(2,1)$ column norm and entrywise $\ell_1$ norm. -/
theorem colL2L1Norm_le_entryL1Norm (A : Matrix m n ℝ) : A.colL2L1Norm ≤ A.entryL1Norm := by
  simpa only [colL2L1Norm_def, entryL1Norm_transpose] using Aᵀ.rowL2L1Norm_le_entryL1Norm

/-- Upper comparison: $\|A\|_1 \le \sqrt{|n|}\,\|A\|_{2,1}$. -/
theorem entryL1Norm_le_sqrt_card_mul_rowL2L1Norm (A : Matrix m n ℝ) :
    A.entryL1Norm ≤ Real.sqrt (Fintype.card n) * A.rowL2L1Norm := by
  rw [entryL1Norm_def, rowL2L1Norm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [rowLpNorm_one_eq_sum_abs] using A.rowLpNorm_one_le_sqrt_card_mul_rowL2Norm i

/-- Upper comparison: $\|A\|_1 \le \sqrt{|m|}\,\|A\|_{2,1}^{\mathrm{col}}$. -/
theorem entryL1Norm_le_sqrt_card_mul_colL2L1Norm (A : Matrix m n ℝ) :
    A.entryL1Norm ≤ Real.sqrt (Fintype.card m) * A.colL2L1Norm := by
  simpa only [colL2L1Norm_def, entryL1Norm_transpose] using
    Aᵀ.entryL1Norm_le_sqrt_card_mul_rowL2L1Norm

end MixedL2L1AndEntryL1

section EntryZeroNorm

variable {m n R : Type*} [Fintype m] [Fintype n] [Zero R]

/-- Entrywise $\ell_0$ support count $\|A\|_0$: number of index pairs `(i, j)` with `A i j ≠ 0`. -/
noncomputable def entryZeroNorm (A : Matrix m n R) : ℕ :=
  (Set.toFinite {p : m × n | A p.1 p.2 ≠ 0}).toFinset.card

theorem entryZeroNorm_def (A : Matrix m n R) :
    A.entryZeroNorm = (Set.toFinite {p : m × n | A p.1 p.2 ≠ 0}).toFinset.card := by rfl

/-- Under a decidable nonzero predicate, `entryZeroNorm` equals the filtered cardinality. -/
theorem entryZeroNorm_eq_card_filter (A : Matrix m n R)
    [DecidablePred fun p : m × n ↦ A p.1 p.2 ≠ 0] :
    A.entryZeroNorm = (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 ≠ 0).card := by
  rw [entryZeroNorm_def]; congr 1; ext p; simp

@[simp] theorem entryZeroNorm_zero : (0 : Matrix m n R).entryZeroNorm = 0 := by
  rw [entryZeroNorm_def, Finset.card_eq_zero]; ext p; simp

@[simp] theorem entryZeroNorm_eq_zero_iff (A : Matrix m n R) : A.entryZeroNorm = 0 ↔ A = 0 := by
  rw [entryZeroNorm_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp [← Matrix.ext_iff]

@[simp] theorem entryZeroNorm_transpose (A : Matrix m n R) :
    Aᵀ.entryZeroNorm = A.entryZeroNorm := by
  rw [entryZeroNorm_def, entryZeroNorm_def]
  refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa using hp)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun p hp ↦ ⟨p.swap, by simpa using hp, Prod.swap_swap p⟩)

/-- Upper bound $\|A\|_0 \le |\mathrm{supp}_{\mathrm{row}}(A)| \cdot |n|$. -/
theorem entryZeroNorm_le_card_nonzeroRowFinset_mul (A : Matrix m n R) :
    A.entryZeroNorm ≤ A.nonzeroRowFinset.card * Fintype.card n := by
  rw [entryZeroNorm_def, ← Finset.card_univ (α := n), ← Finset.card_product]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
  exact Finset.mem_product.mpr ⟨(mem_nonzeroRowFinset_iff A p.1).mpr ⟨p.2, hp⟩, Finset.mem_univ p.2⟩

/-- Upper bound $\|A\|_0 \le |\mathrm{supp}_{\mathrm{col}}(A)| \cdot |m|$. -/
theorem entryZeroNorm_le_card_nonzeroColFinset_mul (A : Matrix m n R) :
    A.entryZeroNorm ≤ A.nonzeroColFinset.card * Fintype.card m := by
  simpa only [entryZeroNorm_transpose, nonzeroRowFinset_transpose] using
    Aᵀ.entryZeroNorm_le_card_nonzeroRowFinset_mul

/-- The number of nonzero rows is at most the total number of nonzero entries. -/
theorem card_nonzeroRowFinset_le_entryZeroNorm (A : Matrix m n R) :
    A.nonzeroRowFinset.card ≤ A.entryZeroNorm := by
  classical
  rw [entryZeroNorm_def]
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_image_le (f := Prod.fst))
  obtain ⟨j, hj⟩ := (mem_nonzeroRowFinset_iff A i).mp hi
  exact Finset.mem_image.mpr ⟨(i, j), by simpa using hj, rfl⟩

/-- The number of nonzero columns is at most the total number of nonzero entries. -/
theorem card_nonzeroColFinset_le_entryZeroNorm (A : Matrix m n R) :
    A.nonzeroColFinset.card ≤ A.entryZeroNorm := by
  simpa only [entryZeroNorm_transpose, nonzeroRowFinset_transpose] using
    Aᵀ.card_nonzeroRowFinset_le_entryZeroNorm

end EntryZeroNorm

end MixedAndEntryNorms

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Strict separation $\|A\|_{2,1} = 2\sqrt{2} < 4 = \|A\|_1$ and sharpness of $\sqrt{|n|}$ on the
$2 \times 2$ real all-ones matrix. -/
theorem exists_rowL2L1Norm_lt_entryL1Norm :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.rowL2L1Norm = 2 * Real.sqrt 2 ∧ A.entryL1Norm = 4 ∧
      A.rowL2L1Norm < A.entryL1Norm ∧
      A.entryL1Norm = Real.sqrt (Fintype.card (Fin 2)) * A.rowL2L1Norm := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have h21 : A.rowL2L1Norm = 2 * Real.sqrt 2 := by
    rw [rowL2L1Norm_def, Fin.sum_univ_two, rowL2Norm_def, rowL2Norm_def,
      Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [A]; ring
  have h1 : A.entryL1Norm = 4 := by
    rw [entryL1Norm_def, Fin.sum_univ_two]; norm_num [A, Fin.sum_univ_two]
  have hlt : A.rowL2L1Norm < A.entryL1Norm := by
    rw [h21, h1]; have hsq : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsharp : A.entryL1Norm = Real.sqrt (Fintype.card (Fin 2)) * A.rowL2L1Norm := by
    rw [h1, h21, Fintype.card_fin]
    norm_num [mul_left_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨A, h21, h1, hlt, hsharp⟩

/-- Strict failure of right orthogonal invariance for `Matrix.rowLpNorm 1` on `Fin 2` under a
$45^\circ$ orthogonal reflection ($1 < \sqrt{2}$). -/
theorem exists_rowLpNorm_one_not_orthogonal_invariant :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      A.rowLpNorm 1 0 = 1 ∧ (A * Uᵀ).rowLpNorm 1 0 = Real.sqrt 2 ∧
      A.rowLpNorm 1 0 < (A * Uᵀ).rowLpNorm 1 0 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let U : Matrix (Fin 2) (Fin 2) ℝ := swapReflection (0 : Fin 2) 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hA : A.rowLpNorm 1 0 = 1 := by rw [rowLpNorm_one_eq_sum_abs, Fin.sum_univ_two]; norm_num [A]
  have hAU : (A * Uᵀ).rowLpNorm 1 0 = Real.sqrt 2 := by
    rw [rowLpNorm_one_eq_sum_abs, Fin.sum_univ_two, swapReflection_transpose h01]
    have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have h0 : (A * U) 0 0 = (Real.sqrt 2)⁻¹ := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, A, U, swapReflection, h01]
    have h1 : (A * U) 0 1 = (Real.sqrt 2)⁻¹ := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, A, U, swapReflection]
    rw [h0, h1, abs_of_pos hpos]
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨A, U, swapReflection_mem_orthogonalGroup h01, hA, hAU,
    by rw [hA, hAU, Real.lt_sqrt (by norm_num)]; norm_num⟩

/-- Strict separation $\mathrm{rank}(A) = 1 < 2 = |\mathrm{supp}_{\mathrm{row}}(A)| < 4 = \|A\|_0$
on the $2 \times 2$ real all-ones matrix. -/
theorem exists_rank_lt_card_nonzeroRowFinset :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.rank = 1 ∧ A.nonzeroRowFinset.card = 2 ∧ A.entryZeroNorm = 4 ∧
      A.rank < A.nonzeroRowFinset.card := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hcard : A.nonzeroRowFinset.card = 2 := by
    have hsupp : A.nonzeroRowFinset = Finset.univ := by
      ext i; simp only [mem_nonzeroRowFinset_iff, Finset.mem_univ, iff_true]; exact ⟨0, by simp [A]⟩
    rw [hsupp, Finset.card_univ, Fintype.card_fin]
  have hzero : A.entryZeroNorm = 4 := by
    rw [entryZeroNorm_def]
    have hall : (Set.toFinite {p : Fin 2 × Fin 2 | A p.1 p.2 ≠ 0}).toFinset = Finset.univ := by
      ext p; simp [A]
    rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hle : A.rank ≤ 1 := by
    have houter : A = Matrix.vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext i j; simp [A, Matrix.vecMulVec_apply]
    rw [houter]; exact rank_vecMulVec_le _ _
  have hpos : 0 < A.rank := by
    rw [← Matrix.finrank_range_mulVecLin]
    refine Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨A *ᵥ fun _ ↦ (1 : ℝ), ⟨fun _ ↦ 1, rfl⟩⟩, fun h0 ↦ ?_⟩
    have h00 := congr_fun (congr_arg Subtype.val h0) 0
    norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h00
  exact ⟨A, by omega, hcard, hzero, by omega⟩

/-- Sharpness witness on $I_2$: $\mathrm{rank}(I_2) = |\mathrm{supp}_{\mathrm{row}}(I_2)| =
\|I_2\|_0 = \|I_2\|_{2,1} = \|I_2\|_1 = 2$. -/
theorem exists_rank_eq_card_nonzeroRowFinset :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.rank = 2 ∧ A.nonzeroRowFinset.card = 2 ∧ A.entryZeroNorm = 2 ∧
      A.rowL2L1Norm = 2 ∧ A.entryL1Norm = 2 := by
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hzero : I.entryZeroNorm = 2 := by
    rw [entryZeroNorm_def]
    have hdiag : (Set.toFinite {p : Fin 2 × Fin 2 | I p.1 p.2 ≠ 0}).toFinset =
        {(0, 0), (1, 1)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [I]
    rw [hdiag]; decide
  have h21 : I.rowL2L1Norm = 2 := by
    rw [rowL2L1Norm_def, Fin.sum_univ_two, rowL2Norm_def, rowL2Norm_def,
      Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [I]
  have h1 : I.entryL1Norm = 2 := by
    rw [entryL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [I]
  exact ⟨I, by simp [I], by rw [nonzeroRowFinset_one, Finset.card_univ, Fintype.card_fin],
    hzero, h21, h1⟩

end Witnesses

end Matrix
