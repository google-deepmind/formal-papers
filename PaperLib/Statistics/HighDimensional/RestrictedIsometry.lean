module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Statistics.HighDimensional.SparseRegression

/-!
# Restricted Isometry Property, Support-Restricted Gram Bounds, and Candès $\ell_1$ Recovery

This module develops Euclidean $\ell_2$ vector geometry, sparsity and coordinate support
restriction, Euclidean isometry and transpose-contraction bounds for matrices with orthonormal
columns (`Matrix.IsOrthonormalCols`), unnormalized and scaled restricted isometry properties
(`Matrix.IsRestrictedIsometry`, `Matrix.IsScaledRestrictedIsometry`), support-restricted operator,
cross-Gram, and shifted-Gram inequalities, best $s$-term sparse approximation, and Candès's
deterministic noisy $\ell_1$ recovery theorem on arbitrary finite index types:

1. **Euclidean vector norms, sparse supports, and coordinate restrictions**: `Matrix.vecL2Norm`,
   `Matrix.sparseSupport`, `Matrix.IsSparseVec`, and `Matrix.vecRestrict`, together with
   Cauchy–Schwarz, $\ell_1$/$\ell_2$ comparisons, `WithLp 2` bridges, and support-splitting
   identities.
2. **Orthonormal columns**: Euclidean inner-product and norm preservation
   (`Matrix.IsOrthonormalCols.dotProduct_mulVec`, `Matrix.IsOrthonormalCols.vecL2Norm_mulVec`) and
   transpose contraction (`Matrix.IsOrthonormalCols.vecL2Norm_transpose_mulVec_le`) extending
   `Matrix.IsOrthonormalCols` from `PaperLib.LinearAlgebra.TensorProduct.ModeProduct`.
3. **Unnormalized and scaled Restricted Isometry Property (RIP)**:
   `Matrix.IsScaledRestrictedIsometry` and `Matrix.IsRestrictedIsometry`, monotonicity, scalar
   normalization, equivalence with `PaperLib.Matrix.HasRestrictedIsometry`, and nontrivial
   witnesses on `Fin 2`.
4. **Support-restricted operator, cross-Gram, and shifted-Gram bounds**: sparse forward and
   restricted transpose norm bounds (`Matrix.IsRestrictedIsometry.vecL2Norm_mulVec_le`,
   `Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_transpose_mulVec_le`), disjoint-support
   orthogonality (`Matrix.IsRestrictedIsometry.abs_dotProduct_mulVec_le_of_disjoint`), restricted
   Gram perturbation (`Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_gram_sub_le`), and shifted
   restricted Gram bounds
   (`Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_shifted_gram_le_abs`,
   `Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_shifted_gram_le`).
5. **Best $s$-term approximation and Candès noisy $\ell_1$ recovery**: `Matrix.bestSparseApprox`,
   its $\ell_1$ optimality (`Matrix.vecL1Norm_sub_bestSparseApprox_le_of_isSparseVec`), and the
   explicit-constant Candès recovery bounds (`Matrix.IsRestrictedIsometry.vecL2Norm_sub_le_candes`,
   `Matrix.IsScaledRestrictedIsometry.vecL2Norm_sub_le_candes`) under $\delta_{2s} < \sqrt{2} - 1$.

## Main declarations

- `Matrix.vecL2Norm`, `Matrix.sparseSupport`, `Matrix.IsSparseVec`, `Matrix.vecRestrict`,
  `Matrix.abs_dotProduct_le_vecL2Norm_mul`, `Matrix.vecL1Norm_le_sqrt_card_mul_vecL2Norm`,
  `Matrix.vecL2Norm_le_vecL1Norm`, `Matrix.exists_isSparseVec_and_not_fin2`.
- `Matrix.IsOrthonormalCols.dotProduct_mulVec`, `Matrix.IsOrthonormalCols.vecL2NormSq_mulVec`,
  `Matrix.IsOrthonormalCols.vecL2Norm_mulVec`,
  `Matrix.IsOrthonormalCols.vecL2NormSq_transpose_mulVec_le`,
  `Matrix.IsOrthonormalCols.vecL2Norm_transpose_mulVec_le`.
- `Matrix.IsScaledRestrictedIsometry`, `Matrix.IsRestrictedIsometry`,
  `Matrix.IsScaledRestrictedIsometry.mono`, `Matrix.IsRestrictedIsometry.mono`,
  `Matrix.IsScaledRestrictedIsometry.smul`,
  `Matrix.IsScaledRestrictedIsometry.isRestrictedIsometry_inv_sqrt`,
  `Matrix.isScaledRestrictedIsometry_card_iff_hasRestrictedIsometry`,
  `Matrix.IsOrthonormalCols.isRestrictedIsometry`,
  `Matrix.exists_isRestrictedIsometry_and_not_fin2`,
  `Matrix.exists_isScaledRestrictedIsometry_and_not_fin2`.
- `Matrix.IsRestrictedIsometry.vecL2Norm_mulVec_le`,
  `Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_transpose_mulVec_le`,
  `Matrix.IsRestrictedIsometry.abs_dotProduct_mulVec_le_of_disjoint`,
  `Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_gram_sub_le`,
  `Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_shifted_gram_le_abs`,
  `Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_shifted_gram_le`.
- `Matrix.bestSparseApprox`, `Matrix.isSparseVec_bestSparseApprox`,
  `Matrix.vecL1Norm_sub_bestSparseApprox_le_of_isSparseVec`,
  `Matrix.IsRestrictedIsometry.vecL2Norm_sub_le_candes`,
  `Matrix.IsScaledRestrictedIsometry.vecL2Norm_sub_le_candes`.
-/

@[expose] public section

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Euclidean vector norm, sparse supports, and coordinate restriction -/

section VecL2Norm

variable {J : Type*} [Fintype J]

/-- Euclidean $\ell_2$ norm $\|v\|_2 = \sqrt{\sum_{j \in J} v_j^2}$ of $v \in \mathbb{R}^J$. -/
noncomputable def vecL2Norm (v : J → ℝ) : ℝ := Real.sqrt (vecL2NormSq v)

/-- Definitional unfolding of `Matrix.vecL2Norm`. -/
lemma vecL2Norm_def (v : J → ℝ) : vecL2Norm v = Real.sqrt (vecL2NormSq v) := rfl

lemma sq_vecL2Norm (v : J → ℝ) : (vecL2Norm v) ^ 2 = vecL2NormSq v :=
  Real.sq_sqrt (vecL2NormSq_nonneg v)

lemma vecL2Norm_nonneg (v : J → ℝ) : 0 ≤ vecL2Norm v := Real.sqrt_nonneg _

@[simp, grind =] lemma vecL2Norm_zero : vecL2Norm (0 : J → ℝ) = 0 := by
  rw [vecL2Norm_def, vecL2NormSq_zero, Real.sqrt_zero]

@[simp, grind =] lemma vecL2Norm_neg (v : J → ℝ) : vecL2Norm (-v) = vecL2Norm v := by
  rw [vecL2Norm_def, vecL2NormSq_neg, vecL2Norm_def]

@[simp, grind =] lemma vecL2Norm_smul (c : ℝ) (v : J → ℝ) :
    vecL2Norm (c • v) = |c| * vecL2Norm v := by
  rw [vecL2Norm_def, vecL2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    vecL2Norm_def]

@[simp, grind =] lemma vecL2Norm_eq_zero_iff {v : J → ℝ} : vecL2Norm v = 0 ↔ v = 0 := by
  rw [vecL2Norm_def, Real.sqrt_eq_zero (vecL2NormSq_nonneg v), vecL2NormSq_eq_zero_iff]

lemma vecL2Norm_eq_norm_toLp (v : J → ℝ) :
    vecL2Norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ J)‖ := by
  refine (sq_eq_sq₀ (vecL2Norm_nonneg v) (norm_nonneg _)).mp ?_
  rw [sq_vecL2Norm, vecL2NormSq_def, EuclideanSpace.real_norm_sq_eq]

lemma vecL2Norm_add_le (u v : J → ℝ) : vecL2Norm (u + v) ≤ vecL2Norm u + vecL2Norm v := by
  rw [vecL2Norm_eq_norm_toLp, vecL2Norm_eq_norm_toLp, vecL2Norm_eq_norm_toLp]
  exact norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℝ J) (WithLp.toLp 2 v)

lemma vecL2Norm_sub_comm (u v : J → ℝ) : vecL2Norm (u - v) = vecL2Norm (v - u) := by
  simpa only [neg_sub] using (vecL2Norm_neg (u - v)).symm

lemma vecL2Norm_sub_le (u v : J → ℝ) : vecL2Norm (u - v) ≤ vecL2Norm u + vecL2Norm v := by
  rw [sub_eq_add_neg]; exact (vecL2Norm_add_le u (-v)).trans_eq (by rw [vecL2Norm_neg])

lemma vecL2NormSq_sub (u v : J → ℝ) :
    vecL2NormSq (u - v) = vecL2NormSq u - 2 * dotProduct u v + vecL2NormSq v := by
  rw [vecL2NormSq_eq_dotProduct, vecL2NormSq_eq_dotProduct, vecL2NormSq_eq_dotProduct,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u]; ring

/-- Cauchy–Schwarz inequality $|u \cdot v| \le \|u\|_2 \|v\|_2$ for `Matrix.vecL2Norm`. -/
theorem abs_dotProduct_le_vecL2Norm_mul (u v : J → ℝ) :
    |dotProduct u v| ≤ vecL2Norm u * vecL2Norm v := by
  rw [vecL2Norm_eq_norm_toLp, vecL2Norm_eq_norm_toLp]
  have hinner : dotProduct u v =
      @inner ℝ (EuclideanSpace ℝ J) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [hinner]; exact abs_real_inner_le_norm _ _

/-- Coordinate $\ell_1$/$\ell_2$ Cauchy–Schwarz bound $\|v\|_1 \le \sqrt{|J|}\,\|v\|_2$. -/
theorem vecL1Norm_le_sqrt_card_mul_vecL2Norm (v : J → ℝ) :
    vecL1Norm v ≤ Real.sqrt (Fintype.card J) * vecL2Norm v := by
  rw [← Real.sqrt_sq (vecL1Norm_nonneg v), vecL2Norm_def, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (sq_vecL1Norm_le_card_mul_vecL2NormSq v)

lemma vecL1NormOn_le_sqrt_card_mul_vecL2Norm (S : Finset J) (v : J → ℝ) :
    vecL1NormOn S v ≤ Real.sqrt S.card * vecL2Norm v := by
  rw [← Real.sqrt_sq (vecL1NormOn_nonneg S v), vecL2Norm_def,
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (sq_vecL1NormOn_le_card_mul_vecL2NormSq S v)

/-- Monotonicity between $\ell_2$ and $\ell_1$ norms: $\|v\|_2 \le \|v\|_1$. -/
theorem vecL2Norm_le_vecL1Norm (v : J → ℝ) : vecL2Norm v ≤ vecL1Norm v := by
  rw [vecL2Norm_eq_norm_toLp]
  simpa only [EuclideanSpace.l1Norm_def, vecL1Norm_def] using
    EuclideanSpace.norm_le_l1Norm (WithLp.toLp 2 v : EuclideanSpace ℝ J)

end VecL2Norm

section SparsityAndRestriction

variable {J : Type*}

/-- Nonzero coordinate support $\{j \in J : v_j \ne 0\}$ of a finite-dimensional real vector. -/
noncomputable def sparseSupport [Fintype J] (v : J → ℝ) : Finset J := by
  classical exact Finset.univ.filter fun i ↦ v i ≠ 0

/-- Definitional unfolding of `Matrix.sparseSupport`. -/
lemma sparseSupport_def [Fintype J] (v : J → ℝ) :
    sparseSupport v = (by classical exact Finset.univ.filter fun i ↦ v i ≠ 0) := rfl

@[simp, grind =] lemma mem_sparseSupport_iff [Fintype J] {v : J → ℝ} {i : J} :
    i ∈ sparseSupport v ↔ v i ≠ 0 := by classical simp [sparseSupport]

@[simp, grind =] lemma sparseSupport_zero [Fintype J] : sparseSupport (0 : J → ℝ) = ∅ := by
  ext i; simp

@[simp, grind =] lemma sparseSupport_neg [Fintype J] (v : J → ℝ) :
    sparseSupport (-v) = sparseSupport v := by ext i; simp

/-- Sparsity predicate: $v \in \mathbb{R}^J$ is $s$-sparse if it vanishes outside some finite
subset $S \subseteq J$ of cardinality at most $s$. -/
def IsSparseVec (s : ℕ) (v : J → ℝ) : Prop :=
  ∃ S : Finset J, S.card ≤ s ∧ ∀ j ∉ S, v j = 0

/-- Definitional unfolding of `Matrix.IsSparseVec`. -/
lemma isSparseVec_def (s : ℕ) (v : J → ℝ) :
    IsSparseVec s v = ∃ S : Finset J, S.card ≤ s ∧ ∀ j ∉ S, v j = 0 := rfl

@[simp, grind =] lemma isSparseVec_iff {s : ℕ} {v : J → ℝ} :
    IsSparseVec s v ↔ ∃ S : Finset J, S.card ≤ s ∧ ∀ j ∉ S, v j = 0 := Iff.rfl

lemma isSparseVec_iff_card_sparseSupport_le [Fintype J] {s : ℕ} {v : J → ℝ} :
    IsSparseVec s v ↔ (sparseSupport v).card ≤ s := by
  refine ⟨fun ⟨S, hS, hv⟩ ↦ (Finset.card_le_card fun j hj ↦ ?_).trans hS,
    fun h ↦ ⟨sparseSupport v, h, fun j hj ↦
      not_not.mp fun hne ↦ hj (mem_sparseSupport_iff.mpr hne)⟩⟩
  by_contra hjS; exact (mem_sparseSupport_iff.mp hj) (hv j hjS)

lemma isSparseVec_zero (s : ℕ) : IsSparseVec s (0 : J → ℝ) :=
  ⟨∅, Nat.zero_le s, fun _ _ ↦ rfl⟩

lemma IsSparseVec.mono {s₁ s₂ : ℕ} {v : J → ℝ} (hs : s₁ ≤ s₂)
    (hv : IsSparseVec s₁ v) : IsSparseVec s₂ v :=
  let ⟨S, hS, h0⟩ := hv; ⟨S, hS.trans hs, h0⟩

lemma IsSparseVec.neg {s : ℕ} {v : J → ℝ} (hv : IsSparseVec s v) : IsSparseVec s (-v) :=
  let ⟨S, hS, h0⟩ := hv; ⟨S, hS, fun j hj ↦ by simp [h0 j hj]⟩

lemma IsSparseVec.smul {s : ℕ} {v : J → ℝ} (c : ℝ) (hv : IsSparseVec s v) :
    IsSparseVec s (c • v) :=
  let ⟨S, hS, h0⟩ := hv; ⟨S, hS, fun j hj ↦ by simp [h0 j hj]⟩

/-- Non-vacuity positive and negative witnesses for `Matrix.IsSparseVec` on `Fin 2`. -/
theorem exists_isSparseVec_and_not_fin2 :
    (∃ v : Fin 2 → ℝ, IsSparseVec 1 v ∧ v ≠ 0) ∧
      (∃ v : Fin 2 → ℝ, ¬ IsSparseVec 1 v) := by
  refine ⟨⟨![1, 0], ⟨{0}, by simp, fun j hj ↦ by fin_cases j <;> simp_all⟩, fun h ↦ by
      have h0 := congrFun h 0; norm_num at h0⟩,
    ⟨![1, 1], fun h ↦ ?_⟩⟩
  rw [isSparseVec_iff_card_sparseSupport_le] at h
  have hsup : sparseSupport (![1, 1] : Fin 2 → ℝ) = Finset.univ := by
    ext i; fin_cases i <;> simp
  rw [hsup, Finset.card_univ, Fintype.card_fin] at h; omega

/-- Coordinate support restriction $v_S \in \mathbb{R}^J$, keeping entries on $S$ and zeroing
entries outside $S$. -/
def vecRestrict [DecidableEq J] (S : Finset J) (v : J → ℝ) : J → ℝ :=
  fun i ↦ if i ∈ S then v i else 0

/-- Definitional unfolding of `Matrix.vecRestrict`. -/
lemma vecRestrict_def [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    vecRestrict S v = fun i ↦ if i ∈ S then v i else 0 := rfl

@[simp, grind =] lemma vecRestrict_apply [DecidableEq J] (S : Finset J) (v : J → ℝ) (i : J) :
    vecRestrict S v i = if i ∈ S then v i else 0 := rfl

@[simp, grind =] lemma vecRestrict_zero [DecidableEq J] (S : Finset J) :
    vecRestrict S (0 : J → ℝ) = 0 := by ext i; simp

@[simp, grind =] lemma vecRestrict_empty [DecidableEq J] (v : J → ℝ) :
    vecRestrict (∅ : Finset J) v = 0 := by ext i; simp

lemma vecRestrict_add [DecidableEq J] (S : Finset J) (u v : J → ℝ) :
    vecRestrict S (u + v) = vecRestrict S u + vecRestrict S v := by
  ext i; by_cases hi : i ∈ S <;> simp [hi]

lemma vecRestrict_sub [DecidableEq J] (S : Finset J) (u v : J → ℝ) :
    vecRestrict S (u - v) = vecRestrict S u - vecRestrict S v := by
  ext i; by_cases hi : i ∈ S <;> simp [hi]

lemma vecRestrict_neg [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    vecRestrict S (-v) = -vecRestrict S v := by
  ext i; by_cases hi : i ∈ S <;> simp [hi]

lemma vecRestrict_smul [DecidableEq J] (S : Finset J) (c : ℝ) (v : J → ℝ) :
    vecRestrict S (c • v) = c • vecRestrict S v := by
  ext i; by_cases hi : i ∈ S <;> simp [hi]

@[simp, grind =] lemma vecRestrict_vecRestrict [DecidableEq J] (S T : Finset J) (v : J → ℝ) :
    vecRestrict S (vecRestrict T v) = vecRestrict (S ∩ T) v := by
  ext i; by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT]

lemma vecRestrict_eq_self_of_support_subset [DecidableEq J] {S : Finset J} {v : J → ℝ}
    (hv : ∀ j ∉ S, v j = 0) : vecRestrict S v = v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj, hv]

lemma isSparseVec_vecRestrict [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    IsSparseVec S.card (vecRestrict S v) :=
  ⟨S, le_rfl, fun j hj ↦ by simp [hj]⟩

lemma vecL2NormSq_vecRestrict [Fintype J] [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    vecL2NormSq (vecRestrict S v) = ∑ j ∈ S, v j ^ 2 := by
  rw [vecL2NormSq_def]
  simp only [vecRestrict_apply, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_mem,
    Finset.univ_inter]

lemma vecL2Norm_vecRestrict_le [Fintype J] [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    vecL2Norm (vecRestrict S v) ≤ vecL2Norm v := by
  rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_vecRestrict, vecL2NormSq_def]
  exact Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (v j))

lemma vecL2Norm_vecRestrict_eq_of_support_subset [Fintype J] [DecidableEq J] {S : Finset J}
    {v : J → ℝ} (hv : ∀ j ∉ S, v j = 0) : vecL2Norm (vecRestrict S v) = vecL2Norm v := by
  rw [vecRestrict_eq_self_of_support_subset hv]

lemma vecRestrict_add_compl [Fintype J] [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    vecRestrict S v + vecRestrict Sᶜ v = v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]

lemma vecL2NormSq_vecRestrict_add_compl [Fintype J] [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    vecL2NormSq (vecRestrict S v) + vecL2NormSq (vecRestrict Sᶜ v) = vecL2NormSq v := by
  rw [vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict, vecL2NormSq_def, Finset.sum_add_sum_compl]

lemma vecL1NormOn_vecRestrict [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    vecL1NormOn S (vecRestrict S v) = vecL1NormOn S v := by
  rw [vecL1NormOn_def, vecL1NormOn_def]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]

lemma vecL1Norm_vecRestrict [Fintype J] [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    vecL1Norm (vecRestrict S v) = vecL1NormOn S v := by
  rw [vecL1Norm_def, vecL1NormOn_def]
  simp only [vecRestrict_apply, apply_ite abs, abs_zero, Finset.sum_ite_mem, Finset.univ_inter]

lemma vecL1Norm_sub_vecRestrict [Fintype J] [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    vecL1Norm (v - vecRestrict S v) = vecL1NormCompl S v := by
  have hsub : v - vecRestrict S v = vecRestrict Sᶜ v := by
    rw [sub_eq_iff_eq_add, add_comm, vecRestrict_add_compl]
  rw [hsub, vecL1Norm_vecRestrict, vecL1NormCompl_eq_vecL1NormOn_compl]

end SparsityAndRestriction

/-! ### 2. Euclidean isometry and transpose contraction for `Matrix.IsOrthonormalCols` -/

section OrthonormalColsEuclidean

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma dotProduct_mulVec_eq_transpose (A : Matrix m n ℝ) (u : n → ℝ) (y : m → ℝ) :
    dotProduct (A *ᵥ u) y = dotProduct u (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, mulVec_transpose]

omit [Fintype m] in
private lemma smul_mulVec_eq (c : ℝ) (A : Matrix m n ℝ) (v : n → ℝ) :
    (c • A) *ᵥ v = c • (A *ᵥ v) := by
  ext i; simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Matrices with orthonormal columns preserve Euclidean inner products:
$(W u) \cdot (W v) = u \cdot v$. -/
theorem IsOrthonormalCols.dotProduct_mulVec [DecidableEq n] {W : Matrix m n ℝ}
    (hW : W.IsOrthonormalCols) (u v : n → ℝ) :
    dotProduct (W *ᵥ u) (W *ᵥ v) = dotProduct u v := by
  rw [dotProduct_mulVec_eq_transpose, mulVec_mulVec, isOrthonormalCols_iff.mp hW, one_mulVec]

/-- Matrices with orthonormal columns preserve squared Euclidean norms:
$\|W v\|_2^2 = \|v\|_2^2$. -/
theorem IsOrthonormalCols.vecL2NormSq_mulVec [DecidableEq n] {W : Matrix m n ℝ}
    (hW : W.IsOrthonormalCols) (v : n → ℝ) :
    vecL2NormSq (W *ᵥ v) = vecL2NormSq v := by
  rw [vecL2NormSq_eq_dotProduct, vecL2NormSq_eq_dotProduct, hW.dotProduct_mulVec]

/-- Matrices with orthonormal columns are Euclidean isometries: $\|W v\|_2 = \|v\|_2$. -/
theorem IsOrthonormalCols.vecL2Norm_mulVec [DecidableEq n] {W : Matrix m n ℝ}
    (hW : W.IsOrthonormalCols) (v : n → ℝ) :
    vecL2Norm (W *ᵥ v) = vecL2Norm v := by
  rw [vecL2Norm_def, vecL2Norm_def, hW.vecL2NormSq_mulVec]

/-- Transpose squared-norm contraction for matrices with orthonormal columns:
$\|W^\top y\|_2^2 \le \|y\|_2^2$. -/
theorem IsOrthonormalCols.vecL2NormSq_transpose_mulVec_le [DecidableEq n] {W : Matrix m n ℝ}
    (hW : W.IsOrthonormalCols) (y : m → ℝ) :
    vecL2NormSq (Wᵀ *ᵥ y) ≤ vecL2NormSq y := by
  have hres : 0 ≤ vecL2NormSq (y - W *ᵥ (Wᵀ *ᵥ y)) := vecL2NormSq_nonneg _
  rw [vecL2NormSq_sub, hW.vecL2NormSq_mulVec, dotProduct_comm, dotProduct_mulVec_eq_transpose,
    ← vecL2NormSq_eq_dotProduct] at hres
  linarith

/-- Transpose norm contraction for matrices with orthonormal columns:
$\|W^\top y\|_2 \le \|y\|_2$. -/
theorem IsOrthonormalCols.vecL2Norm_transpose_mulVec_le [DecidableEq n] {W : Matrix m n ℝ}
    (hW : W.IsOrthonormalCols) (y : m → ℝ) :
    vecL2Norm (Wᵀ *ᵥ y) ≤ vecL2Norm y :=
  Real.sqrt_le_sqrt (hW.vecL2NormSq_transpose_mulVec_le y)

end OrthonormalColsEuclidean

/-! ### 3. Unnormalized and scaled Restricted Isometry Property -/

section RestrictedIsometryDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Scaled Restricted Isometry Property of scale $C > 0$, sparsity order $s$, and distortion
$\delta \ge 0$: every $s$-sparse vector $v \in \mathbb{R}^n$ satisfies
$C(1 - \delta)\|v\|_2^2 \le \|A v\|_2^2 \le C(1 + \delta)\|v\|_2^2$. -/
def IsScaledRestrictedIsometry (A : Matrix m n ℝ) (C : ℝ) (s : ℕ) (δ : ℝ) : Prop :=
  0 < C ∧ 0 ≤ δ ∧ ∀ v : n → ℝ, IsSparseVec s v →
    C * (1 - δ) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) ∧
      vecL2NormSq (A *ᵥ v) ≤ C * (1 + δ) * vecL2NormSq v

/-- Definitional unfolding of `Matrix.IsScaledRestrictedIsometry`. -/
lemma isScaledRestrictedIsometry_def (A : Matrix m n ℝ) (C : ℝ) (s : ℕ) (δ : ℝ) :
    A.IsScaledRestrictedIsometry C s δ =
      (0 < C ∧ 0 ≤ δ ∧ ∀ v : n → ℝ, IsSparseVec s v →
        C * (1 - δ) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) ∧
          vecL2NormSq (A *ᵥ v) ≤ C * (1 + δ) * vecL2NormSq v) := rfl

@[simp, grind =] lemma isScaledRestrictedIsometry_iff {A : Matrix m n ℝ} {C : ℝ} {s : ℕ}
    {δ : ℝ} : A.IsScaledRestrictedIsometry C s δ ↔
      0 < C ∧ 0 ≤ δ ∧ ∀ v : n → ℝ, IsSparseVec s v →
        C * (1 - δ) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) ∧
          vecL2NormSq (A *ᵥ v) ≤ C * (1 + δ) * vecL2NormSq v := Iff.rfl

/-- Unnormalized Restricted Isometry Property of order $s$ with constant $\delta \ge 0$:
$(1 - \delta)\|v\|_2^2 \le \|A v\|_2^2 \le (1 + \delta)\|v\|_2^2$ for every $s$-sparse vector
$v \in \mathbb{R}^n$. -/
def IsRestrictedIsometry (A : Matrix m n ℝ) (s : ℕ) (δ : ℝ) : Prop :=
  IsScaledRestrictedIsometry A 1 s δ

/-- Definitional unfolding of `Matrix.IsRestrictedIsometry`. -/
lemma isRestrictedIsometry_def (A : Matrix m n ℝ) (s : ℕ) (δ : ℝ) :
    A.IsRestrictedIsometry s δ = A.IsScaledRestrictedIsometry 1 s δ := rfl

@[simp, grind =] lemma isRestrictedIsometry_iff {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ} :
    A.IsRestrictedIsometry s δ ↔ 0 ≤ δ ∧ ∀ v : n → ℝ, IsSparseVec s v →
      (1 - δ) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) ∧
        vecL2NormSq (A *ᵥ v) ≤ (1 + δ) * vecL2NormSq v := by
  simp [IsRestrictedIsometry, IsScaledRestrictedIsometry]

lemma IsScaledRestrictedIsometry.scale_pos {A : Matrix m n ℝ} {C : ℝ} {s : ℕ} {δ : ℝ}
    (h : A.IsScaledRestrictedIsometry C s δ) : 0 < C := h.1

lemma IsScaledRestrictedIsometry.delta_nonneg {A : Matrix m n ℝ} {C : ℝ} {s : ℕ} {δ : ℝ}
    (h : A.IsScaledRestrictedIsometry C s δ) : 0 ≤ δ := h.2.1

lemma IsScaledRestrictedIsometry.lower_bound {A : Matrix m n ℝ} {C : ℝ} {s : ℕ} {δ : ℝ}
    (h : A.IsScaledRestrictedIsometry C s δ) {v : n → ℝ} (hv : IsSparseVec s v) :
    C * (1 - δ) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) := (h.2.2 v hv).1

lemma IsScaledRestrictedIsometry.upper_bound {A : Matrix m n ℝ} {C : ℝ} {s : ℕ} {δ : ℝ}
    (h : A.IsScaledRestrictedIsometry C s δ) {v : n → ℝ} (hv : IsSparseVec s v) :
    vecL2NormSq (A *ᵥ v) ≤ C * (1 + δ) * vecL2NormSq v := (h.2.2 v hv).2

lemma IsRestrictedIsometry.delta_nonneg {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ}
    (h : A.IsRestrictedIsometry s δ) : 0 ≤ δ := (isRestrictedIsometry_iff.mp h).1

lemma IsRestrictedIsometry.lower_bound {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ}
    (h : A.IsRestrictedIsometry s δ) {v : n → ℝ} (hv : IsSparseVec s v) :
    (1 - δ) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) :=
  ((isRestrictedIsometry_iff.mp h).2 v hv).1

lemma IsRestrictedIsometry.upper_bound {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ}
    (h : A.IsRestrictedIsometry s δ) {v : n → ℝ} (hv : IsSparseVec s v) :
    vecL2NormSq (A *ᵥ v) ≤ (1 + δ) * vecL2NormSq v :=
  ((isRestrictedIsometry_iff.mp h).2 v hv).2

/-- Monotonicity of `Matrix.IsScaledRestrictedIsometry` in sparsity order and distortion. -/
lemma IsScaledRestrictedIsometry.mono {A : Matrix m n ℝ} {C : ℝ} {s₁ s₂ : ℕ}
    {δ₁ δ₂ : ℝ} (hs : s₁ ≤ s₂) (hδ : δ₁ ≤ δ₂)
    (h : A.IsScaledRestrictedIsometry C s₂ δ₁) :
    A.IsScaledRestrictedIsometry C s₁ δ₂ := by
  refine ⟨h.scale_pos, h.delta_nonneg.trans hδ, fun v hv ↦ ?_⟩
  obtain ⟨hL, hU⟩ := h.2.2 v (hv.mono hs)
  have hC := h.scale_pos.le; have hv0 := vecL2NormSq_nonneg v
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) hv0).trans hL,
    hU.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) hv0)⟩

/-- Monotonicity of `Matrix.IsRestrictedIsometry` in sparsity order and distortion. -/
lemma IsRestrictedIsometry.mono {A : Matrix m n ℝ} {s₁ s₂ : ℕ} {δ₁ δ₂ : ℝ}
    (hs : s₁ ≤ s₂) (hδ : δ₁ ≤ δ₂) (h : A.IsRestrictedIsometry s₂ δ₁) :
    A.IsRestrictedIsometry s₁ δ₂ :=
  IsScaledRestrictedIsometry.mono hs hδ h

/-- Scaling a matrix by a nonzero real $c$ scales its RIP factor by $c^2$. -/
theorem IsScaledRestrictedIsometry.smul {A : Matrix m n ℝ} {C : ℝ} {s : ℕ} {δ : ℝ}
    {c : ℝ} (hc : c ≠ 0) (h : A.IsScaledRestrictedIsometry C s δ) :
    (c • A).IsScaledRestrictedIsometry (c ^ 2 * C) s δ := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  refine ⟨mul_pos hc2 h.scale_pos, h.delta_nonneg, fun v hv ↦ ?_⟩
  rw [smul_mulVec_eq, vecL2NormSq_smul]
  obtain ⟨hL, hU⟩ := h.2.2 v hv
  exact ⟨by nlinarith, by nlinarith⟩

/-- Rescaling a $C$-scaled RIP matrix by $1 / \sqrt{C}$ produces an unnormalized RIP matrix. -/
theorem IsScaledRestrictedIsometry.isRestrictedIsometry_inv_sqrt {A : Matrix m n ℝ} {C : ℝ}
    {s : ℕ} {δ : ℝ} (h : A.IsScaledRestrictedIsometry C s δ) :
    ((Real.sqrt C)⁻¹ • A).IsRestrictedIsometry s δ := by
  have hsq_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr h.scale_pos
  have hscaled := h.smul (inv_ne_zero hsq_pos.ne')
  have hfac : (Real.sqrt C)⁻¹ ^ 2 * C = 1 := by
    rw [inv_pow, Real.sq_sqrt h.scale_pos.le, inv_mul_cancel₀ h.scale_pos.ne']
  rwa [hfac] at hscaled

lemma IsRestrictedIsometry.isScaledRestrictedIsometry_smul {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ}
    {c : ℝ} (hc : c ≠ 0) (h : A.IsRestrictedIsometry s δ) :
    (c • A).IsScaledRestrictedIsometry (c ^ 2) s δ := by
  simpa only [mul_one] using IsScaledRestrictedIsometry.smul hc h

/-- Bridge between scaled RIP with scale $|m|$ and empirical
`PaperLib.Matrix.HasRestrictedIsometry`. -/
theorem isScaledRestrictedIsometry_card_iff_hasRestrictedIsometry [Nonempty m]
    (A : Matrix m n ℝ) (s : ℕ) (δ : ℝ) :
    A.IsScaledRestrictedIsometry (Fintype.card m : ℝ) s δ ↔
      0 ≤ δ ∧ HasRestrictedIsometry A s δ := by
  have hm : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdn (v : n → ℝ) :
      vecL2NormSq (A *ᵥ v) = (Fintype.card m : ℝ) * designNormSq A v := by
    rw [card_mul_designNormSq, vecL2NormSq_def]
  rw [isScaledRestrictedIsometry_iff, hasRestrictedIsometry_iff]
  refine ⟨fun ⟨_, hδ, h⟩ ↦ ⟨hδ, fun T hT v hv ↦ ?_⟩,
    fun ⟨hδ, h⟩ ↦ ⟨hm, hδ, fun v ⟨T, hT, hv⟩ ↦ ?_⟩⟩
  · obtain ⟨hL, hU⟩ := h v ⟨T, hT, hv⟩
    rw [hdn v, mul_assoc] at hL hU
    exact ⟨le_of_mul_le_mul_left hL hm, le_of_mul_le_mul_left hU hm⟩
  · obtain ⟨hL, hU⟩ := h T hT v hv
    rw [hdn v, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hL hm.le, mul_le_mul_of_nonneg_left hU hm.le⟩

/-- Every matrix with orthonormal columns satisfies `Matrix.IsRestrictedIsometry` of any order $s$
and any distortion $\delta \ge 0$. -/
theorem IsOrthonormalCols.isRestrictedIsometry [DecidableEq n] {W : Matrix m n ℝ}
    (hW : W.IsOrthonormalCols) (s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    W.IsRestrictedIsometry s δ := by
  rw [isRestrictedIsometry_iff]
  refine ⟨hδ, fun v _ ↦ ?_⟩
  rw [hW.vecL2NormSq_mulVec]
  have hv := vecL2NormSq_nonneg v
  exact ⟨by nlinarith, by nlinarith⟩

/-- Non-vacuity positive and negative witnesses for `Matrix.IsRestrictedIsometry` on `Fin 2`. -/
theorem exists_isRestrictedIsometry_and_not_fin2 :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsRestrictedIsometry 2 0) ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℝ, ¬ A.IsRestrictedIsometry 1 (1 / 2)) := by
  refine ⟨⟨1, isOrthonormalCols_one.isRestrictedIsometry 2 le_rfl⟩, ⟨0, fun h ↦ ?_⟩⟩
  have hsp : IsSparseVec 1 (![1, 0] : Fin 2 → ℝ) :=
    ⟨{0}, by simp, fun j hj ↦ by fin_cases j <;> simp_all⟩
  have h1 := h.lower_bound hsp
  have hsq : vecL2NormSq (![1, 0] : Fin 2 → ℝ) = 1 := by
    rw [vecL2NormSq_def, Fin.sum_univ_two]; norm_num
  rw [zero_mulVec, vecL2NormSq_zero, hsq] at h1; linarith

/-- Non-vacuity positive and negative witnesses for `Matrix.IsScaledRestrictedIsometry` on `Fin 2`.
-/
theorem exists_isScaledRestrictedIsometry_and_not_fin2 :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsScaledRestrictedIsometry 4 2 0) ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℝ, ¬ A.IsScaledRestrictedIsometry 1 1 (1 / 2)) := by
  refine ⟨⟨(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), ?_⟩,
    exists_isRestrictedIsometry_and_not_fin2.2⟩
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    (isOrthonormalCols_one.isRestrictedIsometry 2 le_rfl).isScaledRestrictedIsometry_smul
      two_ne_zero

end RestrictedIsometryDefs

/-! ### 4. Support-restricted operator, cross-Gram, and shifted-Gram inequalities -/

section RestrictedOperatorAndGramBounds

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Sparse forward Euclidean operator bound $\|A v\|_2 \le \sqrt{1 + \delta}\,\|v\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_mulVec_le {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry s δ) {v : n → ℝ} (hv : IsSparseVec s v) :
    vecL2Norm (A *ᵥ v) ≤ Real.sqrt (1 + δ) * vecL2Norm v := by
  rw [vecL2Norm_def, vecL2Norm_def, ← Real.sqrt_mul (by linarith [hA.delta_nonneg])]
  exact Real.sqrt_le_sqrt (hA.upper_bound hv)

/-- Support-restricted transpose operator bound
$\|(A^\top y)_J\|_2 \le \sqrt{1 + \delta}\,\|y\|_2$ whenever $|J| \le s$. -/
theorem IsRestrictedIsometry.vecL2Norm_vecRestrict_transpose_mulVec_le [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ)
    {J : Finset n} (hJ : J.card ≤ s) (y : m → ℝ) :
    vecL2Norm (vecRestrict J (Aᵀ *ᵥ y)) ≤ Real.sqrt (1 + δ) * vecL2Norm y := by
  set u : n → ℝ := vecRestrict J (Aᵀ *ᵥ y)
  have hu_sparse : IsSparseVec s u := (isSparseVec_vecRestrict J _).mono hJ
  have hsq : vecL2NormSq u = dotProduct (A *ᵥ u) y := by
    rw [dotProduct_mulVec_eq_transpose, vecL2NormSq_eq_dotProduct, dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ J <;> simp [u, hj]
  have hineq : (vecL2Norm u) ^ 2 ≤ (Real.sqrt (1 + δ) * vecL2Norm y) * vecL2Norm u := calc
    (vecL2Norm u) ^ 2 = dotProduct (A *ᵥ u) y := by rw [sq_vecL2Norm, hsq]
    _ ≤ |dotProduct (A *ᵥ u) y| := le_abs_self _
    _ ≤ vecL2Norm (A *ᵥ u) * vecL2Norm y := abs_dotProduct_le_vecL2Norm_mul _ _
    _ ≤ (Real.sqrt (1 + δ) * vecL2Norm u) * vecL2Norm y :=
        mul_le_mul_of_nonneg_right (hA.vecL2Norm_mulVec_le hu_sparse) (vecL2Norm_nonneg y)
    _ = (Real.sqrt (1 + δ) * vecL2Norm y) * vecL2Norm u := by ring
  rcases eq_or_lt_of_le (vecL2Norm_nonneg u) with hu0 | hu_pos
  · rw [← hu0]; exact mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg y)
  · nlinarith

private lemma abs_gram_sub_bilinear_le {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry s δ) {J : Finset n} (hJ : J.card ≤ s)
    {u v : n → ℝ} (hu : ∀ j ∉ J, u j = 0) (hv : ∀ j ∉ J, v j = 0) :
    |dotProduct (A *ᵥ u) (A *ᵥ v) - dotProduct u v| ≤ δ * vecL2Norm u * vecL2Norm v := by
  by_cases hu0 : u = 0; · simp [hu0]
  by_cases hv0 : v = 0; · simp [hv0]
  have ha : 0 < vecL2Norm u := lt_of_le_of_ne (vecL2Norm_nonneg u) fun h ↦
    hu0 (vecL2Norm_eq_zero_iff.mp h.symm)
  have hb : 0 < vecL2Norm v := lt_of_le_of_ne (vecL2Norm_nonneg v) fun h ↦
    hv0 (vecL2Norm_eq_zero_iff.mp h.symm)
  set u' : n → ℝ := (vecL2Norm u)⁻¹ • u; set v' : n → ℝ := (vecL2Norm v)⁻¹ • v
  have hu'_sq : vecL2NormSq u' = 1 := by
    rw [vecL2NormSq_smul, inv_pow, ← sq_vecL2Norm, inv_mul_cancel₀ (sq_pos_of_pos ha).ne']
  have hv'_sq : vecL2NormSq v' = 1 := by
    rw [vecL2NormSq_smul, inv_pow, ← sq_vecL2Norm, inv_mul_cancel₀ (sq_pos_of_pos hb).ne']
  have hadd_sp : IsSparseVec s (u' + v') :=
    ⟨J, hJ, fun j hj ↦ by simp [u', v', hu j hj, hv j hj]⟩
  have hsub_sp : IsSparseVec s (u' - v') :=
    ⟨J, hJ, fun j hj ↦ by simp [u', v', hu j hj, hv j hj]⟩
  have hQadd : |vecL2NormSq (A *ᵥ (u' + v')) - vecL2NormSq (u' + v')| ≤
      δ * vecL2NormSq (u' + v') :=
    abs_le.mpr ⟨by linarith [hA.lower_bound hadd_sp], by linarith [hA.upper_bound hadd_sp]⟩
  have hQsub : |vecL2NormSq (A *ᵥ (u' - v')) - vecL2NormSq (u' - v')| ≤
      δ * vecL2NormSq (u' - v') :=
    abs_le.mpr ⟨by linarith [hA.lower_bound hsub_sp], by linarith [hA.upper_bound hsub_sp]⟩
  have hpol : 4 * (dotProduct (A *ᵥ u') (A *ᵥ v') - dotProduct u' v') =
      (vecL2NormSq (A *ᵥ (u' + v')) - vecL2NormSq (u' + v')) -
        (vecL2NormSq (A *ᵥ (u' - v')) - vecL2NormSq (u' - v')) := by
    rw [mulVec_add, mulVec_sub, vecL2NormSq_add, vecL2NormSq_sub,
      vecL2NormSq_add, vecL2NormSq_sub]; ring
  have hpar : vecL2NormSq (u' + v') + vecL2NormSq (u' - v') = 4 := by
    rw [vecL2NormSq_add, vecL2NormSq_sub, hu'_sq, hv'_sq]; ring
  have hunit : |dotProduct (A *ᵥ u') (A *ᵥ v') - dotProduct u' v'| ≤ δ := by
    have h4 : |4 * (dotProduct (A *ᵥ u') (A *ᵥ v') - dotProduct u' v')| ≤ 4 * δ := by
      rw [hpol]
      calc |(vecL2NormSq (A *ᵥ (u' + v')) - vecL2NormSq (u' + v')) -
            (vecL2NormSq (A *ᵥ (u' - v')) - vecL2NormSq (u' - v'))|
        _ ≤ |vecL2NormSq (A *ᵥ (u' + v')) - vecL2NormSq (u' + v')| +
            |vecL2NormSq (A *ᵥ (u' - v')) - vecL2NormSq (u' - v')| := abs_sub _ _
        _ ≤ δ * vecL2NormSq (u' + v') + δ * vecL2NormSq (u' - v') := add_le_add hQadd hQsub
        _ = 4 * δ := by rw [← mul_add, hpar, mul_comm]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4; linarith
  have hscale : dotProduct (A *ᵥ u) (A *ᵥ v) - dotProduct u v =
      vecL2Norm u * vecL2Norm v * (dotProduct (A *ᵥ u') (A *ᵥ v') - dotProduct u' v') := by
    simp only [u', v', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [ha.ne', hb.ne']
  rw [hscale, abs_mul, abs_of_pos (mul_pos ha hb)]; nlinarith [mul_pos ha hb]

/-- Disjoint-support near-orthogonality: if $u, v$ are supported on disjoint sets $S, T$ with
$|S \cup T| \le s$, then $|(A u) \cdot (A v)| \le \delta \|u\|_2 \|v\|_2$. -/
theorem IsRestrictedIsometry.abs_dotProduct_mulVec_le_of_disjoint [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ)
    {S T : Finset n} (hdisj : Disjoint S T) (hcard : (S ∪ T).card ≤ s)
    {u v : n → ℝ} (hu : ∀ j ∉ S, u j = 0) (hv : ∀ j ∉ T, v j = 0) :
    |dotProduct (A *ᵥ u) (A *ᵥ v)| ≤ δ * vecL2Norm u * vecL2Norm v := by
  have hdot0 : dotProduct u v = 0 := Finset.sum_eq_zero fun j _ ↦ by
    by_cases hjS : j ∈ S
    · simp [hv j (Finset.disjoint_left.mp hdisj hjS)]
    · simp [hu j hjS]
  simpa only [hdot0, sub_zero] using abs_gram_sub_bilinear_le hA hcard
    (fun j hj ↦ hu j fun h ↦ hj (Finset.mem_union_left T h))
    (fun j hj ↦ hv j fun h ↦ hj (Finset.mem_union_right S h))

/-- Restricted Gram perturbation bound: if $|J| \le s$ and $v$ is supported on $J$, then
$\|(A^\top A v)_J - v\|_2 \le \delta \|v\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_vecRestrict_gram_sub_le [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ)
    {J : Finset n} (hJ : J.card ≤ s) {v : n → ℝ} (hv : ∀ j ∉ J, v j = 0) :
    vecL2Norm (vecRestrict J (Aᵀ *ᵥ (A *ᵥ v)) - v) ≤ δ * vecL2Norm v := by
  set w : n → ℝ := vecRestrict J (Aᵀ *ᵥ (A *ᵥ v)) - v
  have hw_supp : ∀ j ∉ J, w j = 0 := fun j hj ↦ by simp [w, hj, hv j hj]
  have hsq : vecL2NormSq w = dotProduct (A *ᵥ w) (A *ᵥ v) - dotProduct w v := by
    rw [dotProduct_mulVec_eq_transpose, vecL2NormSq_eq_dotProduct, ← dotProduct_sub,
      dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ J <;> simp [w, hj, hv]
  have hineq : (vecL2Norm w) ^ 2 ≤ (δ * vecL2Norm v) * vecL2Norm w := calc
    (vecL2Norm w) ^ 2 = dotProduct (A *ᵥ w) (A *ᵥ v) - dotProduct w v := by
      rw [sq_vecL2Norm, hsq]
    _ ≤ |dotProduct (A *ᵥ w) (A *ᵥ v) - dotProduct w v| := le_abs_self _
    _ ≤ δ * vecL2Norm w * vecL2Norm v := abs_gram_sub_bilinear_le hA hJ hw_supp hv
    _ = (δ * vecL2Norm v) * vecL2Norm w := by ring
  rcases eq_or_lt_of_le (vecL2Norm_nonneg w) with hw0 | hw_pos
  · rw [← hw0]; exact mul_nonneg hA.delta_nonneg (vecL2Norm_nonneg v)
  · nlinarith

/-- General shifted restricted Gram bound: for any scalars $\alpha, \beta \in \mathbb{R}$,
any support $J$ with $|J| \le s$, and any $v$ supported on $J$,
$\|(\alpha A^\top A v + \beta v)_J\|_2 \le (|\alpha + \beta| + |\alpha|\,\delta)\|v\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_vecRestrict_shifted_gram_le_abs [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ)
    (α β : ℝ) {J : Finset n} (hJ : J.card ≤ s) {v : n → ℝ} (hv : ∀ j ∉ J, v j = 0) :
    vecL2Norm (vecRestrict J (α • (Aᵀ *ᵥ (A *ᵥ v)) + β • v)) ≤
      (|α + β| + |α| * δ) * vecL2Norm v := by
  have hdecomp : vecRestrict J (α • (Aᵀ *ᵥ (A *ᵥ v)) + β • v) =
      (α + β) • v + α • (vecRestrict J (Aᵀ *ᵥ (A *ᵥ v)) - v) := by
    rw [vecRestrict_add, vecRestrict_smul, vecRestrict_smul,
      vecRestrict_eq_self_of_support_subset hv]
    ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [hdecomp]
  calc vecL2Norm ((α + β) • v + α • (vecRestrict J (Aᵀ *ᵥ (A *ᵥ v)) - v))
    _ ≤ vecL2Norm ((α + β) • v) +
        vecL2Norm (α • (vecRestrict J (Aᵀ *ᵥ (A *ᵥ v)) - v)) := vecL2Norm_add_le _ _
    _ = |α + β| * vecL2Norm v + |α| * vecL2Norm (vecRestrict J (Aᵀ *ᵥ (A *ᵥ v)) - v) := by
        rw [vecL2Norm_smul, vecL2Norm_smul]
    _ ≤ |α + β| * vecL2Norm v + |α| * (δ * vecL2Norm v) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (hA.vecL2Norm_vecRestrict_gram_sub_le hJ hv) (abs_nonneg α))
    _ = (|α + β| + |α| * δ) * vecL2Norm v := by ring

/-- Shifted restricted Gram bound specialized to $\alpha \ge 0$:
$\|(\alpha A^\top A v + \beta v)_J\|_2 \le (|\alpha + \beta| + \alpha\delta)\|v\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_vecRestrict_shifted_gram_le [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ)
    {α : ℝ} (hα : 0 ≤ α) (β : ℝ) {J : Finset n} (hJ : J.card ≤ s)
    {v : n → ℝ} (hv : ∀ j ∉ J, v j = 0) :
    vecL2Norm (vecRestrict J (α • (Aᵀ *ᵥ (A *ᵥ v)) + β • v)) ≤
      (|α + β| + α * δ) * vecL2Norm v := by
  simpa only [abs_of_nonneg hα] using
    hA.vecL2Norm_vecRestrict_shifted_gram_le_abs α β hJ hv

end RestrictedOperatorAndGramBounds

/-! ### 5. Best $s$-term approximation and Candès (2008) noisy $\ell_1$ recovery -/

section BestSparseApproxHelpers

private lemma vecRestrict_list_sum_apply {n : Type*} [DecidableEq n] (h : n → ℝ) :
    ∀ L : List (Finset n), L.Pairwise Disjoint → ∀ j : n,
      (L.map (fun B ↦ vecRestrict B h)).sum j = if ∃ B ∈ L, j ∈ B then h j else 0
  | [], _, j => by simp
  | B :: rest, hpair, j => by
      rw [List.pairwise_cons] at hpair
      rw [List.map_cons, List.sum_cons, Pi.add_apply, vecRestrict_apply,
        vecRestrict_list_sum_apply h rest hpair.2 j]
      by_cases hjB : j ∈ B
      · have hnot : ¬ ∃ B' ∈ rest, j ∈ B' := fun ⟨B', hB', hjB'⟩ ↦
          Finset.disjoint_left.mp (hpair.1 B' hB') hjB hjB'
        simp [hjB, hnot]
      · simp [hjB]

private lemma vecL2Norm_list_sum_le {n : Type*} [Fintype n] (L : List (n → ℝ)) :
    vecL2Norm L.sum ≤ (L.map vecL2Norm).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      exact (vecL2Norm_add_le x xs.sum).trans (add_le_add le_rfl ih)

private lemma mulVec_list_sum {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (L : List (n → ℝ)) : A *ᵥ L.sum = (L.map (A *ᵥ ·)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => rw [List.sum_cons, mulVec_add, ih, List.map_cons, List.sum_cons]

private lemma abs_dotProduct_list_sum_le {m : Type*} [Fintype m]
    (u : m → ℝ) (L : List (m → ℝ)) :
    |dotProduct u L.sum| ≤ (L.map fun x ↦ |dotProduct u x|).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      rw [List.sum_cons, dotProduct_add, List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private lemma exists_top_subset_of_finset {n : Type*} [DecidableEq n] (s : ℕ) (h : n → ℝ)
    (R : Finset n) :
    ∃ B : Finset n, B ⊆ R ∧ B.card = min s R.card ∧
      ∀ i ∈ B, ∀ j ∈ R \ B, |h j| ≤ |h i| := by
  obtain ⟨S, hS⟩ := exists_isTopMagnitudeSupport s (fun i : R ↦ h i.val)
  obtain ⟨hScard, hSmax⟩ := isTopMagnitudeSupport_iff.mp hS
  refine ⟨S.map (Function.Embedding.subtype _), fun x hx ↦ ?_, ?_, fun i hi j hj ↦ ?_⟩
  · rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.property
  · rw [Finset.card_map, hScard, Fintype.card_coe]
  · rcases Finset.mem_map.mp hi with ⟨a, haS, rfl⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hjR, hjB⟩
    exact hSmax a haS ⟨j, hjR⟩ fun hm ↦ hjB (Finset.mem_map.mpr ⟨⟨j, hjR⟩, hm, rfl⟩)

end BestSparseApproxHelpers

section BestSparseApproxAndCandes

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Best $s$-term coordinate approximation $v_s$ obtained by restricting $v$ to a top-magnitude
support of size $\min(s, |n|)$. -/
noncomputable def bestSparseApprox [DecidableEq n] (s : ℕ) (v : n → ℝ) : n → ℝ :=
  vecRestrict (Classical.choose (exists_isTopMagnitudeSupport s v)) v

/-- Definitional unfolding of `Matrix.bestSparseApprox`. -/
lemma bestSparseApprox_def [DecidableEq n] (s : ℕ) (v : n → ℝ) :
    bestSparseApprox s v = vecRestrict (Classical.choose (exists_isTopMagnitudeSupport s v)) v :=
  rfl

/-- The best $s$-term approximation `Matrix.bestSparseApprox s v` is $s$-sparse. -/
theorem isSparseVec_bestSparseApprox [DecidableEq n] (s : ℕ) (v : n → ℝ) :
    IsSparseVec s (bestSparseApprox s v) := by
  have hS := Classical.choose_spec (exists_isTopMagnitudeSupport s v)
  rw [bestSparseApprox_def]
  exact (isSparseVec_vecRestrict _ v).mono ((isTopMagnitudeSupport_iff.mp hS).1.le.trans
    (min_le_left s (Fintype.card n)))

private lemma sum_abs_le_of_isTopMagnitudeSupport {s : ℕ} {v : n → ℝ}
    {S : Finset n} (hS : IsTopMagnitudeSupport s v S) {T : Finset n} (hT : T.card ≤ s) :
    vecL1NormOn T v ≤ vecL1NormOn S v := by
  classical
  obtain ⟨hScard, hSmax⟩ := isTopMagnitudeSupport_iff.mp hS
  have hT_le_S : T.card ≤ S.card := hScard ▸ le_min hT (Finset.card_le_univ T)
  have hcard_sdiff : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T; rw [Finset.inter_comm S T] at h2; omega
  have hsdiff_le : (∑ i' ∈ T \ S, |v i'|) ≤ ∑ i ∈ S \ T, |v i| := by
    by_cases hemp : (T \ S) = ∅
    · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (T \ S) (fun i' ↦ |v i'|)
      (Finset.ne_empty_iff_nonempty.mp hemp)
    exact ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
      (nsmul_le_nsmul_left (abs_nonneg (v i₀)) hcard_sdiff)).trans <|
      Finset.card_nsmul_le_sum (S \ T) (fun i ↦ |v i|) |v i₀| fun i hi ↦
        hSmax i (Finset.mem_sdiff.mp hi).1 i₀ (Finset.mem_sdiff.mp hi₀).2
  rw [vecL1NormOn_def, vecL1NormOn_def]
  have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter T S) (f := fun i ↦ |v i|)).symm
  have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter S T) (f := fun i ↦ |v i|)).symm
  rw [Finset.sdiff_union_inter] at h1 h2; rw [Finset.inter_comm S T] at h2; linarith

/-- $\ell_1$ optimality of `Matrix.bestSparseApprox`: for every $s$-sparse vector $w$,
$\|v - v_s\|_1 \le \|v - w\|_1$. -/
theorem vecL1Norm_sub_bestSparseApprox_le_of_isSparseVec [DecidableEq n] {s : ℕ}
    (v : n → ℝ) {w : n → ℝ} (hw : IsSparseVec s w) :
    vecL1Norm (v - bestSparseApprox s v) ≤ vecL1Norm (v - w) := by
  obtain ⟨T, hT, hw0⟩ := hw
  have hS := Classical.choose_spec (exists_isTopMagnitudeSupport s v)
  rw [bestSparseApprox_def, vecL1Norm_sub_vecRestrict, vecL1NormCompl_def]
  have hle : vecL1NormCompl T v ≤ vecL1Norm (v - w) := by
    rw [← vecL1NormCompl_sub_eq_of_support_subset hw0]
    exact sub_le_self _ (vecL1NormOn_nonneg T (v - w))
  rw [vecL1NormCompl_def] at hle
  linarith [sum_abs_le_of_isTopMagnitudeSupport hS hT]

private lemma exists_decreasing_block_partition [DecidableEq n] {s : ℕ} (hs : 0 < s)
    (h : n → ℝ) (R : Finset n) :
    ∃ L : List (Finset n),
      (∀ B ∈ L, B ⊆ R ∧ B.card ≤ s) ∧
      L.Pairwise Disjoint ∧
      (∀ j ∈ R, ∃ B ∈ L, j ∈ B) ∧
      (L.tail.map fun B ↦ vecL2Norm (vecRestrict B h)).sum ≤
        vecL1NormOn R h / Real.sqrt s := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind k ih =>
      by_cases hR : R = ∅
      · exact ⟨[], by simp [hR], List.Pairwise.nil, by simp [hR], by simp [hR]⟩
      by_cases hle : R.card ≤ s
      · refine ⟨[R], fun B hB ↦ ?_, List.pairwise_singleton _ _,
          fun j hj ↦ ⟨R, by simp, hj⟩,
          div_nonneg (vecL1NormOn_nonneg R h) (Real.sqrt_nonneg _)⟩
        rw [List.mem_singleton.mp hB]; exact ⟨Finset.Subset.rfl, hle⟩
      have hlt : s < R.card := Nat.lt_of_not_ge hle
      obtain ⟨B₁, hB₁_sub, hB₁_card, hB₁_max⟩ := exists_top_subset_of_finset s h R
      have hB₁_eq : B₁.card = s := by rw [hB₁_card, min_eq_left hlt.le]
      set R' : Finset n := R \ B₁
      have hR'_card : R'.card < k := by
        rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega
      have hR'_ne : R'.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega)
      obtain ⟨L', hL'_sub, hL'_disj, hL'_cov, hL'_sum⟩ := ih R'.card hR'_card R' rfl
      cases L' with
      | nil =>
          obtain ⟨j₀, hj₀⟩ := hR'_ne
          rcases hL'_cov j₀ hj₀ with ⟨_, hmem, _⟩; exact (List.not_mem_nil hmem).elim
      | cons B₂ rest =>
          have hB₂_sub : B₂ ⊆ R' := (hL'_sub B₂ (List.mem_cons_self ..)).1
          have hB₂_card : B₂.card ≤ s := (hL'_sub B₂ (List.mem_cons_self ..)).2
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
          have hB₂_le : vecL2Norm (vecRestrict B₂ h) ≤ vecL1NormOn B₁ h / Real.sqrt s := by
            have hpt : ∀ j ∈ B₂, |h j| ≤ vecL1NormOn B₁ h / s := fun j hj ↦ by
              rw [le_div_iff₀ hs_pos]
              have hsum := Finset.card_nsmul_le_sum B₁ (fun i ↦ |h i|) |h j| fun i hi ↦
                hB₁_max i hi j (hB₂_sub hj)
              simp only [nsmul_eq_mul, hB₁_eq] at hsum; rw [vecL1NormOn_def]; linarith
            have hsq : vecL2NormSq (vecRestrict B₂ h) ≤
                (vecL1NormOn B₁ h / Real.sqrt s) ^ 2 := by
              rw [vecL2NormSq_vecRestrict, div_pow, Real.sq_sqrt hs_pos.le]
              calc ∑ j ∈ B₂, h j ^ 2
                _ ≤ ∑ _j ∈ B₂, (vecL1NormOn B₁ h / s) ^ 2 :=
                    Finset.sum_le_sum fun j hj ↦ by
                      rw [← sq_abs (h j)]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hpt j hj) 2
                _ = B₂.card * (vecL1NormOn B₁ h / s) ^ 2 := by simp
                _ ≤ s * (vecL1NormOn B₁ h / s) ^ 2 :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB₂_card) (sq_nonneg _)
                _ = (vecL1NormOn B₁ h) ^ 2 / s := by field_simp [hs_pos.ne']
            rw [vecL2Norm_def]
            exact (Real.sqrt_le_sqrt hsq).trans_eq
              (Real.sqrt_sq (div_nonneg (vecL1NormOn_nonneg B₁ h) (Real.sqrt_nonneg _)))
          refine ⟨B₁ :: B₂ :: rest, ?_, ?_, ?_, ?_⟩
          · intro B hB; rcases List.mem_cons.mp hB with rfl | hB'
            · exact ⟨hB₁_sub, hB₁_eq.le⟩
            · exact ⟨(hL'_sub B hB').1.trans Finset.sdiff_subset, (hL'_sub B hB').2⟩
          · refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, hL'_disj⟩
            exact Finset.disjoint_left.mpr fun j hjB₁ hjB ↦
              (Finset.mem_sdiff.mp ((hL'_sub B hB).1 hjB)).2 hjB₁
          · intro j hj; by_cases hjB₁ : j ∈ B₁
            · exact ⟨B₁, List.mem_cons_self .., hjB₁⟩
            · obtain ⟨B, hB, hjB⟩ := hL'_cov j (Finset.mem_sdiff.mpr ⟨hj, hjB₁⟩)
              exact ⟨B, List.mem_cons_of_mem _ hB, hjB⟩
          · have hsplit : vecL1NormOn B₁ h + vecL1NormOn R' h = vecL1NormOn R h := by
              rw [vecL1NormOn_def, vecL1NormOn_def, vecL1NormOn_def,
                ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁_sub]
            rw [List.tail_cons, List.map_cons, List.sum_cons]
            rw [List.tail_cons] at hL'_sum
            exact (add_le_add hB₂_le hL'_sum).trans_eq (by rw [← add_div, hsplit])

private lemma candes_cone_bound (T₀ : Finset n) {z zHat : n → ℝ}
    (hl1 : vecL1Norm zHat ≤ vecL1Norm z) :
    vecL1NormCompl T₀ (zHat - z) ≤ vecL1NormOn T₀ (zHat - z) + 2 * vecL1NormCompl T₀ z := by
  classical
  have h1 : vecL1NormOn T₀ z - vecL1NormOn T₀ (zHat - z) ≤ vecL1NormOn T₀ zHat := by
    have := vecL1NormOn_sub_le T₀ z zHat
    have hsub : z - zHat = -(zHat - z) := by abel
    rw [hsub, vecL1NormOn_neg] at this; linarith
  have h2 : vecL1NormCompl T₀ (zHat - z) - vecL1NormCompl T₀ z ≤
      vecL1NormCompl T₀ zHat := by
    rw [vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormCompl_eq_vecL1NormOn_compl,
      vecL1NormCompl_eq_vecL1NormOn_compl]
    have := vecL1NormOn_sub_le T₀ᶜ (zHat - z) (-z)
    have hadd : (zHat - z) - (-z) = zHat := by abel
    rw [vecL1NormOn_neg, hadd] at this; exact this
  linarith [vecL1NormOn_add_vecL1NormCompl T₀ z, vecL1NormOn_add_vecL1NormCompl T₀ zHat]

private lemma candes_tail_decomposition [DecidableEq n] {s : ℕ} (hs : 0 < s)
    (T₀ : Finset n) (h : n → ℝ) :
    ∃ (T₁ : Finset n) (tail : List (Finset n)),
      Disjoint T₀ T₁ ∧ T₁.card ≤ s ∧
      (∀ B ∈ tail, B.card ≤ s ∧ Disjoint T₀ B ∧ Disjoint T₁ B) ∧
      h = vecRestrict (T₀ ∪ T₁) h + (tail.map fun B ↦ vecRestrict B h).sum ∧
      (tail.map fun B ↦ vecL2Norm (vecRestrict B h)).sum ≤
        vecL1NormCompl T₀ h / Real.sqrt s := by
  obtain ⟨L, hL_sub, hL_disj, hL_cov, hL_sum⟩ := exists_decreasing_block_partition hs h T₀ᶜ
  set T₁ : Finset n := L.headD ∅; set tail : List (Finset n) := L.tail
  have hT₁_sub : T₁ ⊆ T₀ᶜ := by
    cases L with
    | nil => exact Finset.empty_subset _
    | cons B _ => exact (hL_sub B (List.mem_cons_self ..)).1
  have hT₁_card : T₁.card ≤ s := by
    cases L with
    | nil => simp [T₁]
    | cons B _ => exact (hL_sub B (List.mem_cons_self ..)).2
  have hdisj01 : Disjoint T₀ T₁ :=
    Finset.disjoint_right.mpr fun j hj₁ ↦ Finset.mem_compl.mp (hT₁_sub hj₁)
  refine ⟨T₁, tail, hdisj01, hT₁_card, ?_, ?_, ?_⟩
  · intro B hB; cases L with
    | nil => exact (List.not_mem_nil hB).elim
    | cons _ _ =>
        simp only [tail, List.tail_cons] at hB
        have hB' := hL_sub B (List.mem_cons_of_mem _ hB)
        exact ⟨hB'.2, Finset.disjoint_right.mpr fun j hj ↦ Finset.mem_compl.mp (hB'.1 hj),
          (List.pairwise_cons.mp hL_disj).1 B hB⟩
  · have hL_eq : vecRestrict T₀ᶜ h = (L.map fun B ↦ vecRestrict B h).sum := by
      ext j; rw [vecRestrict_list_sum_apply h L hL_disj j, vecRestrict_apply]
      by_cases hj : j ∈ T₀ᶜ
      · simp [hj, hL_cov j hj]
      · have hnot : ¬ ∃ B ∈ L, j ∈ B := fun ⟨B, hB, hjB⟩ ↦ hj ((hL_sub B hB).1 hjB)
        simp [hj, hnot]
    have hsplit : vecRestrict (T₀ ∪ T₁) h = vecRestrict T₀ h + vecRestrict T₁ h := by
      ext j; by_cases hj0 : j ∈ T₀ <;> by_cases hj1 : j ∈ T₁
      · exact (Finset.disjoint_left.mp hdisj01 hj0 hj1).elim
      · simp [hj0, hj1]
      · simp [hj0, hj1]
      · simp [hj0, hj1]
    have hht : (L.map fun B ↦ vecRestrict B h).sum =
        vecRestrict T₁ h + (tail.map fun B ↦ vecRestrict B h).sum := by
      cases L <;> simp [T₁, tail]
    calc h = vecRestrict T₀ h + vecRestrict T₀ᶜ h := (vecRestrict_add_compl T₀ h).symm
      _ = vecRestrict T₀ h + (vecRestrict T₁ h + (tail.map fun B ↦ vecRestrict B h).sum) := by
          rw [hL_eq, hht]
      _ = vecRestrict (T₀ ∪ T₁) h + (tail.map fun B ↦ vecRestrict B h).sum := by
          rw [hsplit, add_assoc]
  · rwa [vecL1NormCompl_eq_vecL1NormOn_compl]

private lemma candes_cross_term_le [DecidableEq n] {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry (2 * s) δ) {T₀ T₁ : Finset n} (hdisj01 : Disjoint T₀ T₁)
    (hT₀_card : T₀.card ≤ s) (hT₁_card : T₁.card ≤ s) {tail : List (Finset n)}
    (htail : ∀ B ∈ tail, B.card ≤ s ∧ Disjoint T₀ B ∧ Disjoint T₁ B) (h : n → ℝ) :
    |dotProduct (A *ᵥ vecRestrict (T₀ ∪ T₁) h)
        (A *ᵥ (tail.map fun B ↦ vecRestrict B h).sum)| ≤
      Real.sqrt 2 * δ * vecL2Norm (vecRestrict (T₀ ∪ T₁) h) *
        (tail.map fun B ↦ vecL2Norm (vecRestrict B h)).sum := by
  have hsplit01 : vecRestrict (T₀ ∪ T₁) h = vecRestrict T₀ h + vecRestrict T₁ h := by
    ext j; by_cases hj0 : j ∈ T₀ <;> by_cases hj1 : j ∈ T₁
    · exact (Finset.disjoint_left.mp hdisj01 hj0 hj1).elim
    · simp [hj0, hj1]
    · simp [hj0, hj1]
    · simp [hj0, hj1]
  have hnorm01_sum : vecL2Norm (vecRestrict T₀ h) + vecL2Norm (vecRestrict T₁ h) ≤
      Real.sqrt 2 * vecL2Norm (vecRestrict (T₀ ∪ T₁) h) := by
    have hsq01 : vecL2NormSq (vecRestrict (T₀ ∪ T₁) h) =
        vecL2NormSq (vecRestrict T₀ h) + vecL2NormSq (vecRestrict T₁ h) := by
      rw [vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict,
        Finset.sum_union hdisj01]
    refine (sq_le_sq₀ (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, sq_vecL2Norm, hsq01]
    nlinarith [sq_nonneg (vecL2Norm (vecRestrict T₀ h) - vecL2Norm (vecRestrict T₁ h)),
      sq_vecL2Norm (vecRestrict T₀ h), sq_vecL2Norm (vecRestrict T₁ h)]
  rw [mulVec_list_sum, List.map_map]
  refine (abs_dotProduct_list_sum_le _ _).trans ?_; rw [List.map_map]
  have hterm : ∀ B ∈ tail,
      |dotProduct (A *ᵥ vecRestrict (T₀ ∪ T₁) h) (A *ᵥ vecRestrict B h)| ≤
        (Real.sqrt 2 * δ * vecL2Norm (vecRestrict (T₀ ∪ T₁) h)) *
          vecL2Norm (vecRestrict B h) := by
    intro B hB; obtain ⟨hB_card, hB0, hB1⟩ := htail B hB
    have hb0 := hA.abs_dotProduct_mulVec_le_of_disjoint hB0
      (by rw [Finset.card_union_of_disjoint hB0]; omega)
      (fun j hj ↦ by simp [hj]) (fun j hj ↦ by simp [hj]) (u := vecRestrict T₀ h)
      (v := vecRestrict B h)
    have hb1 := hA.abs_dotProduct_mulVec_le_of_disjoint hB1
      (by rw [Finset.card_union_of_disjoint hB1]; omega)
      (fun j hj ↦ by simp [hj]) (fun j hj ↦ by simp [hj]) (u := vecRestrict T₁ h)
      (v := vecRestrict B h)
    calc |dotProduct (A *ᵥ vecRestrict (T₀ ∪ T₁) h) (A *ᵥ vecRestrict B h)|
      _ = |dotProduct (A *ᵥ vecRestrict T₀ h) (A *ᵥ vecRestrict B h) +
            dotProduct (A *ᵥ vecRestrict T₁ h) (A *ᵥ vecRestrict B h)| := by
          rw [hsplit01, mulVec_add, add_dotProduct]
      _ ≤ |dotProduct (A *ᵥ vecRestrict T₀ h) (A *ᵥ vecRestrict B h)| +
          |dotProduct (A *ᵥ vecRestrict T₁ h) (A *ᵥ vecRestrict B h)| := abs_add_le _ _
      _ ≤ δ * vecL2Norm (vecRestrict T₀ h) * vecL2Norm (vecRestrict B h) +
          δ * vecL2Norm (vecRestrict T₁ h) * vecL2Norm (vecRestrict B h) := add_le_add hb0 hb1
      _ = δ * (vecL2Norm (vecRestrict T₀ h) + vecL2Norm (vecRestrict T₁ h)) *
          vecL2Norm (vecRestrict B h) := by ring
      _ ≤ δ * (Real.sqrt 2 * vecL2Norm (vecRestrict (T₀ ∪ T₁) h)) *
          vecL2Norm (vecRestrict B h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm01_sum hA.delta_nonneg)
            (vecL2Norm_nonneg _)
      _ = (Real.sqrt 2 * δ * vecL2Norm (vecRestrict (T₀ ∪ T₁) h)) *
          vecL2Norm (vecRestrict B h) := by ring
  have hlist_le : ∀ (xs : List (Finset n)) (c : ℝ) (f g : Finset n → ℝ),
      (∀ B ∈ xs, f B ≤ c * g B) → (xs.map f).sum ≤ c * (xs.map g).sum := by
    intro xs c f g hfg; induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact add_le_add (hfg x (List.mem_cons_self ..))
          (ih fun B hB ↦ hfg B (List.mem_cons_of_mem _ hB))
  exact hlist_le tail _ _ _ hterm

/-- **Candès (2008) deterministic noisy $\ell_1$ recovery theorem**: if $A$ satisfies
`Matrix.IsRestrictedIsometry A (2 * s) δ` with $s > 0$ and $\delta < \sqrt{2} - 1$, and
$\hat{z}$ satisfies $\|y - A z\|_2 \le \eta$, $\|y - A \hat{z}\|_2 \le \eta$, and
$\|\hat{z}\|_1 \le \|z\|_1$, then
$$\|z - \hat{z}\|_2 \le \frac{4\sqrt{1 + \delta}}{1 - (1 + \sqrt{2})\delta}\,\eta +
\frac{2\bigl(1 - (1 - \sqrt{2})\delta\bigr)}{\bigl(1 - (1 + \sqrt{2})\delta\bigr)\sqrt{s}}\,
\|z - z_s\|_1.$$ -/
theorem IsRestrictedIsometry.vecL2Norm_sub_le_candes [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {δ η : ℝ} {y : m → ℝ} {z zHat : n → ℝ}
    (hA : A.IsRestrictedIsometry (2 * s) δ) (hs : 0 < s) (hδ : δ < Real.sqrt 2 - 1)
    (hz : vecL2Norm (y - A *ᵥ z) ≤ η) (hzHat : vecL2Norm (y - A *ᵥ zHat) ≤ η)
    (hl1 : vecL1Norm zHat ≤ vecL1Norm z) :
    vecL2Norm (z - zHat) ≤
      (4 * Real.sqrt (1 + δ) / (1 - (1 + Real.sqrt 2) * δ)) * η +
        (2 * (1 - (1 - Real.sqrt 2) * δ) / (1 - (1 + Real.sqrt 2) * δ) / Real.sqrt s) *
          vecL1Norm (z - bestSparseApprox s z) := by
  set T₀ : Finset n := Classical.choose (exists_isTopMagnitudeSupport s z)
  have hT₀_card : T₀.card ≤ s :=
    (isTopMagnitudeSupport_iff.mp (Classical.choose_spec
      (exists_isTopMagnitudeSupport s z))).1.le.trans (min_le_left s (Fintype.card n))
  set h : n → ℝ := zHat - z
  have hcone := candes_cone_bound T₀ hl1
  have hAh : vecL2Norm (A *ᵥ h) ≤ 2 * η := by
    have hdiff : A *ᵥ h = (y - A *ᵥ z) - (y - A *ᵥ zHat) := by simp only [h, mulVec_sub]; abel
    rw [hdiff]; linarith [vecL2Norm_sub_le (y - A *ᵥ z) (y - A *ᵥ zHat)]
  obtain ⟨T₁, tail, hdisj01, hT₁_card, htail_props, hdecomp, hL_sum⟩ :=
    candes_tail_decomposition hs T₀ h
  set T₀₁ : Finset n := T₀ ∪ T₁
  have hT₀₁_card : T₀₁.card ≤ 2 * s := by
    rw [Finset.card_union_of_disjoint hdisj01]; omega
  set S : ℝ := (tail.map fun B ↦ vecL2Norm (vecRestrict B h)).sum
  have hs_pos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
  have hS_le : S ≤ vecL2Norm (vecRestrict T₀₁ h) +
      2 * vecL1NormCompl T₀ z / Real.sqrt s := by
    have hl1_T0 : vecL1NormOn T₀ h ≤ vecL2Norm (vecRestrict T₀₁ h) * Real.sqrt s := by
      have h1 : vecL1NormOn T₀ h ≤ Real.sqrt T₀.card * vecL2Norm (vecRestrict T₀ h) := by
        simpa only [vecL1NormOn_vecRestrict] using
          vecL1NormOn_le_sqrt_card_mul_vecL2Norm T₀ (vecRestrict T₀ h)
      have h2 : vecL2Norm (vecRestrict T₀ h) ≤ vecL2Norm (vecRestrict T₀₁ h) := by
        rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict]
        exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ sq_nonneg _)
      calc vecL1NormOn T₀ h
        _ ≤ Real.sqrt T₀.card * vecL2Norm (vecRestrict T₀ h) := h1
        _ ≤ Real.sqrt s * vecL2Norm (vecRestrict T₀₁ h) :=
            mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hT₀_card)) h2
              (vecL2Norm_nonneg _) (Real.sqrt_nonneg _)
        _ = vecL2Norm (vecRestrict T₀₁ h) * Real.sqrt s := mul_comm _ _
    calc S ≤ vecL1NormCompl T₀ h / Real.sqrt s := hL_sum
      _ ≤ (vecL1NormOn T₀ h + 2 * vecL1NormCompl T₀ z) / Real.sqrt s :=
          div_le_div_of_nonneg_right hcone hs_pos.le
      _ = vecL1NormOn T₀ h / Real.sqrt s +
            2 * vecL1NormCompl T₀ z / Real.sqrt s := add_div _ _ _
      _ ≤ vecL2Norm (vecRestrict T₀₁ h) + 2 * vecL1NormCompl T₀ z / Real.sqrt s :=
          add_le_add ((div_le_iff₀ hs_pos).mpr hl1_T0) le_rfl
  have hT₀₁_bound : (1 - δ) * vecL2Norm (vecRestrict T₀₁ h) ≤
      2 * Real.sqrt (1 + δ) * η + Real.sqrt 2 * δ * S := by
    have hsp01 : IsSparseVec (2 * s) (vecRestrict T₀₁ h) :=
      (isSparseVec_vecRestrict T₀₁ h).mono hT₀₁_card
    have hcross := candes_cross_term_le hA hdisj01 hT₀_card hT₁_card htail_props h
    have hid : vecL2NormSq (A *ᵥ vecRestrict T₀₁ h) =
        dotProduct (A *ᵥ vecRestrict T₀₁ h) (A *ᵥ h) -
          dotProduct (A *ᵥ vecRestrict T₀₁ h)
            (A *ᵥ (tail.map fun B ↦ vecRestrict B h).sum) := by
      rw [vecL2NormSq_eq_dotProduct, ← dotProduct_sub, ← mulVec_sub, sub_eq_of_eq_add hdecomp]
    have hfirst : dotProduct (A *ᵥ vecRestrict T₀₁ h) (A *ᵥ h) ≤
        2 * Real.sqrt (1 + δ) * η * vecL2Norm (vecRestrict T₀₁ h) := calc
      dotProduct (A *ᵥ vecRestrict T₀₁ h) (A *ᵥ h)
        ≤ |dotProduct (A *ᵥ vecRestrict T₀₁ h) (A *ᵥ h)| := le_abs_self _
      _ ≤ vecL2Norm (A *ᵥ vecRestrict T₀₁ h) * vecL2Norm (A *ᵥ h) :=
          abs_dotProduct_le_vecL2Norm_mul _ _
      _ ≤ (Real.sqrt (1 + δ) * vecL2Norm (vecRestrict T₀₁ h)) * (2 * η) :=
          mul_le_mul (hA.vecL2Norm_mulVec_le hsp01) hAh (vecL2Norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _))
      _ = 2 * Real.sqrt (1 + δ) * η * vecL2Norm (vecRestrict T₀₁ h) := by ring
    have hmain : (1 - δ) * vecL2NormSq (vecRestrict T₀₁ h) ≤
        (2 * Real.sqrt (1 + δ) * η + Real.sqrt 2 * δ * S) *
          vecL2Norm (vecRestrict T₀₁ h) := by
      have hsecond := (neg_le_abs _).trans hcross; linarith [hA.lower_bound hsp01]
    rcases eq_or_lt_of_le (vecL2Norm_nonneg (vecRestrict T₀₁ h)) with h0 | hpos
    · rw [← h0, mul_zero]
      have hη0 : 0 ≤ η := (vecL2Norm_nonneg _).trans hz
      have hS0 : 0 ≤ S := List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨B, _, rfl⟩; exact vecL2Norm_nonneg _
      exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hη0)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA.delta_nonneg) hS0)
    · rw [← sq_vecL2Norm] at hmain; nlinarith
  set D : ℝ := 1 - (1 + Real.sqrt 2) * δ
  have hden : 0 < D := by
    have hsq2 : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by
      nlinarith [Real.sq_sqrt zero_le_two]
    have h12 : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
    dsimp only [D]; nlinarith
  have hT₀₁_final : vecL2Norm (vecRestrict T₀₁ h) ≤
      (2 * Real.sqrt (1 + δ) * η + 2 * Real.sqrt 2 * δ * (vecL1NormCompl T₀ z / Real.sqrt s)) /
        D := by
    rw [le_div_iff₀ hden]
    have hmul : Real.sqrt 2 * δ * S ≤
        Real.sqrt 2 * δ * vecL2Norm (vecRestrict T₀₁ h) +
          2 * Real.sqrt 2 * δ * (vecL1NormCompl T₀ z / Real.sqrt s) := calc
      Real.sqrt 2 * δ * S
        ≤ Real.sqrt 2 * δ * (vecL2Norm (vecRestrict T₀₁ h) +
            2 * vecL1NormCompl T₀ z / Real.sqrt s) :=
          mul_le_mul_of_nonneg_left hS_le (mul_nonneg (Real.sqrt_nonneg 2) hA.delta_nonneg)
      _ = Real.sqrt 2 * δ * vecL2Norm (vecRestrict T₀₁ h) +
            2 * Real.sqrt 2 * δ * (vecL1NormCompl T₀ z / Real.sqrt s) := by ring
    dsimp only [D]; linarith
  have htotal : vecL2Norm (z - zHat) ≤
      2 * vecL2Norm (vecRestrict T₀₁ h) + 2 * vecL1NormCompl T₀ z / Real.sqrt s := by
    rw [vecL2Norm_sub_comm]
    have hsum_le := vecL2Norm_list_sum_le (tail.map fun B ↦ vecRestrict B h)
    rw [List.map_map] at hsum_le
    have htri : vecL2Norm h ≤ vecL2Norm (vecRestrict T₀₁ h) + S := by
      calc vecL2Norm h
        _ = vecL2Norm (vecRestrict T₀₁ h + (tail.map fun B ↦ vecRestrict B h).sum) := by
            rw [← hdecomp]
        _ ≤ vecL2Norm (vecRestrict T₀₁ h) +
            vecL2Norm ((tail.map fun B ↦ vecRestrict B h).sum) := vecL2Norm_add_le _ _
        _ ≤ vecL2Norm (vecRestrict T₀₁ h) + S := add_le_add le_rfl hsum_le
    linarith
  have he0 : vecL1Norm (z - bestSparseApprox s z) = vecL1NormCompl T₀ z := by
    rw [bestSparseApprox_def, vecL1Norm_sub_vecRestrict]
  rw [he0]
  calc vecL2Norm (z - zHat)
    _ ≤ 2 * ((2 * Real.sqrt (1 + δ) * η +
          2 * Real.sqrt 2 * δ * (vecL1NormCompl T₀ z / Real.sqrt s)) / D) +
        2 * vecL1NormCompl T₀ z / Real.sqrt s := by linarith
    _ = (4 * Real.sqrt (1 + δ) / D) * η +
        (2 * (1 - (1 - Real.sqrt 2) * δ) / D / Real.sqrt s) * vecL1NormCompl T₀ z := by
        have hD_ne : D ≠ 0 := hden.ne'; have hs_ne : Real.sqrt s ≠ 0 := hs_pos.ne'
        field_simp [hD_ne, hs_ne]; dsimp only [D]; ring

/-- Scaled **Candès (2008) deterministic noisy $\ell_1$ recovery theorem** for a $C$-scaled RIP
matrix $A$ of order $2s$ with distortion $\delta < \sqrt{2} - 1$. -/
theorem IsScaledRestrictedIsometry.vecL2Norm_sub_le_candes [DecidableEq n]
    {A : Matrix m n ℝ} {C : ℝ} {s : ℕ} {δ η : ℝ} {y : m → ℝ} {z zHat : n → ℝ}
    (hA : A.IsScaledRestrictedIsometry C (2 * s) δ) (hs : 0 < s) (hδ : δ < Real.sqrt 2 - 1)
    (hz : vecL2Norm (y - A *ᵥ z) ≤ η) (hzHat : vecL2Norm (y - A *ᵥ zHat) ≤ η)
    (hl1 : vecL1Norm zHat ≤ vecL1Norm z) :
    vecL2Norm (z - zHat) ≤
      (4 * Real.sqrt (1 + δ) / (1 - (1 + Real.sqrt 2) * δ)) * (η / Real.sqrt C) +
        (2 * (1 - (1 - Real.sqrt 2) * δ) / (1 - (1 + Real.sqrt 2) * δ) / Real.sqrt s) *
          vecL1Norm (z - bestSparseApprox s z) := by
  have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hA.scale_pos
  have hscale (w : n → ℝ) :
      vecL2Norm ((Real.sqrt C)⁻¹ • y - ((Real.sqrt C)⁻¹ • A) *ᵥ w) =
        vecL2Norm (y - A *ᵥ w) / Real.sqrt C := by
    rw [smul_mulVec_eq, ← smul_sub, vecL2Norm_smul, abs_of_pos (inv_pos.mpr hsqC),
      inv_mul_eq_div]
  exact hA.isRestrictedIsometry_inv_sqrt.vecL2Norm_sub_le_candes hs hδ
    (by rw [hscale z]; exact div_le_div_of_nonneg_right hz hsqC.le)
    (by rw [hscale zHat]; exact div_le_div_of_nonneg_right hzHat hsqC.le) hl1

end BestSparseApproxAndCandes

end Matrix
