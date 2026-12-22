module

public import PaperLib.LinearAlgebra.Matrix.Spark

import Mathlib.Algebra.Order.Chebyshev

/-!
# Unit-Column Dictionaries, Sparse Recovery Uniqueness, and Unions of Orthonormal Bases

Compressed-sensing theory of unit-column real dictionaries (`Matrix.IsDictionary`), column-reindex
invariance of spark and mutual coherence, `ℓ₀` sparse recovery uniqueness (`Matrix.spark`),
dictionaries formed by unions of orthonormal bases (`Matrix.orthonormalBasisUnion`,
`Matrix.IsOrthonormalBasisUnion`), the Gribonval–Nielsen (2003) and Elad–Bruckstein (2002) spark
lower bounds, and concrete attainment and hypothesis-sharpness witnesses.

## Main declarations

- `Matrix.IsDictionary`, `Matrix.isDictionary_iff_norm_eq_one_and_surjective_mulVecLin`,
  `Matrix.mutualCoherence_le_iff_of_norm_eq_one`, `Matrix.mutualCoherence_eq_sup'_of_norm_eq_one`,
  `Matrix.mutualCoherence_eq_of_norm_eq_one`,
  `Matrix.injective_colEuclidean_of_mutualCoherence_lt_one`,
  `Matrix.spark_submatrix_col_equiv`, `Matrix.mutualCoherence_submatrix_col_equiv`,
  `Matrix.isDictionary_submatrix_col_equiv`.
- `Matrix.IsSparsestRepresentation`,
  `Matrix.exists_ne_zero_mulVec_eq_zero_ncard_support_eq_spark_toNat`,
  `Matrix.eq_of_mulVec_eq_of_add_ncard_support_lt_spark`,
  `Matrix.strict_lt_ncard_support_of_mulVec_eq_of_two_mul_lt_spark`,
  `Matrix.isSparsestRepresentation_unique_of_two_mul_lt_spark`,
  `Matrix.isSparsestRepresentation_unique_of_lt_half_spark_toNat`.
- `Matrix.orthonormalBasisUnion`, `Matrix.IsOrthonormalBasisUnion`,
  `Matrix.IsOrthonormalBasisUnion.submatrix_col_equiv`,
  `Matrix.isOrthonormalBasisUnion_orthonormalBasisUnion`,
  `Matrix.IsOrthonormalBasisUnion.isDictionary`.
- `Matrix.gribonval_nielsen_le_ncard_support`, `Matrix.gribonval_nielsen_spark_bound`,
  `Matrix.gribonval_nielsen_spark_bound_of_two_le`, `Matrix.elad_bruckstein_spark_bound`,
  `Matrix.isSparsestRepresentation_unique_of_gribonval_nielsen`,
  `Matrix.isSparsestRepresentation_unique_of_elad_bruckstein`.
- `Matrix.walshHadamardFour`, `Matrix.walshHadamardBasisFour`, `Matrix.idWalshHadamardFour`,
  `Matrix.spark_idWalshHadamardFour`, `Matrix.mercedesBenzDict`, `Matrix.spark_mercedesBenzDict`,
  `Matrix.spark_toNat_lt_two_div_mutualCoherence_mercedesBenzDict`.

## References

* Tao Zhang, Gennian Ge, *New results on sparse representations in unions of orthonormal bases*,
  arXiv:2401.15571 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### Section 1: Unit-Column Dictionaries, Coherence API, and Column-Reindex Invariance -/

section SubmatrixColEquiv

/-- Reindexing columns along `f : n₁ → n₂` composes `Matrix.colEuclidean` with `f`. -/
@[simp, grind =]
theorem colEuclidean_submatrix_col {m n₁ n₂ : Type*} (D : Matrix m n₂ ℝ) (f : n₁ → n₂) (j : n₁) :
    (D.submatrix id f).colEuclidean j = D.colEuclidean (f j) := by ext i; simp

/-- Column reindexing along a bijection `e : n₁ ≃ n₂` preserves `Matrix.spark`. -/
theorem spark_submatrix_col_equiv {m n₁ n₂ 𝕜 : Type*} [Semiring 𝕜] [Fintype n₁] [Fintype n₂]
    (D : Matrix m n₂ 𝕜) (e : n₁ ≃ n₂) : (D.submatrix id e).spark = D.spark := by
  refine le_antisymm ?_ (le_spark_submatrix D e.injective)
  have hsub : (D.submatrix id e).submatrix id e.symm = D := by ext i j; simp
  simpa [hsub] using le_spark_submatrix (D.submatrix id e) e.symm.injective

private lemma mutualCoherence_submatrix_col_le {m n₁ n₂ : Type*} [Fintype m]
    (D : Matrix m n₂ ℝ) (e : n₁ ≃ n₂) :
    (D.submatrix id e).mutualCoherence ≤ D.mutualCoherence :=
  (mutualCoherence_le_iff _ (mutualCoherence_nonneg D)).mpr fun i j hij ↦ by
    simpa using (mutualCoherence_le_iff D (mutualCoherence_nonneg D)).mp le_rfl (e i) (e j)
      (e.injective.ne hij)

/-- Column reindexing along a bijection `e : n₁ ≃ n₂` preserves `Matrix.mutualCoherence`. -/
theorem mutualCoherence_submatrix_col_equiv {m n₁ n₂ : Type*} [Fintype m]
    (D : Matrix m n₂ ℝ) (e : n₁ ≃ n₂) :
    (D.submatrix id e).mutualCoherence = D.mutualCoherence := by
  refine le_antisymm (mutualCoherence_submatrix_col_le D e) ?_
  have hsub : (D.submatrix id e).submatrix id e.symm = D := by ext i j; simp
  simpa [hsub] using mutualCoherence_submatrix_col_le (D.submatrix id e) e.symm

end SubmatrixColEquiv

section UnitColumnCoherence
variable {m n : Type*} [Fintype m]

/-- For unit-column matrices, `D.mutualCoherence ≤ C` (`0 ≤ C`) reduces to bounding off-diagonal
inner-product magnitudes `|⟪d_i, d_j⟫_ℝ| ≤ C`. -/
theorem mutualCoherence_le_iff_of_norm_eq_one {D : Matrix m n ℝ}
    (hunit : ∀ j : n, ‖D.colEuclidean j‖ = 1) {C : ℝ} (hC : 0 ≤ C) :
    D.mutualCoherence ≤ C ↔ ∀ i j : n, i ≠ j → |⟪D.colEuclidean i, D.colEuclidean j⟫_ℝ| ≤ C := by
  rw [mutualCoherence_le_iff D hC]
  exact forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ by rw [hunit i, hunit j, mul_one, div_one]

/-- Every off-diagonal inner-product magnitude of a unit-column matrix is bounded above by
`D.mutualCoherence`. -/
theorem abs_inner_colEuclidean_le_mutualCoherence_of_norm_eq_one {D : Matrix m n ℝ}
    (hunit : ∀ j : n, ‖D.colEuclidean j‖ = 1) {i j : n} (hij : i ≠ j) :
    |⟪D.colEuclidean i, D.colEuclidean j⟫_ℝ| ≤ D.mutualCoherence := by
  simpa [hunit i, hunit j] using abs_inner_colEuclidean_le_mutualCoherence D hij

/-- On a nontrivial finite column index type, the mutual coherence of a unit-column matrix equals
the `Finset.sup'` of `|⟪d_i, d_j⟫_ℝ|` over `Finset.univ.offDiag`. -/
theorem mutualCoherence_eq_sup'_of_norm_eq_one [Fintype n] [Nontrivial n]
    {D : Matrix m n ℝ} (hunit : ∀ j : n, ‖D.colEuclidean j‖ = 1) :
    D.mutualCoherence =
      Finset.univ.offDiag.sup'
        (by
          obtain ⟨i, j, hij⟩ := exists_pair_ne n
          exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩⟩)
        (fun p ↦ |⟪D.colEuclidean p.1, D.colEuclidean p.2⟫_ℝ|) := by
  have hne : (Finset.univ : Finset n).offDiag.Nonempty := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne n
    exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩⟩
  have ⟨p₀, hp₀⟩ := hne
  have hsup_nonneg :
      0 ≤ Finset.univ.offDiag.sup' hne (fun p ↦ |⟪D.colEuclidean p.1, D.colEuclidean p.2⟫_ℝ|) :=
    (abs_nonneg _).trans
      (Finset.le_sup' (fun p : n × n ↦ |⟪D.colEuclidean p.1, D.colEuclidean p.2⟫_ℝ|) hp₀)
  refine le_antisymm ?_ ?_
  · rw [mutualCoherence_le_iff_of_norm_eq_one hunit hsup_nonneg]
    intro i j hij
    exact Finset.le_sup' (fun p : n × n ↦ |⟪D.colEuclidean p.1, D.colEuclidean p.2⟫_ℝ|)
      (Finset.mem_offDiag (x := (i, j)).mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
  · refine Finset.sup'_le hne _ fun p hp ↦ ?_
    exact abs_inner_colEuclidean_le_mutualCoherence_of_norm_eq_one hunit
      (Finset.mem_offDiag.mp hp).2.2

/-- Attainment criterion for `D.mutualCoherence` on unit-column matrices. -/
theorem mutualCoherence_eq_of_norm_eq_one {D : Matrix m n ℝ}
    (hunit : ∀ j : n, ‖D.colEuclidean j‖ = 1) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ i j : n, i ≠ j → |⟪D.colEuclidean i, D.colEuclidean j⟫_ℝ| ≤ C)
    (heq : ∃ i j : n, i ≠ j ∧ |⟪D.colEuclidean i, D.colEuclidean j⟫_ℝ| = C) :
    D.mutualCoherence = C := by
  refine le_antisymm ((mutualCoherence_le_iff_of_norm_eq_one hunit hC).mpr hle) ?_
  obtain ⟨i, j, hij, hijC⟩ := heq
  exact hijC.symm.trans_le (abs_inner_colEuclidean_le_mutualCoherence_of_norm_eq_one hunit hij)

/-- A unit-column matrix with `D.mutualCoherence < 1` has pairwise distinct Euclidean columns. -/
theorem injective_colEuclidean_of_mutualCoherence_lt_one {D : Matrix m n ℝ}
    (hunit : ∀ j : n, ‖D.colEuclidean j‖ = 1) (hμ : D.mutualCoherence < 1) :
    Function.Injective D.colEuclidean := by
  intro i j hij_eq
  by_contra hij
  have hle := abs_inner_colEuclidean_le_mutualCoherence_of_norm_eq_one hunit hij
  rw [← hij_eq, real_inner_self_eq_norm_sq, hunit i, one_pow, abs_one] at hle
  linarith

/-- A unit-column matrix with `D.mutualCoherence < 1` has pairwise distinct columns. -/
theorem injective_col_of_mutualCoherence_lt_one {D : Matrix m n ℝ}
    (hunit : ∀ j : n, ‖D.colEuclidean j‖ = 1) (hμ : D.mutualCoherence < 1) :
    Function.Injective D.col := fun _ _ h ↦
  injective_colEuclidean_of_mutualCoherence_lt_one hunit hμ (by ext r; exact congr_fun h r)

end UnitColumnCoherence

private lemma span_colEuclidean_eq_top_iff_surjective_mulVecLin {m n : Type*} [Fintype n]
    (D : Matrix m n ℝ) :
    Submodule.span ℝ (Set.range D.colEuclidean) = ⊤ ↔ Function.Surjective D.mulVecLin := by
  classical
  let eLp : EuclideanSpace ℝ m ≃ₗ[ℝ] (m → ℝ) := WithLp.linearEquiv 2 ℝ (m → ℝ)
  have hrange_col : (eLp.toLinearMap : EuclideanSpace ℝ m → m → ℝ) '' Set.range D.colEuclidean =
      Set.range D.col := by
    ext v
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨D.colEuclidean j, ⟨j, rfl⟩, hj⟩⟩
    rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
  have hspan_col : Submodule.span ℝ (Set.range D.colEuclidean) = ⊤ ↔
      Submodule.span ℝ (Set.range D.col) = ⊤ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← hrange_col, ← Submodule.map_span eLp.toLinearMap, h, Submodule.map_top,
        LinearEquiv.range]
    · apply Submodule.map_injective_of_injective eLp.injective
      rw [Submodule.map_span eLp.toLinearMap, hrange_col, h, Submodule.map_top]
      exact (LinearEquiv.range eLp).symm
  have hrange_eq : LinearMap.range D.mulVecLin = Submodule.span ℝ (Set.range D.col) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hmul : D.mulVec x = ∑ j : n, x j • D.col j := by
        ext i; simp [mulVec, dotProduct, mul_comm]
      change D.mulVec x ∈ Submodule.span ℝ (Set.range D.col)
      rw [hmul]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ (x j) (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩
  rw [hspan_col, ← hrange_eq, LinearMap.range_eq_top]

section Dictionary
variable {m n : Type*} [Fintype m] [Fintype n]

/-- A real matrix `D : Matrix m n ℝ` is a unit-column dictionary if
`Fintype.card m ≤ Fintype.card n`, every column has Euclidean norm `1`, and the columns span
`EuclideanSpace ℝ m`. -/
def IsDictionary (D : Matrix m n ℝ) : Prop :=
  Fintype.card m ≤ Fintype.card n ∧ (∀ j : n, ‖D.colEuclidean j‖ = 1) ∧
    Submodule.span ℝ (Set.range D.colEuclidean) = ⊤

theorem isDictionary_def (D : Matrix m n ℝ) :
    D.IsDictionary = (Fintype.card m ≤ Fintype.card n ∧ (∀ j : n, ‖D.colEuclidean j‖ = 1) ∧
      Submodule.span ℝ (Set.range D.colEuclidean) = ⊤) := rfl

@[simp, grind =]
theorem isDictionary_iff {D : Matrix m n ℝ} :
    D.IsDictionary ↔ Fintype.card m ≤ Fintype.card n ∧ (∀ j : n, ‖D.colEuclidean j‖ = 1) ∧
      Submodule.span ℝ (Set.range D.colEuclidean) = ⊤ := Iff.rfl

/-- Every unit-column dictionary satisfies `Fintype.card m ≤ Fintype.card n`. -/
theorem IsDictionary.card_le {D : Matrix m n ℝ} (hD : D.IsDictionary) :
    Fintype.card m ≤ Fintype.card n := hD.1

/-- Every column of a unit-column dictionary has Euclidean norm `1`. -/
theorem IsDictionary.norm_colEuclidean {D : Matrix m n ℝ} (hD : D.IsDictionary) (j : n) :
    ‖D.colEuclidean j‖ = 1 := hD.2.1 j

/-- Every Euclidean column of a unit-column dictionary is nonzero. -/
theorem IsDictionary.colEuclidean_ne_zero {D : Matrix m n ℝ} (hD : D.IsDictionary) (j : n) :
    D.colEuclidean j ≠ 0 := fun h0 ↦ by
  have h1 := hD.norm_colEuclidean j; rw [h0, norm_zero] at h1; norm_num at h1

/-- Every column of a unit-column dictionary is nonzero. -/
theorem IsDictionary.col_ne_zero {D : Matrix m n ℝ} (hD : D.IsDictionary) (j : n) :
    D.col j ≠ 0 := (colEuclidean_eq_zero_iff D j).not.mp (hD.colEuclidean_ne_zero j)

/-- The Euclidean columns of a unit-column dictionary span `EuclideanSpace ℝ m`. -/
theorem IsDictionary.span_colEuclidean {D : Matrix m n ℝ} (hD : D.IsDictionary) :
    Submodule.span ℝ (Set.range D.colEuclidean) = ⊤ := hD.2.2

/-- Every unit-column dictionary induces a surjective linear map `D.mulVecLin`. -/
theorem IsDictionary.surjective_mulVecLin {D : Matrix m n ℝ} (hD : D.IsDictionary) :
    Function.Surjective D.mulVecLin :=
  (span_colEuclidean_eq_top_iff_surjective_mulVecLin D).mp hD.span_colEuclidean

/-- Characterization of `Matrix.IsDictionary` by unit columns and surjectivity of `D.mulVecLin`,
showing that spanning `EuclideanSpace ℝ m` forces `Fintype.card m ≤ Fintype.card n`. -/
theorem isDictionary_iff_norm_eq_one_and_surjective_mulVecLin (D : Matrix m n ℝ) :
    D.IsDictionary ↔
      (∀ j : n, ‖D.colEuclidean j‖ = 1) ∧ Function.Surjective D.mulVecLin := by
  rw [isDictionary_iff, span_colEuclidean_eq_top_iff_surjective_mulVecLin]
  refine ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun ⟨hunit, hsurj⟩ ↦ ⟨?_, hunit, hsurj⟩⟩
  have hle := LinearMap.finrank_range_le D.mulVecLin
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi] at hle

/-- Every unit-column dictionary has full row rank `Fintype.card m`. -/
theorem IsDictionary.rank_eq_card {D : Matrix m n ℝ} (hD : D.IsDictionary) :
    D.rank = Fintype.card m := by
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.range_eq_top.mpr hD.surjective_mulVecLin,
    finrank_top, Module.finrank_pi]

/-- Column reindexing along a bijection preserves `Matrix.IsDictionary`. -/
theorem isDictionary_submatrix_col_equiv {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (D : Matrix m n₂ ℝ) (e : n₁ ≃ n₂) :
    (D.submatrix id e).IsDictionary ↔ D.IsDictionary := by
  rw [isDictionary_iff, isDictionary_iff, Fintype.card_congr e]
  have hrange : Set.range (D.submatrix id e).colEuclidean = Set.range D.colEuclidean := by
    ext v; simp only [Set.mem_range, colEuclidean_submatrix_col]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩
  rw [hrange]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h j ↦ by simpa using h (e.symm j), fun h j ↦ by simpa using h (e j)⟩

/-- Forward transport of `Matrix.IsDictionary` under a column bijection. -/
theorem IsDictionary.submatrix_col_equiv {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {D : Matrix m n₂ ℝ} (hD : D.IsDictionary) (e : n₁ ≃ n₂) :
    (D.submatrix id e).IsDictionary :=
  (isDictionary_submatrix_col_equiv D e).mpr hD

end Dictionary

/-! ### Section 2: `ℓ₀` Sparse Recovery Uniqueness via Matrix Spark -/

section SparseRecoverySemiring
variable {m n 𝕜 : Type*} [Semiring 𝕜] [Fintype n]

/-- `x₀ : n → 𝕜` is a sparsest (`ℓ₀`-minimal) representation of `v : m → 𝕜` with respect to
`D : Matrix m n 𝕜` if `D.mulVec x₀ = v` and every solution `D.mulVec x = v` satisfies
`(Function.support x₀).ncard ≤ (Function.support x).ncard`. -/
def IsSparsestRepresentation (D : Matrix m n 𝕜) (v : m → 𝕜) (x₀ : n → 𝕜) : Prop :=
  D.mulVec x₀ = v ∧
    ∀ x : n → 𝕜, D.mulVec x = v → (Function.support x₀).ncard ≤ (Function.support x).ncard

theorem isSparsestRepresentation_def (D : Matrix m n 𝕜) (v : m → 𝕜) (x₀ : n → 𝕜) :
    D.IsSparsestRepresentation v x₀ = (D.mulVec x₀ = v ∧
      ∀ x : n → 𝕜, D.mulVec x = v → (Function.support x₀).ncard ≤ (Function.support x).ncard) :=
  rfl

@[simp, grind =]
theorem isSparsestRepresentation_iff {D : Matrix m n 𝕜} {v : m → 𝕜} {x₀ : n → 𝕜} :
    D.IsSparsestRepresentation v x₀ ↔ D.mulVec x₀ = v ∧
      ∀ x : n → 𝕜, D.mulVec x = v → (Function.support x₀).ncard ≤ (Function.support x).ncard :=
  Iff.rfl

/-- A sparsest representation `x₀` of `v` satisfies `D.mulVec x₀ = v`. -/
theorem IsSparsestRepresentation.mulVec_eq {D : Matrix m n 𝕜} {v : m → 𝕜} {x₀ : n → 𝕜}
    (h : D.IsSparsestRepresentation v x₀) : D.mulVec x₀ = v := h.1

/-- Support minimality of a sparsest representation `x₀` among all solutions of `D.mulVec x = v`. -/
theorem IsSparsestRepresentation.ncard_support_le {D : Matrix m n 𝕜} {v : m → 𝕜} {x₀ x : n → 𝕜}
    (h : D.IsSparsestRepresentation v x₀) (hx : D.mulVec x = v) :
    (Function.support x₀).ncard ≤ (Function.support x).ncard := h.2 x hx

/-- Whenever `D.spark ≠ ⊤`, there exists a nonzero kernel vector attaining support cardinality
`D.spark.toNat`. -/
theorem exists_ne_zero_mulVec_eq_zero_ncard_support_eq_spark_toNat {D : Matrix m n 𝕜}
    (htop : D.spark ≠ ⊤) :
    ∃ x : n → 𝕜, x ≠ 0 ∧ D.mulVec x = 0 ∧ (Function.support x).ncard = D.spark.toNat := by
  by_contra! hno
  have hcoe : (D.spark.toNat : ℕ∞) = D.spark := ENat.natCast_toNat htop
  have hge : ((D.spark.toNat + 1 : ℕ) : ℕ∞) ≤ D.spark :=
    le_spark_iff.mpr fun x hx hDx ↦ by
      have hle : D.spark.toNat ≤ (Function.support x).ncard := by
        exact_mod_cast hcoe.le.trans (spark_le_of_mulVec_eq_zero hx hDx)
      exact_mod_cast Nat.succ_le_of_lt (hle.lt_of_ne' (hno x hx hDx))
  rw [← hcoe] at hge
  exact Nat.not_succ_le_self D.spark.toNat (by exact_mod_cast hge)

end SparseRecoverySemiring

section SparseRecoveryRing
variable {m n 𝕜 : Type*} [Ring 𝕜] [Fintype n]

/-- Two vectors with identical image under `D.mulVec` whose combined support cardinality is
strictly smaller than `D.spark` are equal. -/
theorem eq_of_mulVec_eq_of_add_ncard_support_lt_spark {D : Matrix m n 𝕜} {x y : n → 𝕜}
    (hEq : D.mulVec x = D.mulVec y)
    (hspark : (((Function.support x).ncard + (Function.support y).ncard : ℕ) : ℕ∞) < D.spark) :
    x = y := by
  by_contra hne
  have hker : D.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
  have hsupp_le :
      (Function.support (x - y)).ncard ≤
        (Function.support x).ncard + (Function.support y).ncard :=
    (Set.ncard_le_ncard (Function.support_sub x y) (Set.toFinite _)).trans
      (Set.ncard_union_le _ _)
  have hle : D.spark ≤ (((Function.support x).ncard + (Function.support y).ncard : ℕ) : ℕ∞) :=
    (spark_le_of_mulVec_eq_zero (sub_ne_zero.mpr hne) hker).trans (by exact_mod_cast hsupp_le)
  exact not_lt_of_ge hle hspark

/-- If `(2 * (Function.support x₀).ncard : ℕ∞) < D.spark`, every distinct vector `x ≠ x₀` with
`D.mulVec x = D.mulVec x₀` has strictly larger support than `x₀`. -/
theorem strict_lt_ncard_support_of_mulVec_eq_of_two_mul_lt_spark {D : Matrix m n 𝕜}
    {x₀ x : n → 𝕜} (hspark : (2 * (Function.support x₀).ncard : ℕ∞) < D.spark)
    (hEq : D.mulVec x = D.mulVec x₀) (hne : x ≠ x₀) :
    (Function.support x₀).ncard < (Function.support x).ncard := by
  by_contra! hle
  have hadd :
      (((Function.support x).ncard + (Function.support x₀).ncard : ℕ) : ℕ∞) ≤
        (2 * (Function.support x₀).ncard : ℕ∞) := by
    rw [show (2 * (Function.support x₀).ncard : ℕ∞) =
      ((2 * (Function.support x₀).ncard : ℕ) : ℕ∞) by push_cast; rfl]
    exact_mod_cast (by omega :
      (Function.support x).ncard + (Function.support x₀).ncard ≤
        2 * (Function.support x₀).ncard)
  exact hne (eq_of_mulVec_eq_of_add_ncard_support_lt_spark hEq (hadd.trans_lt hspark))

/-- Spark uniqueness of `ℓ₀` sparse recovery: if `D.mulVec x₀ = v` and
`(2 * (Function.support x₀).ncard : ℕ∞) < D.spark`, then `x₀` is the unique sparsest
representation of `v`. -/
theorem isSparsestRepresentation_unique_of_two_mul_lt_spark {D : Matrix m n 𝕜}
    {v : m → 𝕜} {x₀ : n → 𝕜} (hv : D.mulVec x₀ = v)
    (hspark : (2 * (Function.support x₀).ncard : ℕ∞) < D.spark) :
    D.IsSparsestRepresentation v x₀ ∧ ∀ x, D.IsSparsestRepresentation v x → x = x₀ := by
  refine ⟨⟨hv, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · by_cases hne : x = x₀
    · subst hne; exact le_rfl
    · exact (strict_lt_ncard_support_of_mulVec_eq_of_two_mul_lt_spark hspark
        (hx.trans hv.symm) hne).le
  · by_contra hne
    exact not_lt_of_ge (hx.ncard_support_le hv)
      (strict_lt_ncard_support_of_mulVec_eq_of_two_mul_lt_spark hspark
        (hx.mulVec_eq.trans hv.symm) hne)

/-- Existential-uniqueness form of `isSparsestRepresentation_unique_of_two_mul_lt_spark`. -/
theorem existsUnique_isSparsestRepresentation_of_two_mul_lt_spark {D : Matrix m n 𝕜}
    {v : m → 𝕜} {x₀ : n → 𝕜} (hv : D.mulVec x₀ = v)
    (hspark : (2 * (Function.support x₀).ncard : ℕ∞) < D.spark) :
    ∃! x, D.IsSparsestRepresentation v x :=
  ⟨x₀, (isSparsestRepresentation_unique_of_two_mul_lt_spark hv hspark).1,
    (isSparsestRepresentation_unique_of_two_mul_lt_spark hv hspark).2⟩

/-- Real half-spark uniqueness criterion: when `D.spark ≠ ⊤`, `D.mulVec x₀ = v`, and
`((Function.support x₀).ncard : ℝ) < (D.spark.toNat : ℝ) / 2`, `x₀` is the unique sparsest
representation of `v`. -/
theorem isSparsestRepresentation_unique_of_lt_half_spark_toNat {D : Matrix m n 𝕜}
    (htop : D.spark ≠ ⊤) {v : m → 𝕜} {x₀ : n → 𝕜} (hv : D.mulVec x₀ = v)
    (hspark : ((Function.support x₀).ncard : ℝ) < (D.spark.toNat : ℝ) / 2) :
    D.IsSparsestRepresentation v x₀ ∧ ∀ x, D.IsSparsestRepresentation v x → x = x₀ := by
  have hlt_nat : 2 * (Function.support x₀).ncard < D.spark.toNat := by
    exact_mod_cast (by push_cast; linarith :
      ((2 * (Function.support x₀).ncard : ℕ) : ℝ) < (D.spark.toNat : ℝ))
  have hlt_enat : (2 * (Function.support x₀).ncard : ℕ∞) < D.spark := by
    rw [← ENat.natCast_toNat htop, show (2 * (Function.support x₀).ncard : ℕ∞) =
      ((2 * (Function.support x₀).ncard : ℕ) : ℕ∞) by push_cast; rfl]
    exact_mod_cast hlt_nat
  exact isSparsestRepresentation_unique_of_two_mul_lt_spark hv hlt_enat

/-- Existential-uniqueness form of `isSparsestRepresentation_unique_of_lt_half_spark_toNat`. -/
theorem existsUnique_isSparsestRepresentation_of_lt_half_spark_toNat {D : Matrix m n 𝕜}
    (htop : D.spark ≠ ⊤) {v : m → 𝕜} {x₀ : n → 𝕜} (hv : D.mulVec x₀ = v)
    (hspark : ((Function.support x₀).ncard : ℝ) < (D.spark.toNat : ℝ) / 2) :
    ∃! x, D.IsSparsestRepresentation v x :=
  ⟨x₀, (isSparsestRepresentation_unique_of_lt_half_spark_toNat htop hv hspark).1,
    (isSparsestRepresentation_unique_of_lt_half_spark_toNat htop hv hspark).2⟩

end SparseRecoveryRing

/-! ### Section 3: Unions of Orthonormal Bases -/

section OrthonormalBasisUnion
variable {m : Type*} [Fintype m]

/-- The matrix in `Matrix m (κ × ι) ℝ` formed by concatenating a `κ`-indexed family `B` of
`ι`-indexed orthonormal bases of `EuclideanSpace ℝ m`. -/
noncomputable def orthonormalBasisUnion {κ ι : Type*} [Fintype ι]
    (B : κ → OrthonormalBasis ι ℝ (EuclideanSpace ℝ m)) : Matrix m (κ × ι) ℝ :=
  Matrix.of fun i p ↦ B p.1 p.2 i

theorem orthonormalBasisUnion_def {κ ι : Type*} [Fintype ι]
    (B : κ → OrthonormalBasis ι ℝ (EuclideanSpace ℝ m)) :
    orthonormalBasisUnion B = Matrix.of fun i p ↦ B p.1 p.2 i := rfl

@[simp, grind =]
theorem orthonormalBasisUnion_apply {κ ι : Type*} [Fintype ι]
    (B : κ → OrthonormalBasis ι ℝ (EuclideanSpace ℝ m)) (i : m) (p : κ × ι) :
    orthonormalBasisUnion B i p = B p.1 p.2 i := rfl

/-- The `p`-th Euclidean column of `Matrix.orthonormalBasisUnion B` is `B p.1 p.2`. -/
@[simp, grind =]
theorem colEuclidean_orthonormalBasisUnion {κ ι : Type*} [Fintype ι]
    (B : κ → OrthonormalBasis ι ℝ (EuclideanSpace ℝ m)) (p : κ × ι) :
    (orthonormalBasisUnion B).colEuclidean p = B p.1 p.2 := by ext i; simp

/-- Intrinsic predicate stating that `D : Matrix m n ℝ` is (up to column reindexing) a union of
`d` orthonormal bases of `EuclideanSpace ℝ m`. -/
def IsOrthonormalBasisUnion {n : Type*} (d : ℕ) (D : Matrix m n ℝ) : Prop :=
  ∃ (e : Fin d × m ≃ n) (B : Fin d → OrthonormalBasis m ℝ (EuclideanSpace ℝ m)),
    ∀ k j, D.colEuclidean (e (k, j)) = B k j

theorem isOrthonormalBasisUnion_def {n : Type*} (d : ℕ) (D : Matrix m n ℝ) :
    D.IsOrthonormalBasisUnion d =
      (∃ (e : Fin d × m ≃ n) (B : Fin d → OrthonormalBasis m ℝ (EuclideanSpace ℝ m)),
        ∀ k j, D.colEuclidean (e (k, j)) = B k j) := rfl

@[simp, grind =]
theorem isOrthonormalBasisUnion_iff {n : Type*} {d : ℕ} {D : Matrix m n ℝ} :
    D.IsOrthonormalBasisUnion d ↔
      ∃ (e : Fin d × m ≃ n) (B : Fin d → OrthonormalBasis m ℝ (EuclideanSpace ℝ m)),
        ∀ k j, D.colEuclidean (e (k, j)) = B k j := Iff.rfl

/-- Column reindexing along a bijection preserves `Matrix.IsOrthonormalBasisUnion`. -/
theorem IsOrthonormalBasisUnion.submatrix_col_equiv {n₁ n₂ : Type*} {d : ℕ}
    {D : Matrix m n₂ ℝ} (e' : n₁ ≃ n₂) :
    (D.submatrix id e').IsOrthonormalBasisUnion d ↔ D.IsOrthonormalBasisUnion d :=
  ⟨fun ⟨e, B, hB⟩ ↦ ⟨e.trans e', B, fun k j ↦ by simpa using hB k j⟩,
   fun ⟨e, B, hB⟩ ↦ ⟨e.trans e'.symm, B, fun k j ↦ by simpa using hB k j⟩⟩

/-- Any canonical concatenation `orthonormalBasisUnion B` over a finite index type `κ` of
cardinality `d` and a finite basis index type `ι` satisfies `IsOrthonormalBasisUnion d`. -/
theorem isOrthonormalBasisUnion_orthonormalBasisUnion {κ ι : Type*} [Fintype κ] [Fintype ι]
    {d : ℕ} (hd : Fintype.card κ = d)
    (B : κ → OrthonormalBasis ι ℝ (EuclideanSpace ℝ m)) :
    (orthonormalBasisUnion B).IsOrthonormalBasisUnion d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hd
    exact ⟨Equiv.equivOfIsEmpty (Fin 0 × m) (κ × ι), Fin.elim0, fun k ↦ Fin.elim0 k⟩
  · obtain ⟨k₀⟩ : Nonempty κ := Fintype.card_pos_iff.mp (hd.symm ▸ hd_pos)
    have hcard_ι : Fintype.card m = Fintype.card ι := by
      have hfr := Module.finrank_eq_card_basis (B k₀).toBasis
      rwa [finrank_euclideanSpace] at hfr
    let eκ : Fin d ≃ κ := Fintype.equivOfCardEq (by simpa using hd.symm)
    let eι : m ≃ ι := Fintype.equivOfCardEq hcard_ι
    refine ⟨Equiv.prodCongr eκ eι, fun k ↦ (B (eκ k)).reindex eι.symm, fun k j ↦ ?_⟩
    simp [OrthonormalBasis.reindex_apply]

/-- Every union of `d` orthonormal bases of `EuclideanSpace ℝ m` has `d * Fintype.card m`
columns. -/
theorem IsOrthonormalBasisUnion.card_cols {n : Type*} [Fintype n] {d : ℕ} {D : Matrix m n ℝ}
    (hD : D.IsOrthonormalBasisUnion d) : Fintype.card n = d * Fintype.card m := by
  obtain ⟨e, _, _⟩ := hD
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

/-- Every column of a union of orthonormal bases has Euclidean norm `1`. -/
theorem IsOrthonormalBasisUnion.norm_colEuclidean {n : Type*} {d : ℕ} {D : Matrix m n ℝ}
    (hD : D.IsOrthonormalBasisUnion d) (j : n) : ‖D.colEuclidean j‖ = 1 := by
  obtain ⟨e, B, hB⟩ := hD
  rw [← e.apply_symm_apply j]
  rcases h : e.symm j with ⟨k, i⟩
  rw [hB k i, (B k).norm_eq_one]

/-- Whenever `1 ≤ d`, every union of `d` orthonormal bases is a unit-column dictionary. -/
theorem IsOrthonormalBasisUnion.isDictionary {n : Type*} [Fintype n] {d : ℕ} (hd : 1 ≤ d)
    {D : Matrix m n ℝ} (hD : D.IsOrthonormalBasisUnion d) : D.IsDictionary := by
  refine ⟨hD.card_cols ▸ Nat.le_mul_of_pos_left _ hd, hD.norm_colEuclidean, ?_⟩
  obtain ⟨e, B, hB⟩ := hD
  let k₀ : Fin d := ⟨0, hd⟩
  refine top_unique ?_
  rw [← (B k₀).toBasis.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩; exact ⟨e (k₀, j), hB k₀ j⟩

/-- On a nonempty row index type `m`, any union of `d ≥ 2` orthonormal bases is strictly
underdetermined (`Fintype.card m < Fintype.card n`). -/
theorem IsOrthonormalBasisUnion.card_lt [Nonempty m] {n : Type*} [Fintype n] {d : ℕ}
    (hd : 2 ≤ d) {D : Matrix m n ℝ} (hD : D.IsOrthonormalBasisUnion d) :
    Fintype.card m < Fintype.card n := by
  have hm : 0 < Fintype.card m := Fintype.card_pos
  rw [hD.card_cols]; nlinarith

/-- On a nonempty row index type `m`, any union of `d ≥ 2` orthonormal bases has finite spark. -/
theorem IsOrthonormalBasisUnion.spark_ne_top [Nonempty m] {n : Type*} [Fintype n] {d : ℕ}
    (hd : 2 ≤ d) {D : Matrix m n ℝ} (hD : D.IsOrthonormalBasisUnion d) : D.spark ≠ ⊤ :=
  spark_ne_top_of_card_lt D (hD.card_lt hd)

/-- On a nonempty row index type `m`, any union of `d ≥ 2` orthonormal bases has strictly positive
mutual coherence. -/
theorem IsOrthonormalBasisUnion.mutualCoherence_pos [Nonempty m] {n : Type*} [Finite n] {d : ℕ}
    (hd : 2 ≤ d) {D : Matrix m n ℝ} (hD : D.IsOrthonormalBasisUnion d) :
    0 < D.mutualCoherence := by
  let _ := Fintype.ofFinite n
  exact mutualCoherence_pos_of_card_lt (hD.card_lt hd)
    (hD.isDictionary (by omega)).colEuclidean_ne_zero

end OrthonormalBasisUnion

/-! ### Section 4: Gribonval–Nielsen (2003) and Elad–Bruckstein (2002) Spark Lower Bounds -/

private lemma gribonval_nielsen_sum_bound {q : ℕ} (hq : 1 ≤ q) {μ : ℝ} (hμ : 0 < μ)
    {s a : Fin (q + 1) → ℝ} (hs : ∀ k, 0 ≤ s k) (hA : 0 < ∑ k : Fin (q + 1), a k)
    (hrel : ∀ k, a k * (1 + μ * s k) ≤ μ * s k * ∑ l : Fin (q + 1), a l) :
    (1 + 1 / (q : ℝ)) * (1 / μ) ≤ ∑ k : Fin (q + 1), s k := by
  set A : ℝ := ∑ k : Fin (q + 1), a k
  have hden_pos (k : Fin (q + 1)) : 0 < 1 + μ * s k := by
    have : 0 ≤ μ * s k := mul_nonneg hμ.le (hs k); linarith
  have hsum_inv : ∑ k : Fin (q + 1), 1 / (1 + μ * s k) ≤ (q : ℝ) := by
    have hterm (k : Fin (q + 1)) : 1 / (1 + μ * s k) + a k / A ≤ 1 := by
      have hfrac : a k / A ≤ (μ * s k) / (1 + μ * s k) := by
        rw [div_le_div_iff₀ hA (hden_pos k)]; linarith [hrel k]
      have h1 : 1 / (1 + μ * s k) + (μ * s k) / (1 + μ * s k) = 1 := by
        rw [← add_div, div_self (hden_pos k).ne']
      linarith
    have hsum_le :
        (∑ k : Fin (q + 1), 1 / (1 + μ * s k)) + (∑ k : Fin (q + 1), a k / A) ≤
          ∑ _k : Fin (q + 1), (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun k _ ↦ hterm k
    have hsum_a : ∑ k : Fin (q + 1), a k / A = 1 := by rw [← Finset.sum_div, div_self hA.ne']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one] at hsum_le
    linarith
  set S : ℝ := ∑ k : Fin (q + 1), s k
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hs k
  have hcs_final : ((q : ℝ) + 1) ^ 2 ≤ (q : ℝ) * ((q : ℝ) + 1 + μ * S) := by
    let u : Fin (q + 1) → ℝ := fun k ↦ 1 / Real.sqrt (1 + μ * s k)
    let w : Fin (q + 1) → ℝ := fun k ↦ Real.sqrt (1 + μ * s k)
    have huw (k : Fin (q + 1)) : u k * w k = 1 :=
      one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (hden_pos k))
    have hu_sq (k : Fin (q + 1)) : u k ^ 2 = 1 / (1 + μ * s k) := by
      rw [div_pow, one_pow, Real.sq_sqrt (hden_pos k).le]
    have hw_sq (k : Fin (q + 1)) : w k ^ 2 = 1 + μ * s k := Real.sq_sqrt (hden_pos k).le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (q + 1))) u w
    have hlhs : (∑ k : Fin (q + 1), u k * w k) ^ 2 = ((q : ℝ) + 1) ^ 2 := by simp [huw]
    have hrhs1 : ∑ k : Fin (q + 1), u k ^ 2 = ∑ k : Fin (q + 1), 1 / (1 + μ * s k) :=
      Finset.sum_congr rfl fun k _ ↦ hu_sq k
    have hrhs2 : ∑ k : Fin (q + 1), w k ^ 2 = (q : ℝ) + 1 + μ * S := by
      simp_rw [hw_sq, Finset.sum_add_distrib, ← Finset.mul_sum]; simp [S]
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hsum_inv (by positivity))
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hdiv : ((q : ℝ) + 1) / ((q : ℝ) * μ) ≤ S :=
    (div_le_iff₀ (mul_pos hq_pos hμ)).mpr (by nlinarith)
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  exact (show (1 + 1 / (q : ℝ)) * (1 / μ) = ((q : ℝ) + 1) / ((q : ℝ) * μ) by field_simp).le.trans
    hdiv

section GribonvalNielsen
variable {m n : Type*} [Fintype m] [Nonempty m] [Fintype n]

/-- Gribonval–Nielsen (2003) kernel support bound: for any union `D` of `q + 1` (`1 ≤ q`)
orthonormal bases of `EuclideanSpace ℝ m` and any nonzero `x : n → ℝ` with `D.mulVec x = 0`,
`(1 + 1 / (q : ℝ)) * (1 / D.mutualCoherence) ≤ ((Function.support x).ncard : ℝ)`. -/
theorem gribonval_nielsen_le_ncard_support {q : ℕ} (hq : 1 ≤ q) {D : Matrix m n ℝ}
    (hD : D.IsOrthonormalBasisUnion (q + 1)) {x : n → ℝ} (hx : x ≠ 0) (hDx : D.mulVec x = 0) :
    (1 + 1 / (q : ℝ)) * (1 / D.mutualCoherence) ≤ ((Function.support x).ncard : ℝ) := by
  classical
  have hμ_pos : 0 < D.mutualCoherence := hD.mutualCoherence_pos (by omega)
  have hunit := hD.norm_colEuclidean
  obtain ⟨e, B, hB⟩ := hD
  let y : Fin (q + 1) → m → ℝ := fun k j ↦ x (e (k, j))
  let v : Fin (q + 1) → EuclideanSpace ℝ m := fun k ↦ ∑ j : m, y k j • B k j
  let s : Fin (q + 1) → ℝ := fun k ↦ ((Finset.univ.filter fun j : m ↦ y k j ≠ 0).card : ℝ)
  let a : Fin (q + 1) → ℝ := fun k ↦ ∑ j : m, |y k j|
  have hs_nonneg (k : Fin (q + 1)) : 0 ≤ s k := Nat.cast_nonneg _
  have ha_nonneg (k : Fin (q + 1)) : 0 ≤ a k := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsupp_eq : ((Function.support x).ncard : ℝ) = ∑ k : Fin (q + 1), s k := by
    have himg : e '' Function.support (x ∘ e) = Function.support x := by
      ext j
      refine ⟨fun ⟨p, hp, hpj⟩ ↦ hpj ▸ hp, fun hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩⟩
      simpa using hj
    have hcoe : ((Finset.univ.filter fun p : Fin (q + 1) × m ↦ y p.1 p.2 ≠ 0 : Finset _) :
        Set (Fin (q + 1) × m)) = Function.support (x ∘ e) := by ext p; simp [y]
    have hncard : (Function.support x).ncard =
        ∑ k : Fin (q + 1), (Finset.univ.filter fun j : m ↦ y k j ≠ 0).card := by
      rw [← himg, Set.ncard_image_of_injective _ e.injective, ← hcoe, Set.ncard_coe_finset,
        Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.card_filter _ _).symm
    rw [hncard, Nat.cast_sum]
  have hA_pos : 0 < ∑ k : Fin (q + 1), a k := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : n, x j₀ ≠ 0 := by by_contra! hall; exact hx (funext hall)
    rcases h : e.symm j₀ with ⟨k₀, i₀⟩
    have hy_pos : 0 < |y k₀ i₀| := abs_pos.mpr (by simpa [y, ← h] using hj₀)
    have hak_pos : 0 < a k₀ :=
      hy_pos.trans_le (Finset.single_le_sum (fun j _ ↦ abs_nonneg (y k₀ j)) (Finset.mem_univ i₀))
    exact hak_pos.trans_le (Finset.single_le_sum (fun k _ ↦ ha_nonneg k) (Finset.mem_univ k₀))
  have hv_sum : ∑ k : Fin (q + 1), v k = 0 := by
    ext r
    have hr := congr_fun hDx r
    rw [mulVec, dotProduct, ← e.sum_comp, Fintype.sum_prod_type] at hr
    simp only [v, WithLp.ofLp_sum, WithLp.ofLp_zero, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ← hB, colEuclidean_apply]
    simpa [y, mul_comm] using hr
  have hrepr (k : Fin (q + 1)) (j : m) : (B k).repr (v k) j = y k j := by
    rw [(B k).repr_apply_apply]
    simp [v, inner_sum, real_inner_smul_right, (B k).inner_eq_ite]
  have hcs_basis (k : Fin (q + 1)) : a k ^ 2 ≤ s k * ‖v k‖ ^ 2 := by
    have hscard : ((B k).supportCard (v k) : ℝ) = s k := by
      simp [OrthonormalBasis.supportCard_def, hrepr, s]
    have hl1 : a k ≤ ‖v k‖ * Real.sqrt (s k) := by
      simpa [a, hrepr, hscard] using (B k).sum_norm_repr_le_norm_mul_sqrt_supportCard (v k)
    have hsq := (sq_le_sq₀ (ha_nonneg k) (by positivity)).mpr hl1
    rwa [mul_pow, Real.sq_sqrt (hs_nonneg k), mul_comm] at hsq
  have hcross (k l : Fin (q + 1)) (hkl : k ≠ l) :
      |⟪v k, v l⟫_ℝ| ≤ D.mutualCoherence * a k * a l := by
    have hexp : ⟪v k, v l⟫_ℝ = ∑ i : m, ∑ j : m, y k i * y l j * ⟪B k i, B l j⟫_ℝ := by
      simp_rw [v, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
    calc
      |⟪v k, v l⟫_ℝ|
        = |∑ i : m, ∑ j : m, y k i * y l j * ⟪B k i, B l j⟫_ℝ| := by rw [hexp]
      _ ≤ ∑ i : m, |∑ j : m, y k i * y l j * ⟪B k i, B l j⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : m, ∑ j : m, |y k i * y l j * ⟪B k i, B l j⟫_ℝ| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : m, ∑ j : m, |y k i| * |y l j| * |⟪B k i, B l j⟫_ℝ| := by simp_rw [abs_mul]
      _ ≤ ∑ i : m, ∑ j : m, |y k i| * |y l j| * D.mutualCoherence := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hB k i, ← hB l j]
        exact abs_inner_colEuclidean_le_mutualCoherence_of_norm_eq_one hunit
          (e.injective.ne fun hEq ↦ hkl (Prod.mk.inj hEq).1)
      _ = ∑ i : m, (D.mutualCoherence * |y k i|) * ∑ j : m, |y l j| :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = D.mutualCoherence * a k * a l := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hrel (k : Fin (q + 1)) :
      a k * (1 + D.mutualCoherence * s k) ≤
        D.mutualCoherence * s k * ∑ l : Fin (q + 1), a l := by
    have hinner0 : ∑ l : Fin (q + 1), ⟪v k, v l⟫_ℝ = 0 := by
      simpa [inner_sum] using congr_arg (fun w ↦ ⟪v k, w⟫_ℝ) hv_sum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), real_inner_self_eq_norm_sq] at hinner0
    have herase_a : ∑ l ∈ Finset.univ.erase k, a l = (∑ l : Fin (q + 1), a l) - a k := by
      linarith [Finset.add_sum_erase Finset.univ a (Finset.mem_univ k)]
    have hnorm_le : ‖v k‖ ^ 2 ≤ D.mutualCoherence * a k * ((∑ l : Fin (q + 1), a l) - a k) := calc
      ‖v k‖ ^ 2 = |∑ l ∈ Finset.univ.erase k, ⟪v k, v l⟫_ℝ| := by
        rw [← abs_of_nonneg (sq_nonneg ‖v k‖), eq_neg_of_add_eq_zero_left hinner0, abs_neg]
      _ ≤ ∑ l ∈ Finset.univ.erase k, |⟪v k, v l⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.univ.erase k, D.mutualCoherence * a k * a l :=
        Finset.sum_le_sum fun l hl ↦ hcross k l (Finset.ne_of_mem_erase hl).symm
      _ = D.mutualCoherence * a k * ∑ l ∈ Finset.univ.erase k, a l := by rw [← Finset.mul_sum]
      _ = D.mutualCoherence * a k * ((∑ l : Fin (q + 1), a l) - a k) := by rw [herase_a]
    have hcomb : a k ^ 2 ≤ s k * (D.mutualCoherence * a k * ((∑ l : Fin (q + 1), a l) - a k)) :=
      (hcs_basis k).trans (mul_le_mul_of_nonneg_left hnorm_le (hs_nonneg k))
    rcases eq_or_lt_of_le (ha_nonneg k) with ha0 | hapos
    · rw [← ha0, zero_mul]; exact mul_nonneg (mul_nonneg hμ_pos.le (hs_nonneg k)) hA_pos.le
    · have hdiv : a k ≤ s k * (D.mutualCoherence * ((∑ l : Fin (q + 1), a l) - a k)) :=
        le_of_mul_le_mul_left
          (by linarith :
            a k * a k ≤ a k * (s k * (D.mutualCoherence * ((∑ l : Fin (q + 1), a l) - a k))))
          hapos
      linarith
  rw [hsupp_eq]
  exact gribonval_nielsen_sum_bound hq hμ_pos hs_nonneg hA_pos hrel

/-- Gribonval–Nielsen (2003) spark lower bound: for any union `D` of `q + 1` (`1 ≤ q`) orthonormal
bases of `EuclideanSpace ℝ m` (`[Nonempty m]`),
`(1 + 1 / (q : ℝ)) * (1 / D.mutualCoherence) ≤ (D.spark.toNat : ℝ)`. -/
theorem gribonval_nielsen_spark_bound {q : ℕ} (hq : 1 ≤ q) {D : Matrix m n ℝ}
    (hD : D.IsOrthonormalBasisUnion (q + 1)) :
    (1 + 1 / (q : ℝ)) * (1 / D.mutualCoherence) ≤ (D.spark.toNat : ℝ) := by
  obtain ⟨x, hx, hDx, hsupp⟩ :=
    exists_ne_zero_mulVec_eq_zero_ncard_support_eq_spark_toNat (hD.spark_ne_top (by omega))
  simpa [hsupp] using gribonval_nielsen_le_ncard_support hq hD hx hDx

/-- Gribonval–Nielsen spark lower bound in terms of the number `d ≥ 2` of orthonormal bases:
`(1 + 1 / ((d - 1 : ℕ) : ℝ)) * (1 / D.mutualCoherence) ≤ (D.spark.toNat : ℝ)`. -/
theorem gribonval_nielsen_spark_bound_of_two_le {d : ℕ} (hd : 2 ≤ d) {D : Matrix m n ℝ}
    (hD : D.IsOrthonormalBasisUnion d) :
    (1 + 1 / ((d - 1 : ℕ) : ℝ)) * (1 / D.mutualCoherence) ≤ (D.spark.toNat : ℝ) := by
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
  exact gribonval_nielsen_spark_bound (by omega : 1 ≤ d - 1) (hd_eq.symm ▸ hD)

/-- Elad–Bruckstein (2002) two-basis spark lower bound: for any union `D` of `2` orthonormal bases
of `EuclideanSpace ℝ m` (`[Nonempty m]`), `2 / D.mutualCoherence ≤ (D.spark.toNat : ℝ)`. -/
theorem elad_bruckstein_spark_bound {D : Matrix m n ℝ} (hD : D.IsOrthonormalBasisUnion 2) :
    2 / D.mutualCoherence ≤ (D.spark.toNat : ℝ) := by
  have h := gribonval_nielsen_spark_bound (q := 1) le_rfl hD
  linarith [show (1 + 1 / ((1 : ℕ) : ℝ)) * (1 / D.mutualCoherence) = 2 / D.mutualCoherence by
    norm_num; ring]

/-- Gribonval–Nielsen `ℓ₀` sparse recovery uniqueness: if `D` is a union of `q + 1` (`1 ≤ q`)
orthonormal bases of `EuclideanSpace ℝ m` (`[Nonempty m]`), `D.mulVec x₀ = v`, and
`((Function.support x₀).ncard : ℝ) < (1 / 2) * (1 + 1 / (q : ℝ)) * (1 / D.mutualCoherence)`, then
`x₀` is the unique sparsest representation of `v`. -/
theorem isSparsestRepresentation_unique_of_gribonval_nielsen {q : ℕ} (hq : 1 ≤ q)
    {D : Matrix m n ℝ} (hD : D.IsOrthonormalBasisUnion (q + 1)) {v : m → ℝ} {x₀ : n → ℝ}
    (hv : D.mulVec x₀ = v)
    (hsupp : ((Function.support x₀).ncard : ℝ) <
      (1 / 2) * (1 + 1 / (q : ℝ)) * (1 / D.mutualCoherence)) :
    D.IsSparsestRepresentation v x₀ ∧ ∀ x, D.IsSparsestRepresentation v x → x = x₀ := by
  refine isSparsestRepresentation_unique_of_lt_half_spark_toNat (hD.spark_ne_top (by omega)) hv ?_
  linarith [gribonval_nielsen_spark_bound hq hD]

/-- Elad–Bruckstein `ℓ₀` sparse recovery uniqueness: if `D` is a union of `2` orthonormal bases of
`EuclideanSpace ℝ m` (`[Nonempty m]`), `D.mulVec x₀ = v`, and
`((Function.support x₀).ncard : ℝ) < 1 / D.mutualCoherence`, then `x₀` is the unique sparsest
representation of `v`. -/
theorem isSparsestRepresentation_unique_of_elad_bruckstein {D : Matrix m n ℝ}
    (hD : D.IsOrthonormalBasisUnion 2) {v : m → ℝ} {x₀ : n → ℝ} (hv : D.mulVec x₀ = v)
    (hsupp : ((Function.support x₀).ncard : ℝ) < 1 / D.mutualCoherence) :
    D.IsSparsestRepresentation v x₀ ∧ ∀ x, D.IsSparsestRepresentation v x → x = x₀ := by
  refine isSparsestRepresentation_unique_of_lt_half_spark_toNat (hD.spark_ne_top (by decide)) hv ?_
  have heb := elad_bruckstein_spark_bound hD
  have hhalf : 1 / D.mutualCoherence = (2 / D.mutualCoherence) / 2 := by ring
  linarith

end GribonvalNielsen

/-! ### Section 5: Concrete Attainment and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Unnormalized `{±1}` sign pattern of the `4 × 4` Walsh–Hadamard matrix `H₄`. -/
def walshHadamardFourSign (i j : Fin 4) : ℝ :=
  if (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 2 ∨ j = 3)) ∨ (i = 3 ∧ (j = 1 ∨ j = 2)) then -1
  else 1

/-- Normalized `4 × 4` real Walsh–Hadamard orthogonal matrix `(1 / 2) • H₄`. -/
noncomputable def walshHadamardFour : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * walshHadamardFourSign i j

theorem walshHadamardFour_def :
    walshHadamardFour = Matrix.of fun i j ↦ (1 / 2 : ℝ) * walshHadamardFourSign i j := rfl

@[simp, grind =]
theorem walshHadamardFour_apply (i j : Fin 4) :
    walshHadamardFour i j = (1 / 2 : ℝ) * walshHadamardFourSign i j := rfl

/-- Orthogonality of `walshHadamardFour`: `walshHadamardFourᵀ * walshHadamardFour = 1`. -/
theorem walshHadamardFour_transpose_mul_self :
    walshHadamardFourᵀ * walshHadamardFour = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [walshHadamardFourSign] <;> norm_num

/-- `walshHadamardFour` belongs to `Matrix.unitaryGroup (Fin 4) ℝ`. -/
theorem walshHadamardFour_mem_unitaryGroup :
    walshHadamardFour ∈ Matrix.unitaryGroup (Fin 4) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact walshHadamardFour_transpose_mul_self

/-- The `4`-dimensional real Walsh–Hadamard orthonormal basis on `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def walshHadamardBasisFour :
    OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).map
    (Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨walshHadamardFour, walshHadamardFour_mem_unitaryGroup⟩)

@[simp]
theorem walshHadamardBasisFour_apply (j : Fin 4) :
    walshHadamardBasisFour j = walshHadamardFour.colEuclidean j := by
  simp only [walshHadamardBasisFour, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  exact Matrix.UnitaryGroup.toLinearIsometryEquiv_single
    ⟨walshHadamardFour, walshHadamardFour_mem_unitaryGroup⟩ j

/-- The `4 × 8` real identity–Walsh-Hadamard dictionary `[I₄  (1/2) H₄]`. -/
noncomputable def idWalshHadamardFour : Matrix (Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  Matrix.fromCols (1 : Matrix (Fin 4) (Fin 4) ℝ) walshHadamardFour

theorem idWalshHadamardFour_def :
    idWalshHadamardFour = Matrix.fromCols (1 : Matrix (Fin 4) (Fin 4) ℝ) walshHadamardFour := rfl

@[simp, grind =]
theorem idWalshHadamardFour_apply_inl (i j : Fin 4) :
    idWalshHadamardFour i (Sum.inl j) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := rfl

@[simp, grind =]
theorem idWalshHadamardFour_apply_inr (i j : Fin 4) :
    idWalshHadamardFour i (Sum.inr j) = walshHadamardFour i j := rfl

/-- `idWalshHadamardFour` is a union of `2` orthonormal bases of `EuclideanSpace ℝ (Fin 4)`. -/
theorem isOrthonormalBasisUnion_idWalshHadamardFour :
    idWalshHadamardFour.IsOrthonormalBasisUnion 2 := by
  let e : Fin 2 × Fin 4 ≃ Fin 4 ⊕ Fin 4 :=
    { toFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      invFun := fun s ↦ s.casesOn (fun j ↦ (0, j)) (fun j ↦ (1, j))
      left_inv := fun ⟨k, j⟩ ↦ by fin_cases k <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
  refine ⟨e, ![EuclideanSpace.basisFun (Fin 4) ℝ, walshHadamardBasisFour], fun k j ↦ ?_⟩
  fin_cases k
  · ext i; simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply, Matrix.one_apply, eq_comm]
  · ext i; simp [e]

/-- `idWalshHadamardFour` is a unit-column dictionary. -/
theorem isDictionary_idWalshHadamardFour : idWalshHadamardFour.IsDictionary :=
  isOrthonormalBasisUnion_idWalshHadamardFour.isDictionary (by decide)

/-- The mutual coherence of `idWalshHadamardFour` is `1 / 2`. -/
theorem mutualCoherence_idWalshHadamardFour :
    idWalshHadamardFour.mutualCoherence = 1 / 2 := by
  have hcol_inl (j : Fin 4) :
      idWalshHadamardFour.colEuclidean (Sum.inl j) = EuclideanSpace.basisFun (Fin 4) ℝ j := by
    ext i; simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, Matrix.one_apply, eq_comm]
  have hcol_inr (j : Fin 4) :
      idWalshHadamardFour.colEuclidean (Sum.inr j) = walshHadamardBasisFour j := by
    rw [walshHadamardBasisFour_apply]; ext i; simp
  have hcross (i j : Fin 4) :
      |⟪EuclideanSpace.basisFun (Fin 4) ℝ i, walshHadamardBasisFour j⟫_ℝ| = 1 / 2 := by
    rw [EuclideanSpace.basisFun_inner, walshHadamardBasisFour_apply, colEuclidean_apply,
      walshHadamardFour_apply, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    fin_cases i <;> fin_cases j <;> simp [walshHadamardFourSign]
  refine mutualCoherence_eq_of_norm_eq_one
    isOrthonormalBasisUnion_idWalshHadamardFour.norm_colEuclidean (by norm_num) ?_ ?_
  · rintro (i | i) (j | j) hij
    · have hne : i ≠ j := fun h ↦ hij (congr_arg Sum.inl h)
      rw [hcol_inl, hcol_inl, (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite]; simp [hne]
    · rw [hcol_inl, hcol_inr, hcross]
    · rw [hcol_inr, hcol_inl, real_inner_comm, hcross]
    · have hne : i ≠ j := fun h ↦ hij (congr_arg Sum.inr h)
      rw [hcol_inr, hcol_inr, walshHadamardBasisFour.inner_eq_ite]; simp [hne]
  · refine ⟨Sum.inl 0, Sum.inr 0, Sum.inl_ne_inr, ?_⟩
    rw [hcol_inl, hcol_inr, hcross]

/-- Positive attainment witness: `idWalshHadamardFour` has `spark = 4`. -/
theorem spark_idWalshHadamardFour : idWalshHadamardFour.spark = 4 := by
  refine le_antisymm ?_ ?_
  · let x : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim ![-1, -1, 0, 0] ![1, 0, 1, 0]
    have hx : x ≠ 0 := fun h0 ↦ by have := congr_fun h0 (Sum.inr 0); norm_num [x] at this
    have hDx : idWalshHadamardFour.mulVec x = 0 := by
      ext i
      rw [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four]
      fin_cases i <;> simp [x, walshHadamardFourSign] <;> norm_num
    have hsupp : Function.support x =
        (({Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 2} : Finset (Fin 4 ⊕ Fin 4)) : Set _) := by
      ext p; rcases p with i | i <;> fin_cases i <;> simp [x]
    have hcard : (Function.support x).ncard = 4 := by rw [hsupp, Set.ncard_coe_finset]; decide
    simpa [hcard] using spark_le_of_mulVec_eq_zero hx hDx
  · have htop := isOrthonormalBasisUnion_idWalshHadamardFour.spark_ne_top (by decide)
    have heb := elad_bruckstein_spark_bound isOrthonormalBasisUnion_idWalshHadamardFour
    rw [mutualCoherence_idWalshHadamardFour] at heb; norm_num at heb
    have hge_nat : 4 ≤ idWalshHadamardFour.spark.toNat := by exact_mod_cast heb
    rw [← ENat.natCast_toNat htop]
    exact_mod_cast hge_nat

/-- `idWalshHadamardFour` attains the Gribonval–Nielsen / Elad–Bruckstein lower bound at `q = 1`. -/
theorem spark_toNat_idWalshHadamardFour_eq_gribonval_nielsen :
    (idWalshHadamardFour.spark.toNat : ℝ) =
      (1 + 1 / (1 : ℝ)) * (1 / idWalshHadamardFour.mutualCoherence) := by
  rw [spark_idWalshHadamardFour, mutualCoherence_idWalshHadamardFour]; norm_num

/-- The `2 × 3` real Mercedes–Benz unit-column dictionary with columns `(1, 0)`,
`(-1/2, √3/2)`, and `(-1/2, -√3/2)`. -/
noncomputable def mercedesBenzDict : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else -1 / 2
    else if j = 0 then 0 else if j = 1 then Real.sqrt 3 / 2 else -Real.sqrt 3 / 2

theorem mercedesBenzDict_def : mercedesBenzDict = Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else -1 / 2
    else if j = 0 then 0 else if j = 1 then Real.sqrt 3 / 2 else -Real.sqrt 3 / 2 := rfl

private lemma norm_colEuclidean_mercedesBenzDict (j : Fin 3) :
    ‖mercedesBenzDict.colEuclidean j‖ = 1 := by
  have hsq : ‖mercedesBenzDict.colEuclidean j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases j
    · simp [mercedesBenzDict_def]
    · simp only [colEuclidean_apply, mercedesBenzDict_def, Matrix.of_apply, Real.norm_eq_abs,
        sq_abs]; norm_num [div_pow]
    · simp only [colEuclidean_apply, mercedesBenzDict_def, Matrix.of_apply, Real.norm_eq_abs,
        sq_abs]; norm_num [div_pow]
  nlinarith [norm_nonneg (mercedesBenzDict.colEuclidean j)]

/-- `mercedesBenzDict` is a unit-column dictionary. -/
theorem isDictionary_mercedesBenzDict : mercedesBenzDict.IsDictionary := by
  rw [isDictionary_iff_norm_eq_one_and_surjective_mulVecLin]
  refine ⟨norm_colEuclidean_mercedesBenzDict, fun v ↦ ?_⟩
  refine ⟨![v 0 + v 1 / Real.sqrt 3, 2 * v 1 / Real.sqrt 3, 0], ?_⟩
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i; rw [Matrix.mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> dsimp only [mercedesBenzDict_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · norm_num; field_simp; ring
  · norm_num

/-- `mercedesBenzDict` is not a union of `d` orthonormal bases for any `d : ℕ`. -/
theorem not_isOrthonormalBasisUnion_mercedesBenzDict (d : ℕ) :
    ¬ mercedesBenzDict.IsOrthonormalBasisUnion d := fun h ↦ by
  have hcard := h.card_cols; simp only [Fintype.card_fin] at hcard; omega

/-- The mutual coherence of `mercedesBenzDict` is `1 / 2`. -/
theorem mutualCoherence_mercedesBenzDict : mercedesBenzDict.mutualCoherence = 1 / 2 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hinner : ∀ i j : Fin 3, i ≠ j →
      |⟪mercedesBenzDict.colEuclidean i, mercedesBenzDict.colEuclidean j⟫_ℝ| = 1 / 2 := by
    intro i j hij; rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [colEuclidean_apply, mercedesBenzDict_def,
      Matrix.of_apply, RCLike.inner_apply, conj_trivial, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · exact absurd rfl hij
    · norm_num
    · norm_num
    · norm_num
    · exact absurd rfl hij
    · norm_num; rw [show (1 / 4 : ℝ) + -Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = -1 / 2 by nlinarith]
      norm_num
    · norm_num
    · norm_num; rw [show (1 / 4 : ℝ) + Real.sqrt 3 / 2 * (-Real.sqrt 3 / 2) = -1 / 2 by nlinarith]
      norm_num
    · exact absurd rfl hij
  exact mutualCoherence_eq_of_norm_eq_one norm_colEuclidean_mercedesBenzDict (by norm_num)
    (fun i j hij ↦ (hinner i j hij).le) ⟨0, 1, by decide, hinner 0 1 (by decide)⟩

/-- `mercedesBenzDict` is in General Linear Position. -/
theorem inGeneralLinearPosition_mercedesBenzDict : mercedesBenzDict.InGeneralLinearPosition :=
  inGeneralLinearPosition_of_card_lt_one_add_inv_mutualCoherence
    isDictionary_mercedesBenzDict.colEuclidean_ne_zero
    (by rw [mutualCoherence_mercedesBenzDict]; norm_num)
    (by rw [mutualCoherence_mercedesBenzDict, Fintype.card_fin]; norm_num)

/-- `mercedesBenzDict` has `spark = 3`. -/
theorem spark_mercedesBenzDict : mercedesBenzDict.spark = 3 := by
  have hspark := (inGeneralLinearPosition_iff_spark_eq_card_add_one
    (by decide : Fintype.card (Fin 2) < Fintype.card (Fin 3))).mp
    inGeneralLinearPosition_mercedesBenzDict
  rw [Fintype.card_fin] at hspark; norm_num at hspark; exact hspark

/-- Hypothesis-sharpness witness: `mercedesBenzDict` is a unit-column dictionary satisfying
`(mercedesBenzDict.spark.toNat : ℝ) = 3 < 4 = 2 / mercedesBenzDict.mutualCoherence`, showing that
the Elad–Bruckstein / Gribonval–Nielsen `2 / μ` bound can fail outside unions of orthonormal
bases. -/
theorem spark_toNat_lt_two_div_mutualCoherence_mercedesBenzDict :
    (mercedesBenzDict.spark.toNat : ℝ) < 2 / mercedesBenzDict.mutualCoherence := by
  rw [spark_mercedesBenzDict, mutualCoherence_mercedesBenzDict]; norm_num

end Witnesses

end Matrix

