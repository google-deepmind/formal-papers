/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Spark

import Mathlib.Algebra.Field.ZMod

/-!
# Matrix Spark Uniqueness, Reindexing, and Binary Characteristic-Zero Lifts

Nullspace support characterizations of strict lower bounds on `Matrix.spark`, invariance of
`Matrix.spark` under row and column equivalences, row-count upper bounds, the Donoho–Elad
uniqueness criteria for sparse linear systems (under at-most-`k` and exact-`k` support
constraints), preservation of strict spark bounds under lifting `{0, 1}`-valued matrices from
`ZMod 2` to characteristic-zero fields, and concrete witnesses establishing non-vacuity and
hypothesis sharpness. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `Matrix.lt_spark_iff_forall_mulVec_ne_zero`: strict lower bound `(k : ℕ∞) < G.spark`
  characterized by triviality of `ker G.mulVec` on vectors of support cardinality at most `k`.
- `Matrix.spark_submatrix_equiv`, `Matrix.spark_reindex`: invariance of `Matrix.spark` under
  submatrix and `Matrix.reindex` row/column equivalences.
- `Matrix.le_card_row_of_lt_spark`: row-count bound `r ≤ Fintype.card m` from `(r : ℕ∞) < G.spark`
  when `r ≤ Fintype.card n` or `Fintype.card m < Fintype.card n`.
- `Matrix.unique_le_sparse_mulVec_iff_lt_spark`, `Matrix.eq_of_ncard_support_le_of_lt_spark`,
  `Matrix.unique_eq_sparse_mulVec_iff_lt_spark`, `Matrix.eq_of_ncard_support_eq_of_lt_spark`:
  Donoho–Elad sparse recovery uniqueness criteria for support cardinality `≤ k` and `= k`.
- `Matrix.lt_spark_zmodTwoLift`: lifting `H : Matrix m n (ZMod 2)` via `b ↦ (b.val : 𝕜)` to a
  characteristic-zero field preserves `(r : ℕ∞) < spark`.
- `Matrix.lt_spark_fin_two_three_witness`, `Matrix.not_lt_spark_fin_two_three_witness`,
  `Matrix.exists_not_le_card_row_of_lt_spark`,
  `Matrix.exists_unique_eq_sparse_mulVec_not_lt_spark_zmodTwo`,
  `Matrix.exists_unique_eq_sparse_mulVec_not_lt_spark_of_card_lt`,
  `Matrix.exists_lt_spark_zmodTwoLift_not_lt_spark`: concrete witnesses and sharpness
  counterexamples.

## References

- D. L. Donoho and M. Elad, *Optimally sparse representation in general (nonorthogonal)
  dictionaries via $\ell^1$ minimization*, Proc. Natl. Acad. Sci. USA **100** (2003), no. 5,
  2197–2202, `doi:10.1073/pnas.0437847100`.
- R. Gribonval and M. Nielsen, *Sparse representations in unions of bases*, IEEE Trans. Inform.
  Theory **49** (2003), no. 12, 3320–3325, `doi:10.1109/tit.2003.820031`.
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, New York, 2013, `doi:10.1007/978-0-8176-4948-7`.
- M. Elad, *Sparse and Redundant Representations: From Theory to Applications in Signal and Image
  Processing*, Springer, New York, 2010, `doi:10.1007/978-1-4419-7011-4`.
* Yahia Shabara, C. Emre Koksal, Eylem Ekici, *How Long to Estimate Sparse MIMO Channels*,
  arXiv:2101.07287 (2021) (source licensed under CC BY 4.0).

## Tags

matrix spark, sparse recovery, Donoho–Elad uniqueness, binary matrix lift
-/

public section

namespace Matrix

private lemma ncard_support_eq_filter_card {n 𝕜 : Type*} [Fintype n] [Zero 𝕜] [DecidableEq 𝕜]
    (x : n → 𝕜) :
    (Function.support x).ncard = (Finset.univ.filter fun j ↦ x j ≠ 0).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext j
  simp

private lemma le_spark_submatrix_row {p q p' 𝕜 : Type*} [Semiring 𝕜] [Fintype q]
    (e : p' ≃ p) (A : Matrix p q 𝕜) :
    (A.submatrix e id).spark ≤ A.spark :=
  le_spark_iff.mpr fun x hx hAx ↦ spark_le_of_mulVec_eq_zero hx <|
    funext fun i' ↦ by simpa [mulVec, dotProduct] using congr_fun hAx (e i')

/-! ### Section 1: Nullspace Characterization, Reindexing, and Row Bounds -/

section SparkSemiring

variable {m n m' n' 𝕜 : Type*} [Semiring 𝕜] [Fintype n]

/-- A natural number `k` is strictly less than `G.spark` if and only if every vector in the kernel
of `G.mulVec` with support cardinality at most `k` is zero. -/
theorem lt_spark_iff_forall_mulVec_ne_zero (G : Matrix m n 𝕜) (k : ℕ) :
    (k : ℕ∞) < G.spark ↔
      ∀ x : n → 𝕜, (Function.support x).ncard ≤ k → G *ᵥ x = 0 → x = 0 := by
  have hlt : (k : ℕ∞) < G.spark ↔ ((k + 1 : ℕ) : ℕ∞) ≤ G.spark := by
    cases G.spark with
    | top => simp
    | coe r => norm_cast
  rw [hlt, le_spark_iff]
  refine ⟨fun h x hx hGx ↦ by_contra fun hx0 ↦ ?_, fun h x hx0 hGx ↦ ?_⟩
  · have hle : k + 1 ≤ (Function.support x).ncard := by exact_mod_cast h x hx0 hGx
    omega
  · by_contra hlt'
    have hle : (Function.support x).ncard ≤ k := by
      have : (Function.support x).ncard < k + 1 := by exact_mod_cast lt_of_not_ge hlt'
      omega
    exact hx0 (h x hle hGx)

/-- Reindexing rows and columns along equivalences via `Matrix.submatrix` preserves
`Matrix.spark`. -/
@[simp]
theorem spark_submatrix_equiv [Fintype n'] (em : m' ≃ m) (en : n' ≃ n) (G : Matrix m n 𝕜) :
    (G.submatrix em en).spark = G.spark := by
  have hsub_row : G.submatrix id en = (G.submatrix em en).submatrix em.symm id := by
    ext i j; simp
  have hrow_eq : (G.submatrix em en).spark = (G.submatrix id en).spark :=
    le_antisymm
      (le_spark_submatrix_row em (G.submatrix id en))
      ((congr_arg spark hsub_row).trans_le (le_spark_submatrix_row em.symm (G.submatrix em en)))
  have hsub_col : (G.submatrix id en).submatrix id en.symm = G := by
    ext i j; simp
  have hcol_eq : (G.submatrix id en).spark = G.spark :=
    le_antisymm
      ((le_spark_submatrix (G.submatrix id en) en.symm.injective).trans_eq
        (congr_arg spark hsub_col))
      (le_spark_submatrix G en.injective)
  exact hrow_eq.trans hcol_eq

/-- Reindexing rows and columns by equivalences preserves `Matrix.spark`. -/
theorem spark_reindex [Fintype n'] (em : m ≃ m') (en : n ≃ n') (G : Matrix m n 𝕜) :
    (G.reindex em en).spark = G.spark := by
  simp

end SparkSemiring

section RowBound

variable {m n 𝕜 : Type*} [Field 𝕜] [Fintype m] [Fintype n]

/-- If `(r : ℕ∞) < G.spark` and either `r ≤ Fintype.card n` or `Fintype.card m < Fintype.card n`,
then `r ≤ Fintype.card m`. -/
theorem le_card_row_of_lt_spark {G : Matrix m n 𝕜} {r : ℕ}
    (hr : r ≤ Fintype.card n ∨ Fintype.card m < Fintype.card n)
    (hspark : (r : ℕ∞) < G.spark) :
    r ≤ Fintype.card m := by
  rcases hr with hrn | hmn
  · classical
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset n))
      (by simpa using hrn)
    have hli := (lt_spark_iff_linearIndependent G r).mp hspark S hScard.le
    simpa [hScard] using hli.fintype_card_le_finrank
  · have hlt : (r : ℕ∞) < ((Fintype.card m + 1 : ℕ) : ℕ∞) :=
      hspark.trans_le (by simpa using spark_le_card_add_one G hmn)
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)

end RowBound

/-! ### Section 2: Donoho–Elad Sparse Uniqueness Criteria -/

private lemma ncard_support_sub_le {n 𝕜 : Type*} [Ring 𝕜] [Finite n] {x₁ x₂ : n → 𝕜} :
    (Function.support (x₁ - x₂)).ncard ≤
      (Function.support x₁).ncard + (Function.support x₂).ncard := by
  have hsub : Function.support (x₁ - x₂) ⊆ Function.support x₁ ∪ Function.support x₂ := by
    intro j hj
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
    simp [hnot.1, hnot.2] at hj
  exact (Set.ncard_le_ncard hsub ((Set.toFinite _).union (Set.toFinite _))).trans
    (Set.ncard_union_le _ _)

private lemma ncard_support_ite_le {n 𝕜 : Type*} [Zero 𝕜] (T : Finset n)
    [DecidablePred (· ∈ T)] (f : n → 𝕜) :
    (Function.support fun j ↦ if j ∈ T then f j else 0).ncard ≤ T.card := by
  have hsub : Function.support (fun j ↦ if j ∈ T then f j else 0) ⊆ (T : Set n) := by
    intro j hj
    by_contra hjT
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hj
    exact hjT hj.1
  simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub T.finite_toSet

section SparseUniquenessRing

variable {m n 𝕜 : Type*} [Ring 𝕜] [Fintype n]

/-- Donoho–Elad sparse uniqueness criterion for bounded support: over any ring `𝕜`, linear
measurements `G *ᵥ x` uniquely determine vectors of support cardinality at most `k` if and only if
`((2 * k : ℕ) : ℕ∞) < G.spark`. -/
theorem unique_le_sparse_mulVec_iff_lt_spark (G : Matrix m n 𝕜) (k : ℕ) :
    (((2 * k : ℕ) : ℕ∞) < G.spark) ↔
      ∀ (y : m → 𝕜) (x₁ x₂ : n → 𝕜),
        (Function.support x₁).ncard ≤ k → (Function.support x₂).ncard ≤ k →
        G *ᵥ x₁ = y → G *ᵥ x₂ = y → x₁ = x₂ := by
  classical
  rw [lt_spark_iff_forall_mulVec_ne_zero]
  refine ⟨fun h y x₁ x₂ hx₁ hx₂ hy₁ hy₂ ↦ ?_, fun h v hv hGv ↦ ?_⟩
  · have hdiff : G *ᵥ (x₁ - x₂) = 0 := by rw [mulVec_sub, hy₁, hy₂, sub_self]
    have hsupp : (Function.support (x₁ - x₂)).ncard ≤ 2 * k :=
      ncard_support_sub_le.trans (by omega)
    exact sub_eq_zero.mp (h (x₁ - x₂) hsupp hdiff)
  · let S : Finset n := Finset.univ.filter fun j ↦ v j ≠ 0
    have hScard : S.card ≤ 2 * k := by rwa [← ncard_support_eq_filter_card]
    obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq (min_le_right k S.card)
    let S₂ : Finset n := S \ S₁
    let x₁ : n → 𝕜 := fun j ↦ if j ∈ S₁ then v j else 0
    let x₂ : n → 𝕜 := fun j ↦ if j ∈ S₂ then -v j else 0
    have hx₁ : (Function.support x₁).ncard ≤ k :=
      (ncard_support_ite_le S₁ v).trans (by rw [hS₁card]; exact min_le_left k S.card)
    have hx₂ : (Function.support x₂).ncard ≤ k := by
      have hS₂card : S₂.card ≤ k := by
        rw [Finset.card_sdiff_of_subset hS₁sub, hS₁card]; omega
      exact (ncard_support_ite_le S₂ (-v)).trans hS₂card
    have hv_eq : v = x₁ - x₂ := by
      ext j
      by_cases hjS : j ∈ S
      · by_cases hj1 : j ∈ S₁
        · have hj2 : j ∉ S₂ := fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hj1
          simp [x₁, x₂, hj1, hj2]
        · have hj2 : j ∈ S₂ := Finset.mem_sdiff.mpr ⟨hjS, hj1⟩
          simp [x₁, x₂, hj1, hj2]
      · have hj1 : j ∉ S₁ := fun hmem ↦ hjS (hS₁sub hmem)
        have hj2 : j ∉ S₂ := fun hmem ↦ hjS (Finset.sdiff_subset hmem)
        have hv0 : v j = 0 := by simpa [S] using hjS
        simp [x₁, x₂, hj1, hj2, hv0]
    have hGx : G *ᵥ x₁ = G *ᵥ x₂ :=
      sub_eq_zero.mp (by rw [← mulVec_sub, ← hv_eq, hGv])
    rw [hv_eq, h (G *ᵥ x₁) x₁ x₂ hx₁ hx₂ rfl hGx.symm, sub_self]

/-- Direct uniqueness corollary of `Matrix.unique_le_sparse_mulVec_iff_lt_spark` for two vectors of
support cardinality at most `k` having equal image under `G.mulVec`. -/
theorem eq_of_ncard_support_le_of_lt_spark {G : Matrix m n 𝕜} {k : ℕ}
    (hspark : ((2 * k : ℕ) : ℕ∞) < G.spark) {x₁ x₂ : n → 𝕜}
    (hx₁ : (Function.support x₁).ncard ≤ k) (hx₂ : (Function.support x₂).ncard ≤ k)
    (hmul : G *ᵥ x₁ = G *ᵥ x₂) :
    x₁ = x₂ :=
  (unique_le_sparse_mulVec_iff_lt_spark G k).mp hspark (G *ᵥ x₁) x₁ x₂ hx₁ hx₂ rfl hmul.symm

end SparseUniquenessRing

private lemma exists_eq_sparse_diff_of_card_lt {n 𝕜 : Type*} [Field 𝕜] [Fintype n]
    (hchar : (2 : 𝕜) ≠ 0) {k : ℕ} (hk : k ≤ Fintype.card n) {v : n → 𝕜}
    (S : Finset n) (hv_mem : ∀ j, v j ≠ 0 ↔ j ∈ S) (hsk : S.card < k) :
    ∃ z₁ z₂ : n → 𝕜,
      (Function.support z₁).ncard = k ∧ (Function.support z₂).ncard = k ∧ z₁ - z₂ = v := by
  classical
  have hcompl : k - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]; omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hcompl
  let z₁ : n → 𝕜 := fun j ↦ if j ∈ S then 2 * v j else if j ∈ D then 1 else 0
  let z₂ : n → 𝕜 := fun j ↦ if j ∈ S then v j else if j ∈ D then 1 else 0
  have hSD : Disjoint S D :=
    Finset.disjoint_left.mpr fun j hjS hjD ↦ (Finset.mem_sdiff.mp (hDsub hjD)).2 hjS
  have hsupp1 : Function.support z₁ = (S ∪ D : Finset n) := by
    ext j
    by_cases hjS : j ∈ S
    · simp [z₁, hjS, mul_ne_zero hchar ((hv_mem j).mpr hjS)]
    · by_cases hjD : j ∈ D <;> simp [z₁, hjS, hjD]
  have hsupp2 : Function.support z₂ = (S ∪ D : Finset n) := by
    ext j
    by_cases hjS : j ∈ S
    · simp [z₂, hjS, (hv_mem j).mpr hjS]
    · by_cases hjD : j ∈ D <;> simp [z₂, hjS, hjD]
  refine ⟨z₁, z₂, ?_, ?_, ?_⟩
  · rw [hsupp1, Set.ncard_coe_finset, Finset.card_union_of_disjoint hSD, hDcard]; omega
  · rw [hsupp2, Set.ncard_coe_finset, Finset.card_union_of_disjoint hSD, hDcard]; omega
  · ext j
    by_cases hjS : j ∈ S
    · simp [z₁, z₂, hjS]; ring
    · have hv0j : v j = 0 := not_not.mp fun hne' ↦ hjS ((hv_mem j).mp hne')
      by_cases hjD : j ∈ D <;> simp [z₁, z₂, hjS, hjD, hv0j]

private lemma exists_eq_sparse_diff_of_le_card {n 𝕜 : Type*} [Field 𝕜]
    (hchar : (2 : 𝕜) ≠ 0) {k : ℕ} {v : n → 𝕜}
    (S : Finset n) (hv_mem : ∀ j, v j ≠ 0 ↔ j ∈ S)
    (hsk : k ≤ S.card) (hSle : S.card ≤ 2 * k) :
    ∃ z₁ z₂ : n → 𝕜,
      (Function.support z₁).ncard = k ∧ (Function.support z₂).ncard = k ∧ z₁ - z₂ = v := by
  classical
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (show S.card - k ≤ S.card by omega)
  have hB_le : 2 * k - S.card ≤ (S \ A).card := by
    rw [Finset.card_sdiff_of_subset hAS, hAcard]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hB_le
  let C : Finset n := (S \ A) \ B
  have hAB : Disjoint A B :=
    Finset.disjoint_left.mpr fun j hjA hjB ↦ (Finset.mem_sdiff.mp (hBsub hjB)).2 hjA
  have hAC : Disjoint A C :=
    Finset.disjoint_left.mpr fun j hjA hjC ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hjC).1).2 hjA
  have hBC : Disjoint B C :=
    Finset.disjoint_left.mpr fun j hjB hjC ↦ (Finset.mem_sdiff.mp hjC).2 hjB
  have hCcard : C.card = S.card - k := by
    rw [Finset.card_sdiff_of_subset hBsub, Finset.card_sdiff_of_subset hAS, hAcard, hBcard]; omega
  have hS_eq : S = A ∪ B ∪ C := by
    ext j
    simp only [C, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun hj ↦ by by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [hj, ha, hb],
      fun hmem ↦ by
        rcases hmem with (hjA | hjB) | ⟨⟨hjS, -⟩, -⟩
        · exact hAS hjA
        · exact Finset.sdiff_subset (hBsub hjB)
        · exact hjS⟩
  let z₁ : n → 𝕜 := fun j ↦ if j ∈ A then v j else if j ∈ B then 2 * v j else 0
  let z₂ : n → 𝕜 := fun j ↦ if j ∈ B then v j else if j ∈ C then -v j else 0
  have hsupp1 : Function.support z₁ = (A ∪ B : Finset n) := by
    ext j
    by_cases hjA : j ∈ A
    · simp [z₁, hjA, (hv_mem j).mpr (hAS hjA)]
    · by_cases hjB : j ∈ B
      · have hvj : v j ≠ 0 := (hv_mem j).mpr (Finset.sdiff_subset (hBsub hjB))
        simp [z₁, hjA, hjB, mul_ne_zero hchar hvj]
      · simp [z₁, hjA, hjB]
  have hsupp2 : Function.support z₂ = (B ∪ C : Finset n) := by
    ext j
    by_cases hjB : j ∈ B
    · simp [z₂, hjB, (hv_mem j).mpr (Finset.sdiff_subset (hBsub hjB))]
    · by_cases hjC : j ∈ C
      · have hvj : v j ≠ 0 := (hv_mem j).mpr (Finset.sdiff_subset (Finset.sdiff_subset hjC))
        simp [z₂, hjB, hjC, neg_ne_zero.mpr hvj]
      · simp [z₂, hjB, hjC]
  refine ⟨z₁, z₂, ?_, ?_, ?_⟩
  · rw [hsupp1, Set.ncard_coe_finset, Finset.card_union_of_disjoint hAB, hAcard, hBcard]; omega
  · rw [hsupp2, Set.ncard_coe_finset, Finset.card_union_of_disjoint hBC, hBcard, hCcard]; omega
  · ext j
    by_cases hjA : j ∈ A
    · simp [z₁, z₂, hjA, Finset.disjoint_left.mp hAB hjA, Finset.disjoint_left.mp hAC hjA]
    · by_cases hjB : j ∈ B
      · simp [z₁, z₂, hjA, hjB]; ring
      · by_cases hjC : j ∈ C
        · simp [z₁, z₂, hjA, hjB, hjC]
        · have hjS : j ∉ S := by rw [hS_eq]; simp [hjA, hjB, hjC]
          have hv0j : v j = 0 := not_not.mp fun hne' ↦ hjS ((hv_mem j).mp hne')
          simp [z₁, z₂, hjA, hjB, hjC, hv0j]

section SparseUniquenessField

variable {m n 𝕜 : Type*} [Field 𝕜] [Fintype n]

/-- Donoho–Elad sparse uniqueness criterion for exact support cardinality: over a field `𝕜` with
`(2 : 𝕜) ≠ 0` and `k ≤ Fintype.card n`, linear measurements `G *ᵥ x` uniquely determine vectors of
exact support cardinality `k` if and only if `((2 * k : ℕ) : ℕ∞) < G.spark`. -/
theorem unique_eq_sparse_mulVec_iff_lt_spark {G : Matrix m n 𝕜} {k : ℕ}
    (hchar : (2 : 𝕜) ≠ 0) (hk : k ≤ Fintype.card n) :
    (((2 * k : ℕ) : ℕ∞) < G.spark) ↔
      ∀ (y : m → 𝕜) (x₁ x₂ : n → 𝕜),
        (Function.support x₁).ncard = k → (Function.support x₂).ncard = k →
        G *ᵥ x₁ = y → G *ᵥ x₂ = y → x₁ = x₂ := by
  classical
  rw [unique_le_sparse_mulVec_iff_lt_spark]
  refine ⟨fun h y x₁ x₂ hx₁ hx₂ hy₁ hy₂ ↦ h y x₁ x₂ hx₁.le hx₂.le hy₁ hy₂,
    fun h y x₁ x₂ hx₁ hx₂ hy₁ hy₂ ↦ by_contra fun hne ↦ ?_⟩
  let v : n → 𝕜 := x₁ - x₂
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hne
  have hGv : G *ᵥ v = 0 := by rw [mulVec_sub, hy₁, hy₂, sub_self]
  let S : Finset n := Finset.univ.filter fun j ↦ v j ≠ 0
  have hv_mem : ∀ j, v j ≠ 0 ↔ j ∈ S := fun j ↦ by simp [S]
  have hSle : S.card ≤ 2 * k := by
    rw [← ncard_support_eq_filter_card]
    exact ncard_support_sub_le.trans (by omega)
  -- Step 1: Express `v = z₁ - z₂` as a difference of two exact-`k`-sparse vectors.
  have hex : ∃ z₁ z₂ : n → 𝕜,
      (Function.support z₁).ncard = k ∧ (Function.support z₂).ncard = k ∧ z₁ - z₂ = v := by
    by_cases hsk : S.card < k
    · exact exists_eq_sparse_diff_of_card_lt hchar hk S hv_mem hsk
    · exact exists_eq_sparse_diff_of_le_card hchar S hv_mem (not_lt.mp hsk) hSle
  -- Step 2: Apply exact-`k`-sparse uniqueness to `z₁` and `z₂` to derive `v = 0`.
  obtain ⟨z₁, z₂, hz₁_card, hz₂_card, hz_diff⟩ := hex
  have hGz : G *ᵥ z₁ = G *ᵥ z₂ := sub_eq_zero.mp (by rw [← mulVec_sub, hz_diff, hGv])
  rw [h (G *ᵥ z₁) z₁ z₂ hz₁_card hz₂_card rfl hGz.symm, sub_self] at hz_diff
  exact hv0 hz_diff.symm

/-- Direct uniqueness corollary for two vectors of exact support cardinality `k` having equal image
under `G.mulVec`. -/
theorem eq_of_ncard_support_eq_of_lt_spark {G : Matrix m n 𝕜} {k : ℕ}
    (hspark : ((2 * k : ℕ) : ℕ∞) < G.spark) {x₁ x₂ : n → 𝕜}
    (hx₁ : (Function.support x₁).ncard = k) (hx₂ : (Function.support x₂).ncard = k)
    (hmul : G *ᵥ x₁ = G *ᵥ x₂) :
    x₁ = x₂ :=
  eq_of_ncard_support_le_of_lt_spark hspark hx₁.le hx₂.le hmul

end SparseUniquenessField

/-! ### Section 3: Characteristic-Zero Lift of Binary Matrices -/

section BinaryLift

private lemma exists_odd_int_mulVec_eq_zero {m k : Type*} [Fintype k]
    (H : Matrix m k (ZMod 2)) (v : k → ℤ) (hv : v ≠ 0)
    (hHv : (H.map fun b ↦ (b.val : ℤ)) *ᵥ v = 0) :
    ∃ w : k → ℤ, (∃ j, ¬ Even (w j)) ∧ (H.map fun b ↦ (b.val : ℤ)) *ᵥ w = 0 := by
  classical
  let M : ℕ := ∑ j : k, (v j).natAbs
  induction hM : M using Nat.strong_induction_on generalizing v with
  | ind N ih =>
    by_cases hodd : ∃ j, ¬ Even (v j)
    · exact ⟨v, hodd, hHv⟩
    · push Not at hodd
      let v' : k → ℤ := fun j ↦ v j / 2
      have hv_eq : ∀ j, v j = 2 * v' j := fun j ↦ (Int.two_mul_ediv_two_of_even (hodd j)).symm
      have hv'0 : v' ≠ 0 := fun hzero ↦ hv <| funext fun j ↦ by simp [hv_eq j, hzero]
      have hHv' : (H.map fun b ↦ (b.val : ℤ)) *ᵥ v' = 0 := by
        ext i
        have hi := congr_fun hHv i
        have h2 : (2 : ℤ) * ((H.map fun b ↦ (b.val : ℤ)) *ᵥ v') i = 0 := calc
          (2 : ℤ) * ((H.map fun b ↦ (b.val : ℤ)) *ᵥ v') i
            = ∑ j : k, (H.map fun b ↦ (b.val : ℤ)) i j * (2 * v' j) := by
              simp only [mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ((H.map fun b ↦ (b.val : ℤ)) *ᵥ v) i := by
              simp only [mulVec, dotProduct]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [← hv_eq j]
          _ = 0 := hi
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hMlt : ∑ j : k, (v' j).natAbs < N := by
        rw [← hM]
        have hle : ∀ j ∈ Finset.univ, (v' j).natAbs ≤ (v j).natAbs := fun j _ ↦ by
          have : (v j).natAbs = 2 * (v' j).natAbs := by rw [hv_eq j, Int.natAbs_mul]; rfl
          omega
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv'0
        refine Finset.sum_lt_sum hle ⟨j₀, Finset.mem_univ j₀, ?_⟩
        have h1 : (v j₀).natAbs = 2 * (v' j₀).natAbs := by rw [hv_eq j₀, Int.natAbs_mul]; rfl
        have h2 : 0 < (v' j₀).natAbs := Int.natAbs_pos.mpr hj₀
        omega
      exact ih (∑ j : k, (v' j).natAbs) hMlt v' hv'0 hHv' rfl

private lemma exists_finset_rows_mulVec_eq_zero_imp {m k : Type*} [Fintype k]
    (A : Matrix m k ℚ) (W : Submodule ℚ (k → ℚ))
    (hW : ∀ x ∈ W, A *ᵥ x = 0 → x = 0) :
    ∃ I : Finset m, ∀ x ∈ W, (∀ i ∈ I, (A *ᵥ x) i = 0) → x = 0 := by
  classical
  let d : ℕ := Module.finrank ℚ W
  induction hd : d using Nat.strong_induction_on generalizing W with
  | ind n_dim ih =>
    by_cases hbot : W = ⊥
    · exact ⟨∅, fun x hx _ ↦ by simpa [hbot] using hx⟩
    · obtain ⟨x₀, hx₀W, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hex : ∃ i₀ : m, (A *ᵥ x₀) i₀ ≠ 0 := by
        by_contra! hall
        exact hx₀0 (hW x₀ hx₀W (funext hall))
      obtain ⟨i₀, hi₀⟩ := hex
      let f : (k → ℚ) →ₗ[ℚ] ℚ :=
        { toFun := fun x ↦ (A *ᵥ x) i₀
          map_add' := fun x y ↦ by simp [mulVec_add]
          map_smul' := fun r x ↦ by simp [mulVec_smul] }
      let W' : Submodule ℚ (k → ℚ) := W ⊓ LinearMap.ker f
      have hlt : W' < W := lt_of_le_of_ne inf_le_left fun heq ↦ by
        have hx₀W' : x₀ ∈ W' := heq ▸ hx₀W
        exact hi₀ hx₀W'.2
      have hdim : Module.finrank ℚ W' < n_dim := by
        rw [← hd]
        exact Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨I', hI'⟩ := ih (Module.finrank ℚ W') hdim W'
        (fun x hx hAx ↦ hW x hx.1 hAx) rfl
      refine ⟨insert i₀ I', fun x hx hall ↦ hI' x ⟨hx, ?_⟩ fun i hi ↦
        hall i (Finset.mem_insert_of_mem hi)⟩
      exact hall i₀ (Finset.mem_insert_self i₀ I')

private lemma linearIndependent_rat_zmodTwoLift {m n : Type*}
    (H : Matrix m n (ZMod 2)) (S : Finset n)
    (hli2 : LinearIndependent (ZMod 2) (fun j : S ↦ H.col j.val)) :
    LinearIndependent ℚ
      (fun j : S ↦ ((H.submatrix id Subtype.val).map fun b ↦ (b.val : ℚ)).col j) := by
  classical
  let Hrat : Matrix m S ℚ := (H.submatrix id Subtype.val).map fun b ↦ (b.val : ℚ)
  by_contra hdep
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc, j₀, hj₀⟩ := hdep
  let d : ℕ := ∏ j : S, (c j).den
  have hdpos : 0 < d := Finset.prod_pos fun j _ ↦ (c j).pos
  let v : S → ℤ := fun j ↦ (c j * (d : ℚ)).num
  have hcd : ∀ j : S, ((c j * (d : ℚ)).num : ℚ) = c j * (d : ℚ) := fun j ↦ by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i : S ↦ (c i).den) (Finset.mem_univ j)
    have hq' : (d : ℚ) = ((c j).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
    have hmul : c j * (d : ℚ) = (((c j).num * (q : ℤ) : ℤ) : ℚ) := by
      rw [hq', ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]
    rw [hmul, Rat.num_intCast]
  have hv0 : v ≠ 0 := fun hzero ↦ by
    have hj₀' : (c j₀ * (d : ℚ)).num = 0 := congr_fun hzero j₀
    have hq0 : c j₀ * (d : ℚ) = 0 := by rw [← hcd j₀, hj₀', Int.cast_zero]
    exact hj₀ ((mul_eq_zero.mp hq0).resolve_right (Nat.cast_ne_zero.mpr hdpos.ne'))
  have hHv : ((H.submatrix id Subtype.val).map fun b ↦ (b.val : ℤ)) *ᵥ v = 0 := by
    ext i
    have hi : (∑ j : S, c j * Hrat i j) * (d : ℚ) = 0 := by
      have hci := congr_fun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, Pi.zero_apply] at hci
      rw [hci, zero_mul]
    have hint :
        ((((H.submatrix id Subtype.val).map fun b ↦ (b.val : ℤ)) *ᵥ v) i : ℚ) = 0 := by
      simp only [mulVec, dotProduct, map_apply, submatrix_apply, id_eq, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast]
      calc ∑ j : S, ((H i j.val).val : ℚ) * (v j : ℚ)
          = ∑ j : S, ((H i j.val).val : ℚ) * (c j * (d : ℚ)) :=
            Finset.sum_congr rfl fun j _ ↦ by simp [v, hcd j]
        _ = (∑ j : S, c j * Hrat i j) * (d : ℚ) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [Hrat, map_apply, submatrix_apply, id_eq]; ring
        _ = 0 := hi
    exact Int.cast_eq_zero.mp hint
  obtain ⟨w, ⟨j₁, hj₁⟩, hHw⟩ :=
    exists_odd_int_mulVec_eq_zero (H.submatrix id Subtype.val) v hv0 hHv
  let w2 : S → ZMod 2 := fun j ↦ (w j : ZMod 2)
  have hw2_0 : w2 j₁ ≠ 0 := fun h1 ↦
    hj₁ (even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1))
  have hsum2 : ∑ j : S, w2 j • H.col j.val = 0 := by
    ext i
    have hcast : ((∑ j : S, ((H i j.val).val : ℤ) * w j : ℤ) : ZMod 2) = 0 := by
      simpa [mulVec, dotProduct] using congr_arg (Int.cast (R := ZMod 2)) (congr_fun hHw i)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, w2, mul_comm] using hcast
  exact hw2_0 (Fintype.linearIndependent_iff.mp hli2 w2 hsum2 j₁)

/-- Lifting a binary matrix `H : Matrix m n (ZMod 2)` via `b ↦ (b.val : 𝕜)` to any field `𝕜` of
characteristic zero preserves `(r : ℕ∞) < spark`. -/
theorem lt_spark_zmodTwoLift {m n 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Fintype n]
    (H : Matrix m n (ZMod 2)) (r : ℕ) (hspark : (r : ℕ∞) < H.spark) :
    (r : ℕ∞) < (H.map fun b ↦ (b.val : 𝕜)).spark := by
  classical
  rw [lt_spark_iff_linearIndependent] at hspark ⊢
  intro S hScard
  -- Step 1: Lift linear independence from `ZMod 2` to `ℚ`.
  let Hrat : Matrix m S ℚ := (H.submatrix id Subtype.val).map fun b ↦ (b.val : ℚ)
  have hliRat : LinearIndependent ℚ (fun j : S ↦ Hrat.col j) :=
    linearIndependent_rat_zmodTwoLift H S (hspark S hScard)
  -- Step 2: Extract a finite row subset `I` on which `Hrat` is injective, and a left inverse `M`.
  have hkerRat : ∀ x : S → ℚ, Hrat *ᵥ x = 0 → x = 0 := fun x hx ↦
    funext (Fintype.linearIndependent_iff.mp hliRat x <|
      funext fun i ↦ by simpa [mulVec, dotProduct, mul_comm] using congr_fun hx i)
  obtain ⟨I, hI⟩ := exists_finset_rows_mulVec_eq_zero_imp Hrat ⊤ fun x _ hx ↦ hkerRat x hx
  let HratI : Matrix I S ℚ := Hrat.submatrix Subtype.val id
  have hinjI : LinearMap.ker HratI.mulVecLin = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦
      hI x trivial fun i hi ↦ congr_fun hx ⟨i, hi⟩
  obtain ⟨L, hL⟩ := HratI.mulVecLin.exists_leftInverse_of_injective hinjI
  let M : S → I → ℚ := fun s i ↦ L (Pi.single i 1) s
  have hM : ∀ s u : S, ∑ i : I, M s i * HratI i u = if s = u then 1 else 0 := fun s u ↦ by
    have hcol : HratI.mulVecLin (Pi.single u 1) = ∑ i : I, HratI i u • Pi.single i (1 : ℚ) := by
      ext i; simp [mulVec_single, Pi.single_apply]
    have hs := congr_fun (LinearMap.congr_fun hL (Pi.single u 1)) s
    rw [LinearMap.comp_apply, LinearMap.id_apply, hcol, map_sum] at hs
    simpa [M, mul_comm, Pi.single_apply, eq_comm] using hs
  -- Step 3: Transport the left inverse `M` via `Rat.castHom 𝕜` to conclude over `𝕜`.
  let φ : ℚ →+* 𝕜 := Rat.castHom 𝕜
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have hφ_entry : ∀ (i : I) (u : S), φ (HratI i u) = ((H i.val u.val).val : 𝕜) := fun _ _ ↦
    Rat.cast_natCast _
  have hcoord : ∀ i : I, ∑ u : S, c u * φ (HratI i u) = 0 := fun i ↦ by
    have hi := congr_fun hc i.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, map_apply,
      Pi.zero_apply] at hi
    simpa only [hφ_entry i] using hi
  calc c j
      = ∑ u : S, c u * (if j = u then (1 : 𝕜) else 0) := by simp
    _ = ∑ u : S, c u * φ (if j = u then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
    _ = ∑ u : S, c u * φ (∑ i : I, M j i * HratI i u) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hM j u]
    _ = ∑ i : I, φ (M j i) * ∑ u : S, c u * φ (HratI i u) := by
        simp_rw [map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hcoord i, mul_zero]

end BinaryLift

/-! ### Section 4: Concrete Witnesses and Hypothesis Sharpness -/

section Witnesses

/-- Positive spark witness on `2 × 3` rational matrices: `[[1, 0, 1], [0, 1, 1]]` satisfies
`2 < spark`, so `1`-sparse vectors are uniquely determined by their linear measurements. -/
theorem lt_spark_fin_two_three_witness :
    ((2 : ℕ) : ℕ∞) <
      (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
        if i = 0 then (if j = 1 then (0 : ℚ) else 1)
        else (if j = 0 then (0 : ℚ) else 1)).spark := by
  rw [lt_spark_iff_forall_mulVec_ne_zero]
  intro x hx hGx
  by_contra hx0
  have h0 : x 0 + x 2 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hGx 0
  have h1 : x 1 + x 2 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hGx 1
  have hx2 : x 2 ≠ 0 := fun h2 ↦ hx0 <| funext fun j ↦ by
    simp only [Pi.zero_apply]
    fin_cases j <;> dsimp <;> linarith
  have hsupp : Function.support x = Set.univ := by
    ext j
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    fin_cases j <;> dsimp <;> intro h <;> exact hx2 (by linarith)
  rw [hsupp, Set.ncard_univ] at hx
  simp at hx

/-- Negative spark witness on `2 × 3` rational matrices: `[[1, 0, 1], [0, 1, 0]]` has repeated
columns and therefore fails `2 < spark`. -/
theorem not_lt_spark_fin_two_three_witness :
    ¬ (((2 : ℕ) : ℕ∞) <
      (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
        if i = 0 then (if j = 1 then (0 : ℚ) else 1)
        else (if j = 1 then (1 : ℚ) else 0)).spark) := by
  rw [lt_spark_iff_forall_mulVec_ne_zero]
  push Not
  refine ⟨![1, 0, -1], ?_, ?_, ?_⟩
  · have hsub : Function.support (![1, 0, -1] : Fin 3 → ℚ) ⊆ ({0, 2} : Finset (Fin 3)) := by
      intro j hj
      fin_cases j <;> simp at hj ⊢
    exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans (by simp)
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  · intro h
    simpa using congr_fun h 0

/-- Sharpness of the dimension disjunction in `Matrix.le_card_row_of_lt_spark`: when
`Fintype.card n ≤ Fintype.card m` and `Fintype.card n < r`, `(r : ℕ∞) < G.spark` can hold while
`r ≤ Fintype.card m` fails. -/
theorem exists_not_le_card_row_of_lt_spark :
    ∃ G : Matrix (Fin 2) (Fin 2) ℚ, ((3 : ℕ) : ℕ∞) < G.spark ∧ ¬ (3 ≤ Fintype.card (Fin 2)) :=
  ⟨1, by rw [spark_one]; exact ENat.natCast_lt_top 3, by decide⟩

/-- Sharpness of `(2 : 𝕜) ≠ 0` in `Matrix.unique_eq_sparse_mulVec_iff_lt_spark`: over `ZMod 2`,
linear measurements of `[[1, 0]]` uniquely determine `1`-sparse vectors even though
`¬ (((2 * 1 : ℕ) : ℕ∞) < spark)`. -/
theorem exists_unique_eq_sparse_mulVec_not_lt_spark_zmodTwo :
    ∃ G : Matrix (Fin 1) (Fin 2) (ZMod 2),
      (∀ (y : Fin 1 → ZMod 2) (x₁ x₂ : Fin 2 → ZMod 2),
        (Function.support x₁).ncard = 1 → (Function.support x₂).ncard = 1 →
        G *ᵥ x₁ = y → G *ᵥ x₂ = y → x₁ = x₂) ∧
      ¬ (((2 * 1 : ℕ) : ℕ∞) < G.spark) := by
  let G : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hsingle : ∀ x : Fin 2 → ZMod 2,
      (Function.support x).ncard = 1 → ∃ j : Fin 2, x = Pi.single j 1 := fun x hx ↦ by
    obtain ⟨j, hj⟩ := Set.ncard_eq_one.mp hx
    refine ⟨j, funext fun i ↦ ?_⟩
    have hmem : x i ≠ 0 ↔ i = j := by simpa [Function.mem_support] using Set.ext_iff.mp hj i
    by_cases hij : i = j
    · subst hij
      have hxi : x i ≠ 0 := hmem.mpr rfl
      have h1 : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
      rw [h1 (x i) hxi, Pi.single_eq_same]
    · rw [not_imp_comm.mp hmem.mp hij, Pi.single_eq_of_ne hij]
  refine ⟨G, fun y x₁ x₂ hx₁ hx₂ hy₁ hy₂ ↦ ?_, ?_⟩
  · obtain ⟨j₁, rfl⟩ := hsingle x₁ hx₁
    obtain ⟨j₂, rfl⟩ := hsingle x₂ hx₂
    have hmul : (G *ᵥ Pi.single j₁ 1) 0 = (G *ᵥ Pi.single j₂ 1) 0 :=
      congr_fun (hy₁.trans hy₂.symm) 0
    fin_cases j₁ <;> fin_cases j₂ <;> simp [G, mulVec_single] at hmul ⊢
  · rw [lt_spark_iff_forall_mulVec_ne_zero]
    push Not
    refine ⟨![0, 1], ?_, ?_, ?_⟩
    · rw [ncard_support_eq_filter_card]; decide
    · ext i; fin_cases i; decide
    · intro h; exact one_ne_zero (congr_fun h 1)

/-- Sharpness of `k ≤ Fintype.card n` in `Matrix.unique_eq_sparse_mulVec_iff_lt_spark`: when
`Fintype.card n < k`, exact `k`-sparse uniqueness holds vacuously for the zero matrix over `ℚ`
while `((2 * k : ℕ) : ℕ∞) < spark` fails. -/
theorem exists_unique_eq_sparse_mulVec_not_lt_spark_of_card_lt :
    ∃ G : Matrix (Fin 1) (Fin 1) ℚ,
      (∀ (y : Fin 1 → ℚ) (x₁ x₂ : Fin 1 → ℚ),
        (Function.support x₁).ncard = 2 → (Function.support x₂).ncard = 2 →
        G *ᵥ x₁ = y → G *ᵥ x₂ = y → x₁ = x₂) ∧
      ¬ (((2 * 2 : ℕ) : ℕ∞) < G.spark) := by
  refine ⟨0, fun _ x₁ _ hx₁ _ _ _ ↦ ?_, ?_⟩
  · have hle : (Function.support x₁).ncard ≤ 1 :=
      (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans (by simp)
    omega
  · rw [lt_spark_iff_forall_mulVec_ne_zero]
    push Not
    refine ⟨![1], ?_, by simp, fun h ↦ one_ne_zero (congr_fun h 0)⟩
    exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans (by simp)

/-- Converse failure for `Matrix.lt_spark_zmodTwoLift`: the `3 × 3` binary matrix with zero
diagonal and unit off-diagonal has `spark = 3` over `ZMod 2`, whereas its lift to `ℚ` is
invertible (`det = 2`) and hence has `spark = ⊤`. -/
theorem exists_lt_spark_zmodTwoLift_not_lt_spark :
    ∃ H : Matrix (Fin 3) (Fin 3) (ZMod 2),
      ((3 : ℕ) : ℕ∞) < (H.map fun b ↦ (b.val : ℚ)).spark ∧ ¬ (((3 : ℕ) : ℕ∞) < H.spark) := by
  let H : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine ⟨H, ?_, ?_⟩
  · have htop : (H.map fun b ↦ (b.val : ℚ)).spark = ⊤ := by
      rw [spark_eq_top_iff, injective_iff_map_eq_zero]
      intro x hx
      have hrow : ∀ i : Fin 3, ∑ j : Fin 3, (if i = j then (0 : ℚ) else 1) * x j = 0 := fun i ↦ by
        have h := congr_fun hx i
        dsimp [H, mulVec, dotProduct] at h
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
        split_ifs <;> norm_num [ZMod.val_zero, ZMod.val_one]
      have h0 : x 1 + x 2 = 0 := by simpa [Fin.sum_univ_three] using hrow 0
      have h1 : x 0 + x 2 = 0 := by simpa [Fin.sum_univ_three] using hrow 1
      have h2 : x 0 + x 1 = 0 := by simpa [Fin.sum_univ_three] using hrow 2
      ext j
      simp only [Pi.zero_apply]
      fin_cases j <;> dsimp <;> linarith
    rw [htop]
    exact ENat.natCast_lt_top 3
  · rw [lt_spark_iff_forall_mulVec_ne_zero]
    push Not
    refine ⟨![1, 1, 1], ?_, ?_, fun h ↦ one_ne_zero (congr_fun h 0)⟩
    · exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans (by simp)
    · ext i; fin_cases i <;> decide

end Witnesses

end Matrix
