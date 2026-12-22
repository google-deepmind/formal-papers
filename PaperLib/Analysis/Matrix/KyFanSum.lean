module

public import PaperLib.Analysis.Matrix.Interlacing
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Ky Fan Eigenvalue Sums and Variational Minimum Principle

For Hermitian matrices `A : Matrix n n 𝕜` over `[RCLike 𝕜]`, this module defines the sum of the
`q` smallest eigenvalues `Matrix.IsHermitian.sumSmallestEigenvalues` (alongside the dual sum of
the `q` largest eigenvalues `Matrix.IsHermitian.sumLargestEigenvalues`) and establishes Ky Fan's
variational minimum principle over orthonormal `q`-tuples in `EuclideanSpace 𝕜 n`, together with
superadditivity, scalar shift and scaling laws, Loewner monotonicity, subspace eigenvalue
thresholds, operator-norm Lipschitz stability, and explicit `Fin 2` witnesses.

## Main declarations

- `IsHermitian.eigenvectorInc`, `IsHermitian.sumSmallestEigenvalues`,
  `IsHermitian.sumLargestEigenvalues`: ascending orthonormal eigenbasis and partial sums of the
  `q` smallest and `q` largest eigenvalues of a Hermitian matrix.
- `IsHermitian.sumSmallestEigenvalues_eq_re_trace`, `IsHermitian.sumSmallestEigenvalues_diagonal`,
  `IsHermitian.sumSmallestEigenvalues_conjTranspose_mul_mul_of_unitary`,
  `IsHermitian.sumSmallestEigenvalues_neg`, `IsHermitian.sumLargestEigenvalues_neg`,
  `PosSemidef.sumSmallestEigenvalues_nonneg`, `PosSemidef.sumSmallestEigenvalues_mono`:
  trace, diagonal, unitary-congruence, negation duality, and PSD monotonicity API.
- `IsHermitian.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal`,
  `IsHermitian.exists_orthonormal_sum_re_inner_eq_sumSmallestEigenvalues`,
  `IsHermitian.sumSmallestEigenvalues_eq_sInf_orthonormal`,
  `IsHermitian.sumSmallestEigenvalues_le_sumLargestEigenvalues`: Ky Fan's minimum principle,
  attainment by the first `q` ascending eigenvectors, and comparison with largest eigenvalue sums.
- `IsHermitian.le_sumSmallestEigenvalues_add`, `IsHermitian.sumLargestEigenvalues_add_le`,
  `IsHermitian.sumSmallestEigenvalues_add_smul_real_one`,
  `IsHermitian.sumSmallestEigenvalues_smul_real_of_nonneg`,
  `IsHermitian.sumSmallestEigenvalues_smul_real_of_nonpos`,
  `IsHermitian.sumSmallestEigenvalues_mono_of_sub_posSemidef`,
  `IsHermitian.le_sumSmallestEigenvalues_of_forall_mem_submodule`,
  `PosSemidef.le_sumSmallestEigenvalues_of_forall_mem_submodule`,
  `IsHermitian.abs_sumSmallestEigenvalues_sub_le_norm`,
  `IsHermitian.abs_sumSmallestEigenvalues_sub_le_norm_toEuclideanCLM`: superadditivity, shift,
  scaling, Loewner monotonicity, subspace threshold, and operator-norm Lipschitz bounds.
- `exists_kyFan_minimum_attained_fin_two`, `exists_strict_superadditivity_fin_two`: explicit
  `Fin 2` attainment and strict superadditivity witnesses.

## References

* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Ascending Eigenbasis and Ky Fan Eigenvalue Sums -/

section Definitions

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Orthonormal eigenvector basis of a Hermitian matrix ordered by nondecreasing eigenvalues
`IsHermitian.eigenvaluesInc`. -/
noncomputable def IsHermitian.eigenvectorInc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : EuclideanSpace 𝕜 n :=
  hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev)

theorem IsHermitian.eigenvectorInc_def {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    hA.eigenvectorInc i =
      hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev) :=
  rfl

/-- The ascending eigenvectors of a Hermitian matrix form an orthonormal family. -/
theorem IsHermitian.orthonormal_eigenvectorInc {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Orthonormal 𝕜 hA.eigenvectorInc :=
  hA.eigenvectorBasis.orthonormal.comp _
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).injective.comp Fin.rev_injective)

/-- Each ascending eigenvector `hA.eigenvectorInc i` is an eigenvector of `A.toEuclideanLin` with
eigenvalue `hA.eigenvaluesInc i`. -/
@[simp]
theorem IsHermitian.toEuclideanLin_eigenvectorInc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    A.toEuclideanLin (hA.eigenvectorInc i) = (hA.eigenvaluesInc i : 𝕜) • hA.eigenvectorInc i := by
  rw [eigenvectorInc_def, hA.toEuclideanLin_eigenvectorBasis,
    hA.eigenvalues_apply_equivOfCardEq, eigenvaluesInc_def]

/-- Sum of the `q` smallest eigenvalues (counted with multiplicity) of a Hermitian matrix `A`,
defined as `∑ i with i.val < q, hA.eigenvaluesInc i`. -/
noncomputable def IsHermitian.sumSmallestEigenvalues {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (q : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ i.val < q), hA.eigenvaluesInc i

/-- Sum of the `q` largest eigenvalues (counted with multiplicity) of a Hermitian matrix `A`,
defined as `∑ i with i.val < q, hA.eigenvalues₀ i`. -/
noncomputable def IsHermitian.sumLargestEigenvalues {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (q : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ i.val < q), hA.eigenvalues₀ i

theorem IsHermitian.sumSmallestEigenvalues_def {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (q : ℕ) :
    hA.sumSmallestEigenvalues q =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ i.val < q), hA.eigenvaluesInc i :=
  rfl

theorem IsHermitian.sumLargestEigenvalues_def {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (q : ℕ) :
    hA.sumLargestEigenvalues q =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ i.val < q), hA.eigenvalues₀ i :=
  rfl

/-- `IsHermitian.sumSmallestEigenvalues` depends only on the matrix, not on the Hermiticity
proof. -/
theorem IsHermitian.sumSmallestEigenvalues_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (q : ℕ) :
    hA.sumSmallestEigenvalues q = hB.sumSmallestEigenvalues q := by
  subst h; rfl

/-- `IsHermitian.sumLargestEigenvalues` depends only on the matrix, not on the Hermiticity proof. -/
theorem IsHermitian.sumLargestEigenvalues_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (q : ℕ) :
    hA.sumLargestEigenvalues q = hB.sumLargestEigenvalues q := by
  subst h; rfl

private lemma sum_filter_lt_eq_sum_fin {N q : ℕ} (hq : q ≤ N) (f : Fin N → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < q), f i) =
      ∑ r : Fin q, f (Fin.castLE hq r) := by
  refine (Finset.sum_bij (fun (r : Fin q) (_ : r ∈ Finset.univ) ↦ Fin.castLE hq r)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hq h)
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- For `q ≤ Fintype.card n`, `hA.sumSmallestEigenvalues q` is the sum over `r : Fin q` of the
first `q` ascending eigenvalues. -/
theorem IsHermitian.sumSmallestEigenvalues_eq_sum_fin {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {q : ℕ} (hq : q ≤ Fintype.card n) :
    hA.sumSmallestEigenvalues q = ∑ r : Fin q, hA.eigenvaluesInc (Fin.castLE hq r) :=
  sum_filter_lt_eq_sum_fin hq hA.eigenvaluesInc

/-- For `q ≤ Fintype.card n`, `hA.sumLargestEigenvalues q` is the sum over `r : Fin q` of the
first `q` descending eigenvalues. -/
theorem IsHermitian.sumLargestEigenvalues_eq_sum_fin {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {q : ℕ} (hq : q ≤ Fintype.card n) :
    hA.sumLargestEigenvalues q = ∑ r : Fin q, hA.eigenvalues₀ (Fin.castLE hq r) :=
  sum_filter_lt_eq_sum_fin hq hA.eigenvalues₀

@[simp]
theorem IsHermitian.sumSmallestEigenvalues_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.sumSmallestEigenvalues 0 = 0 := by
  simp [sumSmallestEigenvalues_def]

@[simp]
theorem IsHermitian.sumLargestEigenvalues_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.sumLargestEigenvalues 0 = 0 := by
  simp [sumLargestEigenvalues_def]

@[simp]
theorem IsHermitian.sumSmallestEigenvalues_zero_matrix (q : ℕ) :
    (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian).sumSmallestEigenvalues q = 0 := by
  let hZ := (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian)
  have h0 : ∀ i : Fin (Fintype.card n), hZ.eigenvalues₀ i = 0 := fun i ↦ by
    rw [← hZ.eigenvalues_apply_equivOfCardEq]
    exact congrFun (hZ.eigenvalues_eq_zero_iff.mpr rfl) _
  simp [sumSmallestEigenvalues_def, eigenvaluesInc_def, h0]

@[simp]
theorem IsHermitian.sumLargestEigenvalues_zero_matrix (q : ℕ) :
    (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian).sumLargestEigenvalues q = 0 := by
  let hZ := (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian)
  have h0 : ∀ i : Fin (Fintype.card n), hZ.eigenvalues₀ i = 0 := fun i ↦ by
    rw [← hZ.eigenvalues_apply_equivOfCardEq]
    exact congrFun (hZ.eigenvalues_eq_zero_iff.mpr rfl) _
  simp [sumLargestEigenvalues_def, h0]

@[simp]
theorem IsHermitian.sumSmallestEigenvalues_min_card {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (q : ℕ) :
    hA.sumSmallestEigenvalues (min q (Fintype.card n)) = hA.sumSmallestEigenvalues q := by
  simp only [sumSmallestEigenvalues_def, lt_min_iff]
  congr 1; ext i; simp

@[simp]
theorem IsHermitian.sumLargestEigenvalues_min_card {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (q : ℕ) :
    hA.sumLargestEigenvalues (min q (Fintype.card n)) = hA.sumLargestEigenvalues q := by
  simp only [sumLargestEigenvalues_def, lt_min_iff]
  congr 1; ext i; simp

/-- When `Fintype.card n ≤ q`, summing all smallest eigenvalues recovers the real part of the
trace of `A`. -/
theorem IsHermitian.sumSmallestEigenvalues_eq_re_trace {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {q : ℕ} (hq : Fintype.card n ≤ q) :
    hA.sumSmallestEigenvalues q = RCLike.re A.trace := by
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ i.val < q) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ lt_of_lt_of_le i.isLt hq
  rw [sumSmallestEigenvalues_def, hfilt]
  have hrev : ∑ i : Fin (Fintype.card n), hA.eigenvaluesInc i =
      ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i := by
    simp_rw [eigenvaluesInc_def]
    exact Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun _ ↦ rfl
  rw [hrev, hA.trace_eq_sum_eigenvalues, map_sum]
  simp only [RCLike.ofReal_re]
  exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
    hA.eigenvalues₀ hA.eigenvalues fun i ↦ (hA.eigenvalues_apply_equivOfCardEq i).symm)

@[simp]
theorem IsHermitian.sumSmallestEigenvalues_card {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.sumSmallestEigenvalues (Fintype.card n) = RCLike.re A.trace :=
  hA.sumSmallestEigenvalues_eq_re_trace le_rfl

/-- For a real diagonal matrix indexed by `Fin k` with monotone diagonal entries `d`, the sum of
the `q` smallest eigenvalues equals the sum of the first `q` diagonal entries. -/
theorem IsHermitian.sumSmallestEigenvalues_diagonal {k : ℕ} {d : Fin k → ℝ} (hd : Monotone d)
    (hD : (diagonal fun i : Fin k ↦ (d i : 𝕜)).IsHermitian) (q : ℕ) :
    hD.sumSmallestEigenvalues q =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < q), d i := by
  rw [sumSmallestEigenvalues_def]
  refine Finset.sum_bij (fun (i : Fin (Fintype.card (Fin k))) _ ↦ Fin.cast (Fintype.card_fin k) i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
    (fun j hj ↦ ⟨Fin.cast (Fintype.card_fin k).symm j, by simpa using hj, Fin.ext rfl⟩)
    (fun i _ ↦ hD.eigenvaluesInc_diagonal hd i)

/-- For `q ≤ k`, the sum of the `q` smallest eigenvalues of a monotone real diagonal matrix
indexed by `Fin k` equals `∑ r : Fin q, d (Fin.castLE hq r)`. -/
theorem IsHermitian.sumSmallestEigenvalues_diagonal_fin {k q : ℕ} (hq : q ≤ k)
    {d : Fin k → ℝ} (hd : Monotone d)
    (hD : (diagonal fun i : Fin k ↦ (d i : 𝕜)).IsHermitian) :
    hD.sumSmallestEigenvalues q = ∑ r : Fin q, d (Fin.castLE hq r) := by
  rw [hD.sumSmallestEigenvalues_diagonal hd, sum_filter_lt_eq_sum_fin hq d]

/-- Unitary congruence `Uᴴ * A * U` preserves the sum of the `q` smallest eigenvalues. -/
@[simp]
theorem IsHermitian.sumSmallestEigenvalues_conjTranspose_mul_mul_of_unitary {A U : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1) (q : ℕ) :
    (isHermitian_conjTranspose_mul_mul U hA).sumSmallestEigenvalues q =
      hA.sumSmallestEigenvalues q := by
  simp only [sumSmallestEigenvalues_def, hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU]

/-- Negating a Hermitian matrix negates `sumSmallestEigenvalues` into `sumLargestEigenvalues`. -/
@[simp]
theorem IsHermitian.sumSmallestEigenvalues_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) (q : ℕ) :
    hA.neg.sumSmallestEigenvalues q = -hA.sumLargestEigenvalues q := by
  simp only [sumSmallestEigenvalues_def, sumLargestEigenvalues_def]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.eigenvaluesInc_neg, hA.eigenvaluesInc_rev_eq_eigenvalues₀]

/-- Negating a Hermitian matrix negates `sumLargestEigenvalues` into `sumSmallestEigenvalues`. -/
@[simp]
theorem IsHermitian.sumLargestEigenvalues_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) (q : ℕ) :
    hA.neg.sumLargestEigenvalues q = -hA.sumSmallestEigenvalues q := by
  have h := hA.neg.sumSmallestEigenvalues_neg q
  have hcongr : hA.neg.neg.sumSmallestEigenvalues q = hA.sumSmallestEigenvalues q :=
    IsHermitian.sumSmallestEigenvalues_congr (neg_neg A) hA.neg.neg hA q
  linarith

/-- For a positive-semidefinite matrix, every partial sum of smallest eigenvalues is nonnegative. -/
theorem PosSemidef.sumSmallestEigenvalues_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef) (q : ℕ) :
    0 ≤ hA.isHermitian.sumSmallestEigenvalues q :=
  Finset.sum_nonneg fun i _ ↦ hA.eigenvaluesInc_nonneg i

/-- For a positive-semidefinite matrix, `q ↦ hA.isHermitian.sumSmallestEigenvalues q` is
monotone. -/
theorem PosSemidef.sumSmallestEigenvalues_mono {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    Monotone hA.isHermitian.sumSmallestEigenvalues := fun _ _ hq ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hq⟩)
    fun i _ _ ↦ hA.eigenvaluesInc_nonneg i

end Definitions

/-! ### 2. Ky Fan's Minimum Principle -/

section KyFanMinimumPrinciple

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma re_inner_apply_eigenvectorInc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    RCLike.re ⟪hA.eigenvectorInc i, A.toEuclideanLin (hA.eigenvectorInc i)⟫_𝕜 =
      hA.eigenvaluesInc i := by
  rw [hA.toEuclideanLin_eigenvectorInc, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hA.orthonormal_eigenvectorInc.1 i]
  simp

/-- **Ky Fan's minimum principle (lower bound)**: for any Hermitian matrix `A` and any
orthonormal `q`-tuple `v` in `EuclideanSpace 𝕜 n`, the sum of Rayleigh pairings
`∑ r, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜` is at least `hA.sumSmallestEigenvalues q`. -/
theorem IsHermitian.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {q : ℕ} {v : Fin q → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v) :
    hA.sumSmallestEigenvalues q ≤ ∑ r : Fin q, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜 := by
  have hup := LinearMap.IsSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues
    (isSymmetric_toEuclideanLin_iff.mpr hA.neg) finrank_euclideanSpace hv
  have hlhs : ∑ r : Fin q, RCLike.re ⟪(-A).toEuclideanLin (v r), v r⟫_𝕜 =
      -∑ r : Fin q, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_neg toEuclideanLin, LinearMap.neg_apply, inner_neg_left, map_neg, neg_inj,
      ← inner_conj_symm, RCLike.conj_re]
  have hrhs :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ j.val < Fintype.card (Fin q)),
        (isSymmetric_toEuclideanLin_iff.mpr hA.neg).eigenvalues finrank_euclideanSpace j =
      -hA.sumSmallestEigenvalues q := by
    rw [Fintype.card_fin, sumSmallestEigenvalues_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change hA.neg.eigenvalues₀ j = -hA.eigenvaluesInc j
    have h1 := hA.neg.eigenvaluesInc_def j.rev
    rw [Fin.rev_rev, hA.eigenvaluesInc_neg, Fin.rev_rev] at h1
    exact h1.symm
  rw [hlhs, hrhs] at hup
  linarith

/-- The sum of the `q` smallest eigenvalues never exceeds the sum of the `q` largest eigenvalues. -/
theorem IsHermitian.sumSmallestEigenvalues_le_sumLargestEigenvalues {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (q : ℕ) :
    hA.sumSmallestEigenvalues q ≤ hA.sumLargestEigenvalues q := by
  rw [← hA.sumSmallestEigenvalues_min_card q, ← hA.sumLargestEigenvalues_min_card q]
  set m := min q (Fintype.card n)
  let v : Fin m → EuclideanSpace 𝕜 n :=
    fun r ↦ hA.eigenvectorInc (Fin.castLE (Nat.min_le_right _ _) r).rev
  have hv : Orthonormal 𝕜 v := hA.orthonormal_eigenvectorInc.comp _
    (Fin.rev_injective.comp (Fin.castLE_injective _))
  have hsum : ∑ r : Fin m, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜 =
      hA.sumLargestEigenvalues m := by
    rw [hA.sumLargestEigenvalues_eq_sum_fin (Nat.min_le_right _ _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [v, re_inner_apply_eigenvectorInc, eigenvaluesInc_rev_eq_eigenvalues₀]
  exact (hA.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv).trans_eq hsum

/-- **Ky Fan's minimum principle (attainment)**: when `q ≤ Fintype.card n`, the first `q`
ascending eigenvectors form an orthonormal `q`-tuple attaining `hA.sumSmallestEigenvalues q`. -/
theorem IsHermitian.exists_orthonormal_sum_re_inner_eq_sumSmallestEigenvalues {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {q : ℕ} (hq : q ≤ Fintype.card n) :
    ∃ v : Fin q → EuclideanSpace 𝕜 n, Orthonormal 𝕜 v ∧
      ∑ r : Fin q, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜 = hA.sumSmallestEigenvalues q := by
  refine ⟨fun r ↦ hA.eigenvectorInc (Fin.castLE hq r),
    hA.orthonormal_eigenvectorInc.comp _ (Fin.castLE_injective hq), ?_⟩
  simp_rw [re_inner_apply_eigenvectorInc, hA.sumSmallestEigenvalues_eq_sum_fin hq]

/-- **Ky Fan's minimum principle**: for a Hermitian matrix `A : Matrix n n 𝕜` and
`q ≤ Fintype.card n`, `hA.sumSmallestEigenvalues q` equals the infimum of
`∑ r : Fin q, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜` over all orthonormal `q`-tuples
`v : Fin q → EuclideanSpace 𝕜 n`. -/
theorem IsHermitian.sumSmallestEigenvalues_eq_sInf_orthonormal {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {q : ℕ} (hq : q ≤ Fintype.card n) :
    hA.sumSmallestEigenvalues q =
      sInf {s : ℝ | ∃ v : Fin q → EuclideanSpace 𝕜 n,
        Orthonormal 𝕜 v ∧ ∑ r : Fin q, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜 = s} := by
  obtain ⟨v₀, hv₀, hv₀_sum⟩ := hA.exists_orthonormal_sum_re_inner_eq_sumSmallestEigenvalues hq
  have hbdd : BddBelow {s : ℝ | ∃ v : Fin q → EuclideanSpace 𝕜 n,
      Orthonormal 𝕜 v ∧ ∑ r : Fin q, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜 = s} :=
    ⟨hA.sumSmallestEigenvalues q,
      fun _ ⟨v, hv, hr⟩ ↦ hr ▸ hA.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv⟩
  exact le_antisymm
    (le_csInf ⟨_, v₀, hv₀, hv₀_sum⟩
      fun _ ⟨v, hv, hr⟩ ↦ hr ▸ hA.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv)
    (csInf_le hbdd ⟨v₀, hv₀, hv₀_sum⟩)

end KyFanMinimumPrinciple

/-! ### 3. Superadditivity, Shift/Scaling, Loewner Monotonicity, Subspace Threshold, Lipschitz -/

section Corollaries

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Superadditivity of smallest eigenvalue sums**: for Hermitian matrices `A` and `B`,
`hA.sumSmallestEigenvalues q + hB.sumSmallestEigenvalues q ≤
(hA.add hB).sumSmallestEigenvalues q`. -/
theorem IsHermitian.le_sumSmallestEigenvalues_add {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (q : ℕ) :
    hA.sumSmallestEigenvalues q + hB.sumSmallestEigenvalues q ≤
      (hA.add hB).sumSmallestEigenvalues q := by
  rw [← hA.sumSmallestEigenvalues_min_card q, ← hB.sumSmallestEigenvalues_min_card q,
    ← (hA.add hB).sumSmallestEigenvalues_min_card q]
  set m := min q (Fintype.card n)
  obtain ⟨v, hv, hv_sum⟩ :=
    (hA.add hB).exists_orthonormal_sum_re_inner_eq_sumSmallestEigenvalues (Nat.min_le_right _ _)
  have hlin : ∑ r : Fin m, RCLike.re ⟪v r, (A + B).toEuclideanLin (v r)⟫_𝕜 =
      (∑ r : Fin m, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜) +
        ∑ r : Fin m, RCLike.re ⟪v r, B.toEuclideanLin (v r)⟫_𝕜 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_add, LinearMap.add_apply, inner_add_right, map_add]
  have hleA := hA.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv
  have hleB := hB.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv
  linarith

/-- **Subadditivity of largest eigenvalue sums**: for Hermitian matrices `A` and `B`,
`(hA.add hB).sumLargestEigenvalues q ≤ hA.sumLargestEigenvalues q + hB.sumLargestEigenvalues q`. -/
theorem IsHermitian.sumLargestEigenvalues_add_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (q : ℕ) :
    (hA.add hB).sumLargestEigenvalues q ≤
      hA.sumLargestEigenvalues q + hB.sumLargestEigenvalues q := by
  have h := hA.neg.le_sumSmallestEigenvalues_add hB.neg q
  have hcongr : (hA.neg.add hB.neg).sumSmallestEigenvalues q =
      (hA.add hB).neg.sumSmallestEigenvalues q :=
    IsHermitian.sumSmallestEigenvalues_congr (neg_add A B).symm
      (hA.neg.add hB.neg) (hA.add hB).neg q
  rw [hA.sumSmallestEigenvalues_neg, hB.sumSmallestEigenvalues_neg, hcongr,
    (hA.add hB).sumSmallestEigenvalues_neg] at h
  linarith

/-- Shifting a Hermitian matrix by `c • 1` adds `q * c` to `sumSmallestEigenvalues q` whenever
`q ≤ Fintype.card n`. -/
theorem IsHermitian.sumSmallestEigenvalues_add_smul_real_one {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (c : ℝ) {q : ℕ} (hq : q ≤ Fintype.card n) :
    (hA.add (isHermitian_one.smul (star_trivial c))).sumSmallestEigenvalues q =
      hA.sumSmallestEigenvalues q + (q : ℝ) * c := by
  let hAc := hA.add (isHermitian_one.smul (star_trivial c))
  have hshift (v : Fin q → EuclideanSpace 𝕜 n) (hv : Orthonormal 𝕜 v) :
      ∑ r : Fin q, RCLike.re ⟪v r, (A + c • (1 : Matrix n n 𝕜)).toEuclideanLin (v r)⟫_𝕜 =
        (∑ r : Fin q, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜) + (q : ℝ) * c := by
    have hterm (r : Fin q) :
        RCLike.re ⟪v r, (A + c • (1 : Matrix n n 𝕜)).toEuclideanLin (v r)⟫_𝕜 =
          RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜 + c := by
      have hone : ((c • (1 : Matrix n n 𝕜)).toEuclideanLin) (v r) = (c : 𝕜) • v r := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, toEuclideanLin, toLpLin_one,
          LinearMap.smul_apply, LinearMap.id_apply]
      rw [map_add, LinearMap.add_apply, hone, inner_add_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hv.1 r, map_add]
      simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  obtain ⟨v₁, hv₁, hv₁_sum⟩ := hA.exists_orthonormal_sum_re_inner_eq_sumSmallestEigenvalues hq
  obtain ⟨v₂, hv₂, hv₂_sum⟩ := hAc.exists_orthonormal_sum_re_inner_eq_sumSmallestEigenvalues hq
  have hle1 : hAc.sumSmallestEigenvalues q ≤ hA.sumSmallestEigenvalues q + (q : ℝ) * c := by
    calc hAc.sumSmallestEigenvalues q
        ≤ ∑ r : Fin q, RCLike.re ⟪v₁ r, (A + c • (1 : Matrix n n 𝕜)).toEuclideanLin (v₁ r)⟫_𝕜 :=
          hAc.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv₁
      _ = hA.sumSmallestEigenvalues q + (q : ℝ) * c := by rw [hshift v₁ hv₁, hv₁_sum]
  have hle2 : hA.sumSmallestEigenvalues q + (q : ℝ) * c ≤ hAc.sumSmallestEigenvalues q := by
    have h := hA.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv₂
    have hs := hshift v₂ hv₂
    rw [hv₂_sum] at hs
    linarith
  exact le_antisymm hle1 hle2

/-- Scaling a Hermitian matrix by `c ≥ 0` scales `sumSmallestEigenvalues q` by `c`. -/
theorem IsHermitian.sumSmallestEigenvalues_smul_real_of_nonneg {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (q : ℕ) :
    (hA.smul (star_trivial c)).sumSmallestEigenvalues q = c * hA.sumSmallestEigenvalues q := by
  rw [← (hA.smul (star_trivial c)).sumSmallestEigenvalues_min_card q,
    ← hA.sumSmallestEigenvalues_min_card q]
  set m := min q (Fintype.card n)
  have hscale (v : Fin m → EuclideanSpace 𝕜 n) :
      ∑ r : Fin m, RCLike.re ⟪v r, (c • A).toEuclideanLin (v r)⟫_𝕜 =
        c * ∑ r : Fin m, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, LinearMap.smul_apply, inner_smul_right,
      RCLike.re_ofReal_mul]
  obtain ⟨v₁, hv₁, hv₁_sum⟩ :=
    hA.exists_orthonormal_sum_re_inner_eq_sumSmallestEigenvalues (Nat.min_le_right _ _)
  obtain ⟨v₂, hv₂, hv₂_sum⟩ :=
    (hA.smul (star_trivial c)).exists_orthonormal_sum_re_inner_eq_sumSmallestEigenvalues
      (Nat.min_le_right _ _)
  have hle1 : (hA.smul (star_trivial c)).sumSmallestEigenvalues m ≤
      c * hA.sumSmallestEigenvalues m := by
    calc _ ≤ ∑ r : Fin m, RCLike.re ⟪v₁ r, (c • A).toEuclideanLin (v₁ r)⟫_𝕜 :=
          (hA.smul (star_trivial c)).sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv₁
      _ = c * hA.sumSmallestEigenvalues m := by rw [hscale v₁, hv₁_sum]
  have hle2 : c * hA.sumSmallestEigenvalues m ≤
      (hA.smul (star_trivial c)).sumSmallestEigenvalues m := by
    calc c * hA.sumSmallestEigenvalues m
        ≤ c * ∑ r : Fin m, RCLike.re ⟪v₂ r, A.toEuclideanLin (v₂ r)⟫_𝕜 :=
          mul_le_mul_of_nonneg_left
            (hA.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv₂) hc
      _ = (hA.smul (star_trivial c)).sumSmallestEigenvalues m := by rw [← hscale v₂, hv₂_sum]
  exact le_antisymm hle1 hle2

/-- Scaling a Hermitian matrix by `c ≤ 0` turns `sumSmallestEigenvalues q` into
`c * hA.sumLargestEigenvalues q`. -/
theorem IsHermitian.sumSmallestEigenvalues_smul_real_of_nonpos {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {c : ℝ} (hc : c ≤ 0) (q : ℕ) :
    (hA.smul (star_trivial c)).sumSmallestEigenvalues q = c * hA.sumLargestEigenvalues q := by
  have heq : c • A = (-c) • (-A) := by rw [smul_neg, neg_smul, neg_neg]
  have hcongr : (hA.smul (star_trivial c)).sumSmallestEigenvalues q =
      (hA.neg.smul (star_trivial (-c))).sumSmallestEigenvalues q :=
    IsHermitian.sumSmallestEigenvalues_congr heq (hA.smul (star_trivial c))
      (hA.neg.smul (star_trivial (-c))) q
  rw [hcongr, hA.neg.sumSmallestEigenvalues_smul_real_of_nonneg (neg_nonneg.mpr hc),
    hA.sumSmallestEigenvalues_neg]
  ring

/-- A positive-semidefinite matrix has nonnegative quadratic form
`RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜` on `EuclideanSpace 𝕜 n`. -/
theorem PosSemidef.re_inner_toEuclideanLin_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (x : EuclideanSpace 𝕜 n) :
    0 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  have hinner : ⟪x, A.toEuclideanLin x⟫_𝕜 = star x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply', RCLike.star_def, dotProduct,
      Pi.star_apply]
  rw [hinner]
  exact (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x.ofLp)).1

/-- **Loewner monotonicity**: if `B - A` is positive semidefinite, then
`hA.sumSmallestEigenvalues q ≤ hB.sumSmallestEigenvalues q`. -/
theorem IsHermitian.sumSmallestEigenvalues_mono_of_sub_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef) (q : ℕ) :
    hA.sumSmallestEigenvalues q ≤ hB.sumSmallestEigenvalues q := by
  have hsum := hA.le_sumSmallestEigenvalues_add hBA.isHermitian q
  have hnonneg := hBA.sumSmallestEigenvalues_nonneg q
  have hcongr : (hA.add hBA.isHermitian).sumSmallestEigenvalues q = hB.sumSmallestEigenvalues q :=
    IsHermitian.sumSmallestEigenvalues_congr (add_sub_cancel A B) (hA.add hBA.isHermitian) hB q
  linarith

/-- **Subspace eigenvalue threshold**: if a Hermitian matrix `A` has nonnegative quadratic form
and dominates `c * ‖w‖ ^ 2` on a subspace `W` of dimension `Fintype.card n + 1 ≤ finrank 𝕜 W + q`
(`1 ≤ q ≤ Fintype.card n`), then `c ≤ hA.sumSmallestEigenvalues q`. -/
theorem IsHermitian.le_sumSmallestEigenvalues_of_forall_mem_submodule {A : Matrix n n 𝕜}
    (hA : A.IsHermitian)
    (hnonneg : ∀ x : EuclideanSpace 𝕜 n, 0 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜)
    {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ Fintype.card n)
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (hdim : Fintype.card n + 1 ≤ Module.finrank 𝕜 W + q)
    {c : ℝ} (hW : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜) :
    c ≤ hA.sumSmallestEigenvalues q := by
  let v : Fin q → EuclideanSpace 𝕜 n := fun r ↦ hA.eigenvectorInc (Fin.castLE hq r)
  have hv : Orthonormal 𝕜 v := hA.orthonormal_eigenvectorInc.comp _ (Fin.castLE_injective hq)
  let Eq : Submodule 𝕜 (EuclideanSpace 𝕜 n) := Submodule.span 𝕜 (Set.range v)
  have hEq_dim : Module.finrank 𝕜 Eq = q := by
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
  have hinf : W ⊓ Eq ≠ ⊥ :=
    Submodule.inf_ne_bot_of_finrank_lt (by rw [finrank_euclideanSpace, hEq_dim]; omega)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzW, hzEq⟩ := Submodule.mem_inf.mp hz
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  let u : EuclideanSpace 𝕜 n := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hzn]
  have huW : u ∈ W := W.smul_mem _ hzW
  have huEq : u ∈ Eq := Eq.smul_mem _ hzEq
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp huEq
  have ha_sq : ∑ r : Fin q, ‖a r‖ ^ 2 = 1 := by
    have h := hv.inner_sum a a Finset.univ
    rw [ha, inner_self_eq_norm_sq_to_K, hu1] at h
    have hre := congrArg (RCLike.re (K := 𝕜)) h
    simp only [map_sum, RCLike.conj_mul] at hre
    simpa using hre.symm
  have hu_quad : RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 =
      ∑ r : Fin q, hA.eigenvaluesInc (Fin.castLE hq r) * ‖a r‖ ^ 2 := by
    rw [← ha, map_sum]
    simp_rw [map_smul, v, hA.toEuclideanLin_eigenvectorInc, smul_smul]
    rw [hv.inner_sum]
    simp only [map_sum, ← mul_assoc, RCLike.conj_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_comm, RCLike.re_ofReal_mul]
    simp
  let rLast : Fin q := ⟨q - 1, Nat.sub_lt hq1 Nat.one_pos⟩
  have hu_upper : RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ≤
      hA.eigenvaluesInc (Fin.castLE hq rLast) := by
    rw [hu_quad]
    calc ∑ r : Fin q, hA.eigenvaluesInc (Fin.castLE hq r) * ‖a r‖ ^ 2
        ≤ ∑ r : Fin q, hA.eigenvaluesInc (Fin.castLE hq rLast) * ‖a r‖ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
            (hA.eigenvaluesInc_mono
              (by rw [Fin.le_def, Fin.val_castLE, Fin.val_castLE]; dsimp [rLast];
                  have := r.isLt; omega))
            (sq_nonneg _)
      _ = hA.eigenvaluesInc (Fin.castLE hq rLast) := by
          rw [← Finset.mul_sum, ha_sq, mul_one]
  have heig_nonneg : ∀ r : Fin q, 0 ≤ hA.eigenvaluesInc (Fin.castLE hq r) := fun r ↦ by
    rw [← re_inner_apply_eigenvectorInc]
    exact hnonneg _
  have hlast_le : hA.eigenvaluesInc (Fin.castLE hq rLast) ≤ hA.sumSmallestEigenvalues q := by
    rw [hA.sumSmallestEigenvalues_eq_sum_fin hq]
    exact Finset.single_le_sum (fun r _ ↦ heig_nonneg r) (Finset.mem_univ rLast)
  have hlower : c ≤ RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 := by
    simpa only [hu1, one_pow, mul_one] using hW u huW
  exact hlower.trans (hu_upper.trans hlast_le)

/-- **Subspace eigenvalue threshold (PSD form)**: if `A` is positive semidefinite and dominates
`c * ‖w‖ ^ 2` on a subspace `W` with `Fintype.card n + 1 ≤ finrank 𝕜 W + q`
(`1 ≤ q ≤ Fintype.card n`), then `c ≤ hA.isHermitian.sumSmallestEigenvalues q`. -/
theorem PosSemidef.le_sumSmallestEigenvalues_of_forall_mem_submodule {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ Fintype.card n)
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (hdim : Fintype.card n + 1 ≤ Module.finrank 𝕜 W + q)
    {c : ℝ} (hW : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜) :
    c ≤ hA.isHermitian.sumSmallestEigenvalues q :=
  hA.isHermitian.le_sumSmallestEigenvalues_of_forall_mem_submodule
    hA.re_inner_toEuclideanLin_nonneg hq1 hq hdim hW

private lemma sumSmallestEigenvalues_sub_le_norm_aux {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (q : ℕ) :
    hB.sumSmallestEigenvalues q - hA.sumSmallestEigenvalues q ≤
      (min q (Fintype.card n) : ℝ) * ‖B - A‖ := by
  rw [← hA.sumSmallestEigenvalues_min_card q, ← hB.sumSmallestEigenvalues_min_card q]
  set m := min q (Fintype.card n)
  obtain ⟨v, hv, hv_sum⟩ :=
    hA.exists_orthonormal_sum_re_inner_eq_sumSmallestEigenvalues (Nat.min_le_right _ _)
  have hB_le := hB.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv
  have hdiff :
      (∑ r : Fin m, RCLike.re ⟪v r, B.toEuclideanLin (v r)⟫_𝕜) -
        ∑ r : Fin m, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_𝕜 =
      ∑ r : Fin m, RCLike.re ⟪v r, (B - A).toEuclideanLin (v r)⟫_𝕜 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub]
  calc hB.sumSmallestEigenvalues m - hA.sumSmallestEigenvalues m
      ≤ ∑ r : Fin m, RCLike.re ⟪v r, (B - A).toEuclideanLin (v r)⟫_𝕜 := by linarith
    _ ≤ ∑ _r : Fin m, ‖B - A‖ := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        calc RCLike.re ⟪v r, (B - A).toEuclideanLin (v r)⟫_𝕜
            ≤ ‖⟪v r, (B - A).toEuclideanLin (v r)⟫_𝕜‖ := RCLike.re_le_norm _
          _ ≤ ‖v r‖ * ‖(B - A).toEuclideanLin (v r)‖ := norm_inner_le_norm _ _
          _ = ‖toEuclideanCLM (𝕜 := 𝕜) (B - A) (v r)‖ := by
              rw [hv.1 r, one_mul, toEuclideanCLM_apply]
          _ ≤ ‖toEuclideanCLM (𝕜 := 𝕜) (B - A)‖ * ‖v r‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖B - A‖ := by rw [hv.1 r, mul_one, Matrix.l2_opNorm_toEuclideanCLM]
    _ = ((m : ℕ) : ℝ) * ‖B - A‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (min q (Fintype.card n) : ℝ) * ‖B - A‖ := by rw [Nat.cast_min]

/-- **Operator-norm Lipschitz bound**: `|hB.sumSmallestEigenvalues q - hA.sumSmallestEigenvalues q|`
is at most `(min q (Fintype.card n) : ℝ) * ‖B - A‖` in the Euclidean `ℓ²` operator norm. -/
theorem IsHermitian.abs_sumSmallestEigenvalues_sub_le_norm {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (q : ℕ) :
    |hB.sumSmallestEigenvalues q - hA.sumSmallestEigenvalues q| ≤
      (min q (Fintype.card n) : ℝ) * ‖B - A‖ := by
  refine abs_sub_le_iff.mpr ⟨sumSmallestEigenvalues_sub_le_norm_aux hA hB q, ?_⟩
  have h := sumSmallestEigenvalues_sub_le_norm_aux hB hA q
  rwa [← neg_sub B A, norm_neg] at h

/-- **Operator-norm Lipschitz bound (CLM form)**:
`|hB.sumSmallestEigenvalues q - hA.sumSmallestEigenvalues q|` is at most
`(min q (Fintype.card n) : ℝ) * ‖toEuclideanCLM (𝕜 := 𝕜) (B - A)‖`. -/
theorem IsHermitian.abs_sumSmallestEigenvalues_sub_le_norm_toEuclideanCLM {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (q : ℕ) :
    |hB.sumSmallestEigenvalues q - hA.sumSmallestEigenvalues q| ≤
      (min q (Fintype.card n) : ℝ) * ‖toEuclideanCLM (𝕜 := 𝕜) (B - A)‖ := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  exact hA.abs_sumSmallestEigenvalues_sub_le_norm hB q

end Corollaries

/-! ### 4. Explicit `Fin 2` Witnesses -/

section Witnesses

private lemma mono_one_four : Monotone (![1, 4] : Fin 2 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma mono_zero_two : Monotone (![0, 2] : Fin 2 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma mono_two_two : Monotone (![2, 2] : Fin 2 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Explicit `Fin 2` attainment witness for Ky Fan's minimum principle: for `A = diag(1, 4)`,
`hA.sumSmallestEigenvalues 1 = 1` is attained by the first basis vector `e₀`, while the
orthogonal unit vector `e₁` gives Rayleigh value `4 > 1`. -/
theorem exists_kyFan_minimum_attained_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian)
      (v w : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      A ≠ 0 ∧ Orthonormal ℝ v ∧ Orthonormal ℝ w ∧
      hA.sumSmallestEigenvalues 1 = 1 ∧
      (∑ r : Fin 1, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_ℝ) = hA.sumSmallestEigenvalues 1 ∧
      hA.sumSmallestEigenvalues 1 <
        ∑ r : Fin 1, RCLike.re ⟪w r, A.toEuclideanLin (w r)⟫_ℝ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  have hA : A.IsHermitian := isHermitian_diagonal _
  have hA_ne : A ≠ 0 := fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 0
  let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 1
  have hv : Orthonormal ℝ v :=
    e.orthonormal.comp _ fun a b _ ↦ Subsingleton.elim a b
  have hw : Orthonormal ℝ w :=
    e.orthonormal.comp _ fun a b _ ↦ Subsingleton.elim a b
  have hsum1 : hA.sumSmallestEigenvalues 1 = 1 := by
    rw [hA.sumSmallestEigenvalues_diagonal_fin (by decide : 1 ≤ 2) mono_one_four]
    simp
  have hv_val : (∑ r : Fin 1, RCLike.re ⟪v r, A.toEuclideanLin (v r)⟫_ℝ) = 1 := by
    simp [v, e, A, toLpLin_apply, EuclideanSpace.basisFun_apply]
  have hw_val : (∑ r : Fin 1, RCLike.re ⟪w r, A.toEuclideanLin (w r)⟫_ℝ) = 4 := by
    simp [w, e, A, toLpLin_apply, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
  refine ⟨A, hA, v, w, hA_ne, hv, hw, hsum1, hv_val.trans hsum1.symm, ?_⟩
  rw [hsum1, hw_val]
  norm_num

/-- Explicit `Fin 2` strict superadditivity witness: for `A = diag(0, 2)` and `B = diag(2, 0)`,
`hA.sumSmallestEigenvalues 1 + hB.sumSmallestEigenvalues 1 = 0 <
(hA.add hB).sumSmallestEigenvalues 1`. -/
theorem exists_strict_superadditivity_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      hA.sumSmallestEigenvalues 1 = 0 ∧
      hB.sumSmallestEigenvalues 1 = 0 ∧
      (hA.add hB).sumSmallestEigenvalues 1 = 2 ∧
      hA.sumSmallestEigenvalues 1 + hB.sumSmallestEigenvalues 1 <
        (hA.add hB).sumSmallestEigenvalues 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
  have hA : A.IsHermitian := isHermitian_diagonal _
  have hB : B.IsHermitian := isHermitian_diagonal _
  have hA1 : hA.sumSmallestEigenvalues 1 = 0 := by
    rw [hA.sumSmallestEigenvalues_diagonal_fin (by decide : 1 ≤ 2) mono_zero_two]
    simp
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_eq : B = Uᴴ * A * U := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hB1 : hB.sumSmallestEigenvalues 1 = 0 := by
    have hcongr : hB.sumSmallestEigenvalues 1 =
        (isHermitian_conjTranspose_mul_mul U hA).sumSmallestEigenvalues 1 :=
      IsHermitian.sumSmallestEigenvalues_congr hB_eq hB (isHermitian_conjTranspose_mul_mul U hA) 1
    rw [hcongr, hA.sumSmallestEigenvalues_conjTranspose_mul_mul_of_unitary hU 1, hA1]
  have hAB_eq : A + B = diagonal ![2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hAB1 : (hA.add hB).sumSmallestEigenvalues 1 = 2 := by
    have hcongr : (hA.add hB).sumSmallestEigenvalues 1 =
        (isHermitian_diagonal (![2, 2] : Fin 2 → ℝ)).sumSmallestEigenvalues 1 :=
      IsHermitian.sumSmallestEigenvalues_congr hAB_eq (hA.add hB) (isHermitian_diagonal _) 1
    rw [hcongr,
      (isHermitian_diagonal _).sumSmallestEigenvalues_diagonal_fin (by decide : 1 ≤ 2) mono_two_two]
    simp
  refine ⟨A, B, hA, hB, hA1, hB1, hAB1, ?_⟩
  linarith

end Witnesses

end Matrix
