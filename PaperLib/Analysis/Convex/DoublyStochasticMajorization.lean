/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import Mathlib.Analysis.Convex.Birkhoff

import Mathlib.Analysis.Convex.Slope

/-!
# Doubly Stochastic Majorization and Ergodicity-Coefficient Convex Bounds

Building on `Mathlib.Analysis.Convex.Birkhoff` (`doublyStochastic`),
`PaperLib.LinearAlgebra.Matrix.Majorization.Basic`
(`TauCeti.majorizedBy_iff_exists_doublyStochastic`), and `PaperLib.Analysis.Convex.SchurConcave`
(`TauCeti.MajorizedBy`, `TauCeti.IsSymmetricSet`,
`TauCeti.MajorizedBy.mem_of_convex_of_isSymmetricSet`), this module develops the matrix-action
theory of majorization and Dobrushin's ergodicity coefficient on finite state spaces:

1. **Doubly stochastic majorization and Schur transfer (`namespace Matrix`)**: forward `M *ᵥ y` and
   `y ᵥ* T` majorization bounds, the row-vector Birkhoff–Hardy–Littlewood–Pólya equivalence
   `Matrix.majorizedBy_iff_exists_vecMul_doublyStochastic`, and Schur-convex / Schur-concave
   transfer under doubly stochastic matrix actions.
2. **Dobrushin ergodicity coefficient (`namespace Matrix`)**: `Matrix.ergodicityCoeff A` defined as
   $\min_{j, k} \sum_i \min(A_{ji}, A_{ki})$, nonnegativity, upper bound $1$ on row-stochastic
   and doubly stochastic matrices, total-variation representation
   $1 - \frac{1}{2} \max_{j, k} \sum_i |A_{ji} - A_{ki}|$, and transpose invariance for symmetric
   matrices.
3. **Marshall–Olkin Proposition A.7.e (`ConvexOn` and `ConcaveOn`)**: constructive
   hinge-decomposition proof of the refined convex and concave sum inequalities
   $\sum_i \psi((y \ᵥ* A)_i) \le \lambda(A) |X| \psi(|X|^{-1}) + (1 - \lambda(A)) \sum_j \psi(y_j)$
   on $[0, 1]$ and $\mathbb{R}$, along with column-vector `A *ᵥ y` variants.
4. **Non-vacuity and sharpness witnesses**: non-symmetric $3 \times 3$ doubly stochastic matrix
   separating $\lambda(A) = 1/2$ from $\lambda(A^\top) = 1/3$, sharpness of the quadratic bound at
   $\lambda = 1$ and $\lambda = 0$, and strict Birkhoff–HLP majorization on `Fin 3`.

## Main declarations

* `Matrix.majorizedBy_mulVec_of_mem_doublyStochastic`,
  `Matrix.majorizedBy_vecMul_of_mem_doublyStochastic`,
  `Matrix.majorizedBy_iff_exists_vecMul_doublyStochastic`,
  `Matrix.apply_mulVec_le_of_isSchurConvexOn`,
  `Matrix.le_apply_mulVec_of_isSchurConcaveOn`,
  `Matrix.apply_vecMul_le_of_isSchurConvexOn`,
  `Matrix.le_apply_vecMul_of_isSchurConcaveOn`
* `Matrix.ergodicityCoeff`, `Matrix.ergodicityCoeff_def`, `Matrix.ergodicityCoeff_le_sum_min`,
  `Matrix.le_ergodicityCoeff_iff`, `Matrix.ergodicityCoeff_nonneg`,
  `Matrix.ergodicityCoeff_le_one_of_sum_row_le_one`,
  `Matrix.ergodicityCoeff_le_one_of_mem_doublyStochastic`,
  `Matrix.ergodicityCoeff_eq_one_sub_half_sup`,
  `Matrix.ergodicityCoeff_eq_one_sub_half_sup_of_mem_doublyStochastic`,
  `Matrix.ergodicityCoeff_transpose_of_isSymm`
* `ConvexOn.sum_vecMul_le_ergodicityCoeff`, `ConvexOn.sum_vecMul_le_ergodicityCoeff_univ`,
  `ConvexOn.sum_mulVec_le_ergodicityCoeff`,
  `ConvexOn.sum_mulVec_le_ergodicityCoeff_of_isSymm`,
  `ConcaveOn.le_sum_vecMul_ergodicityCoeff`, `ConcaveOn.le_sum_vecMul_ergodicityCoeff_univ`,
  `ConcaveOn.le_sum_mulVec_ergodicityCoeff`, `ConcaveOn.le_sum_mulVec_ergodicityCoeff_of_isSymm`
* `Matrix.exists_doublyStochastic_ergodicityCoeff_transpose_ne`,
  `Matrix.exists_ergodicityCoeff_sq_sharp_fin2`,
  `Matrix.exists_strict_majorizedBy_mulVec_doublyStochastic_fin3`

## References

* Roberto Bruno, Ugo Vaccaro, *An Information Theoretic Treatment of Yager's Probability
  Distribution Negation*, arXiv:2608.00594 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped Matrix

namespace Matrix

/-! ### 1. Birkhoff–Hardy–Littlewood–Pólya actions and Schur transfer -/

section BirkhoffHLP

variable {n : ℕ}

/-- Left multiplication by a doubly stochastic matrix produces a tuple majorized by the input:
`TauCeti.MajorizedBy (M *ᵥ y) y`. -/
theorem majorizedBy_mulVec_of_mem_doublyStochastic {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) (y : Fin n → ℝ) : TauCeti.MajorizedBy (M *ᵥ y) y :=
  TauCeti.majorizedBy_iff_exists_doublyStochastic.mpr ⟨M, hM, rfl⟩

/-- Right multiplication by a doubly stochastic matrix produces a tuple majorized by the input:
`TauCeti.MajorizedBy (y ᵥ* T) y`. -/
theorem majorizedBy_vecMul_of_mem_doublyStochastic {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ doublyStochastic ℝ (Fin n)) (y : Fin n → ℝ) : TauCeti.MajorizedBy (y ᵥ* T) y := by
  rw [← Matrix.mulVec_transpose]
  exact majorizedBy_mulVec_of_mem_doublyStochastic (transpose_mem_doublyStochastic_iff.mpr hT) y

/-- **Birkhoff–Hardy–Littlewood–Pólya theorem (row-vector form):** `x` is majorized by `y`
if and only if `x = y ᵥ* T` for some doubly stochastic matrix `T`. -/
theorem majorizedBy_iff_exists_vecMul_doublyStochastic {x y : Fin n → ℝ} :
    TauCeti.MajorizedBy x y ↔ ∃ T ∈ doublyStochastic ℝ (Fin n), x = y ᵥ* T := by
  rw [TauCeti.majorizedBy_iff_exists_doublyStochastic]
  refine ⟨fun ⟨M, hM, hx⟩ ↦ ⟨Mᵀ, transpose_mem_doublyStochastic_iff.mpr hM, ?_⟩,
    fun ⟨T, hT, hx⟩ ↦ ⟨Tᵀ, transpose_mem_doublyStochastic_iff.mpr hT, ?_⟩⟩
  · rwa [Matrix.vecMul_transpose]
  · rwa [Matrix.mulVec_transpose]

/-- Every Schur-convex function on a convex symmetric set `s` satisfies `φ (M *ᵥ y) ≤ φ y` for
every doubly stochastic matrix `M` and `y ∈ s`. -/
theorem apply_mulVec_le_of_isSchurConvexOn {s : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hφ : TauCeti.IsSchurConvexOn s φ) (hs_conv : Convex ℝ s)
    (hs_symm : TauCeti.IsSymmetricSet s) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) {y : Fin n → ℝ} (hy : y ∈ s) :
    φ (M *ᵥ y) ≤ φ y := by
  have hmaj := majorizedBy_mulVec_of_mem_doublyStochastic hM y
  exact TauCeti.isSchurConvexOn_iff.mp hφ
    (hmaj.mem_of_convex_of_isSymmetricSet hs_conv hs_symm hy) hy hmaj

/-- Every Schur-concave function on a convex symmetric set `s` satisfies `φ y ≤ φ (M *ᵥ y)` for
every doubly stochastic matrix `M` and `y ∈ s`. -/
theorem le_apply_mulVec_of_isSchurConcaveOn {s : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hφ : TauCeti.IsSchurConcaveOn s φ) (hs_conv : Convex ℝ s)
    (hs_symm : TauCeti.IsSymmetricSet s) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) {y : Fin n → ℝ} (hy : y ∈ s) :
    φ y ≤ φ (M *ᵥ y) := by
  have hmaj := majorizedBy_mulVec_of_mem_doublyStochastic hM y
  exact TauCeti.isSchurConcaveOn_iff.mp hφ
    (hmaj.mem_of_convex_of_isSymmetricSet hs_conv hs_symm hy) hy hmaj

/-- Every Schur-convex function on a convex symmetric set `s` satisfies `φ (y ᵥ* T) ≤ φ y` for
every doubly stochastic matrix `T` and `y ∈ s`. -/
theorem apply_vecMul_le_of_isSchurConvexOn {s : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hφ : TauCeti.IsSchurConvexOn s φ) (hs_conv : Convex ℝ s)
    (hs_symm : TauCeti.IsSymmetricSet s) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ doublyStochastic ℝ (Fin n)) {y : Fin n → ℝ} (hy : y ∈ s) :
    φ (y ᵥ* T) ≤ φ y := by
  rw [← Matrix.mulVec_transpose]
  exact apply_mulVec_le_of_isSchurConvexOn hφ hs_conv hs_symm
    (transpose_mem_doublyStochastic_iff.mpr hT) hy

/-- Every Schur-concave function on a convex symmetric set `s` satisfies `φ y ≤ φ (y ᵥ* T)` for
every doubly stochastic matrix `T` and `y ∈ s`. -/
theorem le_apply_vecMul_of_isSchurConcaveOn {s : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hφ : TauCeti.IsSchurConcaveOn s φ) (hs_conv : Convex ℝ s)
    (hs_symm : TauCeti.IsSymmetricSet s) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ doublyStochastic ℝ (Fin n)) {y : Fin n → ℝ} (hy : y ∈ s) :
    φ y ≤ φ (y ᵥ* T) := by
  rw [← Matrix.mulVec_transpose]
  exact le_apply_mulVec_of_isSchurConcaveOn hφ hs_conv hs_symm
    (transpose_mem_doublyStochastic_iff.mpr hT) hy

end BirkhoffHLP

/-! ### 2. Dobrushin ergodicity coefficient -/

section ErgodicityCoeff

variable {X : Type*} [Fintype X] [Nonempty X]

/-- **Dobrushin's ergodicity coefficient** of a square matrix `A : Matrix X X ℝ`, defined as the
minimum pairwise row overlap
$\lambda(A) = \min_{j, k \in X} \sum_{i \in X} \min(A_{ji}, A_{ki})$. -/
noncomputable def ergodicityCoeff (A : Matrix X X ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : X × X ↦ ∑ i : X, min (A p.1 i) (A p.2 i)

theorem ergodicityCoeff_def (A : Matrix X X ℝ) :
    A.ergodicityCoeff =
      Finset.univ.inf' Finset.univ_nonempty fun p : X × X ↦ ∑ i : X, min (A p.1 i) (A p.2 i) := by
  rw [ergodicityCoeff]

/-- `A.ergodicityCoeff` is bounded above by the pairwise overlap `∑ i, min (A j i) (A k i)` of any
two rows `j` and `k`. -/
theorem ergodicityCoeff_le_sum_min (A : Matrix X X ℝ) (j k : X) :
    A.ergodicityCoeff ≤ ∑ i : X, min (A j i) (A k i) := by
  rw [ergodicityCoeff_def]
  exact Finset.inf'_le (f := fun p : X × X ↦ ∑ i : X, min (A p.1 i) (A p.2 i))
    (Finset.mem_univ (j, k))

/-- Lower-bound characterization of `A.ergodicityCoeff`. -/
theorem le_ergodicityCoeff_iff {A : Matrix X X ℝ} {c : ℝ} :
    c ≤ A.ergodicityCoeff ↔ ∀ j k : X, c ≤ ∑ i : X, min (A j i) (A k i) := by
  rw [ergodicityCoeff_def, Finset.le_inf'_iff]
  exact ⟨fun h j k ↦ h (j, k) (Finset.mem_univ _), fun h ⟨j, k⟩ _ ↦ h j k⟩

/-- If every entry of `A` is nonnegative, then `0 ≤ A.ergodicityCoeff`. -/
theorem ergodicityCoeff_nonneg {A : Matrix X X ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ A.ergodicityCoeff :=
  le_ergodicityCoeff_iff.mpr fun j k ↦ Finset.sum_nonneg fun i _ ↦ le_min (hA j i) (hA k i)

/-- If every row of `A` sums to at most `1`, then `A.ergodicityCoeff ≤ 1`. -/
theorem ergodicityCoeff_le_one_of_sum_row_le_one {A : Matrix X X ℝ} (hA : ∀ i, ∑ j, A i j ≤ 1) :
    A.ergodicityCoeff ≤ 1 := by
  obtain ⟨j⟩ := ‹Nonempty X›
  calc
    A.ergodicityCoeff ≤ ∑ i : X, min (A j i) (A j i) := ergodicityCoeff_le_sum_min A j j
    _ = ∑ i : X, A j i := by simp only [min_self]
    _ ≤ 1 := hA j

/-- Every doubly stochastic matrix has ergodicity coefficient at most `1`. -/
theorem ergodicityCoeff_le_one_of_mem_doublyStochastic [DecidableEq X] {A : Matrix X X ℝ}
    (hA : A ∈ doublyStochastic ℝ X) : A.ergodicityCoeff ≤ 1 :=
  ergodicityCoeff_le_one_of_sum_row_le_one fun i ↦ (sum_row_of_mem_doublyStochastic hA i).le

private lemma min_eq_add_sub_abs_div_two (a b : ℝ) : min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

omit [Nonempty X] in
private lemma sum_min_eq_one_sub_half_sum_abs {A : Matrix X X ℝ} (hrow : ∀ i, ∑ j, A i j = 1)
    (j k : X) :
    ∑ i : X, min (A j i) (A k i) = 1 - (1 / 2) * ∑ i : X, |A j i - A k i| := by
  simp_rw [min_eq_add_sub_abs_div_two, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hrow j, hrow k]
  ring

/-- **Dobrushin total-variation identity:** when every row of `A` sums to `1`,
`A.ergodicityCoeff = 1 - (1 / 2) * max_{j, k} ∑ i, |A j i - A k i|`. -/
theorem ergodicityCoeff_eq_one_sub_half_sup {A : Matrix X X ℝ} (hrow : ∀ i, ∑ j, A i j = 1) :
    A.ergodicityCoeff =
      1 - (1 / 2) *
        Finset.univ.sup' Finset.univ_nonempty fun p : X × X ↦ ∑ i : X, |A p.1 i - A p.2 i| := by
  set S : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun p : X × X ↦ ∑ i : X, |A p.1 i - A p.2 i|
  refine le_antisymm ?_ ?_
  · obtain ⟨p, -, hp⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun p : X × X ↦ ∑ i : X, |A p.1 i - A p.2 i|)
    calc
      A.ergodicityCoeff ≤ ∑ i : X, min (A p.1 i) (A p.2 i) := ergodicityCoeff_le_sum_min A p.1 p.2
      _ = 1 - (1 / 2) * ∑ i : X, |A p.1 i - A p.2 i| := sum_min_eq_one_sub_half_sum_abs hrow p.1 p.2
      _ = 1 - (1 / 2) * S := congr_arg (fun t ↦ 1 - (1 / 2) * t) hp.symm
  · refine le_ergodicityCoeff_iff.mpr fun j k ↦ ?_
    rw [sum_min_eq_one_sub_half_sum_abs hrow j k]
    have hle : ∑ i : X, |A j i - A k i| ≤ S :=
      Finset.le_sup' (f := fun p : X × X ↦ ∑ i : X, |A p.1 i - A p.2 i|) (Finset.mem_univ (j, k))
    linarith

/-- Total-variation representation of `A.ergodicityCoeff` for doubly stochastic matrices. -/
theorem ergodicityCoeff_eq_one_sub_half_sup_of_mem_doublyStochastic [DecidableEq X]
    {A : Matrix X X ℝ} (hA : A ∈ doublyStochastic ℝ X) :
    A.ergodicityCoeff =
      1 - (1 / 2) *
        Finset.univ.sup' Finset.univ_nonempty fun p : X × X ↦ ∑ i : X, |A p.1 i - A p.2 i| :=
  ergodicityCoeff_eq_one_sub_half_sup (sum_row_of_mem_doublyStochastic hA)

/-- Symmetric matrices have `Aᵀ.ergodicityCoeff = A.ergodicityCoeff`. -/
theorem ergodicityCoeff_transpose_of_isSymm {A : Matrix X X ℝ} (hA : A.IsSymm) :
    Aᵀ.ergodicityCoeff = A.ergodicityCoeff := by
  rw [hA.eq]

end ErgodicityCoeff

end Matrix

/-! ### 3. Marshall–Olkin Proposition A.7.e -/

section MarshallOlkinErgodicity

private lemma max_zero_sub_max_neg_zero (t : ℝ) : max t 0 - max (-t) 0 = t := by
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]; ring
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]; ring

private lemma sum_pos_part_vecMul_le_of_sum_nonpos {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {A : Matrix X X ℝ} (hA : A ∈ doublyStochastic ℝ X) {u v : X → ℝ}
    (hv : ∀ i, v i = ∑ j, u j * A j i) (hu_sum : ∑ j, u j ≤ 0) :
    ∑ i, max (v i) 0 ≤ (1 - A.ergodicityCoeff) * ∑ j, max (u j) 0 := by
  let S : Finset X := Finset.univ.filter fun i ↦ 0 ≤ v i
  have hv_sum : ∑ i, max (v i) 0 = ∑ i ∈ S, v i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · exact max_eq_left hi
    · exact max_eq_right (le_of_not_ge hi)
  let r : X → ℝ := fun j ↦ ∑ i ∈ S, A j i
  have hr₀ : ∀ j, 0 ≤ r j := fun j ↦
    Finset.sum_nonneg fun i _ ↦ nonneg_of_mem_doublyStochastic hA
  have hr_diff : ∀ j k, r j - r k ≤ 1 - A.ergodicityCoeff := fun j k ↦ by
    have hsub : r j - r k ≤ ∑ i ∈ S, (A j i - min (A j i) (A k i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦ sub_le_sub_left (min_le_right _ _) _
    have hsubset :
        ∑ i ∈ S, (A j i - min (A j i) (A k i)) ≤
          ∑ i : X, (A j i - min (A j i) (A k i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦
        sub_nonneg.mpr (min_le_left _ _)
    have htot :
        ∑ i : X, (A j i - min (A j i) (A k i)) = 1 - ∑ i : X, min (A j i) (A k i) := by
      rw [Finset.sum_sub_distrib, sum_row_of_mem_doublyStochastic hA j]
    have herg := Matrix.ergodicityCoeff_le_sum_min A j k
    linarith
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  have hm₀ : 0 ≤ m := (Finset.le_inf'_iff Finset.univ_nonempty r).mpr fun j _ ↦ hr₀ j
  have hMm : M - m ≤ 1 - A.ergodicityCoeff := by
    have hM_le : ∀ k, M ≤ r k + (1 - A.ergodicityCoeff) := fun k ↦
      (Finset.sup'_le_iff Finset.univ_nonempty r).mpr fun j _ ↦ by linarith [hr_diff j k]
    have hle_m : M - (1 - A.ergodicityCoeff) ≤ m :=
      (Finset.le_inf'_iff Finset.univ_nonempty r).mpr fun k _ ↦ by linarith [hM_le k]
    linarith
  have hrewrite : ∑ i, max (v i) 0 = ∑ j, u j * r j := by
    calc
      ∑ i, max (v i) 0 = ∑ i ∈ S, v i := hv_sum
      _ = ∑ i ∈ S, ∑ j, u j * A j i := Finset.sum_congr rfl fun i _ ↦ hv i
      _ = ∑ j, ∑ i ∈ S, u j * A j i := Finset.sum_comm
      _ = ∑ j, u j * r j := Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum S (A j) (u j)).symm
  have hterm : ∀ j, u j * r j ≤ M * max (u j) 0 - m * max (-u j) 0 := fun j ↦ by
    have h1 : max (u j) 0 * r j ≤ max (u j) 0 * M :=
      mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := r) (Finset.mem_univ j)) (le_max_right _ _)
    have h2 : max (-u j) 0 * m ≤ max (-u j) 0 * r j :=
      mul_le_mul_of_nonneg_left
        (Finset.inf'_le (f := r) (Finset.mem_univ j)) (le_max_right _ _)
    have hsplit : u j * r j = max (u j) 0 * r j - max (-u j) 0 * r j := by
      calc
        u j * r j = (max (u j) 0 - max (-u j) 0) * r j := by rw [max_zero_sub_max_neg_zero]
        _ = max (u j) 0 * r j - max (-u j) 0 * r j := sub_mul _ _ _
    linarith
  have hneg_sum : ∑ j, max (-u j) 0 = ∑ j, max (u j) 0 - ∑ j, u j := by
    have h : ∑ j, (max (u j) 0 - max (-u j) 0) = ∑ j, u j :=
      Finset.sum_congr rfl fun j _ ↦ max_zero_sub_max_neg_zero (u j)
    rw [Finset.sum_sub_distrib] at h
    linarith
  have hsum_pos_nonneg : 0 ≤ ∑ j, max (u j) 0 := Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  calc
    ∑ i, max (v i) 0 = ∑ j, u j * r j := hrewrite
    _ ≤ ∑ j, (M * max (u j) 0 - m * max (-u j) 0) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = M * ∑ j, max (u j) 0 - m * ∑ j, max (-u j) 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (M - m) * ∑ j, max (u j) 0 + m * ∑ j, u j := by rw [hneg_sum]; ring
    _ ≤ (M - m) * ∑ j, max (u j) 0 := by linarith [mul_nonpos_of_nonneg_of_nonpos hm₀ hu_sum]
    _ ≤ (1 - A.ergodicityCoeff) * ∑ j, max (u j) 0 :=
      mul_le_mul_of_nonneg_right hMm hsum_pos_nonneg

private lemma sum_hinge_vecMul_le_ergodicityCoeff {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {A : Matrix X X ℝ} (hA : A ∈ doublyStochastic ℝ X) {y : X → ℝ}
    (hy₁ : ∑ j, y j = 1) (c : ℝ) :
    ∑ i, max ((y ᵥ* A) i - c) 0 ≤
      A.ergodicityCoeff * (Fintype.card X : ℝ) * max ((Fintype.card X : ℝ)⁻¹ - c) 0 +
        (1 - A.ergodicityCoeff) * ∑ j, max (y j - c) 0 := by
  have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hv_rel : ∀ i, (y ᵥ* A) i - c = ∑ j, (y j - c) * A j i := fun i ↦ by
    simp only [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_col_of_mem_doublyStochastic hA i, mul_one]
  rcases le_or_gt (Fintype.card X : ℝ)⁻¹ c with hc | hc
  · have hu_sum : ∑ j : X, (y j - c) ≤ 0 := by
      rw [Finset.sum_sub_distrib, hy₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) * c := by
        calc
          (1 : ℝ) = (Fintype.card X : ℝ) * (Fintype.card X : ℝ)⁻¹ := (mul_inv_cancel₀ hcard_ne).symm
          _ ≤ (Fintype.card X : ℝ) * c := mul_le_mul_of_nonneg_left hc hcard_pos.le
      linarith
    have hmain := sum_pos_part_vecMul_le_of_sum_nonpos hA hv_rel hu_sum
    have hmax0 : max ((Fintype.card X : ℝ)⁻¹ - c) 0 = 0 := max_eq_right (sub_nonpos.mpr hc)
    rw [hmax0, mul_zero, zero_add]
    exact hmain
  · have hv_neg : ∀ i, c - (y ᵥ* A) i = ∑ j, (c - y j) * A j i := fun i ↦ by
      rw [← neg_sub, hv_rel i, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hu_sum : ∑ j : X, (c - y j) ≤ 0 := by
      rw [Finset.sum_sub_distrib, hy₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : (Fintype.card X : ℝ) * c ≤ 1 := by
        calc
          (Fintype.card X : ℝ) * c ≤ (Fintype.card X : ℝ) * (Fintype.card X : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hc.le hcard_pos.le
          _ = 1 := mul_inv_cancel₀ hcard_ne
      linarith
    have hlow := sum_pos_part_vecMul_le_of_sum_nonpos hA hv_neg hu_sum
    have hx_sum : ∑ i : X, (y ᵥ* A) i = 1 := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp [sum_row_of_mem_doublyStochastic hA, ← Finset.mul_sum, hy₁]
    have hsplit_x :
        ∑ i : X, max ((y ᵥ* A) i - c) 0 =
          1 - (Fintype.card X : ℝ) * c + ∑ i : X, max (c - (y ᵥ* A) i) 0 := by
      have h : ∑ i : X, (max ((y ᵥ* A) i - c) 0 - max (c - (y ᵥ* A) i) 0) =
          ∑ i : X, ((y ᵥ* A) i - c) :=
        Finset.sum_congr rfl fun i _ ↦ by
          simpa only [neg_sub] using max_zero_sub_max_neg_zero ((y ᵥ* A) i - c)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hx_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at h
      linarith
    have hsplit_y :
        ∑ j : X, max (c - y j) 0 =
          ∑ j : X, max (y j - c) 0 - (1 - (Fintype.card X : ℝ) * c) := by
      have h : ∑ j : X, (max (y j - c) 0 - max (c - y j) 0) = ∑ j : X, (y j - c) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simpa only [neg_sub] using max_zero_sub_max_neg_zero (y j - c)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hy₁, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at h
      linarith
    have hmax_pos :
        (Fintype.card X : ℝ) * max ((Fintype.card X : ℝ)⁻¹ - c) 0 =
          1 - (Fintype.card X : ℝ) * c := by
      rw [max_eq_left (sub_nonneg.mpr hc.le), mul_sub, mul_inv_cancel₀ hcard_ne]
    calc
      ∑ i, max ((y ᵥ* A) i - c) 0
          = 1 - (Fintype.card X : ℝ) * c + ∑ i, max (c - (y ᵥ* A) i) 0 := hsplit_x
      _ ≤ 1 - (Fintype.card X : ℝ) * c + (1 - A.ergodicityCoeff) * ∑ j, max (c - y j) 0 := by
        linarith
      _ = 1 - (Fintype.card X : ℝ) * c +
            (1 - A.ergodicityCoeff) * (∑ j, max (y j - c) 0 - (1 - (Fintype.card X : ℝ) * c)) := by
        rw [hsplit_y]
      _ = A.ergodicityCoeff * (1 - (Fintype.card X : ℝ) * c) +
            (1 - A.ergodicityCoeff) * ∑ j, max (y j - c) 0 := by ring
      _ = A.ergodicityCoeff * (Fintype.card X : ℝ) * max ((Fintype.card X : ℝ)⁻¹ - c) 0 +
            (1 - A.ergodicityCoeff) * ∑ j, max (y j - c) 0 := by
        rw [← hmax_pos]; ring

private lemma telescope_slopes {d : ℕ} (s : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    s 0 + ∑ q ∈ Finset.univ.filter (fun q : Fin d ↦ q.val < j.val),
      (s q.succ - s q.castSucc) = s j := by
  induction j using Fin.induction with
  | zero =>
    have hemp : Finset.univ.filter (fun q : Fin d ↦ q.val < (0 : Fin (d + 1)).val) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun q _ ↦ Nat.not_lt_zero q.val
    rw [hemp, Finset.sum_empty, add_zero]
  | succ r ih =>
    have hins :
        Finset.univ.filter (fun q : Fin d ↦ q.val < r.succ.val) =
          insert r (Finset.univ.filter (fun q : Fin d ↦ q.val < r.castSucc.val)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnot : r ∉ Finset.univ.filter (fun q : Fin d ↦ q.val < r.castSucc.val) := by
      simp [Fin.val_castSucc]
    rw [hins, Finset.sum_insert hnot]
    linarith

private lemma exists_hinge_rep_on_finset {F : Finset ℝ} (hF_ne : F.Nonempty)
    (hF_sub : ∀ u ∈ F, u ∈ Set.Icc (0 : ℝ) 1) {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ (Set.Icc 0 1) ψ) :
    ∃ (a b : ℝ) (k : ℕ) (w c : Fin k → ℝ),
      (∀ r, 0 ≤ w r) ∧
      ∀ u ∈ F, ψ u = a + b * u + ∑ r, w r * max (u - c r) 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, F.card = m + 1 :=
    ⟨F.card - 1, (Nat.sub_add_cancel (Finset.one_le_card.mpr hF_ne)).symm⟩
  let e : Fin (m + 1) ≃o F := F.orderIsoOfFin hm
  let t : Fin (m + 1) → ℝ := fun i ↦ (e i).val
  have ht_mono : StrictMono t := fun i j hij ↦ Subtype.coe_lt_coe.mpr (e.strictMono hij)
  have ht_mem : ∀ i, t i ∈ F := fun i ↦ (e i).prop
  have hmem_t : ∀ u ∈ F, ∃ i : Fin (m + 1), t i = u := fun u hu ↦
    ⟨e.symm ⟨u, hu⟩, congr_arg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)⟩
  rcases m with _ | d
  · refine ⟨ψ (t 0), 0, 0, Fin.elim0, Fin.elim0, fun r ↦ Fin.elim0 r, fun u hu ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hmem_t u hu
    have hi0 : i = 0 := Fin.ext (by omega)
    rw [hi0]
    simp
  · let s : Fin (d + 1) → ℝ := fun r ↦
      (ψ (t r.succ) - ψ (t r.castSucc)) / (t r.succ - t r.castSucc)
    let a : ℝ := ψ (t 0) - s 0 * t 0
    let b : ℝ := s 0
    let w : Fin d → ℝ := fun q ↦ s q.succ - s q.castSucc
    let c : Fin d → ℝ := fun q ↦ t q.succ.castSucc
    have hw_nonneg : ∀ q : Fin d, 0 ≤ w q := fun q ↦ by
      have h1 : t q.castSucc.castSucc < t q.succ.castSucc := ht_mono Fin.castSucc_lt_succ
      have h2 : t q.succ.castSucc < t q.succ.succ := ht_mono Fin.castSucc_lt_succ
      have hslope := hψ.slope_mono_adjacent
        (hF_sub _ (ht_mem q.castSucc.castSucc)) (hF_sub _ (ht_mem q.succ.succ)) h1 h2
      have hcast : q.castSucc.succ = q.succ.castSucc := by ext; simp
      change 0 ≤ s q.succ - s q.castSucc
      dsimp only [s]
      rw [hcast]
      exact sub_nonneg.mpr hslope
    have hval : ∀ j : Fin (d + 2), ψ (t j) = a + b * t j + ∑ q : Fin d, w q * max (t j - c q) 0 :=
      fun j ↦ by
        induction j using Fin.induction with
        | zero =>
          have hzero : ∀ q : Fin d, max (t 0 - c q) 0 = 0 := fun q ↦
            max_eq_right (sub_nonpos.mpr (ht_mono.monotone (Fin.zero_le _)))
          simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero, a, b]
          ring
        | succ r ih =>
          have hstep :
              (a + b * t r.succ + ∑ q : Fin d, w q * max (t r.succ - c q) 0) -
                (a + b * t r.castSucc + ∑ q : Fin d, w q * max (t r.castSucc - c q) 0) =
              ψ (t r.succ) - ψ (t r.castSucc) := by
            have hdiff_sum :
                (∑ q : Fin d, w q * max (t r.succ - c q) 0) -
                  (∑ q : Fin d, w q * max (t r.castSucc - c q) 0) =
                (∑ q ∈ Finset.univ.filter (fun q : Fin d ↦ q.val < r.val), w q) *
                  (t r.succ - t r.castSucc) := by
              rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_filter]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              split_ifs with hqr
              · have hle1 : c q ≤ t r.castSucc :=
                  ht_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp [hqr]))
                have hle2 : c q ≤ t r.succ := hle1.trans (ht_mono.monotone (Fin.castSucc_le_succ r))
                rw [max_eq_left (sub_nonneg.mpr hle2), max_eq_left (sub_nonneg.mpr hle1)]
                ring
              · have hle2 : t r.succ ≤ c q :=
                  ht_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega))
                have hle1 : t r.castSucc ≤ c q :=
                  (ht_mono.monotone (Fin.castSucc_le_succ r)).trans hle2
                rw [max_eq_right (sub_nonpos.mpr hle2), max_eq_right (sub_nonpos.mpr hle1)]
                ring
            have hne : t r.succ - t r.castSucc ≠ 0 :=
              sub_ne_zero.mpr (ht_mono Fin.castSucc_lt_succ).ne'
            calc
              (a + b * t r.succ + ∑ q : Fin d, w q * max (t r.succ - c q) 0) -
                  (a + b * t r.castSucc + ∑ q : Fin d, w q * max (t r.castSucc - c q) 0)
                  = b * (t r.succ - t r.castSucc) +
                      ((∑ q : Fin d, w q * max (t r.succ - c q) 0) -
                        (∑ q : Fin d, w q * max (t r.castSucc - c q) 0)) := by ring
              _ = (s 0 + ∑ q ∈ Finset.univ.filter (fun q : Fin d ↦ q.val < r.val),
                    (s q.succ - s q.castSucc)) * (t r.succ - t r.castSucc) := by
                rw [hdiff_sum]; dsimp only [b, w]; ring
              _ = s r * (t r.succ - t r.castSucc) := by rw [telescope_slopes s r]
              _ = ψ (t r.succ) - ψ (t r.castSucc) := div_mul_cancel₀ _ hne
          linarith
    refine ⟨a, b, d, w, c, hw_nonneg, fun u hu ↦ ?_⟩
    obtain ⟨j, rfl⟩ := hmem_t u hu
    exact hval j

namespace ConvexOn

/-- **Marshall–Olkin ergodicity-coefficient inequality (convex row-vector form on `[0, 1]`):** for
any doubly stochastic matrix `A`, probability vector `y`, and convex function `ψ` on `[0, 1]`,
`∑ i, ψ ((y ᵥ* A) i) ≤`
`A.ergodicityCoeff * |X| * ψ (|X|⁻¹) + (1 - A.ergodicityCoeff) * ∑ j, ψ (y j)`. -/
theorem sum_vecMul_le_ergodicityCoeff
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A : Matrix X X ℝ} (hA : A ∈ doublyStochastic ℝ X)
    {y : X → ℝ} (hy₀ : ∀ j, 0 ≤ y j) (hy₁ : ∑ j, y j = 1)
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Icc 0 1) ψ) :
    ∑ i, ψ ((y ᵥ* A) i) ≤
      A.ergodicityCoeff * (Fintype.card X : ℝ) * ψ ((Fintype.card X : ℝ)⁻¹) +
        (1 - A.ergodicityCoeff) * ∑ j, ψ (y j) := by
  have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hy_mem : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨hy₀ j, hy₁ ▸ Finset.single_le_sum (fun k _ ↦ hy₀ k) (Finset.mem_univ j)⟩
  have hx_mem : ∀ i, (y ᵥ* A) i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy₀ j) (nonneg_of_mem_doublyStochastic hA), ?_⟩
    calc
      (y ᵥ* A) i = ∑ j, y j * A j i := rfl
      _ ≤ ∑ j, y j * 1 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (le_one_of_mem_doublyStochastic hA) (hy₀ j)
      _ = 1 := by simp only [mul_one, hy₁]
  have hinv_mem : (Fintype.card X : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, inv_le_one_of_one_le₀ ?_⟩
    exact Nat.one_le_cast.mpr (Nat.succ_le_of_lt Fintype.card_pos)
  let F : Finset ℝ :=
    insert (Fintype.card X : ℝ)⁻¹ (Finset.univ.image (y ᵥ* A) ∪ Finset.univ.image y)
  have hF_sub : ∀ u ∈ F, u ∈ Set.Icc (0 : ℝ) 1 := fun u hu ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hu
    rcases hu with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hinv_mem
    · exact hx_mem i
    · exact hy_mem j
  obtain ⟨a, b, k, w, c, hw₀, hrep⟩ :=
    exists_hinge_rep_on_finset (Finset.insert_nonempty _ _) hF_sub hψ
  have hx_in_F : ∀ i, (y ᵥ* A) i ∈ F := fun i ↦
    Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hy_in_F : ∀ j, y j ∈ F := fun j ↦
    Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hinv_in_F : (Fintype.card X : ℝ)⁻¹ ∈ F := Finset.mem_insert_self _ _
  have hx_sum : ∑ i : X, (y ᵥ* A) i = 1 := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp [sum_row_of_mem_doublyStochastic hA, ← Finset.mul_sum, hy₁]
  have haff :
      ∑ i : X, (a + b * (y ᵥ* A) i) =
        A.ergodicityCoeff * (Fintype.card X : ℝ) * (a + b * (Fintype.card X : ℝ)⁻¹) +
          (1 - A.ergodicityCoeff) * ∑ j : X, (a + b * y j) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hx_sum, hy₁]
    have hmul_inv :
        A.ergodicityCoeff * (Fintype.card X : ℝ) * (a + b * (Fintype.card X : ℝ)⁻¹) =
          A.ergodicityCoeff * (Fintype.card X : ℝ) * a + A.ergodicityCoeff * b := by
      calc
        A.ergodicityCoeff * (Fintype.card X : ℝ) * (a + b * (Fintype.card X : ℝ)⁻¹)
            = A.ergodicityCoeff * (Fintype.card X : ℝ) * a +
                A.ergodicityCoeff * b * ((Fintype.card X : ℝ) * (Fintype.card X : ℝ)⁻¹) := by ring
        _ = A.ergodicityCoeff * (Fintype.card X : ℝ) * a + A.ergodicityCoeff * b := by
          rw [mul_inv_cancel₀ hcard_ne, mul_one]
    rw [hmul_inv]
    ring
  have hhinge_sum :
      ∑ r : Fin k, w r * ∑ i : X, max ((y ᵥ* A) i - c r) 0 ≤
        ∑ r : Fin k, w r *
          (A.ergodicityCoeff * (Fintype.card X : ℝ) * max ((Fintype.card X : ℝ)⁻¹ - c r) 0 +
            (1 - A.ergodicityCoeff) * ∑ j : X, max (y j - c r) 0) :=
    Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left (sum_hinge_vecMul_le_ergodicityCoeff hA hy₁ (c r)) (hw₀ r)
  have h_lhs :
      ∑ i : X, ψ ((y ᵥ* A) i) =
        ∑ i : X, (a + b * (y ᵥ* A) i) + ∑ r : Fin k, w r * ∑ i : X, max ((y ᵥ* A) i - c r) 0 := by
    simp_rw [fun i ↦ hrep _ (hx_in_F i), Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
  have h_rhs :
      A.ergodicityCoeff * (Fintype.card X : ℝ) * ψ ((Fintype.card X : ℝ)⁻¹) +
          (1 - A.ergodicityCoeff) * ∑ j : X, ψ (y j) =
        (A.ergodicityCoeff * (Fintype.card X : ℝ) * (a + b * (Fintype.card X : ℝ)⁻¹) +
            (1 - A.ergodicityCoeff) * ∑ j : X, (a + b * y j)) +
          ∑ r : Fin k, w r *
            (A.ergodicityCoeff * (Fintype.card X : ℝ) * max ((Fintype.card X : ℝ)⁻¹ - c r) 0 +
              (1 - A.ergodicityCoeff) * ∑ j : X, max (y j - c r) 0) := by
    have hsum_y :
        ∑ j : X, ψ (y j) =
          (∑ j : X, (a + b * y j)) + ∑ r : Fin k, w r * ∑ j : X, max (y j - c r) 0 := by
      simp_rw [fun j ↦ hrep _ (hy_in_F j), Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h1 :
        (1 - A.ergodicityCoeff) * ∑ r : Fin k, w r * ∑ j : X, max (y j - c r) 0 =
          ∑ r : Fin k, w r * ((1 - A.ergodicityCoeff) * ∑ j : X, max (y j - c r) 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have h2 :
        A.ergodicityCoeff * (Fintype.card X : ℝ) *
            ∑ r : Fin k, w r * max ((Fintype.card X : ℝ)⁻¹ - c r) 0 =
          ∑ r : Fin k, w r *
            (A.ergodicityCoeff * (Fintype.card X : ℝ) * max ((Fintype.card X : ℝ)⁻¹ - c r) 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    calc
      A.ergodicityCoeff * (Fintype.card X : ℝ) * ψ ((Fintype.card X : ℝ)⁻¹) +
          (1 - A.ergodicityCoeff) * ∑ j : X, ψ (y j)
          = (A.ergodicityCoeff * (Fintype.card X : ℝ) * (a + b * (Fintype.card X : ℝ)⁻¹) +
              (1 - A.ergodicityCoeff) * ∑ j : X, (a + b * y j)) +
            (A.ergodicityCoeff * (Fintype.card X : ℝ) *
                ∑ r : Fin k, w r * max ((Fintype.card X : ℝ)⁻¹ - c r) 0 +
              (1 - A.ergodicityCoeff) * ∑ r : Fin k, w r * ∑ j : X, max (y j - c r) 0) := by
            rw [hrep _ hinv_in_F, hsum_y]; ring
      _ = (A.ergodicityCoeff * (Fintype.card X : ℝ) * (a + b * (Fintype.card X : ℝ)⁻¹) +
              (1 - A.ergodicityCoeff) * ∑ j : X, (a + b * y j)) +
            ∑ r : Fin k, w r *
              (A.ergodicityCoeff * (Fintype.card X : ℝ) * max ((Fintype.card X : ℝ)⁻¹ - c r) 0 +
                (1 - A.ergodicityCoeff) * ∑ j : X, max (y j - c r) 0) := by
            rw [h1, h2, ← Finset.sum_add_distrib]
            exact congr_arg _ (Finset.sum_congr rfl fun r _ ↦ by ring)
  rw [h_lhs, h_rhs, haff]
  exact add_le_add_right hhinge_sum _

/-- **Marshall–Olkin ergodicity-coefficient inequality (globally convex row-vector form):** version
of `ConvexOn.sum_vecMul_le_ergodicityCoeff` for functions convex on `Set.univ`. -/
theorem sum_vecMul_le_ergodicityCoeff_univ
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A : Matrix X X ℝ} (hA : A ∈ doublyStochastic ℝ X)
    {y : X → ℝ} (hy₀ : ∀ j, 0 ≤ y j) (hy₁ : ∑ j, y j = 1)
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) :
    ∑ i, ψ ((y ᵥ* A) i) ≤
      A.ergodicityCoeff * (Fintype.card X : ℝ) * ψ ((Fintype.card X : ℝ)⁻¹) +
        (1 - A.ergodicityCoeff) * ∑ j, ψ (y j) :=
  (hψ.subset (Set.subset_univ _) (convex_Icc 0 1)).sum_vecMul_le_ergodicityCoeff hA hy₀ hy₁

/-- **Marshall–Olkin ergodicity-coefficient inequality (column-vector form):** for `A *ᵥ y`, the
bound holds with the transpose ergodicity coefficient `Aᵀ.ergodicityCoeff`. -/
theorem sum_mulVec_le_ergodicityCoeff
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A : Matrix X X ℝ} (hA : A ∈ doublyStochastic ℝ X)
    {y : X → ℝ} (hy₀ : ∀ j, 0 ≤ y j) (hy₁ : ∑ j, y j = 1)
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Icc 0 1) ψ) :
    ∑ i, ψ ((A *ᵥ y) i) ≤
      Aᵀ.ergodicityCoeff * (Fintype.card X : ℝ) * ψ ((Fintype.card X : ℝ)⁻¹) +
        (1 - Aᵀ.ergodicityCoeff) * ∑ j, ψ (y j) := by
  have hvec : A *ᵥ y = y ᵥ* Aᵀ := (Matrix.vecMul_transpose A y).symm
  rw [hvec]
  exact hψ.sum_vecMul_le_ergodicityCoeff (transpose_mem_doublyStochastic_iff.mpr hA) hy₀ hy₁

/-- **Marshall–Olkin ergodicity-coefficient inequality (symmetric column-vector form):** when
`A.IsSymm`, `Aᵀ.ergodicityCoeff = A.ergodicityCoeff` so the `A *ᵥ y` bound uses
`A.ergodicityCoeff`. -/
theorem sum_mulVec_le_ergodicityCoeff_of_isSymm
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A : Matrix X X ℝ} (hA : A ∈ doublyStochastic ℝ X) (hAsymm : A.IsSymm)
    {y : X → ℝ} (hy₀ : ∀ j, 0 ≤ y j) (hy₁ : ∑ j, y j = 1)
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Icc 0 1) ψ) :
    ∑ i, ψ ((A *ᵥ y) i) ≤
      A.ergodicityCoeff * (Fintype.card X : ℝ) * ψ ((Fintype.card X : ℝ)⁻¹) +
        (1 - A.ergodicityCoeff) * ∑ j, ψ (y j) := by
  simpa only [Matrix.ergodicityCoeff_transpose_of_isSymm hAsymm] using
    hψ.sum_mulVec_le_ergodicityCoeff hA hy₀ hy₁

end ConvexOn

namespace ConcaveOn

/-- **Marshall–Olkin ergodicity-coefficient inequality (concave row-vector dual):** for any concave
function `φ` on `[0, 1]`,
`A.ergodicityCoeff * |X| * φ (|X|⁻¹) + (1 - A.ergodicityCoeff) * ∑ j, φ (y j) ≤`
`∑ i, φ ((y ᵥ* A) i)`. -/
theorem le_sum_vecMul_ergodicityCoeff
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A : Matrix X X ℝ} (hA : A ∈ doublyStochastic ℝ X)
    {y : X → ℝ} (hy₀ : ∀ j, 0 ≤ y j) (hy₁ : ∑ j, y j = 1)
    {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Icc 0 1) φ) :
    A.ergodicityCoeff * (Fintype.card X : ℝ) * φ ((Fintype.card X : ℝ)⁻¹) +
      (1 - A.ergodicityCoeff) * ∑ j, φ (y j) ≤
      ∑ i, φ ((y ᵥ* A) i) := by
  have h := hφ.neg.sum_vecMul_le_ergodicityCoeff hA hy₀ hy₁
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg] at h
  linarith

/-- **Marshall–Olkin ergodicity-coefficient inequality (globally concave row-vector dual):**
version of `ConcaveOn.le_sum_vecMul_ergodicityCoeff` for functions concave on `Set.univ`. -/
theorem le_sum_vecMul_ergodicityCoeff_univ
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A : Matrix X X ℝ} (hA : A ∈ doublyStochastic ℝ X)
    {y : X → ℝ} (hy₀ : ∀ j, 0 ≤ y j) (hy₁ : ∑ j, y j = 1)
    {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) :
    A.ergodicityCoeff * (Fintype.card X : ℝ) * φ ((Fintype.card X : ℝ)⁻¹) +
      (1 - A.ergodicityCoeff) * ∑ j, φ (y j) ≤
      ∑ i, φ ((y ᵥ* A) i) :=
  (hφ.subset (Set.subset_univ _) (convex_Icc 0 1)).le_sum_vecMul_ergodicityCoeff hA hy₀ hy₁

/-- **Marshall–Olkin ergodicity-coefficient inequality (concave column-vector dual):** for `A *ᵥ y`
and concave `φ` on `[0, 1]`, the lower bound holds with `Aᵀ.ergodicityCoeff`. -/
theorem le_sum_mulVec_ergodicityCoeff
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A : Matrix X X ℝ} (hA : A ∈ doublyStochastic ℝ X)
    {y : X → ℝ} (hy₀ : ∀ j, 0 ≤ y j) (hy₁ : ∑ j, y j = 1)
    {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Icc 0 1) φ) :
    Aᵀ.ergodicityCoeff * (Fintype.card X : ℝ) * φ ((Fintype.card X : ℝ)⁻¹) +
      (1 - Aᵀ.ergodicityCoeff) * ∑ j, φ (y j) ≤
      ∑ i, φ ((A *ᵥ y) i) := by
  have hvec : A *ᵥ y = y ᵥ* Aᵀ := (Matrix.vecMul_transpose A y).symm
  rw [hvec]
  exact hφ.le_sum_vecMul_ergodicityCoeff (transpose_mem_doublyStochastic_iff.mpr hA) hy₀ hy₁

/-- **Marshall–Olkin ergodicity-coefficient inequality (symmetric concave column-vector dual):**
when `A.IsSymm`, the lower bound for `A *ᵥ y` uses `A.ergodicityCoeff`. -/
theorem le_sum_mulVec_ergodicityCoeff_of_isSymm
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A : Matrix X X ℝ} (hA : A ∈ doublyStochastic ℝ X) (hAsymm : A.IsSymm)
    {y : X → ℝ} (hy₀ : ∀ j, 0 ≤ y j) (hy₁ : ∑ j, y j = 1)
    {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Icc 0 1) φ) :
    A.ergodicityCoeff * (Fintype.card X : ℝ) * φ ((Fintype.card X : ℝ)⁻¹) +
      (1 - A.ergodicityCoeff) * ∑ j, φ (y j) ≤
      ∑ i, φ ((A *ᵥ y) i) := by
  simpa only [Matrix.ergodicityCoeff_transpose_of_isSymm hAsymm] using
    hφ.le_sum_mulVec_ergodicityCoeff hA hy₀ hy₁

end ConcaveOn

end MarshallOlkinErgodicity

/-! ### 4. Domain-authentic non-vacuity and sharpness witnesses -/

namespace Matrix

section Witnesses

/-- **Asymmetry witness for Dobrushin's ergodicity coefficient:** the $3 \times 3$ doubly
stochastic matrix with rows `(1/2, 1/6, 1/3)`, `(1/2, 1/6, 1/3)`, and `(0, 2/3, 1/3)` satisfies
`A.ergodicityCoeff = 1 / 2` while `Aᵀ.ergodicityCoeff = 1 / 3`. -/
theorem exists_doublyStochastic_ergodicityCoeff_transpose_ne :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ doublyStochastic ℝ (Fin 3) ∧
      A.ergodicityCoeff = 1 / 2 ∧
      Aᵀ.ergodicityCoeff = 1 / 3 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 2, 1 / 6, 1 / 3], ![1 / 2, 1 / 6, 1 / 3], ![0, 2 / 3, 1 / 3]]
  have hA : A ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [A]; norm_num
    · fin_cases i <;> simp [A, Fin.sum_univ_three] <;> norm_num
    · fin_cases j <;> simp [A, Fin.sum_univ_three] <;> norm_num
  have hA_le : A.ergodicityCoeff ≤ 1 / 2 := by
    calc
      A.ergodicityCoeff ≤ ∑ i : Fin 3, min (A 0 i) (A 2 i) :=
        Matrix.ergodicityCoeff_le_sum_min A 0 2
      _ = 1 / 2 := by simp [A, Fin.sum_univ_three]; norm_num
  have hA_ge : 1 / 2 ≤ A.ergodicityCoeff :=
    Matrix.le_ergodicityCoeff_iff.mpr fun j k ↦ by
      fin_cases j <;> fin_cases k <;> simp [A, Fin.sum_univ_three] <;> norm_num
  have hAT_le : Aᵀ.ergodicityCoeff ≤ 1 / 3 := by
    calc
      Aᵀ.ergodicityCoeff ≤ ∑ i : Fin 3, min (Aᵀ 0 i) (Aᵀ 1 i) :=
        Matrix.ergodicityCoeff_le_sum_min Aᵀ 0 1
      _ = 1 / 3 := by simp [A, Fin.sum_univ_three]; norm_num
  have hAT_ge : 1 / 3 ≤ Aᵀ.ergodicityCoeff :=
    Matrix.le_ergodicityCoeff_iff.mpr fun j k ↦ by
      fin_cases j <;> fin_cases k <;> simp [A, Fin.sum_univ_three] <;> norm_num
  exact ⟨A, hA, le_antisymm hA_le hA_ge, le_antisymm hAT_le hAT_ge⟩

/-- **Sharpness witness for the Marshall–Olkin ergodicity-coefficient inequality:** for
`ψ(t) = t ^ 2` and `y = ![1, 0]` on `Fin 2`, equality holds both at `A` (all entries `1 / 2`,
`A.ergodicityCoeff = 1`) and at the swap permutation `P` (`P.ergodicityCoeff = 0`). -/
theorem exists_ergodicityCoeff_sq_sharp_fin2 :
    ∃ (y : Fin 2 → ℝ) (A P : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ j, 0 ≤ y j) ∧ (∑ j, y j = 1) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ 2) ∧
      A ∈ doublyStochastic ℝ (Fin 2) ∧ A.ergodicityCoeff = 1 ∧
      (∑ i, ((y ᵥ* A) i) ^ 2 =
        A.ergodicityCoeff * (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ)⁻¹) ^ 2 +
          (1 - A.ergodicityCoeff) * ∑ j, (y j) ^ 2) ∧
      P ∈ doublyStochastic ℝ (Fin 2) ∧ P.ergodicityCoeff = 0 ∧
      (∑ i, ((y ᵥ* P) i) ^ 2 =
        P.ergodicityCoeff * (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ)⁻¹) ^ 2 +
          (1 - P.ergodicityCoeff) * ∑ j, (y j) ^ 2) := by
  let y : Fin 2 → ℝ := ![1, 0]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hy₀ : ∀ j : Fin 2, 0 ≤ y j := fun j ↦ by fin_cases j <;> simp [y]
  have hy₁ : ∑ j : Fin 2, y j = 1 := by simp [y, Fin.sum_univ_two]
  have hsq : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ 2) := by
    refine ⟨convex_Icc 0 1, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 =
        a * b * (u - v) ^ 2 + (1 - (a + b)) * (a * u ^ 2 + b * v ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hid
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
  have hA : A ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [A]
    · fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [A, Fin.sum_univ_two] <;> norm_num
  have hA_erg : A.ergodicityCoeff = 1 := by
    refine le_antisymm (Matrix.ergodicityCoeff_le_one_of_mem_doublyStochastic hA) ?_
    exact Matrix.le_ergodicityCoeff_iff.mpr fun j k ↦ by
      fin_cases j <;> fin_cases k <;> simp [A, Fin.sum_univ_two] <;> norm_num
  have hP : P ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [P]
    · fin_cases i <;> simp [P, Fin.sum_univ_two]
    · fin_cases j <;> simp [P, Fin.sum_univ_two]
  have hP_erg : P.ergodicityCoeff = 0 := by
    refine le_antisymm ?_ (Matrix.ergodicityCoeff_nonneg fun i j ↦ hP.1 i j)
    calc
      P.ergodicityCoeff ≤ ∑ i : Fin 2, min (P 0 i) (P 1 i) :=
        Matrix.ergodicityCoeff_le_sum_min P 0 1
      _ = 0 := by simp [P, Fin.sum_univ_two]
  have hA_eq :
      ∑ i, ((y ᵥ* A) i) ^ 2 =
        A.ergodicityCoeff * (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ)⁻¹) ^ 2 +
          (1 - A.ergodicityCoeff) * ∑ j, (y j) ^ 2 := by
    rw [hA_erg]
    simp only [y, A, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fintype.card_fin,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    norm_num
  have hP_eq :
      ∑ i, ((y ᵥ* P) i) ^ 2 =
        P.ergodicityCoeff * (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ)⁻¹) ^ 2 +
          (1 - P.ergodicityCoeff) * ∑ j, (y j) ^ 2 := by
    rw [hP_erg]
    simp only [y, P, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fintype.card_fin,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    norm_num
  exact ⟨y, A, P, hy₀, hy₁, hsq, hA, hA_erg, hA_eq, hP, hP_erg, hP_eq⟩

/-- **Strict Birkhoff–HLP majorization witness on `Fin 3`:** `![1 / 2, 1 / 3, 1 / 6]` is
strictly majorized by `![2 / 3, 1 / 3, 0]` (not a coordinate permutation) and is realized via
left multiplication by an explicit doubly stochastic matrix. -/
theorem exists_strict_majorizedBy_mulVec_doublyStochastic_fin3 :
    ∃ (x y : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      TauCeti.MajorizedBy x y ∧ (∀ σ : Equiv.Perm (Fin 3), x ≠ y ∘ σ) ∧
      M ∈ doublyStochastic ℝ (Fin 3) ∧ x = M *ᵥ y := by
  let x : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let y : Fin 3 → ℝ := ![2 / 3, 1 / 3, 0]
  have hx_anti : Antitone x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x] <;> norm_num
  have hy_anti : Antitone y := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [y] <;> norm_num
  have hmaj : TauCeti.MajorizedBy x y := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
      TauCeti.weaklySubmajorizedBy_iff_forall_fin]
    refine ⟨fun k ↦ ?_, by simp [x, y, Fin.sum_univ_three]; norm_num⟩
    rw [TauCeti.decSort_eq_self_of_antitone hx_anti, TauCeti.decSort_eq_self_of_antitone hy_anti]
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · change ∑ i ∈ Finset.Iic (0 : Fin 3), x i ≤ ∑ i ∈ Finset.Iic (0 : Fin 3), y i
      rw [show (Finset.Iic (0 : Fin 3)) = {0} by decide]
      simp [x, y]; norm_num
    · change ∑ i ∈ Finset.Iic (1 : Fin 3), x i ≤ ∑ i ∈ Finset.Iic (1 : Fin 3), y i
      rw [show (Finset.Iic (1 : Fin 3)) = {0, 1} by decide]
      simp [x, y]; norm_num
    · change ∑ i ∈ Finset.Iic (2 : Fin 3), x i ≤ ∑ i ∈ Finset.Iic (2 : Fin 3), y i
      rw [show (Finset.Iic (2 : Fin 3)) = Finset.univ by decide]
      simp [x, y, Fin.sum_univ_three]; norm_num
    · omega
  have hnot_perm : ∀ σ : Equiv.Perm (Fin 3), x ≠ y ∘ σ := fun σ hσ ↦ by
    have hval := congr_fun hσ (σ.symm 2)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hval
    have hy2 : y 2 = 0 := by simp [y]
    have hx_pos : ∀ i : Fin 3, 0 < x i := fun i ↦ by fin_cases i <;> simp [x]
    linarith [hx_pos (σ.symm 2)]
  obtain ⟨M, hM, hxM⟩ := TauCeti.majorizedBy_iff_exists_doublyStochastic.mp hmaj
  exact ⟨x, y, M, hmaj, hnot_perm, hM, hxM⟩

end Witnesses

end Matrix
