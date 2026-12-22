/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.Subfield.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PrimeField
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Matrix.Scaling.Support

/-!
# Design-Matrix Rank Bounds, Line-Triple Packings, and Complex Embeddings

This module proves the characteristic-zero design-matrix rank bound of Dvir, Saraf, and Wigderson
(2014) in both its general non-uniform scaling-weight form and its classical `(q, k, t)`-design
matrix form, a row-dependent-codegree harmonic scaling refinement following Dvir, Garg, Oliveira,
and Solymosi (2018), together with two supporting tools used for linear Sylvester–Gallai and
locally correctable code rank bounds:

* an explicit low-codegree triple system on any finite set of size `ℓ ≥ 3` with pair codegree at
  most `2` and vertex degrees at least `max ((ℓ - 1) / 2, ℓ / 3)`; and
* a Lefschetz-type embedding showing that every finite subset of a field of characteristic zero
  lies inside a subfield admitting a ring homomorphism into `ℂ`.

## Main results

* `PaperLib.Configuration.card_sub_rank_le_of_scaling_weights`: for a complex matrix `A` and a
  support-matched nonnegative column-stochastic matrix `Q` with row sparsity `≤ q` and column-pair
  codegree `≤ t`, `card κ - A.rank ≤ t * ((q - 1) / q) * ∑ i, (∑ j, Q i j) ^ 2`.
* `PaperLib.Configuration.card_sub_rank_le_four_mul_sum_sq_of_three_sparse`: specialized
  `q = 3, t = 2` bound `card κ - A.rank ≤ 4 * ∑ j, ∑ i, Q i j ^ 2`.
* `PaperLib.Configuration.sq_le_rank_mul_card_add_of_row_codegree` and
  `PaperLib.Configuration.card_sub_rank_le_of_row_codegree`: harmonic scaling rank bound with
  row-dependent column-pair codegree `t : ι → ℝ`.
* `PaperLib.Configuration.sq_le_rank_mul_card_add_of_three_sparse_row_codegree` and
  `PaperLib.Configuration.card_sub_rank_le_of_three_sparse_row_codegree`: three-sparse (`q = 3`)
  harmonic scaling rank bound with row-dependent codegree `t : ι → ℝ`.
* `PaperLib.Configuration.rank_ge_of_designMatrix`: Dvir–Saraf–Wigderson linear rank bound
  `card κ - (q - 1) * t * card κ / k ≤ A.rank` for `(q, k, t)`-design matrices over `ℂ`.
* `PaperLib.Configuration.exists_lineTriples_of_three_le`: explicit triple system on any finite
  set of size `ℓ ≥ 3` with pair codegree `≤ 2` and vertex degree `≥ max ((ℓ - 1) / 2, ℓ / 3)`.
* `PaperLib.Configuration.exists_subfield_ringHom_complex`: every finite subset of a field of
  characteristic zero lies in a subfield embedding into `ℂ`.

## References

* Z. Dvir, S. Saraf, and A. Wigderson, *Improved rank bounds for design matrices and a new proof
  of Kelly's theorem*, *Forum of Mathematics, Sigma* 2 (2014), e4.
* Z. Dvir, A. Garg, R. Oliveira, and J. Solymosi, *Rank bounds for design matrices with block
  entries and geometric applications*, *Discrete Analysis* 2018, no. 5, 1–24.
* B. Barak, Z. Dvir, A. Yehudayoff, and A. Wigderson, *Rank bounds for design matrices with
  applications to combinatorial geometry and locally correctable codes*, in Proceedings of the
  43rd Annual ACM Symposium on Theory of Computing (STOC 2011), pp. 519–528,
  doi:10.1145/1993636.1993705; *PNAS* 110 (2013), no. 48, pp. 1625–1629,
  doi:10.1073/pnas.1208009110.
* Abhibhav Garg, Rafael Oliveira, Akash Kumar Sengupta, *Robust Radical Sylvester-Gallai Theorem
  for Quadratics*, arXiv:2203.05532 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Configuration

open scoped BigOperators Matrix Polynomial nonZeroDivisors

section DesignMatrixRank

private lemma rank_diagonal_mul_mul_diagonal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) (d₁ : ι → ℂ) (d₂ : κ → ℂ)
    (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ j, d₂ j ≠ 0) :
    (Matrix.diagonal d₁ * A * Matrix.diagonal d₂).rank = A.rank := by
  have hle₁ : (Matrix.diagonal d₁ * A * Matrix.diagonal d₂).rank ≤ A.rank := by
    calc (Matrix.diagonal d₁ * A * Matrix.diagonal d₂).rank
        ≤ (Matrix.diagonal d₁ * A).rank := Matrix.rank_mul_le_left _ _
      _ ≤ A.rank := Matrix.rank_mul_le_right _ _
  have hinv : Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) *
      (Matrix.diagonal d₁ * A * Matrix.diagonal d₂) *
      Matrix.diagonal (fun j ↦ (d₂ j)⁻¹) = A := by
    ext i j
    have h1 := hd₁ i
    have h2 := hd₂ j
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
    field_simp
  have hle₂ : A.rank ≤ (Matrix.diagonal d₁ * A * Matrix.diagonal d₂).rank := by
    nth_rw 1 [← hinv]
    calc (Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) *
          (Matrix.diagonal d₁ * A * Matrix.diagonal d₂) *
          Matrix.diagonal (fun j ↦ (d₂ j)⁻¹)).rank
        ≤ (Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) *
            (Matrix.diagonal d₁ * A * Matrix.diagonal d₂)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (Matrix.diagonal d₁ * A * Matrix.diagonal d₂).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle₁ hle₂

private lemma trace_sq_le_rank_mul_trace_mul_self {κ : Type*} [Fintype κ]
    {M : Matrix κ κ ℂ} (hM : M.IsHermitian) :
    (M.trace.re) ^ 2 ≤ (M.rank : ℝ) * (M * M).trace.re := by
  classical
  let S : Finset κ := Finset.univ.filter fun i ↦ hM.eigenvalues i ≠ 0
  have hcard : S.card = M.rank := by
    rw [hM.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have htr : M.trace.re = ∑ i ∈ S, hM.eigenvalues i := by
    rw [hM.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have htr2 : (M * M).trace.re = ∑ i ∈ S, (hM.eigenvalues i) ^ 2 := by
    have hspec := hM.spectral_theorem
    let U : Matrix κ κ ℂ := (hM.eigenvectorUnitary : Matrix κ κ ℂ)
    let D : Matrix κ κ ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
    have hM_eq : M = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
    have hUU : Uᴴ * U = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff').mp hM.eigenvectorUnitary.property
      exact h
    have hM2 : M * M = U * (D * D) * Uᴴ := by
      calc M * M = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hM_eq]
        _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr_M2 : (M * M).trace = (D * D).trace := by
      rw [hM2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    have hDD : (D * D).trace = ∑ i : κ, ((hM.eigenvalues i ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Function.comp_apply, sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (Complex.ofReal_mul (hM.eigenvalues i) (hM.eigenvalues i)).symm
    rw [htr_M2, hDD]
    simp only [Complex.re_sum, Complex.ofReal_re]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [htr, htr2, ← hcard]
  exact sq_sum_le_card_mul_sum_sq

private lemma sq_le_rank_mul_card_add_of_row_codegree_aux
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (Q : Matrix ι κ ℝ) {q : ℕ} (t : ι → ℝ)
    (hq : 1 ≤ q) (ht : ∀ i, 0 ≤ t i)
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j)
    (hQ_supp : ∀ i j, Q i j = 0 ↔ A i j = 0)
    (hQ_col : ∀ j, ∑ i, Q i j = 1)
    (hrow : ∀ i, Nat.card {j : κ // A i j ≠ 0} ≤ q)
    (hcodeg : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ i, A i j₁ ≠ 0 → A i j₂ ≠ 0 →
      (Nat.card {i' : ι // A i' j₁ ≠ 0 ∧ A i' j₂ ≠ 0} : ℝ) ≤ t i) :
    (Fintype.card κ : ℝ) ^ 2 ≤
      (A.rank : ℝ) * ((Fintype.card κ : ℝ) +
        (((q : ℝ) - 1) / (q : ℝ)) * ∑ i, t i * (∑ j, Q i j) ^ 2) := by
  classical
  let K : Matrix ι κ ℝ := Matrix.of fun i j ↦ Complex.normSq (A i j)
  let a : ι → ℝ := fun i ↦ ∑ j, Q i j
  have hK_nonneg : ∀ i j, 0 ≤ K i j := fun i j ↦ Complex.normSq_nonneg (A i j)
  have hQK : ∀ i j, Q i j = 0 ↔ K i j = 0 := fun i j ↦ by
    rw [hQ_supp i j]
    simp [K]
  have hQ_marg : Matrix.HasMarginals Q a (fun _ ↦ 1) :=
    (Matrix.hasMarginals_def Q a (fun _ ↦ 1)).2 ⟨fun _ ↦ rfl, hQ_col⟩
  obtain ⟨u, v, hu, hv, ha_eq, hb_eq⟩ :=
    (Matrix.exists_sinkhorn_scaling_iff hK_nonneg).2 ⟨Q, hQ_nonneg, hQK, hQ_marg⟩
  let d₁ : ι → ℂ := fun i ↦ (Real.sqrt (u i) : ℂ)
  let d₂ : κ → ℂ := fun j ↦ (Real.sqrt (v j) : ℂ)
  have hd₁ : ∀ i, d₁ i ≠ 0 := fun i ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hu i)).ne'
  have hd₂ : ∀ j, d₂ j ≠ 0 := fun j ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hv j)).ne'
  let B : Matrix ι κ ℂ := Matrix.diagonal d₁ * A * Matrix.diagonal d₂
  have hB_apply : ∀ i j, B i j = d₁ i * A i j * d₂ j := fun i j ↦ by
    simp [B, Matrix.mul_apply, Matrix.diagonal_apply]
  have hB_normSq : ∀ i j, Complex.normSq (B i j) = u i * K i j * v j := fun i j ↦ by
    rw [hB_apply i j, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_ofReal, Real.mul_self_sqrt (hu i).le, Real.mul_self_sqrt (hv j).le]
    rfl
  have hB_rank : B.rank = A.rank := rank_diagonal_mul_mul_diagonal A d₁ d₂ hd₁ hd₂
  let M : Matrix κ κ ℂ := Bᴴ * B
  have hM_herm : M.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hM_rank_le : M.rank ≤ A.rank := by
    rw [← hB_rank]
    exact Matrix.rank_mul_le_right Bᴴ B
  have hM_diag : ∀ j, M j j = 1 := fun j ↦ by
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    have hsum : ∑ i, (starRingEnd ℂ) (B i j) * B i j =
        ((∑ i, Complex.normSq (B i j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.mul_conj]
    rw [hsum]
    have h1 : ∑ i, Complex.normSq (B i j) = 1 := by
      simpa only [hB_normSq] using hb_eq j
    rw [h1, Complex.ofReal_one]
  have hM_tr : M.trace.re = (Fintype.card κ : ℝ) := by
    simp [Matrix.trace, hM_diag]
  have hM_tr2 : (M * M).trace.re =
      (Fintype.card κ : ℝ) +
        ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁, Complex.normSq (M j₁ j₂) := by
    have h1 : (M * M).trace = ∑ j₁ : κ, ∑ j₂ : κ, ((Complex.normSq (M j₁ j₂) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      have hsym : M j₂ j₁ = starRingEnd ℂ (M j₁ j₂) := by
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using
          (congr_fun (congr_fun hM_herm.eq j₂) j₁).symm
      rw [hsym, Complex.mul_conj]
    rw [h1]
    simp only [Complex.re_sum, Complex.ofReal_re]
    have hsplit : ∀ j₁ : κ, ∑ j₂ : κ, Complex.normSq (M j₁ j₂) =
        1 + ∑ j₂ ∈ Finset.univ.erase j₁, Complex.normSq (M j₁ j₂) := fun j₁ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), hM_diag j₁, Complex.normSq_one]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  have hoff_term : ∀ j₁ j₂ : κ, j₁ ≠ j₂ →
      Complex.normSq (M j₁ j₂) ≤
        ∑ i : ι, t i * (Complex.normSq (B i j₁) * Complex.normSq (B i j₂)) :=
    fun j₁ j₂ hne ↦ by
      let S : Finset ι := Finset.univ.filter fun i ↦ A i j₁ ≠ 0 ∧ A i j₂ ≠ 0
      have hM_eq : M j₁ j₂ = ∑ i ∈ S, starRingEnd ℂ (B i j₁) * B i j₂ := by
        simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hi
        rcases hi with h0 | h0
        · simp [hB_apply i j₁, h0]
        · simp [hB_apply i j₂, h0]
      have hnorm : Complex.normSq (M j₁ j₂) = ‖M j₁ j₂‖ ^ 2 := Complex.normSq_eq_norm_sq _
      rw [hnorm, hM_eq]
      have htri : ‖∑ i ∈ S, starRingEnd ℂ (B i j₁) * B i j₂‖ ≤
          ∑ i ∈ S, ‖starRingEnd ℂ (B i j₁) * B i j₂‖ := norm_sum_le _ _
      have hsq1 : ‖∑ i ∈ S, starRingEnd ℂ (B i j₁) * B i j₂‖ ^ 2 ≤
          (∑ i ∈ S, ‖starRingEnd ℂ (B i j₁) * B i j₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs : (∑ i ∈ S, ‖starRingEnd ℂ (B i j₁) * B i j₂‖) ^ 2 ≤
          (S.card : ℝ) * ∑ i ∈ S, ‖starRingEnd ℂ (B i j₁) * B i j₂‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hterm1 : (S.card : ℝ) * ∑ i ∈ S, ‖starRingEnd ℂ (B i j₁) * B i j₂‖ ^ 2 ≤
          ∑ i ∈ S, t i * (Complex.normSq (B i j₁) * Complex.normSq (B i j₂)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hnc : Nat.card {i' : ι // A i' j₁ ≠ 0 ∧ A i' j₂ ≠ 0} = S.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hScard : (S.card : ℝ) ≤ t i := by
          rw [← hnc]
          exact hcodeg j₁ j₂ hne i hi.1 hi.2
        have hsq_eq : ‖starRingEnd ℂ (B i j₁) * B i j₂‖ ^ 2 =
            Complex.normSq (B i j₁) * Complex.normSq (B i j₂) := by
          rw [norm_mul, Complex.norm_conj, mul_pow, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq]
        rw [hsq_eq]
        exact mul_le_mul_of_nonneg_right hScard
          (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      have hterm2 : ∑ i ∈ S, t i * (Complex.normSq (B i j₁) * Complex.normSq (B i j₂)) ≤
          ∑ i : ι, t i * (Complex.normSq (B i j₁) * Complex.normSq (B i j₂)) :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦
          mul_nonneg (ht i) (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      exact (hsq1.trans hcs).trans (hterm1.trans hterm2)
  have hoff_sum : ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁, Complex.normSq (M j₁ j₂) ≤
      (((q : ℝ) - 1) / (q : ℝ)) * ∑ i : ι, t i * a i ^ 2 := by
    have hstep1 : ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁, Complex.normSq (M j₁ j₂) ≤
        ∑ i : ι, t i * ((a i) ^ 2 - ∑ j : κ, (Complex.normSq (B i j)) ^ 2) := by
      calc ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁, Complex.normSq (M j₁ j₂)
          ≤ ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁,
              ∑ i : ι, t i * (Complex.normSq (B i j₁) * Complex.normSq (B i j₂)) := by
            refine Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ hj₂ ↦ ?_
            exact hoff_term j₁ j₂ (Finset.ne_of_mem_erase hj₂).symm
        _ = ∑ i : ι, ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁,
              t i * (Complex.normSq (B i j₁) * Complex.normSq (B i j₂)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
        _ = ∑ i : ι, t i * ((a i) ^ 2 - ∑ j : κ, (Complex.normSq (B i j)) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hpull : ∀ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁,
                t i * (Complex.normSq (B i j₁) * Complex.normSq (B i j₂)) =
                t i * ∑ j₂ ∈ Finset.univ.erase j₁,
                  Complex.normSq (B i j₁) * Complex.normSq (B i j₂) :=
              fun _ ↦ (Finset.mul_sum _ _ _).symm
            simp_rw [hpull]
            rw [← Finset.mul_sum]
            congr 1
            have hrow_sum : ∑ j : κ, Complex.normSq (B i j) = a i := by
              simpa only [hB_normSq] using ha_eq i
            have hsq : (a i) ^ 2 = ∑ j₁ : κ, ∑ j₂ : κ,
                Complex.normSq (B i j₁) * Complex.normSq (B i j₂) := by
              rw [← hrow_sum, sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum _ _ _
            have hsplit : ∑ j₁ : κ, ∑ j₂ : κ,
                Complex.normSq (B i j₁) * Complex.normSq (B i j₂) =
                (∑ j₁ : κ, (Complex.normSq (B i j₁)) ^ 2) +
                ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁,
                  Complex.normSq (B i j₁) * Complex.normSq (B i j₂) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), sq]
            linarith
    have hrow_bound : ∀ i : ι,
        (a i) ^ 2 - ∑ j : κ, (Complex.normSq (B i j)) ^ 2 ≤
          (((q : ℝ) - 1) / (q : ℝ)) * (a i) ^ 2 := fun i ↦ by
      let R : Finset κ := Finset.univ.filter fun j ↦ A i j ≠ 0
      have hRcard : (R.card : ℝ) ≤ (q : ℝ) := by
        have hnc : Nat.card {j : κ // A i j ≠ 0} = R.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [← hnc]
        exact_mod_cast hrow i
      have hai : a i = ∑ j ∈ R, Complex.normSq (B i j) := by
        have hrow_sum : ∑ j : κ, Complex.normSq (B i j) = a i := by
          simpa only [hB_normSq] using ha_eq i
        rw [← hrow_sum]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        simp [hB_apply i j, hj]
      have hcs : (a i) ^ 2 ≤ (R.card : ℝ) * ∑ j ∈ R, (Complex.normSq (B i j)) ^ 2 := by
        rw [hai]
        exact sq_sum_le_card_mul_sum_sq
      have hcs2 : (a i) ^ 2 ≤ (q : ℝ) * ∑ j : κ, (Complex.normSq (B i j)) ^ 2 := by
        have hsub : ∑ j ∈ R, (Complex.normSq (B i j)) ^ 2 ≤
            ∑ j : κ, (Complex.normSq (B i j)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
        exact hcs.trans (mul_le_mul hRcard hsub
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg q))
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hdiv : (a i) ^ 2 / (q : ℝ) ≤ ∑ j : κ, (Complex.normSq (B i j)) ^ 2 :=
        (div_le_iff₀ hq_pos).mpr (by linarith)
      have heq : (((q : ℝ) - 1) / (q : ℝ)) * (a i) ^ 2 = (a i) ^ 2 - (a i) ^ 2 / (q : ℝ) := by
        field_simp
      rw [heq]
      linarith
    calc ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁, Complex.normSq (M j₁ j₂)
        ≤ ∑ i : ι, t i * ((a i) ^ 2 - ∑ j : κ, (Complex.normSq (B i j)) ^ 2) := hstep1
      _ ≤ ∑ i : ι, t i * ((((q : ℝ) - 1) / (q : ℝ)) * (a i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_bound i) (ht i)
      _ = (((q : ℝ) - 1) / (q : ℝ)) * ∑ i : ι, t i * (a i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hspec_ineq := trace_sq_le_rank_mul_trace_mul_self hM_herm
  rw [hM_tr, hM_tr2] at hspec_ineq
  set S_off := ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁, Complex.normSq (M j₁ j₂)
  have hS_nn : 0 ≤ S_off := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hspec_ineq' : (Fintype.card κ : ℝ) ^ 2 ≤
      (A.rank : ℝ) * ((Fintype.card κ : ℝ) + S_off) := by
    have hM_le : (M.rank : ℝ) ≤ (A.rank : ℝ) := by exact_mod_cast hM_rank_le
    have hnn : 0 ≤ (Fintype.card κ : ℝ) + S_off := add_nonneg (Nat.cast_nonneg _) hS_nn
    exact hspec_ineq.trans (mul_le_mul_of_nonneg_right hM_le hnn)
  exact hspec_ineq'.trans (mul_le_mul_of_nonneg_left (add_le_add_right hoff_sum _)
    (Nat.cast_nonneg _))

/-- **Master non-uniform design-matrix rank bound** (Dvir–Saraf–Wigderson 2014):
for any complex matrix `A : Matrix ι κ ℂ` and any support-matched nonnegative column-stochastic
matrix `Q : Matrix ι κ ℝ`, if every row of `A` has at most `q ≥ 1` nonzero entries and every pair
of distinct columns shares at most `t ≥ 0` common nonzero rows, then
`card κ - A.rank ≤ t * ((q - 1) / q) * ∑ i, (∑ j, Q i j) ^ 2`. -/
theorem card_sub_rank_le_of_scaling_weights
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (Q : Matrix ι κ ℝ) {q : ℕ} {t : ℝ}
    (hq : 1 ≤ q) (ht : 0 ≤ t)
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j)
    (hQ_supp : ∀ i j, Q i j = 0 ↔ A i j = 0)
    (hQ_col : ∀ j, ∑ i, Q i j = 1)
    (hrow : ∀ i, Nat.card {j : κ // A i j ≠ 0} ≤ q)
    (hcodeg : ∀ j₁ j₂, j₁ ≠ j₂ →
      (Nat.card {i : ι // A i j₁ ≠ 0 ∧ A i j₂ ≠ 0} : ℝ) ≤ t) :
    (Fintype.card κ : ℝ) - (A.rank : ℝ) ≤
      t * (((q : ℝ) - 1) / (q : ℝ)) * ∑ i, (∑ j, Q i j) ^ 2 := by
  have hsq := sq_le_rank_mul_card_add_of_row_codegree_aux A Q (fun _ ↦ t) hq (fun _ ↦ ht)
    hQ_nonneg hQ_supp hQ_col hrow (fun j₁ j₂ hne _ _ _ ↦ hcodeg j₁ j₂ hne)
  have hE_eq : (((q : ℝ) - 1) / (q : ℝ)) * ∑ i : ι, t * (∑ j : κ, Q i j) ^ 2 =
      t * (((q : ℝ) - 1) / (q : ℝ)) * ∑ i : ι, (∑ j : κ, Q i j) ^ 2 := by
    rw [← Finset.mul_sum]
    ring
  rw [hE_eq] at hsq
  set E : ℝ := t * (((q : ℝ) - 1) / (q : ℝ)) * ∑ i : ι, (∑ j : κ, Q i j) ^ 2
  have hq_nn : 0 ≤ ((q : ℝ) - 1) / (q : ℝ) := by
    apply div_nonneg
    · have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    · exact Nat.cast_nonneg q
  have hE_nn : 0 ≤ E := mul_nonneg (mul_nonneg ht hq_nn) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
  · have hr0 : A.rank = 0 := Nat.eq_zero_of_le_zero (by simpa [h0] using A.rank_le_card_width)
    rw [h0, hr0]
    simpa using hE_nn
  · have hk_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hpos
    have hr_le : (A.rank : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast A.rank_le_card_width
    have hmul : (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - (A.rank : ℝ)) ≤
        (Fintype.card κ : ℝ) * E := by
      have h1 : (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - (A.rank : ℝ)) ≤
          (A.rank : ℝ) * E := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hr_le hE_nn)
    exact le_of_mul_le_mul_left hmul hk_pos

private lemma row_sum_sq_le_card_mul_sum_sq
    {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (Q : Matrix ι κ ℝ) {q : ℕ}
    (hQ_supp : ∀ i j, Q i j = 0 ↔ A i j = 0)
    (hrow : ∀ i, Nat.card {j : κ // A i j ≠ 0} ≤ q) (i : ι) :
    (∑ j, Q i j) ^ 2 ≤ (q : ℝ) * ∑ j, Q i j ^ 2 := by
  classical
  let R : Finset κ := Finset.univ.filter fun j ↦ A i j ≠ 0
  have hRcard : (R.card : ℝ) ≤ (q : ℝ) := by
    have hnc : Nat.card {j : κ // A i j ≠ 0} = R.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hnc]
    exact_mod_cast hrow i
  have hsum_eq : ∑ j, Q i j = ∑ j ∈ R, Q i j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact (hQ_supp i j).2 hj
  rw [hsum_eq]
  have hcs : (∑ j ∈ R, Q i j) ^ 2 ≤ (R.card : ℝ) * ∑ j ∈ R, Q i j ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsub : ∑ j ∈ R, Q i j ^ 2 ≤ ∑ j, Q i j ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  exact hcs.trans (mul_le_mul hRcard hsub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg q))

/-- Specialized `q = 3, t = 2` non-uniform design-matrix rank bound:
if every row of `A` has at most `3` nonzero entries, every pair of distinct columns shares at most
`2` common nonzero rows, and `Q` is nonnegative column-stochastic with the same support as `A`,
then `card κ - A.rank ≤ 4 * ∑ j, ∑ i, Q i j ^ 2`. -/
theorem card_sub_rank_le_four_mul_sum_sq_of_three_sparse
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (Q : Matrix ι κ ℝ)
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j)
    (hQ_supp : ∀ i j, Q i j = 0 ↔ A i j = 0)
    (hQ_col : ∀ j, ∑ i, Q i j = 1)
    (hrow : ∀ i, Nat.card {j : κ // A i j ≠ 0} ≤ 3)
    (hcodeg : ∀ j₁ j₂, j₁ ≠ j₂ →
      Nat.card {i : ι // A i j₁ ≠ 0 ∧ A i j₂ ≠ 0} ≤ 2) :
    (Fintype.card κ : ℝ) - (A.rank : ℝ) ≤ 4 * ∑ j, ∑ i, Q i j ^ 2 := by
  classical
  have hbase := card_sub_rank_le_of_scaling_weights A Q (q := 3) (t := 2) (by omega)
    (by norm_num) hQ_nonneg hQ_supp hQ_col hrow (fun j₁ j₂ hne ↦ by exact_mod_cast hcodeg j₁ j₂ hne)
  have hrow_cs : ∀ i : ι, (∑ j, Q i j) ^ 2 ≤ 3 * ∑ j, Q i j ^ 2 := fun i ↦ by
    simpa using row_sum_sq_le_card_mul_sum_sq A Q hQ_supp hrow i
  calc (Fintype.card κ : ℝ) - (A.rank : ℝ)
      ≤ 2 * (((3 : ℕ) - 1 : ℝ) / (3 : ℕ)) * ∑ i, (∑ j, Q i j) ^ 2 := hbase
    _ ≤ 2 * (((3 : ℕ) - 1 : ℝ) / (3 : ℕ)) * ∑ i, (3 * ∑ j, Q i j ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow_cs i) ?_
        norm_num
    _ = 4 * ∑ j, ∑ i, Q i j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        push_cast
        ring

/-- **Row-dependent-codegree harmonic scaling rank bound** (Dvir–Garg–Oliveira–Solymosi 2018):
if `Q` is nonnegative column-stochastic with the same zero pattern as `A`, every row of `A` has
at most `q ≥ 1` nonzero entries, and every pair of distinct columns `j₁ ≠ j₂` appearing together in
row `i` shares at most `t i ≥ 0` common nonzero rows, then
`(card κ)^2 ≤ A.rank * (card κ + ((q - 1) / q) * ∑ i, t i * (∑ j, Q i j)^2)`. -/
theorem sq_le_rank_mul_card_add_of_row_codegree
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (Q : Matrix ι κ ℝ) {q : ℕ} (t : ι → ℝ)
    (hq : 1 ≤ q) (ht : ∀ i, 0 ≤ t i)
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j)
    (hQ_supp : ∀ i j, Q i j = 0 ↔ A i j = 0)
    (hQ_col : ∀ j, ∑ i, Q i j = 1)
    (hrow : ∀ i, Nat.card {j : κ // A i j ≠ 0} ≤ q)
    (hcodeg : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ i, A i j₁ ≠ 0 → A i j₂ ≠ 0 →
      (Nat.card {i' : ι // A i' j₁ ≠ 0 ∧ A i' j₂ ≠ 0} : ℝ) ≤ t i) :
    (Fintype.card κ : ℝ) ^ 2 ≤
      (A.rank : ℝ) * ((Fintype.card κ : ℝ) +
        (((q : ℝ) - 1) / (q : ℝ)) * ∑ i, t i * (∑ j, Q i j) ^ 2) :=
  sq_le_rank_mul_card_add_of_row_codegree_aux A Q t hq ht hQ_nonneg hQ_supp hQ_col hrow hcodeg

/-- Harmonic rank-deficit consequence of `sq_le_rank_mul_card_add_of_row_codegree`:
whenever `0 < card κ + E`, `card κ - A.rank ≤ card κ * E / (card κ + E) ≤ E`. -/
theorem card_sub_rank_le_of_row_codegree
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (Q : Matrix ι κ ℝ) {q : ℕ} (t : ι → ℝ)
    (hq : 1 ≤ q) (ht : ∀ i, 0 ≤ t i)
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j)
    (hQ_supp : ∀ i j, Q i j = 0 ↔ A i j = 0)
    (hQ_col : ∀ j, ∑ i, Q i j = 1)
    (hrow : ∀ i, Nat.card {j : κ // A i j ≠ 0} ≤ q)
    (hcodeg : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ i, A i j₁ ≠ 0 → A i j₂ ≠ 0 →
      (Nat.card {i' : ι // A i' j₁ ≠ 0 ∧ A i' j₂ ≠ 0} : ℝ) ≤ t i)
    (hpos : 0 < (Fintype.card κ : ℝ) +
      (((q : ℝ) - 1) / (q : ℝ)) * ∑ i, t i * (∑ j, Q i j) ^ 2) :
    let E : ℝ := (((q : ℝ) - 1) / (q : ℝ)) * ∑ i, t i * (∑ j, Q i j) ^ 2
    (Fintype.card κ : ℝ) - (A.rank : ℝ) ≤ (Fintype.card κ : ℝ) * E / ((Fintype.card κ : ℝ) + E) ∧
      (Fintype.card κ : ℝ) * E / ((Fintype.card κ : ℝ) + E) ≤ E := by
  intro E
  have hsq := sq_le_rank_mul_card_add_of_row_codegree
    A Q t hq ht hQ_nonneg hQ_supp hQ_col hrow hcodeg
  have hq_nn : 0 ≤ ((q : ℝ) - 1) / (q : ℝ) := by
    apply div_nonneg
    · have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    · exact Nat.cast_nonneg q
  have hE_nn : 0 ≤ E := mul_nonneg hq_nn (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (ht i) (sq_nonneg _))
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]

/-- Three-sparse (`q = 3`) row-dependent-codegree harmonic rank bound:
if every row of `A` has at most `3` nonzero entries and every common pair in row `i` shares at
most `t i ≥ 0` common nonzero rows, then
`(card κ)^2 ≤ A.rank * (card κ + 2 * ∑ i, t i * ∑ j, Q i j ^ 2)`. -/
theorem sq_le_rank_mul_card_add_of_three_sparse_row_codegree
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (Q : Matrix ι κ ℝ) (t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i)
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j)
    (hQ_supp : ∀ i j, Q i j = 0 ↔ A i j = 0)
    (hQ_col : ∀ j, ∑ i, Q i j = 1)
    (hrow : ∀ i, Nat.card {j : κ // A i j ≠ 0} ≤ 3)
    (hcodeg : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ i, A i j₁ ≠ 0 → A i j₂ ≠ 0 →
      (Nat.card {i' : ι // A i' j₁ ≠ 0 ∧ A i' j₂ ≠ 0} : ℝ) ≤ t i) :
    (Fintype.card κ : ℝ) ^ 2 ≤
      (A.rank : ℝ) * ((Fintype.card κ : ℝ) + 2 * ∑ i, t i * ∑ j, Q i j ^ 2) := by
  classical
  have hsq := sq_le_rank_mul_card_add_of_row_codegree A Q t (q := 3) (by omega) ht hQ_nonneg
    hQ_supp hQ_col hrow hcodeg
  have hrow_cs : ∀ i : ι, (∑ j, Q i j) ^ 2 ≤ 3 * ∑ j, Q i j ^ 2 := fun i ↦ by
    simpa using row_sum_sq_le_card_mul_sum_sq A Q hQ_supp hrow i
  have hE_le : (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) * ∑ i, t i * (∑ j, Q i j) ^ 2 ≤
      2 * ∑ i, t i * ∑ j, Q i j ^ 2 := by
    calc (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) * ∑ i, t i * (∑ j, Q i j) ^ 2
        ≤ (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) * ∑ i, t i * (3 * ∑ j, Q i j ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left (hrow_cs i) (ht i)
      _ = 2 * ∑ i, t i * ∑ j, Q i j ^ 2 := by
          have h3 : (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) * 3 = 2 := by norm_num
          have hpull : ∑ i, t i * (3 * ∑ j, Q i j ^ 2) = 3 * ∑ i, t i * ∑ j, Q i j ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hpull, ← mul_assoc, h3]
  exact hsq.trans (mul_le_mul_of_nonneg_left (add_le_add_right hE_le _) (Nat.cast_nonneg _))

/-- Harmonic rank-deficit consequence of `sq_le_rank_mul_card_add_of_three_sparse_row_codegree`:
whenever `0 < card κ + E₃` with `E₃ = 2 * ∑ i, t i * ∑ j, Q i j ^ 2`,
`card κ - A.rank ≤ card κ * E₃ / (card κ + E₃) ≤ E₃`. -/
theorem card_sub_rank_le_of_three_sparse_row_codegree
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (Q : Matrix ι κ ℝ) (t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i)
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j)
    (hQ_supp : ∀ i j, Q i j = 0 ↔ A i j = 0)
    (hQ_col : ∀ j, ∑ i, Q i j = 1)
    (hrow : ∀ i, Nat.card {j : κ // A i j ≠ 0} ≤ 3)
    (hcodeg : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ i, A i j₁ ≠ 0 → A i j₂ ≠ 0 →
      (Nat.card {i' : ι // A i' j₁ ≠ 0 ∧ A i' j₂ ≠ 0} : ℝ) ≤ t i)
    (hpos : 0 < (Fintype.card κ : ℝ) + 2 * ∑ i, t i * ∑ j, Q i j ^ 2) :
    let E₃ : ℝ := 2 * ∑ i, t i * ∑ j, Q i j ^ 2
    (Fintype.card κ : ℝ) - (A.rank : ℝ) ≤ (Fintype.card κ : ℝ) * E₃ / ((Fintype.card κ : ℝ) + E₃) ∧
      (Fintype.card κ : ℝ) * E₃ / ((Fintype.card κ : ℝ) + E₃) ≤ E₃ := by
  intro E₃
  have hsq := sq_le_rank_mul_card_add_of_three_sparse_row_codegree A Q t ht hQ_nonneg hQ_supp
    hQ_col hrow hcodeg
  have hE₃_nn : 0 ≤ E₃ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (ht i) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]

/-- **Dvir–Saraf–Wigderson rank bound for `(q, k, t)`-design matrices**:
every `(q, k, t)`-design matrix `A : Matrix ι κ ℂ` (`q ≥ 1`, `k > 0`, `t ≥ 0`) satisfies
`card κ - (q - 1) * t * card κ / k ≤ A.rank`. -/
theorem rank_ge_of_designMatrix
    {ι κ : Type*} [Finite ι] [Fintype κ]
    (A : Matrix ι κ ℂ) {q : ℕ} {k t : ℝ}
    (hq : 1 ≤ q) (hk : 0 < k) (ht : 0 ≤ t)
    (hrow : ∀ i, Nat.card {j : κ // A i j ≠ 0} ≤ q)
    (hcol : ∀ j, k ≤ (Nat.card {i : ι // A i j ≠ 0} : ℝ))
    (hcodeg : ∀ j₁ j₂, j₁ ≠ j₂ →
      (Nat.card {i : ι // A i j₁ ≠ 0 ∧ A i j₂ ≠ 0} : ℝ) ≤ t) :
    (Fintype.card κ : ℝ) - ((q : ℝ) - 1) * t * (Fintype.card κ : ℝ) / k ≤ (A.rank : ℝ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let d : κ → ℕ := fun j ↦ Nat.card {i : ι // A i j ≠ 0}
  have hd_pos : ∀ j, (0 : ℝ) < (d j : ℝ) := fun j ↦ lt_of_lt_of_le hk (hcol j)
  let Q : Matrix ι κ ℝ := Matrix.of fun i j ↦ if A i j ≠ 0 then ((d j : ℝ))⁻¹ else 0
  have hQ_nonneg : ∀ i j, 0 ≤ Q i j := fun i j ↦ by
    dsimp only [Q, Matrix.of_apply]
    split_ifs
    · exact inv_nonneg.mpr (hd_pos j).le
    · exact le_rfl
  have hQ_supp : ∀ i j, Q i j = 0 ↔ A i j = 0 := fun i j ↦ by
    dsimp only [Q, Matrix.of_apply]
    split_ifs with h
    · exact ⟨fun hinv ↦ absurd hinv (inv_ne_zero (hd_pos j).ne'), fun h0 ↦ absurd h0 h⟩
    · exact ⟨fun _ ↦ not_not.mp h, fun _ ↦ rfl⟩
  have hQ_col : ∀ j, ∑ i, Q i j = 1 := fun j ↦ by
    let C : Finset ι := Finset.univ.filter fun i ↦ A i j ≠ 0
    have hCcard : C.card = d j := by
      dsimp only [d, C]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum : ∑ i, Q i j = ∑ _i ∈ C, ((d j : ℝ))⁻¹ := by
      have h0 : ∑ i, Q i j = ∑ i ∈ C, Q i j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        simp [Q, hi]
      rw [h0]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [Q, hi]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hCcard]
    exact mul_inv_cancel₀ (hd_pos j).ne'
  have hbase := card_sub_rank_le_of_scaling_weights A Q hq ht hQ_nonneg hQ_supp hQ_col hrow hcodeg
  have hrow_cs : ∀ i : ι, (∑ j, Q i j) ^ 2 ≤ (q : ℝ) * ∑ j, Q i j ^ 2 :=
    row_sum_sq_le_card_mul_sum_sq A Q hQ_supp hrow
  have hcol_sq : ∀ j : κ, ∑ i, Q i j ^ 2 ≤ k⁻¹ := fun j ↦ by
    let C : Finset ι := Finset.univ.filter fun i ↦ A i j ≠ 0
    have hCcard : C.card = d j := by
      dsimp only [d, C]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum : ∑ i, Q i j ^ 2 = ∑ _i ∈ C, (((d j : ℝ))⁻¹) ^ 2 := by
      have h0 : ∑ i, Q i j ^ 2 = ∑ i ∈ C, Q i j ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        simp [Q, hi]
      rw [h0]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [Q, hi]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hCcard]
    have hsimp : (d j : ℝ) * ((d j : ℝ)⁻¹) ^ 2 = (d j : ℝ)⁻¹ := by
      have hne := (hd_pos j).ne'
      field_simp
    rw [hsimp]
    exact inv_anti₀ hk (hcol j)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_nn : 0 ≤ ((q : ℝ) - 1) / (q : ℝ) := by
    apply div_nonneg
    · have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    · exact hq_pos.le
  have hsum_bound : t * (((q : ℝ) - 1) / (q : ℝ)) * ∑ i, (∑ j, Q i j) ^ 2 ≤
      ((q : ℝ) - 1) * t * (Fintype.card κ : ℝ) / k := by
    calc t * (((q : ℝ) - 1) / (q : ℝ)) * ∑ i, (∑ j, Q i j) ^ 2
        ≤ t * (((q : ℝ) - 1) / (q : ℝ)) * ∑ i, ((q : ℝ) * ∑ j, Q i j ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow_cs i)
            (mul_nonneg ht hq_nn)
      _ = ((q : ℝ) - 1) * t * ∑ j, ∑ i, Q i j ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hqne := hq_pos.ne'
          field_simp
      _ ≤ ((q : ℝ) - 1) * t * ∑ _j : κ, k⁻¹ := by
          have hq1 : 0 ≤ (q : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            linarith
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcol_sq j)
            (mul_nonneg hq1 ht)
      _ = ((q : ℝ) - 1) * t * (Fintype.card κ : ℝ) / k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
          ring
  linarith

end DesignMatrixRank

section LineTriplePacking

private lemma card_two_mul_eq_zmod_add (ℓ : ℕ) [NeZero ℓ] (x : ZMod ℓ) :
    (Finset.univ.filter (fun y : ZMod ℓ ↦ (2 : ZMod ℓ) * y = -x)).card +
    (Finset.univ.filter (fun y : ZMod ℓ ↦ (2 : ZMod ℓ) * y = (1 : ZMod ℓ) - x)).card ≤ 2 := by
  have hsub : ∀ a : ZMod ℓ,
      (Finset.univ.filter (fun y : ZMod ℓ ↦ (2 : ZMod ℓ) * y = a)).card ≤
      (Finset.univ.filter (fun z : ZMod ℓ ↦ (2 : ZMod ℓ) * z = 0)).card := fun a ↦ by
    by_cases hne : (Finset.univ.filter (fun y : ZMod ℓ ↦ (2 : ZMod ℓ) * y = a)).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₀
      refine Finset.card_le_card_of_injOn (fun y ↦ y - y₀) ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [mul_sub, hy, hy₀, sub_self]
      · intro y₁ _ y₂ _ heq
        exact sub_left_inj.mp heq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hℓpos : 0 < ℓ := NeZero.pos ℓ
  by_cases heven : Even ℓ
  · obtain ⟨k, hk⟩ := heven
    have hk_pos : 0 < k := by omega
    have hker : (Finset.univ.filter (fun z : ZMod ℓ ↦ (2 : ZMod ℓ) * z = 0)).card ≤ 2 := by
      have hsub_pair : Finset.univ.filter (fun z : ZMod ℓ ↦ (2 : ZMod ℓ) * z = 0) ⊆
          {(0 : ZMod ℓ), (k : ZMod ℓ)} := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hval : (2 * z.val) % ℓ = 0 := by
          have h1 : ((2 * z.val : ℕ) : ZMod ℓ) = 0 := by
            push_cast
            simpa [ZMod.natCast_zmod_val] using hz
          exact (ZMod.natCast_eq_zero_iff (2 * z.val) ℓ).mp h1 |> Nat.mod_eq_zero_of_dvd
        have hzlt : z.val < ℓ := ZMod.val_lt z
        have hdvd : ℓ ∣ 2 * z.val := Nat.dvd_of_mod_eq_zero hval
        rcases hdvd with ⟨m, hm⟩
        have hm_lt : m < 2 := by nlinarith
        simp only [Finset.mem_insert, Finset.mem_singleton]
        interval_cases m
        · left
          have hv0 : z.val = 0 := by omega
          exact (ZMod.val_eq_zero z).mp hv0
        · right
          have hvk : z.val = k := by omega
          rw [← ZMod.natCast_zmod_val z, hvk]
      exact (Finset.card_le_card hsub_pair).trans (Finset.card_le_two)
    -- Among `-x` and `1 - x`, one has odd `.val`, so `2 * y = a` has no solution for it.
    have hparity : ∀ a : ZMod ℓ, a.val % 2 = 1 →
        (Finset.univ.filter (fun y : ZMod ℓ ↦ (2 : ZMod ℓ) * y = a)).card = 0 := fun a hodd ↦ by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      have h1 : ((2 * y.val : ℕ) : ZMod ℓ) = (a.val : ZMod ℓ) := by
        push_cast
        simpa [ZMod.natCast_zmod_val] using hy
      have hmod : (2 * y.val) % ℓ = a.val % ℓ := by
        have h2 := congr_arg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast] at h2
        exact h2
      have halt : a.val % ℓ = a.val := Nat.mod_eq_of_lt (ZMod.val_lt a)
      rw [halt] at hmod
      have h2dvd : 2 ∣ a.val := by
        rw [← hmod]
        have h2ℓ : 2 ∣ ℓ := ⟨k, by omega⟩
        exact Nat.dvd_mod_iff h2ℓ |>.mpr ⟨y.val, rfl⟩
      omega
    have hdiff_parity : (-x).val % 2 = 1 ∨ ((1 : ZMod ℓ) - x).val % 2 = 1 := by
      have h1x : (1 : ZMod ℓ) - x = (-x) + 1 := by ring
      rw [h1x]
      have hval_add : ((-x) + (1 : ZMod ℓ)).val = ((-x).val + (1 : ZMod ℓ).val) % ℓ :=
        ZMod.val_add (-x) 1
      have h1val : (1 : ZMod ℓ).val = 1 := ZMod.val_one_eq_one_mod ℓ |> fun h ↦ by
        rw [h]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1val] at hval_add
      have hlt : (-x).val < ℓ := ZMod.val_lt (-x)
      by_cases htop : (-x).val + 1 = ℓ
      · left; omega
      · have hmod : ((-x).val + 1) % ℓ = (-x).val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hval_add
        omega
    rcases hdiff_parity with hodd | hodd
    · rw [hparity (-x) hodd, zero_add]
      exact (hsub ((1 : ZMod ℓ) - x)).trans hker
    · rw [hparity ((1 : ZMod ℓ) - x) hodd, add_zero]
      exact (hsub (-x)).trans hker
  · -- `ℓ` is odd: `2 * z = 0` in `ZMod ℓ` implies `z = 0`.
    have hker : (Finset.univ.filter (fun z : ZMod ℓ ↦ (2 : ZMod ℓ) * z = 0)).card ≤ 1 := by
      have hsub_zero : Finset.univ.filter (fun z : ZMod ℓ ↦ (2 : ZMod ℓ) * z = 0) ⊆
          {(0 : ZMod ℓ)} := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have h1 : ((2 * z.val : ℕ) : ZMod ℓ) = 0 := by
          push_cast
          simpa [ZMod.natCast_zmod_val] using hz
        have hdvd : ℓ ∣ 2 * z.val := (ZMod.natCast_eq_zero_iff (2 * z.val) ℓ).mp h1
        have hcop : Nat.Coprime ℓ 2 := by
          rw [Nat.coprime_two_right]
          exact Nat.not_even_iff_odd.mp heven
        have hdvd' : ℓ ∣ z.val := hcop.dvd_of_dvd_mul_left hdvd
        have hzlt : z.val < ℓ := ZMod.val_lt z
        have hv0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hzlt
        simp [(ZMod.val_eq_zero z).mp hv0]
      exact (Finset.card_le_card hsub_zero).trans (by simp)
    have h1 := (hsub (-x)).trans hker
    have h2 := (hsub ((1 : ZMod ℓ) - x)).trans hker
    omega

private lemma exists_lineTriples_zmod {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    ∃ (ι : Type) (_ : Fintype ι) (T : ι → Finset (ZMod ℓ)),
      (∀ r, (T r).card = 3) ∧
      (∀ x y : ZMod ℓ, x ≠ y → Nat.card {r : ι // x ∈ T r ∧ y ∈ T r} ≤ 2) ∧
      (∀ x : ZMod ℓ, ℓ - 3 ≤ Nat.card {r : ι // x ∈ T r}) := by
  have : NeZero ℓ := ⟨by omega⟩
  let Row := {p : Fin 2 × Finset (ZMod ℓ) // p.2.card = 3 ∧ ∑ a ∈ p.2, a = (p.1.val : ZMod ℓ)}
  refine ⟨Row, inferInstance, fun r ↦ r.val.2, fun r ↦ r.property.1, ?_, ?_⟩
  · intro x y hxy
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let f : {r : Row // x ∈ r.val.2 ∧ y ∈ r.val.2} → Fin 2 := fun r ↦ r.val.val.1
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ heq
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext heq ?_
      have hset : ∀ r : Row, x ∈ r.val.2 → y ∈ r.val.2 →
          r.val.2 = {x, y, (r.val.1.val : ZMod ℓ) - x - y} := fun r hx hy ↦ by
        have hpair : ({x, y} : Finset (ZMod ℓ)) ⊆ r.val.2 := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        have hcard_sdiff : (r.val.2 \ {x, y}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hpair, r.property.1, Finset.card_pair hxy]
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
        have hdisj : Disjoint {x, y} ({z} : Finset (ZMod ℓ)) := by
          rw [← hz_eq]
          exact Finset.disjoint_sdiff
        have hr_eq : r.val.2 = {x, y, z} := by
          have hu := Finset.union_sdiff_of_subset hpair
          rw [hz_eq] at hu
          ext a
          rw [← hu]
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        have hzx : z ≠ x := fun h ↦ by
          have := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x {y})
          exact this (by simp [h])
        have hzy : z ≠ y := fun h ↦ by
          have := Finset.disjoint_left.mp hdisj
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          exact this (by simp [h])
        have hsum : ∑ a ∈ r.val.2, a = x + y + z := by
          rw [hr_eq, Finset.sum_insert (by simp [hxy, hzx.symm]),
            Finset.sum_insert (by simp [hzy.symm]), Finset.sum_singleton]
          ring
        have hz_val : z = (r.val.1.val : ZMod ℓ) - x - y := by
          have h := r.property.2
          rw [hsum] at h
          linear_combination h
        rw [hr_eq, hz_val]
      have heq' : r₁.val.val.1 = r₂.val.val.1 := heq
      rw [hset r₁.val r₁.property.1 r₁.property.2, hset r₂.val r₂.property.1 r₂.property.2, heq']
    have hle := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_subtype] using hle
  · intro x
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    -- Count ordered valid choices `(c, y)` and map 2-to-1 to triples containing `x`.
    let good : Fin 2 → Finset (ZMod ℓ) := fun c ↦
      Finset.univ.filter fun y ↦
        y ≠ x ∧ (c.val : ZMod ℓ) - x - y ≠ x ∧ y ≠ (c.val : ZMod ℓ) - x - y
    let bad : Fin 2 → Finset (ZMod ℓ) := fun c ↦
      Finset.univ.filter fun y ↦
        y = x ∨ (c.val : ZMod ℓ) - x - y = x ∨ y = (c.val : ZMod ℓ) - x - y
    have hcomp : ∀ c : Fin 2, (good c).card + (bad c).card = ℓ := fun c ↦ by
      have h1 : (good c).card + (bad c).card = (Finset.univ : Finset (ZMod ℓ)).card := by
        have hdisj : Disjoint (good c) (bad c) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          simp only [good, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
          tauto
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext y
        simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      simpa [ZMod.card] using h1
    have hbad_le : ∀ c : Fin 2, (bad c).card ≤
        2 + (Finset.univ.filter fun y : ZMod ℓ ↦ (2 : ZMod ℓ) * y = (c.val : ZMod ℓ) - x).card :=
      fun c ↦ by
        have hsub : bad c ⊆ ({x, (c.val : ZMod ℓ) - 2 * x} : Finset (ZMod ℓ)) ∪
            Finset.univ.filter (fun y : ZMod ℓ ↦ (2 : ZMod ℓ) * y = (c.val : ZMod ℓ) - x) := by
          intro y hy
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and]
          rcases hy with rfl | h2 | h3
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (by linear_combination -h2))
          · exact Or.inr (by linear_combination h3)
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _))
    have hbad_sum : (bad 0).card + (bad 1).card ≤ 6 := by
      have h0 := hbad_le 0
      have h1 := hbad_le 1
      have h2 := card_two_mul_eq_zmod_add ℓ x
      simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Fin.val_one, Nat.cast_one] at h0 h1
      omega
    have hgood_sum : 2 * ℓ - 6 ≤ (good 0).card + (good 1).card := by
      have hc0 := hcomp 0
      have hc1 := hcomp 1
      omega
    -- Map `c ∈ Fin 2, y ∈ good c` to a row `r` containing `x`, with fiber size `≤ 2`.
    let Dom := (c : Fin 2) × {y : ZMod ℓ // y ∈ good c}
    let Targ := {r : Row // x ∈ r.val.2}
    let φ : Dom → Targ := fun ⟨c, ⟨y, hy⟩⟩ ↦ by
      have hy' : y ≠ x ∧ (c.val : ZMod ℓ) - x - y ≠ x ∧ y ≠ (c.val : ZMod ℓ) - x - y := by
        simpa [good] using hy
      let z : ZMod ℓ := (c.val : ZMod ℓ) - x - y
      have hcard3 : ({x, y, z} : Finset (ZMod ℓ)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [z, hy'.1.symm, hy'.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [z, hy'.2.2]), Finset.card_singleton]
      have hsum : ∑ a ∈ ({x, y, z} : Finset (ZMod ℓ)), a = (c.val : ZMod ℓ) := by
        rw [Finset.sum_insert (by simp [z, hy'.1.symm, hy'.2.1.symm]),
          Finset.sum_insert (by simp [z, hy'.2.2]), Finset.sum_singleton]
        dsimp only [z]
        ring
      exact ⟨⟨(c, {x, y, z}), hcard3, hsum⟩, Finset.mem_insert_self x _⟩
    have hfiber : ∀ t : Targ, (Finset.univ.filter fun d : Dom ↦ φ d = t).card ≤ 2 := fun t ↦ by
      let rem : Finset (ZMod ℓ) := t.val.val.2.erase x
      have hrem_card : rem.card = 2 := by
        rw [Finset.card_erase_of_mem t.property, t.val.property.1]
      have hinj : Set.InjOn (fun d : Dom ↦ d.2.val)
          (Finset.univ.filter fun d : Dom ↦ φ d = t : Set Dom) := by
        intro d₁ hd₁ d₂ hd₂ hy_eq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
        have hc_eq : d₁.1 = d₂.1 := by
          have h1 := congr_arg (fun r : Targ ↦ r.val.val.1) hd₁
          have h2 := congr_arg (fun r : Targ ↦ r.val.val.1) hd₂
          exact h1.trans h2.symm
        cases d₁ with | mk c₁ y₁ =>
        cases d₂ with | mk c₂ y₂ =>
        subst hc_eq
        congr 1
        exact Subtype.ext hy_eq
      have hmaps : Set.MapsTo (fun d : Dom ↦ d.2.val)
          (Finset.univ.filter fun d : Dom ↦ φ d = t : Set Dom) (rem : Set (ZMod ℓ)) := by
        intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd
        have hy_ne : d.2.val ≠ x := (Finset.mem_filter.mp d.2.property).2.1
        have hy_mem : d.2.val ∈ t.val.val.2 := by
          have hset := congr_arg (fun r : Targ ↦ r.val.val.2) hd
          rw [← hset]
          rcases d with ⟨c, ⟨y, hy⟩⟩
          simp [φ]
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy_ne, hy_mem⟩)
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans hrem_card.le
    have hdom_le : Fintype.card Dom ≤ 2 * Fintype.card Targ := by
      have hpart : Fintype.card Dom =
          ∑ t : Targ, (Finset.univ.filter fun d : Dom ↦ φ d = t).card := by
        simpa [Finset.card_univ] using
          (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset Dom))
            (t := (Finset.univ : Finset Targ)) (f := φ) (fun _ _ ↦ Finset.mem_univ _))
      calc Fintype.card Dom
          = ∑ t : Targ, (Finset.univ.filter fun d : Dom ↦ φ d = t).card := hpart
        _ ≤ ∑ _t : Targ, 2 := Finset.sum_le_sum fun t _ ↦ hfiber t
        _ = 2 * Fintype.card Targ := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hdom_eq : Fintype.card Dom = (good 0).card + (good 1).card := by
      simp [Dom, Fintype.card_sigma, Fin.sum_univ_two]
    have htarg_eq : Fintype.card Targ = (Finset.univ.filter fun r : Row ↦ x ∈ r.val.2).card :=
      Fintype.card_subtype _
    change ℓ - 3 ≤ (Finset.univ.filter fun r : Row ↦ x ∈ r.val.2).card
    omega

/-- Explicit low-codegree triple system on any finite set `α` of cardinality `ℓ ≥ 3`:
there is a finite family of `3`-element subsets `T : ι → Finset α` such that every unordered pair
of distinct elements lies in at most `2` triples, and every element `x : α` lies in at least
`max ((ℓ - 1) / 2, ℓ / 3)` triples. -/
theorem exists_lineTriples_of_three_le {α : Type*} [Fintype α]
    (hα : 3 ≤ Fintype.card α) :
    ∃ (ι : Type) (_ : Fintype ι) (T : ι → Finset α),
      (∀ r, (T r).card = 3) ∧
      (∀ x y : α, x ≠ y → Nat.card {r : ι // x ∈ T r ∧ y ∈ T r} ≤ 2) ∧
      (∀ x : α, Fintype.card α - 1 ≤ 2 * Nat.card {r : ι // x ∈ T r}) ∧
      (∀ x : α, Fintype.card α ≤ 3 * Nat.card {r : ι // x ∈ T r}) := by
  classical
  let ℓ := Fintype.card α
  by_cases h3 : ℓ = 3
  · refine ⟨Fin 2, inferInstance, fun _ ↦ Finset.univ, fun _ ↦ h3, ?_, ?_, ?_⟩
    · intro x y _
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact (Finset.card_filter_le _ _).trans (by simp)
    · intro x
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hcard : (Finset.univ.filter fun _ : Fin 2 ↦ x ∈ (Finset.univ : Finset α)).card = 2 := by
        simp
      change ℓ - 1 ≤ 2 * (Finset.univ.filter fun _ : Fin 2 ↦ x ∈ (Finset.univ : Finset α)).card
      omega
    · intro x
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hcard : (Finset.univ.filter fun _ : Fin 2 ↦ x ∈ (Finset.univ : Finset α)).card = 2 := by
        simp
      change ℓ ≤ 3 * (Finset.univ.filter fun _ : Fin 2 ↦ x ∈ (Finset.univ : Finset α)).card
      omega
  · by_cases h4 : ℓ = 4
    · let e : α ≃ Fin 4 := Fintype.equivFinOfCardEq h4
      let T : Fin 4 → Finset α := fun i ↦ Finset.univ.erase (e.symm i)
      refine ⟨Fin 4, inferInstance, T, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        change ℓ - 1 = 3
        omega
      · intro x y hxy
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hsub : Finset.univ.filter (fun i : Fin 4 ↦ x ∈ T i ∧ y ∈ T i) =
            Finset.univ \ ({e x, e y} : Finset (Fin 4)) := by
          ext i
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨hx, hy⟩
            exact ⟨fun h ↦ hx (by rw [h, Equiv.symm_apply_apply]),
              fun h ↦ hy (by rw [h, Equiv.symm_apply_apply])⟩
          · rintro ⟨hx, hy⟩
            exact ⟨fun h ↦ hx (by rw [h, Equiv.apply_symm_apply]),
              fun h ↦ hy (by rw [h, Equiv.apply_symm_apply])⟩
        rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_pair (e.injective.ne hxy)]
      · intro x
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hsub : Finset.univ.filter (fun i : Fin 4 ↦ x ∈ T i) =
            Finset.univ.erase (e x) := by
          ext i
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          exact ⟨fun h hi ↦ h (by rw [hi, Equiv.symm_apply_apply]),
            fun h hi ↦ h (by rw [hi, Equiv.apply_symm_apply])⟩
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        change ℓ - 1 ≤ _
        omega
      · intro x
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hsub : Finset.univ.filter (fun i : Fin 4 ↦ x ∈ T i) =
            Finset.univ.erase (e x) := by
          ext i
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          exact ⟨fun h hi ↦ h (by rw [hi, Equiv.symm_apply_apply]),
            fun h hi ↦ h (by rw [hi, Equiv.apply_symm_apply])⟩
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        change ℓ ≤ _
        omega
    · have h5 : 5 ≤ ℓ := by omega
      have : NeZero ℓ := ⟨by omega⟩
      obtain ⟨ι, hfin, T₀, hcard3, hcodeg, hdeg⟩ := exists_lineTriples_zmod h5
      let e : α ≃ ZMod ℓ := Fintype.equivOfCardEq (by simp [ℓ, ZMod.card])
      let T : ι → Finset α := fun r ↦ (T₀ r).map e.symm.toEmbedding
      refine ⟨ι, hfin, T, ?_, ?_, ?_, ?_⟩
      · intro r
        rw [Finset.card_map, hcard3 r]
      · intro x y hxy
        have heq : {r : ι // x ∈ T r ∧ y ∈ T r} ≃ {r : ι // e x ∈ T₀ r ∧ e y ∈ T₀ r} :=
          Equiv.subtypeEquivRight fun r ↦ by
            simp [T]
        rw [Nat.card_congr heq]
        exact hcodeg (e x) (e y) (e.injective.ne hxy)
      · intro x
        have heq : {r : ι // x ∈ T r} ≃ {r : ι // e x ∈ T₀ r} :=
          Equiv.subtypeEquivRight fun r ↦ by
            simp [T]
        rw [Nat.card_congr heq]
        have h := hdeg (e x)
        change ℓ - 1 ≤ _
        omega
      · intro x
        have heq : {r : ι // x ∈ T r} ≃ {r : ι // e x ∈ T₀ r} :=
          Equiv.subtypeEquivRight fun r ↦ by
            simp [T]
        rw [Nat.card_congr heq]
        have h := hdeg (e x)
        change ℓ ≤ _
        omega

end LineTriplePacking

section ComplexEmbedding

private lemma not_countable_complex : ¬ Countable ℂ := by
  intro hc
  have hr : Countable ℝ := Complex.ofReal_injective.countable
  exact Cardinal.not_countable_real (Set.to_countable (Set.univ : Set ℝ))

private lemma countable_polynomial {L : Type*} [Semiring L] [Countable L] :
    Countable L[X] := by
  let encode : L[X] → List L := fun p ↦ (List.range (p.natDegree + 1)).map p.coeff
  have hinj : Function.Injective encode := by
    intro p q hpq
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congr_arg List.length hpq
      simpa [encode] using this
    have hdeg : p.natDegree = q.natDegree := by omega
    ext n
    by_cases hn : n < p.natDegree + 1
    · have hn' : n < q.natDegree + 1 := by omega
      have hget := congr_arg (fun l : List L ↦ l[n]?) hpq
      simp only [encode, List.getElem?_map, List.getElem?_range hn,
        List.getElem?_range hn', Option.map_some, Option.some.injEq] at hget
      exact hget
    · have hp0 : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  exact hinj.countable

private lemma exists_transcendental_complex {L : Type*} [Field L] [Countable L]
    (φ : L →+* ℂ) :
    ∃ z : ℂ, ∀ p : L[X], p ≠ 0 → p.eval₂ φ z ≠ 0 := by
  have : Countable L[X] := countable_polynomial
  let S : Set ℂ := ⋃ (p : {p : L[X] // p ≠ 0}), {z : ℂ | p.val.eval₂ φ z = 0}
  have hS : S.Countable := by
    refine Set.countable_iUnion fun p ↦ ?_
    have hmap_ne : p.val.map φ ≠ 0 := by
      intro h0
      exact p.property ((Polynomial.map_eq_zero_iff φ.injective).mp h0)
    have hsub : {z : ℂ | p.val.eval₂ φ z = 0} ⊆ ((p.val.map φ).roots.toFinset : Set ℂ) := by
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz
      rw [← Polynomial.eval_map] at hz
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hmap_ne).mpr hz))
    exact (Finset.finite_toSet _).subset hsub |>.countable
  by_contra hall
  push Not at hall
  have huniv : (Set.univ : Set ℂ) ⊆ S := by
    intro z _
    obtain ⟨p, hp, hpz⟩ := hall z
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpz⟩
  have hc_univ : (Set.univ : Set ℂ).Countable := hS.mono huniv
  have hc : Countable ℂ := Set.countable_univ_iff.mp hc_univ
  exact not_countable_complex hc

private lemma exists_countable_subfield_ringHom_complex {K : Type*} [Field K] [CharZero K]
    (S : Finset K) :
    ∃ (L : Subfield K), (S : Set K) ⊆ L ∧ Countable L ∧ Nonempty (L →+* ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⊥, by simp, ?_, ?_⟩
    · exact (Subfield.botEquivRat K).injective.countable
    · exact ⟨(Rat.castHom ℂ).comp (Subfield.botEquivRat K).toRingHom⟩
  | @insert a S _ ih =>
    obtain ⟨L, hSL, hL_cnt, ⟨φ⟩⟩ := ih
    have : Countable L[X] := countable_polynomial
    let : Algebra L K := L.subtype.toAlgebra
    let : Algebra L ℂ := φ.toAlgebra
    let M : IntermediateField L K := IntermediateField.adjoin L ({a} : Set K)
    let L' : Subfield K := M.toSubfield
    have hL_le : L ≤ L' := fun x hx ↦ M.algebraMap_mem ⟨x, hx⟩
    have ha_mem : a ∈ L' := IntermediateField.mem_adjoin_simple_self L a
    have hS' : ((insert a S : Finset K) : Set K) ⊆ (L' : Set K) := by
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact ha_mem
      · exact hL_le (hSL hx)
    have hM_cnt : Countable L' := by
      let g : L[X] × L[X] → K := fun pq ↦ Polynomial.aeval a pq.1 / Polynomial.aeval a pq.2
      have hrange : (L' : Set K) ⊆ Set.range g := by
        intro x hx
        obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff L x).mp hx
        exact ⟨(r, s), rfl⟩
      have hcnt_range : (Set.range g).Countable := Set.countable_range g
      exact (hcnt_range.mono hrange).to_subtype
    refine ⟨L', hS', hM_cnt, ?_⟩
    by_cases halg : IsAlgebraic L a
    · have hint : IsIntegral L a := isAlgebraic_iff_isIntegral.mp halg
      have : Algebra.IsAlgebraic L M := IntermediateField.isAlgebraic_adjoin_simple hint
      exact ⟨(IsAlgClosed.lift (R := L) (S := M) (M := ℂ)).toRingHom⟩
    · obtain ⟨z, hz⟩ := exists_transcendental_complex φ
      have ha_inj : ∀ p : L[X], p ≠ 0 → Polynomial.aeval a p ≠ 0 := by
        intro p hp hp0
        exact halg ⟨p, hp, hp0⟩
      have hsub_a : L[X]⁰ ≤ K⁰.comap (Polynomial.aeval a : L[X] →ₐ[L] K).toRingHom := by
        intro p hp
        exact mem_nonZeroDivisors_of_ne_zero (ha_inj p (nonZeroDivisors.ne_zero hp))
      have hsub_z : L[X]⁰ ≤ ℂ⁰.comap (Polynomial.aeval z : L[X] →ₐ[L] ℂ).toRingHom := by
        intro p hp
        have hz0 : Polynomial.aeval z p ≠ 0 := by
          simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using
            hz p (nonZeroDivisors.ne_zero hp)
        exact mem_nonZeroDivisors_of_ne_zero hz0
      let fa : RatFunc L →+* K :=
        RatFunc.liftRingHom (Polynomial.aeval a : L[X] →ₐ[L] K).toRingHom hsub_a
      let fz : RatFunc L →+* ℂ :=
        RatFunc.liftRingHom (Polynomial.aeval z : L[X] →ₐ[L] ℂ).toRingHom hsub_z
      have hfa_range : fa.fieldRange = L' := by
        apply le_antisymm
        · rintro _ ⟨q, rfl⟩
          rw [RatFunc.liftRingHom_apply]
          have hnum : (Polynomial.aeval a q.num : K) ∈ L' :=
            (IntermediateField.mem_adjoin_simple_iff L (α := a) (Polynomial.aeval a q.num)).mpr
              ⟨q.num, 1, by simp⟩
          have hden : (Polynomial.aeval a q.denom : K) ∈ L' :=
            (IntermediateField.mem_adjoin_simple_iff L (α := a) (Polynomial.aeval a q.denom)).mpr
              ⟨q.denom, 1, by simp⟩
          exact L'.div_mem hnum hden
        · intro x hx
          obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff L x).mp hx
          by_cases hs : s = 0
          · subst hs
            refine ⟨0, by simp⟩
          · refine ⟨algebraMap L[X] (RatFunc L) r / algebraMap L[X] (RatFunc L) s, ?_⟩
            rw [map_div₀]
            have h1 : fa (algebraMap L[X] (RatFunc L) r) = Polynomial.aeval a r := by
              rw [RatFunc.liftRingHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
                map_one, div_one]
              rfl
            have h2 : fa (algebraMap L[X] (RatFunc L) s) = Polynomial.aeval a s := by
              rw [RatFunc.liftRingHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
                map_one, div_one]
              rfl
            rw [h1, h2]
      have hrange_eq : fa.range = L'.toSubring := by
        ext x
        change x ∈ fa.fieldRange ↔ x ∈ L'
        rw [hfa_range]
      let e : RatFunc L ≃+* L' :=
        (RingEquiv.ofBijective fa.rangeRestrict
          ⟨fun x y h ↦ fa.injective (congr_arg Subtype.val h),
            fa.rangeRestrict_surjective⟩).trans (RingEquiv.subringCongr hrange_eq)
      exact ⟨fz.comp e.symm.toRingHom⟩

/-- **Finitely generated complex embedding (Lefschetz principle for finite configurations)**:
every finite subset `S` of a field `K` of characteristic zero is contained in a subfield `L ≤ K`
that admits a ring homomorphism into `ℂ`. -/
theorem exists_subfield_ringHom_complex {K : Type*} [Field K] [CharZero K] (S : Finset K) :
    ∃ (L : Subfield K), (S : Set K) ⊆ L ∧ Nonempty (L →+* ℂ) := by
  obtain ⟨L, hSL, _, hφ⟩ := exists_countable_subfield_ringHom_complex S
  exact ⟨L, hSL, hφ⟩

end ComplexEmbedding

end PaperLib.Configuration
