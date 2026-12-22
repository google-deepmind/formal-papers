/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.UnitarilyInvariantConvex
public import PaperLib.Analysis.Matrix.VonNeumannTrace

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Simultaneous Orthogonal SVD at von Neumann Trace Equality

This module proves the exact equality case of von Neumann's trace inequality for real rectangular
matrices `X Y : Matrix m n ℝ` (Lewis 1995, Theorem 2.2):

* Frobenius inner-product forms of von Neumann's trace inequality:
  `Matrix.abs_inner_le_inner_singularValuesVec` and `Matrix.inner_le_inner_singularValuesVec`.
* Order-preserving recovery of singular values on rectangular diagonal matrices:
  `Matrix.singularValuesVec_diagRect_of_nonneg_antitone`.
* Simultaneous orthogonal SVD characterization:
  `Matrix.exists_svd_diagRect_eq_of_inner_eq_sum_singularValuesVec` and
  `Matrix.inner_eq_inner_singularValuesVec_iff`:
  `⟪X, Y⟫_ℝ = ⟪X.singularValuesVec, Y.singularValuesVec⟫_ℝ` if and only if there exist
  `U ∈ Matrix.orthogonalGroup m ℝ` and `V ∈ Matrix.orthogonalGroup n ℝ` such that
  `X = U * diagRect m n X.singularValuesVec * Vᵀ` and
  `Y = U * diagRect m n Y.singularValuesVec * Vᵀ`.

## Main declarations

- `Matrix.abs_inner_le_inner_singularValuesVec`
- `Matrix.inner_le_inner_singularValuesVec`
- `Matrix.singularValuesVec_diagRect_of_nonneg_antitone`
- `Matrix.exists_svd_diagRect_eq_of_inner_eq_sum_singularValuesVec`
- `Matrix.inner_eq_inner_singularValuesVec_iff`

## References

* Rossen Nenov, Daniel Haider, Peter Balazs, *(Almost) Smooth Sailing: Towards Numerical
  Stability of Neural Networks Through Differentiable Regularization of the Condition Number*,
  arXiv:2410.00169 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset InnerProductSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace Matrix

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma frobenius_inner_eq_trace_transpose_mul (X Y : Matrix m n ℝ) :
    ⟪X, Y⟫_ℝ = (Xᵀ * Y).trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma inner_singularValuesVec_eq_sum [DecidableEq n] (X Y : Matrix m n ℝ) :
    ⟪X.singularValuesVec, Y.singularValuesVec⟫_ℝ =
      ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
        X.toEuclideanLin.singularValues i * Y.toEuclideanLin.singularValues i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- **von Neumann trace inequality in Frobenius inner-product form** (absolute value):
`|⟪X, Y⟫_ℝ| ≤ ⟪X.singularValuesVec, Y.singularValuesVec⟫_ℝ`. -/
theorem abs_inner_le_inner_singularValuesVec [DecidableEq n] (X Y : Matrix m n ℝ) :
    |⟪X, Y⟫_ℝ| ≤ ⟪X.singularValuesVec, Y.singularValuesVec⟫_ℝ := by
  rw [frobenius_inner_eq_trace_transpose_mul, inner_singularValuesVec_eq_sum]
  exact abs_trace_transpose_mul_le_sum_mul_singularValues X Y

/-- **von Neumann trace inequality in Frobenius inner-product form**:
`⟪X, Y⟫_ℝ ≤ ⟪X.singularValuesVec, Y.singularValuesVec⟫_ℝ`. -/
theorem inner_le_inner_singularValuesVec [DecidableEq n] (X Y : Matrix m n ℝ) :
    ⟪X, Y⟫_ℝ ≤ ⟪X.singularValuesVec, Y.singularValuesVec⟫_ℝ :=
  (le_abs_self _).trans (abs_inner_le_inner_singularValuesVec X Y)

/-- For a nonnegative nonincreasing vector `x`, the singular value vector of `diagRect m n x`
equals `x`. -/
theorem singularValuesVec_diagRect_of_nonneg_antitone [DecidableEq n]
    {x : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_anti : Antitone fun i ↦ x i) :
    (diagRect m n x).singularValuesVec = x := by
  obtain ⟨σ, hσ⟩ := exists_perm_singularValuesVec_diagRect (m := m) (n := n) x
  have h1 : ∀ i, (diagRect m n x).singularValuesVec i = x (σ i) := fun i ↦ by
    rw [hσ i, abs_of_nonneg (hx_nn (σ i))]
  ext i
  change (diagRect m n x).singularValuesVec i = x i
  have hanti1 : Antitone (fun k ↦ (diagRect m n x).singularValuesVec k) :=
    singularValuesVec_antitone _
  have hcard : ∀ c : ℝ,
      (Finset.univ.filter fun k ↦ c ≤ x (σ k)).card =
        (Finset.univ.filter fun k ↦ c ≤ x k).card := fun c ↦
    Finset.card_bij (fun k _ ↦ σ k)
      (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩)
      (fun a _ b _ hab ↦ σ.injective hab)
      (fun b hb ↦ ⟨σ.symm b, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.1 hb).2⟩, σ.apply_symm_apply b⟩)
  have hle1 : x i ≤ (diagRect m n x).singularValuesVec i := by
    by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter fun k ↦ x i ≤ (diagRect m n x).singularValuesVec k) ⊂
        Finset.univ.filter fun k ↦ x i ≤ x k := by
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨i,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩,
        fun hi ↦ hlt.not_ge (Finset.mem_filter.1 hi).2⟩
      intro k hk
      have hxk : x i ≤ (diagRect m n x).singularValuesVec k := (Finset.mem_filter.1 hk).2
      have hki : k ≤ i := by
        by_contra hnot
        have hik : i ≤ k := le_of_not_ge hnot
        exact hlt.not_ge (hxk.trans (hanti1 hik))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx_anti hki⟩
    have hlt_card := Finset.card_lt_card hsub
    have heq_card : (Finset.univ.filter fun k ↦ x i ≤ (diagRect m n x).singularValuesVec k).card =
        (Finset.univ.filter fun k ↦ x i ≤ x k).card := by
      simpa only [h1] using hcard (x i)
    omega
  have hle2 : (diagRect m n x).singularValuesVec i ≤ x i := by
    by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter fun k ↦ (diagRect m n x).singularValuesVec i ≤ x k) ⊂
        Finset.univ.filter fun k ↦
          (diagRect m n x).singularValuesVec i ≤ (diagRect m n x).singularValuesVec k := by
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨i,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩,
        fun hi ↦ hlt.not_ge (Finset.mem_filter.1 hi).2⟩
      intro k hk
      have hxk : (diagRect m n x).singularValuesVec i ≤ x k := (Finset.mem_filter.1 hk).2
      have hki : k ≤ i := by
        by_contra hnot
        have hik : i ≤ k := le_of_not_ge hnot
        exact hlt.not_ge (hxk.trans (hx_anti hik))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hanti1 hki⟩
    have hlt_card := Finset.card_lt_card hsub
    have heq_card : (Finset.univ.filter fun k ↦
          (diagRect m n x).singularValuesVec i ≤ (diagRect m n x).singularValuesVec k).card =
        (Finset.univ.filter fun k ↦ (diagRect m n x).singularValuesVec i ≤ x k).card := by
      simpa only [h1] using hcard ((diagRect m n x).singularValuesVec i)
    omega
  exact le_antisymm hle2 hle1

/-- Extend a unit vector `u : Fin (k + 1) → ℝ` (`dotProduct u u = 1`) to an orthogonal matrix
`U ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ` whose `0`-th column is `u`. -/
private lemma exists_orthogonalGroup_col_zero {k : ℕ} {u : Fin (k + 1) → ℝ}
    (hu : dotProduct u u = 1) :
    ∃ U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
      U ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ ∧ ∀ i, U i 0 = u i := by
  let uE : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 u
  have huE_norm : ‖uE‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simpa [uE, dotProduct, sq] using hu
  have horth : Orthonormal ℝ (({(0 : Fin (k + 1))} : Set (Fin (k + 1))).domRestrict
      (fun _ : Fin (k + 1) ↦ uE)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := Set.mem_singleton_iff.1 i.property
    have hj : j.val = 0 := Set.mem_singleton_iff.1 j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [huE_norm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  have hU_mem : U ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
      simpa using orthonormal_iff_ite.mp b.orthonormal i j
    rw [PiLp.inner_apply] at hinner
    simpa [U, Matrix.transpose_apply, mul_comm] using hinner
  refine ⟨U, hU_mem, fun i ↦ ?_⟩
  have h0 : b 0 = uE := hb 0 (Set.mem_singleton 0)
  simp [U, h0, uE]

/-- Lift an orthogonal `k × k` matrix `U` to an orthogonal `(k + 1) × (k + 1)` block-diagonal
matrix `diag(1, U)`. -/
private def liftOrthogonalSucc {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

private lemma liftOrthogonalSucc_mem {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    liftOrthogonalSucc U ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hU ⊢
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [liftOrthogonalSucc]
  · simp [liftOrthogonalSucc, (Fin.succ_ne_zero j').symm]
  · simp [liftOrthogonalSucc]
  · simp only [liftOrthogonalSucc, Matrix.of_apply, Matrix.transpose_apply, Fin.cases_zero,
      Fin.cases_succ, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj]
    have hij := congrFun (congrFun hU i') j'
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij

/-- Singular values of a block-diagonal bordered matrix `diag(c, B)` when `0 ≤ c` and every
singular value of `B` is at most `c`. -/
private lemma singularValues_border_zero {m₀ n₀ : ℕ}
    {M : Matrix (Fin (m₀ + 1)) (Fin (n₀ + 1)) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h00 : M 0 0 = c)
    (hrow : ∀ j : Fin n₀, M 0 j.succ = 0) (hcol : ∀ i : Fin m₀, M i.succ 0 = 0)
    (hB_le : ∀ k : Fin (min m₀ n₀),
      (toEuclideanLin (M.submatrix Fin.succ Fin.succ)).singularValues k ≤ c) :
    (toEuclideanLin M).singularValues 0 = c ∧
    ∀ k : Fin (min m₀ n₀),
      (toEuclideanLin M).singularValues (k.val + 1) =
        (toEuclideanLin (M.submatrix Fin.succ Fin.succ)).singularValues k := by
  let B : Matrix (Fin m₀) (Fin n₀) ℝ := M.submatrix Fin.succ Fin.succ
  let DB := canonicalFullSVD B
  have hDB := isFullSVD_canonicalFullSVD B
  let sFull : Fin (min (m₀ + 1) (n₀ + 1)) → ℝ := fun i ↦
    if h : i.val = 0 then c else DB.s ⟨i.val - 1, by omega⟩
  have hsFull_nn : ∀ i, 0 ≤ sFull i := fun i ↦ by
    dsimp [sFull]; split_ifs with h
    · exact hc
    · exact hDB.2.2.1 _
  have hsFull_anti : Antitone sFull := by
    intro i j hij
    dsimp [sFull]
    split_ifs with hj hi hi
    · exact le_rfl
    · exfalso; exact hi (Nat.eq_zero_of_le_zero (by have := Fin.le_def.1 hij; omega))
    · have hlt : j.val - 1 < min m₀ n₀ := by omega
      rw [hDB.singularValues_eq ⟨j.val - 1, hlt⟩]
      exact hB_le ⟨j.val - 1, hlt⟩
    · have hle : (⟨i.val - 1, by omega⟩ : Fin (min m₀ n₀)) ≤ ⟨j.val - 1, by omega⟩ := by
        rw [Fin.le_def]
        dsimp only
        have := Fin.le_def.1 hij
        omega
      exact hDB.2.2.2.1 hle
  let D : FullSVD (m₀ + 1) (n₀ + 1) :=
    { U := liftOrthogonalSucc DB.U
      s := sFull
      V := liftOrthogonalSucc DB.V }
  have hD_eval : M = D.eval := by
    symm
    ext i j
    rw [FullSVD.eval_def, Matrix.mul_apply, Fin.sum_univ_succ]
    have hrow_mul : ∀ b : Fin (n₀ + 1), (D.U * D.sigmaMatrix) i b =
        Fin.cases (Fin.cases c (fun _ ↦ 0) b)
          (fun i' ↦ Fin.cases 0 (fun b' ↦ (DB.U * DB.sigmaMatrix) i' b') b) i := fun b ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
      · simp [D, liftOrthogonalSucc, FullSVD.sigmaMatrix_apply, sFull]
      · simp [D, liftOrthogonalSucc, FullSVD.sigmaMatrix_apply]
      · simp [D, liftOrthogonalSucc, FullSVD.sigmaMatrix_apply]
      · simp only [D, liftOrthogonalSucc, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          zero_mul, zero_add, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        congr 1
        simp only [FullSVD.sigmaMatrix_apply, Fin.val_succ, Nat.add_right_cancel_iff]
        split_ifs with h
        · simp [sFull]
        · rfl
    simp_rw [hrow_mul]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [D, liftOrthogonalSucc, h00]
    · simp [D, liftOrthogonalSucc, hrow j']
    · simp [D, liftOrthogonalSucc, hcol i']
    · simp only [D, liftOrthogonalSucc, Matrix.of_apply, Matrix.transpose_apply,
        Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      have hij := (congrFun (congrFun hDB.2.2.2.2 i') j').symm
      rw [FullSVD.eval_def, Matrix.mul_apply] at hij
      simpa [B, Matrix.submatrix_apply] using hij
  have hD : D.IsFullSVD M :=
    ⟨liftOrthogonalSucc_mem hDB.1, liftOrthogonalSucc_mem hDB.2.1, hsFull_nn, hsFull_anti, hD_eval⟩
  refine ⟨?_, fun k ↦ ?_⟩
  · have h0 := hD.singularValues_eq ⟨0, Nat.lt_min.2 ⟨Nat.succ_pos m₀, Nat.succ_pos n₀⟩⟩
    simpa [D, sFull] using h0.symm
  · have hk := hD.singularValues_eq ⟨k.val + 1, by omega⟩
    have hBk := hDB.singularValues_eq k
    have hk' : (toEuclideanLin M).singularValues (k.val + 1) = DB.s k := by
      simpa [D, sFull] using hk.symm
    exact hk'.trans hBk

/-- Key equality-case lemma for doubly substochastic matrices: if `W` is doubly substochastic,
`s, t ≥ 0` are antitone, `s 0 > 0`, `t 0 > 0`, `|top_s| ≤ |top_t|`, and
`∑ i j, s i * t j * W i j = ∑ k, s k * t k`, then row `0` of `W` puts total mass `1` on
`{j | t j = t 0}`. -/
private lemma sum_top_level_eq_one_of_doublySubstochastic {r : ℕ} (hr : 0 < r)
    {s t : Fin r → ℝ} (hs_nn : ∀ i, 0 ≤ s i) (hs_anti : Antitone s)
    (ht_nn : ∀ j, 0 ≤ t j) (ht_anti : Antitone t)
    (hs0_pos : 0 < s ⟨0, hr⟩) (ht0_pos : 0 < t ⟨0, hr⟩)
    (hcard : (Finset.univ.filter fun i : Fin r ↦ s i = s ⟨0, hr⟩).card ≤
      (Finset.univ.filter fun j : Fin r ↦ t j = t ⟨0, hr⟩).card)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : IsDoublySubstochastic W)
    (heq : ∑ i : Fin r, ∑ j : Fin r, s i * t j * W i j = ∑ k : Fin r, s k * t k) :
    ∑ j ∈ (Finset.univ.filter fun j : Fin r ↦ t j = t ⟨0, hr⟩), W ⟨0, hr⟩ j = 1 := by
  let i0 : Fin r := ⟨0, hr⟩
  let sA := Finset.univ.filter fun i : Fin r ↦ s i = s i0
  let sB := Finset.univ.filter fun j : Fin r ↦ t j = t i0
  have h0A : i0 ∈ sA := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  let ds : Fin r → ℝ := fun k ↦
    if h : k.val + 1 < r then s k - s ⟨k.val + 1, h⟩ else s k
  let dt : Fin r → ℝ := fun l ↦
    if h : l.val + 1 < r then t l - t ⟨l.val + 1, h⟩ else t l
  have hds_nn : ∀ k : Fin r, 0 ≤ ds k := fun k ↦ by
    dsimp [ds]; split_ifs with h
    · exact sub_nonneg.2 (hs_anti (show k ≤ ⟨k.val + 1, h⟩ from Nat.le_succ k.val))
    · exact hs_nn k
  have hdt_nn : ∀ l : Fin r, 0 ≤ dt l := fun l ↦ by
    dsimp [dt]; split_ifs with h
    · exact sub_nonneg.2 (ht_anti (show l ≤ ⟨l.val + 1, h⟩ from Nat.le_succ l.val))
    · exact ht_nn l
  have hs_tele : ∀ i : Fin r, s i = ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i ≤ k), ds k := by
    intro i
    suffices ∀ d : ℕ, ∀ i : Fin r, r - 1 - i.val = d →
        s i = ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i ≤ k), ds k from this (r - 1 - i.val) i rfl
    intro d
    induction d with
    | zero =>
      intro i hi
      have hlast : ¬(i.val + 1 < r) := by omega
      have hfilt : Finset.univ.filter (fun k : Fin r ↦ i ≤ k) = {i} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hik; exact Fin.ext (by omega)
        · intro hk; subst hk; exact le_rfl
      rw [hfilt, Finset.sum_singleton]; simp [ds, hlast]
    | succ d ih =>
      intro i hi
      have hlt : i.val + 1 < r := by omega
      let i' : Fin r := ⟨i.val + 1, hlt⟩
      have hfilt : Finset.univ.filter (fun k : Fin r ↦ i ≤ k) =
          insert i (Finset.univ.filter (fun k : Fin r ↦ i' ≤ k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff, i']
        omega
      have hnotmem : i ∉ Finset.univ.filter (fun k : Fin r ↦ i' ≤ k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, i']; omega
      rw [hfilt, Finset.sum_insert hnotmem, ← ih i' (by simp [i']; omega)]
      simp [ds, hlt, i']
  have ht_tele : ∀ j : Fin r, t j = ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ j ≤ l), dt l := by
    intro j
    suffices ∀ d : ℕ, ∀ j : Fin r, r - 1 - j.val = d →
        t j = ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ j ≤ l), dt l from this (r - 1 - j.val) j rfl
    intro d
    induction d with
    | zero =>
      intro j hj
      have hlast : ¬(j.val + 1 < r) := by omega
      have hfilt : Finset.univ.filter (fun l : Fin r ↦ j ≤ l) = {j} := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hjl; exact Fin.ext (by omega)
        · intro hl; subst hl; exact le_rfl
      rw [hfilt, Finset.sum_singleton]; simp [dt, hlast]
    | succ d ih =>
      intro j hj
      have hlt : j.val + 1 < r := by omega
      let j' : Fin r := ⟨j.val + 1, hlt⟩
      have hfilt : Finset.univ.filter (fun l : Fin r ↦ j ≤ l) =
          insert j (Finset.univ.filter (fun l : Fin r ↦ j' ≤ l)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff, j']
        omega
      have hnotmem : j ∉ Finset.univ.filter (fun l : Fin r ↦ j' ≤ l) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, j']; omega
      rw [hfilt, Finset.sum_insert hnotmem, ← ih j' (by simp [j']; omega)]
      simp [dt, hlt, j']
  let Bsum : Fin r → Fin r → ℝ := fun k l ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i ≤ k),
      ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j ≤ l), W i j
  have hBsum_le : ∀ k l : Fin r, Bsum k l ≤ (min (k.val + 1) (l.val + 1) : ℝ) := fun k l ↦ by
    have hcard_le : ∀ a : Fin r, (Finset.univ.filter (fun i : Fin r ↦ i ≤ a)).card = a.val + 1 := by
      intro a
      have heq_s : Finset.univ.filter (fun i : Fin r ↦ i ≤ a) =
          (Finset.range (a.val + 1)).attach.map
            ⟨fun x ↦ ⟨x.val, Nat.lt_of_lt_of_le (Finset.mem_range.1 x.property) a.isLt⟩,
              fun x y hxy ↦ Subtype.ext (by simpa [Fin.ext_iff] using hxy)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists,
          Finset.mem_range, Fin.le_iff_val_le_val, Fin.ext_iff]
        constructor
        · intro hi; exact ⟨i.val, Nat.lt_succ_of_le hi, rfl⟩
        · rintro ⟨m, hm, rfl⟩; exact Nat.lt_succ_iff.1 hm
      rw [heq_s, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hle1 : Bsum k l ≤ (k.val + 1 : ℝ) := by
      have h1 : Bsum k l ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i ≤ k), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦
          (Finset.sum_le_univ_sum_of_nonneg (fun j ↦ hW.nonneg i j)).trans (hW.sum_row_le i)
      simpa [hcard_le k] using h1
    have hle2 : Bsum k l ≤ (l.val + 1 : ℝ) := by
      have h1 : Bsum k l ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j ≤ l), (1 : ℝ) := by
        calc Bsum k l
            = ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j ≤ l),
                ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i ≤ k), W i j := Finset.sum_comm
          _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j ≤ l), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦
              (Finset.sum_le_univ_sum_of_nonneg (fun i ↦ hW.nonneg i j)).trans (hW.sum_col_le j)
      simpa [hcard_le l] using h1
    exact le_min hle1 hle2
  have hLHS : ∑ i : Fin r, ∑ j : Fin r, s i * t j * W i j =
      ∑ k : Fin r, ∑ l : Fin r, ds k * dt l * Bsum k l := by
    have h1 : ∀ i j : Fin r, s i * t j * W i j =
        ∑ k : Fin r, ∑ l : Fin r,
          if i ≤ k ∧ j ≤ l then ds k * dt l * W i j else 0 := fun i j ↦ by
      rw [hs_tele i, ht_tele j, Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hik : i ≤ k
      · simp only [hik, ↓reduceIte, true_and]
        rw [Finset.sum_filter]
      · simp [hik]
    simp_rw [h1]
    calc ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
            (if i ≤ k ∧ j ≤ l then ds k * dt l * W i j else 0)
        = ∑ k : Fin r, ∑ l : Fin r, ∑ i : Fin r, ∑ j : Fin r,
            (if i ≤ k ∧ j ≤ l then ds k * dt l * W i j else 0) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext k
            rw [Finset.sum_comm]
            arg 2; ext j; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      _ = ∑ k : Fin r, ∑ l : Fin r, ds k * dt l * Bsum k l := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Bsum, Finset.mul_sum, ← Finset.sum_filter]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hik : i ≤ k
          · simp [hik, Finset.sum_filter]
          · simp [hik]
  have hRHS : ∑ a : Fin r, s a * t a =
      ∑ k : Fin r, ∑ l : Fin r, ds k * dt l * (min (k.val + 1) (l.val + 1) : ℝ) := by
    have h1 : ∀ a : Fin r, s a * t a =
        ∑ k : Fin r, ∑ l : Fin r, if a ≤ k ∧ a ≤ l then ds k * dt l else 0 := fun a ↦ by
      rw [hs_tele a, ht_tele a, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hak : a ≤ k
      · simp only [hak, ↓reduceIte, true_and]
        rw [Finset.sum_filter]
      · simp [hak]
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard_min : (Finset.univ.filter fun a : Fin r ↦ a ≤ k ∧ a ≤ l).card =
        min (k.val + 1) (l.val + 1) := by
      have heq_s : Finset.univ.filter (fun a : Fin r ↦ a ≤ k ∧ a ≤ l) =
          (Finset.range (min (k.val + 1) (l.val + 1))).attach.map
            ⟨fun x ↦ ⟨x.val, lt_of_lt_of_le (Finset.mem_range.1 x.property)
                ((min_le_left _ _).trans k.isLt)⟩,
              fun x y hxy ↦ Subtype.ext (by simpa [Fin.ext_iff] using hxy)⟩ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists,
          Finset.mem_range, Fin.le_iff_val_le_val, Fin.ext_iff]
        constructor
        · rintro ⟨hak, hal⟩
          exact ⟨a.val, lt_min (Nat.lt_succ_of_le hak) (Nat.lt_succ_of_le hal), rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact ⟨Nat.lt_succ_iff.1 (lt_of_lt_of_le hm (min_le_left _ _)),
            Nat.lt_succ_iff.1 (lt_of_lt_of_le hm (min_le_right _ _))⟩
      rw [heq_s, Finset.card_map, Finset.card_attach, Finset.card_range]
    rw [hcard_min, Nat.cast_min, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [hLHS, hRHS] at heq
  have hterm_eq : ∀ k l : Fin r,
      ds k * dt l * Bsum k l = ds k * dt l * (min (k.val + 1) (l.val + 1) : ℝ) := by
    have hdiff0 : ∑ k : Fin r, ∑ l : Fin r,
        ds k * dt l * ((min (k.val + 1) (l.val + 1) : ℝ) - Bsum k l) = 0 := by
      have hsub : ∀ k l : Fin r,
          ds k * dt l * ((min (k.val + 1) (l.val + 1) : ℝ) - Bsum k l) =
            ds k * dt l * (min (k.val + 1) (l.val + 1) : ℝ) - ds k * dt l * Bsum k l := fun _ _ ↦ by
        ring
      simp_rw [hsub, Finset.sum_sub_distrib]
      linarith
    intro k l
    have hnn : ∀ a : Fin r, 0 ≤ ∑ b : Fin r,
        ds a * dt b * ((min (a.val + 1) (b.val + 1) : ℝ) - Bsum a b) := fun a ↦
      Finset.sum_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (hds_nn a) (hdt_nn b)) (sub_nonneg.2 (hBsum_le a b))
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hnn a).mp hdiff0 k (Finset.mem_univ k)
    have hkl0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (mul_nonneg (hds_nn k) (hdt_nn b)) (sub_nonneg.2 (hBsum_le k b))).mp
      hk0 l (Finset.mem_univ l)
    linarith
  have hsA_nonempty : sA.Nonempty := ⟨i0, h0A⟩
  have hsB_nonempty : sB.Nonempty := ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  let kA : Fin r := sA.max' hsA_nonempty
  let lB : Fin r := sB.max' hsB_nonempty
  have hkA_mem : kA ∈ sA := Finset.max'_mem sA hsA_nonempty
  have hlB_mem : lB ∈ sB := Finset.max'_mem sB hsB_nonempty
  have hsA_eq : sA = Finset.univ.filter (fun i : Fin r ↦ i ≤ kA) := by
    ext i
    simp only [sA, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi; exact Finset.le_max' sA i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    · intro hik
      exact le_antisymm (hs_anti (Nat.zero_le i.val))
        ((Finset.mem_filter.1 hkA_mem).2 ▸ hs_anti hik)
  have hsB_eq : sB = Finset.univ.filter (fun j : Fin r ↦ j ≤ lB) := by
    ext j
    simp only [sB, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj; exact Finset.le_max' sB j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
    · intro hjl
      exact le_antisymm (ht_anti (Nat.zero_le j.val))
        ((Finset.mem_filter.1 hlB_mem).2 ▸ ht_anti hjl)
  have hds_pos : 0 < ds kA := by
    dsimp [ds]
    split_ifs with h
    · have hne : s ⟨kA.val + 1, h⟩ ≠ s i0 := fun heq_s ↦ by
        have hle := Finset.le_max' sA ⟨kA.val +
            1, h⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq_s⟩)
        exact absurd hle (not_le.2 (Nat.lt_succ_self kA.val))
      have hle : s ⟨kA.val + 1, h⟩ ≤ s kA :=
          hs_anti (show kA ≤ ⟨kA.val + 1, h⟩ from Nat.le_succ kA.val)
      have hskA : s kA = s i0 := (Finset.mem_filter.1 hkA_mem).2
      exact sub_pos.2 (lt_of_le_of_ne hle (hskA.symm ▸ hne))
    · rwa [(Finset.mem_filter.1 hkA_mem).2]
  have hdt_pos : 0 < dt lB := by
    dsimp [dt]
    split_ifs with h
    · have hne : t ⟨lB.val + 1, h⟩ ≠ t i0 := fun heq_t ↦ by
        have hle := Finset.le_max' sB ⟨lB.val +
            1, h⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq_t⟩)
        exact absurd hle (not_le.2 (Nat.lt_succ_self lB.val))
      have hle : t ⟨lB.val + 1, h⟩ ≤ t lB :=
          ht_anti (show lB ≤ ⟨lB.val + 1, h⟩ from Nat.le_succ lB.val)
      have htlB : t lB = t i0 := (Finset.mem_filter.1 hlB_mem).2
      exact sub_pos.2 (lt_of_le_of_ne hle (htlB.symm ▸ hne))
    · rwa [(Finset.mem_filter.1 hlB_mem).2]
  have hcard_fn : ∀ a : Fin r, (Finset.univ.filter (fun i : Fin r ↦ i ≤ a)).card = a.val + 1 := by
    intro a
    have heq_s : Finset.univ.filter (fun i : Fin r ↦ i ≤ a) =
        (Finset.range (a.val + 1)).attach.map
          ⟨fun x ↦ ⟨x.val, Nat.lt_of_lt_of_le (Finset.mem_range.1 x.property) a.isLt⟩,
            fun x y hxy ↦ Subtype.ext (by simpa [Fin.ext_iff] using hxy)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists,
        Finset.mem_range, Fin.le_iff_val_le_val, Fin.ext_iff]
      constructor
      · intro hi; exact ⟨i.val, Nat.lt_succ_of_le hi, rfl⟩
      · rintro ⟨m, hm, rfl⟩; exact Nat.lt_succ_iff.1 hm
    rw [heq_s, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcA : sA.card = kA.val + 1 := hsA_eq ▸ hcard_fn kA
  have hcB : sB.card = lB.val + 1 := hsB_eq ▸ hcard_fn lB
  have hcard' : sA.card ≤ sB.card := hcard
  have hkA_le_lB : kA.val ≤ lB.val := by omega
  have hBsum_eq : Bsum kA lB = (kA.val + 1 : ℝ) := by
    have h := mul_left_cancel₀ (mul_pos hds_pos hdt_pos).ne' (hterm_eq kA lB)
    rwa [min_eq_left (by exact_mod_cast Nat.succ_le_succ hkA_le_lB)] at h
  have hrow_le : ∀ i ∈ sA, ∑ j ∈ sB, W i j ≤ 1 := fun i _ ↦
    (Finset.sum_le_univ_sum_of_nonneg (fun j ↦ hW.nonneg i j)).trans (hW.sum_row_le i)
  have hsum_eq : ∑ i ∈ sA, ∑ j ∈ sB, W i j = ∑ _i ∈ sA, (1 : ℝ) := by
    have hB : ∑ i ∈ sA, ∑ j ∈ sB, W i j = Bsum kA lB := by
      dsimp [Bsum]; rw [hsA_eq, hsB_eq]
    rw [hB, hBsum_eq, Finset.sum_const, nsmul_eq_mul, mul_one, hcA, Nat.cast_add, Nat.cast_one]
  have hdiff_row : ∑ i ∈ sA, (1 - ∑ j ∈ sB, W i j) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have h0_row := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
    sub_nonneg.2 (hrow_le i hi)).mp hdiff_row i0 h0A
  linarith

/-- If `A, B : Matrix (Fin (m₀ + 1)) (Fin (n₀ + 1)) ℝ` are nonzero, attain von Neumann trace
equality, and `|top_A| ≤ |top_B|`, then `A` and `B` share a common unit top singular vector pair
`(u₀, v₀)`. -/
private lemma common_top_singular_vectors_of_card_le {m₀ n₀ : ℕ}
    {A B : Matrix (Fin (m₀ + 1)) (Fin (n₀ + 1)) ℝ} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (heq : (Aᵀ * B).trace = ∑ i : Fin (min (m₀ + 1) (n₀ + 1)),
      (toEuclideanLin A).singularValues i * (toEuclideanLin B).singularValues i)
    (hcard :
      (Finset.univ.filter fun i : Fin (min (m₀ + 1) (n₀ + 1)) ↦
        (canonicalThinSVD A).s i =
          (canonicalThinSVD A).s ⟨0, Nat.lt_min.2 ⟨Nat.succ_pos m₀, Nat.succ_pos n₀⟩⟩).card ≤
      (Finset.univ.filter fun j : Fin (min (m₀ + 1) (n₀ + 1)) ↦
        (canonicalThinSVD B).s j =
          (canonicalThinSVD B).s ⟨0, Nat.lt_min.2 ⟨Nat.succ_pos m₀, Nat.succ_pos n₀⟩⟩).card) :
    let u₀ : Fin (m₀ + 1) → ℝ := fun a ↦
      (canonicalThinSVD A).U a ⟨0, Nat.lt_min.2 ⟨Nat.succ_pos m₀, Nat.succ_pos n₀⟩⟩
    let v₀ : Fin (n₀ + 1) → ℝ := fun b ↦
      (canonicalThinSVD A).V b ⟨0, Nat.lt_min.2 ⟨Nat.succ_pos m₀, Nat.succ_pos n₀⟩⟩
    dotProduct u₀ u₀ = 1 ∧ dotProduct v₀ v₀ = 1 ∧
      A *ᵥ v₀ = (toEuclideanLin A).singularValues 0 • u₀ ∧
      Aᵀ *ᵥ u₀ = (toEuclideanLin A).singularValues 0 • v₀ ∧
      B *ᵥ v₀ = (toEuclideanLin B).singularValues 0 • u₀ ∧
      Bᵀ *ᵥ u₀ = (toEuclideanLin B).singularValues 0 • v₀ := by
  let r := min (m₀ + 1) (n₀ + 1)
  have hr : 0 < r := Nat.lt_min.2 ⟨Nat.succ_pos m₀, Nat.succ_pos n₀⟩
  let i0 : Fin r := ⟨0, hr⟩
  let DA := canonicalThinSVD A
  let DB := canonicalThinSVD B
  have hDA := isOrderedThinSVD_canonicalThinSVD A
  have hDB := isOrderedThinSVD_canonicalThinSVD B
  have hA_pos : 0 < DA.s i0 := by
    rw [hDA.singularValues_pos_iff_lt_rank i0]
    by_contra hrank0
    have h0 : A.rank = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hrank0)
    have htr0 : (Aᵀ * A).trace = 0 := by
      rw [← hDA.1.sum_sq_eq_trace_transpose_mul_self]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : DA.s k = 0 := le_antisymm
        (not_lt.mp (by rw [hDA.singularValues_pos_iff_lt_rank k]; omega))
        (hDA.1.2.2.1 k)
      rw [hk0, sq, zero_mul]
    rw [← hDA.1.sum_sq_eq_trace_transpose_mul_self, hDA.1.sum_sq_eq_sum_sq_entries] at htr0
    apply hA0
    ext a b
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ sq_nonneg (A x y)).mp htr0 a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      sq_nonneg (A a y)).mp ha b (Finset.mem_univ b))
  have hB_pos : 0 < DB.s i0 := by
    rw [hDB.singularValues_pos_iff_lt_rank i0]
    by_contra hrank0
    have h0 : B.rank = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hrank0)
    have htr0 : (Bᵀ * B).trace = 0 := by
      rw [← hDB.1.sum_sq_eq_trace_transpose_mul_self]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : DB.s k = 0 := le_antisymm
        (not_lt.mp (by rw [hDB.singularValues_pos_iff_lt_rank k]; omega))
        (hDB.1.2.2.1 k)
      rw [hk0, sq, zero_mul]
    rw [← hDB.1.sum_sq_eq_trace_transpose_mul_self, hDB.1.sum_sq_eq_sum_sq_entries] at htr0
    apply hB0
    ext a b
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ sq_nonneg (B x y)).mp htr0 a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      sq_nonneg (B a y)).mp ha b (Finset.mem_univ b))
  have hUA : DA.Uᵀ * DA.U = 1 := isOrthonormalCols_iff.mp hDA.1.1
  have hVA : DA.Vᵀ * DA.V = 1 := isOrthonormalCols_iff.mp hDA.1.2.1
  have hUB : DB.Uᵀ * DB.U = 1 := isOrthonormalCols_iff.mp hDB.1.1
  have hVB : DB.Vᵀ * DB.V = 1 := isOrthonormalCols_iff.mp hDB.1.2.1
  have hA_eval : DA.U * Matrix.diagonal DA.s * DA.Vᵀ = A := hDA.1.2.2.2.symm
  have hB_eval : DB.U * Matrix.diagonal DB.s * DB.Vᵀ = B := hDB.1.2.2.2.symm
  have hsum_cast : (∑ k : Fin (min r r),
        DA.s (k.castLE (min_le_left _ _)) * DB.s (k.castLE (min_le_right _ _))) =
      ∑ k : Fin r, DA.s k * DB.s k :=
    Fintype.sum_equiv (Fin.castOrderIso (min_self r)).toEquiv _ _ fun _ ↦ rfl
  have heq_svd : ((DA.U * Matrix.diagonal DA.s * DA.Vᵀ)ᵀ *
      (DB.U * Matrix.diagonal DB.s * DB.Vᵀ)).trace =
      ∑ k : Fin (min r r),
        DA.s (k.castLE (min_le_left _ _)) * DB.s (k.castLE (min_le_right _ _)) := by
    rw [hsum_cast, hA_eval, hB_eval, heq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hDA.singularValues_eq k, hDB.singularValues_eq k]
  have hgap := trace_transpose_mul_svd_gap DA.U DA.V DA.s DB.U DB.V DB.s
  rw [heq_svd, sub_self, hsum_cast] at hgap
  have h1_nn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, DA.s i * DB.s j *
      ((DA.Uᵀ * DB.U) i j - (DA.Vᵀ * DB.V) i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hDA.1.2.2.1 i) (hDB.1.2.2.1 j)) (sq_nonneg _)
  have hWU := isDoublySubstochastic_sq_transpose_mul hUA hUB
  have hWV := isDoublySubstochastic_sq_transpose_mul hVA hVB
  have h2_le := sum_mul_mul_le_of_isDoublySubstochastic_eq hDA.1.2.2.1 hDA.2 hDB.1.2.2.1 hDB.2 hWU
  have h3_le := sum_mul_mul_le_of_isDoublySubstochastic_eq hDA.1.2.2.1 hDA.2 hDB.1.2.2.1 hDB.2 hWV
  simp only [Matrix.of_apply] at h2_le h3_le
  have hWV_eq : ∑ i : Fin r, ∑ j : Fin r, DA.s i * DB.s j * ((DA.Vᵀ * DB.V) i j) ^ 2 =
      ∑ k : Fin r, DA.s k * DB.s k := by linarith
  have hWU_eq : ∑ i : Fin r, ∑ j : Fin r, DA.s i * DB.s j * ((DA.Uᵀ * DB.U) i j) ^ 2 =
      ∑ k : Fin r, DA.s k * DB.s k := by linarith
  let sB := Finset.univ.filter fun j : Fin r ↦ DB.s j = DB.s i0
  have hsatV : ∑ j ∈ sB, ((DA.Vᵀ * DB.V) i0 j) ^ 2 = 1 :=
    sum_top_level_eq_one_of_doublySubstochastic hr hDA.1.2.2.1 hDA.2 hDB.1.2.2.1 hDB.2
      hA_pos hB_pos hcard hWV hWV_eq
  have hV_off : ∀ j : Fin r, j ∉ sB → (DA.Vᵀ * DB.V) i0 j = 0 := fun j hj ↦ by
    have hrow : ∑ k : Fin r, ((DA.Vᵀ * DB.V) i0 k) ^ 2 ≤ 1 := hWV.sum_row_le i0
    have hle := (Finset.sum_le_univ_sum_of_nonneg (s := insert j sB)
      (fun k ↦ sq_nonneg ((DA.Vᵀ * DB.V) i0 k))).trans hrow
    rw [Finset.sum_insert hj, hsatV] at hle
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hsatU : ∑ j ∈ sB, ((DA.Uᵀ * DB.U) i0 j) ^ 2 = 1 :=
    sum_top_level_eq_one_of_doublySubstochastic hr hDA.1.2.2.1 hDA.2 hDB.1.2.2.1 hDB.2
      hA_pos hB_pos hcard hWU hWU_eq
  have hU_off : ∀ j : Fin r, j ∉ sB → (DA.Uᵀ * DB.U) i0 j = 0 := fun j hj ↦ by
    have hrow : ∑ k : Fin r, ((DA.Uᵀ * DB.U) i0 k) ^ 2 ≤ 1 := hWU.sum_row_le i0
    have hle := (Finset.sum_le_univ_sum_of_nonneg (s := insert j sB)
      (fun k ↦ sq_nonneg ((DA.Uᵀ * DB.U) i0 k))).trans hrow
    rw [Finset.sum_insert hj, hsatU] at hle
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hUV_eq : ∀ j ∈ sB, (DA.Uᵀ * DB.U) i0 j = (DA.Vᵀ * DB.V) i0 j := fun j hj ↦
    svd_trace_eq_imp_inner_eq hUA hVA hUB hVB hDA.1.2.2.1 hDA.2 hDB.1.2.2.1 hDB.2 heq_svd hA_pos
      ((Finset.mem_filter.1 hj).2 ▸ hB_pos)
  let u₀ : Fin (m₀ + 1) → ℝ := fun a ↦ DA.U a i0
  let v₀ : Fin (n₀ + 1) → ℝ := fun b ↦ DA.V b i0
  have hv₀_norm : dotProduct v₀ v₀ = 1 := by simpa [v₀] using hDA.1.dotProduct_col_V i0 i0
  have hu₀_norm : dotProduct u₀ u₀ = 1 := by simpa [u₀] using hDA.1.dotProduct_col_U i0 i0
  have hv₀_proj : DB.V *ᵥ (DB.Vᵀ *ᵥ v₀) = v₀ := by
    have hbessel := sum_sq_sub_proj_eq_sub_sum_sq v₀ hVB
    have hsum1 : (∑ j : Fin r, (dotProduct v₀ fun k ↦ DB.V k j) ^ 2) = 1 := by
      have heq_sum : (∑ j : Fin r, (dotProduct v₀ fun k ↦ DB.V k j) ^ 2) =
          ∑ j ∈ sB, ((DA.Vᵀ * DB.V) i0 j) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ sB)]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [v₀, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
        · intro j _ hj
          have h0 : dotProduct v₀ (fun k ↦ DB.V k j) = (DA.Vᵀ * DB.V) i0 j := by
            simp [v₀, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
          rw [h0, hV_off j hj, sq, zero_mul]
      rw [heq_sum, hsatV]
    rw [hv₀_norm, hsum1, sub_self] at hbessel
    ext b
    have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hbessel b
      (Finset.mem_univ b)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hb0)).symm
  have hu₀_proj : DB.U *ᵥ (DB.Uᵀ *ᵥ u₀) = u₀ := by
    have hbessel := sum_sq_sub_proj_eq_sub_sum_sq u₀ hUB
    have hsum1 : (∑ j : Fin r, (dotProduct u₀ fun k ↦ DB.U k j) ^ 2) = 1 := by
      have heq_sum : (∑ j : Fin r, (dotProduct u₀ fun k ↦ DB.U k j) ^ 2) =
          ∑ j ∈ sB, ((DA.Uᵀ * DB.U) i0 j) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ sB)]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [u₀, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
        · intro j _ hj
          have h0 : dotProduct u₀ (fun k ↦ DB.U k j) = (DA.Uᵀ * DB.U) i0 j := by
            simp [u₀, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
          rw [h0, hU_off j hj, sq, zero_mul]
      rw [heq_sum, hsatU]
    rw [hu₀_norm, hsum1, sub_self] at hbessel
    ext a
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hbessel a
      (Finset.mem_univ a)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ha0)).symm
  have hcoeff_eq : DB.Vᵀ *ᵥ v₀ = DB.Uᵀ *ᵥ u₀ := by
    ext j
    have hv_j : (DB.Vᵀ *ᵥ v₀) j = (DA.Vᵀ * DB.V) i0 j := by
      simp [v₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hu_j : (DB.Uᵀ *ᵥ u₀) j = (DA.Uᵀ * DB.U) i0 j := by
      simp [u₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    rw [hv_j, hu_j]
    by_cases hj : j ∈ sB
    · exact (hUV_eq j hj).symm
    · rw [hV_off j hj, hU_off j hj]
  have hdiag_B_v : Matrix.diagonal DB.s *ᵥ (DB.Vᵀ *ᵥ v₀) = DB.s i0 • (DB.Uᵀ *ᵥ u₀) := by
    rw [← hcoeff_eq]
    ext j
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    have hv_j : (DB.Vᵀ *ᵥ v₀) j = (DA.Vᵀ * DB.V) i0 j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, v₀]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    by_cases hj : j ∈ sB
    · rw [(Finset.mem_filter.1 hj).2]
    · rw [hv_j, hV_off j hj, mul_zero, mul_zero]
  have hdiag_B_u : Matrix.diagonal DB.s *ᵥ (DB.Uᵀ *ᵥ u₀) = DB.s i0 • (DB.Vᵀ *ᵥ v₀) := by
    rw [hcoeff_eq]
    ext j
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    have hu_j : (DB.Uᵀ *ᵥ u₀) j = (DA.Uᵀ * DB.U) i0 j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, u₀]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    by_cases hj : j ∈ sB
    · rw [(Finset.mem_filter.1 hj).2]
    · rw [hu_j, hU_off j hj, mul_zero, mul_zero]
  have hsA0 : DA.s i0 = (toEuclideanLin A).singularValues 0 := hDA.singularValues_eq i0
  have hsB0 : DB.s i0 = (toEuclideanLin B).singularValues 0 := hDB.singularValues_eq i0
  refine ⟨hu₀_norm, hv₀_norm, ?_, ?_, ?_, ?_⟩
  · rw [← hsA0]; exact hDA.1.mulVec_col_V i0
  · rw [← hsA0]; exact hDA.1.transpose_mulVec_col_U i0
  · rw [← hsB0, ← hB_eval, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag_B_v,
      Matrix.mulVec_smul, hu₀_proj]
  · rw [← hsB0, ← hB_eval]
    have hBt : (DB.U * Matrix.diagonal DB.s * DB.Vᵀ)ᵀ = DB.V * Matrix.diagonal DB.s * DB.Uᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hBt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag_B_u, Matrix.mulVec_smul,
      hv₀_proj]

/-- Full simultaneous orthogonal SVD on `Fin M × Fin N` at von Neumann equality, proved by strong
induction on `M + N` peeling off a common top singular vector pair `(u₀, v₀)`. -/
private lemma exists_simultaneous_fullSVD_fin :
    ∀ (s : ℕ) {M N : ℕ}, M + N = s → ∀ {X Y : Matrix (Fin M) (Fin N) ℝ},
      (Xᵀ * Y).trace = (∑ i : Fin (min M N),
        (toEuclideanLin X).singularValues i * (toEuclideanLin Y).singularValues i) →
      ∃ (U : Matrix (Fin M) (Fin M) ℝ) (V : Matrix (Fin N) (Fin N) ℝ),
        U ∈ Matrix.orthogonalGroup (Fin M) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧
          X = (FullSVD.mk U (fun i : Fin (min M N) ↦
            (toEuclideanLin X).singularValues i) V).eval ∧
          Y = (FullSVD.mk U (fun i : Fin (min M N) ↦
            (toEuclideanLin Y).singularValues i) V).eval := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro M N hs X Y heq
    cases M with
    | zero =>
      refine ⟨1, 1, Submonoid.one_mem _, Submonoid.one_mem _, ?_, ?_⟩ <;>
        (ext i j; exact Fin.elim0 i)
    | succ m₀ =>
      cases N with
      | zero =>
        refine ⟨1, 1, Submonoid.one_mem _, Submonoid.one_mem _, ?_, ?_⟩ <;>
          (ext i j; exact Fin.elim0 j)
      | succ n₀ =>
        by_cases hX0 : X = 0
        · subst hX0
          have hDY := isFullSVD_canonicalFullSVD Y
          refine ⟨(canonicalFullSVD Y).U, (canonicalFullSVD Y).V, hDY.1, hDY.2.1, ?_, ?_⟩
          · rw [← FullSVD.toThin_eval, FullSVD.toThin_def, CompactSVD.eval_def]
            simp
          · have hsY : (fun i : Fin (min (m₀ + 1) (n₀ + 1)) ↦
                (toEuclideanLin Y).singularValues i) = (canonicalFullSVD Y).s :=
              funext fun i ↦ (hDY.singularValues_eq i).symm
            rw [hsY, ← hDY.2.2.2.2]
        · by_cases hY0 : Y = 0
          · subst hY0
            have hDX := isFullSVD_canonicalFullSVD X
            refine ⟨(canonicalFullSVD X).U, (canonicalFullSVD X).V, hDX.1, hDX.2.1, ?_, ?_⟩
            · have hsX : (fun i : Fin (min (m₀ + 1) (n₀ + 1)) ↦
                  (toEuclideanLin X).singularValues i) = (canonicalFullSVD X).s :=
                funext fun i ↦ (hDX.singularValues_eq i).symm
              rw [hsX, ← hDX.2.2.2.2]
            · rw [← FullSVD.toThin_eval, FullSVD.toThin_def, CompactSVD.eval_def]
              simp
          · have hcommon : ∃ (u₀ : Fin (m₀ + 1) → ℝ) (v₀ : Fin (n₀ + 1) → ℝ),
                dotProduct u₀ u₀ = 1 ∧ dotProduct v₀ v₀ = 1 ∧
                X *ᵥ v₀ = (toEuclideanLin X).singularValues 0 • u₀ ∧
                Xᵀ *ᵥ u₀ = (toEuclideanLin X).singularValues 0 • v₀ ∧
                Y *ᵥ v₀ = (toEuclideanLin Y).singularValues 0 • u₀ ∧
                Yᵀ *ᵥ u₀ = (toEuclideanLin Y).singularValues 0 • v₀ := by
              let i0 : Fin (min (m₀ + 1) (n₀ + 1)) :=
                ⟨0, Nat.lt_min.2 ⟨Nat.succ_pos m₀, Nat.succ_pos n₀⟩⟩
              rcases le_total
                  (Finset.univ.filter fun i : Fin (min (m₀ + 1) (n₀ + 1)) ↦
                    (canonicalThinSVD X).s i = (canonicalThinSVD X).s i0).card
                  (Finset.univ.filter fun j : Fin (min (m₀ + 1) (n₀ + 1)) ↦
                    (canonicalThinSVD Y).s j = (canonicalThinSVD Y).s i0).card with hle | hle
              · exact ⟨_, _, common_top_singular_vectors_of_card_le hX0 hY0 heq hle⟩
              · have heq' : (Yᵀ * X).trace = ∑ i : Fin (min (m₀ + 1) (n₀ + 1)),
                    (toEuclideanLin Y).singularValues i * (toEuclideanLin X).singularValues i := by
                  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
                    heq]
                  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
                have h := common_top_singular_vectors_of_card_le hY0 hX0 heq' hle
                exact ⟨_, _, h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩
            obtain ⟨u₀, v₀, hu₀, hv₀, hXv, hXu, hYv, hYu⟩ := hcommon
            obtain ⟨U₀, hU₀_mem, hU₀_col⟩ := exists_orthogonalGroup_col_zero hu₀
            obtain ⟨V₀, hV₀_mem, hV₀_col⟩ := exists_orthogonalGroup_col_zero hv₀
            have hU₀t : U₀ᵀ * U₀ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU₀_mem
            have hV₀t : V₀ᵀ * V₀ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hV₀_mem
            have hU₀r : U₀ * U₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hU₀_mem
            have hV₀r : V₀ * V₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hV₀_mem
            let Xt := U₀ᵀ * X * V₀
            let Yt := U₀ᵀ * Y * V₀
            have hXt_border : ∀ (M0 : Matrix (Fin (m₀ + 1)) (Fin (n₀ + 1)) ℝ) (c : ℝ),
                M0 *ᵥ v₀ = c • u₀ → M0ᵀ *ᵥ u₀ = c • v₀ →
                (U₀ᵀ * M0 * V₀) 0 0 = c ∧
                (∀ j : Fin n₀, (U₀ᵀ * M0 * V₀) 0 j.succ = 0) ∧
                (∀ i : Fin m₀, (U₀ᵀ * M0 * V₀) i.succ 0 = 0) := by
              intro M0 c hMv hMu
              have hcol_zero : (U₀ᵀ * M0 * V₀) *ᵥ Pi.single 0 (1 : ℝ) = c • Pi.single 0 1 := by
                have hV0 : V₀ *ᵥ Pi.single 0 (1 : ℝ) = v₀ := by
                  ext j; rw [Matrix.mulVec_single_one]; exact hV₀_col j
                have hU0 : U₀ᵀ *ᵥ u₀ = Pi.single 0 (1 : ℝ) := by
                  have hU_col : U₀ *ᵥ Pi.single 0 (1 : ℝ) = u₀ := by
                    ext i; rw [Matrix.mulVec_single_one]; exact hU₀_col i
                  rw [← hU_col, Matrix.mulVec_mulVec, hU₀t, Matrix.one_mulVec]
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hV0, hMv,
                  Matrix.mulVec_smul, hU0]
              have hrow_zero : (U₀ᵀ * M0 * V₀)ᵀ *ᵥ Pi.single 0 (1 : ℝ) = c • Pi.single 0 1 := by
                have hU0 : U₀ *ᵥ Pi.single 0 (1 : ℝ) = u₀ := by
                  ext i; rw [Matrix.mulVec_single_one]; exact hU₀_col i
                have hV0 : V₀ᵀ *ᵥ v₀ = Pi.single 0 (1 : ℝ) := by
                  have hV_col : V₀ *ᵥ Pi.single 0 (1 : ℝ) = v₀ := by
                    ext j; rw [Matrix.mulVec_single_one]; exact hV₀_col j
                  rw [← hV_col, Matrix.mulVec_mulVec, hV₀t, Matrix.one_mulVec]
                have htr : (U₀ᵀ * M0 * V₀)ᵀ = V₀ᵀ * (M0ᵀ * U₀) := by
                  simp [Matrix.transpose_mul, Matrix.mul_assoc]
                rw [htr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU0, hMu,
                  Matrix.mulVec_smul, hV0]
              refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_⟩
              · have h0 := congrFun hcol_zero 0
                simpa [Matrix.mulVec_single_one] using h0
              · have hj := congrFun hrow_zero j.succ
                rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply] at hj
                simpa [Fin.succ_ne_zero] using hj
              · have hi := congrFun hcol_zero i.succ
                simpa [Matrix.mulVec_single_one, Fin.succ_ne_zero] using hi
            obtain ⟨hXt00, hXtrow, hXtcol⟩ := hXt_border X _ hXv hXu
            obtain ⟨hYt00, hYtrow, hYtcol⟩ := hXt_border Y _ hYv hYu
            let X' : Matrix (Fin m₀) (Fin n₀) ℝ := Xt.submatrix Fin.succ Fin.succ
            let Y' : Matrix (Fin m₀) (Fin n₀) ℝ := Yt.submatrix Fin.succ Fin.succ
            have hXt_sv : ∀ k : ℕ,
                (toEuclideanLin Xt).singularValues k = (toEuclideanLin X).singularValues k := by
              intro k
              have hU₀t_mem : U₀ᵀ ∈ Matrix.unitaryGroup (Fin (m₀ + 1)) ℝ := by
                rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
                  conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
                exact hU₀t
              have hV₀_u : V₀ ∈ Matrix.unitaryGroup (Fin (n₀ + 1)) ℝ := hV₀_mem
              let U₀tu : Matrix.unitaryGroup (Fin (m₀ + 1)) ℝ := ⟨U₀ᵀ, hU₀t_mem⟩
              let V₀u : Matrix.unitaryGroup (Fin (n₀ + 1)) ℝ := ⟨V₀, hV₀_u⟩
              have h1 := Matrix.singularValues_toEuclideanLin_mul_unitary (U₀ᵀ * X) V₀u
              have h2 := Matrix.singularValues_toEuclideanLin_unitary_mul X U₀tu
              exact congrArg (fun f : ℕ →₀ ℝ ↦ f k) (h1.trans h2)
            have hYt_sv : ∀ k : ℕ,
                (toEuclideanLin Yt).singularValues k = (toEuclideanLin Y).singularValues k := by
              intro k
              have hU₀t_mem : U₀ᵀ ∈ Matrix.unitaryGroup (Fin (m₀ + 1)) ℝ := by
                rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
                  conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
                exact hU₀t
              have hV₀_u : V₀ ∈ Matrix.unitaryGroup (Fin (n₀ + 1)) ℝ := hV₀_mem
              let U₀tu : Matrix.unitaryGroup (Fin (m₀ + 1)) ℝ := ⟨U₀ᵀ, hU₀t_mem⟩
              let V₀u : Matrix.unitaryGroup (Fin (n₀ + 1)) ℝ := ⟨V₀, hV₀_u⟩
              have h1 := Matrix.singularValues_toEuclideanLin_mul_unitary (U₀ᵀ * Y) V₀u
              have h2 := Matrix.singularValues_toEuclideanLin_unitary_mul Y U₀tu
              exact congrArg (fun f : ℕ →₀ ℝ ↦ f k) (h1.trans h2)
            have hsub_le_top : ∀ {M0 : Matrix (Fin (m₀ + 1)) (Fin (n₀ + 1)) ℝ}
                (k : Fin (min m₀ n₀)),
                (toEuclideanLin (M0.submatrix Fin.succ Fin.succ)).singularValues k ≤
                  (toEuclideanLin M0).singularValues 0 := by
              intro M0 k
              have h0_le : (toEuclideanLin (M0.submatrix Fin.succ Fin.succ)).singularValues k ≤
                  (toEuclideanLin (M0.submatrix Fin.succ Fin.succ)).singularValues 0 :=
                LinearMap.singularValues_antitone _ (Nat.zero_le k.val)
              refine h0_le.trans ?_
              rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
                ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
              refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
              let z' : EuclideanSpace ℝ (Fin (n₀ + 1)) :=
                WithLp.toLp 2 (Fin.cases 0 z.ofLp)
              have hz'_norm : ‖z'‖ = ‖z‖ := by
                rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
                  EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
                simp [z']
              have hle_out : ‖toEuclideanLin (M0.submatrix Fin.succ Fin.succ) z‖ ≤
                  ‖toEuclideanLin M0 z'‖ := by
                rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
                  EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
                have hcoord : ∀ i' : Fin m₀,
                    (toEuclideanLin (M0.submatrix Fin.succ Fin.succ) z).ofLp i' =
                      (toEuclideanLin M0 z').ofLp i'.succ := fun i' ↦ by
                  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                    Fin.sum_univ_succ, z']
                have hsum_eq : ∑ i' : Fin m₀,
                      ‖(toEuclideanLin (M0.submatrix Fin.succ Fin.succ) z).ofLp i'‖ ^ 2 =
                    ∑ i' : Fin m₀, ‖(toEuclideanLin M0 z').ofLp i'.succ‖ ^ 2 :=
                  Finset.sum_congr rfl fun i' _ ↦ by rw [hcoord i']
                rw [hsum_eq]
                linarith [sq_nonneg ‖(toEuclideanLin M0 z').ofLp 0‖]
              have hop : ‖(toEuclideanLin M0).toContinuousLinearMap z'‖ ≤
                  ‖(toEuclideanLin M0).toContinuousLinearMap‖ * ‖z'‖ :=
                ContinuousLinearMap.le_opNorm (toEuclideanLin M0).toContinuousLinearMap z'
              rw [hz'_norm] at hop
              exact hle_out.trans hop
            have hX'_sv := singularValues_border_zero
              ((toEuclideanLin X).singularValues_nonneg 0) hXt00 hXtrow hXtcol
              fun k ↦ (hsub_le_top k).trans_eq (hXt_sv 0)
            have hY'_sv := singularValues_border_zero
              ((toEuclideanLin Y).singularValues_nonneg 0) hYt00 hYtrow hYtcol
              fun k ↦ (hsub_le_top k).trans_eq (hYt_sv 0)
            have htr_eq : (X'ᵀ * Y').trace = ∑ k : Fin (min m₀ n₀),
                (toEuclideanLin X').singularValues k * (toEuclideanLin Y').singularValues k := by
              have htr_t : (Xtᵀ * Yt).trace = (Xᵀ * Y).trace := by
                have h1 : Xtᵀ * Yt = V₀ᵀ * (Xᵀ * (U₀ * U₀ᵀ) * Y) * V₀ := by
                  simp [Xt, Yt, Matrix.transpose_mul, Matrix.mul_assoc]
                rw [h1, hU₀r, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV₀r,
                  Matrix.one_mul]
              have htr_split : (Xtᵀ * Yt).trace =
                  (toEuclideanLin X).singularValues 0 * (toEuclideanLin Y).singularValues 0 +
                    (X'ᵀ * Y').trace := by
                rw [Matrix.trace, Matrix.trace, Fin.sum_univ_succ]
                congr 1
                · simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
                    Fin.sum_univ_succ]
                  have h0 : ∑ i : Fin m₀, Xt i.succ 0 * Yt i.succ 0 = 0 :=
                    Finset.sum_eq_zero fun i _ ↦ by
                      change (U₀ᵀ * X * V₀) i.succ 0 * Yt i.succ 0 = 0
                      rw [hXtcol i, zero_mul]
                  rw [h0, add_zero]
                  change (U₀ᵀ * X * V₀) 0 0 * (U₀ᵀ * Y * V₀) 0 0 = _
                  rw [hXt00, hYt00]
                · refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
                    Fin.sum_univ_succ, X', Y', Matrix.submatrix_apply]
                  have h0j : Xt 0 j.succ * Yt 0 j.succ = 0 := by
                    change (U₀ᵀ * X * V₀) 0 j.succ * Yt 0 j.succ = 0
                    rw [hXtrow j, zero_mul]
                  rw [h0j, zero_add]
              have hsum_split : (∑ i : Fin (min (m₀ + 1) (n₀ + 1)),
                    (toEuclideanLin X).singularValues i * (toEuclideanLin Y).singularValues i) =
                  (toEuclideanLin X).singularValues 0 * (toEuclideanLin Y).singularValues 0 +
                    ∑ k : Fin (min m₀ n₀), (toEuclideanLin X').singularValues k *
                      (toEuclideanLin Y').singularValues k := by
                have hmin_eq : min (m₀ + 1) (n₀ + 1) = min m₀ n₀ + 1 := Nat.succ_min_succ m₀ n₀
                have hcast : (∑ i : Fin (min (m₀ + 1) (n₀ + 1)),
                      (toEuclideanLin X).singularValues i * (toEuclideanLin Y).singularValues i) =
                    ∑ j : Fin (min m₀ n₀ + 1),
                      (toEuclideanLin X).singularValues j * (toEuclideanLin Y).singularValues j :=
                  Fintype.sum_equiv (Fin.castOrderIso hmin_eq).toEquiv _ _ fun _ ↦ rfl
                rw [hcast, Fin.sum_univ_succ]
                congr 1
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hxk : (toEuclideanLin X).singularValues (k.val + 1) =
                    (toEuclideanLin X').singularValues k := by
                  rw [← hXt_sv (k.val + 1), hX'_sv.2 k]
                have hyk : (toEuclideanLin Y).singularValues (k.val + 1) =
                    (toEuclideanLin Y').singularValues k := by
                  rw [← hYt_sv (k.val + 1), hY'_sv.2 k]
                simp only [Fin.val_succ, hxk, hyk]
              linarith
            obtain ⟨U', V', hU'_mem, hV'_mem, hX'_eq, hY'_eq⟩ :=
              ih (m₀ + n₀) (by omega) rfl htr_eq
            let U_full : Matrix (Fin (m₀ + 1)) (Fin (m₀ + 1)) ℝ := U₀ * liftOrthogonalSucc U'
            let V_full : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℝ := V₀ * liftOrthogonalSucc V'
            have hU_full_mem : U_full ∈ Matrix.orthogonalGroup (Fin (m₀ + 1)) ℝ :=
              Submonoid.mul_mem _ hU₀_mem (liftOrthogonalSucc_mem hU'_mem)
            have hV_full_mem : V_full ∈ Matrix.orthogonalGroup (Fin (n₀ + 1)) ℝ :=
              Submonoid.mul_mem _ hV₀_mem (liftOrthogonalSucc_mem hV'_mem)
            have hreconstruct : ∀ (M0 : Matrix (Fin (m₀ + 1)) (Fin (n₀ + 1)) ℝ)
                (Mt : Matrix (Fin (m₀ + 1)) (Fin (n₀ + 1)) ℝ)
                (hMt : Mt = U₀ᵀ * M0 * V₀)
                (h00 : Mt 0 0 = (toEuclideanLin M0).singularValues 0)
                (hrow : ∀ j : Fin n₀, Mt 0 j.succ = 0)
                (hcol : ∀ i : Fin m₀, Mt i.succ 0 = 0)
                (hsub_sv : ∀ k : Fin (min m₀ n₀),
                  (toEuclideanLin M0).singularValues (k.val + 1) =
                    (toEuclideanLin (Mt.submatrix Fin.succ Fin.succ)).singularValues k)
                (hsub_eval : Mt.submatrix Fin.succ Fin.succ =
                  (FullSVD.mk U' (fun k : Fin (min m₀ n₀) ↦
                    (toEuclideanLin (Mt.submatrix Fin.succ Fin.succ)).singularValues k) V').eval),
                M0 = (FullSVD.mk U_full (fun i : Fin (min (m₀ + 1) (n₀ + 1)) ↦
                  (toEuclideanLin M0).singularValues i) V_full).eval := by
              intro M0 Mt hMt h00 hrow hcol hsub_sv hsub_eval
              let Dfull : FullSVD (m₀ + 1) (n₀ + 1) :=
                FullSVD.mk U_full (fun i : Fin (min (m₀ + 1) (n₀ + 1)) ↦
                  (toEuclideanLin M0).singularValues i) V_full
              have hM0 : M0 = U₀ * Mt * V₀ᵀ := by
                rw [hMt]
                calc M0 = (U₀ * U₀ᵀ) * M0 * (V₀ * V₀ᵀ) := by
                      rw [hU₀r, hV₀r, Matrix.one_mul, Matrix.mul_one]
                  _ = U₀ * (U₀ᵀ * M0 * V₀) * V₀ᵀ := by simp only [Matrix.mul_assoc]
              have hMt_eq : Mt = liftOrthogonalSucc U' * Dfull.sigmaMatrix *
                  (liftOrthogonalSucc V')ᵀ := by
                ext i j
                rw [Matrix.mul_apply, Fin.sum_univ_succ]
                have hrow_mul : ∀ b : Fin (n₀ + 1),
                    (liftOrthogonalSucc U' * Dfull.sigmaMatrix) i b =
                      Fin.cases
                        (Fin.cases ((toEuclideanLin M0).singularValues 0) (fun _ ↦ 0) b)
                        (fun i' ↦ Fin.cases 0 (fun b' ↦
                          (U' * (FullSVD.mk U' (fun k : Fin (min m₀ n₀) ↦
                            (toEuclideanLin (Mt.submatrix Fin.succ Fin.succ)).singularValues k)
                            V').sigmaMatrix) i' b') b) i := fun b ↦ by
                  rw [Matrix.mul_apply, Fin.sum_univ_succ]
                  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
                  · simp [Dfull, liftOrthogonalSucc, FullSVD.sigmaMatrix_apply]
                  · simp [Dfull, liftOrthogonalSucc, FullSVD.sigmaMatrix_apply]
                  · simp [Dfull, liftOrthogonalSucc, FullSVD.sigmaMatrix_apply]
                  · simp only [Dfull, liftOrthogonalSucc, Matrix.of_apply, Fin.cases_zero,
                      Fin.cases_succ, zero_mul, zero_add, Matrix.mul_apply]
                    refine Finset.sum_congr rfl fun a' _ ↦ ?_
                    congr 1
                    simp only [FullSVD.sigmaMatrix_apply, Fin.val_succ, Nat.add_right_cancel_iff]
                    split_ifs with h
                    · exact hsub_sv ⟨a'.val, Nat.lt_min.2 ⟨a'.isLt, h ▸ b'.isLt⟩⟩
                    · rfl
                simp_rw [hrow_mul]
                refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
                · simp [liftOrthogonalSucc, h00]
                · simp [liftOrthogonalSucc, hrow j']
                · simp [liftOrthogonalSucc, hcol i']
                · simp only [liftOrthogonalSucc, Matrix.of_apply, Matrix.transpose_apply,
                    Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
                  have hij := congrFun (congrFun hsub_eval i') j'
                  rw [FullSVD.eval_def, Matrix.mul_apply] at hij
                  simpa [Matrix.submatrix_apply] using hij
              change M0 = Dfull.eval
              rw [hM0, hMt_eq, FullSVD.eval_def]
              simp only [Dfull, U_full, V_full, Matrix.transpose_mul, Matrix.mul_assoc]
            refine ⟨U_full, V_full, hU_full_mem, hV_full_mem,
              hreconstruct X Xt rfl hXt00 hXtrow hXtcol
                (fun k ↦ by rw [← hXt_sv, hX'_sv.2 k]) hX'_eq,
              hreconstruct Y Yt rfl hYt00 hYtrow hYtcol
                (fun k ↦ by rw [← hYt_sv, hY'_sv.2 k]) hY'_eq⟩

/-- **Simultaneous orthogonal SVD characterization at von Neumann equality** (Lewis 1995,
Theorem 2.2): if `⟪X, Y⟫_ℝ = ⟪X.singularValuesVec, Y.singularValuesVec⟫_ℝ`, then `X` and `Y`
admit a simultaneous orthogonal SVD `X = U * diagRect m n X.singularValuesVec * Vᵀ` and
`Y = U * diagRect m n Y.singularValuesVec * Vᵀ`. -/
theorem exists_svd_diagRect_eq_of_inner_eq_sum_singularValuesVec [DecidableEq m] [DecidableEq n]
    {X Y : Matrix m n ℝ}
    (heq : ⟪X, Y⟫_ℝ = ⟪X.singularValuesVec, Y.singularValuesVec⟫_ℝ) :
    ∃ (U : Matrix.orthogonalGroup m ℝ) (V : Matrix.orthogonalGroup n ℝ),
      X = (U : Matrix m m ℝ) * diagRect m n X.singularValuesVec * (V : Matrix n n ℝ)ᵀ ∧
      Y = (U : Matrix m m ℝ) * diagRect m n Y.singularValuesVec * (V : Matrix n n ℝ)ᵀ := by
  let eM := Fintype.equivFin m
  let eN := Fintype.equivFin n
  let X' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ := X.submatrix eM.symm eN.symm
  let Y' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ := Y.submatrix eM.symm eN.symm
  have hsv_sub : ∀ A : Matrix m n ℝ, ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      (toEuclideanLin (A.submatrix eM.symm eN.symm)).singularValues i = A.singularValuesVec i := by
    intro A i
    let eM' : EuclideanSpace ℝ (Fin (Fintype.card m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ m :=
      LinearIsometryEquiv.piLpCongrLeft (p := 2) ℝ ℝ eM.symm
    let eN' : EuclideanSpace ℝ (Fin (Fintype.card n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
      LinearIsometryEquiv.piLpCongrLeft (p := 2) ℝ ℝ eN.symm
    have hconj : (A.submatrix eM.symm eN.symm).toEuclideanLin =
        (eM'.symm : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card m))) ∘ₗ
          A.toEuclideanLin ∘ₗ
          (eN' : EuclideanSpace ℝ (Fin (Fintype.card n)) →ₗ[ℝ] EuclideanSpace ℝ n) := by
      ext x a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eM', eN',
        LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      calc ∑ j : Fin (Fintype.card n), A (eM.symm a) (eN.symm j) * x.ofLp j
          = ∑ j : Fin (Fintype.card n), A (eM.symm a) (eN.symm j) * x.ofLp (eN (eN.symm j)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [eN.apply_symm_apply]
        _ = ∑ j : n, A (eM.symm a) j * x.ofLp (eN j) :=
            eN.symm.sum_comp fun j ↦ A (eM.symm a) j * x.ofLp (eN j)
    rw [singularValuesVec_apply, hconj, LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  have htr' : (X'ᵀ * Y').trace = ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
      (toEuclideanLin X').singularValues i * (toEuclideanLin Y').singularValues i := by
    have htr : (X'ᵀ * Y').trace = (Xᵀ * Y).trace := by
      change (Xᵀ.submatrix eN.symm eM.symm * Y.submatrix eM.symm eN.symm).trace = (Xᵀ * Y).trace
      rw [Matrix.submatrix_mul_equiv Xᵀ Y eN.symm eM.symm eN.symm, Matrix.trace]
      exact Equiv.sum_comp eN.symm fun j ↦ (Xᵀ * Y) j j
    rw [htr, ← frobenius_inner_eq_trace_transpose_mul, heq, inner_singularValuesVec_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsv_sub X i, hsv_sub Y i]; rfl
  obtain ⟨U', V', hU'_mem, hV'_mem, hX'_eq, hY'_eq⟩ :=
    exists_simultaneous_fullSVD_fin (Fintype.card m + Fintype.card n) rfl htr'
  let U : Matrix m m ℝ := U'.submatrix eM eM
  let V : Matrix n n ℝ := V'.submatrix eN eN
  have hU_mem : U ∈ Matrix.orthogonalGroup m ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    rw [show U * Uᵀ = (U' * U'ᵀ).submatrix eM eM from Matrix.submatrix_mul_equiv U' U'ᵀ eM eM eM,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hU'_mem, Matrix.submatrix_one_equiv]
  have hV_mem : V ∈ Matrix.orthogonalGroup n ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    rw [show V * Vᵀ = (V' * V'ᵀ).submatrix eN eN from Matrix.submatrix_mul_equiv V' V'ᵀ eN eN eN,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hV'_mem, Matrix.submatrix_one_equiv]
  have hconj_back : ∀ (A : Matrix m n ℝ),
      A.submatrix eM.symm eN.symm =
        (FullSVD.mk U' (fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
          (toEuclideanLin (A.submatrix eM.symm eN.symm)).singularValues i) V').eval →
      A = U * diagRect m n A.singularValuesVec * Vᵀ := fun A hA ↦ by
    let D : FullSVD (Fintype.card m) (Fintype.card n) :=
      FullSVD.mk U' (fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
        (toEuclideanLin (A.submatrix eM.symm eN.symm)).singularValues i) V'
    have hdiag : D.sigmaMatrix.submatrix eM eN = diagRect m n A.singularValuesVec := by
      ext i j
      simp only [D, Matrix.submatrix_apply, FullSVD.sigmaMatrix_apply, diagRect_apply]
      split_ifs with h
      · exact hsv_sub A ⟨(eM i : ℕ), Nat.lt_min.2 ⟨(eM i).isLt, h ▸ (eN j).isLt⟩⟩
      · rfl
    have hA_sub : A = (A.submatrix eM.symm eN.symm).submatrix eM eN := by
      ext i j; simp [eM, eN]
    have hVt : V'ᵀ.submatrix eN eN = Vᵀ := by ext i j; simp [V]
    have hD_eval : A.submatrix eM.symm eN.symm = U' * D.sigmaMatrix * V'ᵀ := by
      simpa [D, FullSVD.eval_def] using hA
    calc A = (A.submatrix eM.symm eN.symm).submatrix eM eN := hA_sub
      _ = (U' * D.sigmaMatrix * V'ᵀ).submatrix eM eN := by rw [hD_eval]
      _ = (U' * D.sigmaMatrix).submatrix eM eN * V'ᵀ.submatrix eN eN :=
          (Matrix.submatrix_mul_equiv (U' * D.sigmaMatrix) V'ᵀ eM eN eN).symm
      _ = U'.submatrix eM eM * D.sigmaMatrix.submatrix eM eN * V'ᵀ.submatrix eN eN := by
          rw [← Matrix.submatrix_mul_equiv U' D.sigmaMatrix eM eM eN]
      _ = U * diagRect m n A.singularValuesVec * Vᵀ := by rw [hdiag, hVt]
  exact ⟨⟨U, hU_mem⟩, ⟨V, hV_mem⟩, hconj_back X hX'_eq, hconj_back Y hY'_eq⟩

/-- **Exact `iff` simultaneous SVD characterization of von Neumann equality**. -/
theorem inner_eq_inner_singularValuesVec_iff [DecidableEq m] [DecidableEq n]
    (X Y : Matrix m n ℝ) :
    ⟪X, Y⟫_ℝ = ⟪X.singularValuesVec, Y.singularValuesVec⟫_ℝ ↔
      ∃ (U : Matrix.orthogonalGroup m ℝ) (V : Matrix.orthogonalGroup n ℝ),
        X = (U : Matrix m m ℝ) * diagRect m n X.singularValuesVec * (V : Matrix n n ℝ)ᵀ ∧
        Y = (U : Matrix m m ℝ) * diagRect m n Y.singularValuesVec * (V : Matrix n n ℝ)ᵀ := by
  refine ⟨exists_svd_diagRect_eq_of_inner_eq_sum_singularValuesVec, ?_⟩
  rintro ⟨U, V, hX, hY⟩
  conv_lhs => rw [hX, hY]
  rw [inner_orthogonal_mul_transpose U V, inner_diagRect_diagRect]

end

end Matrix
