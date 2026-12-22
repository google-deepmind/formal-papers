/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.SumOfSquares.MomentCone
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Submodular and Polymatroid Metrics for Additive Positive Semidefinite Matrix Families

This module develops monotonicity, submodularity, and polymatroid rank theory for classical
matrix functionals evaluated on partial sums `S ↦ ∑ j ∈ S, M j` (and regularized partial sums
`S ↦ A₀ + ∑ j ∈ S, M j` with `A₀.PosDef`) of families `M : V → Matrix n n ℝ` of real symmetric
positive semidefinite matrices:

1. **Trace modularity**: partial sums of PSD matrices remain PSD, and `S ↦ (∑ j ∈ S, M j).trace`
   is modular, monotone, and a polymatroid rank function.
2. **Range, kernel, and rank submodularity**: building on `Matrix.PosSemidef.ker_add_eq_inf` and
   `Matrix.PosSemidef.rank_le_rank_add_left`
   (`PaperLib.Optimization.SumOfSquares.MomentCone`), the range of `A + B` is the join of the
   ranges; hence `(A + B).rank + finrank ℝ (range A ⊓ range B) = A.rank + B.rank`, and
   `S ↦ (∑ j ∈ S, M j).rank` is a polymatroid rank function (in both `ℕ` and `ℝ`), with a
   `2 × 2` non-PSD sharpness counterexample.
3. **Log-determinant monotonicity, diminishing returns, and submodularity**: combining the
   directional derivative of `log det` (`Matrix.hasDerivAt_log_det_add_smul_at`), Loewner
   antitonicity of matrix inversion (`Matrix.PosDef.inv_le_inv`), and PSD trace nonnegativity
   (`Matrix.PosSemidef.trace_mul_nonneg`) yields Loewner monotonicity and diminishing returns of
   `log det`, establishing submodularity and polymatroid structure for regularized sums
   `S ↦ Real.log (A₀ + ∑ j ∈ S, M j).det`, subset monotonicity and diminishing returns on
   unregularized positive-definite subsets, and global monotonicity and submodularity of the
   extended-real log-determinant `Matrix.logDetEReal (∑ j ∈ S, M j)` into `EReal`.
4. **Sharpness and real-valued obstruction witnesses**: explicit `2 × 2` diagonal PSD families
   demonstrating that neither totalized `Real.log (∑ j ∈ S, M j).det` nor any real-constant
   replacement `c : ℝ` on rank-deficient subsets can remain monotone or submodular.

## Main declarations

- **Additive PSD sums and trace**: `Matrix.posSemidef_sum_of_posSemidef`,
  `Matrix.trace_sum_eq_sum_trace`, `Matrix.monotone_trace_sum_of_posSemidef`,
  `Matrix.trace_sum_union_add_inter`, `Matrix.isSubmodular_trace_sum`,
  `Matrix.isPolymatroidFn_trace_sum_of_posSemidef`.
- **Range and rank submodularity**: `Matrix.PosSemidef.range_mulVecLin_add`,
  `Matrix.PosSemidef.rank_add_add_finrank_inf_range`,
  `Matrix.PosSemidef.rank_add_sub_rank_eq_sub_finrank_inf_range`,
  `Matrix.PosSemidef.range_mulVecLin_sum`, `Matrix.monotone_rank_sum_of_posSemidef`,
  `Matrix.monotone_cast_rank_sum_of_posSemidef`, `Matrix.rank_sum_union_add_inter_le`,
  `Matrix.isSubmodular_rank_sum_of_posSemidef`, `Matrix.isSubmodular_cast_rank_sum_of_posSemidef`,
  `Matrix.isPolymatroidFn_rank_sum_of_posSemidef`,
  `Matrix.isPolymatroidFn_cast_rank_sum_of_posSemidef`,
  `Matrix.not_monotone_rank_sum_non_posSemidef`.
- **Log-determinant monotonicity, diminishing returns, and extended-real submodularity**:
  `Matrix.log_det_le_log_det_add_of_posDef_posSemidef`, `Matrix.log_det_add_add_sub_le`,
  `Matrix.monotone_log_det_add_sum_of_posDef_posSemidef`,
  `Matrix.isSubmodular_log_det_add_sum_of_posDef_posSemidef`,
  `Matrix.isPolymatroidFn_log_det_add_sum_sub`, `Matrix.log_det_sum_le_of_posDef_subset`,
  `Matrix.log_det_sum_marginalReturn_le_of_posDef`, `Matrix.logDetEReal`,
  `Matrix.logDetEReal_def`, `Matrix.logDetEReal_of_posDef`, `Matrix.logDetEReal_of_not_posDef`,
  `Matrix.logDetEReal_ne_top`, `Matrix.logDetEReal_eq_neg_negLogDetEReal`,
  `Matrix.monotone_logDetEReal_sum_of_posSemidef`,
  `Matrix.isSubmodular_logDetEReal_sum_of_posSemidef`,
  `Matrix.not_monotone_and_not_isSubmodular_real_log_det_sum`,
  `Matrix.forall_const_exists_posSemidef_not_isSubmodular_log_det_ext`.

## References

* Mohamad H. Kazma, Ahmad F. Taha, *Multilinear Extensions in Submodular Optimization for
  Optimal Sensor Scheduling in Nonlinear Networks*, arXiv:2408.03833 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped MatrixOrder

namespace Matrix

/-! ### 1. Additive PSD Matrix Sums and Trace Modularity -/

section AdditiveTrace

variable {V n : Type*}

/-- A finite sum of real positive semidefinite matrices over a `Finset` is positive semidefinite. -/
theorem posSemidef_sum_of_posSemidef {M : V → Matrix n n ℝ} {S : Finset V}
    (hM : ∀ j ∈ S, (M j).PosSemidef) : (∑ j ∈ S, M j).PosSemidef :=
  posSemidef_sum S hM

variable [Fintype n]

/-- The trace of a finite sum of square matrices equals the sum of their traces. -/
theorem trace_sum_eq_sum_trace (M : V → Matrix n n ℝ) (S : Finset V) :
    (∑ j ∈ S, M j).trace = ∑ j ∈ S, (M j).trace := by
  simp

/-- For a family of positive semidefinite matrices, `S ↦ (∑ j ∈ S, M j).trace` is monotone with
respect to `Finset` inclusion. -/
theorem monotone_trace_sum_of_posSemidef {M : V → Matrix n n ℝ} (hM : ∀ j, (M j).PosSemidef) :
    Monotone (fun S : Finset V ↦ (∑ j ∈ S, M j).trace) := by
  intro S T hST
  dsimp only
  rw [trace_sum_eq_sum_trace, trace_sum_eq_sum_trace]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ (hM j).trace_nonneg

variable [DecidableEq V]

/-- Modularity of the trace of partial sums:
`(∑ j ∈ S ∪ T, M j).trace + (∑ j ∈ S ∩ T, M j).trace =
(∑ j ∈ S, M j).trace + (∑ j ∈ T, M j).trace`. -/
theorem trace_sum_union_add_inter (M : V → Matrix n n ℝ) (S T : Finset V) :
    (∑ j ∈ S ∪ T, M j).trace + (∑ j ∈ S ∩ T, M j).trace =
      (∑ j ∈ S, M j).trace + (∑ j ∈ T, M j).trace := by
  simp only [trace_sum_eq_sum_trace]
  exact Finset.sum_union_inter

/-- The set function `S ↦ (∑ j ∈ S, M j).trace` is submodular (in fact modular) for every matrix
family `M`. -/
theorem isSubmodular_trace_sum (M : V → Matrix n n ℝ) :
    TauCeti.IsSubmodular (fun S : Finset V ↦ (∑ j ∈ S, M j).trace) :=
  (TauCeti.isSubmodular_def _).mpr fun S T ↦ (trace_sum_union_add_inter M S T).le

/-- For a family of positive semidefinite matrices, `S ↦ (∑ j ∈ S, M j).trace` is a polymatroid
rank function. -/
theorem isPolymatroidFn_trace_sum_of_posSemidef {M : V → Matrix n n ℝ}
    (hM : ∀ j, (M j).PosSemidef) :
    IsPolymatroidFn (fun S : Finset V ↦ (∑ j ∈ S, M j).trace) :=
  ⟨by simp, monotone_trace_sum_of_posSemidef hM, isSubmodular_trace_sum M⟩

end AdditiveTrace

/-! ### 2. Range and Rank Submodularity for PSD Matrix Sums -/

section RangeKernelRank

variable {n : Type*} [Fintype n]

private lemma toEuclideanLin_mem_ker_iff [DecidableEq n] {A : Matrix n n ℝ}
    (x : EuclideanSpace ℝ n) :
    x ∈ LinearMap.ker A.toEuclideanLin ↔ x.ofLp ∈ LinearMap.ker A.mulVecLin := by
  simp only [LinearMap.mem_ker, toEuclideanLin, toLpLin_apply, mulVecLin_apply]
  exact ⟨fun h ↦ by simpa using congrArg WithLp.ofLp h, fun h ↦ by ext i; exact congrFun h i⟩

private lemma toEuclideanLin_mem_range_iff [DecidableEq n] {A : Matrix n n ℝ}
    (y : EuclideanSpace ℝ n) :
    y ∈ LinearMap.range A.toEuclideanLin ↔ y.ofLp ∈ LinearMap.range A.mulVecLin := by
  simp only [LinearMap.mem_range, toEuclideanLin, toLpLin_apply, mulVecLin_apply]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.ofLp, by simpa using congrArg WithLp.ofLp hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨WithLp.toLp 2 x, ?_⟩
    ext i
    exact congrFun hx i

/-- For real positive semidefinite matrices `A` and `B`, the range of `(A + B).mulVecLin` equals
the join (sum) of the ranges of `A.mulVecLin` and `B.mulVecLin`. -/
theorem PosSemidef.range_mulVecLin_add {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    LinearMap.range (A + B).mulVecLin =
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
  classical
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hker_euc : LinearMap.ker (A + B).toEuclideanLin =
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker B.toEuclideanLin := by
    ext x
    simp only [Submodule.mem_inf, toEuclideanLin_mem_ker_iff]
    change x.ofLp ∈ LinearMap.ker (A + B).mulVecLin ↔
      x.ofLp ∈ LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin
    rw [hA.ker_add_eq_inf hB]
  have horth_range : ∀ {M : Matrix n n ℝ}, M.IsHermitian →
      (LinearMap.range M.toEuclideanLin)ᗮ = LinearMap.ker M.toEuclideanLin := fun hM ↦
    (isSymmetric_toEuclideanLin_iff.mpr hM).orthogonal_range
  have hsup_orth : (LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin)ᗮ =
      (LinearMap.range (A + B).toEuclideanLin)ᗮ := by
    rw [← Submodule.inf_orthogonal, horth_range hA.isHermitian, horth_range hB.isHermitian,
      horth_range (hA.add hB).isHermitian, hker_euc]
  have hrange_euc : LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin =
      LinearMap.range (A + B).toEuclideanLin := by
    rw [← Submodule.orthogonal_orthogonal
      (LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin),
      hsup_orth, Submodule.orthogonal_orthogonal]
  refine le_antisymm hle ?_
  intro y hy
  have hy_euc : WithLp.toLp 2 y ∈
      LinearMap.range A.toEuclideanLin ⊔ LinearMap.range B.toEuclideanLin := by
    rw [Submodule.mem_sup] at hy ⊢
    rcases hy with ⟨u, hu, v, hv, rfl⟩
    refine ⟨WithLp.toLp 2 u, (toEuclideanLin_mem_range_iff (WithLp.toLp 2 u)).mpr hu,
      WithLp.toLp 2 v, (toEuclideanLin_mem_range_iff (WithLp.toLp 2 v)).mpr hv, rfl⟩
  rw [hrange_euc, toEuclideanLin_mem_range_iff] at hy_euc
  exact hy_euc

/-- Grassmann rank identity for the sum of two real positive semidefinite matrices:
`(A + B).rank + finrank ℝ (range A ⊓ range B) = A.rank + B.rank`. -/
theorem PosSemidef.rank_add_add_finrank_inf_range {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    (A + B).rank + Module.finrank ℝ ↥(LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin) =
      A.rank + B.rank := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  rw [← hA.range_mulVecLin_add hB, finrank_range_mulVecLin, finrank_range_mulVecLin,
    finrank_range_mulVecLin] at h
  exact h

/-- Real-valued difference form of the PSD sum rank identity:
`((A + B).rank : ℝ) - (A.rank : ℝ) =
(B.rank : ℝ) - finrank ℝ (range A ⊓ range B)`. -/
theorem PosSemidef.rank_add_sub_rank_eq_sub_finrank_inf_range {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((A + B).rank : ℝ) - (A.rank : ℝ) =
      (B.rank : ℝ) -
        (Module.finrank ℝ ↥(LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin) : ℝ) := by
  have hcast : ((A + B).rank : ℝ) +
      (Module.finrank ℝ ↥(LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin) : ℝ) =
      (A.rank : ℝ) + (B.rank : ℝ) := by
    exact_mod_cast hA.rank_add_add_finrank_inf_range hB
  linarith

/-- For any finite family of real positive semidefinite matrices, the range of the partial sum
equals the supremum of the ranges of the summands. -/
theorem PosSemidef.range_mulVecLin_sum {V : Type*} {M : V → Matrix n n ℝ} {S : Finset V}
    (hM : ∀ j ∈ S, (M j).PosSemidef) :
    LinearMap.range (∑ j ∈ S, M j).mulVecLin = ⨆ j ∈ S, LinearMap.range (M j).mulVecLin := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [LinearMap.range_zero]
  | @insert a T ha ih =>
    have ha_psd : (M a).PosSemidef := hM a (Finset.mem_insert_self a T)
    have hT_psd : ∀ j ∈ T, (M j).PosSemidef := fun j hj ↦ hM j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, ha_psd.range_mulVecLin_add (posSemidef_sum T hT_psd),
      ih hT_psd, Finset.iSup_insert]

end RangeKernelRank

section RankSubmodularityFinite

variable {n : Type*} [Finite n]

/-- For a family of positive semidefinite matrices, `S ↦ (∑ j ∈ S, M j).rank` is monotone in `ℕ`. -/
theorem monotone_rank_sum_of_posSemidef {V : Type*} {M : V → Matrix n n ℝ}
    (hM : ∀ j, (M j).PosSemidef) :
    Monotone (fun S : Finset V ↦ (∑ j ∈ S, M j).rank) := by
  intro S T hST
  dsimp only
  classical
  have hsum : ∑ j ∈ T, M j = (∑ j ∈ S, M j) + ∑ j ∈ T \ S, M j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]
  rw [hsum]
  exact (posSemidef_sum S fun j _ ↦ hM j).rank_le_rank_add_left
    (posSemidef_sum (T \ S) fun j _ ↦ hM j)

/-- For a family of positive semidefinite matrices, `S ↦ ((∑ j ∈ S, M j).rank : ℝ)` is monotone. -/
theorem monotone_cast_rank_sum_of_posSemidef {V : Type*} {M : V → Matrix n n ℝ}
    (hM : ∀ j, (M j).PosSemidef) :
    Monotone (fun S : Finset V ↦ ((∑ j ∈ S, M j).rank : ℝ)) :=
  fun _ _ hST ↦ Nat.mono_cast (monotone_rank_sum_of_posSemidef hM hST)

/-- Submodular inequality for the rank of partial sums of positive semidefinite matrices:
`(∑ j ∈ S ∪ T, M j).rank + (∑ j ∈ S ∩ T, M j).rank ≤ (∑ j ∈ S, M j).rank + (∑ j ∈ T, M j).rank`. -/
theorem rank_sum_union_add_inter_le {V : Type*} [DecidableEq V] {M : V → Matrix n n ℝ}
    (hM : ∀ j, (M j).PosSemidef) (S T : Finset V) :
    (∑ j ∈ S ∪ T, M j).rank + (∑ j ∈ S ∩ T, M j).rank ≤
      (∑ j ∈ S, M j).rank + (∑ j ∈ T, M j).rank := by
  have := Fintype.ofFinite n
  have hU : LinearMap.range (∑ j ∈ S ∪ T, M j).mulVecLin =
      LinearMap.range (∑ j ∈ S, M j).mulVecLin ⊔ LinearMap.range (∑ j ∈ T, M j).mulVecLin := by
    rw [PosSemidef.range_mulVecLin_sum fun j _ ↦ hM j,
      PosSemidef.range_mulVecLin_sum fun j _ ↦ hM j,
      PosSemidef.range_mulVecLin_sum fun j _ ↦ hM j, Finset.iSup_union]
  have hI : LinearMap.range (∑ j ∈ S ∩ T, M j).mulVecLin ≤
      LinearMap.range (∑ j ∈ S, M j).mulVecLin ⊓ LinearMap.range (∑ j ∈ T, M j).mulVecLin := by
    rw [PosSemidef.range_mulVecLin_sum fun j _ ↦ hM j,
      PosSemidef.range_mulVecLin_sum fun j _ ↦ hM j,
      PosSemidef.range_mulVecLin_sum fun j _ ↦ hM j]
    refine le_inf (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.inter_subset_left hj) le_rfl)
      (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.inter_subset_right hj) le_rfl)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (∑ j ∈ S, M j).mulVecLin) (LinearMap.range (∑ j ∈ T, M j).mulVecLin)
  rw [← hU] at hgrass
  have hmono := Submodule.finrank_mono hI
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    ← finrank_range_mulVecLin]
  omega

/-- For a family of positive semidefinite matrices, `S ↦ (∑ j ∈ S, M j).rank` is submodular in `ℕ`.
-/
theorem isSubmodular_rank_sum_of_posSemidef {V : Type*} [DecidableEq V] {M : V → Matrix n n ℝ}
    (hM : ∀ j, (M j).PosSemidef) :
    TauCeti.IsSubmodular (fun S : Finset V ↦ (∑ j ∈ S, M j).rank) :=
  (TauCeti.isSubmodular_def _).mpr fun S T ↦ rank_sum_union_add_inter_le hM S T

/-- For a family of positive semidefinite matrices, `S ↦ ((∑ j ∈ S, M j).rank : ℝ)` is submodular.
-/
theorem isSubmodular_cast_rank_sum_of_posSemidef {V : Type*} [DecidableEq V] {M : V → Matrix n n ℝ}
    (hM : ∀ j, (M j).PosSemidef) :
    TauCeti.IsSubmodular (fun S : Finset V ↦ ((∑ j ∈ S, M j).rank : ℝ)) :=
  (TauCeti.isSubmodular_def _).mpr fun S T ↦ by
    simpa only [Nat.cast_add] using Nat.mono_cast (α := ℝ) (rank_sum_union_add_inter_le hM S T)

/-- For a family of positive semidefinite matrices, `S ↦ (∑ j ∈ S, M j).rank` is a `ℕ`-valued
polymatroid rank function. -/
theorem isPolymatroidFn_rank_sum_of_posSemidef {V : Type*} [DecidableEq V] {M : V → Matrix n n ℝ}
    (hM : ∀ j, (M j).PosSemidef) :
    IsPolymatroidFn (fun S : Finset V ↦ (∑ j ∈ S, M j).rank) :=
  ⟨by simp, monotone_rank_sum_of_posSemidef hM, isSubmodular_rank_sum_of_posSemidef hM⟩

/-- For a family of positive semidefinite matrices, `S ↦ ((∑ j ∈ S, M j).rank : ℝ)` is a
`ℝ`-valued polymatroid rank function. -/
theorem isPolymatroidFn_cast_rank_sum_of_posSemidef {V : Type*} [DecidableEq V]
    {M : V → Matrix n n ℝ} (hM : ∀ j, (M j).PosSemidef) :
    IsPolymatroidFn (fun S : Finset V ↦ ((∑ j ∈ S, M j).rank : ℝ)) :=
  ⟨by simp, monotone_cast_rank_sum_of_posSemidef hM, isSubmodular_cast_rank_sum_of_posSemidef hM⟩

end RankSubmodularityFinite

/-! ### 3. Log-Determinant Monotonicity, Diminishing Returns, and Submodularity -/

section LogDetSubmodularity

private lemma posDef_add_smul_of_nonneg {n : Type*} {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : (A + t • B).PosDef :=
  hA.add_posSemidef (hB.smul ht)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Loewner monotonicity of `log det`**: for positive definite `A` and positive semidefinite `B`,
`Real.log A.det ≤ Real.log (A + B).det`. -/
theorem log_det_le_log_det_add_of_posDef_posSemidef {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.PosSemidef) : Real.log A.det ≤ Real.log (A + B).det := by
  let f : ℝ → ℝ := fun t ↦ Real.log (A + t • B).det
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (((A + t • B)⁻¹ * B).trace) t := fun t ht ↦
    hasDerivAt_log_det_add_smul_at (posDef_add_smul_of_nonneg hA hB ht.1)
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦
        (posDef_add_smul_of_nonneg hA hB (interior_subset ht).1).inv.posSemidef.trace_mul_nonneg hB)
  simpa only [f, zero_smul, add_zero, one_smul] using
    hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

/-- **Diminishing returns of `log det`**: for positive definite `A` and positive semidefinite
`B, C`, `Real.log (A + B + C).det - Real.log (A + B).det ≤ Real.log (A + C).det - Real.log A.det`.
-/
theorem log_det_add_add_sub_le {A B C : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) :
    Real.log (A + B + C).det - Real.log (A + B).det ≤ Real.log (A + C).det - Real.log A.det := by
  let g : ℝ → ℝ := fun t ↦ Real.log (A + t • C).det - Real.log ((A + B) + t • C).det
  have hAB : (A + B).PosDef := hA.add_posSemidef hB
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((((A + t • C)⁻¹ - (A + B + t • C)⁻¹) * C).trace) t := fun t ht ↦ by
    have h1 := hasDerivAt_log_det_add_smul_at (posDef_add_smul_of_nonneg hA hC ht.1)
    have h2 := hasDerivAt_log_det_add_smul_at (posDef_add_smul_of_nonneg hAB hC ht.1)
    convert h1.sub h2 using 1
    rw [Matrix.sub_mul, trace_sub]
  have hcont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have hAt : (A + t • C).PosDef := posDef_add_smul_of_nonneg hA hC (interior_subset ht).1
    have hle : A + t • C ≤ A + B + t • C := by
      rw [Matrix.le_iff]
      simpa only [show A + B + t • C - (A + t • C) = B by abel] using hB
    have hinv_diff : ((A + t • C)⁻¹ - (A + B + t • C)⁻¹).PosSemidef :=
      Matrix.le_iff.mp (hAt.inv_le_inv hle)
    exact hinv_diff.trace_mul_nonneg hC
  have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [g, zero_smul, add_zero, one_smul] at h01
  linarith

/-- For positive definite `A₀` and a family of positive semidefinite matrices `M`,
`S ↦ Real.log (A₀ + ∑ j ∈ S, M j).det` is monotone with respect to `Finset` inclusion. -/
theorem monotone_log_det_add_sum_of_posDef_posSemidef {V : Type*} {A₀ : Matrix n n ℝ}
    (hA₀ : A₀.PosDef) {M : V → Matrix n n ℝ} (hM : ∀ j, (M j).PosSemidef) :
    Monotone (fun S : Finset V ↦ Real.log (A₀ + ∑ j ∈ S, M j).det) := by
  intro S T hST
  dsimp only
  classical
  have hsum : A₀ + ∑ j ∈ T, M j = (A₀ + ∑ j ∈ S, M j) + ∑ j ∈ T \ S, M j := by
    rw [add_assoc, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]
  rw [hsum]
  exact log_det_le_log_det_add_of_posDef_posSemidef
    (hA₀.add_posSemidef (posSemidef_sum S fun j _ ↦ hM j))
    (posSemidef_sum (T \ S) fun j _ ↦ hM j)

/-- For positive definite `A₀` and a family of positive semidefinite matrices `M`,
`S ↦ Real.log (A₀ + ∑ j ∈ S, M j).det` is submodular. -/
theorem isSubmodular_log_det_add_sum_of_posDef_posSemidef {V : Type*} [DecidableEq V]
    {A₀ : Matrix n n ℝ} (hA₀ : A₀.PosDef) {M : V → Matrix n n ℝ} (hM : ∀ j, (M j).PosSemidef) :
    TauCeti.IsSubmodular (fun S : Finset V ↦ Real.log (A₀ + ∑ j ∈ S, M j).det) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST s hs
  have hsS : s ∉ S := fun h ↦ hs (hST h)
  have hsumT : A₀ + ∑ j ∈ T, M j = (A₀ + ∑ j ∈ S, M j) + ∑ j ∈ T \ S, M j := by
    rw [add_assoc, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]
  simp only [marginalReturn_def, Finset.sum_insert hs, Finset.sum_insert hsS]
  have h1 : A₀ + (M s + ∑ j ∈ T, M j) = (A₀ + ∑ j ∈ S, M j) + (∑ j ∈ T \ S, M j) + M s := by
    rw [← hsumT]; abel
  have h2 : A₀ + (M s + ∑ j ∈ S, M j) = (A₀ + ∑ j ∈ S, M j) + M s := by abel
  rw [h1, h2, hsumT]
  exact log_det_add_add_sub_le
    (hA₀.add_posSemidef (posSemidef_sum S fun j _ ↦ hM j))
    (posSemidef_sum (T \ S) fun j _ ↦ hM j) (hM s)

/-- The normalized regularized log-determinant
`S ↦ Real.log (A₀ + ∑ j ∈ S, M j).det - Real.log A₀.det` is a polymatroid rank function. -/
theorem isPolymatroidFn_log_det_add_sum_sub {V : Type*} [DecidableEq V] {A₀ : Matrix n n ℝ}
    (hA₀ : A₀.PosDef) {M : V → Matrix n n ℝ} (hM : ∀ j, (M j).PosSemidef) :
    IsPolymatroidFn (fun S : Finset V ↦ Real.log (A₀ + ∑ j ∈ S, M j).det - Real.log A₀.det) := by
  refine ⟨by simp, fun S T hST ↦
    sub_le_sub_right (monotone_log_det_add_sum_of_posDef_posSemidef hA₀ hM hST) _, ?_⟩
  have hsub := isSubmodular_log_det_add_sum_of_posDef_posSemidef hA₀ hM
  refine (TauCeti.isSubmodular_def _).mpr fun S T ↦ ?_
  have h := hsub.apply S T
  linarith

/-- Unregularized subset monotonicity of `log det`: if `A ⊆ B` and `∑ j ∈ A, M j` is positive
definite, then `Real.log (∑ j ∈ A, M j).det ≤ Real.log (∑ j ∈ B, M j).det`. -/
theorem log_det_sum_le_of_posDef_subset {V : Type*} {M : V → Matrix n n ℝ}
    (hM : ∀ j, (M j).PosSemidef) {A B : Finset V} (hAB : A ⊆ B)
    (hApd : (∑ j ∈ A, M j).PosDef) :
    Real.log (∑ j ∈ A, M j).det ≤ Real.log (∑ j ∈ B, M j).det := by
  classical
  have hsum : ∑ j ∈ B, M j = (∑ j ∈ A, M j) + ∑ j ∈ B \ A, M j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAB]
  rw [hsum]
  exact log_det_le_log_det_add_of_posDef_posSemidef hApd
    (posSemidef_sum (B \ A) fun j _ ↦ hM j)

/-- Unregularized diminishing returns of `log det` on positive-definite subsets: if `A ⊆ B`,
`s ∉ B`, and `∑ j ∈ A, M j` is positive definite, then
`Real.log (∑ j ∈ insert s B, M j).det - Real.log (∑ j ∈ B, M j).det ≤
Real.log (∑ j ∈ insert s A, M j).det - Real.log (∑ j ∈ A, M j).det`. -/
theorem log_det_sum_marginalReturn_le_of_posDef {V : Type*} [DecidableEq V]
    {M : V → Matrix n n ℝ} (hM : ∀ j, (M j).PosSemidef) {A B : Finset V} (hAB : A ⊆ B)
    {s : V} (hs : s ∉ B) (hApd : (∑ j ∈ A, M j).PosDef) :
    Real.log (∑ j ∈ insert s B, M j).det - Real.log (∑ j ∈ B, M j).det ≤
      Real.log (∑ j ∈ insert s A, M j).det - Real.log (∑ j ∈ A, M j).det := by
  have hsA : s ∉ A := fun h ↦ hs (hAB h)
  have hsumB : ∑ j ∈ B, M j = (∑ j ∈ A, M j) + ∑ j ∈ B \ A, M j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAB]
  rw [Finset.sum_insert hs, Finset.sum_insert hsA, hsumB, add_comm (M s), add_comm (M s)]
  exact log_det_add_add_sub_le hApd (posSemidef_sum (B \ A) fun j _ ↦ hM j) (hM s)

/-! ### 4. Extended-Real Log-Determinant and Global PSD Submodularity -/

/-- Extended-real log-determinant: `(Real.log A.det : EReal)` when `A.PosDef`, and `⊥` (`-∞`)
otherwise, complementing `Matrix.negLogDetEReal`. -/
def logDetEReal (A : Matrix n n ℝ) : EReal := by
  classical
  exact if A.PosDef then ((Real.log A.det : ℝ) : EReal) else ⊥

/-- Definitional unfolding of `logDetEReal` using any `Decidable` instance on `A.PosDef`. -/
lemma logDetEReal_def (A : Matrix n n ℝ) [Decidable A.PosDef] :
    logDetEReal A = if A.PosDef then ((Real.log A.det : ℝ) : EReal) else ⊥ := by
  dsimp [logDetEReal]; congr!

/-- On a positive definite matrix `A`, `logDetEReal A` equals `(Real.log A.det : EReal)`. -/
@[simp, grind =]
lemma logDetEReal_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) :
    logDetEReal A = ((Real.log A.det : ℝ) : EReal) := by
  classical simp [logDetEReal, hA]

/-- On a non-positive-definite matrix `A`, `logDetEReal A = ⊥`. -/
@[simp, grind =]
lemma logDetEReal_of_not_posDef {A : Matrix n n ℝ} (hA : ¬ A.PosDef) :
    logDetEReal A = ⊥ := by
  classical simp [logDetEReal, hA]

/-- `logDetEReal A` never takes the value `⊤`. -/
@[simp]
lemma logDetEReal_ne_top (A : Matrix n n ℝ) : logDetEReal A ≠ ⊤ := by
  by_cases hA : A.PosDef
  · rw [logDetEReal_of_posDef hA]; exact EReal.coe_ne_top _
  · rw [logDetEReal_of_not_posDef hA]; exact bot_ne_top

/-- `logDetEReal` is the pointwise negation of `Matrix.negLogDetEReal`. -/
theorem logDetEReal_eq_neg_negLogDetEReal (A : Matrix n n ℝ) :
    logDetEReal A = -negLogDetEReal A := by
  by_cases hA : A.PosDef
  · rw [logDetEReal_of_posDef hA, negLogDetEReal_of_posDef hA, ← EReal.coe_neg, neg_neg]
  · rw [logDetEReal_of_not_posDef hA, negLogDetEReal_of_not_posDef hA, EReal.neg_top]

/-- Global monotonicity of `S ↦ logDetEReal (∑ j ∈ S, M j)` in `EReal` for every family of real
positive semidefinite matrices (including rank-deficient ones). -/
theorem monotone_logDetEReal_sum_of_posSemidef {V : Type*} {M : V → Matrix n n ℝ}
    (hM : ∀ j, (M j).PosSemidef) :
    Monotone (fun S : Finset V ↦ logDetEReal (∑ j ∈ S, M j)) := by
  intro S T hST
  dsimp only
  by_cases hSpd : (∑ j ∈ S, M j).PosDef
  · classical
    have hsum : ∑ j ∈ T, M j = (∑ j ∈ S, M j) + ∑ j ∈ T \ S, M j := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]
    have hTpd : (∑ j ∈ T, M j).PosDef :=
      hsum ▸ hSpd.add_posSemidef (posSemidef_sum (T \ S) fun j _ ↦ hM j)
    rw [logDetEReal_of_posDef hSpd, logDetEReal_of_posDef hTpd, EReal.coe_le_coe_iff]
    exact log_det_sum_le_of_posDef_subset hM hST hSpd
  · rw [logDetEReal_of_not_posDef hSpd]
    exact bot_le

/-- Global submodularity of `S ↦ logDetEReal (∑ j ∈ S, M j)` in `EReal` for every family of real
positive semidefinite matrices (including rank-deficient ones). -/
theorem isSubmodular_logDetEReal_sum_of_posSemidef {V : Type*} [DecidableEq V]
    {M : V → Matrix n n ℝ} (hM : ∀ j, (M j).PosSemidef) :
    TauCeti.IsSubmodular (fun S : Finset V ↦ logDetEReal (∑ j ∈ S, M j)) := by
  rw [TauCeti.isSubmodular_def]
  intro S T
  by_cases hIpd : (∑ j ∈ S ∩ T, M j).PosDef
  · have hSpd : (∑ j ∈ S, M j).PosDef := by
      have h : ∑ j ∈ S, M j = (∑ j ∈ S ∩ T, M j) + ∑ j ∈ S \ (S ∩ T), M j := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset Finset.inter_subset_left]
      exact h ▸ hIpd.add_posSemidef (posSemidef_sum (S \ (S ∩ T)) fun j _ ↦ hM j)
    have hTpd : (∑ j ∈ T, M j).PosDef := by
      have h : ∑ j ∈ T, M j = (∑ j ∈ S ∩ T, M j) + ∑ j ∈ T \ (S ∩ T), M j := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset Finset.inter_subset_right]
      exact h ▸ hIpd.add_posSemidef (posSemidef_sum (T \ (S ∩ T)) fun j _ ↦ hM j)
    have hUpd : (∑ j ∈ S ∪ T, M j).PosDef := by
      have h : ∑ j ∈ S ∪ T, M j = (∑ j ∈ S, M j) + ∑ j ∈ (S ∪ T) \ S, M j := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset Finset.subset_union_left]
      exact h ▸ hSpd.add_posSemidef (posSemidef_sum ((S ∪ T) \ S) fun j _ ↦ hM j)
    change logDetEReal (∑ j ∈ S ∪ T, M j) + logDetEReal (∑ j ∈ S ∩ T, M j) ≤
      logDetEReal (∑ j ∈ S, M j) + logDetEReal (∑ j ∈ T, M j)
    rw [logDetEReal_of_posDef hUpd, logDetEReal_of_posDef hIpd, logDetEReal_of_posDef hSpd,
      logDetEReal_of_posDef hTpd, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsumS : ∑ j ∈ S, M j = (∑ j ∈ S ∩ T, M j) + ∑ j ∈ S \ T, M j := by
      have hdisj : Disjoint (S ∩ T) (S \ T) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hunion : (S ∩ T) ∪ (S \ T) = S := by ext x; simp
      rw [← Finset.sum_union hdisj, hunion]
    have hsumT : ∑ j ∈ T, M j = (∑ j ∈ S ∩ T, M j) + ∑ j ∈ T \ S, M j := by
      have hdisj : Disjoint (S ∩ T) (T \ S) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      have hunion : (S ∩ T) ∪ (T \ S) = T := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [← Finset.sum_union hdisj, hunion]
    have hsumU : ∑ j ∈ S ∪ T, M j =
        (∑ j ∈ S ∩ T, M j) + (∑ j ∈ S \ T, M j) + ∑ j ∈ T \ S, M j := by
      rw [← hsumS, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
    rw [hsumU, hsumS, hsumT]
    have hBpsd : (∑ j ∈ S \ T, M j).PosSemidef := posSemidef_sum (S \ T) fun j _ ↦ hM j
    have hCpsd : (∑ j ∈ T \ S, M j).PosSemidef := posSemidef_sum (T \ S) fun j _ ↦ hM j
    linarith [log_det_add_add_sub_le hIpd hBpsd hCpsd]
  · change logDetEReal (∑ j ∈ S ∪ T, M j) + logDetEReal (∑ j ∈ S ∩ T, M j) ≤
      logDetEReal (∑ j ∈ S, M j) + logDetEReal (∑ j ∈ T, M j)
    rw [logDetEReal_of_not_posDef hIpd, EReal.add_bot]
    exact bot_le

end LogDetSubmodularity

/-! ### 5. Sharpness and Real-Valued Obstruction Witnesses -/

section SharpnessWitnesses

/-- Sharpness witness for positive semidefiniteness in rank monotonicity: there exists a `2 × 2`
symmetric (non-PSD) family `M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` whose partial-sum rank is not
monotone. -/
theorem not_monotone_rank_sum_non_posSemidef :
    ∃ M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j, (M j).IsSymm) ∧ ¬ Monotone (fun S : Finset (Fin 2) ↦ (∑ j ∈ S, M j).rank) := by
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![diagonal ![1, 0], diagonal ![-1, 0]]
  refine ⟨M, fun j ↦ ?_, fun hmono ↦ ?_⟩
  · fin_cases j <;> simp [M, IsSymm, diagonal_transpose]
  · have hle : (∑ j ∈ ({0} : Finset (Fin 2)), M j).rank ≤
        (∑ j ∈ (Finset.univ : Finset (Fin 2)), M j).rank :=
      hmono (Finset.subset_univ ({0} : Finset (Fin 2)))
    have hsum0 : ∑ j ∈ ({0} : Finset (Fin 2)), M j = diagonal ![1, 0] := by simp [M]
    have hsumU : ∑ j ∈ (Finset.univ : Finset (Fin 2)), M j = 0 := by
      rw [Fin.sum_univ_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M]
    have hrk0 : (diagonal (![1, 0] : Fin 2 → ℝ)).rank = 1 := by
      have hpos : 0 < (diagonal (![1, 0] : Fin 2 → ℝ)).rank := by
        by_contra h0
        have hr0 : (diagonal (![1, 0] : Fin 2 → ℝ)).rank = 0 := by omega
        have hbot : LinearMap.range (diagonal (![1, 0] : Fin 2 → ℝ)).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp (by rw [finrank_range_mulVecLin]; exact hr0)
        have hmem : (diagonal (![1, 0] : Fin 2 → ℝ)) *ᵥ ![1, 0] ∈
            LinearMap.range (diagonal (![1, 0] : Fin 2 → ℝ)).mulVecLin := ⟨![1, 0], rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        have := congrFun hmem 0
        norm_num [mulVec, dotProduct] at this
      have hle1 : (diagonal (![1, 0] : Fin 2 → ℝ)).rank ≤ 1 := by
        have heq : diagonal (![1, 0] : Fin 2 → ℝ) = vecMulVec ![1, 0] ![1, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
        rw [heq]
        exact rank_vecMulVec_le _ _
      omega
    rw [hsum0, hsumU, hrk0, rank_zero] at hle
    omega

private lemma posSemidef_diag_finTwo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simpa using ‹_›

private lemma posDef_diag_finTwo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [posDef_diagonal_iff]
  intro i
  fin_cases i <;> simpa using ‹_›

private lemma not_posDef_diag_finTwo_of_right_zero (a : ℝ) :
    ¬ (diagonal ![a, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [posDef_diagonal_iff]
  push Not
  exact ⟨1, by simp⟩

private lemma not_posDef_diag_finTwo_of_left_zero (b : ℝ) :
    ¬ (diagonal ![0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [posDef_diagonal_iff]
  push Not
  exact ⟨0, by simp⟩

private lemma not_posDef_zero_finTwo :
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  have h0 : (0 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h0]
  exact not_posDef_diag_finTwo_of_right_zero 0

/-- **Universal real-constant obstruction**: for every real constant `c : ℝ`, there exists a
`2 × 2` positive semidefinite family `M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ` for which the
real-valued extension `S ↦ if (∑ j ∈ S, M j).PosDef then Real.log (∑ j ∈ S, M j).det else c` is
neither monotone nor submodular (for every `DecidablePred` instance on `PosDef`). -/
theorem forall_const_exists_posSemidef_not_isSubmodular_log_det_ext (c : ℝ)
    [DecidablePred (Matrix.PosDef : Matrix (Fin 2) (Fin 2) ℝ → Prop)] :
    ∃ M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j, (M j).PosSemidef) ∧
      ¬ Monotone (fun S : Finset (Fin 3) ↦
          if (∑ j ∈ S, M j).PosDef then Real.log (∑ j ∈ S, M j).det else c) ∧
      ¬ TauCeti.IsSubmodular (fun S : Finset (Fin 3) ↦
          if (∑ j ∈ S, M j).PosDef then Real.log (∑ j ∈ S, M j).det else c) := by
  let a : ℝ := Real.exp (-|c| - 1)
  let b : ℝ := Real.exp (2 * |c| + 2)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  let M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![diagonal ![a, 0], diagonal ![0, a], diagonal ![0, b]]
  have hsum01 : ∑ j ∈ ({0, 1} : Finset (Fin 3)), M j = diagonal ![a, a] := by
    rw [Finset.sum_pair (by decide)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hsum02 : ∑ j ∈ ({0, 2} : Finset (Fin 3)), M j = diagonal ![a, b] := by
    rw [Finset.sum_pair (by decide)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hsum0 : ∑ j ∈ ({0} : Finset (Fin 3)), M j = diagonal ![a, 0] := by simp [M]
  have hsum2 : ∑ j ∈ ({2} : Finset (Fin 3)), M j = diagonal ![0, b] := by simp [M]
  refine ⟨M, fun j ↦ ?_, fun hmono ↦ ?_, fun hsub ↦ ?_⟩
  · fin_cases j
    · exact posSemidef_diag_finTwo ha.le le_rfl
    · exact posSemidef_diag_finTwo le_rfl ha.le
    · exact posSemidef_diag_finTwo le_rfl hb.le
  · have hle := hmono (Finset.empty_subset ({0, 1} : Finset (Fin 3)))
    dsimp only at hle
    have hpd01 : (diagonal ![a, a] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
      posDef_diag_finTwo ha ha
    have hnpdE : ¬ (∑ j ∈ (∅ : Finset (Fin 3)), M j).PosDef := by
      rw [Finset.sum_empty]; exact not_posDef_zero_finTwo
    simp only [hsum01, hnpdE, hpd01, ↓reduceIte, det_diagonal, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    have hlog : Real.log (a * a) = 2 * (-|c| - 1) := by
      rw [Real.log_mul ha.ne' ha.ne', Real.log_exp]; ring
    rw [hlog] at hle
    linarith [neg_abs_le c, le_abs_self c]
  · have h := hsub.apply ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3))
    have hU : ({0} : Finset (Fin 3)) ⊔ {2} = {0, 2} := by decide
    have hI : ({0} : Finset (Fin 3)) ⊓ {2} = ∅ := by decide
    rw [hU, hI] at h
    have hpd02 : (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
      posDef_diag_finTwo ha hb
    have hnpdE : ¬ (∑ j ∈ (∅ : Finset (Fin 3)), M j).PosDef := by
      rw [Finset.sum_empty]; exact not_posDef_zero_finTwo
    have hnpd0 : ¬ (∑ j ∈ ({0} : Finset (Fin 3)), M j).PosDef :=
      hsum0 ▸ not_posDef_diag_finTwo_of_right_zero a
    have hnpd2 : ¬ (∑ j ∈ ({2} : Finset (Fin 3)), M j).PosDef :=
      hsum2 ▸ not_posDef_diag_finTwo_of_left_zero b
    simp only [hsum02, hpd02, hnpdE, hnpd0, hnpd2, ↓reduceIte, det_diagonal, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    have hlog : Real.log (a * b) = |c| + 1 := by
      rw [Real.log_mul ha.ne' hb.ne', Real.log_exp, Real.log_exp]; ring
    rw [hlog] at h
    linarith [le_abs_self c]

/-- **Real-valued totalization obstruction**: evaluating `S ↦ Real.log (∑ j ∈ S, M j).det` in `ℝ`
(where `Real.log 0 = 0`) on a rank-deficient `2 × 2` PSD family is neither monotone nor submodular.
-/
theorem not_monotone_and_not_isSubmodular_real_log_det_sum :
    ∃ M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j, (M j).PosSemidef) ∧
      ¬ Monotone (fun S : Finset (Fin 3) ↦ Real.log (∑ j ∈ S, M j).det) ∧
      ¬ TauCeti.IsSubmodular (fun S : Finset (Fin 3) ↦ Real.log (∑ j ∈ S, M j).det) := by
  classical
  obtain ⟨M, hM, hnot_mono, hnot_sub⟩ :=
    forall_const_exists_posSemidef_not_isSubmodular_log_det_ext 0
  have heq : (fun S : Finset (Fin 3) ↦
        if (∑ j ∈ S, M j).PosDef then Real.log (∑ j ∈ S, M j).det else (0 : ℝ)) =
      fun S : Finset (Fin 3) ↦ Real.log (∑ j ∈ S, M j).det := by
    funext S
    by_cases hpd : (∑ j ∈ S, M j).PosDef
    · simp [hpd]
    · have hpsd : (∑ j ∈ S, M j).PosSemidef := posSemidef_sum S fun j _ ↦ hM j
      have hdet0 : (∑ j ∈ S, M j).det = 0 := by
        by_contra hne
        exact hpd (hpsd.posDef_iff_det_ne_zero.mpr hne)
      simp [hpd, hdet0]
  rw [heq] at hnot_mono hnot_sub
  exact ⟨M, hM, hnot_mono, hnot_sub⟩

end SharpnessWitnesses

end Matrix
