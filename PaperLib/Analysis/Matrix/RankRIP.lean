/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.NuclearNorm
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Rank-Restricted Isometry Constants, Nuclear–Frobenius Gaps, and Orthogonal Additivity

This module develops the deterministic rank-restricted isometry property (`Matrix.HasRankRIP`)
and canonical rank-$r$ restricted isometry constant (`Matrix.rankIsometryConstant`) for linear
operators on real finite matrices, quantitative lower and upper gaps between `Matrix.nuclearNorm`
and the Frobenius norm, Recht–Fazel–Parrilo orthogonal nuclear-norm additivity, and concrete
identity, zero-map, and trace-centered orthogonal projection witnesses.

## Main declarations

- **Rank-restricted isometry property & constant**:
  `Matrix.HasRankRIP` (`hasRankRIP_def`, `hasRankRIP_iff`, `hasRankRIP_iff_abs_sub_le`,
  `HasRankRIP.nonneg`, `HasRankRIP.le_norm_sq`, `HasRankRIP.norm_sq_le`,
  `HasRankRIP.abs_norm_sq_sub_le`, `HasRankRIP.mono`, `HasRankRIP.zero`, `hasRankRIP_zero_iff`,
  `hasRankRIP_min_iff`, `HasRankRIP.norm_le`, `HasRankRIP.le_norm`),
  `Matrix.rankIsometryConstant` (`rankIsometryConstant_def`, `isClosed_hasRankRIP`,
  `hasRankRIP_set_nonempty`, `isLeast_hasRankRIP_rankIsometryConstant`,
  `hasRankRIP_rankIsometryConstant`, `rankIsometryConstant_nonneg`, `rankIsometryConstant_le_iff`,
  `monotone_rankIsometryConstant`, `rankIsometryConstant_zero`, `rankIsometryConstant_min`).
- **Low-rank injectivity & Candès–Plan polarization**:
  `Matrix.HasRankRIP.eq_zero_of_apply_eq_zero`,
  `Matrix.eq_zero_of_apply_eq_zero_of_rankIsometryConstant_lt_one`,
  `Matrix.HasRankRIP.eq_of_apply_eq`,
  `Matrix.eq_of_apply_eq_of_rankIsometryConstant_lt_one`,
  `Matrix.HasRankRIP.abs_inner_sub_inner_le`,
  `Matrix.HasRankRIP.abs_inner_le_of_inner_eq_zero`,
  `Matrix.rankIsometryConstant_abs_inner_sub_inner_le`,
  `Matrix.rankIsometryConstant_abs_inner_le`.
- **Isometric invariance, nuclear–Frobenius gaps & Recht–Fazel–Parrilo additivity**:
  `Matrix.frobenius_norm_mul_left_of_transpose_mul_self`,
  `Matrix.frobenius_norm_mul_transpose_of_transpose_mul_self`,
  `Matrix.rank_mul_left_of_transpose_mul_self`,
  `Matrix.rank_mul_transpose_of_transpose_mul_self`,
  `Matrix.nuclearNorm_sub_frobenius_nonneg`,
  `Matrix.nuclearNorm_sub_frobenius_le_of_rank_le`,
  `Matrix.nuclearNorm_sub_frobenius_le_min`,
  `Matrix.nuclearNorm_sub_frobenius_ge_min`,
  `Matrix.nuclearNorm_sub_frobenius_ge_of_rank_pos`,
  `Matrix.nuclearNorm_sub_frobenius_eq_zero_iff`,
  `Matrix.nuclearNorm_eq_frobenius_iff_rank_le_one`,
  `Matrix.nuclearNorm_add_eq_of_mul_transpose_eq_zero`,
  `Matrix.rank_add_eq_of_mul_transpose_eq_zero`.
- **Concrete witnesses & trace-centered projection**:
  `Matrix.hasRankRIP_id`, `Matrix.rankIsometryConstant_id`,
  `Matrix.not_hasRankRIP_zero_fin_two`, `Matrix.rankIsometryConstant_zero_fin_two`,
  `Matrix.traceZeroProj` (`_def`, `_apply`, `trace_traceZeroProj`,
  `frobenius_inner_traceZeroProj_one`, `norm_sq_traceZeroProj`, `hasRankRIP_traceZeroProj`,
  `rankIsometryConstant_traceZeroProj_of_le`, `rankIsometryConstant_traceZeroProj_one`,
  `rankIsometryConstant_traceZeroProj_of_ge`, `mem_orthogonal_span_one_traceZeroProj`),
  `Matrix.finrank_orthogonal_span_one`, `Matrix.matrixFrobLinIso`,
  `Matrix.orthogonalSpanOneEquiv`, `Matrix.traceZeroProjVec` (`_def`, `norm_traceZeroProjVec`,
  `hasRankRIP_traceZeroProjVec`, `rankIsometryConstant_traceZeroProjVec`,
  `rankIsometryConstant_traceZeroProjVec_one`).

## References

* Yan Li, Liping Zhang, *RIP-based Performance Guarantee for Low Rank Matrix Recovery via
  $L_{*-F}$ Minimization*, arXiv:2308.03642 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Private Helpers -/

section Helpers

private lemma sum_sq_le_sq_sum_nonneg_aux {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ht := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.sum_insert hat, add_sq]
    nlinarith [hf a (Finset.mem_insert_self a t), Finset.sum_nonneg ht, ih ht]

private lemma mul_diagonal_mul_transpose_apply_aux {p q r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix p r ℝ) (σ : r → ℝ) (B : Matrix q r ℝ) (i : p) (j : q) :
    (A * Matrix.diagonal σ * Bᵀ) i j = ∑ k : r, A i k * σ k * B j k := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]

end Helpers

/-! ### 1. Matrix Rank-Restricted Isometry Property and Constants -/

section RankRIP

open scoped Matrix.Norms.Frobenius

private def matrixFrobeniusEquiv (m n : Type*) :
    EuclideanSpace ℝ (m × n) ≃ₗ[ℝ] Matrix m n ℝ where
  toFun x i j := x.ofLp (i, j)
  invFun X := WithLp.toLp 2 (Function.uncurry X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext ⟨i, j⟩; rfl
  right_inv _ := rfl

private lemma norm_matrixFrobeniusEquiv {m n : Type*} [Fintype m] [Fintype n]
    (x : EuclideanSpace ℝ (m × n)) :
    ‖matrixFrobeniusEquiv m n x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    EuclideanSpace.real_norm_sq_eq, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change x.ofLp p * x.ofLp p = x.ofLp p ^ 2
  ring

variable {m n E : Type*} [Fintype m] [Fintype n] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate asserting that `A : Matrix m n ℝ →ₗ[ℝ] E` satisfies the rank-`r` restricted
isometry property with constant `δ`: `0 ≤ δ` and every matrix `X` of rank at most `r` obeys
`(1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2` in the Frobenius norm. -/
def HasRankRIP (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ X : Matrix m n ℝ, X.rank ≤ r →
    (1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 ∧ ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2

/-- Definitional expansion of `Matrix.HasRankRIP`. -/
theorem hasRankRIP_def (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) (δ : ℝ) :
    HasRankRIP A r δ = (0 ≤ δ ∧ ∀ X : Matrix m n ℝ, X.rank ≤ r →
      (1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 ∧ ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2) := rfl

@[simp, grind =]
theorem hasRankRIP_iff {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ} :
    HasRankRIP A r δ ↔ 0 ≤ δ ∧ ∀ X : Matrix m n ℝ, X.rank ≤ r →
      (1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 ∧ ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2 := Iff.rfl

/-- Equivalent absolute-deviation characterization of `Matrix.HasRankRIP`. -/
theorem hasRankRIP_iff_abs_sub_le {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ} :
    HasRankRIP A r δ ↔
      0 ≤ δ ∧ ∀ X : Matrix m n ℝ, X.rank ≤ r → |‖A X‖ ^ 2 - ‖X‖ ^ 2| ≤ δ * ‖X‖ ^ 2 := by
  refine and_congr_right fun _ ↦ forall₂_congr fun X _ ↦ ?_
  rw [abs_le]
  constructor
  · rintro ⟨hL, hU⟩; constructor <;> linarith
  · rintro ⟨hL, hU⟩; constructor <;> linarith

/-- Nonnegativity `0 ≤ δ` of a rank-restricted isometry constant witness `HasRankRIP A r δ`. -/
theorem HasRankRIP.nonneg {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasRankRIP A r δ) : 0 ≤ δ := h.1

/-- Lower squared-norm distortion bound `(1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2` for `X.rank ≤ r`. -/
theorem HasRankRIP.le_norm_sq {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasRankRIP A r δ) {X : Matrix m n ℝ} (hX : X.rank ≤ r) :
    (1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 := (h.2 X hX).1

/-- Upper squared-norm distortion bound `‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2` for `X.rank ≤ r`. -/
theorem HasRankRIP.norm_sq_le {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasRankRIP A r δ) {X : Matrix m n ℝ} (hX : X.rank ≤ r) :
    ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2 := (h.2 X hX).2

/-- Absolute squared-norm distortion bound `|‖A X‖ ^ 2 - ‖X‖ ^ 2| ≤ δ * ‖X‖ ^ 2` for `X.rank ≤ r`.
-/
theorem HasRankRIP.abs_norm_sq_sub_le {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasRankRIP A r δ) {X : Matrix m n ℝ} (hX : X.rank ≤ r) :
    |‖A X‖ ^ 2 - ‖X‖ ^ 2| ≤ δ * ‖X‖ ^ 2 :=
  (hasRankRIP_iff_abs_sub_le.mp h).2 X hX

/-- Monotonicity of `Matrix.HasRankRIP`: decreasing the rank bound `r` or increasing the distortion
constant `δ` preserves `HasRankRIP`. -/
theorem HasRankRIP.mono {A : Matrix m n ℝ →ₗ[ℝ] E} {r₁ r₂ : ℕ} {δ₁ δ₂ : ℝ}
    (h : HasRankRIP A r₂ δ₁) (hr : r₁ ≤ r₂) (hδ : δ₁ ≤ δ₂) :
    HasRankRIP A r₁ δ₂ := by
  refine ⟨h.1.trans hδ, fun X hX ↦ ?_⟩
  obtain ⟨hL, hU⟩ := h.2 X (hX.trans hr)
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans hL,
    hU.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

/-- Every linear operator satisfies `HasRankRIP` at rank `0` for any nonnegative `δ`. -/
theorem HasRankRIP.zero (A : Matrix m n ℝ →ₗ[ℝ] E) {δ : ℝ} (hδ : 0 ≤ δ) :
    HasRankRIP A 0 δ := by
  refine ⟨hδ, fun X hX ↦ ?_⟩
  have hX0 : X = 0 := Matrix.rank_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hX)
  simp [hX0]

/-- Every linear operator satisfies `HasRankRIP` at rank `0` iff `0 ≤ δ`. -/
theorem hasRankRIP_zero_iff (A : Matrix m n ℝ →ₗ[ℝ] E) {δ : ℝ} :
    HasRankRIP A 0 δ ↔ 0 ≤ δ :=
  ⟨fun h ↦ h.1, fun hδ ↦ HasRankRIP.zero A hδ⟩

/-- Rank capping for `HasRankRIP`: `r` may be replaced by `min r (min |m| |n|)`. -/
theorem hasRankRIP_min_iff (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) (δ : ℝ) :
    HasRankRIP A r δ ↔
      HasRankRIP A (min r (min (Fintype.card m) (Fintype.card n))) δ := by
  refine ⟨fun h ↦ h.mono (min_le_left _ _) le_rfl, fun h ↦ ⟨h.1, fun X hX ↦ h.2 X ?_⟩⟩
  exact le_min hX (le_min X.rank_le_card_height X.rank_le_card_width)

/-- Non-squared upper norm bound `‖A X‖ ≤ √(1 + δ) * ‖X‖` under `HasRankRIP`. -/
theorem HasRankRIP.norm_le {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasRankRIP A r δ) {X : Matrix m n ℝ} (hX : X.rank ≤ r) :
    ‖A X‖ ≤ √(1 + δ) * ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by linarith [h.1])]
  exact h.norm_sq_le hX

/-- Non-squared lower norm bound `√(1 - δ) * ‖X‖ ≤ ‖A X‖` under `HasRankRIP`. -/
theorem HasRankRIP.le_norm {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasRankRIP A r δ) {X : Matrix m n ℝ} (hX : X.rank ≤ r) :
    √(1 - δ) * ‖X‖ ≤ ‖A X‖ := by
  by_cases hδ : δ ≤ 1
  · refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hδ)]
    exact h.le_norm_sq hX
  · rw [Real.sqrt_eq_zero'.mpr (by linarith), zero_mul]
    exact norm_nonneg _

/-- The canonical **rank-`r` restricted isometry constant** of `A : Matrix m n ℝ →ₗ[ℝ] E`, defined
as the infimum of all `δ` satisfying `HasRankRIP A r δ`. -/
noncomputable def rankIsometryConstant (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) : ℝ :=
  sInf {δ : ℝ | HasRankRIP A r δ}

/-- Definitional expansion of `Matrix.rankIsometryConstant`. -/
theorem rankIsometryConstant_def (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) :
    rankIsometryConstant A r = sInf {δ : ℝ | HasRankRIP A r δ} := rfl

/-- The admissible set `{δ | HasRankRIP A r δ}` is closed in `ℝ`. -/
theorem isClosed_hasRankRIP (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) :
    IsClosed {δ : ℝ | HasRankRIP A r δ} := by
  have heq : {δ : ℝ | HasRankRIP A r δ} =
      Set.Ici (0 : ℝ) ∩ ⋂ X : {X : Matrix m n ℝ // X.rank ≤ r},
        ({δ : ℝ | (1 - δ) * ‖X.val‖ ^ 2 ≤ ‖A X.val‖ ^ 2} ∩
          {δ : ℝ | ‖A X.val‖ ^ 2 ≤ (1 + δ) * ‖X.val‖ ^ 2}) := by
    ext δ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter,
      Subtype.forall, hasRankRIP_iff]
  rw [heq]
  refine isClosed_Ici.inter (isClosed_iInter fun X ↦ ?_)
  exact (isClosed_le ((continuous_const.sub continuous_id).mul continuous_const)
      continuous_const).inter
    (isClosed_le continuous_const ((continuous_const.add continuous_id).mul continuous_const))

/-- The admissible set `{δ | HasRankRIP A r δ}` is always nonempty. -/
theorem hasRankRIP_set_nonempty (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) :
    {δ : ℝ | HasRankRIP A r δ}.Nonempty := by
  let e := matrixFrobeniusEquiv m n
  let L : EuclideanSpace ℝ (m × n) →L[ℝ] E := (A.comp e.toLinearMap).toContinuousLinearMap
  refine ⟨1 + ‖L‖ ^ 2, by positivity, fun X _ ↦ ?_⟩
  have hAX : ‖A X‖ ≤ ‖L‖ * ‖X‖ := by
    calc ‖A X‖ = ‖L (e.symm X)‖ := by simp [L]
      _ ≤ ‖L‖ * ‖e.symm X‖ := L.le_opNorm (e.symm X)
      _ = ‖L‖ * ‖X‖ := by
          rw [← norm_matrixFrobeniusEquiv (e.symm X), e.apply_symm_apply]
  have hsq : ‖A X‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖X‖ ^ 2 := by
    calc ‖A X‖ ^ 2 ≤ (‖L‖ * ‖X‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAX 2
      _ = ‖L‖ ^ 2 * ‖X‖ ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · have hneg : (1 - (1 + ‖L‖ ^ 2)) * ‖X‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖L‖, sq_nonneg ‖X‖]
    exact hneg.trans (sq_nonneg _)
  · exact hsq.trans (by nlinarith [sq_nonneg ‖X‖])

/-- `rankIsometryConstant A r` is unconditionally the least element of `{δ | HasRankRIP A r δ}`. -/
theorem isLeast_hasRankRIP_rankIsometryConstant (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) :
    IsLeast {δ : ℝ | HasRankRIP A r δ} (rankIsometryConstant A r) := by
  let S := {δ : ℝ | HasRankRIP A r δ}
  have hne : S.Nonempty := hasRankRIP_set_nonempty A r
  have hbdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  exact ⟨(isClosed_hasRankRIP A r).csInf_mem hne hbdd, fun _ h ↦ csInf_le hbdd h⟩

/-- Attainment: `A` satisfies `HasRankRIP A r (rankIsometryConstant A r)`. -/
theorem hasRankRIP_rankIsometryConstant (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) :
    HasRankRIP A r (rankIsometryConstant A r) :=
  (isLeast_hasRankRIP_rankIsometryConstant A r).1

/-- Nonnegativity of `rankIsometryConstant A r`. -/
theorem rankIsometryConstant_nonneg (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) :
    0 ≤ rankIsometryConstant A r :=
  (hasRankRIP_rankIsometryConstant A r).1

/-- Threshold equivalence: `rankIsometryConstant A r ≤ δ ↔ HasRankRIP A r δ`. -/
theorem rankIsometryConstant_le_iff (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) {δ : ℝ} :
    rankIsometryConstant A r ≤ δ ↔ HasRankRIP A r δ :=
  ⟨fun h ↦ (hasRankRIP_rankIsometryConstant A r).mono le_rfl h,
    fun h ↦ (isLeast_hasRankRIP_rankIsometryConstant A r).2 h⟩

/-- Monotonicity of `rankIsometryConstant A` in the rank bound `r`. -/
theorem monotone_rankIsometryConstant (A : Matrix m n ℝ →ₗ[ℝ] E) :
    Monotone (rankIsometryConstant A) := fun _ _ hr ↦
  (rankIsometryConstant_le_iff A _).mpr ((hasRankRIP_rankIsometryConstant A _).mono hr le_rfl)

/-- At `r = 0`, the restricted isometry constant vanishes identically. -/
@[simp]
theorem rankIsometryConstant_zero (A : Matrix m n ℝ →ₗ[ℝ] E) :
    rankIsometryConstant A 0 = 0 :=
  le_antisymm ((rankIsometryConstant_le_iff A 0).mpr (HasRankRIP.zero A le_rfl))
    (rankIsometryConstant_nonneg A 0)

/-- Dimension stabilization: `rankIsometryConstant A r` depends only on `min r (min |m| |n|)`. -/
theorem rankIsometryConstant_min (A : Matrix m n ℝ →ₗ[ℝ] E) (r : ℕ) :
    rankIsometryConstant A r =
      rankIsometryConstant A (min r (min (Fintype.card m) (Fintype.card n))) := by
  simp only [rankIsometryConstant_def]
  congr 1
  ext δ
  exact hasRankRIP_min_iff A r δ

/-- Kernel triviality on low-rank matrices when `HasRankRIP A r δ` holds with `δ < 1`. -/
theorem HasRankRIP.eq_zero_of_apply_eq_zero {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasRankRIP A r δ) (hδ : δ < 1) {X : Matrix m n ℝ} (hr : X.rank ≤ r)
    (hAX : A X = 0) : X = 0 := by
  have hle := h.le_norm_sq hr
  rw [hAX, norm_zero, zero_pow two_ne_zero] at hle
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ
  by_contra hX0
  have hnx : 0 < ‖X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hX0)
  linarith [mul_pos hpos hnx]

/-- Kernel triviality on rank-`≤ r` matrices when `rankIsometryConstant A r < 1`. -/
theorem eq_zero_of_apply_eq_zero_of_rankIsometryConstant_lt_one
    {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} (h : rankIsometryConstant A r < 1)
    {X : Matrix m n ℝ} (hr : X.rank ≤ r) (hAX : A X = 0) : X = 0 :=
  (hasRankRIP_rankIsometryConstant A r).eq_zero_of_apply_eq_zero h hr hAX

/-- Injectivity on pairs `X, X'` with `X.rank + X'.rank ≤ r` when `HasRankRIP A r δ` (`δ < 1`). -/
theorem HasRankRIP.eq_of_apply_eq {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasRankRIP A r δ) (hδ : δ < 1) {X X' : Matrix m n ℝ}
    (hr : X.rank + X'.rank ≤ r) (hA : A X = A X') : X = X' := by
  have hsub : (X - X').rank ≤ X.rank + X'.rank := by
    rw [sub_eq_add_neg]
    exact (Matrix.rank_add_le X (-X')).trans (by rw [Matrix.rank_neg])
  refine sub_eq_zero.mp (h.eq_zero_of_apply_eq_zero hδ (hsub.trans hr) ?_)
  rw [map_sub, hA, sub_self]

/-- Injectivity of `A` on matrices of rank at most `r` whenever
`rankIsometryConstant A (2 * r) < 1`. -/
theorem eq_of_apply_eq_of_rankIsometryConstant_lt_one
    {A : Matrix m n ℝ →ₗ[ℝ] E} {r : ℕ} (h : rankIsometryConstant A (2 * r) < 1)
    {X X' : Matrix m n ℝ} (hr : X.rank ≤ r) (hr' : X'.rank ≤ r) (hA : A X = A X') :
    X = X' :=
  (hasRankRIP_rankIsometryConstant A (2 * r)).eq_of_apply_eq h (by omega) hA

end RankRIP

section RankRIPInner

open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma frobenius_real_inner_smul_left_aux {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa [conj_trivial] using frobenius_inner_smul_left c A B

private lemma frobenius_real_inner_smul_right_aux {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left_aux, real_inner_comm]

variable {m n E : Type*} [Fintype m] [Fintype n] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Candès–Plan bilinear polarization bound**: if `HasRankRIP A (r₁ + r₂) δ`, `X.rank ≤ r₁`,
and `X'.rank ≤ r₂`, then `|⟪A X, A X'⟫_ℝ - ⟪X, X'⟫_ℝ| ≤ δ * ‖X‖ * ‖X'‖`. -/
theorem HasRankRIP.abs_inner_sub_inner_le {A : Matrix m n ℝ →ₗ[ℝ] E} {r₁ r₂ : ℕ} {δ : ℝ}
    (h : HasRankRIP A (r₁ + r₂) δ) {X X' : Matrix m n ℝ}
    (hr : X.rank ≤ r₁) (hr' : X'.rank ≤ r₂) :
    |⟪A X, A X'⟫_ℝ - ⟪X, X'⟫_ℝ| ≤ δ * ‖X‖ * ‖X'‖ := by
  by_cases hX : X = 0
  · simp [hX]
  by_cases hX' : X' = 0
  · simp [hX']
  have hn1 : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hn2 : 0 < ‖X'‖ := norm_pos_iff.mpr hX'
  let U : Matrix m n ℝ := ‖X‖⁻¹ • X
  let V : Matrix m n ℝ := ‖X'‖⁻¹ • X'
  have hU1 : ‖U‖ = 1 := by simp [U, norm_smul, inv_mul_cancel₀ hn1.ne']
  have hV1 : ‖V‖ = 1 := by simp [V, norm_smul, inv_mul_cancel₀ hn2.ne']
  have hU_rank : U.rank ≤ r₁ := by
    simpa [U, Matrix.rank_smul_of_mem_nonZeroDivisors X
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hn1.ne'))] using hr
  have hV_rank : V.rank ≤ r₂ := by
    simpa [V, Matrix.rank_smul_of_mem_nonZeroDivisors X'
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hn2.ne'))] using hr'
  have hr_add : (U + V).rank ≤ r₁ + r₂ :=
    (Matrix.rank_add_le U V).trans (Nat.add_le_add hU_rank hV_rank)
  have hr_sub : (U - V).rank ≤ r₁ + r₂ := by
    rw [sub_eq_add_neg]
    exact (Matrix.rank_add_le U (-V)).trans
      (by rw [Matrix.rank_neg]; exact Nat.add_le_add hU_rank hV_rank)
  have hQp := h.abs_norm_sq_sub_le hr_add
  have hQm := h.abs_norm_sq_sub_le hr_sub
  have hpol : 4 * (⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ) =
      (‖A (U + V)‖ ^ 2 - ‖U + V‖ ^ 2) - (‖A (U - V)‖ ^ 2 - ‖U - V‖ ^ 2) := by
    rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real, norm_add_sq_real, norm_sub_sq_real]
    ring
  have hpar : ‖U + V‖ ^ 2 + ‖U - V‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hU1, hV1]
    ring
  have hUV : |⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ| ≤ δ := by
    have h4abs : (4 : ℝ) * |⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ| =
        |(4 : ℝ) * (⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h4 : (4 : ℝ) * |⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ| ≤ 4 * δ := by
      calc (4 : ℝ) * |⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ|
          = |(4 : ℝ) * (⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ)| := h4abs
        _ = |(‖A (U + V)‖ ^ 2 - ‖U + V‖ ^ 2) - (‖A (U - V)‖ ^ 2 - ‖U - V‖ ^ 2)| := by rw [hpol]
        _ ≤ |‖A (U + V)‖ ^ 2 - ‖U + V‖ ^ 2| + |‖A (U - V)‖ ^ 2 - ‖U - V‖ ^ 2| := abs_sub _ _
        _ ≤ δ * ‖U + V‖ ^ 2 + δ * ‖U - V‖ ^ 2 := add_le_add hQp hQm
        _ = δ * (‖U + V‖ ^ 2 + ‖U - V‖ ^ 2) := by ring
        _ = 4 * δ := by rw [hpar]; ring
    linarith
  have hscale : ⟪A X, A X'⟫_ℝ - ⟪X, X'⟫_ℝ = (‖X‖ * ‖X'‖) * (⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ) := by
    dsimp only [U, V]
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      frobenius_real_inner_smul_left_aux, frobenius_real_inner_smul_right_aux]
    field_simp [hn1.ne', hn2.ne']
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hn1.le hn2.le)]
  calc ‖X‖ * ‖X'‖ * |⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ|
      ≤ ‖X‖ * ‖X'‖ * δ := mul_le_mul_of_nonneg_left hUV (mul_nonneg hn1.le hn2.le)
    _ = δ * ‖X‖ * ‖X'‖ := by ring

/-- **Candès–Plan orthogonality bound**: if `HasRankRIP A (r₁ + r₂) δ`, `X.rank ≤ r₁`,
`X'.rank ≤ r₂`, and `⟪X, X'⟫_ℝ = 0`, then `|⟪A X, A X'⟫_ℝ| ≤ δ * ‖X‖ * ‖X'‖`. -/
theorem HasRankRIP.abs_inner_le_of_inner_eq_zero {A : Matrix m n ℝ →ₗ[ℝ] E} {r₁ r₂ : ℕ} {δ : ℝ}
    (h : HasRankRIP A (r₁ + r₂) δ) {X X' : Matrix m n ℝ}
    (hr : X.rank ≤ r₁) (hr' : X'.rank ≤ r₂) (h0 : ⟪X, X'⟫_ℝ = 0) :
    |⟪A X, A X'⟫_ℝ| ≤ δ * ‖X‖ * ‖X'‖ := by
  simpa only [h0, sub_zero] using h.abs_inner_sub_inner_le hr hr'

/-- Specialization of `HasRankRIP.abs_inner_sub_inner_le` to `rankIsometryConstant`. -/
theorem rankIsometryConstant_abs_inner_sub_inner_le (A : Matrix m n ℝ →ₗ[ℝ] E) (r₁ r₂ : ℕ)
    {X X' : Matrix m n ℝ} (hr : X.rank ≤ r₁) (hr' : X'.rank ≤ r₂) :
    |⟪A X, A X'⟫_ℝ - ⟪X, X'⟫_ℝ| ≤ rankIsometryConstant A (r₁ + r₂) * ‖X‖ * ‖X'‖ :=
  (hasRankRIP_rankIsometryConstant A (r₁ + r₂)).abs_inner_sub_inner_le hr hr'

/-- Specialization of Candès–Plan orthogonality to `rankIsometryConstant`: if `⟪X, X'⟫_ℝ = 0`,
then `|⟪A X, A X'⟫_ℝ| ≤ rankIsometryConstant A (r₁ + r₂) * ‖X‖ * ‖X'‖`. -/
theorem rankIsometryConstant_abs_inner_le (A : Matrix m n ℝ →ₗ[ℝ] E) (r₁ r₂ : ℕ)
    {X X' : Matrix m n ℝ} (hr : X.rank ≤ r₁) (hr' : X'.rank ≤ r₂) (h0 : ⟪X, X'⟫_ℝ = 0) :
    |⟪A X, A X'⟫_ℝ| ≤ rankIsometryConstant A (r₁ + r₂) * ‖X‖ * ‖X'‖ :=
  (hasRankRIP_rankIsometryConstant A (r₁ + r₂)).abs_inner_le_of_inner_eq_zero hr hr' h0

end RankRIPInner

/-! ### 2. Isometric Invariance, Nuclear–Frobenius Gaps, and Orthogonal Nuclear Additivity -/

section OrthogonalInvarianceAndNuclearGap

open scoped Matrix.Norms.Frobenius

/-- Left multiplication by an isometric matrix (`Uᵀ * U = 1`) preserves the Frobenius norm. -/
theorem frobenius_norm_mul_left_of_transpose_mul_self {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) (A : Matrix r n ℝ) :
    ‖U * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq (U * A), ← real_inner_self_eq_norm_sq A,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]

/-- Right multiplication by `Vᵀ` (`Vᵀ * V = 1`) preserves the Frobenius norm. -/
theorem frobenius_norm_mul_transpose_of_transpose_mul_self {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : Vᵀ * V = 1) (A : Matrix m r ℝ) :
    ‖A * Vᵀ‖ = ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose (A * Vᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
    frobenius_norm_mul_left_of_transpose_mul_self hV Aᵀ, Matrix.frobenius_norm_transpose]

/-- Left multiplication by an isometric matrix (`Uᵀ * U = 1`) preserves matrix rank. -/
theorem rank_mul_left_of_transpose_mul_self {m n r : Type*}
    [Fintype m] [Finite n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) (A : Matrix r n ℝ) :
    (U * A).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right U A) ?_
  calc A.rank = ((1 : Matrix r r ℝ) * A).rank := by rw [Matrix.one_mul]
    _ = ((Uᵀ * U) * A).rank := by rw [hU]
    _ = (Uᵀ * (U * A)).rank := by rw [Matrix.mul_assoc]
    _ ≤ (U * A).rank := Matrix.rank_mul_le_right Uᵀ (U * A)

/-- Right multiplication by `Vᵀ` (`Vᵀ * V = 1`) preserves matrix rank. -/
theorem rank_mul_transpose_of_transpose_mul_self {m n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : Vᵀ * V = 1) (A : Matrix m r ℝ) :
    (A * Vᵀ).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left A Vᵀ) ?_
  calc A.rank = (A * (1 : Matrix r r ℝ)).rank := by rw [Matrix.mul_one]
    _ = (A * (Vᵀ * V)).rank := by rw [hV]
    _ = ((A * Vᵀ) * V).rank := by rw [Matrix.mul_assoc]
    _ ≤ (A * Vᵀ).rank := Matrix.rank_mul_le_left (A * Vᵀ) V

private lemma frobenius_norm_eq_tauCeti_frobenius_aux {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    ‖X‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ m) (Matrix.toEuclideanLin X) := by
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] using
    LinearMap.frobenius_norm_toMatrix (𝕜 := ℝ) (A := Matrix.toEuclideanLin X)
      (EuclideanSpace.basisFun n ℝ) (EuclideanSpace.basisFun m ℝ)

private lemma sq_frobenius_norm_eq_sum_sq_singularValues {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    ‖X‖ ^ 2 = ∑ i : Fin (Fintype.card n), X.toEuclideanLin.singularValues i ^ 2 := by
  rw [frobenius_norm_eq_tauCeti_frobenius_aux,
    LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  exact Finset.sum_equiv (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n)))
    (fun _ ↦ by simp) (fun _ _ ↦ rfl)

private lemma sum_fin_card_eq_sum_fin_of_le {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ)
    (hf : ∀ i, k ≤ i → f i = 0) :
    ∑ i : Fin n, f i = ∑ i : Fin k, f i := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
  · exact (Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hk h).trans
      (Finset.sum_congr rfl fun _ _ ↦ rfl)
  · intro i _ hi
    refine hf i.val (Nat.le_of_not_lt fun hlt ↦ hi ?_)
    exact Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma gap_fin_ge_sub_sqrt_mul_last {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ)
    (hs_nn : ∀ i, 0 ≤ s i) (hs_anti : Antitone s) :
    ((k : ℝ) - √(k : ℝ)) * s ⟨k - 1, Nat.sub_lt hk one_pos⟩ ≤
      ∑ i : Fin k, s i - √(∑ i : Fin k, s i ^ 2) := by
  let c : ℝ := s ⟨k - 1, Nat.sub_lt hk one_pos⟩
  let d : Fin k → ℝ := fun i ↦ s i - c
  have hc_nn : 0 ≤ c := hs_nn _
  have hd_nn : ∀ i : Fin k, 0 ≤ d i := fun i ↦
    sub_nonneg.mpr (hs_anti (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt)))
  have h1_le_sqrt : (1 : ℝ) ≤ √(k : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have hsum_s : ∑ i : Fin k, s i = (k : ℝ) * c + ∑ i : Fin k, d i := by
    have hcongr : ∑ i : Fin k, s i = ∑ i : Fin k, (c + d i) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [d]
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum_sq : ∑ i : Fin k, s i ^ 2 =
      (k : ℝ) * c ^ 2 + 2 * c * (∑ i : Fin k, d i) + ∑ i : Fin k, d i ^ 2 := by
    have hcongr : ∑ i : Fin k, s i ^ 2 =
        ∑ i : Fin k, (c ^ 2 + 2 * c * d i + d i ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [d]; ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hd_sum_nn : 0 ≤ ∑ i : Fin k, d i := Finset.sum_nonneg fun i _ ↦ hd_nn i
  have hsq_le : ∑ i : Fin k, s i ^ 2 ≤ (√(k : ℝ) * c + ∑ i : Fin k, d i) ^ 2 := by
    have hdd := sum_sq_le_sq_sum_nonneg_aux (s := Finset.univ) fun i _ ↦ hd_nn i
    have hcross : 2 * c * ∑ i : Fin k, d i ≤ 2 * √(k : ℝ) * c * ∑ i : Fin k, d i := by
      calc 2 * c * ∑ i : Fin k, d i = 1 * (2 * c * ∑ i : Fin k, d i) := by ring
        _ ≤ √(k : ℝ) * (2 * c * ∑ i : Fin k, d i) :=
            mul_le_mul_of_nonneg_right h1_le_sqrt (by positivity)
        _ = 2 * √(k : ℝ) * c * ∑ i : Fin k, d i := by ring
    have hk_sq : √(k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    calc ∑ i : Fin k, s i ^ 2
        = (k : ℝ) * c ^ 2 + 2 * c * (∑ i : Fin k, d i) + ∑ i : Fin k, d i ^ 2 := hsum_sq
      _ ≤ (k : ℝ) * c ^ 2 + 2 * √(k : ℝ) * c * (∑ i : Fin k, d i) +
            (∑ i : Fin k, d i) ^ 2 := by linarith
      _ = (√(k : ℝ) * c + ∑ i : Fin k, d i) ^ 2 := by
            rw [add_sq, mul_pow, hk_sq]; ring
  have hsqrt_le : √(∑ i : Fin k, s i ^ 2) ≤ √(k : ℝ) * c + ∑ i : Fin k, d i :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
  linarith [hsum_s]

private lemma nuclearNorm_sub_frobenius_ge_of_rank_le_le_card {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hrk : X.rank ≤ k) (hkn : k ≤ Fintype.card n) :
    ((k : ℝ) - √(k : ℝ)) * X.toEuclideanLin.singularValues (k - 1) ≤ nuclearNorm X - ‖X‖ := by
  have hzero : ∀ i, k ≤ i → X.toEuclideanLin.singularValues i = 0 := fun i hi ↦
    X.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr
      (by rw [← X.rank_eq_finrank_range_toEuclideanLin]; exact hrk.trans hi)
  have hnn : nuclearNorm X = ∑ i : Fin k, X.toEuclideanLin.singularValues i := by
    rw [nuclearNorm_eq_sum_singularValues]
    exact sum_fin_card_eq_sum_fin_of_le hkn (fun i ↦ X.toEuclideanLin.singularValues i) hzero
  have hfrob : ‖X‖ = √(∑ i : Fin k, X.toEuclideanLin.singularValues i ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      sq_frobenius_norm_eq_sum_sq_singularValues]
    exact sum_fin_card_eq_sum_fin_of_le hkn (fun i ↦ X.toEuclideanLin.singularValues i ^ 2)
      fun i hi ↦ by simp [hzero i hi]
  rw [hnn, hfrob]
  exact gap_fin_ge_sub_sqrt_mul_last hk1 (fun i : Fin k ↦ X.toEuclideanLin.singularValues i)
    (fun i ↦ X.toEuclideanLin.singularValues_nonneg i)
    (fun _ _ hij ↦ X.toEuclideanLin.singularValues_antitone hij)

/-- The nuclear–Frobenius gap `nuclearNorm X - ‖X‖` is nonnegative. -/
theorem nuclearNorm_sub_frobenius_nonneg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    0 ≤ nuclearNorm X - ‖X‖ :=
  sub_nonneg.mpr (frobenius_norm_le_nuclearNorm X)

/-- Rank-dependent upper bound on the nuclear–Frobenius gap: for `X.rank ≤ k`,
`nuclearNorm X - ‖X‖ ≤ (√k - 1) * ‖X‖`. -/
theorem nuclearNorm_sub_frobenius_le_of_rank_le {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {k : ℕ} (X : Matrix m n ℝ) (hr : X.rank ≤ k) :
    nuclearNorm X - ‖X‖ ≤ (√(k : ℝ) - 1) * ‖X‖ := by
  have h1 := nuclearNorm_le_sqrt_rank_mul_frobenius X
  have h2 : √(X.rank : ℝ) * ‖X‖ ≤ √(k : ℝ) * ‖X‖ :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hr)) (norm_nonneg X)
  linarith

/-- Dimension-dependent upper bound on the nuclear–Frobenius gap. -/
theorem nuclearNorm_sub_frobenius_le_min {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    nuclearNorm X - ‖X‖ ≤
      (√(min (Fintype.card m) (Fintype.card n) : ℝ) - 1) * ‖X‖ := by
  have hle : X.rank ≤ min (Fintype.card m) (Fintype.card n) :=
    le_min X.rank_le_card_height X.rank_le_card_width
  simpa only [Nat.cast_min] using nuclearNorm_sub_frobenius_le_of_rank_le X hle

/-- Dimension-dependent lower bound on the nuclear–Frobenius gap: for `t = min |m| |n| ≥ 1`,
`(t - √t) * σ_{t - 1}(X) ≤ nuclearNorm X - ‖X‖`. -/
theorem nuclearNorm_sub_frobenius_ge_min {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ)
    (ht : 1 ≤ min (Fintype.card m) (Fintype.card n)) :
    ((min (Fintype.card m) (Fintype.card n) : ℝ) -
        √(min (Fintype.card m) (Fintype.card n) : ℝ)) *
      X.toEuclideanLin.singularValues (min (Fintype.card m) (Fintype.card n) - 1) ≤
        nuclearNorm X - ‖X‖ := by
  simpa only [Nat.cast_min] using nuclearNorm_sub_frobenius_ge_of_rank_le_le_card X ht
    (le_min X.rank_le_card_height X.rank_le_card_width) (min_le_right _ _)

/-- Rank-dependent lower bound on the nuclear–Frobenius gap: for `X.rank > 0`,
`(X.rank - √(X.rank)) * σ_{X.rank - 1}(X) ≤ nuclearNorm X - ‖X‖`. -/
theorem nuclearNorm_sub_frobenius_ge_of_rank_pos {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) (hr : 0 < X.rank) :
    ((X.rank : ℝ) - √(X.rank : ℝ)) * X.toEuclideanLin.singularValues (X.rank - 1) ≤
      nuclearNorm X - ‖X‖ :=
  nuclearNorm_sub_frobenius_ge_of_rank_le_le_card X hr le_rfl X.rank_le_card_width

/-- Rank-one rigidity of the nuclear–Frobenius gap: for `X ≠ 0`,
`nuclearNorm X - ‖X‖ = 0 ↔ X.rank = 1`. -/
theorem nuclearNorm_sub_frobenius_eq_zero_iff {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {X : Matrix m n ℝ} (hX : X ≠ 0) :
    nuclearNorm X - ‖X‖ = 0 ↔ X.rank = 1 := by
  refine ⟨fun h0 ↦ ?_, fun hr1 ↦ ?_⟩
  · have hr_pos : 0 < X.rank := Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hX)
    by_contra hne
    have hr2 : 2 ≤ X.rank := by omega
    have hσ_pos : 0 < X.toEuclideanLin.singularValues (X.rank - 1) := by
      rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
        ← X.rank_eq_finrank_range_toEuclideanLin]
      omega
    have hsqrt_lt : √(X.rank : ℝ) < (X.rank : ℝ) := by
      refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).mp ?_
      rw [Real.sq_sqrt (Nat.cast_nonneg _), sq]
      have hr2r : (2 : ℝ) ≤ X.rank := by exact_mod_cast hr2
      nlinarith
    have hgap_pos : 0 < ((X.rank : ℝ) - √(X.rank : ℝ)) *
        X.toEuclideanLin.singularValues (X.rank - 1) :=
      mul_pos (sub_pos.mpr hsqrt_lt) hσ_pos
    linarith [nuclearNorm_sub_frobenius_ge_of_rank_pos X hr_pos]
  · have hle := nuclearNorm_sub_frobenius_le_of_rank_le X hr1.le
    rw [Nat.cast_one, Real.sqrt_one, sub_self, zero_mul] at hle
    exact le_antisymm hle (nuclearNorm_sub_frobenius_nonneg X)

/-- Unconditional characterization of nuclear–Frobenius equality:
`nuclearNorm X = ‖X‖ ↔ X.rank ≤ 1`. -/
theorem nuclearNorm_eq_frobenius_iff_rank_le_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    nuclearNorm X = ‖X‖ ↔ X.rank ≤ 1 := by
  by_cases hX : X = 0
  · subst hX; simp
  · rw [← sub_eq_zero, nuclearNorm_sub_frobenius_eq_zero_iff hX]
    have hr_pos : 0 < X.rank := Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hX)
    omega

private lemma svd_orth_of_mul_transpose_eq_zero_core {m n r₁ r₂ : Type*}
    [Fintype m] [Fintype n] [Fintype r₁] [Fintype r₂] [DecidableEq r₁] [DecidableEq r₂]
    {A B : Matrix m n ℝ}
    {U₁ : Matrix m r₁ ℝ} {V₁ : Matrix n r₁ ℝ} {σ₁ : r₁ → ℝ}
    {U₂ : Matrix m r₂ ℝ} {V₂ : Matrix n r₂ ℝ} {σ₂ : r₂ → ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hσ₁ : ∀ i, 0 < σ₁ i) (hA : A = U₁ * Matrix.diagonal σ₁ * V₁ᵀ)
    (hV₂ : V₂ᵀ * V₂ = 1) (hσ₂ : ∀ j, 0 < σ₂ j) (hB : B = U₂ * Matrix.diagonal σ₂ * V₂ᵀ)
    (hAtB : Aᵀ * B = 0) :
    U₁ᵀ * U₂ = 0 := by
  have hAV₁ : A * V₁ = U₁ * Matrix.diagonal σ₁ := by
    rw [hA, Matrix.mul_assoc (U₁ * Matrix.diagonal σ₁), hV₁, Matrix.mul_one]
  have hBV₂ : B * V₂ = U₂ * Matrix.diagonal σ₂ := by
    rw [hB, Matrix.mul_assoc (U₂ * Matrix.diagonal σ₂), hV₂, Matrix.mul_one]
  have hzero : (U₁ * Matrix.diagonal σ₁)ᵀ * (U₂ * Matrix.diagonal σ₂) = 0 := by
    rw [← hAV₁, ← hBV₂, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᵀ B V₂, hAtB, Matrix.zero_mul, Matrix.mul_zero]
  have hmid : Matrix.diagonal σ₁ * (U₁ᵀ * U₂) * Matrix.diagonal σ₂ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc] using hzero
  ext i j
  have hij : (Matrix.diagonal σ₁ * (U₁ᵀ * U₂) * Matrix.diagonal σ₂) i j = 0 := by
    rw [hmid]; rfl
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  rw [Matrix.zero_apply]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hij).resolve_right (hσ₂ j).ne')).resolve_left
    (hσ₁ i).ne'

private lemma svd_orth_factors_of_mul_transpose_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℝ} (hAB : A * Bᵀ = 0) (hAtB : Aᵀ * B = 0) :
    ∃ (U₁ : Matrix m (Fin A.rank) ℝ) (V₁ : Matrix n (Fin A.rank) ℝ) (σ₁ : Fin A.rank → ℝ)
      (U₂ : Matrix m (Fin B.rank) ℝ) (V₂ : Matrix n (Fin B.rank) ℝ) (σ₂ : Fin B.rank → ℝ),
      U₁ᵀ * U₁ = 1 ∧ V₁ᵀ * V₁ = 1 ∧ (∀ i, 0 < σ₁ i) ∧ A = U₁ * Matrix.diagonal σ₁ * V₁ᵀ ∧
      U₂ᵀ * U₂ = 1 ∧ V₂ᵀ * V₂ = 1 ∧ (∀ j, 0 < σ₂ j) ∧ B = U₂ * Matrix.diagonal σ₂ * V₂ᵀ ∧
      U₁ᵀ * U₂ = 0 ∧ V₁ᵀ * V₂ = 0 := by
  obtain ⟨U₁, V₁, σ₁, hU₁, hV₁, hσ₁, hA⟩ := exists_compactSVD_pos A
  obtain ⟨U₂, V₂, σ₂, hU₂, hV₂, hσ₂, hB⟩ := exists_compactSVD_pos B
  have hU_orth : U₁ᵀ * U₂ = 0 :=
    svd_orth_of_mul_transpose_eq_zero_core hV₁ hσ₁ hA hV₂ hσ₂ hB hAtB
  have hAt : Aᵀ = V₁ * Matrix.diagonal σ₁ * U₁ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using congrArg Matrix.transpose hA
  have hBt : Bᵀ = V₂ * Matrix.diagonal σ₂ * U₂ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using congrArg Matrix.transpose hB
  have hAttBt : (Aᵀ)ᵀ * Bᵀ = 0 := by rwa [Matrix.transpose_transpose]
  have hV_orth : V₁ᵀ * V₂ = 0 :=
    svd_orth_of_mul_transpose_eq_zero_core hU₁ hσ₁ hAt hU₂ hσ₂ hBt hAttBt
  exact ⟨U₁, V₁, σ₁, U₂, V₂, σ₂, hU₁, hV₁, hσ₁, hA, hU₂, hV₂, hσ₂, hB, hU_orth, hV_orth⟩

private lemma stacked_svd_orth {m p₁ p₂ : Type*} [Fintype m] [DecidableEq p₁] [DecidableEq p₂]
    {Q₁ : Matrix m p₁ ℝ} {Q₂ : Matrix m p₂ ℝ}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0) :
    let Q : Matrix m (p₁ ⊕ p₂) ℝ := Matrix.of fun i k ↦ Sum.elim (Q₁ i) (Q₂ i) k
    Qᵀ * Q = 1 := by
  intro Q
  have hQ₂₁ : Q₂ᵀ * Q₁ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hQ₁₂
  ext (a | b) (a' | b')
  · simpa [Q, Function.swap, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hQ₁ a) a'
  · simpa [Q, Function.swap, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hQ₁₂ a) b'
  · simpa [Q, Function.swap, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hQ₂₁ b) a'
  · simpa [Q, Function.swap, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hQ₂ b) b'

private lemma stacked_svd_add_eq {m n r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    [DecidableEq r₁] [DecidableEq r₂]
    {U₁ : Matrix m r₁ ℝ} {V₁ : Matrix n r₁ ℝ} {σ₁ : r₁ → ℝ}
    {U₂ : Matrix m r₂ ℝ} {V₂ : Matrix n r₂ ℝ} {σ₂ : r₂ → ℝ} :
    U₁ * Matrix.diagonal σ₁ * V₁ᵀ + U₂ * Matrix.diagonal σ₂ * V₂ᵀ =
      (Matrix.of fun i k ↦ Sum.elim (U₁ i) (U₂ i) k) *
        Matrix.diagonal (Sum.elim σ₁ σ₂) *
        (Matrix.of fun j k ↦ Sum.elim (V₁ j) (V₂ j) k)ᵀ := by
  ext i j
  rw [Matrix.add_apply, mul_diagonal_mul_transpose_apply_aux,
    mul_diagonal_mul_transpose_apply_aux, mul_diagonal_mul_transpose_apply_aux,
    Fintype.sum_sum_type]
  simp

/-- **Recht–Fazel–Parrilo orthogonal nuclear-norm additivity**: if `A * Bᵀ = 0` and `Aᵀ * B = 0`,
then `nuclearNorm (A + B) = nuclearNorm A + nuclearNorm B`. -/
theorem nuclearNorm_add_eq_of_mul_transpose_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {A B : Matrix m n ℝ}
    (hAB : A * Bᵀ = 0) (hAtB : Aᵀ * B = 0) :
    nuclearNorm (A + B) = nuclearNorm A + nuclearNorm B := by
  obtain ⟨U₁, V₁, σ₁, U₂, V₂, σ₂, hU₁, hV₁, hσ₁, hA, hU₂, hV₂, hσ₂, hB, hU_orth, hV_orth⟩ :=
    svd_orth_factors_of_mul_transpose_eq_zero hAB hAtB
  let U : Matrix m (Fin A.rank ⊕ Fin B.rank) ℝ := Matrix.of fun i k ↦ Sum.elim (U₁ i) (U₂ i) k
  let V : Matrix n (Fin A.rank ⊕ Fin B.rank) ℝ := Matrix.of fun j k ↦ Sum.elim (V₁ j) (V₂ j) k
  let σ : Fin A.rank ⊕ Fin B.rank → ℝ := Sum.elim σ₁ σ₂
  have hU : Uᵀ * U = 1 := stacked_svd_orth hU₁ hU₂ hU_orth
  have hV : Vᵀ * V = 1 := stacked_svd_orth hV₁ hV₂ hV_orth
  have hσ : ∀ k, 0 ≤ σ k := fun k ↦ by
    cases k with | inl a => exact (hσ₁ a).le | inr b => exact (hσ₂ b).le
  have hsum : A + B = U * Matrix.diagonal σ * Vᵀ := by
    conv_lhs => rw [hA, hB]
    exact stacked_svd_add_eq
  rw [hsum, nuclearNorm_of_svd hU hV hσ, Fintype.sum_sum_type]
  have hnnA : nuclearNorm A = ∑ i : Fin A.rank, σ₁ i := by
    conv_lhs => rw [hA]
    exact nuclearNorm_of_svd hU₁ hV₁ fun i ↦ (hσ₁ i).le
  have hnnB : nuclearNorm B = ∑ j : Fin B.rank, σ₂ j := by
    conv_lhs => rw [hB]
    exact nuclearNorm_of_svd hU₂ hV₂ fun j ↦ (hσ₂ j).le
  rw [hnnA, hnnB]
  rfl

/-- Rank additivity under row- and column-space orthogonality: if `A * Bᵀ = 0` and `Aᵀ * B = 0`,
then `(A + B).rank = A.rank + B.rank`. -/
theorem rank_add_eq_of_mul_transpose_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℝ} (hAB : A * Bᵀ = 0) (hAtB : Aᵀ * B = 0) :
    (A + B).rank = A.rank + B.rank := by
  classical
  obtain ⟨U₁, V₁, σ₁, U₂, V₂, σ₂, hU₁, hV₁, hσ₁, hA, hU₂, hV₂, hσ₂, hB, hU_orth, hV_orth⟩ :=
    svd_orth_factors_of_mul_transpose_eq_zero hAB hAtB
  let U : Matrix m (Fin A.rank ⊕ Fin B.rank) ℝ := Matrix.of fun i k ↦ Sum.elim (U₁ i) (U₂ i) k
  let V : Matrix n (Fin A.rank ⊕ Fin B.rank) ℝ := Matrix.of fun j k ↦ Sum.elim (V₁ j) (V₂ j) k
  let σ : Fin A.rank ⊕ Fin B.rank → ℝ := Sum.elim σ₁ σ₂
  have hU : Uᵀ * U = 1 := stacked_svd_orth hU₁ hU₂ hU_orth
  have hV : Vᵀ * V = 1 := stacked_svd_orth hV₁ hV₂ hV_orth
  have hsum : A + B = U * Matrix.diagonal σ * Vᵀ := by
    conv_lhs => rw [hA, hB]
    exact stacked_svd_add_eq
  rw [hsum, rank_mul_transpose_of_transpose_mul_self hV,
    rank_mul_left_of_transpose_mul_self hU, Matrix.rank_diagonal]
  have hall : ∀ k : Fin A.rank ⊕ Fin B.rank, σ k ≠ 0 := fun k ↦ by
    cases k with
    | inl a => exact (hσ₁ a).ne'
    | inr b => exact (hσ₂ b).ne'
  simp [hall]

end OrthogonalInvarianceAndNuclearGap

/-! ### 3. Concrete Witnesses and Trace-Centered Orthogonal Projection -/

section Witnesses

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- The identity operator satisfies `HasRankRIP` for every rank bound `r` and every `δ ≥ 0`. -/
theorem hasRankRIP_id {m n : Type*} [Fintype m] [Fintype n] (r : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    HasRankRIP (LinearMap.id : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) r δ := by
  refine ⟨hδ, fun X _ ↦ ?_⟩
  simp only [LinearMap.id_apply]
  exact ⟨by nlinarith [sq_nonneg ‖X‖], by nlinarith [sq_nonneg ‖X‖]⟩

/-- The identity operator has rank-restricted isometry constant `0` for every rank bound `r`. -/
@[simp]
theorem rankIsometryConstant_id {m n : Type*} [Fintype m] [Fintype n] (r : ℕ) :
    rankIsometryConstant (LinearMap.id : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) r = 0 :=
  le_antisymm ((rankIsometryConstant_le_iff _ r).mpr (hasRankRIP_id r le_rfl))
    (rankIsometryConstant_nonneg _ r)

/-- On `2 × 2` real matrices, the zero linear map fails `HasRankRIP` for every `r ≥ 1` and
`δ < 1`. -/
theorem not_hasRankRIP_zero_fin_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : δ < 1) :
    ¬ HasRankRIP (0 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] E) r δ := by
  intro hRIP
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  have hrank : X₀.rank ≤ r := by
    have h1 : X₀ = Matrix.vecMulVec ![1, 0] ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X₀, Matrix.single, Matrix.vecMulVec_apply]
    rw [h1]
    exact (Matrix.rank_vecMulVec_le _ _).trans hr
  have hnorm : ‖X₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [X₀, Fin.sum_univ_two, Matrix.single]
  have hle := hRIP.le_norm_sq hrank
  simp only [LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero, hnorm, mul_one] at hle
  linarith

/-- On `2 × 2` real matrices, the zero linear map has rank-restricted isometry constant `1` for
every `r ≥ 1`. -/
theorem rankIsometryConstant_zero_fin_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (hr : 1 ≤ r) :
    rankIsometryConstant (0 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] E) r = 1 := by
  refine le_antisymm ?_ ?_
  · refine (rankIsometryConstant_le_iff _ r).mpr ⟨zero_le_one, fun X _ ↦ ?_⟩
    simp only [LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero, sub_self, zero_mul, le_refl,
      true_and]
    positivity
  · by_contra hlt
    exact not_hasRankRIP_zero_fin_two hr (not_le.mp hlt) (hasRankRIP_rankIsometryConstant _ r)

/-- The trace-centered orthogonal projection `X ↦ X - (X.trace / N) • 1` on `N × N` real
matrices. -/
noncomputable def traceZeroProj (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ where
  toFun X := X - (X.trace / N) • 1
  map_add' X Y := by
    rw [Matrix.trace_add, add_div, add_smul]
    abel
  map_smul' c X := by
    rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub, RingHom.id_apply]

/-- Definitional expansion of `Matrix.traceZeroProj`. -/
theorem traceZeroProj_def (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    traceZeroProj N X = X - (X.trace / N) • 1 := rfl

@[simp, grind =]
theorem traceZeroProj_apply (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    traceZeroProj N X = X - (X.trace / N) • 1 := rfl

private lemma frobenius_inner_one_right (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    ⟪X, (1 : Matrix (Fin N) (Fin N) ℝ)⟫_ℝ = X.trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, Matrix.trace_transpose]

private lemma frobenius_norm_sq_one_fin (N : ℕ) :
    ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ ^ 2 = (N : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_one_right, Matrix.trace_one,
    Fintype.card_fin]

/-- For `1 ≤ N`, the trace-centered projection `traceZeroProj N X` has trace `0`. -/
theorem trace_traceZeroProj {N : ℕ} (hN : 1 ≤ N) (X : Matrix (Fin N) (Fin N) ℝ) :
    (traceZeroProj N X).trace = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  rw [traceZeroProj_apply, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hN0, sub_self]

/-- For every `N`, `traceZeroProj N X` is Frobenius-orthogonal to `1`. -/
theorem frobenius_inner_traceZeroProj_one (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    ⟪traceZeroProj N X, (1 : Matrix (Fin N) (Fin N) ℝ)⟫_ℝ = 0 := by
  by_cases hN : 1 ≤ N
  · rw [frobenius_inner_one_right, trace_traceZeroProj hN X]
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [Subsingleton.elim X 0]

/-- Pythagorean squared-norm identity: for `1 ≤ N`,
`‖traceZeroProj N X‖ ^ 2 = ‖X‖ ^ 2 - X.trace ^ 2 / N`. -/
theorem norm_sq_traceZeroProj {N : ℕ} (hN : 1 ≤ N) (X : Matrix (Fin N) (Fin N) ℝ) :
    ‖traceZeroProj N X‖ ^ 2 = ‖X‖ ^ 2 - X.trace ^ 2 / N := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hdecomp : X = traceZeroProj N X + (X.trace / N) • 1 := by
    rw [traceZeroProj_apply, sub_add_cancel]
  have horth : ⟪traceZeroProj N X, (X.trace / N) • (1 : Matrix (Fin N) (Fin N) ℝ)⟫_ℝ = 0 := by
    rw [frobenius_real_inner_smul_right_aux, frobenius_inner_traceZeroProj_one, mul_zero]
  have hpyth : ‖X‖ ^ 2 =
      ‖traceZeroProj N X‖ ^ 2 + ‖(X.trace / N) • (1 : Matrix (Fin N) (Fin N) ℝ)‖ ^ 2 := by
    conv_lhs => rw [hdecomp, norm_add_sq_real, horth]
    ring
  have hproj_sq : ‖(X.trace / N) • (1 : Matrix (Fin N) (Fin N) ℝ)‖ ^ 2 = X.trace ^ 2 / N := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, frobenius_norm_sq_one_fin]
    field_simp [hN0]
  linarith

private lemma l2_opNorm_one_le_aux (N : ℕ) :
    @Norm.norm (Matrix (Fin N) (Fin N) ℝ) instL2OpNormedAddCommGroup.toNorm 1 ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖(1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin x‖ ≤ 1 * ‖x‖
  rw [one_mul, show (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin = LinearMap.id from
    Matrix.toLpLin_one 2, LinearMap.id_apply]

/-- For `1 ≤ N` and every `r : ℕ`, `traceZeroProj N` satisfies `HasRankRIP` with constant
`r / N`. -/
theorem hasRankRIP_traceZeroProj {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    HasRankRIP (traceZeroProj N) r ((r : ℝ) / N) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨by positivity, fun X hX ↦ ?_⟩
  rw [norm_sq_traceZeroProj hN X]
  have htr_abs : |X.trace| ≤ √(X.rank : ℝ) * ‖X‖ := by
    have hdual : |((1 : Matrix (Fin N) (Fin N) ℝ)ᵀ * X).trace| ≤
        (@Norm.norm (Matrix (Fin N) (Fin N) ℝ) instL2OpNormedAddCommGroup.toNorm 1) *
          nuclearNorm X :=
      abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm 1 X
    rw [Matrix.transpose_one, Matrix.one_mul] at hdual
    have hop := l2_opNorm_one_le_aux N
    calc |X.trace|
        ≤ (@Norm.norm (Matrix (Fin N) (Fin N) ℝ) instL2OpNormedAddCommGroup.toNorm 1) *
            nuclearNorm X := hdual
      _ ≤ 1 * nuclearNorm X := mul_le_mul_of_nonneg_right hop (nuclearNorm_nonneg X)
      _ = nuclearNorm X := one_mul _
      _ ≤ √(X.rank : ℝ) * ‖X‖ := nuclearNorm_le_sqrt_rank_mul_frobenius X
  have htr_sq : X.trace ^ 2 ≤ (r : ℝ) * ‖X‖ ^ 2 := by
    calc X.trace ^ 2 = |X.trace| ^ 2 := (sq_abs _).symm
      _ ≤ (√(X.rank : ℝ) * ‖X‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htr_abs 2
      _ = (X.rank : ℝ) * ‖X‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ (r : ℝ) * ‖X‖ ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hX) (sq_nonneg _)
  have hdiv : X.trace ^ 2 / N ≤ ((r : ℝ) / N) * ‖X‖ ^ 2 := by
    rw [mul_comm ((r : ℝ) / N), ← mul_div_assoc, mul_comm (‖X‖ ^ 2)]
    exact div_le_div_of_nonneg_right htr_sq hN_pos.le
  have hdiv_nn : 0 ≤ X.trace ^ 2 / N := div_nonneg (sq_nonneg _) hN_pos.le
  have hr_nn : 0 ≤ ((r : ℝ) / N) * ‖X‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Exact rank-`r` isometry constant of `traceZeroProj N` for `r ≤ N`:
`rankIsometryConstant (traceZeroProj N) r = r / N`. -/
theorem rankIsometryConstant_traceZeroProj_of_le {N r : ℕ} (hN : 1 ≤ N) (hr : r ≤ N) :
    rankIsometryConstant (traceZeroProj N) r = (r : ℝ) / N := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  refine le_antisymm ((rankIsometryConstant_le_iff _ r).mpr (hasRankRIP_traceZeroProj hN r)) ?_
  by_contra hlt
  have hRIP := hasRankRIP_rankIsometryConstant (traceZeroProj N) r
  set δ := rankIsometryConstant (traceZeroProj N) r
  have hδ : δ < (r : ℝ) / N := not_le.mp hlt
  let D : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.diagonal fun i : Fin N ↦ if i.val < r then 1 else 0
  have hD_rank : D.rank ≤ r := by
    have hcard : (Fintype.card {i : Fin N // (if i.val < r then (1 : ℝ) else 0) ≠ 0}) ≤ r := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun i : Fin N ↦
          (if i.val < r then (1 : ℝ) else 0) ≠ 0) =
          Finset.univ.filter fun i : Fin N ↦ i.val < r := by
        ext i; simp
      rw [hfilt, Fin.card_filter_val_lt]
      exact min_le_right _ _
    simpa only [D, Matrix.rank_diagonal] using hcard
  have hcard_lt : (Finset.univ.filter fun i : Fin N ↦ i.val < r).card = r := by
    rw [Fin.card_filter_val_lt, min_eq_right hr]
  have hD_trace : D.trace = r := by
    simp only [D]
    rw [Matrix.trace_diagonal, ← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul,
      mul_one]
  have hD_norm : ‖D‖ ^ 2 = r := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [D, Matrix.diagonal_apply]
    have hsum : ∑ i : Fin N, ∑ j : Fin N,
        (if i = j then if i.val < r then (1 : ℝ) else 0 else 0) *
          (if i = j then if i.val < r then (1 : ℝ) else 0 else 0) =
        ∑ i : Fin N, if i.val < r then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
      by_cases hi : i.val < r <;> simp [hi]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul, mul_one]
  have hle := hRIP.le_norm_sq hD_rank
  rw [norm_sq_traceZeroProj hN D, hD_norm, hD_trace] at hle
  have hr_pos_r : (0 : ℝ) < r := by exact_mod_cast hr_pos
  have hmul : (1 - δ) * r ≤ r - r ^ 2 / N := hle
  have hsub : ((r : ℝ) / N - δ) * r ≤ 0 := by
    calc ((r : ℝ) / N - δ) * r = (1 - δ) * r - (r - r ^ 2 / N) := by ring
      _ ≤ 0 := sub_nonpos.mpr hmul
  have hcontra : 0 < ((r : ℝ) / N - δ) * r := mul_pos (sub_pos.mpr hδ) hr_pos_r
  linarith

/-- For `1 ≤ N`, `rankIsometryConstant (traceZeroProj N) 1 = 1 / N`. -/
theorem rankIsometryConstant_traceZeroProj_one {N : ℕ} (hN : 1 ≤ N) :
    rankIsometryConstant (traceZeroProj N) 1 = 1 / N := by
  simpa only [Nat.cast_one] using rankIsometryConstant_traceZeroProj_of_le hN hN

/-- For `1 ≤ N ≤ r`, `rankIsometryConstant (traceZeroProj N) r = 1`. -/
theorem rankIsometryConstant_traceZeroProj_of_ge {N r : ℕ} (hN : 1 ≤ N) (hr : N ≤ r) :
    rankIsometryConstant (traceZeroProj N) r = 1 := by
  rw [rankIsometryConstant_min]
  have hmin : min r (min (Fintype.card (Fin N)) (Fintype.card (Fin N))) = N := by
    rw [Fintype.card_fin, min_self, min_eq_right hr]
  rw [hmin, rankIsometryConstant_traceZeroProj_of_le hN le_rfl]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  exact div_self hN0

/-- Linear isometric equivalence between `Matrix (Fin N) (Fin N) ℝ` (Frobenius norm) and
`EuclideanSpace ℝ (Fin N × Fin N)`. -/
noncomputable def matrixFrobLinIso (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Fin N) where
  toFun X := WithLp.toLp 2 (Function.uncurry X)
  invFun x i j := x.ofLp (i, j)
  left_inv _ := rfl
  right_inv x := by ext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' X := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change X i j ^ 2 = X i j * X i j
    ring

/-- The orthogonal complement of `{matrixFrobLinIso N 1}` in
`EuclideanSpace ℝ (Fin N × Fin N)` has dimension `N * N - 1`. -/
theorem finrank_orthogonal_span_one (N : ℕ) :
    Module.finrank ℝ (Submodule.span ℝ {matrixFrobLinIso N 1})ᗮ = N * N - 1 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N × Fin N)) :=
    Submodule.span ℝ {matrixFrobLinIso N 1}
  have htot := Submodule.finrank_add_finrank_orthogonal S
  have htot_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin N × Fin N)) = N * N := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [htot_eq] at htot
    dsimp only [S] at htot
    omega
  · have h1 : matrixFrobLinIso N 1 ≠ 0 := by
      intro h0
      have h10 : (1 : Matrix (Fin N) (Fin N) ℝ) = 0 :=
        (matrixFrobLinIso N).injective (by simpa using h0)
      have hentry := congrFun (congrFun h10 ⟨0, hN⟩) ⟨0, hN⟩
      simp at hentry
    have hS : Module.finrank ℝ S = 1 := finrank_span_singleton h1
    rw [htot_eq, hS] at htot
    dsimp only [S] at htot
    omega

/-- Canonical linear isometric equivalence from the trace-zero hyperplane
`(span ℝ {matrixFrobLinIso N 1})ᗮ` onto `EuclideanSpace ℝ (Fin (N * N - 1))`. -/
noncomputable def orthogonalSpanOneEquiv (N : ℕ) :
    (Submodule.span ℝ {matrixFrobLinIso N 1})ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (N * N - 1)) :=
  (stdOrthonormalBasis ℝ (Submodule.span ℝ {matrixFrobLinIso N 1})ᗮ).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (finrank_orthogonal_span_one N)))

/-- For every `N` and `X`, the Euclidean vectorization of `traceZeroProj N X` lies in the
orthogonal complement of `{matrixFrobLinIso N 1}`. -/
theorem mem_orthogonal_span_one_traceZeroProj (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    matrixFrobLinIso N (traceZeroProj N X) ∈
      (Submodule.span ℝ {matrixFrobLinIso N 1})ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  have hinner :
      ⟪matrixFrobLinIso N (traceZeroProj N X), matrixFrobLinIso N 1⟫_ℝ =
        ⟪traceZeroProj N X, (1 : Matrix (Fin N) (Fin N) ℝ)⟫_ℝ := by
    rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (1 : Matrix (Fin N) (Fin N) ℝ) i j * traceZeroProj N X i j =
      traceZeroProj N X i j * (1 : Matrix (Fin N) (Fin N) ℝ) i j
    ring
  rw [hinner]
  exact frobenius_inner_traceZeroProj_one N X

/-- Vectorized trace-centered projection
`Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (N * N - 1))` factoring `traceZeroProj N`
through `orthogonalSpanOneEquiv N`. -/
noncomputable def traceZeroProjVec (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (N * N - 1)) where
  toFun X := orthogonalSpanOneEquiv N
    ⟨matrixFrobLinIso N (traceZeroProj N X), mem_orthogonal_span_one_traceZeroProj N X⟩
  map_add' X Y := by
    have hsub :
        (⟨matrixFrobLinIso N (traceZeroProj N (X + Y)),
            mem_orthogonal_span_one_traceZeroProj N (X + Y)⟩ :
          (Submodule.span ℝ {matrixFrobLinIso N 1})ᗮ) =
        ⟨matrixFrobLinIso N (traceZeroProj N X), mem_orthogonal_span_one_traceZeroProj N X⟩ +
        ⟨matrixFrobLinIso N (traceZeroProj N Y), mem_orthogonal_span_one_traceZeroProj N Y⟩ := by
      apply Subtype.ext
      simp [map_add]
    rw [hsub, map_add]
  map_smul' c X := by
    have hsm :
        (⟨matrixFrobLinIso N (traceZeroProj N (c • X)),
            mem_orthogonal_span_one_traceZeroProj N (c • X)⟩ :
          (Submodule.span ℝ {matrixFrobLinIso N 1})ᗮ) =
        c • ⟨matrixFrobLinIso N (traceZeroProj N X),
          mem_orthogonal_span_one_traceZeroProj N X⟩ := by
      apply Subtype.ext
      simp [map_smul]
    change orthogonalSpanOneEquiv N _ = c • orthogonalSpanOneEquiv N _
    rw [hsm, (orthogonalSpanOneEquiv N).map_smul]

/-- Definitional expansion of `Matrix.traceZeroProjVec`. -/
theorem traceZeroProjVec_def (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    traceZeroProjVec N X =
      orthogonalSpanOneEquiv N
        ⟨matrixFrobLinIso N (traceZeroProj N X), mem_orthogonal_span_one_traceZeroProj N X⟩ :=
  rfl

/-- `traceZeroProjVec N` preserves the norm of `traceZeroProj N`. -/
@[simp, grind =]
theorem norm_traceZeroProjVec (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    ‖traceZeroProjVec N X‖ = ‖traceZeroProj N X‖ := by
  rw [traceZeroProjVec_def, (orthogonalSpanOneEquiv N).norm_map]
  change ‖(matrixFrobLinIso N) (traceZeroProj N X)‖ = ‖traceZeroProj N X‖
  exact (matrixFrobLinIso N).norm_map (traceZeroProj N X)

/-- For `1 ≤ N` and every `r : ℕ`, `traceZeroProjVec N` satisfies `HasRankRIP` with constant
`r / N`. -/
theorem hasRankRIP_traceZeroProjVec {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    HasRankRIP (traceZeroProjVec N) r ((r : ℝ) / N) := by
  simpa only [hasRankRIP_iff, norm_traceZeroProjVec] using hasRankRIP_traceZeroProj hN r

/-- `traceZeroProjVec N` has the exact same rank-restricted isometry constant as `traceZeroProj N`.
-/
theorem rankIsometryConstant_traceZeroProjVec (N r : ℕ) :
    rankIsometryConstant (traceZeroProjVec N) r = rankIsometryConstant (traceZeroProj N) r := by
  simp only [rankIsometryConstant_def, hasRankRIP_iff, norm_traceZeroProjVec]

/-- For `1 ≤ N`, `rankIsometryConstant (traceZeroProjVec N) 1 = 1 / N`. -/
theorem rankIsometryConstant_traceZeroProjVec_one {N : ℕ} (hN : 1 ≤ N) :
    rankIsometryConstant (traceZeroProjVec N) 1 = 1 / N := by
  rw [rankIsometryConstant_traceZeroProjVec, rankIsometryConstant_traceZeroProj_one hN]

end Witnesses

end Matrix
