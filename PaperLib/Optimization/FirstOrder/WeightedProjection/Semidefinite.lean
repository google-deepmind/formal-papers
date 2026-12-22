/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.WeightedProjection.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Instances.Matrix

/-!
# Positive-Semidefinite Weighted Projections via Tikhonov Regularization

Extends `PaperLib.Optimization.FirstOrder.WeightedProjection.Basic` from positive-definite matrices
to positive-semidefinite matrices `A : Matrix ι ι ℝ`:

1. **Diagonal positivity & bounds**: `PaperLib.Optimization.diagonal_posSemidef_iff`,
   `PaperLib.Optimization.diagonal_posDef_iff`, `PaperLib.Optimization.weightedNormSq_diagonal_le`.
2. **PSD variational & Pythagorean inequalities** (Hazan--Agarwal--Kale):
   `PaperLib.Optimization.weightedInner_sub_le_zero_of_isMinOn`,
   `PaperLib.Optimization.weightedNormSq_sub_add_le_of_isMinOn`,
   `PaperLib.Optimization.weightedNormSq_sub_le_of_isMinOn`.
3. **Canonical Tikhonov-selected PSD projection** (`PaperLib.Optimization.weightedSemidefProj`):
   joint continuity of `weightedProj` on `{B | B.PosDef} ×ˢ Set.univ`, Tikhonov convergence on
   compact convex sets to the minimum-Euclidean-norm `A`-minimizer, feasibility, optimality,
   Pythagorean and non-expansiveness bounds, consistency with `weightedProj` when `A.PosDef`,
   joint Borel measurability in `(A, u)`, and coordinatewise clamping on `[-D, D]^ι` for
   nonnegative diagonal matrices.
4. **Non-vacuity and sharpness witnesses** on `EuclideanSpace ℝ (Fin 2)`.

## References

* Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou, Tong Zhang, *StoSignSGD: Unbiased Structural
  Stochasticity Fixes SignSGD for Training Large Language Models*, arXiv:2604.15416 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

namespace PaperLib.Optimization

/-! ### Diagonal positivity criteria and quadratic bounds -/

section Diagonal

variable {ι : Type*} [DecidableEq ι]

/-- A real diagonal matrix is positive semidefinite iff all diagonal entries are nonnegative. -/
theorem diagonal_posSemidef_iff (d : ι → ℝ) : (diagonal d).PosSemidef ↔ ∀ i, 0 ≤ d i :=
  Matrix.posSemidef_diagonal_iff

/-- A real diagonal matrix is positive definite iff all diagonal entries are positive. -/
theorem diagonal_posDef_iff (d : ι → ℝ) : (diagonal d).PosDef ↔ ∀ i, 0 < d i :=
  Matrix.posDef_diagonal_iff

/-- For nonnegative weights `d` and any vector `x` bounded coordinatewise by `R`,
`‖x‖_{diag d}^2 ≤ R ^ 2 * ∑ i, d i`. -/
theorem weightedNormSq_diagonal_le [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {x : EuclideanSpace ℝ ι} {R : ℝ} (hx : ∀ i, |x i| ≤ R) :
    weightedNormSq (diagonal d) x ≤ R ^ 2 * ∑ i, d i := by
  rw [weightedNormSq_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm (R ^ 2) (d i)]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hx i).trans (le_abs_self R))) (hd i)

end Diagonal

/-! ### Variational and Pythagorean inequalities for PSD minimizers -/

section MinimizerInequalities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma transpose_eq_self_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    Aᵀ = A := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

/-- **PSD variational inequality (Hazan--Agarwal--Kale)**: if `C` is convex, `A` is positive
semidefinite, and `y ∈ C` minimizes `x' ↦ ‖x' - u‖_A^2` over `C`, then `⟪y - u, y - z⟫_A ≤ 0`
(equivalently `⟪u - y, z - y⟫_A ≤ 0`) for every `z ∈ C`. -/
theorem weightedInner_sub_le_zero_of_isMinOn {C : Set (EuclideanSpace ℝ ι)} (hC : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {u y : EuclideanSpace ℝ ι} (hy : y ∈ C)
    (hmin : IsMinOn (fun x' ↦ weightedNormSq A (x' - u)) C y) :
    ∀ z ∈ C, weightedInner A (y - u) (y - z) ≤ 0 := by
  intro z hz
  have hSym : Aᵀ = A := transpose_eq_self_of_posSemidef hA
  have hneg : ∀ t : ℝ, 0 < t → t ≤ 1 →
      2 * weightedInner A (y - u) (y - z) ≤ t * weightedNormSq A (z - y) := by
    intro t ht0 ht1
    have hle := hmin (hC hy hz (a := 1 - t) (b := t) (by linarith) ht0.le (by ring))
    have hvec : ((1 - t) • y + t • z) - u = (y - u) + t • (z - y) := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    change weightedNormSq A (y - u) ≤ weightedNormSq A (((1 - t) • y + t • z) - u) at hle
    rw [hvec, weightedNormSq_add_eq hSym, weightedInner_smul_right, weightedNormSq_smul] at hle
    have hneg_in : weightedInner A (y - u) (y - z) = -weightedInner A (y - u) (z - y) := by
      rw [← weightedInner_neg_right, neg_sub]
    have hlin := nonneg_of_mul_nonneg_right (by linarith :
      0 ≤ t * (2 * weightedInner A (y - u) (z - y) + t * weightedNormSq A (z - y))) ht0
    linarith
  by_contra hlt
  push Not at hlt
  set S : ℝ := weightedNormSq A (z - y)
  have hS : 0 ≤ S := weightedNormSq_nonneg hA (z - y)
  set t : ℝ := min 1 (weightedInner A (y - u) (y - z) / (S + 1))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hlt (by linarith))
  have hbound := hneg t ht0 (min_le_left _ _)
  have hS_lt : t * S ≤ weightedInner A (y - u) (y - z) * (S / (S + 1)) := by
    calc t * S ≤ (weightedInner A (y - u) (y - z) / (S + 1)) * S :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hS
      _ = weightedInner A (y - u) (y - z) * (S / (S + 1)) := by ring
  have hlt_in : weightedInner A (y - u) (y - z) * (S / (S + 1)) <
      weightedInner A (y - u) (y - z) := by
    have hfrac : S / (S + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hfrac hlt
  linarith

/-- **Pythagorean inequality for PSD minimizers**: if `C` is convex, `A` is positive
semidefinite, and `y ∈ C` minimizes `x' ↦ ‖x' - u‖_A^2` over `C`, then for every `z ∈ C`,
`‖y - z‖_A^2 + ‖u - y‖_A^2 ≤ ‖u - z‖_A^2`. -/
theorem weightedNormSq_sub_add_le_of_isMinOn {C : Set (EuclideanSpace ℝ ι)} (hC : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {u y : EuclideanSpace ℝ ι} (hy : y ∈ C)
    (hmin : IsMinOn (fun x' ↦ weightedNormSq A (x' - u)) C y)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ C) :
    weightedNormSq A (y - z) + weightedNormSq A (u - y) ≤ weightedNormSq A (u - z) := by
  have hvi := weightedInner_sub_le_zero_of_isMinOn hC hA hy hmin z hz
  have hvec : u - z = (u - y) + (y - z) := by abel
  have hneg : weightedInner A (u - y) (y - z) = -weightedInner A (y - u) (y - z) := by
    rw [← weightedInner_neg_left, neg_sub]
  rw [hvec, weightedNormSq_add_eq (transpose_eq_self_of_posSemidef hA), hneg]
  linarith

/-- **Non-expansiveness for PSD minimizers**: if `C` is convex, `A` is positive semidefinite, and
`y ∈ C` minimizes `x' ↦ ‖x' - u‖_A^2` over `C`, then for every `z ∈ C`,
`‖y - z‖_A^2 ≤ ‖u - z‖_A^2`. -/
theorem weightedNormSq_sub_le_of_isMinOn {C : Set (EuclideanSpace ℝ ι)} (hC : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {u y : EuclideanSpace ℝ ι} (hy : y ∈ C)
    (hmin : IsMinOn (fun x' ↦ weightedNormSq A (x' - u)) C y)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ C) :
    weightedNormSq A (y - z) ≤ weightedNormSq A (u - z) := by
  have hpyth := weightedNormSq_sub_add_le_of_isMinOn hC hA hy hmin hz
  linarith [weightedNormSq_nonneg hA (u - y)]

end MinimizerInequalities

/-! ### Continuity of `weightedProj` and canonical Tikhonov PSD projection -/

section SemidefiniteProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_coercive_weightedNormSq {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ weightedNormSq B v := by
  have hdet : (CFC.sqrt B).det ≠ 0 := fun hd ↦ by
    have hpos := hB.det_pos
    rw [← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg, Matrix.det_mul, hd, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  set T := (CFC.sqrt B).toEuclideanCLE hdet
  set M : ℝ := max ‖(T.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M⁻¹ ^ 2, pow_pos (inv_pos.mpr hMpos) 2, fun v ↦ ?_⟩
  have hv : ‖v‖ ≤ M * ‖T v‖ := by
    calc ‖v‖ = ‖T.symm (T v)‖ := by rw [T.symm_apply_apply]
      _ ≤ ‖(T.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ * ‖T v‖ :=
          (T.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).le_opNorm (T v)
      _ ≤ M * ‖T v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hsq : (M⁻¹ * ‖v‖) ^ 2 ≤ ‖T v‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hMpos.le) (norm_nonneg _))
      ((inv_mul_le_iff₀ hMpos).mpr hv) 2
  have hnorm : ‖T v‖ ^ 2 = weightedNormSq B v := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [T, Matrix.toEuclideanCLE_apply]
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hh := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian.eq
    have hcomp :
        (CFC.sqrt B)ᴴ.toEuclideanLin ((CFC.sqrt B).toEuclideanLin v) = B.toEuclideanLin v := by
      rw [← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hh,
        CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    rw [hcomp, weightedNormSq_def]
  rwa [mul_pow, hnorm] at hsq

private noncomputable def matEntryL1 (D : Matrix ι ι ℝ) : ℝ := ∑ i : ι, ∑ j : ι, |D i j|

omit [DecidableEq ι] in
private lemma matEntryL1_nonneg (D : Matrix ι ι ℝ) : 0 ≤ matEntryL1 D :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

omit [DecidableEq ι] in
private lemma continuous_matEntryL1 : Continuous (matEntryL1 : Matrix ι ι ℝ → ℝ) := by
  unfold matEntryL1; fun_prop

private lemma abs_weightedInner_le (D : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    |weightedInner D x y| ≤ matEntryL1 D * ‖x‖ * ‖y‖ := by
  rw [weightedInner_eq_sum]
  calc |∑ i : ι, ∑ j : ι, D i j * x i * y j|
      ≤ ∑ i : ι, |∑ j : ι, D i j * x i * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |D i j * x i * y j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |D i j| * ‖x‖ * ‖y‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hx : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        have hy : |y j| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j
        exact mul_le_mul (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hy (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    _ = matEntryL1 D * ‖x‖ * ‖y‖ := by simp only [matEntryL1, ← Finset.sum_mul, mul_assoc]

/-- Joint continuity of the positive-definite weighted projection `(B, u) ↦ weightedProj C B u`
on `{B : Matrix ι ι ℝ | B.PosDef} ×ˢ Set.univ` for any nonempty closed convex set `C`. -/
theorem continuousOn_weightedProj {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    ContinuousOn (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ weightedProj C p.1 p.2)
      ({B : Matrix ι ι ℝ | B.PosDef} ×ˢ Set.univ) := by
  rintro ⟨B₀, u₀⟩ ⟨hB₀, _⟩
  obtain ⟨c, hc_pos, hc_coerc⟩ := exists_coercive_weightedNormSq hB₀
  set y₀ : EuclideanSpace ℝ ι := weightedProj C B₀ u₀
  have hy₀_mem : y₀ ∈ C := weightedProj_mem hC_ne hC_closed hC_conv hB₀ u₀
  have hnb : ∀ᶠ p : Matrix ι ι ℝ × EuclideanSpace ℝ ι in
      𝓝[{B : Matrix ι ι ℝ | B.PosDef} ×ˢ Set.univ] (B₀, u₀),
      p.1.PosDef ∧ matEntryL1 (B₀ - p.1) ≤ c / 2 := by
    have hcont : ContinuousAt (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
        matEntryL1 (B₀ - p.1)) (B₀, u₀) :=
      (continuous_matEntryL1.comp (continuous_const.sub continuous_fst)).continuousAt
    have h1 : ∀ᶠ p : Matrix ι ι ℝ × EuclideanSpace ℝ ι in
        𝓝[{B : Matrix ι ι ℝ | B.PosDef} ×ˢ Set.univ] (B₀, u₀), p.1.PosDef :=
      eventually_mem_nhdsWithin.mono fun _ hp ↦ hp.1
    have hval : matEntryL1 (B₀ - B₀) < c / 2 := by simp [matEntryL1, half_pos hc_pos]
    exact h1.and (nhdsWithin_le_nhds
      ((hcont.eventually (gt_mem_nhds hval)).mono fun _ hp ↦ hp.le))
  have hdist_le : ∀ᶠ p : Matrix ι ι ℝ × EuclideanSpace ℝ ι in
      𝓝[{B : Matrix ι ι ℝ | B.PosDef} ×ˢ Set.univ] (B₀, u₀),
      dist (weightedProj C p.1 p.2) y₀ ≤
        (2 / c) * (matEntryL1 (B₀ - p.1) * ‖y₀ - u₀‖ + matEntryL1 p.1 * ‖p.2 - u₀‖) := by
    refine hnb.mono fun p ⟨hpB, hpL1⟩ ↦ ?_
    set B := p.1; set u := p.2; set y := weightedProj C B u
    have hvi₀ : weightedInner B₀ (u₀ - y₀) (y - y₀) ≤ 0 :=
      ((eq_weightedProj_iff hC_ne hC_closed hC_conv hB₀).mp rfl).2 y
        (weightedProj_mem hC_ne hC_closed hC_conv hpB u)
    have hvi : weightedInner B (u - y) (y₀ - y) ≤ 0 :=
      ((eq_weightedProj_iff hC_ne hC_closed hC_conv hpB).mp rfl).2 y₀ hy₀_mem
    have h₀' : 0 ≤ weightedInner B₀ (y₀ - u₀) (y - y₀) := by
      have : weightedInner B₀ (y₀ - u₀) (y - y₀) = -weightedInner B₀ (u₀ - y₀) (y - y₀) := by
        rw [← weightedInner_neg_left, neg_sub]
      linarith
    have h' : weightedInner B (y - u) (y - y₀) ≤ 0 := by
      have : weightedInner B (y - u) (y - y₀) = weightedInner B (u - y) (y₀ - y) := by
        rw [← neg_sub u y, ← neg_sub y₀ y, weightedInner_neg_left, weightedInner_neg_right,
          neg_neg]
      linarith
    have hsplit :
        weightedInner B₀ (y - u₀) (y - y₀) - weightedInner B (y - u) (y - y₀) =
          weightedInner (B₀ - B) (y - y₀) (y - y₀) +
            weightedInner (B₀ - B) (y₀ - u₀) (y - y₀) +
            weightedInner B (u - u₀) (y - y₀) := by
      simp only [weightedInner_eq_sum, Matrix.sub_apply, PiLp.sub_apply,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsub : weightedNormSq B₀ (y - y₀) =
        weightedInner B₀ (y - u₀) (y - y₀) - weightedInner B₀ (y₀ - u₀) (y - y₀) := by
      rw [weightedNormSq_eq_weightedInner, ← weightedInner_sub_left]; congr 1; abel
    have h1 := (le_abs_self _).trans (abs_weightedInner_le (B₀ - B) (y - y₀) (y - y₀))
    have h2 := (le_abs_self _).trans (abs_weightedInner_le (B₀ - B) (y₀ - u₀) (y - y₀))
    have h3 := (le_abs_self _).trans (abs_weightedInner_le B (u - u₀) (y - y₀))
    have hco := hc_coerc (y - y₀)
    have hquad2 : matEntryL1 (B₀ - B) * ‖y - y₀‖ * ‖y - y₀‖ ≤ (c / 2) * ‖y - y₀‖ ^ 2 := by
      rw [show matEntryL1 (B₀ - B) * ‖y - y₀‖ * ‖y - y₀‖ = matEntryL1 (B₀ - B) * ‖y - y₀‖ ^ 2
        by ring]
      exact mul_le_mul_of_nonneg_right hpL1 (sq_nonneg _)
    have hquad : (c / 2) * ‖y - y₀‖ ^ 2 ≤
        (matEntryL1 (B₀ - B) * ‖y₀ - u₀‖ + matEntryL1 B * ‖u - u₀‖) * ‖y - y₀‖ := by linarith
    rw [dist_eq_norm]
    by_cases hy0 : ‖y - y₀‖ = 0
    · rw [hy0]
      exact mul_nonneg (div_nonneg zero_le_two hc_pos.le) (add_nonneg
        (mul_nonneg (matEntryL1_nonneg _) (norm_nonneg _))
        (mul_nonneg (matEntryL1_nonneg _) (norm_nonneg _)))
    · have hy_pos : 0 < ‖y - y₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      have hdiv : (c / 2) * ‖y - y₀‖ ≤
          matEntryL1 (B₀ - B) * ‖y₀ - u₀‖ + matEntryL1 B * ‖u - u₀‖ := by nlinarith
      rw [← le_div_iff₀' (half_pos hc_pos)] at hdiv
      calc ‖y - y₀‖ ≤ (matEntryL1 (B₀ - B) * ‖y₀ - u₀‖ + matEntryL1 B * ‖u - u₀‖) / (c / 2) :=
            hdiv
        _ = (2 / c) * (matEntryL1 (B₀ - B) * ‖y₀ - u₀‖ + matEntryL1 B * ‖u - u₀‖) := by ring
  have hrhs_tendsto :
      Tendsto (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
        (2 / c) * (matEntryL1 (B₀ - p.1) * ‖y₀ - u₀‖ + matEntryL1 p.1 * ‖p.2 - u₀‖))
        (𝓝[{B : Matrix ι ι ℝ | B.PosDef} ×ˢ Set.univ] (B₀, u₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
        (2 / c) * (matEntryL1 (B₀ - p.1) * ‖y₀ - u₀‖ + matEntryL1 p.1 * ‖p.2 - u₀‖)) :=
      continuous_const.mul (Continuous.add
        ((continuous_matEntryL1.comp (continuous_const.sub continuous_fst)).mul continuous_const)
        ((continuous_matEntryL1.comp continuous_fst).mul
          (continuous_snd.sub continuous_const).norm))
    have hzero : (2 / c) * (matEntryL1 (B₀ - B₀) * ‖y₀ - u₀‖ + matEntryL1 B₀ * ‖u₀ - u₀‖) = 0 :=
      by simp [matEntryL1]
    exact hzero ▸ hcont.continuousAt.continuousWithinAt
  exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hrhs_tendsto (Eventually.of_forall fun _ ↦ dist_nonneg) hdist_le)

private lemma continuous_weightedNormSq (A : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ weightedNormSq A (u - x)) := by
  have h : (fun x : EuclideanSpace ℝ ι ↦ weightedNormSq A (u - x)) =
      fun x ↦ ∑ i : ι, ∑ j : ι, A i j * (u i - x i) * (u j - x j) := by
    ext x; simp only [weightedNormSq_eq_sum, PiLp.sub_apply]
  rw [h]; fun_prop

private lemma weightedNormSq_convex_combo {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {v₁ v₂ : EuclideanSpace ℝ ι} {a b : ℝ} (hab : a + b = 1) :
    weightedNormSq A (a • v₁ + b • v₂) =
      a * weightedNormSq A v₁ + b * weightedNormSq A v₂ - a * b * weightedNormSq A (v₁ - v₂) := by
  have hSym := transpose_eq_self_of_posSemidef hA
  rw [weightedNormSq_add_eq hSym, weightedNormSq_smul, weightedNormSq_smul,
    weightedInner_smul_left, weightedInner_smul_right, weightedNormSq_sub_eq hSym]
  have ha : a ^ 2 = a - a * b := by calc a ^ 2 = a * (a + b) - a * b := by ring
    _ = a * 1 - a * b := by rw [hab]
    _ = a - a * b := by ring
  have hb : b ^ 2 = b - a * b := by calc b ^ 2 = b * (a + b) - a * b := by ring
    _ = b * 1 - a * b := by rw [hab]
    _ = b - a * b := by ring
  rw [ha, hb]; ring

private lemma minimizers_nonempty_closed_convex {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u : EuclideanSpace ℝ ι) :
    let M : Set (EuclideanSpace ℝ ι) :=
      {y ∈ C | IsMinOn (fun x ↦ weightedNormSq A (u - x)) C y}
    M.Nonempty ∧ IsClosed M ∧ Convex ℝ M := by
  intro M
  obtain ⟨y₁, hy₁_mem, hy₁_min⟩ :=
    hC_comp.exists_isMinOn hC_ne (continuous_weightedNormSq A u).continuousOn
  have hM_eq : M = C ∩ {y | weightedNormSq A (u - y) ≤ weightedNormSq A (u - y₁)} := by
    ext y
    exact ⟨fun ⟨hyC, hymin⟩ ↦ ⟨hyC, hymin hy₁_mem⟩,
      fun ⟨hyC, hle⟩ ↦ ⟨hyC, fun z hz ↦ hle.trans (hy₁_min hz)⟩⟩
  refine ⟨⟨y₁, hy₁_mem, hy₁_min⟩, ?_, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  · rw [hM_eq]
    exact hC_comp.isClosed.inter (isClosed_le (continuous_weightedNormSq A u) continuous_const)
  · refine ⟨hC_conv hx₁.1 hx₂.1 ha hb hab, fun z hz ↦ ?_⟩
    have hvec : u - (a • x₁ + b • x₂) = a • (u - x₁) + b • (u - x₂) := by
      have hu : u = a • u + b • u := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hu]
      simp only [smul_sub]; abel
    dsimp only; rw [hvec, weightedNormSq_convex_combo hA hab]
    have hnn := mul_nonneg (mul_nonneg ha hb) (weightedNormSq_nonneg hA ((u - x₁) - (u - x₂)))
    have hlin : a * weightedNormSq A (u - x₁) + b * weightedNormSq A (u - x₂) ≤
        weightedNormSq A (u - z) := by
      calc a * weightedNormSq A (u - x₁) + b * weightedNormSq A (u - x₂)
          ≤ a * weightedNormSq A (u - z) + b * weightedNormSq A (u - z) :=
            add_le_add (mul_le_mul_of_nonneg_left (hx₁.2 hz) ha)
              (mul_le_mul_of_nonneg_left (hx₂.2 hz) hb)
        _ = (a + b) * weightedNormSq A (u - z) := by ring
        _ = weightedNormSq A (u - z) := by rw [hab, one_mul]
    calc a * weightedNormSq A (u - x₁) + b * weightedNormSq A (u - x₂) -
            a * b * weightedNormSq A ((u - x₁) - (u - x₂))
        ≤ a * weightedNormSq A (u - x₁) + b * weightedNormSq A (u - x₂) - 0 :=
          sub_le_sub_left hnn _
      _ = a * weightedNormSq A (u - x₁) + b * weightedNormSq A (u - x₂) := sub_zero _
      _ ≤ weightedNormSq A (u - z) := hlin

/-- **Tikhonov regularization convergence**: when `C` is nonempty, compact, and convex and `A` is
positive semidefinite, there exists a unique minimizer `y₀` in
`M = {y ∈ C | IsMinOn (fun x ↦ ‖u - x‖_A^2) C y}` minimizing `‖y - u‖^2`, and the Tikhonov
regularized projections `weightedProj C (A + (n + 1)⁻¹ • 1) u` converge to `y₀` as `n → ∞`. -/
theorem tendsto_weightedProj_tikhonov_of_isMinOn {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u : EuclideanSpace ℝ ι) :
    let M : Set (EuclideanSpace ℝ ι) :=
      {y ∈ C | IsMinOn (fun x ↦ weightedNormSq A (u - x)) C y}
    ∃ y₀ ∈ M, IsMinOn (fun y ↦ ‖y - u‖ ^ 2) M y₀ ∧
      (∀ y ∈ M, IsMinOn (fun z ↦ ‖z - u‖ ^ 2) M y → y = y₀) ∧
      Tendsto (fun n : ℕ ↦
        weightedProj C (A + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) u) atTop (𝓝 y₀) := by
  intro M
  obtain ⟨hM_ne, hM_closed, hM_conv⟩ :=
    minimizers_nonempty_closed_convex hC_ne hC_comp hC_conv hA u
  have hI : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  set y₀ : EuclideanSpace ℝ ι := weightedProj M 1 u
  have hy₀_mem : y₀ ∈ M := weightedProj_mem hM_ne hM_closed hM_conv hI u
  have hy₀_min : IsMinOn (fun y ↦ ‖y - u‖ ^ 2) M y₀ := fun y hy ↦ by
    change ‖y₀ - u‖ ^ 2 ≤ ‖y - u‖ ^ 2
    rw [norm_sub_rev y₀ u, norm_sub_rev y u]
    simpa only [weightedNormSq_one] using
      weightedNormSq_sub_weightedProj_le hM_ne hM_closed hM_conv hI u hy
  have huniq : ∀ y, y ∈ M → IsMinOn (fun z ↦ ‖z - u‖ ^ 2) M y → y = y₀ := fun y hy hy_min ↦ by
    refine eq_weightedProj_of_isMinOn hM_ne hM_closed hM_conv hI hy fun z hz ↦ ?_
    have hle := hy_min hz
    change ‖y - u‖ ^ 2 ≤ ‖z - u‖ ^ 2 at hle
    rw [norm_sub_rev y u, norm_sub_rev z u] at hle
    change weightedNormSq (1 : Matrix ι ι ℝ) (u - y) ≤ weightedNormSq (1 : Matrix ι ι ℝ) (u - z)
    simpa only [weightedNormSq_one] using hle
  let eps : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let x : ℕ → EuclideanSpace ℝ ι := fun n ↦ weightedProj C (A + eps n • (1 : Matrix ι ι ℝ)) u
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ inv_pos.mpr (by positivity)
  have hB_pd : ∀ n : ℕ, (A + eps n • (1 : Matrix ι ι ℝ)).PosDef := fun n ↦
    Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul (heps_pos n))
  have hx_mem : ∀ n : ℕ, x n ∈ C := fun n ↦
    weightedProj_mem hC_ne hC_comp.isClosed hC_conv (hB_pd n) u
  have hx_ineq : ∀ n : ℕ, weightedNormSq A (u - x n) + eps n * ‖u - x n‖ ^ 2 ≤
      weightedNormSq A (u - y₀) + eps n * ‖u - y₀‖ ^ 2 := fun n ↦ by
    simpa only [x, weightedNormSq_add_matrix, weightedNormSq_smul_matrix, weightedNormSq_one]
      using weightedNormSq_sub_weightedProj_le hC_ne hC_comp.isClosed hC_conv
        (hB_pd n) u hy₀_mem.1
  have hx_Amin : ∀ n : ℕ, weightedNormSq A (u - y₀) ≤ weightedNormSq A (u - x n) := fun n ↦
    hy₀_mem.2 (hx_mem n)
  have hx_norm_le : ∀ n : ℕ, ‖u - x n‖ ^ 2 ≤ ‖u - y₀‖ ^ 2 := fun n ↦
    le_of_mul_le_mul_left (by linarith [hx_Amin n, hx_ineq n]) (heps_pos n)
  have heps_tendsto : Tendsto eps atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hx_weighted_tendsto :
      Tendsto (fun n ↦ weightedNormSq A (u - x n)) atTop (𝓝 (weightedNormSq A (u - y₀))) := by
    have hrhs : Tendsto (fun n ↦ weightedNormSq A (u - y₀) + eps n * ‖u - y₀‖ ^ 2)
        atTop (𝓝 (weightedNormSq A (u - y₀))) := by
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add (heps_tendsto.mul tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall hx_Amin) (Eventually.of_forall fun n ↦ by
        linarith [hx_ineq n, mul_nonneg (heps_pos n).le (sq_nonneg ‖u - x n‖)])
  have hclust : ∀ z ∈ C, MapClusterPt z atTop x → z = y₀ := fun z hzC hmz ↦ by
    have hwf_eq : weightedNormSq A (u - z) = weightedNormSq A (u - y₀) := eq_of_nhds_neBot
      (ClusterPt.mono ((continuous_weightedNormSq A u).continuousAt.mapClusterPt hmz)
        hx_weighted_tendsto)
    have hzM : z ∈ M := ⟨hzC, fun w hw ↦ by
      change weightedNormSq A (u - z) ≤ weightedNormSq A (u - w)
      rw [hwf_eq]; exact hy₀_mem.2 hw⟩
    have hnorm_clust : MapClusterPt (‖u - z‖ ^ 2) atTop (fun n ↦ ‖u - x n‖ ^ 2) :=
      ((continuous_const.sub continuous_id).norm.pow 2).continuousAt.mapClusterPt hmz
    have hnorm_mem : ‖u - z‖ ^ 2 ∈ Set.Iic (‖u - y₀‖ ^ 2) :=
      isClosed_Iic.mem_of_mapClusterPt hnorm_clust (Eventually.of_forall hx_norm_le)
    rw [Set.mem_Iic] at hnorm_mem
    have hnorm_le : ‖z - u‖ ^ 2 ≤ ‖y₀ - u‖ ^ 2 := by simpa only [norm_sub_rev] using hnorm_mem
    have hle2 := weightedNormSq_weightedProj_sub_add_le hM_ne hM_closed hM_conv hI u hzM
    simp only [weightedNormSq_one, norm_sub_rev u] at hle2
    have hsq_zero : ‖y₀ - z‖ ^ 2 = 0 := by linarith [sq_nonneg ‖y₀ - z‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))).symm
  exact ⟨y₀, hy₀_mem, hy₀_min, huniq,
    hC_comp.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hx_mem) hclust⟩

/-- Canonical Tikhonov-selected positive-semidefinite weighted projection onto `C` with matrix
`A`, defined as `lim_{n → ∞} Π_C^{A + (n + 1)⁻¹ I}(u)` when `C` is nonempty, closed, and convex
and `A` is positive semidefinite, and defaulting to `u` otherwise. -/
noncomputable def weightedSemidefProj (C : Set (EuclideanSpace ℝ ι)) (A : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  @ite (EuclideanSpace ℝ ι) (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ A.PosSemidef)
    (Classical.propDecidable _)
    (Filter.limUnder Filter.atTop
      (fun n : ℕ ↦ weightedProj C (A + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) u))
    u

/-- Definitional unfolding of `PaperLib.Optimization.weightedSemidefProj`. -/
theorem weightedSemidefProj_def (C : Set (EuclideanSpace ℝ ι)) (A : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    weightedSemidefProj C A u =
      @ite (EuclideanSpace ℝ ι) (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ A.PosSemidef)
        (Classical.propDecidable _)
        (Filter.limUnder Filter.atTop
          (fun n : ℕ ↦ weightedProj C (A + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) u))
        u := by
  rfl

private lemma weightedSemidefProj_eq_limUnder {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hA : A.PosSemidef)
    (u : EuclideanSpace ℝ ι) :
    weightedSemidefProj C A u =
      Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ weightedProj C (A + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) u) := by
  classical
  have h : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ A.PosSemidef := ⟨hC_ne, hC_closed, hC_conv, hA⟩
  rw [weightedSemidefProj_def]; split_ifs; rfl

private lemma weightedSemidefProj_spec {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u : EuclideanSpace ℝ ι) :
    let M : Set (EuclideanSpace ℝ ι) :=
      {y ∈ C | IsMinOn (fun x ↦ weightedNormSq A (u - x)) C y}
    weightedSemidefProj C A u ∈ M ∧
      IsMinOn (fun y ↦ ‖y - u‖ ^ 2) M (weightedSemidefProj C A u) ∧
      (∀ y ∈ M, IsMinOn (fun z ↦ ‖z - u‖ ^ 2) M y → y = weightedSemidefProj C A u) ∧
      Tendsto (fun n : ℕ ↦
        weightedProj C (A + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) u)
        atTop (𝓝 (weightedSemidefProj C A u)) := by
  obtain ⟨y₀, hy₀_mem, hy₀_norm, hy₀_uniq, hy₀_tend⟩ :=
    tendsto_weightedProj_tikhonov_of_isMinOn hC_ne hC_comp hC_conv hA u
  have hlim : weightedSemidefProj C A u = y₀ := by
    rw [weightedSemidefProj_eq_limUnder hC_ne hC_comp.isClosed hC_conv hA]
    exact hy₀_tend.limUnder_eq
  rw [hlim]; exact ⟨hy₀_mem, hy₀_norm, hy₀_uniq, hy₀_tend⟩

/-- Points in `C` are fixed unconditionally by `weightedSemidefProj C A`. -/
@[simp]
theorem weightedSemidefProj_eq_self {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    {u : EuclideanSpace ℝ ι} (hu : u ∈ C) :
    weightedSemidefProj C A u = u := by
  classical
  by_cases h : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ A.PosSemidef
  · rw [weightedSemidefProj_eq_limUnder h.1 h.2.1 h.2.2.1 h.2.2.2]
    have hconst : (fun n : ℕ ↦ weightedProj C (A + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) u) =
        fun _ ↦ u := by funext n; exact weightedProj_eq_self hu
    rw [hconst]; exact (tendsto_const_nhds (x := u)).limUnder_eq
  · rw [weightedSemidefProj_def]; split_ifs; rfl

/-- When `C` is nonempty, compact, and convex and `A` is positive semidefinite, the Tikhonov
sequence `n ↦ weightedProj C (A + (n + 1)⁻¹ • 1) u` converges to `weightedSemidefProj C A u`. -/
theorem tendsto_weightedProj_tikhonov {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u : EuclideanSpace ℝ ι) :
    Tendsto (fun n : ℕ ↦ weightedProj C (A + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) u)
      atTop (𝓝 (weightedSemidefProj C A u)) :=
  (weightedSemidefProj_spec hC_ne hC_comp hC_conv hA u).2.2.2

/-- Feasibility of `weightedSemidefProj`: for nonempty compact convex `C` and positive
semidefinite `A`, `weightedSemidefProj C A u ∈ C`. -/
theorem weightedSemidefProj_mem {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u : EuclideanSpace ℝ ι) :
    weightedSemidefProj C A u ∈ C :=
  (weightedSemidefProj_spec hC_ne hC_comp hC_conv hA u).1.1

/-- Optimality of `weightedSemidefProj`: for nonempty compact convex `C` and positive
semidefinite `A`, `weightedSemidefProj C A u` minimizes `x ↦ ‖u - x‖_A^2` over `C`. -/
theorem weightedSemidefProj_isMinOn {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u : EuclideanSpace ℝ ι) :
    IsMinOn (fun x ↦ weightedNormSq A (u - x)) C (weightedSemidefProj C A u) :=
  (weightedSemidefProj_spec hC_ne hC_comp hC_conv hA u).1.2

/-- Minimum-Euclidean-norm property among `A`-weighted minimizers: `weightedSemidefProj C A u`
minimizes `y ↦ ‖y - u‖^2` over `{y ∈ C | IsMinOn (fun x ↦ ‖u - x‖_A^2) C y}`. -/
theorem weightedSemidefProj_isMinOn_normSq {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u : EuclideanSpace ℝ ι) :
    IsMinOn (fun y ↦ ‖y - u‖ ^ 2)
      {y ∈ C | IsMinOn (fun x ↦ weightedNormSq A (u - x)) C y} (weightedSemidefProj C A u) :=
  (weightedSemidefProj_spec hC_ne hC_comp hC_conv hA u).2.1

/-- Uniqueness characterization of `weightedSemidefProj`: any minimizer `y ∈ C` of
`x ↦ ‖u - x‖_A^2` that also minimizes `z ↦ ‖z - u‖^2` among all such minimizers equals
`weightedSemidefProj C A u`. -/
theorem eq_weightedSemidefProj_of_isMinOn {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {u y : EuclideanSpace ℝ ι}
    (hy_mem : y ∈ C) (hy_A : IsMinOn (fun x ↦ weightedNormSq A (u - x)) C y)
    (hy_norm : IsMinOn (fun z ↦ ‖z - u‖ ^ 2)
      {z ∈ C | IsMinOn (fun x ↦ weightedNormSq A (u - x)) C z} y) :
    y = weightedSemidefProj C A u :=
  (weightedSemidefProj_spec hC_ne hC_comp hC_conv hA u).2.2.1 y ⟨hy_mem, hy_A⟩ hy_norm

/-- Pythagorean inequality for `weightedSemidefProj`: for nonempty compact convex `C`, positive
semidefinite `A`, and any `y ∈ C`,
`‖weightedSemidefProj C A u - y‖_A^2 + ‖u - weightedSemidefProj C A u‖_A^2 ≤ ‖u - y‖_A^2`. -/
theorem weightedNormSq_weightedSemidefProj_sub_add_le {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ C) :
    weightedNormSq A (weightedSemidefProj C A u - y) +
        weightedNormSq A (u - weightedSemidefProj C A u) ≤
      weightedNormSq A (u - y) :=
  weightedNormSq_sub_add_le_of_isMinOn hC_conv hA
    (weightedSemidefProj_mem hC_ne hC_comp hC_conv hA u)
    (fun z hz ↦ by simpa only [← neg_sub u, weightedNormSq_neg] using
      weightedSemidefProj_isMinOn hC_ne hC_comp hC_conv hA u hz) hy

/-- Non-expansiveness relative to `C` for `weightedSemidefProj`: for nonempty compact convex `C`,
positive semidefinite `A`, and any `y ∈ C`,
`‖weightedSemidefProj C A u - y‖_A^2 ≤ ‖u - y‖_A^2`. -/
theorem weightedNormSq_weightedSemidefProj_sub_le {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ C) :
    weightedNormSq A (weightedSemidefProj C A u - y) ≤ weightedNormSq A (u - y) := by
  have hpyth := weightedNormSq_weightedSemidefProj_sub_add_le hC_ne hC_comp hC_conv hA u hy
  linarith [weightedNormSq_nonneg hA (u - weightedSemidefProj C A u)]

/-- Consistency with `weightedProj`: whenever `A` is positive definite,
`weightedSemidefProj C A u = weightedProj C A u` for every set `C` and vector `u`. -/
theorem weightedSemidefProj_eq_weightedProj {C : Set (EuclideanSpace ℝ ι)}
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (u : EuclideanSpace ℝ ι) :
    weightedSemidefProj C A u = weightedProj C A u := by
  by_cases hC : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C
  · rw [weightedSemidefProj_eq_limUnder hC.1 hC.2.1 hC.2.2 hA.posSemidef]
    have hcont := continuousOn_weightedProj hC.1 hC.2.1 hC.2.2 (A, u) ⟨hA, Set.mem_univ u⟩
    have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq : Tendsto (fun n : ℕ ↦ (A + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ), u))
        atTop (𝓝[{B : Matrix ι ι ℝ | B.PosDef} ×ˢ Set.univ] (A, u)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ⟨?_, Set.mem_univ u⟩⟩
      · have hmat : Tendsto (fun n : ℕ ↦ A + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ))
            atTop (𝓝 A) := by
          simpa only [zero_smul, add_zero] using
            tendsto_const_nhds.add (heps.smul_const (1 : Matrix ι ι ℝ))
        exact hmat.prodMk_nhds tendsto_const_nhds
      · exact Matrix.PosDef.posSemidef_add hA.posSemidef
          (Matrix.PosDef.one.smul (inv_pos.mpr (by positivity)))
    exact (hcont.tendsto.comp hseq).limUnder_eq
  · classical
    have h1 : ¬ (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ A.PosSemidef) :=
      fun hp ↦ hC ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have h2 : ¬ (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ A.PosDef) :=
      fun hp ↦ hC ⟨hp.1, hp.2.1, hp.2.2.1⟩
    rw [weightedSemidefProj_def, weightedProj_def, dite_eq_right h2]
    split_ifs
    rfl

/-- Joint Borel measurability of `(A, u) ↦ weightedSemidefProj C A u` on
`Matrix ι ι ℝ × EuclideanSpace ℝ ι` whenever `C` is nonempty, compact, and convex. -/
theorem measurable_weightedSemidefProj {C : Set (EuclideanSpace ℝ ι)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) :
    Measurable (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ weightedSemidefProj C p.1 p.2) := by
  classical
  let S : Set (Matrix ι ι ℝ × EuclideanSpace ℝ ι) :=
    {A : Matrix ι ι ℝ | A.PosSemidef} ×ˢ (Set.univ : Set (EuclideanSpace ℝ ι))
  have hS_meas : MeasurableSet S :=
    (isClosed_setOfPred_posSemidef.prod isClosed_univ).measurableSet
  let approx : ℕ → Matrix ι ι ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun n ↦ S.piecewise
    (fun p ↦ weightedProj C (p.1 + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) p.2) (fun p ↦ p.2)
  have happrox_meas : ∀ n : ℕ, Measurable (approx n) := fun n ↦ by
    have hcomp :
        ContinuousOn
          (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
            weightedProj C (p.1 + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) p.2) S :=
      (continuousOn_weightedProj hC_ne hC_comp.isClosed hC_conv).comp
        ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨Matrix.PosDef.posSemidef_add hp.1
          (Matrix.PosDef.one.smul (inv_pos.mpr (by positivity))),
          Set.mem_univ _⟩
    exact hcomp.measurable_piecewise continuous_snd.continuousOn hS_meas
  have htend : Tendsto approx atTop
      (𝓝 (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ weightedSemidefProj C p.1 p.2)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨A, u⟩
    by_cases hA : A.PosSemidef
    · have heq : (fun n : ℕ ↦ approx n (A, u)) =
          fun n : ℕ ↦ weightedProj C (A + (((n : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) u := by
        funext n; exact Set.piecewise_eq_of_mem _ _ _ ⟨hA, Set.mem_univ _⟩
      rw [heq]; exact tendsto_weightedProj_tikhonov hC_ne hC_comp hC_conv hA u
    · have hnot_cond : ¬ (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ A.PosSemidef) :=
        fun h ↦ hA h.2.2.2
      have heq : (fun n : ℕ ↦ approx n (A, u)) = fun _ ↦ u := by
        funext n; exact Set.piecewise_eq_of_notMem _ _ _ fun h ↦ hA h.1
      have hval : weightedSemidefProj C A u = u := by
        rw [weightedSemidefProj_def]; split_ifs; rfl
      rw [heq, hval]; exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable happrox_meas htend

/-- **Closed-form box projection for nonnegative diagonal weights**: on
`C = {x | ∀ i, |x i| ≤ D}` with `0 ≤ D` and `∀ i, 0 ≤ d i`,
`(weightedSemidefProj C (diagonal d) u) i = max (-D) (min D (u i))`. -/
theorem weightedSemidefProj_diagonal_box {D : ℝ} (hD : 0 ≤ D) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (u : EuclideanSpace ℝ ι) (i : ι) :
    weightedSemidefProj {x : EuclideanSpace ℝ ι | ∀ j, |x j| ≤ D} (diagonal d) u i =
      max (-D) (min D (u i)) := by
  let C : Set (EuclideanSpace ℝ ι) := {x : EuclideanSpace ℝ ι | ∀ j, |x j| ≤ D}
  have hC_ne : C.Nonempty := ⟨0, fun _ ↦ by simp [hD]⟩
  have hC_comp : IsCompact C := by
    have hpre : C = (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)) ⁻¹'
        (Set.univ.pi fun _ : ι ↦ Set.Icc (-D) D) := by
      ext x; simp only [C, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred_eq,
        abs_le]; rfl
    rw [hpre]
    exact (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb hab j ↦ by
    simp only [C, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * D + b * D := add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
          (mul_le_mul_of_nonneg_left (hy j) hb)
      _ = D := by rw [← add_mul, hab, one_mul]
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦ max (-D) (min D (u j))
  have hw_mem : w ∈ C := fun j ↦ by
    change |max (-D) (min D (u j))| ≤ D; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcoord_sq : ∀ z ∈ C, ∀ j : ι, (u j - w j) ^ 2 ≤ (u j - z j) ^ 2 := fun z hz j ↦ by
    have hzj := abs_le.mp (hz j)
    change (u j - max (-D) (min D (u j))) ^ 2 ≤ (u j - z j) ^ 2
    rcases le_total (u j) (-D) with hu_lo | hu_hi
    · rw [min_eq_right (hu_lo.trans (by linarith)), max_eq_left hu_lo, sq_le_sq,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rcases le_total (u j) D with hu_mid | hu_top
      · rw [min_eq_right hu_mid, max_eq_right hu_hi, sub_self, zero_pow two_ne_zero]
        exact sq_nonneg _
      · rw [min_eq_left hu_top, max_eq_right (by linarith), sq_le_sq,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hw_A : IsMinOn (fun x ↦ weightedNormSq (diagonal d) (u - x)) C w := fun z hz ↦ by
    simp only [weightedNormSq_diagonal, PiLp.sub_apply]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoord_sq z hz j) (hd j)
  have hw_norm : IsMinOn (fun z ↦ ‖z - u‖ ^ 2)
      {z ∈ C | IsMinOn (fun x ↦ weightedNormSq (diagonal d) (u - x)) C z} w := fun z hz ↦ by
    have h1 : ‖u - w‖ ^ 2 ≤ ‖u - z‖ ^ 2 := by
      have hdiag : (1 : Matrix ι ι ℝ) = diagonal (fun _ ↦ (1 : ℝ)) := by
        ext a b; simp [Matrix.one_apply, Matrix.diagonal_apply]
      rw [← weightedNormSq_one, ← weightedNormSq_one, hdiag,
        weightedNormSq_diagonal, weightedNormSq_diagonal]
      simp only [one_mul, PiLp.sub_apply]; exact Finset.sum_le_sum fun j _ ↦ hcoord_sq z hz.1 j
    change ‖w - u‖ ^ 2 ≤ ‖z - u‖ ^ 2; rwa [norm_sub_rev w u, norm_sub_rev z u]
  have heq := eq_weightedSemidefProj_of_isMinOn hC_ne hC_comp hC_conv
    ((diagonal_posSemidef_iff d).mpr hd) hw_mem hw_A hw_norm
  rw [← heq]

end SemidefiniteProjection

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma finTwo_rankOne_box_isMinOn {u y : EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 = 2) (hy0 : y 0 = 1) :
    IsMinOn (fun x ↦ weightedNormSq (diagonal ![1, 0]) (u - x))
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i| ≤ 1} y := fun z hz ↦ by
  simp only [weightedNormSq_diagonal, Fin.sum_univ_two, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, one_mul]
  have hz0 := abs_le.mp (hz 0)
  change (u 0 - y 0) ^ 2 ≤ (u 0 - z 0) ^ 2
  rw [hu0, hy0, sq_le_sq, abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]
  linarith

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with rank-1 PSD matrix `diag(1, 0)` on
`[-1, 1]^2`: `A` is positive semidefinite but not positive definite, and
`weightedSemidefProj C A (2, 3) = (1, 1)` belongs to `C` and minimizes `‖u - ·‖_A^2` on `C`. -/
private theorem weightedSemidefProj_finTwo_rankOne_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, |x i| ≤ 1}
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    A.PosSemidef ∧ ¬ A.PosDef ∧ weightedSemidefProj C A u = w ∧
      w ∈ C ∧ IsMinOn (fun x ↦ weightedNormSq A (u - x)) C w := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, |x i| ≤ 1}
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hpsd : A.PosSemidef := (diagonal_posSemidef_iff _).mpr fun i ↦ by fin_cases i <;> norm_num
  have hnotpd : ¬ A.PosDef := by
    rw [diagonal_posDef_iff]; push Not; exact ⟨1, by norm_num⟩
  have hbox : weightedSemidefProj C A u = w := by
    ext i
    rw [weightedSemidefProj_diagonal_box zero_le_one (fun j ↦ by fin_cases j <;> norm_num)]
    fin_cases i <;> norm_num [u, w]
  exact ⟨hpsd, hnotpd, hbox, fun i ↦ by fin_cases i <;> norm_num [w],
    finTwo_rankOne_box_isMinOn rfl rfl⟩

/-- Sharpness witness (non-uniqueness without Tikhonov tie-breaking): for rank-1 PSD
`A = diag(1, 0)` on `[-1, 1]^2` and `u = (2, 1)`, both `(1, 0)` and `(1, 1)` minimize
`x ↦ ‖u - x‖_A^2` on `C`, while `(1, 1)` equals `weightedSemidefProj C A u`. -/
theorem exists_nonunique_isMinOn_weightedNormSq_of_not_posDef :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, |x i| ≤ 1}
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    y₁ ∈ C ∧ y₂ ∈ C ∧ y₁ ≠ y₂ ∧
      IsMinOn (fun x ↦ weightedNormSq A (u - x)) C y₁ ∧
      IsMinOn (fun x ↦ weightedNormSq A (u - x)) C y₂ ∧
      weightedSemidefProj C A u = y₂ := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, |x i| ≤ 1}
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hne : y₁ ≠ y₂ := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [y₁, y₂] at h1
  have hproj : weightedSemidefProj C A u = y₂ := by
    ext i
    rw [weightedSemidefProj_diagonal_box zero_le_one (fun j ↦ by fin_cases j <;> norm_num)]
    fin_cases i <;> norm_num [u, y₂]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [y₁], fun i ↦ by fin_cases i <;> norm_num [y₂],
    hne, finTwo_rankOne_box_isMinOn rfl rfl, finTwo_rankOne_box_isMinOn rfl rfl, hproj⟩

/-- Sharpness witness (compactness necessity): on the unbounded closed convex hyperbola region
`H = {(x₀, x₁) ∈ ℝ² | 0 < x₀ ∧ 1 ≤ x₀ * x₁}` with `A = diag(1, 0)` and `u = 0`, no point of `H`
minimizes `x ↦ ‖u - x‖_A^2` over `H`. -/
theorem exists_not_exists_isMinOn_weightedNormSq_of_unbounded :
    let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 1 ≤ x 0 * x 1}
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    H.Nonempty ∧ IsClosed H ∧ Convex ℝ H ∧ A.PosSemidef ∧
      ∀ y ∈ H, ¬ IsMinOn (fun x ↦ weightedNormSq A (0 - x)) H y := by
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 1 ≤ x 0 * x 1}
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hH_closed : IsClosed H := by
    have hH_eq : H = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 1 ≤ x 0 * x 1} := by
      ext x
      refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne h0 fun hz ↦ ?_, h1⟩⟩
      rw [← hz, zero_mul] at h1; linarith
    rw [hH_eq]
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    exact (isClosed_le continuous_const hc0).inter
      (isClosed_le continuous_const (hc0.mul (PiLp.continuous_apply 2 _ 1)))
  have hH_conv : Convex ℝ H := fun x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab ↦ by
    have hpos : 0 < a * x 0 + b * y 0 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [zero_mul, zero_add, hb1, one_mul]; exact hy0
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx0) (mul_nonneg hb hy0.le)
    refine ⟨hpos, ?_⟩
    have hmul : (a * x 0 + b * y 0) * (a * (x 0)⁻¹ + b * (y 0)⁻¹) ≤
        (a * x 0 + b * y 0) * (a * x 1 + b * y 1) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left
          ((inv_le_iff_one_le_mul₀ hx0).mpr (mul_comm (x 1) (x 0) ▸ hx1)) ha)
        (mul_le_mul_of_nonneg_left
          ((inv_le_iff_one_le_mul₀ hy0).mpr (mul_comm (y 1) (y 0) ▸ hy1)) hb))
        hpos.le
    have hge1 : 1 ≤ (a * x 0 + b * y 0) * (a * (x 0)⁻¹ + b * (y 0)⁻¹) := by
      have hid : (a * x 0 + b * y 0) * (a * (x 0)⁻¹ + b * (y 0)⁻¹) - 1 =
          a * b * (x 0 - y 0) ^ 2 / (x 0 * y 0) := by
        calc (a * x 0 + b * y 0) * (a * (x 0)⁻¹ + b * (y 0)⁻¹) - 1
            = (a * x 0 + b * y 0) * (a * (x 0)⁻¹ + b * (y 0)⁻¹) - (a + b) ^ 2 := by
              rw [hab, one_pow]
          _ = a * b * (x 0 - y 0) ^ 2 / (x 0 * y 0) := by field_simp [hx0.ne', hy0.ne']; ring
      have hnn := div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)))
        (mul_pos hx0 hy0).le
      linarith
    exact hge1.trans hmul
  refine ⟨⟨WithLp.toLp 2 ![1, 1], by norm_num, by norm_num⟩, hH_closed, hH_conv,
    (diagonal_posSemidef_iff _).mpr fun i ↦ by fin_cases i <;> norm_num, fun y ⟨hy0, _⟩ hmin ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0 / 2, 2 / y 0]
  have hz_mem : z ∈ H := ⟨half_pos hy0, by
    change 1 ≤ (y 0 / 2) * (2 / y 0); field_simp [hy0.ne']; norm_num⟩
  have hle := hmin hz_mem
  simp only [zero_sub, weightedNormSq_neg, weightedNormSq_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, one_mul] at hle
  have hz0 : z 0 = y 0 / 2 := rfl
  change y 0 ^ 2 ≤ z 0 ^ 2 at hle
  rw [hz0] at hle
  nlinarith [sq_pos_of_pos hy0]

end Witnesses

end PaperLib.Optimization
