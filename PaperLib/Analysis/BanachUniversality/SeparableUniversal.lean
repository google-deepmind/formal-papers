/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Order.Monotone

/-!
# Banach–Mazur Universality Theorems for Separable Banach Spaces

Proves the two classical Banach–Mazur universality theorems for separable Banach spaces over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`) under standard Lean axioms:

1. **$\ell^1(\mathbb{N}, \mathbb{K})$ Quotient Universality**: Every separable Banach space $E$
   admits a contractive continuous $\mathbb{K}$-linear surjection
   $q : \ell^1(\mathbb{N}, \mathbb{K}) \to_L E$ with near-norm-preserving lifts
   ($\forall y \in E,\, \forall \varepsilon > 0,\, \exists x \in \ell^1,\, q x = y \land
   \|x\| < \|y\| + \varepsilon$), inducing a linear isometric equivalence
   $\ell^1(\mathbb{N}, \mathbb{K}) / \ker q \simeq_{\mathrm{li}} E$ onto a closed submodule
   $M = \ker q$.
2. **$C([0, 1], \mathbb{K})$ Isometric Embedding Universality**: Every separable normed space $E$
   embeds linearly and isometrically into $C([0, 1], \mathbb{K})$ by combining the evaluation
   isometry into $C(B_{E^*}, \mathbb{K})$ on the weak-* compact metrizable closed unit ball
   $B_{E^*}$, a continuous surjection from the Cantor set onto $B_{E^*}$ via the
   Hausdorff–Alexandroff theorem, and the affine-interpolation linear isometric extension
   `ContinuousMap.cantorExtend` across complementary intervals of the Cantor set in $[0, 1]$.
   When $E$ is complete, this yields a closed isometric embedding into $C([0, 1], \mathbb{K})$.

## Main declarations

- `lp.exists_surjective_continuousLinearMap_of_separableSpace`
- `lp.exists_closedSubmodule_quotientLinearIsometryEquiv_of_separableSpace`
- `lp.exists_closedSubmodule_quotientContinuousLinearEquiv_of_separableSpace`
- `lp.exists_closedRange_quotientMap_of_separableSpace`
- `ContinuousMap.cantorExtend`, `ContinuousMap.cantorExtend_def`,
  `ContinuousMap.cantorExtend_apply_of_mem`, `ContinuousMap.cantorExtend_apply_of_notMem`,
  `ContinuousMap.cantorExtend_zero`, `ContinuousMap.cantorExtend_one`,
  `ContinuousMap.cantorExtend_comp_inclusion`, `ContinuousMap.norm_cantorExtend`
- `ContinuousMap.exists_linearIsometry_cantorSet_of_separableSpace`
- `ContinuousMap.exists_linearIsometry_Icc_of_separableSpace`
- `ContinuousLinearMap.exists_isEmbedding_Icc_of_separableSpace`
- `ContinuousLinearMap.exists_isClosedEmbedding_Icc_of_separableSpace`
- `ContinuousMap.exists_closedSubmodule_linearIsometryEquiv_Icc_of_separableSpace`

## References

* Manuel González, Margot Salas-Brown, *Two classes of operators related to the perturbation
  classes problem*, arXiv:2302.04506 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped ENNReal

section L1Quotient

private lemma lpOne_summable_norm {𝕜 : Type*} [NormedField 𝕜]
    (a : lp (fun _ : ℕ ↦ 𝕜) 1) : Summable (fun n : ℕ ↦ ‖a n‖) := by
  have h := (lp.memℓp a).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simpa using h

private lemma lpOne_norm_eq_tsum {𝕜 : Type*} [NormedField 𝕜]
    (a : lp (fun _ : ℕ ↦ 𝕜) 1) : ‖a‖ = ∑' n : ℕ, ‖a n‖ := by
  have h := lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) a
  simpa using h

private noncomputable def unitBallDenseSeq (E : Type*) [NormedAddCommGroup E]
    [SeparableSpace E] : ℕ → E :=
  let _ : Nonempty (Metric.closedBall (0 : E) 1) := ⟨⟨0, by simp⟩⟩
  fun n ↦ (TopologicalSpace.denseSeq (Metric.closedBall (0 : E) 1) n : E)

private lemma unitBallDenseSeq_norm_le {E : Type*} [NormedAddCommGroup E]
    [SeparableSpace E] (n : ℕ) : ‖unitBallDenseSeq E n‖ ≤ 1 := by
  let _ : Nonempty (Metric.closedBall (0 : E) 1) := ⟨⟨0, by simp⟩⟩
  exact mem_closedBall_zero_iff.mp (TopologicalSpace.denseSeq (Metric.closedBall
    (0 : E) 1) n).property

private lemma exists_unitBallDenseSeq_norm_sub_lt {E : Type*} [NormedAddCommGroup E]
    [SeparableSpace E] {z : E} (hz : ‖z‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ‖z - unitBallDenseSeq E n‖ < r := by
  let _ : Nonempty (Metric.closedBall (0 : E) 1) := ⟨⟨0, by simp⟩⟩
  have hdense := TopologicalSpace.denseRange_denseSeq (Metric.closedBall (0 : E) 1)
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hdense ⟨z, mem_closedBall_zero_iff.mpr hz⟩ r hr
  have hdist :
      dist (⟨z, mem_closedBall_zero_iff.mpr hz⟩ : Metric.closedBall (0 : E) 1)
          (TopologicalSpace.denseSeq (Metric.closedBall (0 : E) 1) n) =
        ‖z - unitBallDenseSeq E n‖ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    rfl
  exact ⟨n, hdist ▸ hn⟩

private lemma summable_smul_unitBallDenseSeq {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [SeparableSpace E]
    (a : lp (fun _ : ℕ ↦ 𝕜) 1) : Summable (fun n : ℕ ↦ a n • unitBallDenseSeq E n) := by
  refine .of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (lpOne_summable_norm a)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (unitBallDenseSeq_norm_le n)

private noncomputable def unitBallSumCLM (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [SeparableSpace E] :
    lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' n : ℕ, a n • unitBallDenseSeq E n
      map_add' := fun a b ↦ by
        have hadd : (fun n : ℕ ↦ (a + b) n • unitBallDenseSeq E n) =
            fun n ↦ a n • unitBallDenseSeq E n + b n • unitBallDenseSeq E n := by
          ext n
          rw [FunLike.coe_add, Pi.add_apply, add_smul]
        rw [hadd, (summable_smul_unitBallDenseSeq a).tsum_add (summable_smul_unitBallDenseSeq b)]
      map_smul' := fun c a ↦ by
        have hsmul : (fun n : ℕ ↦ (c • a) n • unitBallDenseSeq E n) =
            fun n ↦ c • (a n • unitBallDenseSeq E n) := by
          ext n
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [hsmul, (summable_smul_unitBallDenseSeq a).tsum_const_smul c, RingHom.id_apply] }
    1
    fun a ↦ by
      rw [one_mul, lpOne_norm_eq_tsum a]
      have hnorm : Summable (fun n : ℕ ↦ ‖a n • unitBallDenseSeq E n‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
          rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _) (unitBallDenseSeq_norm_le n))
          (lpOne_summable_norm a)
      refine (norm_tsum_le_tsum_norm hnorm).trans ?_
      exact hnorm.tsum_le_tsum (fun n ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (unitBallDenseSeq_norm_le n))
        (lpOne_summable_norm a)

private lemma unitBallSumCLM_apply {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [SeparableSpace E]
    (a : lp (fun _ : ℕ ↦ 𝕜) 1) :
    unitBallSumCLM 𝕜 E a = ∑' n : ℕ, a n • unitBallDenseSeq E n := rfl

private noncomputable def approxStep (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E] (r : ℝ) (hr : 0 < r)
    (z : E) : ℕ × 𝕜 :=
  @dite (ℕ × 𝕜) (z = 0) (Classical.propDecidable _)
    (fun _ ↦ (0, 0))
    (fun hz ↦
      let w : E := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
      have hw : ‖w‖ ≤ 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      (Classical.choose (exists_unitBallDenseSeq_norm_sub_lt hw hr), (‖z‖ : 𝕜)))

private lemma approxStep_of_eq_zero {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [SeparableSpace E] {r : ℝ} (hr : 0 < r) {z : E} (hz : z = 0) :
    approxStep 𝕜 r hr z = (0, 0) :=
  dite_eq_left hz

private lemma approxStep_norm_snd {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [SeparableSpace E] {r : ℝ} (hr : 0 < r) (z : E) :
    ‖(approxStep 𝕜 r hr z).2‖ = ‖z‖ := by
  by_cases hz : z = 0
  · rw [approxStep_of_eq_zero hr hz, hz]
    simp
  · rw [approxStep, dite_eq_right hz]
    simp

private lemma approxStep_norm_sub_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [SeparableSpace E] {r : ℝ} (hr : 0 < r) (z : E) :
    ‖z - (approxStep 𝕜 r hr z).2 • unitBallDenseSeq E (approxStep 𝕜 r hr z).1‖ ≤ r * ‖z‖ := by
  by_cases hz : z = 0
  · rw [approxStep_of_eq_zero hr hz, hz]
    simp
  · rw [approxStep, dite_eq_right hz]
    set w : E := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
    have hw : ‖w‖ ≤ 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    set n := Classical.choose (exists_unitBallDenseSeq_norm_sub_lt hw hr)
    have hn : ‖w - unitBallDenseSeq E n‖ < r :=
      Classical.choose_spec (exists_unitBallDenseSeq_norm_sub_lt hw hr)
    have hzw : (‖z‖ : 𝕜) • w = z := by
      rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),
        RCLike.ofReal_one, one_smul]
    calc
      ‖z - (‖z‖ : 𝕜) • unitBallDenseSeq E n‖
        = ‖(‖z‖ : 𝕜) • (w - unitBallDenseSeq E n)‖ := by rw [smul_sub, hzw]
      _ = ‖z‖ * ‖w - unitBallDenseSeq E n‖ := by rw [norm_smul, RCLike.norm_ofReal, abs_norm]
      _ ≤ ‖z‖ * r := mul_le_mul_of_nonneg_left hn.le (norm_nonneg z)
      _ = r * ‖z‖ := mul_comm _ _

private noncomputable def approxRem (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E] (r : ℝ) (hr : 0 < r)
    (y : E) : ℕ → E
  | 0 => y
  | k + 1 =>
    let s := approxStep 𝕜 r hr (approxRem 𝕜 r hr y k)
    approxRem 𝕜 r hr y k - s.2 • unitBallDenseSeq E s.1

private lemma approxRem_norm_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [SeparableSpace E] {r : ℝ} (hr : 0 < r) (y : E) (k : ℕ) :
    ‖approxRem 𝕜 r hr y k‖ ≤ r ^ k * ‖y‖ := by
  induction k with
  | zero => simp [approxRem]
  | succ k ih =>
    rw [approxRem, pow_succ', mul_assoc]
    exact (approxStep_norm_sub_le hr _).trans (mul_le_mul_of_nonneg_left ih hr.le)

private lemma approxRem_sum_range {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [SeparableSpace E] (r : ℝ) (hr : 0 < r) (y : E) (N : ℕ) :
    ∑ k ∈ Finset.range N,
      (approxStep 𝕜 r hr (approxRem 𝕜 r hr y k)).2 •
        unitBallDenseSeq E (approxStep 𝕜 r hr (approxRem 𝕜 r hr y k)).1 =
      y - approxRem 𝕜 r hr y N := by
  have hterm : ∀ k,
      (approxStep 𝕜 r hr (approxRem 𝕜 r hr y k)).2 •
        unitBallDenseSeq E (approxStep 𝕜 r hr (approxRem 𝕜 r hr y k)).1 =
      approxRem 𝕜 r hr y k - approxRem 𝕜 r hr y (k + 1) := by
    intro k
    rw [approxRem, sub_sub_cancel]
  simp_rw [hterm]
  exact Finset.sum_range_sub' (approxRem 𝕜 r hr y) N

private lemma unitBallSumCLM_exists_lift_norm_lt {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [SeparableSpace E]
    (y : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : lp (fun _ : ℕ ↦ 𝕜) 1, unitBallSumCLM 𝕜 E x = y ∧ ‖x‖ < ‖y‖ + ε := by
  by_cases hy : y = 0
  · refine ⟨0, by simp [hy], ?_⟩
    simpa [hy] using hε
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    set r : ℝ := ε / (2 * (‖y‖ + ε))
    have hr_pos : 0 < r := by positivity
    have hr_lt_one : r < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hr_sum_lt : ‖y‖ / (1 - r) < ‖y‖ + ε := by
      have h1r : 0 < 1 - r := sub_pos.mpr hr_lt_one
      rw [div_lt_iff₀ h1r]
      have hprod : (‖y‖ + ε) * (1 - r) = (‖y‖ + ε) - ε / 2 := by
        dsimp [r]
        field_simp
      linarith
    let idx : ℕ → ℕ := fun k ↦ (approxStep 𝕜 r hr_pos (approxRem 𝕜 r hr_pos y k)).1
    let coeff : ℕ → 𝕜 := fun k ↦ (approxStep 𝕜 r hr_pos (approxRem 𝕜 r hr_pos y k)).2
    have hnorm_coeff : ∀ k, ‖coeff k‖ ≤ r ^ k * ‖y‖ := fun k ↦ by
      simpa [coeff, approxStep_norm_snd] using approxRem_norm_le hr_pos y k
    have hgeom : Summable (fun k : ℕ ↦ r ^ k * ‖y‖) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt_one).mul_right ‖y‖
    have hsum_norm_coeff : Summable (fun k : ℕ ↦ ‖coeff k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_coeff hgeom
    have hsum_coeff : Summable coeff := hsum_norm_coeff.of_norm
    have htsum_norm_coeff_lt : ∑' k : ℕ, ‖coeff k‖ < ‖y‖ + ε := by
      refine lt_of_le_of_lt (hsum_norm_coeff.tsum_le_tsum hnorm_coeff hgeom) ?_
      rw [tsum_mul_right, tsum_geometric_of_lt_one hr_pos.le hr_lt_one, inv_mul_eq_div]
      exact hr_sum_lt
    have hfib_norm := hsum_norm_coeff.hasSum.tsum_fiberwise idx
    let x_fun : ℕ → 𝕜 := fun n ↦ ∑' k : idx ⁻¹' {n}, coeff k
    have hx_norm_le : ∀ n : ℕ, ‖x_fun n‖ ≤ ∑' k : idx ⁻¹' {n}, ‖coeff k‖ := fun n ↦
      norm_tsum_le_tsum_norm (hsum_norm_coeff.comp_injective Subtype.coe_injective)
    have hx_summable : Summable (fun n : ℕ ↦ ‖x_fun n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hx_norm_le hfib_norm.summable
    have hx_mem : Memℓp x_fun 1 := memℓp_gen (by simpa using hx_summable)
    let x : lp (fun _ : ℕ ↦ 𝕜) 1 := ⟨x_fun, hx_mem⟩
    have hx_norm : ‖x‖ < ‖y‖ + ε := by
      rw [lpOne_norm_eq_tsum x]
      refine lt_of_le_of_lt ?_ htsum_norm_coeff_lt
      exact (hx_summable.tsum_le_tsum hx_norm_le hfib_norm.summable).trans_eq hfib_norm.tsum_eq
    have hsum_terms : HasSum (fun k : ℕ ↦ coeff k • unitBallDenseSeq E (idx k)) y := by
      have hsummable_norm : Summable (fun k : ℕ ↦ ‖coeff k • unitBallDenseSeq E (idx k)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_norm_coeff
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (unitBallDenseSeq_norm_le (idx k))
      rw [hasSum_iff_tendsto_nat_of_summable_norm hsummable_norm]
      dsimp only [idx, coeff]
      simp_rw [approxRem_sum_range]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hrem_zero : Tendsto (fun N : ℕ ↦ r ^ N * ‖y‖) atTop (𝓝 0) := by
        rw [← zero_mul ‖y‖]
        exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
          (by rw [abs_of_pos hr_pos]; exact hr_lt_one)).mul_const ‖y‖
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem_zero
        (fun _ ↦ norm_nonneg _) fun N ↦ ?_
      simpa [sub_sub_cancel_left, norm_neg] using approxRem_norm_le hr_pos y N
    have hfib_terms := hsum_terms.tsum_fiberwise idx
    have hfib_eq : (fun n : ℕ ↦ ∑' k : idx ⁻¹' {n}, coeff k • unitBallDenseSeq E (idx k)) =
        fun n : ℕ ↦ x n • unitBallDenseSeq E n := by
      ext n
      have hcongr : (fun k : idx ⁻¹' {n} ↦ coeff k • unitBallDenseSeq E (idx k)) =
          fun k : idx ⁻¹' {n} ↦ coeff k • unitBallDenseSeq E n := by
        ext k
        rw [show idx k = n from k.property]
      have hc_sub : Summable (fun k : idx ⁻¹' {n} ↦ coeff k) :=
        hsum_coeff.comp_injective Subtype.coe_injective
      rw [hcongr, hc_sub.tsum_smul_const]
      rfl
    rw [hfib_eq] at hfib_terms
    exact ⟨x, by rw [unitBallSumCLM_apply, hfib_terms.tsum_eq], hx_norm⟩

namespace lp

/-- **Banach–Mazur $\ell^1(\mathbb{N}, \mathbb{K})$ Quotient Theorem (operator form)**:
every separable Banach space `E` over `𝕜` (`[RCLike 𝕜]`) is the image of a contractive continuous
`𝕜`-linear surjection `q : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E` admitting near-norm-preserving lifts. -/
theorem exists_surjective_continuousLinearMap_of_separableSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [SeparableSpace E] :
    ∃ q : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E,
      ‖q‖ ≤ 1 ∧ Function.Surjective q ∧
      ∀ y : E, ∀ ε : ℝ, 0 < ε →
        ∃ x : lp (fun _ : ℕ ↦ 𝕜) 1, q x = y ∧ ‖x‖ < ‖y‖ + ε := by
  refine ⟨unitBallSumCLM 𝕜 E, LinearMap.mkContinuous_norm_le _ zero_le_one _, fun y ↦ ?_,
    fun y ε hε ↦ unitBallSumCLM_exists_lift_norm_lt (𝕜 := 𝕜) y hε⟩
  obtain ⟨x, hx, _⟩ := unitBallSumCLM_exists_lift_norm_lt (𝕜 := 𝕜) y zero_lt_one
  exact ⟨x, hx⟩

/-- **Banach–Mazur $\ell^1(\mathbb{N}, \mathbb{K})$ Quotient Theorem (isometric quotient form)**:
every separable Banach space `E` over `𝕜` (`[RCLike 𝕜]`) is linearly isometrically equivalent to
the quotient of `lp (fun _ : ℕ ↦ 𝕜) 1` by a closed `𝕜`-submodule `M`. -/
theorem exists_closedSubmodule_quotientLinearIsometryEquiv_of_separableSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [SeparableSpace E] :
    ∃ M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1),
      IsClosed (M : Set (lp (fun _ : ℕ ↦ 𝕜) 1)) ∧
      Nonempty ((lp (fun _ : ℕ ↦ 𝕜) 1 ⧸ M) ≃ₗᵢ[𝕜] E) := by
  obtain ⟨q, hq_norm, hq_surj, hq_lift⟩ :=
    exists_surjective_continuousLinearMap_of_separableSpace (𝕜 := 𝕜) (E := E)
  let M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := q.ker
  have hM_closed : IsClosed (M : Set (lp (fun _ : ℕ ↦ 𝕜) 1)) := q.isClosed_ker
  let qbar : lp (fun _ : ℕ ↦ 𝕜) 1 ⧸ M →L[𝕜] E := M.liftQL q le_rfl
  have hqbar_inj : Function.Injective qbar := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x⟩ hx
    change q x = 0 at hx
    exact (Submodule.Quotient.mk_eq_zero M).mpr hx
  have hqbar_surj : Function.Surjective qbar := by
    intro y
    obtain ⟨x, rfl⟩ := hq_surj y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hqbar_norm : ∀ z : lp (fun _ : ℕ ↦ 𝕜) 1 ⧸ M, ‖qbar z‖ = ‖z‖ := by
    intro z
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨x, rfl, hx⟩ := Submodule.Quotient.norm_mk_lt z hε
      change ‖q x‖ ≤ ‖Submodule.Quotient.mk x‖ + ε
      calc
        ‖q x‖ ≤ ‖q‖ * ‖x‖ := q.le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hq_norm (norm_nonneg x)
        _ = ‖x‖ := one_mul _
        _ ≤ ‖Submodule.Quotient.mk x‖ + ε := hx.le
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨x, hqx, hx⟩ := hq_lift (qbar z) ε hε
      have hmk : Submodule.Quotient.mk x = z := hqbar_inj hqx
      rw [← hmk] at hx ⊢
      exact (Submodule.Quotient.norm_mk_le M x).trans hx.le
  exact ⟨M, hM_closed, ⟨LinearIsometryEquiv.ofSurjective ⟨qbar.toLinearMap, hqbar_norm⟩ hqbar_surj⟩⟩

/-- **Banach–Mazur $\ell^1(\mathbb{N}, \mathbb{K})$ Quotient Theorem (topological isomorphism
form)**: every separable Banach space `E` over `𝕜` (`[RCLike 𝕜]`) is continuously linearly
equivalent to the quotient of `lp (fun _ : ℕ ↦ 𝕜) 1` by a closed `𝕜`-submodule `M`. -/
theorem exists_closedSubmodule_quotientContinuousLinearEquiv_of_separableSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [SeparableSpace E] :
    ∃ M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1),
      IsClosed (M : Set (lp (fun _ : ℕ ↦ 𝕜) 1)) ∧
      Nonempty ((lp (fun _ : ℕ ↦ 𝕜) 1 ⧸ M) ≃L[𝕜] E) := by
  obtain ⟨M, hM, ⟨e⟩⟩ :=
    exists_closedSubmodule_quotientLinearIsometryEquiv_of_separableSpace (𝕜 := 𝕜) (E := E)
  exact ⟨M, hM, ⟨e.toContinuousLinearEquiv⟩⟩

/-- Every separable Banach space `E` over `𝕜` (`[RCLike 𝕜]`) is the image of a contractive
quotient map `q : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E` with closed range and trivial (hence
finite-dimensional) cokernel. -/
theorem exists_closedRange_quotientMap_of_separableSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [SeparableSpace E] :
    ∃ q : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E,
      ‖q‖ ≤ 1 ∧ Function.Surjective q ∧ IsClosed (q.range : Set E) ∧
      FiniteDimensional 𝕜 (E ⧸ q.range) ∧ IsQuotientMap q := by
  obtain ⟨q, hq_norm, hq_surj, _⟩ :=
    exists_surjective_continuousLinearMap_of_separableSpace (𝕜 := 𝕜) (E := E)
  have hrange_top : q.range = ⊤ := LinearMap.range_eq_top.mpr hq_surj
  have hclosed : IsClosed (q.range : Set E) := by
    rw [hrange_top]
    exact isClosed_univ
  have hsub : Subsingleton (E ⧸ q.range) := by
    rw [hrange_top]
    infer_instance
  have hfin : FiniteDimensional 𝕜 (E ⧸ q.range) :=
    ⟨⟨∅, by ext x; simp [hsub.elim x 0]⟩⟩
  have hquot : IsQuotientMap q := q.isQuotientMap hq_surj
  exact ⟨q, hq_norm, hq_surj, hclosed, hfin, hquot⟩

end lp

end L1Quotient

section CantorExtension

local instance instCompactSpaceCantorSet : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

private lemma one_mem_preCantorSet (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero =>
    simp only [preCantorSet_zero, Set.mem_Icc]
    norm_num
  | succ n ih =>
    exact Or.inr ⟨1, ih, by norm_num⟩

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet :=
  Set.mem_iInter.mpr one_mem_preCantorSet

private noncomputable def cantorLeft (t : ℝ) : ℝ := sSup {s ∈ cantorSet | s ≤ t}

private noncomputable def cantorRight (t : ℝ) : ℝ := sInf {s ∈ cantorSet | t ≤ s}

private lemma cantorLeft_mem_cantorSet {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cantorLeft t ∈ cantorSet :=
  ((isClosed_cantorSet.inter isClosed_Iic).csSup_mem
    ⟨0, zero_mem_cantorSet, ht.1⟩ ⟨t, fun _ hs ↦ hs.2⟩).1

private lemma cantorRight_mem_cantorSet {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cantorRight t ∈ cantorSet :=
  ((isClosed_cantorSet.inter isClosed_Ici).csInf_mem
    ⟨1, one_mem_cantorSet, ht.2⟩ ⟨t, fun _ hs ↦ hs.2⟩).1

private lemma cantorLeft_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : cantorLeft t ≤ t :=
  csSup_le ⟨0, zero_mem_cantorSet, ht.1⟩ fun _ hs ↦ hs.2

private lemma le_cantorRight {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t ≤ cantorRight t :=
  le_csInf ⟨1, one_mem_cantorSet, ht.2⟩ fun _ hs ↦ hs.2

private lemma cantorLeft_lt_of_notMem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (htc : t ∉ cantorSet) : cantorLeft t < t :=
  lt_of_le_of_ne (cantorLeft_le ht) fun h ↦ htc (h ▸ cantorLeft_mem_cantorSet ht)

private lemma lt_cantorRight_of_notMem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (htc : t ∉ cantorSet) : t < cantorRight t :=
  lt_of_le_of_ne (le_cantorRight ht) fun h ↦ htc (h.symm ▸ cantorRight_mem_cantorSet ht)

private lemma Ioo_cantorLeft_cantorRight_subset_compl (t : ℝ) :
    Set.Ioo (cantorLeft t) (cantorRight t) ⊆ cantorSetᶜ := by
  intro u hu huc
  by_cases hut : u ≤ t
  · exact hu.1.not_ge (le_csSup ⟨t, fun _ hs ↦ hs.2⟩ ⟨huc, hut⟩)
  · exact hu.2.not_ge (csInf_le ⟨t, fun _ hs ↦ hs.2⟩ ⟨huc, le_of_not_ge hut⟩)

private lemma cantorLeft_eq_of_mem_Ioo {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (cantorLeft t) (cantorRight t)) : cantorLeft u = cantorLeft t := by
  have hset : {s ∈ cantorSet | s ≤ u} = {s ∈ cantorSet | s ≤ t} := by
    ext s
    refine ⟨fun ⟨hsc, hsu⟩ ↦ ⟨hsc, ?_⟩, fun ⟨hsc, hst⟩ ↦ ⟨hsc, ?_⟩⟩
    · by_contra! hts
      exact Ioo_cantorLeft_cantorRight_subset_compl t
        ⟨(cantorLeft_le ht).trans_lt hts, hsu.trans_lt hu.2⟩ hsc
    · exact (le_csSup (s := {s ∈ cantorSet | s ≤ t}) ⟨t, fun _ hs ↦ hs.2⟩ ⟨hsc, hst⟩).trans
        hu.1.le
  rw [cantorLeft, cantorLeft, hset]

private lemma cantorRight_eq_of_mem_Ioo {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (cantorLeft t) (cantorRight t)) : cantorRight u = cantorRight t := by
  have hset : {s ∈ cantorSet | u ≤ s} = {s ∈ cantorSet | t ≤ s} := by
    ext s
    refine ⟨fun ⟨hsc, hus⟩ ↦ ⟨hsc, ?_⟩, fun ⟨hsc, hts⟩ ↦ ⟨hsc, ?_⟩⟩
    · by_contra! hst
      exact Ioo_cantorLeft_cantorRight_subset_compl t
        ⟨hu.1.trans_le hus, hst.trans_le (le_cantorRight ht)⟩ hsc
    · exact hu.2.le.trans (csInf_le ⟨t, fun _ hs ↦ hs.2⟩ ⟨hsc, hts⟩)
  rw [cantorRight, cantorRight, hset]

private noncomputable def cantorExtendFun {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜))
    (t : Set.Icc (0 : ℝ) 1) : 𝕜 :=
  @dite 𝕜 ((t : ℝ) ∈ cantorSet) (Classical.propDecidable _)
    (fun htc ↦ f ⟨t, htc⟩)
    (fun _ ↦
      let a := cantorLeft t
      let b := cantorRight t
      (((b - t) / (b - a) : ℝ) : 𝕜) • f ⟨a, cantorLeft_mem_cantorSet t.property⟩ +
        (((t - a) / (b - a) : ℝ) : 𝕜) • f ⟨b, cantorRight_mem_cantorSet t.property⟩)

private lemma cantorExtendFun_of_mem {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜))
    {t : Set.Icc (0 : ℝ) 1} (htc : (t : ℝ) ∈ cantorSet) :
    cantorExtendFun f t = f ⟨t, htc⟩ :=
  dite_eq_left htc

private lemma cantorExtendFun_of_notMem {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜))
    {t : Set.Icc (0 : ℝ) 1} (htc : (t : ℝ) ∉ cantorSet) :
    cantorExtendFun f t =
      (((cantorRight t - t) / (cantorRight t - cantorLeft t) : ℝ) : 𝕜) •
          f ⟨cantorLeft t, cantorLeft_mem_cantorSet t.property⟩ +
        (((t - cantorLeft t) / (cantorRight t - cantorLeft t) : ℝ) : 𝕜) •
          f ⟨cantorRight t, cantorRight_mem_cantorSet t.property⟩ :=
  dite_eq_right htc

private lemma cantorExtendFun_add {𝕜 : Type*} [RCLike 𝕜] (f g : C(cantorSet, 𝕜))
    (t : Set.Icc (0 : ℝ) 1) :
    cantorExtendFun (f + g) t = cantorExtendFun f t + cantorExtendFun g t := by
  by_cases htc : (t : ℝ) ∈ cantorSet
  · rw [cantorExtendFun_of_mem _ htc, cantorExtendFun_of_mem _ htc,
      cantorExtendFun_of_mem _ htc, add_apply]
  · rw [cantorExtendFun_of_notMem _ htc, cantorExtendFun_of_notMem _ htc,
      cantorExtendFun_of_notMem _ htc]
    simp only [add_apply, smul_add]
    abel

private lemma cantorExtendFun_smul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (f : C(cantorSet, 𝕜))
    (t : Set.Icc (0 : ℝ) 1) :
    cantorExtendFun (c • f) t = c • cantorExtendFun f t := by
  by_cases htc : (t : ℝ) ∈ cantorSet
  · rw [cantorExtendFun_of_mem _ htc, cantorExtendFun_of_mem _ htc, smul_apply]
  · rw [cantorExtendFun_of_notMem _ htc, cantorExtendFun_of_notMem _ htc]
    simp only [smul_apply, smul_comm _ c, ← smul_add]

private lemma cantorExtendFun_norm_le {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜))
    (t : Set.Icc (0 : ℝ) 1) : ‖cantorExtendFun f t‖ ≤ ‖f‖ := by
  by_cases htc : (t : ℝ) ∈ cantorSet
  · rw [cantorExtendFun_of_mem _ htc]
    exact f.norm_coe_le_norm _
  · rw [cantorExtendFun_of_notMem _ htc]
    set a := cantorLeft t
    set b := cantorRight t
    have hat : a < t := cantorLeft_lt_of_notMem t.property htc
    have htb : (t : ℝ) < b := lt_cantorRight_of_notMem t.property htc
    have hba : 0 < b - a := sub_pos.mpr (hat.trans htb)
    set wa : ℝ := (b - t) / (b - a)
    set wb : ℝ := (t - a) / (b - a)
    have hwa_nonneg : 0 ≤ wa := div_nonneg (sub_nonneg.mpr htb.le) hba.le
    have hwb_nonneg : 0 ≤ wb := div_nonneg (sub_nonneg.mpr hat.le) hba.le
    have hw_sum : wa + wb = 1 := by
      dsimp [wa, wb]
      rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
    calc
      ‖(wa : 𝕜) • f ⟨a, cantorLeft_mem_cantorSet t.property⟩ +
          (wb : 𝕜) • f ⟨b, cantorRight_mem_cantorSet t.property⟩‖
        ≤ ‖(wa : 𝕜) • f ⟨a, cantorLeft_mem_cantorSet t.property⟩‖ +
            ‖(wb : 𝕜) • f ⟨b, cantorRight_mem_cantorSet t.property⟩‖ := norm_add_le _ _
      _ = wa * ‖f ⟨a, cantorLeft_mem_cantorSet t.property⟩‖ +
            wb * ‖f ⟨b, cantorRight_mem_cantorSet t.property⟩‖ := by
          simp only [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hwa_nonneg,
            abs_of_nonneg hwb_nonneg]
      _ ≤ wa * ‖f‖ + wb * ‖f‖ := by
          gcongr <;> exact f.norm_coe_le_norm _
      _ = (wa + wb) * ‖f‖ := (add_mul _ _ _).symm
      _ = ‖f‖ := by rw [hw_sum, one_mul]

private lemma continuousAt_cantorExtendFun_of_notMem {𝕜 : Type*} [RCLike 𝕜]
    (f : C(cantorSet, 𝕜)) {t : Set.Icc (0 : ℝ) 1} (htc : (t : ℝ) ∉ cantorSet) :
    ContinuousAt (cantorExtendFun f) t := by
  set a := cantorLeft t
  set b := cantorRight t
  have ha : a ∈ cantorSet := cantorLeft_mem_cantorSet t.property
  have hb : b ∈ cantorSet := cantorRight_mem_cantorSet t.property
  have hat : a < t := cantorLeft_lt_of_notMem t.property htc
  have htb : (t : ℝ) < b := lt_cantorRight_of_notMem t.property htc
  let U : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Ioo a b
  have hU_open : IsOpen U := isOpen_Ioo.preimage continuous_subtypeVal
  have htU : t ∈ U := ⟨hat, htb⟩
  let g : Set.Icc (0 : ℝ) 1 → 𝕜 := fun u ↦
    (((b - (u : ℝ)) / (b - a) : ℝ) : 𝕜) • f ⟨a, ha⟩ +
      ((((u : ℝ) - a) / (b - a) : ℝ) : 𝕜) • f ⟨b, hb⟩
  have hg_cont : Continuous g := by fun_prop
  have hev : cantorExtendFun f =ᶠ[𝓝 t] g := by
    refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds htU) fun u huU ↦ ?_
    have huc : (u : ℝ) ∉ cantorSet := Ioo_cantorLeft_cantorRight_subset_compl t huU
    have hau : cantorLeft u = a := cantorLeft_eq_of_mem_Ioo t.property huU
    have hbu : cantorRight u = b := cantorRight_eq_of_mem_Ioo t.property huU
    rw [cantorExtendFun_of_notMem f huc]
    have hsub_a : (⟨cantorLeft u, cantorLeft_mem_cantorSet u.property⟩ : cantorSet) = ⟨a, ha⟩ :=
      Subtype.ext hau
    have hsub_b : (⟨cantorRight u, cantorRight_mem_cantorSet u.property⟩ : cantorSet) = ⟨b, hb⟩ :=
      Subtype.ext hbu
    rw [hsub_a, hsub_b]
    simp only [hau, hbu, g]
  exact hg_cont.continuousAt.congr hev.symm

private lemma continuousAt_cantorExtendFun_of_mem {𝕜 : Type*} [RCLike 𝕜]
    (f : C(cantorSet, 𝕜)) {t : Set.Icc (0 : ℝ) 1} (htc : (t : ℝ) ∈ cantorSet) :
    ContinuousAt (cantorExtendFun f) t := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let t₀ : cantorSet := ⟨t, htc⟩
  have ht_val : cantorExtendFun f t = f t₀ := cantorExtendFun_of_mem f htc
  set M : ℝ := ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  have hbound : ∀ s : cantorSet, ‖f s - f t₀‖ ≤ 2 * M := fun s ↦ calc
    ‖f s - f t₀‖ ≤ ‖f s‖ + ‖f t₀‖ := norm_sub_le _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm s) (f.norm_coe_le_norm t₀)
    _ ≤ 2 * M := by dsimp [M]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  simp_rw [Subtype.dist_eq, Real.dist_eq, dist_eq_norm] at hδ
  set δ' : ℝ := min (δ / 2) ((δ / 2) * (ε / 2) / (2 * M))
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (by positivity)
  refine ⟨δ', hδ'_pos, fun {u} hu_dist ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hu_dist
  rw [dist_eq_norm, ht_val]
  by_cases huc : (u : ℝ) ∈ cantorSet
  · rw [cantorExtendFun_of_mem f huc]
    have hdist_sub : |(u : ℝ) - (t : ℝ)| < δ :=
      hu_dist.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
    exact (hδ hdist_sub).trans (half_lt_self hε)
  · rw [cantorExtendFun_of_notMem f huc]
    set a := cantorLeft u
    set b := cantorRight u
    have ha : a ∈ cantorSet := cantorLeft_mem_cantorSet u.property
    have hb : b ∈ cantorSet := cantorRight_mem_cantorSet u.property
    have hau : a < u := cantorLeft_lt_of_notMem u.property huc
    have hub : (u : ℝ) < b := lt_cantorRight_of_notMem u.property huc
    have hba_pos : 0 < b - a := sub_pos.mpr (hau.trans hub)
    set wa : ℝ := (b - u) / (b - a)
    set wb : ℝ := (u - a) / (b - a)
    have hwa_pos : 0 < wa := div_pos (sub_pos.mpr hub) hba_pos
    have hwb_pos : 0 < wb := div_pos (sub_pos.mpr hau) hba_pos
    have hw_sum : wa + wb = 1 := by
      dsimp [wa, wb]
      rw [← add_div, sub_add_sub_cancel, div_self hba_pos.ne']
    have hwa_lt_one : wa < 1 := by linarith
    have hwb_lt_one : wb < 1 := by linarith
    have hdecomp : (wa : 𝕜) • f ⟨a, ha⟩ + (wb : 𝕜) • f ⟨b, hb⟩ - f t₀ =
        (wa : 𝕜) • (f ⟨a, ha⟩ - f t₀) + (wb : 𝕜) • (f ⟨b, hb⟩ - f t₀) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, ← RCLike.ofReal_add, hw_sum,
        RCLike.ofReal_one, one_smul]
    have htri : ‖(wa : 𝕜) • f ⟨a, ha⟩ + (wb : 𝕜) • f ⟨b, hb⟩ - f t₀‖ ≤
        wa * ‖f ⟨a, ha⟩ - f t₀‖ + wb * ‖f ⟨b, hb⟩ - f t₀‖ := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, RCLike.norm_ofReal, abs_of_pos hwa_pos, abs_of_pos hwb_pos, le_rfl]
    have ht_not_mem_Ioo : (t : ℝ) ∉ Set.Ioo a b :=
      fun htIoo ↦ Ioo_cantorLeft_cantorRight_subset_compl u htIoo htc
    have htrich : b ≤ (t : ℝ) ∨ (t : ℝ) ≤ a := by
      by_contra! hnot
      exact ht_not_mem_Ioo ⟨hnot.2, hnot.1⟩
    obtain ⟨hu_gt, hu_lt⟩ := abs_lt.mp hu_dist
    rcases htrich with hbt | hta
    · have hdist_b : |(b : ℝ) - (t : ℝ)| < δ := by
        have habs_b := abs_of_nonpos (sub_nonpos.mpr hbt)
        linarith [min_le_left (δ / 2) ((δ / 2) * (ε / 2) / (2 * M))]
      have hterm_b : wb * ‖f ⟨b, hb⟩ - f t₀‖ < ε / 2 :=
        (mul_le_of_le_one_left (norm_nonneg _) hwb_lt_one.le).trans_lt (hδ hdist_b)
      have hterm_a : wa * ‖f ⟨a, ha⟩ - f t₀‖ ≤ ε / 2 := by
        by_cases hda : |(a : ℝ) - (t : ℝ)| < δ
        · exact (mul_le_of_le_one_left (norm_nonneg _) hwa_lt_one.le).trans (hδ hda).le
        · have habs_a := abs_of_nonpos (sub_nonpos.mpr (hau.le.trans (hub.le.trans hbt)))
          have hda_ge : δ ≤ (t : ℝ) - a := by linarith
          have htu_lt : (t : ℝ) - (u : ℝ) < δ / 2 := by
            linarith [min_le_left (δ / 2) ((δ / 2) * (ε / 2) / (2 * M))]
          have hba_gt : δ / 2 < b - a := by linarith
          have hbu_lt : b - (u : ℝ) < (δ / 2) * (ε / 2) / (2 * M) := by
            linarith [min_le_right (δ / 2) ((δ / 2) * (ε / 2) / (2 * M))]
          have hwa_lt : wa < (ε / 2) / (2 * M) := by
            dsimp [wa]
            rw [div_lt_iff₀ hba_pos]
            calc
              b - (u : ℝ) < (δ / 2) * (ε / 2) / (2 * M) := hbu_lt
              _ = ((ε / 2) / (2 * M)) * (δ / 2) := by ring
              _ ≤ ((ε / 2) / (2 * M)) * (b - a) :=
                mul_le_mul_of_nonneg_left hba_gt.le (by positivity)
          calc
            wa * ‖f ⟨a, ha⟩ - f t₀‖
              ≤ ((ε / 2) / (2 * M)) * (2 * M) :=
                mul_le_mul hwa_lt.le (hbound ⟨a, ha⟩) (norm_nonneg _) (by positivity)
            _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
      linarith
    · have hdist_a : |(a : ℝ) - (t : ℝ)| < δ := by
        have habs_a := abs_of_nonneg (sub_nonneg.mpr hta)
        linarith [min_le_left (δ / 2) ((δ / 2) * (ε / 2) / (2 * M))]
      have hterm_a : wa * ‖f ⟨a, ha⟩ - f t₀‖ < ε / 2 :=
        (mul_le_of_le_one_left (norm_nonneg _) hwa_lt_one.le).trans_lt (hδ hdist_a)
      have hterm_b : wb * ‖f ⟨b, hb⟩ - f t₀‖ ≤ ε / 2 := by
        by_cases hdb : |(b : ℝ) - (t : ℝ)| < δ
        · exact (mul_le_of_le_one_left (norm_nonneg _) hwb_lt_one.le).trans (hδ hdb).le
        · have habs_b : |(b : ℝ) - (t : ℝ)| = b - (t : ℝ) :=
            abs_of_nonneg (sub_nonneg.mpr (hta.trans (hau.le.trans hub.le)))
          have hdb_ge : δ ≤ b - (t : ℝ) := by linarith
          have hut_lt : (u : ℝ) - (t : ℝ) < δ / 2 := by
            linarith [min_le_left (δ / 2) ((δ / 2) * (ε / 2) / (2 * M))]
          have hba_gt : δ / 2 < b - a := by linarith
          have hua_lt : (u : ℝ) - a < (δ / 2) * (ε / 2) / (2 * M) := by
            linarith [min_le_right (δ / 2) ((δ / 2) * (ε / 2) / (2 * M))]
          have hwb_lt : wb < (ε / 2) / (2 * M) := by
            dsimp [wb]
            rw [div_lt_iff₀ hba_pos]
            calc
              (u : ℝ) - a < (δ / 2) * (ε / 2) / (2 * M) := hua_lt
              _ = ((ε / 2) / (2 * M)) * (δ / 2) := by ring
              _ ≤ ((ε / 2) / (2 * M)) * (b - a) :=
                mul_le_mul_of_nonneg_left hba_gt.le (by positivity)
          calc
            wb * ‖f ⟨b, hb⟩ - f t₀‖
              ≤ ((ε / 2) / (2 * M)) * (2 * M) :=
                mul_le_mul hwb_lt.le (hbound ⟨b, hb⟩) (norm_nonneg _) (by positivity)
            _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
      linarith

private lemma continuous_cantorExtendFun {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜)) :
    Continuous (cantorExtendFun f) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases htc : (t : ℝ) ∈ cantorSet
  · exact continuousAt_cantorExtendFun_of_mem f htc
  · exact continuousAt_cantorExtendFun_of_notMem f htc

namespace ContinuousMap

/-- Affine-interpolation linear isometric extension of continuous scalar-valued functions on the
ternary Cantor set `cantorSet` to the closed unit interval `Set.Icc (0 : ℝ) 1`. -/
noncomputable def cantorExtend {𝕜 : Type*} [RCLike 𝕜] :
    C(cantorSet, 𝕜) →ₗᵢ[𝕜] C(Set.Icc (0 : ℝ) 1, 𝕜) where
  toFun f := ⟨cantorExtendFun f, continuous_cantorExtendFun f⟩
  map_add' f g := by
    ext t
    exact cantorExtendFun_add f g t
  map_smul' c f := by
    ext t
    exact cantorExtendFun_smul c f t
  norm_map' f := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr (cantorExtendFun_norm_le f)
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s ↦ ?_
      have hs_eq : f s =
          (⟨cantorExtendFun f, continuous_cantorExtendFun f⟩ : C(Set.Icc (0 : ℝ) 1, 𝕜))
            ⟨s, cantorSet_subset_unitInterval s.property⟩ := by
        change f s = cantorExtendFun f ⟨s, cantorSet_subset_unitInterval s.property⟩
        exact (@cantorExtendFun_of_mem 𝕜 _ f ⟨s,
          cantorSet_subset_unitInterval s.property⟩ s.property).symm
      rw [hs_eq]
      exact ContinuousMap.norm_coe_le_norm
        (⟨cantorExtendFun f, continuous_cantorExtendFun f⟩ : C(Set.Icc (0 : ℝ) 1, 𝕜))
        ⟨s, cantorSet_subset_unitInterval s.property⟩

/-- Pointwise characterization of the affine-interpolation extension `ContinuousMap.cantorExtend`
on `Set.Icc (0 : ℝ) 1`. -/
theorem cantorExtend_def {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜))
    (t : Set.Icc (0 : ℝ) 1) :
    cantorExtend f t =
      @dite 𝕜 ((t : ℝ) ∈ cantorSet) (Classical.propDecidable _)
        (fun htc ↦ f ⟨t, htc⟩)
        (fun _ ↦
          let a := sSup {s ∈ cantorSet | s ≤ t}
          let b := sInf {s ∈ cantorSet | t ≤ s}
          have ha : a ∈ cantorSet :=
            ((isClosed_cantorSet.inter isClosed_Iic).csSup_mem
              ⟨0, zero_mem_cantorSet, t.property.1⟩ ⟨t, fun _ hs ↦ hs.2⟩).1
          have hb : b ∈ cantorSet :=
            ((isClosed_cantorSet.inter isClosed_Ici).csInf_mem
              ⟨1, Set.mem_iInter.mpr fun n ↦
                Nat.rec (by simp [preCantorSet_zero]) (fun _ ih ↦ Or.inr ⟨1, ih, by norm_num⟩) n,
                t.property.2⟩ ⟨t, fun _ hs ↦ hs.2⟩).1
          (((b - t) / (b - a) : ℝ) : 𝕜) • f ⟨a, ha⟩ +
            (((t - a) / (b - a) : ℝ) : 𝕜) • f ⟨b, hb⟩) := by
  by_cases htc : (t : ℝ) ∈ cantorSet
  · change cantorExtendFun f t = _
    rw [cantorExtendFun_of_mem f htc, dite_eq_left htc]
  · change cantorExtendFun f t = _
    rw [cantorExtendFun_of_notMem f htc, dite_eq_right htc]
    rfl

/-- Evaluation of `ContinuousMap.cantorExtend` at points of `cantorSet`. -/
@[simp, grind =]
theorem cantorExtend_apply_of_mem {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜))
    {t : ℝ} (ht : t ∈ cantorSet) :
    cantorExtend f ⟨t, cantorSet_subset_unitInterval ht⟩ = f ⟨t, ht⟩ :=
  @cantorExtendFun_of_mem 𝕜 _ f ⟨t, cantorSet_subset_unitInterval ht⟩ ht

/-- Evaluation of `ContinuousMap.cantorExtend` on complementary intervals of `cantorSet` in
`Set.Icc (0 : ℝ) 1`. -/
theorem cantorExtend_apply_of_notMem {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (htc : t ∉ cantorSet) :
    cantorExtend f ⟨t, ht⟩ =
      let a := sSup {s ∈ cantorSet | s ≤ t}
      let b := sInf {s ∈ cantorSet | t ≤ s}
      have ha : a ∈ cantorSet :=
        ((isClosed_cantorSet.inter isClosed_Iic).csSup_mem
          ⟨0, zero_mem_cantorSet, ht.1⟩ ⟨t, fun _ hs ↦ hs.2⟩).1
      have hb : b ∈ cantorSet :=
        ((isClosed_cantorSet.inter isClosed_Ici).csInf_mem
          ⟨1, Set.mem_iInter.mpr fun n ↦
            Nat.rec (by simp [preCantorSet_zero]) (fun _ ih ↦ Or.inr ⟨1, ih, by norm_num⟩) n,
            ht.2⟩ ⟨t, fun _ hs ↦ hs.2⟩).1
      (((b - t) / (b - a) : ℝ) : 𝕜) • f ⟨a, ha⟩ +
        (((t - a) / (b - a) : ℝ) : 𝕜) • f ⟨b, hb⟩ :=
  @cantorExtendFun_of_notMem 𝕜 _ f ⟨t, ht⟩ htc

/-- Evaluation of `ContinuousMap.cantorExtend` at `0`. -/
@[simp, grind =]
theorem cantorExtend_zero {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜)) :
    cantorExtend f 0 = f ⟨0, zero_mem_cantorSet⟩ :=
  cantorExtend_apply_of_mem f zero_mem_cantorSet

/-- Evaluation of `ContinuousMap.cantorExtend` at `1`. -/
@[simp, grind =]
theorem cantorExtend_one {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜)) :
    cantorExtend f 1 =
      f ⟨1, Set.mem_iInter.mpr fun n ↦
        Nat.rec (by simp [preCantorSet_zero]) (fun _ ih ↦ Or.inr ⟨1, ih, by norm_num⟩) n⟩ :=
  cantorExtend_apply_of_mem f one_mem_cantorSet

/-- Restricting `ContinuousMap.cantorExtend f` back to `cantorSet` recovers `f`. -/
@[simp, grind =]
theorem cantorExtend_comp_inclusion {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜)) :
    (cantorExtend f).comp
        ⟨Set.inclusion cantorSet_subset_unitInterval,
          continuous_inclusion cantorSet_subset_unitInterval⟩ = f := by
  ext s
  exact cantorExtend_apply_of_mem f s.property

/-- `ContinuousMap.cantorExtend` preserves the supremum norm. -/
theorem norm_cantorExtend {𝕜 : Type*} [RCLike 𝕜] (f : C(cantorSet, 𝕜)) :
    ‖cantorExtend f‖ = ‖f‖ :=
  cantorExtend.norm_map f

end ContinuousMap

end CantorExtension

section ContinuousIccEmbedding

local instance instCompactSpaceCantorSetContinuousIcc : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

private noncomputable def compRightLinearIsometry (𝕜 : Type*) {α β : Type*} [NormedField 𝕜]
    [TopologicalSpace α] [CompactSpace α] [TopologicalSpace β] [CompactSpace β]
    (φ : C(α, β)) (hφ : Function.Surjective φ) : C(β, 𝕜) →ₗᵢ[𝕜] C(α, 𝕜) where
  toFun g := g.comp φ
  map_add' g₁ g₂ := by ext x; simp
  map_smul' c g := by ext x; simp
  norm_map' g := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦ g.norm_coe_le_norm (φ x)
    · refine (ContinuousMap.norm_le _ (norm_nonneg (g.comp φ))).mpr fun y ↦ ?_
      obtain ⟨x, rfl⟩ := hφ y
      exact (g.comp φ).norm_coe_le_norm x

private noncomputable def weakDualClosedBall (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Set (WeakDual 𝕜 E) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1

private instance instCompactSpaceWeakDualClosedBall (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : CompactSpace (weakDualClosedBall 𝕜 E) :=
  isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) 1)

private noncomputable def weakDualClosedBallEvalLinearIsometry (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    E →ₗᵢ[𝕜] C(weakDualClosedBall 𝕜 E, 𝕜) where
  toFun x :=
    { toFun := fun f ↦ (f : WeakDual 𝕜 E) x
      continuous_toFun := WeakDual.continuous_eval continuous_subtypeVal x }
  map_add' x y := by ext f; simp
  map_smul' c x := by ext f; simp
  norm_map' x := by
    let evx : C(weakDualClosedBall 𝕜 E, 𝕜) :=
      { toFun := fun f ↦ (f : WeakDual 𝕜 E) x
        continuous_toFun := WeakDual.continuous_eval continuous_subtypeVal x }
    apply le_antisymm
    · refine (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun f ↦ ?_
      have hf_norm : ‖WeakDual.toStrongDual (f : WeakDual 𝕜 E)‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp f.property
      change ‖(WeakDual.toStrongDual (f : WeakDual 𝕜 E)) x‖ ≤ ‖x‖
      calc
        ‖(WeakDual.toStrongDual (f : WeakDual 𝕜 E)) x‖
          ≤ ‖WeakDual.toStrongDual (f : WeakDual 𝕜 E)‖ * ‖x‖ :=
            (WeakDual.toStrongDual (f : WeakDual 𝕜 E)).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf_norm (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    · obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' 𝕜 x
      have hf_mem : StrongDual.toWeakDual g ∈ weakDualClosedBall 𝕜 E :=
        mem_closedBall_zero_iff.mpr hg_norm
      let f : weakDualClosedBall 𝕜 E := ⟨StrongDual.toWeakDual g, hf_mem⟩
      have hval : ‖evx f‖ = ‖x‖ := by
        change ‖g x‖ = ‖x‖
        rw [hgx, RCLike.norm_ofReal, abs_norm]
      rw [← hval]
      exact evx.norm_coe_le_norm f

private lemma exists_nat_bool_continuous_surjective_fin (m : ℕ) :
    ∃ φ : (ℕ → Bool) → Fin (m + 1), Continuous φ ∧ Function.Surjective φ := by
  let g : (Fin m → Bool) → Fin (m + 1) := fun b ↦
    ⟨(Finset.univ.filter fun i : Fin m ↦ b i = true).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  refine ⟨g ∘ fun b i ↦ b i.val,
    continuous_of_discreteTopology.comp (continuous_pi fun i : Fin m ↦ continuous_apply i.val),
    fun j ↦ ?_⟩
  refine ⟨fun n ↦ decide (n < j.val), Fin.ext ?_⟩
  change (Finset.univ.filter fun i : Fin m ↦ decide (i.val < j.val) = true).card = j.val
  have hcard :
      (Finset.univ.filter fun i : Fin m ↦ decide (i.val < j.val) = true).card =
        (Finset.univ : Finset (Fin j.val)).card := by
    refine Finset.card_bij
      (fun (i : Fin m) hi ↦ ⟨i.val, by simpa using (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      fun k _ ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp j.isLt)⟩,
        by simp [k.isLt], rfl⟩
  simpa using hcard

private lemma exists_nat_bool_continuous_surjective_of_compact' (K : Type*) [MetricSpace K]
    [CompactSpace K] [Nonempty K] :
    ∃ ψ : (ℕ → Bool) → K, Continuous ψ ∧ Function.Surjective ψ := by
  have hcover : ∀ n : ℕ, ∃ (m : ℕ) (c : Fin (m + 1) → K),
      ∀ y : K, ∃ i : Fin (m + 1), dist y (c i) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp (isCompact_univ (X := K)).totallyBounded _ hpos
    have ht_ne : ht_fin.toFinset.Nonempty := by
      obtain ⟨y₀⟩ := ‹Nonempty K›
      obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ y₀))
      exact ⟨x, ht_fin.mem_toFinset.mpr hx⟩
    have hcard_pos : 0 < ht_fin.toFinset.card := ht_ne.card_pos
    let m : ℕ := ht_fin.toFinset.card - 1
    have hm : ht_fin.toFinset.card = m + 1 := (Nat.sub_add_cancel hcard_pos).symm
    let e : ht_fin.toFinset ≃ Fin (m + 1) := Fintype.equivFinOfCardEq (by simpa using hm)
    refine ⟨m, fun i ↦ (e.symm i : K), fun y ↦ ?_⟩
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ y))
    refine ⟨e ⟨x, ht_fin.mem_toFinset.mpr hx⟩, ?_⟩
    dsimp only
    rw [e.symm_apply_apply]
    exact (Metric.mem_ball.mp hyx).le
  choose m c hc using hcover
  let P := (n : ℕ) → Fin (m n + 1)
  let S : Set P :=
    {p | ∀ a b : ℕ, dist (c a (p a)) (c b (p b)) ≤ (1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ b}
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ a : ℕ, ⋂ b : ℕ,
        {p : P | dist (c a (p a)) (c b (p b)) ≤ (1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ b} := by
      ext p
      simp [S]
    rw [hS_eq]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_le ?_ continuous_const
    exact (continuous_of_discreteTopology.comp (continuous_apply a)).dist
      (continuous_of_discreteTopology.comp (continuous_apply b))
  have hhalf_zero : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlift : ∀ y : K, ∃ p : P, p ∈ S ∧ Tendsto (fun n ↦ c n (p n)) atTop (𝓝 y) := by
    intro y
    choose p hp using fun n ↦ hc n y
    refine ⟨p, fun a b ↦ ?_, ?_⟩
    · exact (dist_triangle_left _ _ y).trans (add_le_add (hp a) (hp b))
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hhalf_zero
      rw [dist_comm]
      exact hp n
  have hS_ne : S.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty K›
    obtain ⟨p, hp, _⟩ := hlift y₀
    exact ⟨p, hp⟩
  have hcauchy : ∀ p : S, CauchySeq (fun n ↦ c n (p.val n)) := by
    intro p
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hhalf_zero) (ε / 2) (half_pos hε)
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    have ha' : (1 / 2 : ℝ) ^ a < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a)] using hN a ha
    have hb' : (1 / 2 : ℝ) ^ b < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b)] using hN b hb
    exact (p.property a b).trans_lt (by linarith)
  have htendsto : ∀ p : S,
      Tendsto (fun n ↦ c n (p.val n)) atTop (𝓝 (limUnder atTop fun n ↦ c n (p.val n))) := by
    intro p
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (hcauchy p)
    exact hx.limUnder_eq.symm ▸ hx
  let f : S → K := fun p ↦ limUnder atTop fun n ↦ c n (p.val n)
  have hf_dist : ∀ (p : S) (n : ℕ), dist (f p) (c n (p.val n)) ≤ (1 / 2 : ℝ) ^ n := by
    intro p n
    have hlimL : Tendsto (fun k ↦ dist (c k (p.val k)) (c n (p.val n))) atTop
        (𝓝 (dist (f p) (c n (p.val n)))) :=
      (htendsto p).dist tendsto_const_nhds
    have hlimR : Tendsto (fun k ↦ (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ n) atTop
        (𝓝 (0 + (1 / 2 : ℝ) ^ n)) :=
      hhalf_zero.add tendsto_const_nhds
    rw [zero_add] at hlimR
    exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall fun k ↦ p.property k n)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hhalf_zero) (ε / 2) (half_pos hε)
    have hN' : (1 / 2 : ℝ) ^ N < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N)] using
        hN N le_rfl
    have hopen : IsOpen {q : S | q.val N = p.val N} := by
      change IsOpen (((fun q : P ↦ q N) ∘ Subtype.val) ⁻¹' {p.val N})
      exact (isOpen_discrete {p.val N}).preimage ((continuous_apply N).comp continuous_subtypeVal)
    refine Filter.mem_of_superset (hopen.mem_nhds rfl) fun q (hq : q.val N = p.val N) ↦ ?_
    calc
      dist (f q) (f p) ≤ dist (f q) (c N (q.val N)) + dist (f p) (c N (q.val N)) :=
        dist_triangle_right _ _ _
      _ = dist (f q) (c N (q.val N)) + dist (f p) (c N (p.val N)) := by rw [hq]
      _ ≤ (1 / 2 : ℝ) ^ N + (1 / 2 : ℝ) ^ N := add_le_add (hf_dist q N) (hf_dist p N)
      _ < ε := by linarith
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨p, hpS, hp_lim⟩ := hlift y
    exact ⟨⟨p, hpS⟩, hp_lim.limUnder_eq⟩
  obtain ⟨r, hr_id, hr_range, hr_cont⟩ := PiNat.exists_retraction_of_isClosed hS_closed hS_ne
  let r' : P → S := fun p ↦ ⟨r p, hr_range ▸ Set.mem_range_self p⟩
  have hr'_cont : Continuous r' := hr_cont.subtype_mk _
  have hr'_surj : Function.Surjective r' := fun p ↦ ⟨p.val, Subtype.ext (hr_id p.val p.property)⟩
  choose φ hφ_cont hφ_surj using fun n ↦ exists_nat_bool_continuous_surjective_fin (m n)
  let π : (ℕ → ℕ → Bool) → P := fun b n ↦ φ n (b n)
  have hπ_cont : Continuous π := continuous_pi fun n ↦ (hφ_cont n).comp (continuous_apply n)
  have hπ_surj : Function.Surjective π := fun p ↦ by
    choose b hb using fun n ↦ hφ_surj n (p n)
    exact ⟨b, funext hb⟩
  refine ⟨f ∘ r' ∘ π ∘ cantorSpaceHomeomorphNatToCantorSpace,
    hf_cont.comp (hr'_cont.comp (hπ_cont.comp cantorSpaceHomeomorphNatToCantorSpace.continuous)),
    hf_surj.comp (hr'_surj.comp (hπ_surj.comp cantorSpaceHomeomorphNatToCantorSpace.surjective))⟩

private lemma exists_continuous_surjective_cantorSet_weakDualClosedBall
    (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E] :
    ∃ φ : C(cantorSet, weakDualClosedBall 𝕜 E), Function.Surjective φ := by
  let K := weakDualClosedBall 𝕜 E
  have hK_compact : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) 1
  have : Nonempty K := ⟨⟨0, by simp [K, weakDualClosedBall]⟩⟩
  have : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact 𝕜 E K hK_compact
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  obtain ⟨ψ, hψ_cont, hψ_surj⟩ := exists_nat_bool_continuous_surjective_of_compact' K
  refine ⟨⟨ψ ∘ cantorSetHomeomorphNatToBool,
    hψ_cont.comp cantorSetHomeomorphNatToBool.continuous⟩,
    hψ_surj.comp cantorSetHomeomorphNatToBool.surjective⟩

namespace ContinuousMap

/-- Every separable normed space `E` over `𝕜` (`[RCLike 𝕜]`) admits a `𝕜`-linear isometry into
`C(cantorSet, 𝕜)`. -/
theorem exists_linearIsometry_cantorSet_of_separableSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E] :
    Nonempty (E →ₗᵢ[𝕜] C(cantorSet, 𝕜)) := by
  obtain ⟨φ, hφ_surj⟩ := exists_continuous_surjective_cantorSet_weakDualClosedBall 𝕜 E
  exact ⟨(compRightLinearIsometry 𝕜 φ hφ_surj).comp
    (weakDualClosedBallEvalLinearIsometry 𝕜 E)⟩

/-- **Banach–Mazur $C([0, 1], \mathbb{K})$ Isometric Embedding Theorem (linear isometry form)**:
every separable normed space `E` over `𝕜` (`[RCLike 𝕜]`) embeds linearly and isometrically into
`C(Set.Icc (0 : ℝ) 1, 𝕜)`. -/
theorem exists_linearIsometry_Icc_of_separableSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E] :
    Nonempty (E →ₗᵢ[𝕜] C(Set.Icc (0 : ℝ) 1, 𝕜)) := by
  obtain ⟨f⟩ := exists_linearIsometry_cantorSet_of_separableSpace (𝕜 := 𝕜) (E := E)
  exact ⟨(cantorExtend (𝕜 := 𝕜)).comp f⟩

end ContinuousMap

namespace ContinuousLinearMap

/-- Every separable normed space `E` over `𝕜` (`[RCLike 𝕜]`) admits an isometric topological
embedding `T : E →L[𝕜] C(Set.Icc (0 : ℝ) 1, 𝕜)`. -/
theorem exists_isEmbedding_Icc_of_separableSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E] :
    ∃ T : E →L[𝕜] C(Set.Icc (0 : ℝ) 1, 𝕜),
      Topology.IsEmbedding T ∧ ∀ x : E, ‖T x‖ = ‖x‖ := by
  obtain ⟨f⟩ := ContinuousMap.exists_linearIsometry_Icc_of_separableSpace (𝕜 := 𝕜) (E := E)
  exact ⟨f.toContinuousLinearMap, f.isometry.isEmbedding, f.norm_map⟩

/-- **Banach–Mazur $C([0, 1], \mathbb{K})$ Isometric Embedding Theorem (closed embedding form)**:
every separable Banach space `E` over `𝕜` (`[RCLike 𝕜]`) admits a closed isometric `𝕜`-linear
embedding `T : E →L[𝕜] C(Set.Icc (0 : ℝ) 1, 𝕜)`. -/
theorem exists_isClosedEmbedding_Icc_of_separableSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [SeparableSpace E] :
    ∃ T : E →L[𝕜] C(Set.Icc (0 : ℝ) 1, 𝕜),
      Topology.IsClosedEmbedding T ∧ ∀ x : E, ‖T x‖ = ‖x‖ := by
  obtain ⟨f⟩ := ContinuousMap.exists_linearIsometry_Icc_of_separableSpace (𝕜 := 𝕜) (E := E)
  exact ⟨f.toContinuousLinearMap, f.isometry.isClosedEmbedding, f.norm_map⟩

end ContinuousLinearMap

namespace ContinuousMap

/-- **Banach–Mazur $C([0, 1], \mathbb{K})$ Isometric Embedding Theorem (closed subspace form)**:
every separable Banach space `E` over `𝕜` (`[RCLike 𝕜]`) is linearly isometrically equivalent to a
closed `𝕜`-submodule of `C(Set.Icc (0 : ℝ) 1, 𝕜)`. -/
theorem exists_closedSubmodule_linearIsometryEquiv_Icc_of_separableSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [SeparableSpace E] :
    ∃ M : Submodule 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜),
      IsClosed (M : Set C(Set.Icc (0 : ℝ) 1, 𝕜)) ∧ Nonempty (E ≃ₗᵢ[𝕜] M) := by
  obtain ⟨f⟩ := exists_linearIsometry_Icc_of_separableSpace (𝕜 := 𝕜) (E := E)
  refine ⟨f.range, f.isometry.isClosedEmbedding.isClosed_range, ⟨?_⟩⟩
  let fRange : E →ₗᵢ[𝕜] f.range :=
    { toLinearMap := LinearMap.codRestrict f.range f.toLinearMap
        (LinearMap.mem_range_self f.toLinearMap)
      norm_map' := f.norm_map }
  exact LinearIsometryEquiv.ofSurjective fRange fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩

end ContinuousMap

end ContinuousIccEmbedding
