module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Truncated Multivariate Normal Coordinate and Gaussian Mixture Distributions

Develops the univariate marginal distribution `truncNormCoordLaw K a` (`L_{K, a}`) of a standard
`K`-dimensional Gaussian conditioned on `truncNormBall K a = {z | ‖z‖ ^ 2 ≤ a}`, the convex-variance
mixture `truncGaussianMixLaw K a ρ` (`√(1 - ρ) ε₀ + √ρ L_{K, a}`), and its conditional Gaussian
decomposition.

## References

* Zhen Zhong, Per Johansson, Junni L. Zhang, *A Two-stage Inference Procedure for Sample Local
  Average Treatment Effects in Randomized Experiments*, arXiv:2409.13300 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Truncated Standard Normal Coordinate Law `L_{K, a}` -/

section TruncNormCoord

/-- Closed Euclidean ball `{z | ‖z‖ ^ 2 ≤ a}` in `EuclideanSpace ℝ (Fin K)`. -/
def truncNormBall (K : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin K)) := {z | ‖z‖ ^ 2 ≤ a}

/-- Unfolding identity for `ProbabilityTheory.truncNormBall`. -/
theorem truncNormBall_def (K : ℕ) (a : ℝ) : truncNormBall K a = {z | ‖z‖ ^ 2 ≤ a} := by rfl

/-- Membership characterization for `ProbabilityTheory.truncNormBall`. -/
@[simp, grind =] theorem mem_truncNormBall {K : ℕ} {a : ℝ} {z : EuclideanSpace ℝ (Fin K)} :
    z ∈ truncNormBall K a ↔ ‖z‖ ^ 2 ≤ a := by rfl

/-- `ProbabilityTheory.truncNormBall K a` is closed in `EuclideanSpace ℝ (Fin K)`. -/
theorem isClosed_truncNormBall (K : ℕ) (a : ℝ) : IsClosed (truncNormBall K a) :=
  isClosed_le (continuous_norm.pow 2) continuous_const

/-- `ProbabilityTheory.truncNormBall K a` is Borel measurable. -/
theorem measurableSet_truncNormBall (K : ℕ) (a : ℝ) : MeasurableSet (truncNormBall K a) :=
  (isClosed_truncNormBall K a).measurableSet

/-- `ProbabilityTheory.truncNormBall` is invariant under negation. -/
theorem neg_mem_truncNormBall_iff {K : ℕ} {a : ℝ} {z : EuclideanSpace ℝ (Fin K)} :
    -z ∈ truncNormBall K a ↔ z ∈ truncNormBall K a := by simp

/-- Marginal law `L_{K, a}` of the first coordinate of a standard `K`-dimensional Gaussian
conditioned on `truncNormBall K a`, defaulting to `Measure.dirac 0` at `K = 0`. -/
def truncNormCoordLaw (K : ℕ) (a : ℝ) : Measure ℝ := if hK : 0 < K then
    ((stdGaussian (EuclideanSpace ℝ (Fin K)))[|truncNormBall K a]).map (fun z ↦ z ⟨0, hK⟩)
  else Measure.dirac 0

/-- Unfolding identity for `ProbabilityTheory.truncNormCoordLaw`. -/
theorem truncNormCoordLaw_def (K : ℕ) (a : ℝ) : truncNormCoordLaw K a = if hK : 0 < K then
    ((stdGaussian (EuclideanSpace ℝ (Fin K)))[|truncNormBall K a]).map (fun z ↦ z ⟨0, hK⟩)
  else Measure.dirac 0 := by rfl

/-- Evaluation of `ProbabilityTheory.truncNormCoordLaw K a` for `0 < K`. -/
theorem truncNormCoordLaw_of_pos {K : ℕ} (hK : 0 < K) (a : ℝ) : truncNormCoordLaw K a =
    ((stdGaussian (EuclideanSpace ℝ (Fin K)))[|truncNormBall K a]).map (fun z ↦ z ⟨0, hK⟩) := by
  rw [truncNormCoordLaw_def, dite_eq_left hK]

/-- Evaluation of `ProbabilityTheory.truncNormCoordLaw` at dimension `0`. -/
@[simp, grind =] theorem truncNormCoordLaw_zero_left (a : ℝ) :
    truncNormCoordLaw 0 a = Measure.dirac 0 := by
  rw [truncNormCoordLaw_def, dite_eq_right (Nat.not_lt_zero 0)]

private lemma map_norm_sq_stdGaussian_fin (K : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun z ↦ ‖z‖ ^ 2) = chiSquaredMeasure K := by simp

private lemma map_prod_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : α → γ} (hf : Measurable f) : (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
  rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]

private lemma map_prod_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {g : β → γ} (hg : Measurable g) : μ.prod (ν.map g) = (μ.prod ν).map (Prod.map id g) := by
  rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id]

/-- Real standard Gaussian mass of `truncNormBall K a` equals `cdf (chiSquaredMeasure K) a`. -/
theorem stdGaussian_real_truncNormBall (K : ℕ) (a : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin K))).real (truncNormBall K a) =
      cdf (chiSquaredMeasure K) a := by
  have := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg K)
  rw [cdf_eq_real, ← map_norm_sq_stdGaussian_fin K, Measure.real_def, Measure.real_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic, truncNormBall_def]; rfl

/-- Extended-real standard Gaussian mass of `truncNormBall K a`. -/
theorem stdGaussian_truncNormBall (K : ℕ) (a : ℝ) :
    stdGaussian (EuclideanSpace ℝ (Fin K)) (truncNormBall K a) =
      ENNReal.ofReal (cdf (chiSquaredMeasure K) a) := by
  rw [← stdGaussian_real_truncNormBall, ofReal_measureReal]

private lemma cdf_chiSquaredMeasure_pos {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    0 < cdf (chiSquaredMeasure k) a := by
  rw [cdf_chiSquaredMeasure_eq hk a]; exact regularizedGamma_pos (half_pos hk) (half_pos ha)

private lemma cdf_chiSquaredMeasure_eq_zero_of_neg (k : ℝ) {x : ℝ} (hx : x < 0) :
    cdf (chiSquaredMeasure k) x = 0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [chiSquaredMeasure_of_neg hk, cdf_zero, ite_eq_right (not_le.mpr hx)]
  · rw [cdf_chiSquaredMeasure_zero, ite_eq_right (not_le.mpr hx)]
  · have := isProbabilityMeasure_chiSquaredMeasure hk.le
    exact Measure.cdf_eq_zero_of_ae_lt _ ((ae_nonneg_chiSquaredMeasure k).mono fun _ ↦ hx.trans_le)

/-- For `0 < K` and `0 < a`, `stdGaussian` assigns positive mass to `truncNormBall K a`. -/
theorem stdGaussian_truncNormBall_pos {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    0 < stdGaussian (EuclideanSpace ℝ (Fin K)) (truncNormBall K a) := by
  rw [stdGaussian_truncNormBall, ENNReal.ofReal_pos]
  exact cdf_chiSquaredMeasure_pos (Nat.cast_pos.mpr hK) ha

/-- For `0 < K`, `frontier (truncNormBall K a)` has zero standard Gaussian measure. -/
theorem stdGaussian_frontier_truncNormBall {K : ℕ} (hK : 0 < K) (a : ℝ) :
    stdGaussian (EuclideanSpace ℝ (Fin K)) (frontier (truncNormBall K a)) = 0 := by
  have hint : {z : EuclideanSpace ℝ (Fin K) | ‖z‖ ^ 2 < a} ⊆ interior (truncNormBall K a) :=
    interior_maximal (fun _ hz ↦ mem_truncNormBall.mpr hz.le)
      (isOpen_lt (continuous_norm.pow 2) continuous_const)
  refine measure_mono_null (t := (fun z : EuclideanSpace ℝ (Fin K) ↦ ‖z‖ ^ 2) ⁻¹' {a})
    (fun z hz ↦ ?_) ?_
  · rw [frontier, (isClosed_truncNormBall K a).closure_eq, Set.mem_sdiff, mem_truncNormBall] at hz
    exact le_antisymm hz.1 (not_lt.mp fun hlt ↦ hz.2 (hint hlt))
  · rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton a), map_norm_sq_stdGaussian_fin]
    exact chiSquaredMeasure_singleton (Nat.cast_pos.mpr hK) a

/-- For `0 < K` and `0 < a`, `truncNormCoordLaw K a` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_truncNormCoordLaw {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    IsProbabilityMeasure (truncNormCoordLaw K a) := by
  rw [truncNormCoordLaw_of_pos hK]
  have := cond_isProbabilityMeasure (stdGaussian_truncNormBall_pos hK ha).ne'
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma map_linearIsometryEquiv_cond_truncNormBall {K : ℕ} (a : ℝ)
    (U : EuclideanSpace ℝ (Fin K) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin K)) :
    ((stdGaussian (EuclideanSpace ℝ (Fin K)))[|truncNormBall K a]).map U =
      (stdGaussian (EuclideanSpace ℝ (Fin K)))[|truncNormBall K a] := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply U.continuous.measurable hs, cond_apply (measurableSet_truncNormBall K a),
    cond_apply (measurableSet_truncNormBall K a)]; congr 1; conv_rhs => rw [← stdGaussian_map U]
  rw [Measure.map_apply U.continuous.measurable ((measurableSet_truncNormBall K a).inter hs),
    Set.preimage_inter, show U ⁻¹' truncNormBall K a = truncNormBall K a by ext z; simp]

/-- Orthogonal projection invariance: for `0 < K` and unit `u` (`‖u‖ = 1`), the conditional law
of `⟪u, z⟫` under `stdGaussian` given `‖z‖ ^ 2 ≤ a` is `truncNormCoordLaw K a`. -/
theorem map_inner_cond_truncNormBall_eq_truncNormCoordLaw {K : ℕ} {a : ℝ} (hK : 0 < K)
    {u : EuclideanSpace ℝ (Fin K)} (hu : ‖u‖ = 1) :
    ((stdGaussian (EuclideanSpace ℝ (Fin K)))[|truncNormBall K a]).map (fun z ↦ ⟪u, z⟫) =
      truncNormCoordLaw K a := by
  let i₀ : Fin K := ⟨0, hK⟩
  have horth : Orthonormal ℝ (({i₀} : Set (Fin K)).domRestrict fun _ ↦ u) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [mem_singleton_iff] at hi hj; subst hi hj; simp [hu]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin K)) horth
  rw [truncNormCoordLaw_of_pos hK]
  conv_rhs => rw [← map_linearIsometryEquiv_cond_truncNormBall a b.repr]
  rw [Measure.map_map (by fun_prop) b.repr.continuous.measurable]
  congr 1; funext z; simp only [Function.comp_apply]
  rw [← hb i₀ (mem_singleton i₀), ← OrthonormalBasis.repr_apply_apply b z i₀]

private lemma map_inner_cond_truncNormBall_eq_map_mul {K : ℕ} {a : ℝ} (hK : 0 < K)
    (r : EuclideanSpace ℝ (Fin K)) :
    ((stdGaussian (EuclideanSpace ℝ (Fin K)))[|truncNormBall K a]).map (fun z ↦ ⟪r, z⟫) =
      (truncNormCoordLaw K a).map (fun y ↦ √(‖r‖ ^ 2) * y) := by
  by_cases hr0 : r = 0
  · subst hr0; rw [truncNormCoordLaw_of_pos hK, Measure.map_map (by fun_prop) (by fun_prop)]
    exact congrArg (Measure.map · _) (by ext z; simp)
  · have hnp : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    rw [← map_inner_cond_truncNormBall_eq_truncNormCoordLaw hK (u := ‖r‖⁻¹ • r)
        (by simp [norm_smul, inv_mul_cancel₀ hnp.ne']), Measure.map_map (by fun_prop) (by fun_prop)]
    exact congrArg (Measure.map · _)
      (by ext z; simp [real_inner_smul_left, sqrt_sq hnp.le, mul_inv_cancel_left₀ hnp.ne'])

/-- `truncNormCoordLaw K a` is symmetric around `0` (`Measure.IsNegInvariant`). -/
theorem isNegInvariant_truncNormCoordLaw (K : ℕ) (a : ℝ) :
    (truncNormCoordLaw K a).IsNegInvariant := by
  refine ⟨?_⟩; rw [Measure.neg_def]; by_cases hK : 0 < K
  · rw [truncNormCoordLaw_of_pos hK]
    conv_rhs => rw [← map_linearIsometryEquiv_cond_truncNormBall a (LinearIsometryEquiv.neg ℝ)]
    rw [Measure.map_map measurable_neg (by fun_prop),
      Measure.map_map (by fun_prop) (LinearIsometryEquiv.neg ℝ).continuous.measurable]; rfl
  · rw [Nat.not_lt, Nat.le_zero] at hK; subst hK; rw [truncNormCoordLaw_zero_left]; simp

private lemma map_proj_stdGaussian_fin {K : ℕ} (i : Fin K) :
    (stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun z ↦ z i) = gaussianReal 0 1 := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ gaussianReal 0 1) i).map_eq

/-- For `0 < K`, `truncNormCoordLaw K a` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_truncNormCoordLaw {K : ℕ} (hK : 0 < K) (a : ℝ) :
    NullSingletonClass (truncNormCoordLaw K a) := by
  refine ⟨fun x ↦ ?_⟩; rw [truncNormCoordLaw_of_pos hK, Measure.map_apply (by fun_prop)
    (measurableSet_singleton x), cond_apply (measurableSet_truncNormBall K a)]
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hnull : (stdGaussian (EuclideanSpace ℝ (Fin K)))
      ((fun z : EuclideanSpace ℝ (Fin K) ↦ z ⟨0, hK⟩) ⁻¹' {x}) = 0 := by
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton x),
      map_proj_stdGaussian_fin ⟨0, hK⟩, measure_singleton]
  rw [measure_mono_null Set.inter_subset_right hnull, mul_zero]

private lemma map_proj_sub_norm_sq_stdGaussian {K : ℕ} (hK : 0 < K) :
    (stdGaussian (EuclideanSpace ℝ (Fin K))).map
        (fun z ↦ (z ⟨0, hK⟩, ‖z‖ ^ 2 - (z ⟨0, hK⟩) ^ 2)) =
      (gaussianReal 0 1).prod (chiSquaredMeasure ((K : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hfun : ((fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (z ⟨0, hK⟩, ‖z‖ ^ 2 - (z ⟨0, hK⟩) ^ 2)) ∘ WithLp.toLp 2) =
      (Prod.map id (fun w : Fin m → ℝ ↦ ∑ j : Fin m, (w j) ^ 2)) ∘ e := by
    funext x; refine Prod.ext rfl ?_
    simp only [e, Function.comp_apply, Prod.map_snd, MeasurableEquiv.piFinSuccAbove_apply]
    rw [EuclideanSpace.real_norm_sq_eq, show (⟨0, hK⟩ : Fin (m + 1)) = 0 from rfl,
      Fin.sum_univ_succ, add_sub_cancel_left]; rfl
  rw [hfun, ← Measure.map_map (by fun_prop) e.measurable,
    (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0).map_eq,
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
  have hchi := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin m) 1
  simp only [Fintype.card_fin, NNReal.coe_one, one_mul, Measure.map_id'] at hchi; rw [hchi]

/-- Lebesgue probability density function of `truncNormCoordLaw K a` for `0 < K` and `0 < a`. -/
def truncNormCoordPDFReal (K : ℕ) (a x : ℝ) : ℝ :=
  if 0 < K ∧ 0 < a then (cdf (chiSquaredMeasure K) a)⁻¹ *
    (gaussianPDFReal 0 1 x * cdf (chiSquaredMeasure ((K : ℝ) - 1)) (a - x ^ 2) *
      if |x| ≤ √a then 1 else 0) else 0

/-- Unfolding identity for `ProbabilityTheory.truncNormCoordPDFReal`. -/
theorem truncNormCoordPDFReal_def (K : ℕ) (a x : ℝ) : truncNormCoordPDFReal K a x =
    if 0 < K ∧ 0 < a then (cdf (chiSquaredMeasure K) a)⁻¹ *
      (gaussianPDFReal 0 1 x * cdf (chiSquaredMeasure ((K : ℝ) - 1)) (a - x ^ 2) *
        if |x| ≤ √a then 1 else 0) else 0 := by rfl

/-- Evaluation of `truncNormCoordPDFReal K a x` when `0 < K` and `0 < a`. -/
theorem truncNormCoordPDFReal_of_pos {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a) (x : ℝ) :
    truncNormCoordPDFReal K a x = (cdf (chiSquaredMeasure K) a)⁻¹ *
      (gaussianPDFReal 0 1 x * cdf (chiSquaredMeasure ((K : ℝ) - 1)) (a - x ^ 2) *
        if |x| ≤ √a then 1 else 0) := by rw [truncNormCoordPDFReal_def, ite_eq_left ⟨hK, ha⟩]

private lemma cdf_chiSquared_mul_ite_abs_le_sqrt (k : ℝ) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    cdf (chiSquaredMeasure k) (a - x ^ 2) * (if |x| ≤ √a then (1 : ℝ) else 0) =
      cdf (chiSquaredMeasure k) (a - x ^ 2) := by
  by_cases hx : |x| ≤ √a
  · simp [hx]
  · have h1 : a < x ^ 2 := by
      have hsq : (√a) ^ 2 < |x| ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (sqrt_nonneg a), abs_abs]; exact not_le.mp hx)
      rwa [sq_sqrt ha, sq_abs] at hsq
    rw [ite_eq_right hx, mul_zero, cdf_chiSquaredMeasure_eq_zero_of_neg k (sub_neg.mpr h1)]

/-- `truncNormCoordPDFReal` is nonnegative everywhere. -/
theorem truncNormCoordPDFReal_nonneg (K : ℕ) (a x : ℝ) : 0 ≤ truncNormCoordPDFReal K a x := by
  rw [truncNormCoordPDFReal_def]; by_cases h : 0 < K ∧ 0 < a
  · rw [ite_eq_left h]; have hpos := cdf_chiSquaredMeasure_pos (Nat.cast_pos.mpr h.1) h.2
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 x)
      (cdf_nonneg _ _)) (by split_ifs <;> norm_num))
  · rw [ite_eq_right h]

/-- `truncNormCoordPDFReal K a` vanishes outside `[-√a, √a]`. -/
theorem truncNormCoordPDFReal_eq_zero_of_sqrt_lt_abs {K : ℕ} {a x : ℝ} (hx : √a < |x|) :
    truncNormCoordPDFReal K a x = 0 := by
  rw [truncNormCoordPDFReal_def, ite_eq_right (not_le.mpr hx), mul_zero, mul_zero]
  split_ifs <;> rfl

/-- `truncNormCoordPDFReal K a` is Borel measurable. -/
theorem measurable_truncNormCoordPDFReal (K : ℕ) (a : ℝ) :
    Measurable (truncNormCoordPDFReal K a) := by
  rw [funext (truncNormCoordPDFReal_def K a)]; by_cases h : 0 < K ∧ 0 < a
  · simp only [ite_eq_left h]; exact (((measurable_gaussianPDFReal 0 1).mul
      ((monotone_cdf _).measurable.comp (measurable_const.sub (measurable_id.pow_const 2)))).mul
      (Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
        measurable_const measurable_const)).const_mul _
  · simp only [ite_eq_right h]; exact measurable_const

/-- Explicit Radon-Nikodym representation of `truncNormCoordLaw K a` (`0 < K`, `0 < a`). -/
theorem truncNormCoordLaw_eq_withDensity {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    truncNormCoordLaw K a =
      volume.withDensity (fun x ↦ ENNReal.ofReal (truncNormCoordPDFReal K a x)) := by
  have := isProbabilityMeasure_chiSquaredMeasure (by linarith [Nat.one_le_cast (α := ℝ).mpr hK] :
    0 ≤ (K : ℝ) - 1)
  have hcpos := cdf_chiSquaredMeasure_pos (Nat.cast_pos.mpr hK) ha; refine Measure.ext fun B hB ↦ ?_
  have hms : MeasurableSet {p : ℝ × ℝ | p.1 ∈ B ∧ p.2 ≤ a - p.1 ^ 2} :=
    (hB.preimage measurable_fst).inter (measurableSet_le measurable_snd
      (measurable_const.sub (measurable_fst.pow_const 2)))
  rw [truncNormCoordLaw_of_pos hK, Measure.map_apply (by fun_prop) hB,
    cond_apply (measurableSet_truncNormBall K a), stdGaussian_truncNormBall, withDensity_apply _ hB,
    show truncNormBall K a ∩ (fun z : EuclideanSpace ℝ (Fin K) ↦ z ⟨0, hK⟩) ⁻¹' B =
      (fun z : EuclideanSpace ℝ (Fin K) ↦ (z ⟨0, hK⟩, ‖z‖ ^ 2 - (z ⟨0, hK⟩) ^ 2)) ⁻¹'
        {p : ℝ × ℝ | p.1 ∈ B ∧ p.2 ≤ a - p.1 ^ 2} by
      ext z; simp only [mem_inter_iff, mem_truncNormBall, mem_preimage, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩,
    ← Measure.map_apply (by fun_prop) hms, map_proj_sub_norm_sq_stdGaussian hK,
    Measure.prod_apply hms]
  have hslice (x : ℝ) : chiSquaredMeasure ((K : ℝ) - 1)
      (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ B ∧ p.2 ≤ a - p.1 ^ 2}) = B.indicator
      (fun u ↦ ENNReal.ofReal (cdf (chiSquaredMeasure ((K : ℝ) - 1)) (a - u ^ 2))) x := by
    by_cases hx : x ∈ B <;> [
      rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ B ∧ p.2 ≤ a - p.1 ^ 2} = Iic (a - x ^ 2) by
        ext w; simp [hx], indicator_of_mem hx, cdf_eq_real, ofReal_measureReal];
      rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ B ∧ p.2 ≤ a - p.1 ^ 2} = ∅ by ext w; simp [hx],
        indicator_of_notMem hx, measure_empty]]
  have hmcdf : Measurable fun u : ℝ ↦ ENNReal.ofReal (cdf (chiSquaredMeasure ((K : ℝ) - 1))
      (a - u ^ 2)) := ((monotone_cdf _).measurable.comp
    (measurable_const.sub (measurable_id.pow_const 2))).ennreal_ofReal
  simp_rw [hslice]; rw [lintegral_indicator hB, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 1) hmcdf hB,
    ← ENNReal.ofReal_inv_of_pos hcpos,
    ← lintegral_const_mul _ ((measurable_gaussianPDF 0 1).mul hmcdf)]
  refine setLIntegral_congr_fun hB fun x _ ↦ ?_
  rw [Pi.mul_apply, truncNormCoordPDFReal_of_pos hK ha x, gaussianPDF_def,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hcpos.le), mul_assoc (gaussianPDFReal 0 1 x),
    cdf_chiSquared_mul_ite_abs_le_sqrt ((K : ℝ) - 1) ha.le x]

/-- For `0 < K` and `0 < a`, `truncNormCoordLaw K a ≪ volume`. -/
theorem absolutelyContinuous_truncNormCoordLaw {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    truncNormCoordLaw K a ≪ volume := by
  rw [truncNormCoordLaw_eq_withDensity hK ha]; exact withDensity_absolutelyContinuous _ _

/-- Under `truncNormCoordLaw K a` (`0 < K`, `0 < a`), almost every point lies in `[-√a, √a]`. -/
theorem ae_mem_Icc_truncNormCoordLaw {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    ∀ᵐ x ∂truncNormCoordLaw K a, x ∈ Icc (-√a) (√a) := by
  rw [ae_iff]; change truncNormCoordLaw K a (Icc (-√a) (√a))ᶜ = 0
  rw [truncNormCoordLaw_eq_withDensity hK ha, withDensity_apply _ isClosed_Icc.measurableSet.compl,
    setLIntegral_congr_fun isClosed_Icc.measurableSet.compl fun x hx ↦ ?_, lintegral_zero]
  rw [mem_compl_iff, mem_Icc, ← abs_le, not_le] at hx
  rw [truncNormCoordPDFReal_eq_zero_of_sqrt_lt_abs hx, ENNReal.ofReal_zero]

/-- Topological support of `truncNormCoordLaw K a` (`0 < K`, `0 < a`) is `[-√a, √a]`. -/
theorem support_truncNormCoordLaw {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    (truncNormCoordLaw K a).support = Icc (-√a) (√a) := by
  have := isProbabilityMeasure_truncNormCoordLaw hK ha; have hsqrt : 0 < √a := sqrt_pos.mpr ha
  rw [truncNormCoordLaw_eq_withDensity hK ha, Measure.support_withDensity_eq_closure_of_subset
    ((measurable_truncNormCoordPDFReal K a).ennreal_ofReal) isOpen_Ioo (fun x hx ↦ ?_)
    (fun x hx ↦ ?_), closure_Ioo (by linarith : -√a ≠ √a)]
  · rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have hax : 0 < a - x ^ 2 := by
      have hsq : x ^ 2 < (√a) ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hsqrt.le, abs_lt])
      rw [sq_sqrt ha.le] at hsq; linarith
    have hcdf_pos : 0 < cdf (chiSquaredMeasure ((K : ℝ) - 1)) (a - x ^ 2) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK) with rfl | hK2
      · norm_num [cdf_chiSquaredMeasure_zero, hax.le]
      · exact cdf_chiSquaredMeasure_pos (by linarith [Nat.ofNat_le_cast (α := ℝ).mpr hK2]) hax
    have := cdf_chiSquaredMeasure_pos (Nat.cast_pos.mpr hK) ha
    have := gaussianPDFReal_pos 0 1 x one_ne_zero
    rw [truncNormCoordPDFReal_of_pos hK ha x, ite_eq_left (abs_lt.mpr hx).le, mul_one]; positivity
  · rw [closure_Ioo (by linarith : -√a ≠ √a), mem_Icc, ← abs_le]; by_contra hlt; apply hx
    dsimp only
    rw [truncNormCoordPDFReal_eq_zero_of_sqrt_lt_abs (not_le.mp hlt), ENNReal.ofReal_zero]

/-- Below `-√a`, `cdf (truncNormCoordLaw K a)` vanishes (`0 < K`, `0 < a`). -/
theorem cdf_truncNormCoordLaw_eq_zero_of_le {K : ℕ} {a x : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hx : x ≤ -√a) : cdf (truncNormCoordLaw K a) x = 0 := by
  have := isProbabilityMeasure_truncNormCoordLaw hK ha
  have := nullSingletonClass_truncNormCoordLaw hK a
  exact Measure.cdf_eq_zero_of_ae_lt _ <| by
    filter_upwards [ae_mem_Icc_truncNormCoordLaw hK ha,
      compl_mem_ae_iff.mpr (measure_singleton x)] with y hy hne
    exact lt_of_le_of_ne (hx.trans hy.1) (Ne.symm hne)

/-- Above `√a`, `cdf (truncNormCoordLaw K a)` equals `1` (`0 < K`, `0 < a`). -/
theorem cdf_truncNormCoordLaw_eq_one_of_le {K : ℕ} {a x : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hx : √a ≤ x) : cdf (truncNormCoordLaw K a) x = 1 := by
  have := isProbabilityMeasure_truncNormCoordLaw hK ha
  exact Measure.cdf_eq_one_of_ae_le _
    ((ae_mem_Icc_truncNormCoordLaw hK ha).mono fun _ hy ↦ hy.2.trans hx)

/-- `cdf (truncNormCoordLaw K a)` is strictly increasing on `[-√a, √a]` (`0 < K`, `0 < a`). -/
theorem strictMonoOn_cdf_truncNormCoordLaw {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    StrictMonoOn (cdf (truncNormCoordLaw K a)) (Icc (-√a) (√a)) := by
  have := isProbabilityMeasure_truncNormCoordLaw hK ha
  exact Measure.strictMonoOn_cdf_of_subset_support _ ordConnected_Icc
    (support_truncNormCoordLaw hK ha).ge

/-- Radial-squared Beta factor `β_K` in the polar decomposition of `truncNormCoordLaw K a`. -/
def truncBetaLaw (K : ℕ) : Measure ℝ :=
  if K ≤ 1 then Measure.dirac 1 else betaMeasure (1 / 2) (((K : ℝ) - 1) / 2)

/-- Unfolding identity for `ProbabilityTheory.truncBetaLaw`. -/
theorem truncBetaLaw_def (K : ℕ) : truncBetaLaw K =
    if K ≤ 1 then Measure.dirac 1 else betaMeasure (1 / 2) (((K : ℝ) - 1) / 2) := by rfl

/-- Evaluation of `ProbabilityTheory.truncBetaLaw` at `0`. -/
@[simp, grind =] theorem truncBetaLaw_zero : truncBetaLaw 0 = Measure.dirac 1 := by
  rw [truncBetaLaw_def, ite_eq_left (by decide)]

/-- Evaluation of `ProbabilityTheory.truncBetaLaw` at `1`. -/
@[simp, grind =] theorem truncBetaLaw_one : truncBetaLaw 1 = Measure.dirac 1 := by
  rw [truncBetaLaw_def, ite_eq_left le_rfl]

/-- Evaluation of `truncBetaLaw K` for `1 < K`. -/
theorem truncBetaLaw_of_one_lt {K : ℕ} (hK : 1 < K) :
    truncBetaLaw K = betaMeasure (1 / 2) (((K : ℝ) - 1) / 2) := by
  rw [truncBetaLaw_def, ite_eq_right (not_le.mpr hK)]

/-- `truncBetaLaw K` is a Borel probability measure for every `K : ℕ`. -/
instance instIsProbabilityMeasureTruncBetaLaw (K : ℕ) : IsProbabilityMeasure (truncBetaLaw K) := by
  rw [truncBetaLaw_def]; split_ifs with hK
  · infer_instance
  · exact isProbabilityMeasureBeta (by norm_num)
      (by linarith [Nat.ofNat_le_cast (α := ℝ).mpr (not_le.mp hK)])

private lemma gaussianReal_zero_one_map_neg :
    (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
  simpa using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))

private lemma map_rademacher_mul_sqrt_chiSquared_one :
    ((chiSquaredMeasure 1).prod rademacherMeasure).map (fun p : ℝ × ℝ ↦ p.2 * √p.1) =
      gaussianReal 0 1 := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hm_prod : Measurable (fun p : ℝ × ℝ ↦ p.2 * √p.1) := by fun_prop
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hm_prod hE, ← gaussianReal_map_sq, rademacherMeasure_eq, Measure.prod_add,
    Measure.prod_smul_right, Measure.prod_smul_right, add_apply, smul_apply, smul_apply]
  have hterm (c : ℝ) : (((gaussianReal 0 1).map fun x : ℝ ↦ x ^ 2).prod (Measure.dirac c))
      ((fun p : ℝ × ℝ ↦ p.2 * √p.1) ⁻¹' E) = gaussianReal 0 1 ((fun x : ℝ ↦ c * |x|) ⁻¹' E) := by
    rw [Measure.prod_dirac, Measure.map_apply (by fun_prop) (hE.preimage hm_prod),
      Measure.map_apply (by fun_prop) ((hE.preimage hm_prod).preimage (by fun_prop))]
    exact congrArg (gaussianReal 0 1) (by ext x; simp [sqrt_sq_eq_abs])
  have hsplit (S : Set ℝ) (hS : MeasurableSet S) : gaussianReal 0 1 S =
      gaussianReal 0 1 (Ioi 0 ∩ S) + gaussianReal 0 1 (Ioi 0 ∩ (fun x ↦ -x) ⁻¹' S) := by
    have hu : S = (Ioi 0 ∩ S) ∪ ({0} ∩ S) ∪ (Iio 0 ∩ S) := by
      ext x; simp only [mem_union, mem_inter_iff, mem_Ioi, mem_singleton_iff, mem_Iio]
      rcases lt_trichotomy 0 x with h | rfl | h <;> tauto
    conv_lhs => rw [hu]
    rw [measure_union (Set.disjoint_left.mpr fun x hx hy ↦ by
        simp only [mem_union, mem_inter_iff, mem_Ioi, mem_singleton_iff, mem_Iio] at hx hy
        rcases hx with ⟨h1, _⟩ | ⟨rfl, _⟩ <;> linarith [hy.1]) (measurableSet_Iio.inter hS),
      measure_union (Set.disjoint_left.mpr fun x hx hy ↦ by
        simp only [mem_inter_iff, mem_Ioi, mem_singleton_iff] at hx hy; linarith [hx.1, hy.1])
        ((measurableSet_singleton 0).inter hS),
      measure_mono_null Set.inter_subset_left (measure_singleton 0), add_zero]; congr 1
    conv_lhs => rw [← gaussianReal_zero_one_map_neg]
    rw [Measure.map_apply measurable_neg (measurableSet_Iio.inter hS)]
    exact congrArg (gaussianReal 0 1) (by ext x; simp)
  have heq (c : ℝ) : Ioi (0 : ℝ) ∩ (fun x ↦ c * |x|) ⁻¹' E = Ioi 0 ∩ (fun x ↦ c * x) ⁻¹' E := by
    ext x; exact and_congr_right fun hx ↦ by simp [abs_of_pos hx]
  have heqn (c : ℝ) : Ioi (0 : ℝ) ∩ (fun x ↦ -x) ⁻¹' ((fun x ↦ c * |x|) ⁻¹' E) =
      Ioi 0 ∩ (fun x ↦ c * x) ⁻¹' E := by
    ext x; exact and_congr_right fun hx ↦ by simp [abs_of_pos hx]
  rw [hterm (-1), hterm 1, hsplit _ (hE.preimage (by fun_prop)),
    hsplit _ (hE.preimage (by fun_prop)), hsplit E hE, heq (-1), heqn (-1), heq 1, heqn 1,
    show (fun x : ℝ ↦ (-1 : ℝ) * x) = fun x ↦ -x by ext x; simp,
    show (fun x : ℝ ↦ (1 : ℝ) * x) = id by ext x; simp, preimage_id, ← two_mul, ← two_mul]
  change ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (2 * _) + ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (2 * _) = _
  rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat, ← mul_assoc, ← mul_assoc,
    ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, one_mul, add_comm]

private lemma map_norm_sq_and_proj_stdGaussian_polar {K : ℕ} (hK : 0 < K) :
    (stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun z ↦ (‖z‖ ^ 2, z ⟨0, hK⟩)) =
      ((chiSquaredMeasure K).prod (rademacherMeasure.prod (truncBetaLaw K))).map
        (fun p ↦ (p.1, √p.1 * p.2.1 * √p.2.2)) := by
  have := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 1)
  have := isProbabilityMeasure_chiSquaredMeasure (by linarith [Nat.one_le_cast (α := ℝ).mpr hK] :
    0 ≤ (K : ℝ) - 1)
  have := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg K)
  have hstep1 : (stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun z ↦ (‖z‖ ^ 2, z ⟨0, hK⟩)) =
      (((chiSquaredMeasure 1).prod rademacherMeasure).prod (chiSquaredMeasure ((K : ℝ) - 1))).map
        (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 + q.2, √q.1.1 * q.1.2)) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin K) ↦ (‖z‖ ^ 2, z ⟨0, hK⟩)) =
        (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2, p.1)) ∘
          (fun z : EuclideanSpace ℝ (Fin K) ↦ (z ⟨0, hK⟩, ‖z‖ ^ 2 - (z ⟨0, hK⟩) ^ 2)) by
        ext z <;> simp, ← Measure.map_map (by fun_prop) (by fun_prop),
      map_proj_sub_norm_sq_stdGaussian hK, ← map_rademacher_mul_sqrt_chiSquared_one,
      map_prod_left _ _ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      ((Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_chiSquaredMeasure 1)).and
        (Measure.quasiMeasurePreserving_snd.ae
          (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id)))] with q ⟨hq1, hq2⟩
    have hsq2 : q.1.2 ^ 2 = 1 := by rcases hq2 with h | h <;> dsimp at h <;> simp [h]
    exact Prod.ext (by dsimp; rw [mul_pow, hsq2, one_mul, sq_sqrt hq1]) (by dsimp; ring)
  rw [hstep1]; rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK) with rfl | hK2
  · simp only [Nat.cast_one, sub_self, chiSquaredMeasure_zero, truncBetaLaw_one]
    rw [Measure.prod_dirac, Measure.prod_dirac, map_prod_right _ _ (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    exact congrArg (Measure.map · _) (by ext p <;> simp)
  · have hK2' : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK2
    have hgb := TauCeti.Probability.map_div_add_prod_gammaMeasure (a := 1 / 2)
      (b := ((K : ℝ) - 1) / 2) (r := 1 / 2) (by norm_num) (by linarith) (by norm_num)
    rw [show (1 : ℝ) / 2 + ((K : ℝ) - 1) / 2 = (K : ℝ) / 2 by ring,
      ← chiSquaredMeasure_eq_gammaMeasure zero_lt_one,
      ← chiSquaredMeasure_eq_gammaMeasure (by linarith : 0 < (K : ℝ) - 1),
      ← chiSquaredMeasure_eq_gammaMeasure (Nat.cast_pos.mpr hK),
      ← truncBetaLaw_of_one_lt hK2] at hgb
    have hswap1 : ((chiSquaredMeasure 1).prod rademacherMeasure).prod
          (chiSquaredMeasure ((K : ℝ) - 1)) =
        (((chiSquaredMeasure 1).prod (chiSquaredMeasure ((K : ℝ) - 1))).prod
          rademacherMeasure).map (fun q : (ℝ × ℝ) × ℝ ↦ ((q.1.1, q.2), q.1.2)) := by
      have h1 : ∀ (μ ν κ : Measure ℝ) [SFinite μ] [SFinite ν] [SFinite κ],
          (μ.prod ν).prod κ = (μ.prod (ν.prod κ)).map MeasurableEquiv.prodAssoc.symm :=
        fun μ ν κ _ _ _ ↦ by
          rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
            MeasurableEquiv.prodAssoc.measurable]; simp
      rw [h1, ← Measure.prod_swap (μ := chiSquaredMeasure ((K : ℝ) - 1)) (ν := rademacherMeasure),
        map_prod_right _ _ measurable_swap, ← Measure.prodAssoc_prod,
        Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    have hswap2 : ((truncBetaLaw K).prod (chiSquaredMeasure K)).prod rademacherMeasure =
        ((chiSquaredMeasure K).prod (rademacherMeasure.prod (truncBetaLaw K))).map
          (fun p : ℝ × ℝ × ℝ ↦ ((p.2.2, p.1), p.2.1)) := by
      have h2 : ((chiSquaredMeasure K).prod (truncBetaLaw K)).prod rademacherMeasure =
          ((chiSquaredMeasure K).prod ((truncBetaLaw K).prod rademacherMeasure)).map
            MeasurableEquiv.prodAssoc.symm := by
        rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable]; simp
      rw [← Measure.prod_swap (μ := chiSquaredMeasure K) (ν := truncBetaLaw K),
        map_prod_left _ _ measurable_swap, h2,
        ← Measure.prod_swap (μ := rademacherMeasure) (ν := truncBetaLaw K),
        map_prod_right _ _ measurable_swap, Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hswap1, Measure.map_map (by fun_prop) (by fun_prop)]
    have hstep2 : (((chiSquaredMeasure 1).prod (chiSquaredMeasure ((K : ℝ) - 1))).prod
            rademacherMeasure).map ((fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 + q.2, √q.1.1 * q.1.2)) ∘
            (fun q : (ℝ × ℝ) × ℝ ↦ ((q.1.1, q.2), q.1.2))) =
        ((((chiSquaredMeasure 1).prod (chiSquaredMeasure ((K : ℝ) - 1))).map
            (fun z : ℝ × ℝ ↦ (z.1 / (z.1 + z.2), z.1 + z.2))).prod rademacherMeasure).map
          (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.2, √p.1.2 * p.2 * √p.1.1)) := by
      rw [map_prod_left _ _ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
      refine Measure.map_congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        ((Measure.quasiMeasurePreserving_fst.ae (ae_pos_chiSquaredMeasure zero_lt_one)).and
          (Measure.quasiMeasurePreserving_snd.ae
            (ae_pos_chiSquaredMeasure (by linarith))))] with q ⟨hq1, hq2⟩
      have hsum : 0 < q.1.1 + q.1.2 := add_pos hq1 hq2
      exact Prod.ext rfl (by dsimp; rw [mul_right_comm, ← sqrt_mul hsum.le,
        mul_div_cancel₀ q.1.1 hsum.ne'])
    rw [hstep2, hgb, hswap2, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- Exact polar representation of `truncNormCoordLaw K a` (`0 < K`): `L_{K, a}` has the law of
`√R * S * √B` for independent `R ~ (chiSquaredMeasure K)[| Iic a]`, `S ~ rademacherMeasure`, and
`B ~ truncBetaLaw K`. -/
theorem truncNormCoordLaw_eq_polar {K : ℕ} (hK : 0 < K) (a : ℝ) :
    truncNormCoordLaw K a =
      (((chiSquaredMeasure K)[|Iic a]).prod (rademacherMeasure.prod (truncBetaLaw K))).map
        (fun p ↦ √p.1 * p.2.1 * √p.2.2) := by
  have := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg K)
  refine Measure.ext fun E hE ↦ ?_
  rw [truncNormCoordLaw_of_pos hK, Measure.map_apply (by fun_prop) hE,
    cond_apply (measurableSet_truncNormBall K a), stdGaussian_truncNormBall,
    Measure.map_apply (by fun_prop) hE,
    show truncNormBall K a ∩ (fun z : EuclideanSpace ℝ (Fin K) ↦ z ⟨0, hK⟩) ⁻¹' E =
      (fun z : EuclideanSpace ℝ (Fin K) ↦ (‖z‖ ^ 2, z ⟨0, hK⟩)) ⁻¹' (Iic a ×ˢ E) by
      ext z; simp [mem_truncNormBall],
    ← Measure.map_apply (by fun_prop) (measurableSet_Iic.prod hE),
    map_norm_sq_and_proj_stdGaussian_polar hK,
    Measure.map_apply (by fun_prop) (measurableSet_Iic.prod hE),
    show (fun p : ℝ × ℝ × ℝ ↦ (p.1, √p.1 * p.2.1 * √p.2.2)) ⁻¹' (Iic a ×ˢ E) =
      (fun p : ℝ × ℝ × ℝ ↦ √p.1 * p.2.1 * √p.2.2) ⁻¹' E ∩ (Iic a ×ˢ univ) by ext p; simp [and_comm],
    ← Measure.restrict_apply (hE.preimage (by fun_prop)), ← Measure.prod_restrict,
    Measure.restrict_univ, cond, Measure.prod_smul_left, smul_apply, smul_eq_mul,
    cdf_eq_real, ofReal_measureReal]

end TruncNormCoord

/-! ### 2. Mixture Distribution `√(1 - ρ) ε₀ + √ρ L_{K, a}` -/

section TruncGaussianMix

/-- Convex-variance mixture distribution `√(1 - ρ) ε₀ + √ρ L_{K, a}` of an independent standard
normal variable `ε₀ ~ gaussianReal 0 1` and `L_{K, a} ~ truncNormCoordLaw K a`. -/
def truncGaussianMixLaw (K : ℕ) (a ρ : ℝ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (truncNormCoordLaw K a)).map (fun p : ℝ × ℝ ↦ √(1 - ρ) * p.1 + √ρ * p.2)

/-- Unfolding identity for `ProbabilityTheory.truncGaussianMixLaw`. -/
theorem truncGaussianMixLaw_def (K : ℕ) (a ρ : ℝ) : truncGaussianMixLaw K a ρ =
    ((gaussianReal 0 1).prod (truncNormCoordLaw K a)).map
      (fun p : ℝ × ℝ ↦ √(1 - ρ) * p.1 + √ρ * p.2) := by rfl

private lemma sfinite_truncNormCoordLaw (K : ℕ) (a : ℝ) : SFinite (truncNormCoordLaw K a) := by
  by_cases hK : 0 < K
  · rw [truncNormCoordLaw_of_pos hK]; infer_instance
  · rw [Nat.not_lt, Nat.le_zero] at hK; subst hK; rw [truncNormCoordLaw_zero_left]; infer_instance

private lemma truncGaussianMixLaw_eq_conv (K : ℕ) (a ρ : ℝ) : truncGaussianMixLaw K a ρ =
    ((gaussianReal 0 1).map (fun x ↦ √(1 - ρ) * x)) ∗
      ((truncNormCoordLaw K a).map (fun y ↦ √ρ * y)) := by
  have := sfinite_truncNormCoordLaw K a
  rw [truncGaussianMixLaw_def, Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- For `0 < K` and `0 < a`, `truncGaussianMixLaw K a ρ` is a Borel probability measure. -/
theorem isProbabilityMeasure_truncGaussianMixLaw {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (ρ : ℝ) : IsProbabilityMeasure (truncGaussianMixLaw K a ρ) := by
  have := isProbabilityMeasure_truncNormCoordLaw hK ha; rw [truncGaussianMixLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `truncGaussianMixLaw K a ρ` is symmetric around `0`. -/
theorem isNegInvariant_truncGaussianMixLaw (K : ℕ) (a ρ : ℝ) :
    (truncGaussianMixLaw K a ρ).IsNegInvariant := by
  have := sfinite_truncNormCoordLaw K a; have := isNegInvariant_truncNormCoordLaw K a
  refine ⟨?_⟩; rw [Measure.neg_def, truncGaussianMixLaw_def,
    Measure.map_map measurable_neg (by fun_prop)]
  conv_rhs => rw [← gaussianReal_zero_one_map_neg,
    ← Measure.map_neg_eq_self (truncNormCoordLaw K a),
    Measure.map_prod_map _ _ measurable_neg measurable_neg,
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact congrArg (Measure.map · _) (by ext p; simp [Function.comp_apply]; ring)

/-- At `ρ = 0`, `truncGaussianMixLaw K a 0 = gaussianReal 0 1` (`0 < K`, `0 < a`). -/
theorem truncGaussianMixLaw_zero {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    truncGaussianMixLaw K a 0 = gaussianReal 0 1 := by
  have := isProbabilityMeasure_truncNormCoordLaw hK ha
  rw [truncGaussianMixLaw_def, show (fun p : ℝ × ℝ ↦ √(1 - (0 : ℝ)) * p.1 + √(0 : ℝ) * p.2) =
    Prod.fst by ext p; simp, Measure.map_fst_prod, measure_univ, one_smul]

/-- At `ρ = 1`, `truncGaussianMixLaw K a 1 = truncNormCoordLaw K a`. -/
theorem truncGaussianMixLaw_one (K : ℕ) (a : ℝ) :
    truncGaussianMixLaw K a 1 = truncNormCoordLaw K a := by
  have := sfinite_truncNormCoordLaw K a
  rw [truncGaussianMixLaw_def, show (fun p : ℝ × ℝ ↦ √(1 - (1 : ℝ)) * p.1 + √(1 : ℝ) * p.2) =
    Prod.snd by ext p; simp, Measure.map_snd_prod, measure_univ, one_smul]

/-- For `0 < K`, `0 < a`, and `ρ ∈ [0, 1]`, `truncGaussianMixLaw K a ρ` has no atoms. -/
theorem nullSingletonClass_truncGaussianMixLaw {K : ℕ} {a ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : NullSingletonClass (truncGaussianMixLaw K a ρ) := by
  have := isProbabilityMeasure_truncNormCoordLaw hK ha
  have := nullSingletonClass_truncNormCoordLaw hK a
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rcases eq_or_lt_of_le hρ.2 with rfl | hρ1
  · rw [truncGaussianMixLaw_one]; infer_instance
  · have hs : 0 < √(1 - ρ) := sqrt_pos.mpr (sub_pos.mpr hρ1)
    refine ⟨fun x ↦ ?_⟩
    rw [truncGaussianMixLaw_def, Measure.map_apply (by fun_prop) (measurableSet_singleton x),
      Measure.prod_apply_symm ((measurableSet_singleton x).preimage (by fun_prop))]
    have hzero (y : ℝ) : gaussianReal 0 1 ((fun u : ℝ ↦ (u, y)) ⁻¹'
        ((fun p : ℝ × ℝ ↦ √(1 - ρ) * p.1 + √ρ * p.2) ⁻¹' {x})) = 0 := by
      rw [show (fun u : ℝ ↦ (u, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ √(1 - ρ) * p.1 + √ρ * p.2) ⁻¹' {x}) =
        {(x - √ρ * y) / √(1 - ρ)} by ext u; simp only [mem_preimage, mem_singleton_iff]; exact
        ⟨fun h ↦ (eq_div_iff hs.ne').mpr (by linarith),
          fun h ↦ by linarith [(eq_div_iff hs.ne').mp h]⟩, measure_singleton]
    simp_rw [hzero, lintegral_zero]

/-- For `0 < K`, `0 < a`, and `ρ ∈ [0, 1]`, `cdf (truncGaussianMixLaw K a ρ)` is continuous. -/
theorem continuous_cdf_truncGaussianMixLaw {K : ℕ} {a ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : Continuous (cdf (truncGaussianMixLaw K a ρ)) := by
  have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ
  have := nullSingletonClass_truncGaussianMixLaw hK ha hρ; exact Measure.continuous_cdf_of_noAtoms _

private lemma map_sqrt_mul_gaussianReal {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).map (fun x ↦ √t * x) = gaussianReal 0 (NNReal.mk t ht) := by
  rw [gaussianReal_map_const_mul]; simp only [mul_zero, mul_one]
  exact congrArg (gaussianReal 0) (NNReal.coe_injective (sq_sqrt ht))

/-- For `0 < K`, `0 < a`, and `ρ < 1`, `cdf (truncGaussianMixLaw K a ρ)` is strictly increasing on
all of `ℝ`. -/
theorem strictMono_cdf_truncGaussianMixLaw_of_lt_one {K : ℕ} {a ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hρ : ρ < 1) : StrictMono (cdf (truncGaussianMixLaw K a ρ)) := by
  have := isProbabilityMeasure_truncNormCoordLaw hK ha; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  let v : ℝ≥0 := NNReal.mk (1 - ρ) h1ρ.le
  have hv : v ≠ 0 := fun h ↦ by have := congrArg NNReal.toReal h; dsimp [v] at this; linarith
  have hcdf_eq (x : ℝ) : cdf (truncGaussianMixLaw K a ρ) x =
      ∫ y, cdf (gaussianReal 0 v) (x - √ρ * y) ∂truncNormCoordLaw K a := by
    have : IsProbabilityMeasure ((truncNormCoordLaw K a).map (fun y ↦ √ρ * y)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_const.mul measurable_id).aemeasurable).mpr
        inferInstance
    rw [truncGaussianMixLaw_eq_conv, map_sqrt_mul_gaussianReal h1ρ.le, Measure.conv_comm,
      Measure.cdf_conv]
    exact integral_map (by fun_prop)
      (((monotone_cdf _).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  intro x₁ x₂ hx; rw [hcdf_eq x₁, hcdf_eq x₂]
  have hint (x : ℝ) : Integrable (fun y ↦ cdf (gaussianReal 0 v) (x - √ρ * y))
      (truncNormCoordLaw K a) := Integrable.of_bound (((monotone_cdf _).measurable.comp
      (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable) 1
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  have hlt (y : ℝ) : cdf (gaussianReal 0 v) (x₁ - √ρ * y) < cdf (gaussianReal 0 v) (x₂ - √ρ * y) :=
    strictMono_cdf_gaussianReal 0 hv (by linarith)
  have hsupp : Function.support (fun y ↦ cdf (gaussianReal 0 v) (x₂ - √ρ * y) -
      cdf (gaussianReal 0 v) (x₁ - √ρ * y)) = univ :=
    eq_univ_of_forall fun y ↦ (sub_pos.mpr (hlt y)).ne'
  have hpos : 0 < ∫ y, (cdf (gaussianReal 0 v) (x₂ - √ρ * y) -
      cdf (gaussianReal 0 v) (x₁ - √ρ * y)) ∂truncNormCoordLaw K a := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ sub_nonneg.mpr (hlt y).le)
      ((hint x₂).sub (hint x₁)), hsupp, measure_univ]; exact zero_lt_one
  rw [integral_sub (hint x₂) (hint x₁)] at hpos; linarith

/-- For `0 < K`, `0 < a`, and `ρ ∈ [0, 1]`, `cdf (truncGaussianMixLaw K a ρ)` is strictly
increasing on `cdf (truncGaussianMixLaw K a ρ) ⁻¹' Set.Ioo 0 1`. -/
theorem strictMonoOn_cdf_truncGaussianMixLaw {K : ℕ} {a ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : StrictMonoOn (cdf (truncGaussianMixLaw K a ρ))
      (cdf (truncGaussianMixLaw K a ρ) ⁻¹' Ioo 0 1) := by
  rcases eq_or_lt_of_le hρ.2 with rfl | hρ1
  · rw [truncGaussianMixLaw_one]; refine (strictMonoOn_cdf_truncNormCoordLaw hK ha).mono fun x hx ↦
      ⟨by by_contra h; linarith [hx.1, cdf_truncNormCoordLaw_eq_zero_of_le hK ha (le_of_not_ge h)],
       by by_contra h; linarith [hx.2, cdf_truncNormCoordLaw_eq_one_of_le hK ha (le_of_not_ge h)]⟩
  · exact (strictMono_cdf_truncGaussianMixLaw_of_lt_one hK ha hρ1).strictMonoOn _

/-- Weak continuity of `ρ ↦ (truncGaussianMixLaw K a ρ).toProbabilityMeasure` on `Set.Icc 0 1`. -/
theorem continuousOn_truncGaussianMixLaw_toProbabilityMeasure {K : ℕ} {a : ℝ} (hK : 0 < K)
    (ha : 0 < a) : ContinuousOn (fun ρ ↦
      have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ
      (truncGaussianMixLaw K a ρ).toProbabilityMeasure) (Icc 0 1) := by
  have := isProbabilityMeasure_truncNormCoordLaw hK ha
  intro ρ₀ _; rw [ContinuousWithinAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hrew (ρ : ℝ) : ∫ x, f x ∂((have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ
        (truncGaussianMixLaw K a ρ).toProbabilityMeasure) : Measure ℝ) =
      ∫ p : ℝ × ℝ, f (√(1 - ρ) * p.1 + √ρ * p.2)
        ∂((gaussianReal 0 1).prod (truncNormCoordLaw K a)) := by
    simp only [Measure.coe_toProbabilityMeasure]
    rw [truncGaussianMixLaw_def, integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  simp_rw [hrew]; exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (Eventually.of_forall fun ρ ↦ (f.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun ρ ↦ ae_of_all _ fun p ↦ f.norm_coe_le_norm _)
    (integrable_const _) (ae_of_all _ fun p ↦ Continuous.continuousWithinAt (by fun_prop))

/-- Pointwise convergence of `cdf (truncGaussianMixLaw K a (ρ i)) x` whenever `ρ i → ρ₀ ∈ [0, 1]`.
-/
theorem tendsto_cdf_truncGaussianMixLaw {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a)
    {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} {ρ₀ : ℝ}
    (hρ_mem : ∀ᶠ i in l, ρ i ∈ Icc (0 : ℝ) 1) (hρ₀ : ρ₀ ∈ Icc (0 : ℝ) 1)
    (hρ : Tendsto ρ l (𝓝 ρ₀)) (x : ℝ) :
    Tendsto (fun i ↦ cdf (truncGaussianMixLaw K a (ρ i)) x) l
      (𝓝 (cdf (truncGaussianMixLaw K a ρ₀) x)) := by
  have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ₀
  have hlim : Tendsto (fun i ↦ have := isProbabilityMeasure_truncGaussianMixLaw hK ha (ρ i)
      (truncGaussianMixLaw K a (ρ i)).toProbabilityMeasure) l
      (𝓝 (truncGaussianMixLaw K a ρ₀).toProbabilityMeasure) :=
    (continuousOn_truncGaussianMixLaw_toProbabilityMeasure hK ha ρ₀ hρ₀).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ hρ_mem)
  simpa only [Measure.coe_toProbabilityMeasure] using
    ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hlim
      (continuous_cdf_truncGaussianMixLaw hK ha hρ₀).continuousAt

end TruncGaussianMix

/-! ### 3. Conditional Gaussian Decomposition -/

section ConditionalDecomposition

private lemma map_cond_eq_cond_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {B : Set β} (hB : MeasurableSet B) :
    (μ[|f ⁻¹' B]).map f = (μ.map f)[|B] := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hf hs, cond_apply hB, Measure.map_apply hf hB,
    Measure.map_apply hf (hB.inter hs), Set.preimage_inter, cond_apply (hB.preimage hf)]

private lemma cond_prod_norm_sq_le {K : ℕ} {a : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (ν.prod (stdGaussian (EuclideanSpace ℝ (Fin K))))[|{p | ‖p.2‖ ^ 2 ≤ a}] =
      ν.prod ((stdGaussian (EuclideanSpace ℝ (Fin K)))[|truncNormBall K a]) := by
  rw [show {p : ℝ × EuclideanSpace ℝ (Fin K) | ‖p.2‖ ^ 2 ≤ a} = univ ×ˢ truncNormBall K a by
    ext p; simp [mem_truncNormBall], cond, Measure.prod_prod, measure_univ, one_mul,
    ← Measure.prod_restrict, Measure.restrict_univ, cond, Measure.prod_smul_right]

private lemma measurableSet_norm_sq_le (K : ℕ) (a : ℝ) :
    MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin K) | ‖p.2‖ ^ 2 ≤ a} :=
  (isClosed_le ((continuous_norm.comp continuous_snd).pow 2) continuous_const).measurableSet

/-- If `μ : Measure (ℝ × EuclideanSpace ℝ (Fin K))` is the pushforward of independent
`E ~ gaussianReal 0 (NNReal.mk (1 - ‖r‖ ^ 2) _)` and `Z ~ stdGaussian (EuclideanSpace ℝ (Fin K))`
along `(e, z) ↦ (e + ⟪r, z⟫, z)`, then conditioning on `‖p.2‖ ^ 2 ≤ a` yields first-coordinate law
`truncGaussianMixLaw K a (‖r‖ ^ 2)`. -/
theorem map_fst_cond_norm_sq_le_eq_truncGaussianMixLaw {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a)
    {r : EuclideanSpace ℝ (Fin K)} (hr : ‖r‖ ^ 2 ≤ 1)
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin K))}
    (hμ : μ = ((gaussianReal 0 (NNReal.mk (1 - ‖r‖ ^ 2) (sub_nonneg.mpr hr))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin K)))).map
      (fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦ (p.1 + ⟪r, p.2⟫, p.2))) :
    (μ[|{p | ‖p.2‖ ^ 2 ≤ a}]).map Prod.fst = truncGaussianMixLaw K a (‖r‖ ^ 2) := by
  let g : ℝ × EuclideanSpace ℝ (Fin K) → ℝ × EuclideanSpace ℝ (Fin K) :=
    fun p ↦ (p.1 + ⟪r, p.2⟫, p.2)
  have := cond_isProbabilityMeasure (stdGaussian_truncNormBall_pos hK ha).ne'
  have := isProbabilityMeasure_truncNormCoordLaw hK ha
  rw [hμ, ← map_cond_eq_cond_map _ (by fun_prop) (measurableSet_norm_sq_le K a),
    show g ⁻¹' {p | ‖p.2‖ ^ 2 ≤ a} = {p | ‖p.2‖ ^ 2 ≤ a} from rfl, cond_prod_norm_sq_le,
    Measure.map_map measurable_fst (by fun_prop), truncGaussianMixLaw_def,
    show (Prod.fst ∘ g) = (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
      Prod.map id (fun z : EuclideanSpace ℝ (Fin K) ↦ ⟪r, z⟫) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), ← map_prod_right _ _ (by fun_prop),
    map_inner_cond_truncNormBall_eq_map_mul hK r, ← map_sqrt_mul_gaussianReal (sub_nonneg.mpr hr),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- Under `U = E + ⟪r, Z⟫`, conditioning on `‖Z‖ ^ 2 ≤ a` leaves the residual `p.1 - ⟪r, p.2⟫`
distributed as `gaussianReal 0 (NNReal.mk (1 - ‖r‖ ^ 2) _)`. -/
theorem map_residual_cond_norm_sq_le_eq_gaussianReal {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a)
    {r : EuclideanSpace ℝ (Fin K)} (hr : ‖r‖ ^ 2 ≤ 1)
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin K))}
    (hμ : μ = ((gaussianReal 0 (NNReal.mk (1 - ‖r‖ ^ 2) (sub_nonneg.mpr hr))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin K)))).map
      (fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦ (p.1 + ⟪r, p.2⟫, p.2))) :
    (μ[|{p | ‖p.2‖ ^ 2 ≤ a}]).map (fun p ↦ p.1 - ⟪r, p.2⟫) =
      gaussianReal 0 (NNReal.mk (1 - ‖r‖ ^ 2) (sub_nonneg.mpr hr)) := by
  let g : ℝ × EuclideanSpace ℝ (Fin K) → ℝ × EuclideanSpace ℝ (Fin K) :=
    fun p ↦ (p.1 + ⟪r, p.2⟫, p.2)
  have := cond_isProbabilityMeasure (stdGaussian_truncNormBall_pos hK ha).ne'
  rw [hμ, ← map_cond_eq_cond_map _ (by fun_prop) (measurableSet_norm_sq_le K a),
    show g ⁻¹' {p | ‖p.2‖ ^ 2 ≤ a} = {p | ‖p.2‖ ^ 2 ≤ a} from rfl, cond_prod_norm_sq_le,
    Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦ p.1 - ⟪r, p.2⟫) ∘ g) = Prod.fst by
      ext p; simp [g],
    Measure.map_fst_prod, measure_univ, one_smul]

/-- Block covariance matrix on `Option (Fin K)` with `(none, none)` entry `1`, cross-covariance
vector `r`, and identity bottom-right block `I_K`. -/
def truncBlockCovMatrix {K : ℕ} (r : EuclideanSpace ℝ (Fin K)) :
    Matrix (Option (Fin K)) (Option (Fin K)) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | none, none => 1 | none, some k => r k | some k, none => r k
    | some k, some l => if k = l then 1 else 0

/-- Unfolding identity for `ProbabilityTheory.truncBlockCovMatrix`. -/
theorem truncBlockCovMatrix_def {K : ℕ} (r : EuclideanSpace ℝ (Fin K)) :
    truncBlockCovMatrix r = Matrix.of fun i j ↦ match i, j with
      | none, none => 1 | none, some k => r k | some k, none => r k
      | some k, some l => if k = l then 1 else 0 := by rfl

/-- The `(none, none)` entry of `truncBlockCovMatrix r` equals `1`. -/
@[simp, grind =] theorem truncBlockCovMatrix_none_none {K : ℕ} (r : EuclideanSpace ℝ (Fin K)) :
    truncBlockCovMatrix r none none = 1 := by rfl

/-- The `(none, some k)` entry of `truncBlockCovMatrix r` equals `r k`. -/
@[simp, grind =] theorem truncBlockCovMatrix_none_some {K : ℕ} (r : EuclideanSpace ℝ (Fin K))
    (k : Fin K) : truncBlockCovMatrix r none (some k) = r k := by rfl

/-- The `(some k, none)` entry of `truncBlockCovMatrix r` equals `r k`. -/
@[simp, grind =] theorem truncBlockCovMatrix_some_none {K : ℕ} (r : EuclideanSpace ℝ (Fin K))
    (k : Fin K) : truncBlockCovMatrix r (some k) none = r k := by rfl

/-- The `(some k, some l)` entry of `truncBlockCovMatrix r` is the Kronecker delta. -/
@[simp, grind =] theorem truncBlockCovMatrix_some_some {K : ℕ} (r : EuclideanSpace ℝ (Fin K))
    (k l : Fin K) : truncBlockCovMatrix r (some k) (some l) = if k = l then 1 else 0 := by rfl

/-- `truncBlockCovMatrix r` is positive semidefinite if and only if `‖r‖ ^ 2 ≤ 1`. -/
theorem posSemidef_truncBlockCovMatrix_iff {K : ℕ} (r : EuclideanSpace ℝ (Fin K)) :
    (truncBlockCovMatrix r).PosSemidef ↔ ‖r‖ ^ 2 ≤ 1 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (truncBlockCovMatrix r).IsHermitian := by
    ext i j; cases i <;> cases j <;> simp [truncBlockCovMatrix_def, eq_comm]
  have hquad (x : Option (Fin K) → ℝ) : star x ⬝ᵥ (truncBlockCovMatrix r).mulVec x =
      (1 - ‖r‖ ^ 2) * (x none) ^ 2 + ∑ k : Fin K, (x none * r k + x (some k)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, Matrix.mulVec, Fintype.sum_option,
      star_trivial, truncBlockCovMatrix_none_none, truncBlockCovMatrix_none_some,
      truncBlockCovMatrix_some_none, truncBlockCovMatrix_some_some, one_mul]
    simp_rw [show ∀ k : Fin K, ∑ l : Fin K, (if k = l then (1 : ℝ) else 0) * x (some l) =
      x (some k) from fun k ↦ by simp [ite_mul]]
    have hexp : ∑ k : Fin K, (x none * r k + x (some k)) ^ 2 = (x none) ^ 2 * ∑ k, (r k) ^ 2 +
        2 * x none * ∑ k, r k * x (some k) + ∑ k, (x (some k)) ^ 2 := by
      simp_rw [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 2
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmul : ∑ k : Fin K, x (some k) * (r k * x none + x (some k)) =
        x none * ∑ k, r k * x (some k) + ∑ k, (x (some k)) ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]; exact congrArg₂ (· + ·)
        (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ (sq _).symm)
    rw [hexp, hmul]; ring
  refine ⟨fun ⟨_, hq⟩ ↦ ?_, fun hr ↦ ⟨hH, fun x ↦ by
    rw [hquad]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩⟩
  have h1 := hq (fun i ↦ match i with | none => 1 | some k => -r k)
  rw [hquad] at h1; simp only [one_pow, mul_one, one_mul, add_neg_cancel, zero_pow two_ne_zero,
    Finset.sum_const_zero, add_zero] at h1; linarith

private lemma multivariateGaussian_truncBlockCovMatrix_eq_map {K : ℕ}
    {r : EuclideanSpace ℝ (Fin K)} (hr : ‖r‖ ^ 2 ≤ 1) :
    (multivariateGaussian 0 (truncBlockCovMatrix r)).map
        (fun w : EuclideanSpace ℝ (Option (Fin K)) ↦
          (w none, WithLp.toLp 2 (fun j : Fin K ↦ w (some j)))) =
      ((gaussianReal 0 (NNReal.mk (1 - ‖r‖ ^ 2) (sub_nonneg.mpr hr))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin K)))).map
        (fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦ (p.1 + ⟪r, p.2⟫, p.2)) := by
  let L : Matrix (Option (Fin K)) (Option (Fin K)) ℝ := Matrix.of fun i j ↦ match i, j with
    | none, none => √(1 - ‖r‖ ^ 2) | none, some k => r k | some _, none => 0
    | some k, some l => if k = l then 1 else 0
  have hcov : L * (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℝ) * L.transpose =
      truncBlockCovMatrix r := by
    ext i j
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option]
    cases i <;> cases j
    · simp only [L, Matrix.of_apply, truncBlockCovMatrix_none_none]
      have hsq : ∑ k : Fin K, r k * r k = ‖r‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      rw [hsq, ← sq, sq_sqrt (sub_nonneg.mpr hr)]; ring
    · simp [L, truncBlockCovMatrix_none_some]
    · simp [L, truncBlockCovMatrix_some_none]
    · simp [L, truncBlockCovMatrix_some_some]
  have hm_elim : Measurable (fun p : ℝ × (Fin K → ℝ) ↦ Option.elim' p.1 p.2) :=
    measurable_pi_iff.mpr fun i ↦ by
      cases i <;> [exact measurable_fst; exact (measurable_pi_apply _).comp measurable_snd]
  have hm_lift : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦
      WithLp.toLp 2 (Option.elim' p.1 (fun j ↦ p.2 j))) :=
    (MeasurableEquiv.toLp 2 (Option (Fin K) → ℝ)).measurable.comp (hm_elim.comp
      (measurable_fst.prodMk ((MeasurableEquiv.toLp 2 (Fin K → ℝ)).symm.measurable.comp
        measurable_snd)))
  have hstd : multivariateGaussian (0 : EuclideanSpace ℝ (Option (Fin K))) 1 =
      ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin K)))).map
        (fun p ↦ WithLp.toLp 2 (Option.elim' p.1 (fun j ↦ p.2 j))) := by
    rw [multivariateGaussian_one_eq_map_pi, ← map_pi_eq_stdGaussian,
      map_prod_right _ _ (by fun_prop), Measure.map_map hm_lift (by fun_prop)]
    simp only [PiLp.zero_apply]
    have hopt' : Measure.pi (fun _ : Option (Fin K) ↦ (gaussianReal 0 1 : Measure ℝ)) =
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1)).map
          (fun p : ℝ × (Fin K → ℝ) ↦ Option.elim' p.1 p.2) := by
      rw [← MeasureTheory.Measure.pi_map_piOptionEquivProd
          (fun _ : Option (Fin K) ↦ (gaussianReal 0 1 : Measure ℝ)), ← Measure.prod_swap,
        Measure.map_map (MeasurableEquiv.piOptionEquivProd _).symm.measurable measurable_swap]
      exact congrArg (Measure.map · _) (by funext p i; cases i <;> rfl)
    rw [hopt', Measure.map_map (by fun_prop) hm_elim]
    exact congrArg (Measure.map · _) (by funext p; ext i; cases i <;> rfl)
  rw [← show (multivariateGaussian (0 : EuclideanSpace ℝ (Option (Fin K))) 1).map
      (fun w ↦ L.toEuclideanLin w + 0) = multivariateGaussian 0 (truncBlockCovMatrix r) by
      rw [map_affine_multivariateGaussian _ Matrix.PosSemidef.one L 0, hcov, map_zero, add_zero],
    hstd, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) hm_lift,
    ← map_sqrt_mul_gaussianReal (sub_nonneg.mpr hr), map_prod_left _ _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (Measure.map · _) ?_; funext ⟨e, z⟩; refine Prod.ext ?_ ?_
  · simp only [Function.comp_apply, add_zero, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_option, L, Matrix.of_apply, Option.elim'_none, Option.elim'_some,
      Prod.map_apply, id_eq]
    congr 1; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  · ext j; simp [Function.comp_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_option, L]

/-- Conditional Gaussian decomposition for `multivariateGaussian 0 (truncBlockCovMatrix r)` on
`EuclideanSpace ℝ (Option (Fin K))`: conditioning on `∑ j, (w (some j)) ^ 2 ≤ a` yields
`w none ~ truncGaussianMixLaw K a (‖r‖ ^ 2)`. -/
theorem map_eval_none_cond_multivariateGaussian_eq_truncGaussianMixLaw {K : ℕ} {a : ℝ}
    (hK : 0 < K) (ha : 0 < a) {r : EuclideanSpace ℝ (Fin K)} (hr : ‖r‖ ^ 2 ≤ 1) :
    ((multivariateGaussian 0 (truncBlockCovMatrix r))[|
        {w | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a}]).map (fun w ↦ w none) =
      truncGaussianMixLaw K a (‖r‖ ^ 2) := by
  let Φ : EuclideanSpace ℝ (Option (Fin K)) → ℝ × EuclideanSpace ℝ (Fin K) :=
    fun w ↦ (w none, WithLp.toLp 2 (fun j : Fin K ↦ w (some j)))
  rw [show (fun w : EuclideanSpace ℝ (Option (Fin K)) ↦ w none) = Prod.fst ∘ Φ from rfl,
    ← Measure.map_map measurable_fst (by fun_prop),
    show {w : EuclideanSpace ℝ (Option (Fin K)) | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a} =
      Φ ⁻¹' {p | ‖p.2‖ ^ 2 ≤ a} by ext w; simp [Φ, EuclideanSpace.real_norm_sq_eq],
    map_cond_eq_cond_map _ (by fun_prop) (measurableSet_norm_sq_le K a)]
  exact map_fst_cond_norm_sq_le_eq_truncGaussianMixLaw hK ha hr
    (multivariateGaussian_truncBlockCovMatrix_eq_map hr)

/-- Conditional residual Gaussian law for `multivariateGaussian 0 (truncBlockCovMatrix r)`:
conditioning on `∑ j, (w (some j)) ^ 2 ≤ a` yields
`w none - ∑ j, r j * w (some j) ~ gaussianReal 0 (NNReal.mk (1 - ‖r‖ ^ 2) _)`. -/
theorem map_residual_cond_multivariateGaussian_eq_gaussianReal {K : ℕ} {a : ℝ}
    (hK : 0 < K) (ha : 0 < a) {r : EuclideanSpace ℝ (Fin K)} (hr : ‖r‖ ^ 2 ≤ 1) :
    ((multivariateGaussian 0 (truncBlockCovMatrix r))[|
        {w | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a}]).map
        (fun w ↦ w none - ∑ j : Fin K, r j * w (some j)) =
      gaussianReal 0 (NNReal.mk (1 - ‖r‖ ^ 2) (sub_nonneg.mpr hr)) := by
  let Φ : EuclideanSpace ℝ (Option (Fin K)) → ℝ × EuclideanSpace ℝ (Fin K) :=
    fun w ↦ (w none, WithLp.toLp 2 (fun j : Fin K ↦ w (some j)))
  rw [show (fun w : EuclideanSpace ℝ (Option (Fin K)) ↦ w none - ∑ j : Fin K, r j * w (some j)) =
      (fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦ p.1 - ⟪r, p.2⟫) ∘ Φ by
      funext w; simp only [Function.comp_apply, Φ, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm],
    ← Measure.map_map (by fun_prop) (by fun_prop),
    show {w : EuclideanSpace ℝ (Option (Fin K)) | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a} =
      Φ ⁻¹' {p | ‖p.2‖ ^ 2 ≤ a} by ext w; simp [Φ, EuclideanSpace.real_norm_sq_eq],
    map_cond_eq_cond_map _ (by fun_prop) (measurableSet_norm_sq_le K a)]
  exact map_residual_cond_norm_sq_le_eq_gaussianReal hK ha hr
    (multivariateGaussian_truncBlockCovMatrix_eq_map hr)

end ConditionalDecomposition

end ProbabilityTheory
