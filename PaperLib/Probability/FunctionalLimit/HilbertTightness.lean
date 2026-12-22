/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Tightness, Prokhorov–Bosq Weak Convergence, and Empirical Nuclear LLN in Hilbert Spaces

This module develops tightness characterizations, weak convergence via one-dimensional
projections, Gaussian trace-class continuity, and the strong law of large numbers for empirical
covariance operators in nuclear norm on separable real Hilbert spaces:

1. **Suquet–Bosq tightness characterization**:
   `MeasureTheory.isTightMeasureSet_hilbert_iff_of_hilbertBasis` and its `ℕ`-indexed
   specialization `MeasureTheory.isTightMeasureSet_hilbert_iff_nat`, together with the
   finite-projection Parseval identity `MeasureTheory.hilbertBasis_sub_proj_norm_sq` and an
   explicit incomplete-orthonormal counterexample
   `MeasureTheory.exists_incomplete_orthonormal_not_isTightMeasureSet_l2Nat`.
2. **Second-moment tightness criterion**:
   `MeasureTheory.isTightMeasureSet_hilbert_of_secondMoment_and_tail` reduces tightness to uniform
   bounds on `∫ ‖x‖ ^ 2 ∂μ` and tail projection second moments.
3. **Lévy and Prokhorov–Bosq weak convergence**:
   `MeasureTheory.tendsto_probabilityMeasure_hilbert_of_isTightMeasureSet_of_tendsto_charFun`,
   `MeasureTheory.tendsto_probabilityMeasure_hilbert_of_isTightMeasureSet_of_tendsto_inner`, and
   `MeasureTheory.tendstoInDistribution_hilbert_of_isTightMeasureSet`.
4. **Continuity of Hilbert-space Gaussian laws**:
   `ProbabilityTheory.tendsto_hilbertGaussian_of_tendsto_nuclear` proves weak convergence of
   `hilbertGaussian (m n) (C n).toContinuousLinearMap` from convergence of means in `H` and
   positive covariances in `TauCeti.NuclearOperator ℝ H H`.
5. **Empirical covariance strong law in nuclear norm**:
   `ProbabilityTheory.empiricalCovarianceNuclear` and
   `ProbabilityTheory.tendsto_empiricalCovariance_nuclear` establish almost-sure convergence of
   centered sample covariance operators in projective nuclear norm to
   `centeredCovarianceOperator (P.map (X 0))`.

## Main declarations

- `MeasureTheory.hilbertBasis_sub_proj_norm_sq`,
  `MeasureTheory.isTightMeasureSet_hilbert_iff_of_hilbertBasis`,
  `MeasureTheory.isTightMeasureSet_hilbert_iff_nat`,
  `MeasureTheory.exists_incomplete_orthonormal_not_isTightMeasureSet_l2Nat`.
- `MeasureTheory.isTightMeasureSet_hilbert_of_secondMoment_and_tail`.
- `MeasureTheory.tendsto_probabilityMeasure_hilbert_of_isTightMeasureSet_of_tendsto_charFun`,
  `MeasureTheory.tendsto_probabilityMeasure_hilbert_of_isTightMeasureSet_of_tendsto_inner`,
  `MeasureTheory.tendstoInDistribution_hilbert_of_isTightMeasureSet`.
- `ProbabilityTheory.tendsto_hilbertGaussian_of_tendsto_nuclear`.
- `ProbabilityTheory.empiricalCovarianceNuclear`,
  `ProbabilityTheory.empiricalCovarianceNuclear_def`,
  `ProbabilityTheory.toContinuousLinearMap_empiricalCovarianceNuclear_apply`,
  `ProbabilityTheory.empiricalCovarianceNuclear_eq_sub`,
  `ProbabilityTheory.tendsto_empiricalCovariance_nuclear`.

## References

* Siegfried Hörmann, Thomas Kuenzer, Gregory Rice, *Estimating the conditional distribution in
  functional regression problems*, arXiv:2105.01412 (2021) (source licensed under CC BY 4.0).
-/

public section

open BoundedContinuousFunction Complex Filter Finset InnerProductSpace MeasureTheory
  ProbabilityTheory
open scoped ENNReal Function NNReal RealInnerProductSpace Topology lp

namespace MeasureTheory

/-! ### 1. Finite-dimensional projection identity and Suquet–Bosq tightness -/

section HilbertBasisProj

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def basisProjCLM (b : HilbertBasis ι ℝ H) (s : Finset ι) : H →L[ℝ] H :=
  ∑ i ∈ s, (innerSL ℝ (b i)).smulRight (b i)

private noncomputable def basisTailCLM (b : HilbertBasis ι ℝ H) (s : Finset ι) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - basisProjCLM b s

private lemma basisProjCLM_apply (b : HilbertBasis ι ℝ H) (s : Finset ι) (x : H) :
    basisProjCLM b s x = ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i := by
  simp [basisProjCLM]

private lemma basisTailCLM_apply (b : HilbertBasis ι ℝ H) (s : Finset ι) (x : H) :
    basisTailCLM b s x = x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i := by
  simp [basisTailCLM, basisProjCLM_apply]

private lemma inner_basisProjCLM_of_mem (b : HilbertBasis ι ℝ H) {s : Finset ι} {j : ι}
    (hj : j ∈ s) (x : H) : ⟪b j, basisProjCLM b s x⟫_ℝ = ⟪b j, x⟫_ℝ := by
  rw [basisProjCLM_apply, inner_sum]
  simp_rw [inner_smul_right]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [b.orthonormal.2 hij.symm])
    (fun h ↦ (h hj).elim)]
  simp [b.orthonormal.1 j]

private lemma inner_basisTailCLM_of_mem (b : HilbertBasis ι ℝ H) {s : Finset ι} {j : ι}
    (hj : j ∈ s) (x : H) : ⟪b j, basisTailCLM b s x⟫_ℝ = 0 := by
  simp [basisTailCLM, inner_sub_right, inner_basisProjCLM_of_mem b hj]

/-- **Pythagorean–Parseval norm identity for finite orthogonal projections.** Along any
`HilbertBasis` `b` and finite subset `s : Finset ι`,
`‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ⟪b i, x⟫_ℝ ^ 2`. -/
theorem hilbertBasis_sub_proj_norm_sq (b : HilbertBasis ι ℝ H) (s : Finset ι) (x : H) :
    ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ⟪b i, x⟫_ℝ ^ 2 := by
  have horth : ⟪basisProjCLM b s x, basisTailCLM b s x⟫_ℝ = 0 := by
    rw [basisProjCLM_apply, sum_inner]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, inner_basisTailCLM_of_mem b hi, mul_zero]
  have hP_sq : ‖basisProjCLM b s x‖ ^ 2 = ∑ i ∈ s, ⟪b i, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, basisProjCLM_apply, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, ← basisProjCLM_apply,
      inner_basisProjCLM_of_mem b hi, sq]
  have hpyth := @norm_add_sq_real H _ _ (basisProjCLM b s x) (basisTailCLM b s x)
  rw [show basisProjCLM b s x + basisTailCLM b s x = x by simp [basisTailCLM],
    horth, hP_sq] at hpyth
  rw [← basisTailCLM_apply]
  linarith

private lemma norm_basisTailCLM_le (b : HilbertBasis ι ℝ H) (s : Finset ι) (x : H) :
    ‖basisTailCLM b s x‖ ≤ ‖x‖ := by
  have hsq : ‖basisTailCLM b s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [basisTailCLM_apply, hilbertBasis_sub_proj_norm_sq]
    linarith [Finset.sum_nonneg (s := s) fun i _ ↦ sq_nonneg ⟪b i, x⟫_ℝ]
  nlinarith [norm_nonneg (basisTailCLM b s x), norm_nonneg x]

private lemma norm_basisTailCLM_mono (b : HilbertBasis ι ℝ H) {s t : Finset ι} (hst : s ⊆ t)
    (x : H) : ‖basisTailCLM b t x‖ ≤ ‖basisTailCLM b s x‖ := by
  have hsq : ‖basisTailCLM b t x‖ ^ 2 ≤ ‖basisTailCLM b s x‖ ^ 2 := by
    simp only [basisTailCLM_apply, hilbertBasis_sub_proj_norm_sq]
    have hsum : ∑ i ∈ s, ⟪b i, x⟫_ℝ ^ 2 ≤ ∑ i ∈ t, ⟪b i, x⟫_ℝ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ sq_nonneg _
    linarith
  nlinarith [norm_nonneg (basisTailCLM b t x), norm_nonneg (basisTailCLM b s x)]

private lemma norm_basisProjCLM_le (b : HilbertBasis ι ℝ H) (s : Finset ι) (x : H) :
    ‖basisProjCLM b s x‖ ≤ ‖x‖ := by
  have horth : ⟪basisProjCLM b s x, basisTailCLM b s x⟫_ℝ = 0 := by
    rw [basisProjCLM_apply, sum_inner]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, inner_basisTailCLM_of_mem b hi, mul_zero]
  have hpyth := @norm_add_sq_real H _ _ (basisProjCLM b s x) (basisTailCLM b s x)
  rw [show basisProjCLM b s x + basisTailCLM b s x = x by simp [basisTailCLM], horth] at hpyth
  have hsq : ‖basisProjCLM b s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [sq_nonneg ‖basisTailCLM b s x‖]
  nlinarith [norm_nonneg (basisProjCLM b s x), norm_nonneg x]

private lemma tendsto_norm_basisTailCLM (b : HilbertBasis ι ℝ H) (x : H) :
    Tendsto (fun s : Finset ι ↦ ‖basisTailCLM b s x‖) atTop (𝓝 0) := by
  have hrepr : HasSum (fun i : ι ↦ ⟪b i, x⟫_ℝ • b i) x :=
    (b.hasSum_repr x).congr_fun fun i ↦ by rw [b.repr_apply_apply]
  rw [HasSum, SummationFilter.unconditional_filter] at hrepr
  have hQ := (tendsto_const_nhds (x := x)).sub
    (by simpa only [basisProjCLM_apply] using hrepr :
      Tendsto (fun s ↦ basisProjCLM b s x) atTop (𝓝 x))
  rw [sub_self] at hQ
  simpa only [basisTailCLM, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, norm_zero] using hQ.norm

end HilbertBasisProj

section SuquetTightness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H]

/-- **Suquet–Bosq tightness characterization in Hilbert spaces.** A family `S` of measures on
a complete real Hilbert space `H` is tight if and only if for every `ε > 0` there is a radius
`R > 0` with `μ {x | R < ‖x‖} ≤ ENNReal.ofReal ε` uniformly for `μ ∈ S`, and for every `δ > 0`
and `ε > 0` there is a finite subset `s : Finset ι` of an arbitrary Hilbert basis `b` such that
`μ {x | δ < ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖} ≤ ENNReal.ofReal ε` uniformly for `μ ∈ S`. -/
theorem isTightMeasureSet_hilbert_iff_of_hilbertBasis
    {ι : Type*} (b : HilbertBasis ι ℝ H) (S : Set (Measure H)) :
    IsTightMeasureSet S ↔
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ μ ∈ S, μ {x : H | R < ‖x‖} ≤ ENNReal.ofReal ε) ∧
      (∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ s : Finset ι,
        ∀ μ ∈ S, μ {x : H | δ < ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖} ≤ ENNReal.ofReal ε) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  refine ⟨fun hTight ↦ ⟨fun ε hε ↦ ?_, fun δ hδ ε hε ↦ ?_⟩, fun ⟨hBall, hTail⟩ ε hε ↦ ?_⟩
  · obtain ⟨K, hK, hK_meas⟩ := hTight (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨R, hR_pos, hK_sub⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : H)
    refine ⟨R, hR_pos, fun μ hμ ↦ (measure_mono fun x hx ↦ ?_).trans (hK_meas μ hμ)⟩
    intro hxK
    have hx_ball := hK_sub hxK
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
    exact not_le.mpr hx hx_ball
  · obtain ⟨K, hK, hK_meas⟩ := hTight (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    rcases K.eq_empty_or_nonempty with rfl | _
    · refine ⟨∅, fun μ hμ ↦ (measure_mono ?_).trans (hK_meas μ hμ)⟩
      simp
    have hcov : K ⊆ ⋃ y ∈ K, Metric.ball y (δ / 2) := fun x hx ↦
      Set.mem_biUnion hx (Metric.mem_ball_self (half_pos hδ))
    obtain ⟨F_set, _, hF_fin, hF_cov⟩ := hK.elim_finite_subcover_image
      (fun y _ ↦ Metric.isOpen_ball) hcov
    let F : Finset H := hF_fin.toFinset
    have hF_choice : ∀ y ∈ F, ∃ s : Finset ι, ‖basisTailCLM b s y‖ < δ / 2 := fun y _ ↦
      ((tendsto_norm_basisTailCLM b y).eventually (gt_mem_nhds (half_pos hδ))).exists
    choose s_of hs_of using hF_choice
    let s : Finset ι := F.attach.biUnion fun y ↦ s_of y.val y.property
    refine ⟨s, fun μ hμ ↦ (measure_mono fun x hx ↦ ?_).trans (hK_meas μ hμ)⟩
    intro hxK
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF_cov hxK)
    have hyF' : y ∈ F := hF_fin.mem_toFinset.mpr hyF
    have hys : s_of y hyF' ⊆ s :=
      Finset.subset_biUnion_of_mem (fun z : F ↦ s_of z.val z.property)
          (Finset.mem_attach F ⟨y, hyF'⟩)
    have htail_y : ‖basisTailCLM b s y‖ < δ / 2 :=
      (norm_basisTailCLM_mono b hys y).trans_lt (hs_of y hyF')
    have htail_xy : ‖basisTailCLM b s (x - y)‖ < δ / 2 :=
      (norm_basisTailCLM_le b s (x - y)).trans_lt (by simpa [dist_eq_norm] using hxy)
    have htail_x : ‖basisTailCLM b s x‖ < δ := by
      have hdecomp : basisTailCLM b s x = basisTailCLM b s (x - y) + basisTailCLM b s y := by
        rw [← map_add, sub_add_cancel]
      rw [hdecomp]
      exact (norm_add_le _ _).trans_lt (by linarith)
    rw [basisTailCLM_apply] at htail_x
    exact (not_lt_of_ge htail_x.le) hx
  · rcases eq_or_ne ε ∞ with rfl | hε_ne
    · exact ⟨∅, isCompact_empty, fun μ _ ↦ le_top⟩
    let η : ℝ := ε.toReal
    have hη_pos : 0 < η := ENNReal.toReal_pos hε.ne' hε_ne
    have hη_ofReal : ENNReal.ofReal η = ε := ENNReal.ofReal_toReal hε_ne
    obtain ⟨R, _, hR_meas⟩ := hBall (η / 2) (half_pos hη_pos)
    have h_choose (m : ℕ) : ∃ s : Finset ι,
        ∀ μ ∈ S, μ {x : H | (1 / (m + 1 : ℝ)) < ‖basisTailCLM b s x‖} ≤
          ENNReal.ofReal (η / (2 : ℝ) ^ (m + 2)) := by
      simpa only [basisTailCLM_apply] using
        hTail (1 / (m + 1 : ℝ)) (by positivity) (η / (2 : ℝ) ^ (m + 2)) (by positivity)
    choose s hm_meas using h_choose
    let K : Set H :=
      {x : H | ‖x‖ ≤ R} ∩ ⋂ m : ℕ, {x : H | ‖basisTailCLM b (s m) x‖ ≤ 1 / (m + 1 : ℝ)}
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun m ↦
          isClosed_le (basisTailCLM b (s m)).continuous.norm continuous_const
    have hK_tb : TotallyBounded K := by
      rw [Metric.totallyBounded_iff]
      intro ρ hρ
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hρ)
      let V : Submodule ℝ H := Submodule.span ℝ (((s m).image b : Finset H) : Set H)
      have : FiniteDimensional ℝ V :=
        FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
      have : ProperSpace V := FiniteDimensional.proper ℝ V
      have hVK : IsCompact ((Subtype.val : V → H) '' Metric.closedBall (0 : V) R) :=
        (isCompact_closedBall (0 : V) R).image continuous_subtypeVal
      obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hVK.totallyBounded (ρ / 2)
        (half_pos hρ)
      refine ⟨t, ht_fin, fun x hx ↦ ?_⟩
      have hxR : ‖x‖ ≤ R := hx.1
      have hxm : ‖basisTailCLM b (s m) x‖ ≤ 1 / (m + 1 : ℝ) := Set.mem_iInter.mp hx.2 m
      have hPx_mem : basisProjCLM b (s m) x ∈ V := by
        rw [basisProjCLM_apply]
        refine Submodule.sum_mem V fun i hi ↦ Submodule.smul_mem V _ ?_
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
      have hPx_norm : ‖(⟨basisProjCLM b (s m) x, hPx_mem⟩ : V)‖ ≤ R :=
        (norm_basisProjCLM_le b (s m) x).trans hxR
      have hPx_img : basisProjCLM b (s m) x ∈
          (Subtype.val : V → H) '' Metric.closedBall (0 : V) R :=
        ⟨⟨basisProjCLM b (s m) x, hPx_mem⟩, by simpa [Metric.mem_closedBall, dist_zero_right]
          using hPx_norm, rfl⟩
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov hPx_img)
      refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
      rw [Metric.mem_ball] at hxy ⊢
      have hx_sub : dist x (basisProjCLM b (s m) x) = ‖basisTailCLM b (s m) x‖ := by
        rw [dist_eq_norm, basisTailCLM, FunLike.coe_sub, Pi.sub_apply,
          ContinuousLinearMap.id_apply]
      calc
        dist x y ≤ dist x (basisProjCLM b (s m) x) + dist (basisProjCLM b (s m) x) y :=
          dist_triangle _ _ _
        _ < 1 / (m + 1 : ℝ) + ρ / 2 := by rw [hx_sub]; exact add_lt_add_of_le_of_lt hxm hxy
        _ < ρ / 2 + ρ / 2 := by linarith
        _ = ρ := add_halves ρ
    refine ⟨K, isCompact_iff_totallyBounded_isComplete.mpr ⟨hK_tb, hK_closed.isComplete⟩,
      fun μ hμ ↦ ?_⟩
    have hKc : Kᶜ = {x : H | R < ‖x‖} ∪
        ⋃ m : ℕ, {x : H | 1 / (m + 1 : ℝ) < ‖basisTailCLM b (s m) x‖} := by
      ext x
      simp only [K, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Set.mem_union, Set.mem_iUnion, not_and, not_forall, not_le, imp_iff_not_or]
    have h_term (m : ℕ) : η / (2 : ℝ) ^ (m + 2) = (η / 4) * ((2 : ℝ)⁻¹) ^ m := by
      rw [pow_add, inv_pow]; ring
    have hgeom_sum : Summable (fun m : ℕ ↦ η / (2 : ℝ) ^ (m + 2)) := by
      simp_rw [h_term]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (η / 4)
    have hgeom_val : (∑' m : ℕ, η / (2 : ℝ) ^ (m + 2)) = η / 2 := by
      simp_rw [h_term]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    calc
      μ Kᶜ = μ ({x : H | R < ‖x‖} ∪
          ⋃ m : ℕ, {x : H | 1 / (m + 1 : ℝ) < ‖basisTailCLM b (s m) x‖}) := by rw [hKc]
      _ ≤ μ {x : H | R < ‖x‖} +
          μ (⋃ m : ℕ, {x : H | 1 / (m + 1 : ℝ) < ‖basisTailCLM b (s m) x‖}) :=
        measure_union_le _ _
      _ ≤ μ {x : H | R < ‖x‖} +
          ∑' m : ℕ, μ {x : H | 1 / (m + 1 : ℝ) < ‖basisTailCLM b (s m) x‖} :=
        add_le_add le_rfl (measure_iUnion_le _)
      _ ≤ ENNReal.ofReal (η / 2) + ∑' m : ℕ, ENNReal.ofReal (η / (2 : ℝ) ^ (m + 2)) :=
        add_le_add (hR_meas μ hμ) (tsum_le_tsum fun m ↦ hm_meas m μ hμ)
      _ = ENNReal.ofReal (η / 2) + ENNReal.ofReal (∑' m : ℕ, η / (2 : ℝ) ^ (m + 2)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom_sum]
      _ = ε := by
        rw [hgeom_val, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
          hη_ofReal]

/-- **`ℕ`-indexed Suquet–Bosq tightness characterization.** For a countable Hilbert basis
`b : HilbertBasis ℕ ℝ H`, finite-subset tails reduce to prefixes `Finset.range N`. -/
theorem isTightMeasureSet_hilbert_iff_nat
    (b : HilbertBasis ℕ ℝ H) (S : Set (Measure H)) :
    IsTightMeasureSet S ↔
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ μ ∈ S, μ {x : H | R < ‖x‖} ≤ ENNReal.ofReal ε) ∧
      (∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
        ∀ μ ∈ S, μ {x : H | δ < ‖x - ∑ i ∈ Finset.range N, ⟪b i, x⟫_ℝ • b i‖} ≤
          ENNReal.ofReal ε) := by
  rw [isTightMeasureSet_hilbert_iff_of_hilbertBasis b S]
  refine and_congr_right' <| forall₂_congr fun δ _ ↦ forall₂_congr fun ε _ ↦ ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    obtain ⟨N, hNs⟩ := Finset.exists_nat_subset_range s
    refine ⟨N, fun μ hμ ↦ (measure_mono fun x hx ↦ ?_).trans (hs μ hμ)⟩
    have hle := norm_basisTailCLM_mono b hNs x
    simp only [basisTailCLM_apply] at hle
    exact hx.trans_le hle
  · rintro ⟨N, hN⟩
    exact ⟨Finset.range N, hN⟩

end SuquetTightness

section SharpnessCounterexample

/-- **Necessity of completeness of the orthonormal system in Suquet–Bosq tightness.** On
`ℓ²(ℕ, ℝ)`, the odd-indexed basis vectors `v k = e_{2k+1}` form an orthonormal sequence whose
projections vanish identically on every even unit vector `e_{2n}`, so the Dirac measures
`μ n = δ_{e_{2n}}` satisfy uniform boundedness and zero tail energy along `v` yet fail to be
tight. -/
theorem exists_incomplete_orthonormal_not_isTightMeasureSet_l2Nat :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    ∃ (v : ℕ → ℓ^2(ℕ, ℝ)) (μ : ℕ → Measure ℓ^2(ℕ, ℝ)),
      (∀ k, v k = lp.single 2 (2 * k + 1) (1 : ℝ)) ∧
      (∀ n, μ n = Measure.dirac (lp.single 2 (2 * n) (1 : ℝ))) ∧
      Orthonormal ℝ v ∧
      (∀ n, ‖(lp.single 2 (2 * n) (1 : ℝ) : ℓ^2(ℕ, ℝ))‖ = 1) ∧
      (∀ n L, (∑' k, if L ≤ k then ⟪v k, lp.single 2 (2 * n) (1 : ℝ)⟫_ℝ ^ 2 else 0) = 0) ∧
      ¬ IsTightMeasureSet (Set.range μ) := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  let v : ℕ → ℓ^2(ℕ, ℝ) := fun k ↦ lp.single 2 (2 * k + 1) (1 : ℝ)
  let e : ℕ → ℓ^2(ℕ, ℝ) := fun n ↦ lp.single 2 (2 * n) (1 : ℝ)
  let μ : ℕ → Measure ℓ^2(ℕ, ℝ) := fun n ↦ Measure.dirac (e n)
  refine ⟨v, μ, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    simp only [v, lp.inner_single_left, lp.single_apply, Pi.single_apply]
    split_ifs with h1 h2
    · subst h2; simp
    · omega
    · omega
    · simp
  · intro n
    simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  · intro n L
    have h0 (k : ℕ) : (if L ≤ k then ⟪v k, e n⟫_ℝ ^ 2 else 0) = 0 := by
      split_ifs with hk
      · simp only [v, e, lp.inner_single_left, lp.single_apply, Pi.single_apply]
        have hne : 2 * k + 1 ≠ 2 * n := by omega
        simp [hne]
      · rfl
    simp only [e, h0, tsum_zero]
  · intro hTight
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTight
    obtain ⟨K, hK, hK_meas⟩ := hTight (1 / 2) (by norm_num)
    have he_mem (n : ℕ) : e n ∈ K := by
      by_contra hnot
      have hle := hK_meas (μ n) ⟨n, rfl⟩
      have h1 : μ n Kᶜ = 1 := by
        simp [μ, Measure.dirac_apply' _ hK.isClosed.measurableSet.compl, hnot]
      rw [h1] at hle
      norm_num at hle
    obtain ⟨x, _, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact he_mem
    have h_cauchy := hφ_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at h_cauchy
    obtain ⟨N, hN⟩ := h_cauchy 1 zero_lt_one
    have hdist : dist (e (φ N)) (e (φ (N + 1))) < 1 := hN N le_rfl (N + 1) (Nat.le_succ N)
    have hne : 2 * φ N ≠ 2 * φ (N + 1) := by
      have hlt : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
      omega
    have hsq : dist (e (φ N)) (e (φ (N + 1))) ^ 2 = 2 := by
      have h1 : ‖e (φ N)‖ = 1 := by simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      have h2 : ‖e (φ (N + 1))‖ = 1 := by simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      have h_in : ⟪e (φ N), e (φ (N + 1))⟫_ℝ = 0 := by
        simp [e, lp.inner_single_left, lp.single_apply, hne.symm]
      rw [dist_eq_norm, @norm_sub_sq_real, h1, h2, h_in]
      norm_num
    nlinarith [dist_nonneg (x := e (φ N)) (y := e (φ (N + 1)))]

end SharpnessCounterexample

/-! ### 2. Second-moment tightness criterion -/

section SecondMomentTightness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H]

/-- **Second-moment Hilbert tightness criterion.** A family `S` of finite Borel measures with
uniformly bounded second moments `∫ ‖x‖ ^ 2 ∂μ ≤ M` and uniformly vanishing orthogonal projection
tail second moments `∫ ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖ ^ 2 ∂μ → 0` is tight. -/
theorem isTightMeasureSet_hilbert_of_secondMoment_and_tail
    {ι : Type*} (b : HilbertBasis ι ℝ H) {S : Set (Measure H)}
    (hfin : ∀ μ ∈ S, IsFiniteMeasure μ)
    (hL2 : ∀ μ ∈ S, MemLp id 2 μ)
    {M : ℝ} (hM : ∀ μ ∈ S, ∫ x : H, ‖x‖ ^ 2 ∂μ ≤ M)
    (htail : ∀ η : ℝ, 0 < η → ∃ s : Finset ι,
      ∀ μ ∈ S, ∫ x : H, ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖ ^ 2 ∂μ ≤ η) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_hilbert_iff_of_hilbertBasis b S]
  refine ⟨fun ε hε ↦ ?_, fun δ hδ ε hε ↦ ?_⟩
  · let M' : ℝ := max M 0 + 1
    have hM'_pos : 0 < M' := by positivity
    let R : ℝ := √(M' / ε)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hM'_pos hε)
    have hR_sq : R ^ 2 = M' / ε := Real.sq_sqrt (div_pos hM'_pos hε).le
    refine ⟨R, hR_pos, fun μ hμ ↦ ?_⟩
    have : IsFiniteMeasure μ := hfin μ hμ
    have hint : Integrable (fun x : H ↦ ‖x‖ ^ 2) μ := (hL2 μ hμ).integrable_norm_pow (by norm_num)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      hint (R ^ 2)
    have hsub : {x : H | R < ‖x‖} ⊆ {x : H | R ^ 2 ≤ ‖x‖ ^ 2} := fun x hx ↦
      pow_le_pow_left₀ hR_pos.le hx.le 2
    have hreal : R ^ 2 * μ.real {x : H | R < ‖x‖} ≤ M' := by
      have h1 : R ^ 2 * μ.real {x : H | R < ‖x‖} ≤ R ^ 2 * μ.real {x : H | R ^ 2 ≤ ‖x‖ ^ 2} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg R)
      exact h1.trans (hmarkov.trans ((hM μ hμ).trans (by linarith [le_max_left M 0])))
    have hreal_le : μ.real {x : H | R < ‖x‖} ≤ ε := by
      rw [hR_sq] at hreal
      have h2 := (le_div_iff₀' (div_pos hM'_pos hε)).mpr hreal
      rwa [div_div_eq_mul_div, mul_comm M' ε, mul_div_cancel_right₀ _ hM'_pos.ne'] at h2
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal_le
  · obtain ⟨s, hs⟩ := htail (δ ^ 2 * ε) (by positivity)
    refine ⟨s, fun μ hμ ↦ ?_⟩
    have : IsFiniteMeasure μ := hfin μ hμ
    have hLp_tail : MemLp (fun x : H ↦ basisTailCLM b s x) 2 μ :=
      (basisTailCLM b s).comp_memLp' (hL2 μ hμ)
    have hint : Integrable (fun x : H ↦ ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖ ^ 2) μ := by
      simpa only [basisTailCLM_apply] using hLp_tail.integrable_norm_pow (by norm_num)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      hint (δ ^ 2)
    have hsub : {x : H | δ < ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖} ⊆
        {x : H | δ ^ 2 ≤ ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖ ^ 2} := fun x hx ↦
      pow_le_pow_left₀ hδ.le hx.le 2
    have hreal : δ ^ 2 * μ.real {x : H | δ < ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖} ≤ δ ^ 2 * ε := by
      have h1 : δ ^ 2 * μ.real {x : H | δ < ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖} ≤
          δ ^ 2 * μ.real {x : H | δ ^ 2 ≤ ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖ ^ 2} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg δ)
      exact h1.trans (hmarkov.trans (hs μ hμ))
    have hreal_le : μ.real {x : H | δ < ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖} ≤ ε :=
      le_of_mul_le_mul_left hreal (sq_pos_of_pos hδ)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal_le

end SecondMomentTightness

/-! ### 3. Lévy continuity and Prokhorov–Bosq weak convergence -/

section ProkhorovBosq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Lévy continuity theorem on separable Hilbert spaces.** A tight sequence of Borel
probability measures whose characteristic functions converge pointwise to those of `P` converges
weakly to `P`. -/
theorem tendsto_probabilityMeasure_hilbert_of_isTightMeasureSet_of_tendsto_charFun
    {Ps : ℕ → ProbabilityMeasure H} {P : ProbabilityMeasure H}
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (Ps n : Measure H)))
    (hchar : ∀ t : H,
      Tendsto (fun n ↦ charFun (Ps n : Measure H) t) atTop (𝓝 (charFun (P : Measure H) t))) :
    Tendsto Ps atTop (𝓝 P) := by
  have : PolishSpace H := inferInstance
  refine ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto hTight ?_
  intro φ Q hφ hQ
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun (funext fun t ↦ ?_))
  have hQ_char : Tendsto (fun k ↦ charFun (Ps (φ k) : Measure H) t) atTop
      (𝓝 (charFun (Q : Measure H) t)) := by
    have h_int := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hQ
      (innerProbChar t)
    simpa only [Function.comp_apply, charFun_eq_integral_innerProbChar] using h_int
  exact tendsto_nhds_unique hQ_char ((hchar t).comp hφ.tendsto_atTop)

/-- **Prokhorov–Bosq weak convergence theorem for probability measures on Hilbert spaces.**
A tight sequence of Borel probability measures on a separable real Hilbert space converges weakly
to `P` provided every one-dimensional linear projection `x ↦ ⟪x, h⟫_ℝ` converges weakly. -/
theorem tendsto_probabilityMeasure_hilbert_of_isTightMeasureSet_of_tendsto_inner
    {Ps : ℕ → ProbabilityMeasure H} {P : ProbabilityMeasure H}
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (Ps n : Measure H)))
    (hinner : ∀ h : H,
      Tendsto (fun n ↦ (Ps n).map (fun x : H ↦ ⟪x, h⟫_ℝ)) atTop
        (𝓝 (P.map (fun x : H ↦ ⟪x, h⟫_ℝ)))) :
    Tendsto Ps atTop (𝓝 P) := by
  refine tendsto_probabilityMeasure_hilbert_of_isTightMeasureSet_of_tendsto_charFun hTight
    fun t ↦ ?_
  have hchar_eq (ν : ProbabilityMeasure H) :
      charFun (ν : Measure H) t =
        charFun ((ν.map (fun x : H ↦ ⟪x, t⟫_ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) 1 := by
    have h1 := charFun_map_eq_charFun_map_inner_one (μ := (ν : Measure H))
      (Y := id) aemeasurable_id t
    simpa using h1
  simp_rw [hchar_eq]
  have h_int := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp (hinner t)
    (innerProbChar (1 : ℝ))
  simpa only [charFun_eq_integral_innerProbChar] using h_int

/-- **Prokhorov–Bosq convergence-in-distribution theorem on Hilbert spaces.** Random elements
`X n : Ω n → H` converge in distribution to `Z : Ω' → H` in a separable real Hilbert space `H`
provided their laws form a tight family and `⟪X n ·, h⟫_ℝ` converges in distribution to
`⟪Z ·, h⟫_ℝ` for every `h : H`. -/
theorem tendstoInDistribution_hilbert_of_isTightMeasureSet
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (n : ℕ) → Ω n → H} (hX : ∀ n, AEMeasurable (X n) (μ n))
    {Z : Ω' → H} (hZ : AEMeasurable Z μ')
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (μ n).map (X n)))
    (hinner : ∀ h : H,
      TendstoInDistribution (fun n ω ↦ ⟪X n ω, h⟫_ℝ) atTop (fun ω' ↦ ⟪Z ω', h⟫_ℝ) μ μ') :
    TendstoInDistribution X atTop Z μ μ' := by
  refine ⟨hX, hZ, ?_⟩
  refine tendsto_probabilityMeasure_hilbert_of_isTightMeasureSet_of_tendsto_inner hTight
    fun h ↦ ?_
  have hcont : Continuous (fun x : H ↦ ⟪x, h⟫_ℝ) := continuous_id.inner continuous_const
  have h_n (n : ℕ) :
      ((μ n).map (X n)).toProbabilityMeasure.map (fun x : H ↦ ⟪x, h⟫_ℝ) =
        ((μ n).map (fun ω ↦ ⟪X n ω, h⟫_ℝ)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective <| by
      simpa [Function.comp_def] using AEMeasurable.map_map_of_aemeasurable
        hcont.aemeasurable (hX n)
  have h_lim :
      (μ'.map Z).toProbabilityMeasure.map (fun x : H ↦ ⟪x, h⟫_ℝ) =
        (μ'.map (fun ω' ↦ ⟪Z ω', h⟫_ℝ)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective <| by
      simpa [Function.comp_def] using AEMeasurable.map_map_of_aemeasurable hcont.aemeasurable hZ
  change Tendsto
    (fun n ↦ ((μ n).map (X n)).toProbabilityMeasure.map (fun x : H ↦ ⟪x, h⟫_ℝ))
    atTop (𝓝 ((μ'.map Z).toProbabilityMeasure.map (fun x : H ↦ ⟪x, h⟫_ℝ)))
  rw [funext h_n, h_lim]
  exact (hinner h).tendsto

end ProkhorovBosq

end MeasureTheory

/-! ### 4. Continuity of Hilbert-space Gaussian measures in nuclear norm -/

namespace ProbabilityTheory

section HilbertGaussianContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

private lemma hilbertGaussian_secondMoment (m : H) {C : TauCeti.NuclearOperator ℝ H H}
    (hC : C.toContinuousLinearMap.IsPositive) :
    ∫ x : H, ‖x‖ ^ 2 ∂(hilbertGaussian m C.toContinuousLinearMap) =
      C.toContinuousLinearMap.operatorTrace + ‖m‖ ^ 2 := by
  let μ : Measure H := hilbertGaussian m C.toContinuousLinearMap
  have htc : C.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 C.toContinuousLinearMap_mem
  have hLp : MemLp id 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hint_id : Integrable id μ := hLp.integrable one_le_two
  have hint_sub : Integrable (fun x : H ↦ x - m) μ := hint_id.sub (integrable_const m)
  have hint_sq : Integrable (fun x : H ↦ ‖x - m‖ ^ 2) μ :=
    (hLp.sub (memLp_const m)).integrable_norm_pow (by norm_num)
  have hint_in : Integrable (fun x : H ↦ ⟪x - m, m⟫_ℝ) μ :=
    ((innerSL ℝ m).integrable_comp hint_sub).congr (ae_of_all _ fun x ↦ by
      simp [real_inner_comm])
  have hmean : μ[id] = m := integral_id_hilbertGaussian m C.toContinuousLinearMap
  have hzero_in : ∫ x : H, ⟪x - m, m⟫_ℝ ∂μ = 0 := by
    have heq : (fun x : H ↦ ⟪x - m, m⟫_ℝ) = fun x ↦ (innerSL ℝ m) (x - m) := by
      ext x; simp [real_inner_comm]
    have hint_id' : Integrable (fun x : H ↦ x) μ := hint_id
    have hmean' : ∫ x : H, x ∂μ = m := hmean
    have hsub_int : ∫ x : H, (x - m) ∂μ = 0 := by
      rw [integral_sub hint_id' (integrable_const m), integral_const, probReal_univ, one_smul,
        hmean', sub_self]
    rw [heq, (innerSL ℝ m).integral_comp_comm hint_sub, hsub_int, map_zero]
  have hcov : centeredCovarianceOperator μ = C.toContinuousLinearMap :=
    centeredCovarianceOperator_hilbertGaussian m hC htc
  have htr : ∫ x : H, ‖x - m‖ ^ 2 ∂μ = C.toContinuousLinearMap.operatorTrace := by
    rw [← hcov, operatorTrace_centeredCovarianceOperator hLp, hmean]
  have hpt (x : H) : ‖x‖ ^ 2 = ‖x - m‖ ^ 2 + 2 * ⟪x - m, m⟫_ℝ + ‖m‖ ^ 2 := by
    have h := @norm_add_sq_real H _ _ (x - m) m
    rw [sub_add_cancel] at h
    exact h
  have hint12 : Integrable (fun x : H ↦ ‖x - m‖ ^ 2 + 2 * ⟪x - m, m⟫_ℝ) μ :=
    hint_sq.add (hint_in.const_mul 2)
  rw [integral_congr_ae (ae_of_all _ hpt),
    integral_add hint12 (integrable_const _),
    integral_add hint_sq (hint_in.const_mul 2), integral_const_mul, hzero_in, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul, htr]

private lemma hilbertGaussian_tail_secondMoment {ι : Type*} (b : HilbertBasis ι ℝ H)
    (m : H) {C : TauCeti.NuclearOperator ℝ H H} (hC : C.toContinuousLinearMap.IsPositive)
    (s : Finset ι) :
    ∫ x : H, ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖ ^ 2 ∂(hilbertGaussian m C.toContinuousLinearMap) =
      (C.toContinuousLinearMap.operatorTrace -
        ∑ i ∈ s, ⟪C.toContinuousLinearMap (b i), b i⟫_ℝ) +
        ‖m - ∑ i ∈ s, ⟪b i, m⟫_ℝ • b i‖ ^ 2 := by
  let μ : Measure H := hilbertGaussian m C.toContinuousLinearMap
  have htc : C.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 C.toContinuousLinearMap_mem
  have hLp : MemLp id 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hint_id : Integrable id μ := hLp.integrable one_le_two
  have hmean : μ[id] = m := integral_id_hilbertGaussian m C.toContinuousLinearMap
  have hcov : centeredCovarianceOperator μ = C.toContinuousLinearMap :=
    centeredCovarianceOperator_hilbertGaussian m hC htc
  let Q : H →L[ℝ] H := ∑ i ∈ s, (innerSL ℝ (b i)).smulRight (b i)
  let T : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - Q
  have hT_eq (x : H) : T x = x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i := by
    simp [T, Q]
  have hLp_T : MemLp (fun x : H ↦ T (x - m)) 2 μ :=
    T.comp_memLp' (hLp.sub (memLp_const m))
  have hint_sub : Integrable (fun x : H ↦ T (x - m)) μ :=
    hLp_T.integrable one_le_two
  have hint_Tsq : Integrable (fun x : H ↦ ‖T (x - m)‖ ^ 2) μ :=
    hLp_T.integrable_norm_pow (by norm_num)
  have hint_Tin : Integrable (fun x : H ↦ ⟪T (x - m), T m⟫_ℝ) μ :=
    ((innerSL ℝ (T m)).integrable_comp hint_sub).congr (ae_of_all _ fun x ↦ by
      simp [real_inner_comm])
  have hzero_in : ∫ x : H, ⟪T (x - m), T m⟫_ℝ ∂μ = 0 := by
    have heq : (fun x : H ↦ ⟪T (x - m), T m⟫_ℝ) = fun x ↦ (innerSL ℝ (T m)) (T (x - m)) := by
      ext x; simp [real_inner_comm]
    have hint_id' : Integrable (fun x : H ↦ x) μ := hint_id
    have hmean' : ∫ x : H, x ∂μ = m := hmean
    have hint_xm : Integrable (fun x : H ↦ x - m) μ := hint_id'.sub (integrable_const m)
    have hsub_int : ∫ x : H, (x - m) ∂μ = 0 := by
      rw [integral_sub hint_id' (integrable_const m), integral_const, probReal_univ, one_smul,
        hmean', sub_self]
    rw [heq, (innerSL ℝ (T m)).integral_comp_comm hint_sub,
      T.integral_comp_comm hint_xm, hsub_int, map_zero, map_zero]
  have hpt (x : H) : ‖T x‖ ^ 2 = ‖T (x - m)‖ ^ 2 + 2 * ⟪T (x - m), T m⟫_ℝ + ‖T m‖ ^ 2 := by
    have h := @norm_add_sq_real H _ _ (T (x - m)) (T m)
    rw [← map_add, sub_add_cancel] at h
    exact h
  have hTsq_eval : ∫ x : H, ‖T (x - m)‖ ^ 2 ∂μ =
      C.toContinuousLinearMap.operatorTrace -
        ∑ i ∈ s, ⟪C.toContinuousLinearMap (b i), b i⟫_ℝ := by
    have hparseval (z : H) : ‖T z‖ ^ 2 = ‖z‖ ^ 2 - ∑ i ∈ s, ⟪b i, z⟫_ℝ ^ 2 := by
      rw [hT_eq]; exact MeasureTheory.hilbertBasis_sub_proj_norm_sq b s z
    have hLp_sub : MemLp (fun x : H ↦ x - m) 2 μ := hLp.sub (memLp_const m)
    have hint_norm : Integrable (fun x : H ↦ ‖x - m‖ ^ 2) μ :=
      hLp_sub.integrable_norm_pow (by norm_num)
    have hint_i (i : ι) : Integrable (fun x : H ↦ ⟪b i, x - m⟫_ℝ ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (hLp_sub.const_inner (𝕜 := ℝ) (b i)).integrable_norm_pow (p := 2) (by norm_num)
    rw [integral_congr_ae (ae_of_all _ fun x ↦ hparseval (x - m)),
      integral_sub hint_norm (integrable_finsetSum s fun i _ ↦ hint_i i),
      integral_finsetSum s fun i _ ↦ hint_i i,
      ← hmean, ← operatorTrace_centeredCovarianceOperator hLp, hcov, hmean]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hcov, inner_centeredCovarianceOperator_eq_integral hLp, hmean]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_comm (x - m) (b i), sq]
  have hint_T12 : Integrable (fun x : H ↦ ‖T (x - m)‖ ^ 2 + 2 * ⟪T (x - m), T m⟫_ℝ) μ :=
    hint_Tsq.add (hint_Tin.const_mul 2)
  rw [show (fun x : H ↦ ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖ ^ 2) = fun x ↦ ‖T x‖ ^ 2 from
      funext fun x ↦ by rw [hT_eq],
    integral_congr_ae (ae_of_all _ hpt),
    integral_add hint_T12 (integrable_const _),
    integral_add hint_Tsq (hint_Tin.const_mul 2), integral_const_mul, hzero_in, mul_zero,
    add_zero, integral_const, probReal_univ, one_smul, hTsq_eval, hT_eq]

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma tendsto_tail_sub_proj_norm_sq {ι : Type*} (b : HilbertBasis ι ℝ H)
    {C : TauCeti.NuclearOperator ℝ H H} :
    Tendsto (fun s : Finset ι ↦
        C.toContinuousLinearMap.operatorTrace -
          ∑ i ∈ s, ⟪C.toContinuousLinearMap (b i), b i⟫_ℝ) atTop (𝓝 0) := by
  have htc : C.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 C.toContinuousLinearMap_mem
  have hsum : Summable fun i ↦ ⟪C.toContinuousLinearMap (b i), b i⟫_ℝ :=
    .of_norm <| (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass htc b).congr
      fun i ↦ by rw [real_inner_comm (b i)]
  have htsum : (∑' i, ⟪C.toContinuousLinearMap (b i), b i⟫_ℝ) =
      C.toContinuousLinearMap.operatorTrace := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b]
    exact tsum_congr fun i ↦ real_inner_comm _ _
  have hhas : HasSum (fun i ↦ ⟪C.toContinuousLinearMap (b i), b i⟫_ℝ)
      C.toContinuousLinearMap.operatorTrace := htsum ▸ hsum.hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at hhas
  have hlim := (tendsto_const_nhds (x := C.toContinuousLinearMap.operatorTrace)).sub hhas
  simpa only [sub_self] using hlim

/-- **Continuity of Hilbert-space Gaussian measures in nuclear norm.** If `m n → m₀` in `H` and
positive nuclear operators `C n → C₀` in `TauCeti.NuclearOperator ℝ H H`, then
`hilbertGaussian (m n) (C n).toContinuousLinearMap` converges weakly in `ProbabilityMeasure H` to
`hilbertGaussian m₀ C₀.toContinuousLinearMap`. -/
theorem tendsto_hilbertGaussian_of_tendsto_nuclear
    {m : ℕ → H} {m₀ : H}
    {C : ℕ → TauCeti.NuclearOperator ℝ H H} {C₀ : TauCeti.NuclearOperator ℝ H H}
    (hC : ∀ n, (C n).toContinuousLinearMap.IsPositive)
    (hC₀ : C₀.toContinuousLinearMap.IsPositive)
    (hm : Tendsto m atTop (𝓝 m₀)) (hCt : Tendsto C atTop (𝓝 C₀)) :
    Tendsto (fun n ↦ (hilbertGaussian (m n) (C n).toContinuousLinearMap).toProbabilityMeasure)
      atTop (𝓝 (hilbertGaussian m₀ C₀.toContinuousLinearMap).toProbabilityMeasure) := by
  classical
  let μs : ℕ → ProbabilityMeasure H := fun n ↦
    (hilbertGaussian (m n) (C n).toContinuousLinearMap).toProbabilityMeasure
  let P₀ : ProbabilityMeasure H :=
    (hilbertGaussian m₀ C₀.toContinuousLinearMap).toProbabilityMeasure
  have htc (n : ℕ) : (C n).toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 (C n).toContinuousLinearMap_mem
  have htc₀ : C₀.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 C₀.toContinuousLinearMap_mem
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure H)) := by
    let b := (exists_hilbertBasis ℝ H).choose_spec.choose
    obtain ⟨Bm, hBm⟩ := hm.norm.bddAbove_range
    obtain ⟨BC, hBC⟩ := hCt.norm.bddAbove_range
    have hnorm_C (T : TauCeti.NuclearOperator ℝ H H) :
        T.toContinuousLinearMap.nuclearENorm.toReal = ‖T‖ := by
      have h1 : ‖TauCeti.NuclearOperator.traceClassEquiv ℝ H H T‖ = ‖T‖ :=
        (TauCeti.NuclearOperator.traceClassEquiv ℝ H H).norm_map T
      rw [TauCeti.OperatorGauge.Carrier.norm_def,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass,
        TauCeti.NuclearOperator.toContinuousLinearMap_traceClassEquiv] at h1
      exact h1
    have hM_bdd : ∀ μ ∈ Set.range (fun n ↦ (μs n : Measure H)), ∫ x : H, ‖x‖ ^ 2 ∂μ ≤
        max BC 0 + (max Bm 0) ^ 2 := by
      rintro _ ⟨n, rfl⟩
      simp only [μs, Measure.coe_toProbabilityMeasure]
      rw [hilbertGaussian_secondMoment (m n) (hC n)]
      have htr_le : (C n).toContinuousLinearMap.operatorTrace ≤ BC := by
        have h1 := ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm (htc n)
        have h2 : (C n).toContinuousLinearMap.operatorTrace ≤
            ‖(C n).toContinuousLinearMap.operatorTrace‖ := le_abs_self _
        have h3 : ‖C n‖ ≤ BC := hBC ⟨n, rfl⟩
        linarith [hnorm_C (C n)]
      have hm_le : ‖m n‖ ^ 2 ≤ (max Bm 0) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((hBm ⟨n, rfl⟩).trans (le_max_left Bm 0)) 2
      linarith [le_max_left BC 0]
    refine MeasureTheory.isTightMeasureSet_hilbert_of_secondMoment_and_tail b
      (S := Set.range fun n ↦ (μs n : Measure H))
      (by rintro _ ⟨n, rfl⟩; infer_instance)
      (by
        rintro _ ⟨n, rfl⟩
        simp only [μs, Measure.coe_toProbabilityMeasure]
        exact IsGaussian.memLp_two_id)
      hM_bdd fun η hη ↦ ?_
    obtain ⟨N₀, hN₀⟩ := (Filter.eventually_atTop.mp
      (((tendsto_iff_norm_sub_tendsto_zero.mp hm).eventually
          (gt_mem_nhds (Real.sqrt_pos.mpr (by positivity : 0 < η / 8)))).and
        ((tendsto_iff_norm_sub_tendsto_zero.mp hCt).eventually
          (gt_mem_nhds (by positivity : 0 < η / 8)))))
    have hm_tail (n : ℕ) (hn : N₀ ≤ n) : 2 * ‖m n - m₀‖ ^ 2 ≤ η / 4 := by
      have h1 : ‖m n - m₀‖ < √(η / 8) := (hN₀ n hn).1
      have h2 : ‖m n - m₀‖ ^ 2 < η / 8 := by
        calc
          ‖m n - m₀‖ ^ 2 < (√(η / 8)) ^ 2 := pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
          _ = η / 8 := Real.sq_sqrt (by positivity)
      linarith
    have hC_tail (n : ℕ) (hn : N₀ ≤ n) : 2 * ‖C n - C₀‖ ≤ η / 4 := by
      linarith [(hN₀ n hn).2]
    obtain ⟨s_m₀, hs_m₀⟩ :
        ∃ s₀, 2 * ‖m₀ - ∑ i ∈ s₀, ⟪b i, m₀⟫_ℝ • b i‖ ^ 2 ≤ η / 4 := by
      obtain ⟨s₀, hs₀⟩ := ((MeasureTheory.tendsto_norm_basisTailCLM b m₀).eventually
        (gt_mem_nhds (Real.sqrt_pos.mpr (by positivity : 0 < η / 8)))).exists
      refine ⟨s₀, ?_⟩
      have h1 : ‖m₀ - ∑ i ∈ s₀, ⟪b i, m₀⟫_ℝ • b i‖ ^ 2 < η / 8 := by
        calc
          ‖m₀ - ∑ i ∈ s₀, ⟪b i, m₀⟫_ℝ • b i‖ ^ 2 =
              ‖MeasureTheory.basisTailCLM b s₀ m₀‖ ^ 2 := by
            rw [MeasureTheory.basisTailCLM_apply]
          _ < (√(η / 8)) ^ 2 := pow_lt_pow_left₀ hs₀ (norm_nonneg _) (by norm_num)
          _ = η / 8 := Real.sq_sqrt (by positivity)
      linarith
    obtain ⟨s_C₀, hs_C₀⟩ := ((tendsto_tail_sub_proj_norm_sq b (C := C₀)).eventually
      (gt_mem_nhds (by positivity : 0 < η / 4))).exists
    have h_fin (n : ℕ) : ∃ s_n : Finset _,
        ∫ x : H, ‖x - ∑ i ∈ s_n, ⟪b i, x⟫_ℝ • b i‖ ^ 2 ∂
          (hilbertGaussian (m n) (C n).toContinuousLinearMap) ≤ η := by
      have hlim1 := tendsto_tail_sub_proj_norm_sq b (C := C n)
      have hlim2 : Tendsto (fun s ↦ ‖m n - ∑ i ∈ s, ⟪b i, m n⟫_ℝ • b i‖ ^ 2) atTop (𝓝 0) := by
        simpa only [MeasureTheory.basisTailCLM_apply, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow] using
            (MeasureTheory.tendsto_norm_basisTailCLM b (m n)).pow 2
      have hsum_lim : Tendsto (fun s ↦
          (C n).toContinuousLinearMap.operatorTrace -
            ∑ i ∈ s, ⟪(C n).toContinuousLinearMap (b i), b i⟫_ℝ +
            ‖m n - ∑ i ∈ s, ⟪b i, m n⟫_ℝ • b i‖ ^ 2) atTop (𝓝 0) := by
        simpa using hlim1.add hlim2
      obtain ⟨s_n, hs_n⟩ := (hsum_lim.eventually (gt_mem_nhds hη)).exists
      refine ⟨s_n, ?_⟩
      rw [hilbertGaussian_tail_secondMoment b (m n) (hC n) s_n]
      exact hs_n.le
    choose s_fin hs_fin using h_fin
    let s := s_m₀ ∪ s_C₀ ∪ (Finset.range N₀).biUnion s_fin
    refine ⟨s, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [μs, Measure.coe_toProbabilityMeasure]
    by_cases hn : n < N₀
    · have hsub : s_fin n ⊆ s :=
        (Finset.subset_biUnion_of_mem s_fin (Finset.mem_range.mpr hn)).trans
          Finset.subset_union_right
      have hLp_n : MemLp id 2 (hilbertGaussian (m n) (C n).toContinuousLinearMap) :=
        IsGaussian.memLp_two_id
      have hint_s : Integrable (fun x : H ↦ ‖x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i‖ ^ 2)
          (hilbertGaussian (m n) (C n).toContinuousLinearMap) := by
        simpa only [Function.comp_apply, id_eq, MeasureTheory.basisTailCLM_apply] using
          ((MeasureTheory.basisTailCLM b s).comp_memLp' hLp_n).integrable_norm_pow (by norm_num)
      have hint_sn : Integrable (fun x : H ↦ ‖x - ∑ i ∈ s_fin n, ⟪b i, x⟫_ℝ • b i‖ ^ 2)
          (hilbertGaussian (m n) (C n).toContinuousLinearMap) := by
        simpa only [Function.comp_apply, id_eq, MeasureTheory.basisTailCLM_apply] using
          ((MeasureTheory.basisTailCLM b (s_fin n)).comp_memLp' hLp_n).integrable_norm_pow
            (by norm_num)
      refine (integral_mono hint_s hint_sn fun x ↦ ?_).trans (hs_fin n)
      have hle := MeasureTheory.norm_basisTailCLM_mono b hsub x
      simp only [MeasureTheory.basisTailCLM_apply] at hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · have hn' : N₀ ≤ n := not_lt.mp hn
      rw [hilbertGaussian_tail_secondMoment b (m n) (hC n) s]
      have hsub_m₀ : s_m₀ ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
      have hsub_C₀ : s_C₀ ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
      have hC₀_s : C₀.toContinuousLinearMap.operatorTrace -
          ∑ i ∈ s, ⟪C₀.toContinuousLinearMap (b i), b i⟫_ℝ ≤ η / 4 := by
        have hpos_i (i) : 0 ≤ ⟪C₀.toContinuousLinearMap (b i), b i⟫_ℝ := by
          simpa using hC₀.re_inner_nonneg_left (b i)
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub_C₀ (fun i _ _ ↦ hpos_i i)
        linarith
      have hm₀_s : 2 * ‖m₀ - ∑ i ∈ s, ⟪b i, m₀⟫_ℝ • b i‖ ^ 2 ≤ η / 4 := by
        have hle := MeasureTheory.norm_basisTailCLM_mono b hsub_m₀ m₀
        simp only [MeasureTheory.basisTailCLM_apply] at hle
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        linarith
      have hm_n_s : ‖m n - ∑ i ∈ s, ⟪b i, m n⟫_ℝ • b i‖ ^ 2 ≤
          2 * ‖m n - m₀‖ ^ 2 + 2 * ‖m₀ - ∑ i ∈ s, ⟪b i, m₀⟫_ℝ • b i‖ ^ 2 := by
        have hdecomp : MeasureTheory.basisTailCLM b s (m n) =
            MeasureTheory.basisTailCLM b s (m n - m₀) + MeasureTheory.basisTailCLM b s m₀ := by
          rw [← map_add, sub_add_cancel]
        have hle1 : ‖MeasureTheory.basisTailCLM b s (m n)‖ ≤
            ‖m n - m₀‖ + ‖MeasureTheory.basisTailCLM b s m₀‖ := by
          rw [hdecomp]
          exact (norm_add_le _ _).trans
            (by gcongr; exact MeasureTheory.norm_basisTailCLM_le b s (m n - m₀))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle1 2
        simp only [MeasureTheory.basisTailCLM_apply] at hsq
        linarith [sq_nonneg (‖m n - m₀‖ - ‖m₀ - ∑ i ∈ s, ⟪b i, m₀⟫_ℝ • b i‖)]
      have hCn_diff :
          ((C n).toContinuousLinearMap.operatorTrace -
            ∑ i ∈ s, ⟪(C n).toContinuousLinearMap (b i), b i⟫_ℝ) -
          (C₀.toContinuousLinearMap.operatorTrace -
            ∑ i ∈ s, ⟪C₀.toContinuousLinearMap (b i), b i⟫_ℝ) ≤ 2 * ‖C n - C₀‖ := by
        let D : TauCeti.NuclearOperator ℝ H H := C n - C₀
        have hD_tc : D.toContinuousLinearMap ∈
            ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
          TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 D.toContinuousLinearMap_mem
        have htr_diff : (C n).toContinuousLinearMap.operatorTrace -
            C₀.toContinuousLinearMap.operatorTrace = D.toContinuousLinearMap.operatorTrace := by
          have hadd := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hD_tc htc₀
          have hsum : D.toContinuousLinearMap + C₀.toContinuousLinearMap =
              (C n).toContinuousLinearMap := by
            rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
            simp [D]
          rw [hsum] at hadd
          linarith
        have hsum_diff : (∑ i ∈ s, ⟪(C n).toContinuousLinearMap (b i), b i⟫_ℝ) -
            (∑ i ∈ s, ⟪C₀.toContinuousLinearMap (b i), b i⟫_ℝ) =
            ∑ i ∈ s, ⟪D.toContinuousLinearMap (b i), b i⟫_ℝ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub_clm : (C n).toContinuousLinearMap (b i) - C₀.toContinuousLinearMap (b i) =
              D.toContinuousLinearMap (b i) := rfl
          rw [← inner_sub_left, hsub_clm]
        have htr_bd : |D.toContinuousLinearMap.operatorTrace| ≤ ‖D‖ := by
          simpa only [Real.norm_eq_abs, hnorm_C D] using
            ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm hD_tc
        have hsum_bd : |∑ i ∈ s, ⟪D.toContinuousLinearMap (b i), b i⟫_ℝ| ≤ ‖D‖ := by
          have h1 : |∑ i ∈ s, ⟪D.toContinuousLinearMap (b i), b i⟫_ℝ| ≤
              ∑ i ∈ s, ‖⟪b i, D.toContinuousLinearMap (b i)⟫_ℝ‖ :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
              Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, Real.norm_eq_abs]
          have h2 : ∑ i ∈ s, ‖⟪b i, D.toContinuousLinearMap (b i)⟫_ℝ‖ ≤
              ∑' i, ‖⟪b i, D.toContinuousLinearMap (b i)⟫_ℝ‖ :=
            (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hD_tc b).sum_le_tsum
              s (fun _ _ ↦ norm_nonneg _)
          have h3 := ContinuousLinearMap.tsum_norm_inner_apply_le_nuclearENorm hD_tc b
          rw [hnorm_C D] at h3
          exact h1.trans (h2.trans h3)
        linarith [abs_le.mp htr_bd, abs_le.mp hsum_bd]
      linarith [hm_tail n hn', hC_tail n hn']
  change Tendsto μs atTop (𝓝 P₀)
  refine MeasureTheory.tendsto_probabilityMeasure_hilbert_of_isTightMeasureSet_of_tendsto_charFun
    hTight fun t ↦ ?_
  have hchar_n (n : ℕ) : charFun (μs n : Measure H) t =
      cexp (⟪t, m n⟫_ℝ * Complex.I - ⟪(C n).toContinuousLinearMap t, t⟫_ℝ / 2) := by
    simpa [μs] using charFun_hilbertGaussian (m n) (hC n) (htc n) t
  have hchar_0 : charFun (P₀ : Measure H) t =
      cexp (⟪t, m₀⟫_ℝ * Complex.I - ⟪C₀.toContinuousLinearMap t, t⟫_ℝ / 2) := by
    simpa [P₀] using charFun_hilbertGaussian m₀ hC₀ htc₀ t
  rw [hchar_0]
  simp_rw [hchar_n]
  have h_in1 : Tendsto (fun n ↦ ⟪t, m n⟫_ℝ) atTop (𝓝 ⟪t, m₀⟫_ℝ) :=
    (continuous_const.inner continuous_id).tendsto m₀ |>.comp hm
  have h_CLM : Tendsto (fun n ↦ (C n).toContinuousLinearMap) atTop
      (𝓝 C₀.toContinuousLinearMap) := by
    simp_rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
    exact (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
      (TauCeti.nuclearGauge ℝ H H)).continuous.tendsto C₀ |>.comp hCt
  have h_in2 : Tendsto (fun n ↦ ⟪(C n).toContinuousLinearMap t, t⟫_ℝ) atTop
      (𝓝 ⟪C₀.toContinuousLinearMap t, t⟫_ℝ) :=
    ((continuous_id.inner continuous_const).comp (ContinuousLinearMap.apply ℝ H t).continuous
      |>.tendsto C₀.toContinuousLinearMap).comp h_CLM
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp h_in1).mul tendsto_const_nhds).sub
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp h_in2).div_const 2))

end HilbertGaussianContinuity

end ProbabilityTheory

/-! ### 5. Strong law of large numbers for empirical covariance in nuclear norm -/

namespace ProbabilityTheory

section EmpiricalCovarianceNuclear

private noncomputable def rankOneNuclearBilin (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    H →L[ℝ] H →L[ℝ] TauCeti.NuclearOperator ℝ H H :=
  LinearMap.mkContinuous₂
    { toFun u :=
        { toFun v := TauCeti.NuclearOperator.smulRight (innerSL ℝ u) v
          map_add' v₁ v₂ := by
            apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
            ext x
            rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
              add_apply,
              TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
              TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
              TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
              ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.smulRight_apply, smul_add]
          map_smul' c v := by
            apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
            ext x
            rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
              smul_apply,
              TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
              TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
              ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
              RingHom.id_apply, smul_comm] }
      map_add' u₁ u₂ := by
        refine LinearMap.ext fun v ↦ TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
          <| ContinuousLinearMap.ext fun x ↦ ?_
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
          TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
          ContinuousLinearMap.smulRight_apply, map_add, add_apply, add_smul]
      map_smul' c u := by
        refine LinearMap.ext fun v ↦ TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
          <| ContinuousLinearMap.ext fun x ↦ ?_
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
          TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
          ContinuousLinearMap.smulRight_apply, map_smul, smul_apply, smul_eq_mul, mul_smul] }
    1 fun u v ↦ by
      simp [TauCeti.NuclearOperator.norm_smulRight, innerSL_apply_norm]

private lemma rankOneNuclearBilin_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u v : H) :
    rankOneNuclearBilin H u v = TauCeti.NuclearOperator.smulRight (innerSL ℝ u) v := rfl

/-- **Empirical sample covariance operator in nuclear space.** Given a sequence of random elements
`X : ℕ → Ω → H`, sample size `n`, and sample point `ω`, `empiricalCovarianceNuclear X n ω` is
the centered rank-one average `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (X k ω - x̄ₙ) ⊗ (X k ω - x̄ₙ)` in
`TauCeti.NuclearOperator ℝ H H`. -/
noncomputable def empiricalCovarianceNuclear {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (X : ℕ → Ω → H) (n : ℕ) (ω : Ω) :
    TauCeti.NuclearOperator ℝ H H :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
    TauCeti.NuclearOperator.smulRight
      (innerSL ℝ (X k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω))
      (X k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω)

/-- Definitional formula for `ProbabilityTheory.empiricalCovarianceNuclear`. -/
theorem empiricalCovarianceNuclear_def {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (X : ℕ → Ω → H) (n : ℕ) (ω : Ω) :
    empiricalCovarianceNuclear X n ω =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        TauCeti.NuclearOperator.smulRight
          (innerSL ℝ (X k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω))
          (X k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω) := by
  rfl

/-- Action of `empiricalCovarianceNuclear X n ω` as a continuous linear operator on `H`. -/
@[simp]
theorem toContinuousLinearMap_empiricalCovarianceNuclear_apply
    {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (X : ℕ → Ω → H) (n : ℕ) (ω : Ω) (v : H) :
    (empiricalCovarianceNuclear X n ω).toContinuousLinearMap v =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        ⟪X k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω, v⟫_ℝ •
          (X k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω) := by
  let L := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    (TauCeti.nuclearGauge ℝ H H)
  rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply
    (empiricalCovarianceNuclear X n ω)]
  change (L (empiricalCovarianceNuclear X n ω)) v = _
  rw [empiricalCovarianceNuclear_def, map_smul, map_sum, smul_apply,
    sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- **Parallel-axis expansion of the empirical covariance operator in nuclear space.** For every
`n ≠ 0`, `empiricalCovarianceNuclear X n ω` equals the second-moment operator minus the rank-one
square of the sample mean. -/
theorem empiricalCovarianceNuclear_eq_sub {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (X : ℕ → Ω → H) {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    empiricalCovarianceNuclear X n ω =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        TauCeti.NuclearOperator.smulRight (innerSL ℝ (X k ω)) (X k ω) -
        TauCeti.NuclearOperator.smulRight
          (innerSL ℝ ((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω))
          ((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω) := by
  let xBar : H := (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let L := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    (TauCeti.nuclearGauge ℝ H H)
  apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
  ext v
  rw [toContinuousLinearMap_empiricalCovarianceNuclear_apply,
    ← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply
      ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        TauCeti.NuclearOperator.smulRight (innerSL ℝ (X k ω)) (X k ω) -
        TauCeti.NuclearOperator.smulRight (innerSL ℝ xBar) xBar)]
  change _ = (L ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      TauCeti.NuclearOperator.smulRight (innerSL ℝ (X k ω)) (X k ω) -
      TauCeti.NuclearOperator.smulRight (innerSL ℝ xBar) xBar)) v
  rw [map_sub, map_smul, map_sum, sub_apply, smul_apply,
    sum_apply]
  simp only [L, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have h1 : ∑ k ∈ Finset.range n, ⟪X k ω - xBar, v⟫_ℝ • (X k ω - xBar) =
      (∑ k ∈ Finset.range n, ⟪X k ω, v⟫_ℝ • X k ω) -
        (∑ k ∈ Finset.range n, ⟪X k ω, v⟫_ℝ) • xBar -
        ⟪xBar, v⟫_ℝ • (∑ k ∈ Finset.range n, X k ω) +
        (n : ℝ) • (⟪xBar, v⟫_ℝ • xBar) := by
    have hpt (k : ℕ) : ⟪X k ω - xBar, v⟫_ℝ • (X k ω - xBar) =
        ⟪X k ω, v⟫_ℝ • X k ω - ⟪X k ω, v⟫_ℝ • xBar - ⟪xBar, v⟫_ℝ • X k ω +
          ⟪xBar, v⟫_ℝ • xBar := by
      simp only [inner_sub_left, sub_smul, smul_sub]
      abel
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
      ← Finset.smul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp [smul_smul]
  have h2 : (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω = xBar := rfl
  have h3 : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ⟪X k ω, v⟫_ℝ = ⟪xBar, v⟫_ℝ := by
    simp [xBar, inner_smul_left, sum_inner]
  change (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ⟪X k ω - xBar, v⟫_ℝ • (X k ω - xBar) = _
  rw [h1, smul_add, smul_sub, smul_sub, smul_smul (n : ℝ)⁻¹ (n : ℝ), inv_mul_cancel₀ hn_cast,
    one_smul, smul_smul (n : ℝ)⁻¹ (∑ k ∈ Finset.range n, ⟪X k ω, v⟫_ℝ), h3,
    smul_comm (n : ℝ)⁻¹ ⟪xBar, v⟫_ℝ, h2]
  abel

/-- **Strong law of large numbers for the empirical covariance operator in nuclear norm.** For an
i.i.d. sequence `X : ℕ → Ω → H` in `L²(P; H)` taking values in a separable complete real Hilbert
space `H`, the centered empirical covariance operators converge `P`-almost surely in nuclear norm
(`TauCeti.NuclearOperator ℝ H H`) to `centeredCovarianceOperator (P.map (X 0))`. -/
theorem tendsto_empiricalCovariance_nuclear
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (X : ℕ → Ω → H) (hX : MemLp (X 0) 2 P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalCovarianceNuclear X n ω) atTop
      (𝓝 (TauCeti.NuclearOperator.mk'
        (TauCeti.mem_nuclearOperators_iff_mem_traceClass.2
          (centeredCovarianceOperator_mem_traceClass
            ((memLp_map_measure_iff aestronglyMeasurable_id
              hX.aemeasurable).2 hX))))) := by
  let _ : MeasurableSpace (TauCeti.NuclearOperator ℝ H H) :=
    borel (TauCeti.NuclearOperator ℝ H H)
  have : BorelSpace (TauCeti.NuclearOperator ℝ H H) := ⟨rfl⟩
  let B := rankOneNuclearBilin H
  let outer : H → TauCeti.NuclearOperator ℝ H H := fun x ↦ B x x
  have houter_cont : Continuous outer := B.continuous₂.comp (continuous_id.prodMk continuous_id)
  let Y : ℕ → Ω → TauCeti.NuclearOperator ℝ H H := fun i ω ↦ outer (X i ω)
  have hY_meas : AEStronglyMeasurable (Y 0) P :=
    houter_cont.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hY_int : Integrable (Y 0) P := by
    have hnorm (ω : Ω) : ‖Y 0 ω‖ = ‖X 0 ω‖ ^ 2 := by
      simp [Y, outer, B, rankOneNuclearBilin_apply, TauCeti.NuclearOperator.norm_smulRight,
        innerSL_apply_norm, sq]
    have hint_sq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P := hX.integrable_norm_pow (by norm_num)
    exact hint_sq.mono' hY_meas (ae_of_all _ fun ω ↦ (hnorm ω).le)
  have hY_indep : Pairwise ((· ⟂ᵢ[P] ·) on Y) := fun i j hij ↦
    (hindep hij).comp houter_cont.measurable houter_cont.measurable
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (hident i).comp houter_cont.measurable
  have hSLLN_X := strong_law_ae X (hX.integrable one_le_two) hindep hident
  have hSLLN_Y := strong_law_ae Y hY_int hY_indep hY_ident
  let C_lim : TauCeti.NuclearOperator ℝ H H :=
    TauCeti.NuclearOperator.mk'
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.2
        (centeredCovarianceOperator_mem_traceClass
          ((memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).2 hX)))
  have hlim_eq : P[Y 0] - outer P[X 0] = C_lim := by
    apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
    ext v
    have hmap_id : (P.map (X 0))[id] = P[X 0] := by
      rw [integral_map hX.aemeasurable aestronglyMeasurable_id]
      rfl
    have hmap_lp : MemLp id 2 (P.map (X 0)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).2 hX
    have h_lhs : (P[Y 0] - outer P[X 0]).toContinuousLinearMap v =
        (∫ ω, ⟪X 0 ω, v⟫_ℝ • X 0 ω ∂P) - ⟪P[X 0], v⟫_ℝ • P[X 0] := by
      let L := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
        (TauCeti.nuclearGauge ℝ H H)
      have hint_clm : Integrable (fun ω ↦ L (Y 0 ω)) P := L.integrable_comp hY_int
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub, sub_apply,
        ← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (P[Y 0]),
        ← L.integral_comp_comm hY_int, ContinuousLinearMap.integral_apply hint_clm v]
      simp [L, Y, outer, B, rankOneNuclearBilin_apply]
    have h_rhs : C_lim.toContinuousLinearMap v =
        ∫ ω, ⟪X 0 ω - P[X 0], v⟫_ℝ • (X 0 ω - P[X 0]) ∂P := by
      rw [show C_lim = TauCeti.NuclearOperator.mk' _ from rfl,
        TauCeti.NuclearOperator.toContinuousLinearMap_mk',
        centeredCovarianceOperator_apply hmap_lp v, hmap_id,
        integral_map hX.aemeasurable ?_]
      exact (((continuous_id.sub continuous_const).inner continuous_const).smul
        (continuous_id.sub continuous_const)).aestronglyMeasurable
    have h_exp : (∫ ω, ⟪X 0 ω - P[X 0], v⟫_ℝ • (X 0 ω - P[X 0]) ∂P) =
        (∫ ω, ⟪X 0 ω, v⟫_ℝ • X 0 ω ∂P) - ⟪P[X 0], v⟫_ℝ • P[X 0] := by
      let m := P[X 0]
      have h1 : Integrable (fun ω ↦ ⟪X 0 ω, v⟫_ℝ • X 0 ω) P :=
        ((ContinuousLinearMap.apply ℝ H v).integrable_comp
          ((TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
            (TauCeti.nuclearGauge ℝ H H)).integrable_comp hY_int)).congr
          (ae_of_all _ fun ω ↦ by simp [Y, outer, B, rankOneNuclearBilin_apply])
      have h2 : Integrable (fun ω ↦ ⟪X 0 ω, v⟫_ℝ • m) P :=
        ((ContinuousLinearMap.smulRight (innerSL ℝ v) m).integrable_comp
          (hX.integrable one_le_two)).congr (ae_of_all _ fun ω ↦ by
            simp [real_inner_comm])
      have h3 : Integrable (fun ω ↦ ⟪m, v⟫_ℝ • X 0 ω) P :=
        (hX.integrable one_le_two).smul ⟪m, v⟫_ℝ
      have hpt (ω : Ω) : ⟪X 0 ω - m, v⟫_ℝ • (X 0 ω - m) =
          ⟪X 0 ω, v⟫_ℝ • X 0 ω - ⟪X 0 ω, v⟫_ℝ • m - ⟪m, v⟫_ℝ • X 0 ω + ⟪m, v⟫_ℝ • m := by
        simp only [inner_sub_left, sub_smul, smul_sub]
        abel
      have hi2 : ∫ ω, ⟪X 0 ω, v⟫_ℝ • m ∂P = ⟪m, v⟫_ℝ • m := by
        have heq : (fun ω ↦ ⟪X 0 ω, v⟫_ℝ • m) =
            fun ω ↦ (ContinuousLinearMap.smulRight (innerSL ℝ v) m) (X 0 ω) := by
          ext ω; simp [real_inner_comm]
        rw [heq, ContinuousLinearMap.integral_comp_comm _ (hX.integrable one_le_two)]
        simp [m, real_inner_comm]
      have hi3 : ∫ ω, ⟪m, v⟫_ℝ • X 0 ω ∂P = ⟪m, v⟫_ℝ • m := by
        rw [integral_smul]
      have h12 : Integrable (fun ω ↦ ⟪X 0 ω, v⟫_ℝ • X 0 ω - ⟪X 0 ω, v⟫_ℝ • m) P := h1.sub h2
      have h123 : Integrable
          (fun ω ↦ ⟪X 0 ω, v⟫_ℝ • X 0 ω - ⟪X 0 ω, v⟫_ℝ • m - ⟪m, v⟫_ℝ • X 0 ω) P := h12.sub h3
      rw [integral_congr_ae (ae_of_all _ hpt),
        integral_add h123 (integrable_const _),
        integral_sub h12 h3, integral_sub h1 h2, hi2, hi3, integral_const,
        probReal_univ, one_smul]
      abel
    rw [h_lhs, h_rhs, h_exp]
  filter_upwards [hSLLN_X, hSLLN_Y] with ω hωX hωY
  have hsub_lim : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω -
        outer ((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω)) atTop (𝓝 C_lim) := by
    rw [← hlim_eq]
    exact hωY.sub (houter_cont.continuousAt.tendsto.comp hωX)
  refine hsub_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (empiricalCovarianceNuclear_eq_sub X (Nat.pos_iff_ne_zero.mp hn) ω).symm

end EmpiricalCovarianceNuclear

end ProbabilityTheory
