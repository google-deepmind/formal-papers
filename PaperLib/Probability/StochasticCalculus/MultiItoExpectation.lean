module

public import PaperLib.Probability.HypoellipticDiffusion.CrossOrthogonality
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Multi-Brownian $L^2$ Itô Integration by Parts, Maximal $L^2$ Estimate, and Grönwall Stability

This module develops $L^2$ multi-Brownian Itô calculus on a general filtered probability space
$(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ equipped with a finite family of
pairwise cross-orthogonal continuous filtered Brownian motions $(W^{(j)})_{j \in \iota}$, without
imposing uniform boundedness on the process, drift, or diffusion coefficients:

1. **Cross-orthogonality and $L^2$ multi-Brownian Itô processes**:
   `ProbabilityTheory.IsCrossOrthogonalBrownian` (together with
   `ProbabilityTheory.isCrossOrthogonalBrownian_multiWienerCoord` on `MultiWienerSpace κ`) and
   `ProbabilityTheory.IsMultiItoProcess` (with the bridge
   `ProbabilityTheory.IsBoundedMultiItoProcess.isMultiItoProcess`, initial-value identification,
   expectation identity, uniform compact-horizon $L^2$ bounds, and product-measure $L^2$
   membership).
2. **Full $L^2$ multi-Brownian Itô integration-by-parts expectation formula**:
   `ProbabilityTheory.IsMultiItoProcess.integral_mul_sub_eq` and its iterated Fubini forms
   `ProbabilityTheory.IsMultiItoProcess.integral_mul_sub_eq_time_omega` and
   `ProbabilityTheory.IsMultiItoProcess.integral_mul_sub_eq_omega_time`, proved directly by
   expanding $(X_0 + A_t + M_t)(Y_0 + C_t + N_t)$, applying Fubini–Tonelli, martingale
   orthogonality against adapted $L^2$ drift integrands, cross-orthogonality, and the bilinear
   Itô isometry.
3. **Continuous-time $L^2$ maximal estimate and Grönwall stability**:
   `ProbabilityTheory.IsMultiItoProcess.memLp_sSup_abs_Icc` and
   `ProbabilityTheory.IsMultiItoProcess.integral_sq_sSup_abs_le`, combining Doob's continuous-time
   $L^2$ maximal inequality for each Brownian Itô integral with Cauchy–Schwarz on the drift
   integral, followed by the $L^2$ Grönwall stability and uniqueness estimates
   `ProbabilityTheory.IsMultiItoProcess.integral_sq_le_exp_of_coeff_sq_le`,
   `ProbabilityTheory.IsMultiItoProcess.integral_sq_sSup_abs_le_of_coeff_sq_le`,
   `ProbabilityTheory.IsMultiItoProcess.integral_sq_sSup_abs_le_of_zero_ae_eq`, and
   `ProbabilityTheory.IsMultiItoProcess.indist_zero_of_coeff_sq_le`.
4. **Domain-authentic positive and negative witnesses**:
   explicit covariance verification on `MultiWienerSpace (Fin 2)`
   (`ProbabilityTheory.exists_isMultiItoProcess_integral_mul_eq`) and sharpness counterexample
   showing that duplicate driving Brownian motions fail `IsCrossOrthogonalBrownian`
   (`ProbabilityTheory.exists_not_isCrossOrthogonalBrownian`).

## Main declarations

* `ProbabilityTheory.IsCrossOrthogonalBrownian`, `ProbabilityTheory.isCrossOrthogonalBrownian_iff`,
  `ProbabilityTheory.isCrossOrthogonalBrownian_multiWienerCoord`
* `ProbabilityTheory.IsMultiItoProcess`, `ProbabilityTheory.isMultiItoProcess_iff`,
  `ProbabilityTheory.IsBoundedMultiItoProcess.isMultiItoProcess`,
  `ProbabilityTheory.IsMultiItoProcess.zero_ae_eq`,
  `ProbabilityTheory.IsMultiItoProcess.integral_eq`,
  `ProbabilityTheory.IsMultiItoProcess.memLp_timeMeasure`,
  `ProbabilityTheory.IsMultiItoProcess.brownianIntegrable`
* `ProbabilityTheory.IsMultiItoProcess.integrable_ibp_integrand`,
  `ProbabilityTheory.IsMultiItoProcess.integral_mul_sub_eq`,
  `ProbabilityTheory.IsMultiItoProcess.integral_mul_sub_eq_time_omega`,
  `ProbabilityTheory.IsMultiItoProcess.integral_mul_sub_eq_omega_time`
* `ProbabilityTheory.IsMultiItoProcess.memLp_sSup_abs_Icc`,
  `ProbabilityTheory.IsMultiItoProcess.integral_sq_sSup_abs_le`
* `ProbabilityTheory.IsMultiItoProcess.integral_sq_le_exp_of_coeff_sq_le`,
  `ProbabilityTheory.IsMultiItoProcess.integral_sq_sSup_abs_le_of_coeff_sq_le`,
  `ProbabilityTheory.IsMultiItoProcess.integral_sq_sSup_abs_le_of_zero_ae_eq`,
  `ProbabilityTheory.IsMultiItoProcess.indist_zero_of_coeff_sq_le`
* `ProbabilityTheory.exists_isMultiItoProcess_integral_mul_eq`,
  `ProbabilityTheory.exists_not_isCrossOrthogonalBrownian`

## References

* Xi Wang, Victor Solo, *Geometry-preserving Numerical Scheme for Riemannian Stochastic
  Differential Equations*, arXiv:2504.12631 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Private analytic, Fubini, and martingale orthogonality helpers -/

private lemma sq_add_three_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

private lemma memLp_and_integral_sq_setIntegral_abs_le_general
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) 2 P ∧
      ∫ ω, (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ∂P ≤
        (T : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
    (hH.memLp_timeMeasure T).integrable_sq
  have hsq_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_prod.integral_prod_right
  have habs_meas : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) P := by
    have habs_prod : Integrable (fun p : ℝ≥0 × Ω ↦ |H p.1 p.2|) ((timeMeasure T).prod P) :=
      ((hH.memLp_timeMeasure T).integrable one_le_two).abs
    simpa only [timeMeasure_eq_nnvolume_restrict] using
      habs_prod.integral_prod_right.aestronglyMeasurable
  have hae_cs : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ≤
        (T : ℝ) * ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume := by
    filter_upwards [hsq_prod.prod_left_ae,
      ((hH.memLp_timeMeasure T).integrable one_le_two).prod_left_ae] with ω hωsq hωm
    exact sq_setIntegral_Ioc_abs_le
      ((memLp_two_iff_integrable_sq hωm.aestronglyMeasurable).mpr hωsq)
  have hsq_le : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2) P :=
    (hsq_int.const_mul (T : ℝ)).mono' (habs_meas.pow 2) (hae_cs.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  refine ⟨(memLp_two_iff_integrable_sq habs_meas).mpr hsq_le, ?_⟩
  calc ∫ ω, (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ∂P
      ≤ ∫ ω, (T : ℝ) * (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ∂P :=
        integral_mono_ae hsq_le (hsq_int.const_mul (T : ℝ)) hae_cs
    _ = (T : ℝ) * ∫ ω, (∫ s, (H s ω) ^ 2 ∂(timeMeasure T)) ∂P := by
        rw [integral_const_mul]; simp only [timeMeasure_eq_nnvolume_restrict]
    _ = (T : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
        rw [integral_prod_symm _ hsq_prod]

private lemma memLp_and_integral_sq_integral_Ioc_le_general
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P ∧
      ∫ ω, (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2 ∂P ≤
        (t : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  obtain ⟨habs_lp, habs_le⟩ := memLp_and_integral_sq_setIntegral_abs_le_general hH t
  have hle_pw (ω : Ω) :
      |∫ s in Set.Ioc 0 t, H s ω ∂nnvolume| ≤ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)
  have hmem : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P :=
    habs_lp.mono
      ((((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted t).mono
        (ℱ.le t)).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        exact hle_pw ω)
  refine ⟨hmem, (integral_mono_ae hmem.integrable_sq habs_lp.integrable_sq
    (.of_forall fun ω ↦ by
      dsimp only; rw [← sq_abs (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle_pw ω) 2)).trans habs_le⟩

private lemma integral_timeMeasure_sq_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) {s T : ℝ≥0} (hsT : s ≤ T) :
    ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) ≤
      ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  have hle_m : (timeMeasure s).prod P ≤ (timeMeasure T).prod P :=
    Measure.prod_mono (by
      rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
      exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl) le_rfl
  exact integral_mono_measure hle_m (.of_forall fun _ ↦ sq_nonneg _)
    (hH.memLp_timeMeasure T).integrable_sq

private lemma memLp_prod_of_uniform_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable ℱ H) (T : ℝ≥0) {C : ℝ}
    (hL2 : ∀ s ≤ T, MemLp (H s) 2 P ∧ ∫ ω, (H s ω) ^ 2 ∂P ≤ C) :
    MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
  have hm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral,
    lintegral_prod (fun a ↦ ‖Function.uncurry H a ^ 2‖ₑ) (hm.pow 2).eNorm]
  have hle_tot :
      ∫⁻ t, ∫⁻ ω, ‖(H t ω) ^ 2‖ₑ ∂P ∂(timeMeasure T) ≤
        ENNReal.ofReal (max 0 C) * (timeMeasure T) Set.univ := by
    rw [← lintegral_const]; refine lintegral_mono_ae ?_
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨hmem, hle⟩ := hL2 s hs.2
    rw [show ∫⁻ ω, ‖(H s ω) ^ 2‖ₑ ∂P = ENNReal.ofReal (∫ ω, (H s ω) ^ 2 ∂P) by
      rw [ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_right _ _))
  exact hle_tot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

private lemma memLp_timeMeasure_integral_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (Function.uncurry fun s ω ↦ ∫ u in Set.Ioc 0 s, H u ω ∂nnvolume) 2
      ((timeMeasure t).prod P) :=
  memLp_prod_of_uniform_L2 (isStronglyPredictable_integral_Ioc hH.isStronglyPredictable) t
    fun s hs ↦ by
      obtain ⟨hlp, hle⟩ := memLp_and_integral_sq_integral_Ioc_le_general hH s
      exact ⟨hlp, hle.trans (mul_le_mul (NNReal.coe_le_coe.mpr hs)
        (integral_timeMeasure_sq_mono hH hs) (integral_nonneg fun _ ↦ sq_nonneg _) t.coe_nonneg)⟩

private lemma integral_mul_martingale_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hM2 : ∀ u, MemLp (M u) 2 P)
    {s t : ℝ≥0} (hst : s ≤ t) {ξ : Ω → ℝ}
    (hξ_m : StronglyMeasurable[ℱ s] ξ) (hξ_2 : MemLp ξ 2 P) :
    ∫ ω, ξ ω * M t ω ∂P = ∫ ω, ξ ω * M s ω ∂P := by
  have hce : P[ξ * M t | ℱ s] =ᵐ[P] ξ * M s := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ s) hξ_m
      (hξ_2.integrable_mul (hM2 t)) (hM.integrable t), hM.condExp_ae_eq hst] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, Pi.mul_apply]
  change ∫ ω, (ξ * M t) ω ∂P = ∫ ω, (ξ * M s) ω ∂P
  rw [← integral_condExp (ℱ.le s), integral_congr_ae hce]

/-- Deterministic Lebesgue integration by parts for two `L¹(timeMeasure t)` functions `f, g` on
`(0, t]`. -/
private lemma mul_setIntegral_Ioc_eq {f g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : Integrable f (timeMeasure t)) (hg : Integrable g (timeMeasure t)) :
    (∫ s in Set.Ioc 0 t, f s ∂nnvolume) * (∫ u in Set.Ioc 0 t, g u ∂nnvolume) =
      ∫ s in Set.Ioc 0 t,
        ((∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s +
          (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) ∂nnvolume := by
  let μ := timeMeasure t
  have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (μ.prod μ) := hf.mul_prod hg
  let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2}
  let S₂ : Set (ℝ≥0 × ℝ≥0) := {p | p.2 < p.1}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
  have hunion : S₁ ∪ S₂ = Set.univ := by ext ⟨u, s⟩; simp [S₁, S₂, le_or_gt]
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ⟨u, s⟩ h1 h2 ↦ not_lt.mpr h1 h2
  have hsplit : ∫ p, f p.1 * g p.2 ∂(μ.prod μ) =
      (∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ)) + ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hS₂ hprod.integrableOn hprod.integrableOn]
  have hsec1 : ∀ s ∈ Set.Ioc 0 t,
      ∫ u, S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s) ∂μ =
        (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s := fun s hs ↦ by
    have hind : (fun u ↦ S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s)) =
        (Set.Iic s).indicator (fun u ↦ f u * g s) := by
      ext u; by_cases hus : u ≤ s <;> simp [S₁, hus]
    rw [hind, integral_indicator measurableSet_Iic, integral_mul_const]
    congr 1
    change ∫ u in Set.Iic s, f u ∂(timeMeasure t) = ∫ u in Set.Ioc 0 s, f u ∂nnvolume
    have hIic : Set.Iic s ∩ Set.Ioc 0 t = Set.Ioc 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iic, hIic]
  have hsec2 : ∀ s ∈ Set.Ioc 0 t,
      ∫ u, S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (s, u) ∂μ =
        (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s := fun s hs ↦ by
    have hind : (fun u ↦ S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (s, u)) =
        (Set.Iio s).indicator (fun u ↦ g u * f s) := by
      ext u; by_cases hus : u < s <;> simp [S₂, hus, mul_comm]
    rw [hind, integral_indicator measurableSet_Iio, integral_mul_const]
    congr 1
    change ∫ u in Set.Iio s, g u ∂(timeMeasure t) = ∫ u in Set.Ioc 0 s, g u ∂nnvolume
    have hIio : Set.Iio s ∩ Set.Ioc 0 t = Set.Ioo 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iio, hIio]
    have hdiff : Set.Ioc (0 : ℝ≥0) s \ Set.Ioo 0 s ⊆ {s} := fun u ⟨⟨hu0, hus⟩, hnot⟩ ↦
      le_antisymm hus (le_of_not_gt fun hlt ↦ hnot ⟨hu0, hlt⟩)
    have hsing : nnvolume {s} = 0 := by
      rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
        Set.image_singleton, Real.volume_singleton]
    have hempty : Set.Ioo (0 : ℝ≥0) s \ Set.Ioc 0 s = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨hu, hnot⟩ ↦ hnot (Set.Ioo_subset_Ioc_self hu)
    exact setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr
      ⟨by rw [hempty, measure_empty], measure_mono_null hdiff hsing⟩)
  have hae_mem : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 t := by
    change ∀ᵐ s ∂(timeMeasure t), s ∈ Set.Ioc 0 t
    rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc
  have h1 : ∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ) =
      ∫ s, (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s ∂μ := by
    rw [← integral_indicator hS₁, integral_prod_symm _ (hprod.indicator hS₁)]
    exact integral_congr_ae (hae_mem.mono hsec1)
  have h2 : ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) =
      ∫ s, (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s ∂μ := by
    rw [← integral_indicator hS₂, integral_prod _ (hprod.indicator hS₂)]
    exact integral_congr_ae (hae_mem.mono hsec2)
  have hint1 : Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s) μ :=
    (hprod.indicator hS₁).integral_prod_right.congr (hae_mem.mono hsec1)
  have hint2 : Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) μ :=
    (hprod.indicator hS₂).integral_prod_left.congr (hae_mem.mono hsec2)
  have hprod_mul : (∫ s in Set.Ioc 0 t, f s ∂nnvolume) * (∫ u in Set.Ioc 0 t, g u ∂nnvolume) =
      ∫ p, f p.1 * g p.2 ∂(μ.prod μ) := by
    rw [← timeMeasure_eq_nnvolume_restrict]
    exact (integral_prod_mul (μ := μ) (ν := μ) f g).symm
  rw [hprod_mul, hsplit, h1, h2, ← integral_add hint1 hint2]
  change ∫ s, _ ∂(timeMeasure t) = _
  rw [timeMeasure_eq_nnvolume_restrict]

/-! ### 2. Cross-orthogonality and general $L^2$ multi-Brownian Itô processes -/

section Definitions

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- Pairwise $L^2$-orthogonality of Brownian Itô integrals driven by distinct components of a
family of filtered Brownian motions $W = (W^{(j)})_{j \in \iota}$ on $(\Omega, \mathcal{F}, P)$:
for all $j_1 \ne j_2$, all `BrownianIntegrable` integrands $H_1, H_2$, and every horizon $t \ge 0$,
$\mathbb{E}\bigl[\bigl(\int_0^t H_1\,dW^{(j_1)}\bigr)
\bigl(\int_0^t H_2\,dW^{(j_2)}\bigr)\bigr] = 0$. -/
def IsCrossOrthogonalBrownian (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P) : Prop :=
  ∀ j₁ j₂ : ι, j₁ ≠ j₂ →
    ∀ H₁ H₂ : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P H₁ → BrownianIntegrable ℱ P H₂ →
      ∀ t : ℝ≥0, ∫ ω, (hW j₁).itoIntegral H₁ t ω * (hW j₂).itoIntegral H₂ t ω ∂P = 0

/-- Definitional unfolding of `ProbabilityTheory.IsCrossOrthogonalBrownian`. -/
theorem isCrossOrthogonalBrownian_def (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P) :
    IsCrossOrthogonalBrownian ℱ W P hW =
      (∀ j₁ j₂ : ι, j₁ ≠ j₂ →
        ∀ H₁ H₂ : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P H₁ → BrownianIntegrable ℱ P H₂ →
          ∀ t : ℝ≥0, ∫ ω, (hW j₁).itoIntegral H₁ t ω * (hW j₂).itoIntegral H₂ t ω ∂P = 0) := by
  rfl

/-- Definitional `↔` characterization of `ProbabilityTheory.IsCrossOrthogonalBrownian`. -/
@[simp, grind =]
theorem isCrossOrthogonalBrownian_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P} :
    IsCrossOrthogonalBrownian ℱ W P hW ↔
      ∀ j₁ j₂ : ι, j₁ ≠ j₂ →
        ∀ H₁ H₂ : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P H₁ → BrownianIntegrable ℱ P H₂ →
          ∀ t : ℝ≥0, ∫ ω, (hW j₁).itoIntegral H₁ t ω * (hW j₂).itoIntegral H₂ t ω ∂P = 0 := by
  rfl

/-- On canonical finite-dimensional product Wiener space `MultiWienerSpace κ`, the coordinate
Brownian motions satisfy `IsCrossOrthogonalBrownian`. -/
theorem isCrossOrthogonalBrownian_multiWienerCoord {κ : Type*} [Fintype κ] :
    IsCrossOrthogonalBrownian (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k) := by
  intro k₁ k₂ hne H₁ H₂ hH₁ hH₂ t
  have hmart := martingale_itoIntegral_mul_of_ne hne hH₁ hH₂
  have hset := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  rw [Measure.restrict_univ] at hset
  have h0₁ := (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k₁).itoIntegral_zero_ae_eq
    (.of_forall (continuous_multiWienerCoord k₁)) hH₁
  rw [← hset]
  have hprod0 : (fun ω ↦
      (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k₁).itoIntegral H₁ 0 ω *
      (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k₂).itoIntegral H₂ 0 ω)
      =ᵐ[multiWienerMeasure κ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [h0₁] with ω hω
    rw [hω, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae hprod0, integral_zero]

/-- General $L^2$ multi-Brownian Itô process on a filtered probability space
$(\Omega, \mathcal{F}, P)$ driven by a finite family of filtered Brownian motions
$(W^{(j)})_{j \in \iota}$: a continuous, strongly predictable $L^2(P)$-valued process satisfying
$X_t = X_0 + \int_0^t a_s\,ds + \sum_{j \in \iota} \int_0^t b^{(j)}_s\,dW^{(j)}_s$ a.s. at every
$t \in \mathbb{R}_{\ge 0}$, where $X_0 \in L^2(\mathcal{F}_0, P)$ and
$a, b^{(j)} \in \mathrm{BrownianIntegrable}(\mathcal{F}, P)$. -/
def IsMultiItoProcess [Fintype ι] (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω)
    (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ) (a : ℝ≥0 → Ω → ℝ) (b : ι → ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyMeasurable[ℱ 0] X₀ ∧ MemLp X₀ 2 P ∧
    IsStronglyPredictable ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
    (∀ t : ℝ≥0, MemLp (X t) 2 P) ∧
    BrownianIntegrable ℱ P a ∧ (∀ j : ι, BrownianIntegrable ℱ P (b j)) ∧
    ∀ t : ℝ≥0, X t =ᵐ[P] fun ω ↦
      X₀ ω + (∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) + ∑ j : ι, (hW j).itoIntegral (b j) t ω

/-- Definitional unfolding of `ProbabilityTheory.IsMultiItoProcess`. -/
theorem isMultiItoProcess_def [Fintype ι] (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω)
    (hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P)
    (X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ) (a : ℝ≥0 → Ω → ℝ) (b : ι → ℝ≥0 → Ω → ℝ) :
    IsMultiItoProcess ℱ W P hW X X₀ a b =
      (StronglyMeasurable[ℱ 0] X₀ ∧ MemLp X₀ 2 P ∧
        IsStronglyPredictable ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        (∀ t : ℝ≥0, MemLp (X t) 2 P) ∧
        BrownianIntegrable ℱ P a ∧ (∀ j : ι, BrownianIntegrable ℱ P (b j)) ∧
        ∀ t : ℝ≥0, X t =ᵐ[P] fun ω ↦
          X₀ ω + (∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) +
            ∑ j : ι, (hW j).itoIntegral (b j) t ω) := by
  rfl

/-- Definitional `↔` characterization of `ProbabilityTheory.IsMultiItoProcess`. -/
@[simp, grind =]
theorem isMultiItoProcess_iff [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ} :
    IsMultiItoProcess ℱ W P hW X X₀ a b ↔
      StronglyMeasurable[ℱ 0] X₀ ∧ MemLp X₀ 2 P ∧
        IsStronglyPredictable ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        (∀ t : ℝ≥0, MemLp (X t) 2 P) ∧
        BrownianIntegrable ℱ P a ∧ (∀ j : ι, BrownianIntegrable ℱ P (b j)) ∧
        ∀ t : ℝ≥0, X t =ᵐ[P] fun ω ↦
          X₀ ω + (∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) +
            ∑ j : ι, (hW j).itoIntegral (b j) t ω := by
  rfl

section Projections

variable [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω}
  {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
  {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}

/-- Strong `ℱ 0`-measurability of the initial value `X₀` of an `IsMultiItoProcess`. -/
theorem IsMultiItoProcess.stronglyMeasurable_init (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) :
    StronglyMeasurable[ℱ 0] X₀ := hX.1

/-- `L²(P)` membership of the initial value `X₀` of an `IsMultiItoProcess`. -/
theorem IsMultiItoProcess.memLp_init (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) :
    MemLp X₀ 2 P := hX.2.1

/-- Strong predictability of an `IsMultiItoProcess`. -/
theorem IsMultiItoProcess.isStronglyPredictable_X (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) :
    IsStronglyPredictable ℱ X := hX.2.2.1

/-- Almost-sure sample-path continuity of an `IsMultiItoProcess`. -/
theorem IsMultiItoProcess.ae_continuous_X (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.2.2.2.1

/-- Pointwise-in-time `L²(P)` membership of an `IsMultiItoProcess`. -/
theorem IsMultiItoProcess.memLp_X (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (t : ℝ≥0) :
    MemLp (X t) 2 P := hX.2.2.2.2.1 t

/-- `BrownianIntegrable` regularity of the drift coefficient `a` of an `IsMultiItoProcess`. -/
theorem IsMultiItoProcess.brownianIntegrable_drift (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) :
    BrownianIntegrable ℱ P a := hX.2.2.2.2.2.1

/-- `BrownianIntegrable` regularity of each diffusion coefficient `b j` of an
`IsMultiItoProcess`. -/
theorem IsMultiItoProcess.brownianIntegrable_diff (hX : IsMultiItoProcess ℱ W P hW X X₀ a b)
    (j : ι) : BrownianIntegrable ℱ P (b j) := hX.2.2.2.2.2.2.1 j

/-- Almost-sure integral decomposition of an `IsMultiItoProcess` at time `t`. -/
theorem IsMultiItoProcess.ae_eq (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (t : ℝ≥0) :
    X t =ᵐ[P] fun ω ↦
      X₀ ω + (∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) + ∑ j : ι, (hW j).itoIntegral (b j) t ω :=
  hX.2.2.2.2.2.2.2 t

/-- At time `0`, an $L^2$ multi-Brownian Itô process agrees `P`-almost everywhere with its initial
value `X₀`. -/
theorem IsMultiItoProcess.zero_ae_eq (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) : X 0 =ᵐ[P] X₀ := by
  have hzero (j : ι) := (hW j).itoIntegral_zero_ae_eq (hW_cont j) (hX.brownianIntegrable_diff j)
  filter_upwards [hX.ae_eq 0, ae_all_iff.mpr hzero] with ω h1 h2
  have hsum : ∑ j : ι, (hW j).itoIntegral (b j) 0 ω = 0 := Finset.sum_eq_zero fun j _ ↦ h2 j
  simpa [hsum] using h1

variable [IsProbabilityMeasure P]

/-- Expectation identity for an $L^2$ multi-Brownian Itô process:
$\mathbb{E}[X_t] = \mathbb{E}[X_0] + \int_0^t \mathbb{E}[a_s]\,ds$. -/
theorem IsMultiItoProcess.integral_eq (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (t : ℝ≥0) :
    ∫ ω, X t ω ∂P =
      (∫ ω, X₀ ω ∂P) + ∫ s in Set.Ioc 0 t, (∫ ω, a s ω ∂P) ∂nnvolume := by
  have hX0_int : Integrable X₀ P := hX.memLp_init.integrable one_le_two
  have ha_prod : Integrable (Function.uncurry a) ((timeMeasure t).prod P) :=
    (hX.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two
  have hA_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
      ha_prod.integral_prod_right
  have hM_int : Integrable (fun ω ↦ ∑ j : ι, (hW j).itoIntegral (b j) t ω) P :=
    integrable_finsetSum Finset.univ fun j _ ↦
      ((hW j).memLp_itoIntegral (hW_cont j) (hX.brownianIntegrable_diff j) t).integrable one_le_two
  have hM_zero : ∫ ω, (∑ j : ι, (hW j).itoIntegral (b j) t ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      ((hW j).memLp_itoIntegral (hW_cont j) (hX.brownianIntegrable_diff j) t).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦
      (hW j).integral_itoIntegral_eq_zero (hW_cont j) (hX.brownianIntegrable_diff j) t
  have hfub : ∫ ω, (∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) ∂P =
      ∫ s in Set.Ioc 0 t, (∫ ω, a s ω ∂P) ∂nnvolume := by
    have heq := (integral_prod_symm (Function.uncurry a) ha_prod).symm.trans
      (integral_prod (Function.uncurry a) ha_prod)
    simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using heq
  have h12 : Integrable (fun ω ↦ X₀ ω + ∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) P :=
    hX0_int.add hA_int
  rw [integral_congr_ae (hX.ae_eq t), integral_add h12 hM_int,
    integral_add hX0_int hA_int, hM_zero, add_zero, hfub]

/-- Uniform second-moment bound on `[0, T]` for an $L^2$ multi-Brownian Itô process:
$\mathbb{E}[X_s^2] \le 3\mathbb{E}[X_0^2] + 3 T \mathbb{E}[\int_0^T a_u^2\,du]
+ 3 |\iota| \sum_{j \in \iota} \mathbb{E}[\int_0^T (b^{(j)}_u)^2\,du]$ for every $s \le T$. -/
theorem IsMultiItoProcess.integral_sq_le_of_le
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) {s T : ℝ≥0} (hsT : s ≤ T) :
    ∫ ω, (X s ω) ^ 2 ∂P ≤
      3 * (∫ ω, (X₀ ω) ^ 2 ∂P) +
        3 * (T : ℝ) * (∫ p, (a p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) +
        3 * (Fintype.card ι : ℝ) * ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  let A (ω : Ω) : ℝ := ∫ u in Set.Ioc 0 s, a u ω ∂nnvolume
  let M (ω : Ω) : ℝ := ∑ j : ι, (hW j).itoIntegral (b j) s ω
  obtain ⟨hA_lp, hA_sq⟩ :=
    memLp_and_integral_sq_integral_Ioc_le_general hX.brownianIntegrable_drift s
  have hM_lp : MemLp M 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦
      (hW j).memLp_itoIntegral (hW_cont j) (hX.brownianIntegrable_diff j) s
  have hM_sq : ∫ ω, (M ω) ^ 2 ∂P ≤
      (Fintype.card ι : ℝ) * ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) := by
    have hsum_int : Integrable (fun ω ↦ ∑ j : ι, ((hW j).itoIntegral (b j) s ω) ^ 2) P :=
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hW j).memLp_itoIntegral (hW_cont j) (hX.brownianIntegrable_diff j) s).integrable_sq
    calc ∫ ω, (M ω) ^ 2 ∂P
        ≤ ∫ ω, (Fintype.card ι : ℝ) * ∑ j : ι, ((hW j).itoIntegral (b j) s ω) ^ 2 ∂P :=
          integral_mono_ae hM_lp.integrable_sq (hsum_int.const_mul _)
            (.of_forall fun ω ↦ by
              simpa only [M, Finset.card_univ] using
                sq_finset_sum_le_card_mul_sum_sq Finset.univ fun j ↦ (hW j).itoIntegral (b j) s ω)
      _ = (Fintype.card ι : ℝ) * ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
            ((hW j).memLp_itoIntegral (hW_cont j) (hX.brownianIntegrable_diff j) s).integrable_sq]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦
            (hW j).integral_sq_itoIntegral (hW_cont j) (hX.brownianIntegrable_diff j) s
  have h1 : Integrable (fun ω ↦ 3 * (X₀ ω) ^ 2) P := hX.memLp_init.integrable_sq.const_mul 3
  have h2 : Integrable (fun ω ↦ 3 * (A ω) ^ 2) P := hA_lp.integrable_sq.const_mul 3
  have h3 : Integrable (fun ω ↦ 3 * (M ω) ^ 2) P := hM_lp.integrable_sq.const_mul 3
  have h12 : Integrable (fun ω ↦ 3 * (X₀ ω) ^ 2 + 3 * (A ω) ^ 2) P := h1.add h2
  have hX_sq : ∫ ω, (X s ω) ^ 2 ∂P ≤
      3 * (∫ ω, (X₀ ω) ^ 2 ∂P) + 3 * (∫ ω, (A ω) ^ 2 ∂P) + 3 * (∫ ω, (M ω) ^ 2 ∂P) := by
    calc ∫ ω, (X s ω) ^ 2 ∂P
        ≤ ∫ ω, (3 * (X₀ ω) ^ 2 + 3 * (A ω) ^ 2 + 3 * (M ω) ^ 2) ∂P :=
          integral_mono_ae (hX.memLp_X s).integrable_sq (h12.add h3)
            ((hX.ae_eq s).mono fun ω hω ↦ by dsimp only; rw [hω]; exact sq_add_three_le _ _ _)
      _ = 3 * (∫ ω, (X₀ ω) ^ 2 ∂P) + 3 * (∫ ω, (A ω) ^ 2 ∂P) + 3 * (∫ ω, (M ω) ^ 2 ∂P) := by
          rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul,
            integral_const_mul, integral_const_mul]
  have hA_mono : (s : ℝ) * ∫ p, (a p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) ≤
      (T : ℝ) * ∫ p, (a p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) :=
    mul_le_mul (NNReal.coe_le_coe.mpr hsT)
      (integral_timeMeasure_sq_mono hX.brownianIntegrable_drift hsT)
      (integral_nonneg fun _ ↦ sq_nonneg _) T.coe_nonneg
  have hB_mono : ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) ≤
      ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) :=
    Finset.sum_le_sum fun j _ ↦ integral_timeMeasure_sq_mono (hX.brownianIntegrable_diff j) hsT
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Every $L^2$ multi-Brownian Itô process belongs to `L²((timeMeasure T).prod P)` on every
compact horizon `T : ℝ≥0`. -/
theorem IsMultiItoProcess.memLp_timeMeasure
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) :=
  memLp_prod_of_uniform_L2 hX.isStronglyPredictable_X T fun s hsT ↦
    ⟨hX.memLp_X s, hX.integral_sq_le_of_le hW_cont hsT⟩

/-- Every $L^2$ multi-Brownian Itô process is `BrownianIntegrable ℱ P`. -/
theorem IsMultiItoProcess.brownianIntegrable
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) :
    BrownianIntegrable ℱ P X :=
  ⟨hX.isStronglyPredictable_X, fun T ↦ by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def] using
      hX.memLp_timeMeasure hW_cont T⟩

end Projections

/-- Bridge from locally bounded multi-Brownian Itô processes on `MultiWienerSpace κ` to the general
$L^2$ multi-Brownian Itô process predicate `IsMultiItoProcess`, assuming initial measurability
`StronglyMeasurable[multiWienerFiltration κ 0] X₀`. -/
theorem IsBoundedMultiItoProcess.isMultiItoProcess {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b)
    (hX₀_m : StronglyMeasurable[multiWienerFiltration κ 0] X₀) :
    IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      X X₀ a b := by
  have hX_lp (t : ℝ≥0) : MemLp (X t) 2 (multiWienerMeasure κ) := by
    obtain ⟨M, hM⟩ := hX.local_bound_X t
    exact MemLp.of_bound
      (((hX.isStronglyPredictable_X.stronglyAdapted t).mono
        ((multiWienerFiltration κ).le t)).aestronglyMeasurable)
      M (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hM t le_rfl ω)
  refine ⟨hX₀_m, (hX_lp 0).ae_eq hX.zero_ae_eq, hX.isStronglyPredictable_X, hX.ae_continuous_X,
    hX_lp, brownianIntegrable_of_local_bound hX.isStronglyPredictable_drift hX.local_bound_drift,
    fun k ↦ hX.brownianIntegrable_diff k, fun t ↦ ?_⟩
  simpa only [multiItoIntegral_apply] using hX.ae_eq t

end Definitions

/-! ### 3. Full $L^2$ Multi-Brownian Itô Integration-by-Parts Expectation Formula -/

section ExpectationProductRule

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}

/-- Helper: $L^2$ orthogonality expansion for the product of two finite sums of cross-orthogonal
Itô integrals. -/
private lemma integral_multiItoSum_mul_eq
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {b d : ι → ℝ≥0 → Ω → ℝ}
    (hb : ∀ j, BrownianIntegrable ℱ P (b j)) (hd : ∀ j, BrownianIntegrable ℱ P (d j))
    (t : ℝ≥0) :
    ∫ ω, (∑ j : ι, (hW j).itoIntegral (b j) t ω) * (∑ j : ι, (hW j).itoIntegral (d j) t ω) ∂P =
      ∫ p, (∑ j : ι, b j p.1 p.2 * d j p.1 p.2) ∂((timeMeasure t).prod P) := by
  have hMN_sum : (fun ω ↦ (∑ j : ι, (hW j).itoIntegral (b j) t ω) *
      (∑ j : ι, (hW j).itoIntegral (d j) t ω)) = fun ω ↦ ∑ p : ι × ι,
        (hW p.1).itoIntegral (b p.1) t ω * (hW p.2).itoIntegral (d p.2) t ω := by
    ext ω; simp only [Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have hp_int (p : ι × ι) : Integrable (fun ω ↦
      (hW p.1).itoIntegral (b p.1) t ω * (hW p.2).itoIntegral (d p.2) t ω) P :=
    ((hW p.1).memLp_itoIntegral (hW_cont p.1) (hb p.1) t).integrable_mul
      ((hW p.2).memLp_itoIntegral (hW_cont p.2) (hd p.2) t)
  rw [hMN_sum, integral_finsetSum Finset.univ fun p _ ↦ hp_int p, Fintype.sum_prod_type]
  have hdiag : ∀ j : ι, ∑ k : ι,
      ∫ ω, (hW j).itoIntegral (b j) t ω * (hW k).itoIntegral (d k) t ω ∂P =
      ∫ p, b j p.1 p.2 * d j p.1 p.2 ∂((timeMeasure t).prod P) := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · exact (hW j).integral_mul_itoIntegral (hW_cont j) (hb j) (hd j) t
    · intro k _ hkj; exact hW_orth j k hkj.symm (b j) (d k) (hb j) (hd k) t
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hdiag]
  exact (integral_finsetSum Finset.univ
    (f := fun (j : ι) (p : ℝ≥0 × Ω) ↦ b j p.1 p.2 * d j p.1 p.2) fun j _ ↦
    ((hb j).memLp_timeMeasure t).integrable_mul ((hd j).memLp_timeMeasure t)).symm

variable [IsProbabilityMeasure P]

/-- Cross-term identity between a drift integral `A_t = ∫_0^t a_s ds` and an `L²(P)` martingale
`N`: `E[A_t * N_t] = ∫_{(0, t] × Ω} a_s * N_s d(timeMeasure t × P)`. -/
private lemma integral_drift_mul_martingale_eq
    {a N : ℝ≥0 → Ω → ℝ} (ha : BrownianIntegrable ℱ P a)
    (hN_mart : Martingale N ℱ P) (hN2 : ∀ u, MemLp (N u) 2 P)
    (hN_prod : ∀ T : ℝ≥0, MemLp (Function.uncurry N) 2 ((timeMeasure T).prod P)) (t : ℝ≥0) :
    ∫ ω, (∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) * N t ω ∂P =
      ∫ p, a p.1 p.2 * N p.1 p.2 ∂((timeMeasure t).prod P) := by
  have haN_t : Integrable (fun p : ℝ≥0 × Ω ↦ a p.1 p.2 * N t p.2) ((timeMeasure t).prod P) :=
    (ha.memLp_timeMeasure t).integrable_mul ((hN2 t).comp_snd (timeMeasure t))
  have haN_diag : Integrable (fun p : ℝ≥0 × Ω ↦ a p.1 p.2 * N p.1 p.2)
      ((timeMeasure t).prod P) :=
    (ha.memLp_timeMeasure t).integrable_mul (hN_prod t)
  have hfub1 : ∫ ω, (∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) * N t ω ∂P =
      ∫ s, (∫ ω, a s ω * N t ω ∂P) ∂(timeMeasure t) := by
    have heq := (integral_prod_symm (fun p : ℝ≥0 × Ω ↦ a p.1 p.2 * N t p.2) haN_t).symm.trans
      (integral_prod (fun p : ℝ≥0 × Ω ↦ a p.1 p.2 * N t p.2) haN_t)
    simpa only [timeMeasure_eq_nnvolume_restrict, integral_mul_const] using heq
  rw [hfub1, integral_prod (fun p : ℝ≥0 × Ω ↦ a p.1 p.2 * N p.1 p.2) haN_diag]
  have hs_le : ∀ᵐ s ∂(timeMeasure t), s ≤ t := by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hs.2
  refine integral_congr_ae ?_
  filter_upwards [(ha.memLp_timeMeasure t).ae_memLp_prod_right, hs_le] with s hs_lp hst
  exact integral_mul_martingale_eq hN_mart hN2 hst
    (ha.isStronglyPredictable.stronglyAdapted s) hs_lp

/-- Drift-drift integration-by-parts expectation identity. -/
private lemma integral_drift_mul_drift_eq
    {a c : ℝ≥0 → Ω → ℝ} (ha : BrownianIntegrable ℱ P a) (hc : BrownianIntegrable ℱ P c)
    (t : ℝ≥0) :
    let A : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ u in Set.Ioc 0 s, a u ω ∂nnvolume
    let C : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ u in Set.Ioc 0 s, c u ω ∂nnvolume
    ∫ ω, A t ω * C t ω ∂P =
      ∫ p, (A p.1 p.2 * c p.1 p.2 + C p.1 p.2 * a p.1 p.2) ∂((timeMeasure t).prod P) := by
  intro A C
  have hAC_int : Integrable (fun p : ℝ≥0 × Ω ↦ A p.1 p.2 * c p.1 p.2 + C p.1 p.2 * a p.1 p.2)
      ((timeMeasure t).prod P) :=
    ((memLp_timeMeasure_integral_Ioc ha t).integrable_mul (hc.memLp_timeMeasure t)).add
      ((memLp_timeMeasure_integral_Ioc hc t).integrable_mul (ha.memLp_timeMeasure t))
  rw [integral_prod_symm _ hAC_int]
  refine integral_congr_ae ?_
  filter_upwards [((ha.memLp_timeMeasure t).integrable one_le_two).prod_left_ae,
    ((hc.memLp_timeMeasure t).integrable one_le_two).prod_left_ae] with ω hωa hωc
  dsimp only [A, C]
  rw [mul_setIntegral_Ioc_eq (f := fun s ↦ a s ω) (g := fun s ↦ c s ω) hωa hωc,
    ← timeMeasure_eq_nnvolume_restrict]

/-- Finite sum of Brownian Itô integrals is a continuous strongly predictable $L^2(P)$ martingale
belonging to `L²((timeMeasure T).prod P)` on every horizon `T`. -/
private lemma multiItoSum_props (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {b : ι → ℝ≥0 → Ω → ℝ} (hb : ∀ j : ι, BrownianIntegrable ℱ P (b j)) :
    let M : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑ j : ι, (hW j).itoIntegral (b j) s ω
    Martingale M ℱ P ∧ IsStronglyPredictable ℱ M ∧ (∀ s : ℝ≥0, MemLp (M s) 2 P) ∧
      (∀ T : ℝ≥0, MemLp (Function.uncurry M) 2 ((timeMeasure T).prod P)) ∧
      (∀ᵐ ω ∂P, M 0 ω = 0) := by
  intro M
  have hM_mart : Martingale M ℱ P := by
    refine ⟨fun s ↦ Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((hW j).martingale_itoIntegral (hW_cont j) (hb j)).stronglyAdapted s,
      fun {s u} hsu ↦ ?_⟩
    rw [show M u = ∑ j : ι, (hW j).itoIntegral (b j) u by ext ω; simp [M]]
    filter_upwards [condExp_finsetSum (m := ℱ s) (s := Finset.univ) fun j _ ↦
        ((hW j).martingale_itoIntegral (hW_cont j) (hb j)).integrable u,
      ae_all_iff.mpr fun j : ι ↦
        ((hW j).martingale_itoIntegral (hW_cont j) (hb j)).condExp_ae_eq hsu] with ω h1 h2
    rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hM_pred : IsStronglyPredictable ℱ M := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [show Function.uncurry M =
        ∑ j : ι, Function.uncurry ((hW j).itoIntegral (b j)) by ext ⟨s, ω⟩; simp [M]]
    exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
      (hW j).isStronglyPredictable_itoIntegral (hW_cont j) (hb j)
  have hM2 (s : ℝ≥0) : MemLp (M s) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hW j).memLp_itoIntegral (hW_cont j) (hb j) s
  have hM_prod (T : ℝ≥0) : MemLp (Function.uncurry M) 2 ((timeMeasure T).prod P) :=
    memLp_prod_of_uniform_L2 hM_pred T fun s hsT ↦ by
      refine ⟨hM2 s, ?_⟩
      have hsum_int : Integrable (fun ω ↦ ∑ j : ι, ((hW j).itoIntegral (b j) s ω) ^ 2) P :=
        integrable_finsetSum Finset.univ fun j _ ↦
          ((hW j).memLp_itoIntegral (hW_cont j) (hb j) s).integrable_sq
      calc ∫ ω, (M s ω) ^ 2 ∂P
          ≤ ∫ ω, (Fintype.card ι : ℝ) * ∑ j : ι, ((hW j).itoIntegral (b j) s ω) ^ 2 ∂P :=
            integral_mono_ae (hM2 s).integrable_sq (hsum_int.const_mul _)
              (.of_forall fun ω ↦ by
                simpa only [M, Finset.card_univ] using
                  sq_finset_sum_le_card_mul_sum_sq Finset.univ fun j ↦
                    (hW j).itoIntegral (b j) s ω)
        _ = (Fintype.card ι : ℝ) * ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
              ((hW j).memLp_itoIntegral (hW_cont j) (hb j) s).integrable_sq]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦
              (hW j).integral_sq_itoIntegral (hW_cont j) (hb j) s
        _ ≤ (Fintype.card ι : ℝ) * ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ integral_timeMeasure_sq_mono (hb j) hsT)
              (Nat.cast_nonneg _)
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun j : ι ↦
      (hW j).itoIntegral_zero_ae_eq (hW_cont j) (hb j)] with ω hω
    exact Finset.sum_eq_zero fun j _ ↦ hω j
  exact ⟨hM_mart, hM_pred, hM2, hM_prod, hM0⟩

/-- Integrability of the Itô integration-by-parts integrand
`(s, ω) ↦ X_s c_s + Y_s a_s + ∑_j b_{j,s} d_{j,s}` on `(timeMeasure t).prod P`. -/
theorem IsMultiItoProcess.integrable_ibp_integrand
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ} {a c : ℝ≥0 → Ω → ℝ} {b d : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (hY : IsMultiItoProcess ℱ W P hW Y Y₀ c d)
    (t : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦
        X p.1 p.2 * c p.1 p.2 + Y p.1 p.2 * a p.1 p.2 +
          ∑ j : ι, b j p.1 p.2 * d j p.1 p.2)
      ((timeMeasure t).prod P) :=
  (((hX.memLp_timeMeasure hW_cont t).integrable_mul
      (hY.brownianIntegrable_drift.memLp_timeMeasure t)).add
    ((hY.memLp_timeMeasure hW_cont t).integrable_mul
      (hX.brownianIntegrable_drift.memLp_timeMeasure t))).add
    (integrable_finsetSum Finset.univ fun j _ ↦
      ((hX.brownianIntegrable_diff j).memLp_timeMeasure t).integrable_mul
        ((hY.brownianIntegrable_diff j).memLp_timeMeasure t))

/-- **Full $L^2$ multi-Brownian Itô integration-by-parts expectation formula (product-measure
form)**: for any two $L^2$ multi-Brownian Itô processes $X, Y$ driven by a pairwise
cross-orthogonal family of continuous filtered Brownian motions $(W^{(j)})_{j \in \iota}$,
$$\mathbb{E}[X_t Y_t] - \mathbb{E}[X_0 Y_0]
  = \int_{(0, t] \times \Omega}
    \Bigl(X_s c_s + Y_s a_s + \sum_{j \in \iota} b^{(j)}_s d^{(j)}_s\Bigr)\,
    \mathrm{d}(\mathrm{timeMeasure}\,t \otimes P).$$ -/
theorem IsMultiItoProcess.integral_mul_sub_eq
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ} {a c : ℝ≥0 → Ω → ℝ} {b d : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (hY : IsMultiItoProcess ℱ W P hW Y Y₀ c d)
    (t : ℝ≥0) :
    (∫ ω, X t ω * Y t ω ∂P) - (∫ ω, X₀ ω * Y₀ ω ∂P) =
      ∫ p, (X p.1 p.2 * c p.1 p.2 + Y p.1 p.2 * a p.1 p.2 +
        ∑ j : ι, b j p.1 p.2 * d j p.1 p.2) ∂((timeMeasure t).prod P) := by
  let μ := (timeMeasure t).prod P
  let A : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ u in Set.Ioc 0 s, a u ω ∂nnvolume
  let C : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ u in Set.Ioc 0 s, c u ω ∂nnvolume
  let M : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑ j : ι, (hW j).itoIntegral (b j) s ω
  let N : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∑ j : ι, (hW j).itoIntegral (d j) s ω
  obtain ⟨hM_mart, hM_pred, hM2, hM_prod, hM0⟩ :=
    multiItoSum_props (hW := hW) hW_cont hX.brownianIntegrable_diff
  obtain ⟨hN_mart, hN_pred, hN2, hN_prod, hN0⟩ :=
    multiItoSum_props (hW := hW) hW_cont hY.brownianIntegrable_diff
  have hA2 (s : ℝ≥0) : MemLp (A s) 2 P :=
    (memLp_and_integral_sq_integral_Ioc_le_general hX.brownianIntegrable_drift s).1
  have hC2 (s : ℝ≥0) : MemLp (C s) 2 P :=
    (memLp_and_integral_sq_integral_Ioc_le_general hY.brownianIntegrable_drift s).1
  have hA_prod : MemLp (Function.uncurry A) 2 μ :=
    memLp_timeMeasure_integral_Ioc hX.brownianIntegrable_drift t
  have hC_prod : MemLp (Function.uncurry C) 2 μ :=
    memLp_timeMeasure_integral_Ioc hY.brownianIntegrable_drift t
  let L3 : Fin 3 → Ω → ℝ | 0 => X₀ | 1 => A t | 2 => M t
  let R3 : Fin 3 → Ω → ℝ | 0 => Y₀ | 1 => C t | 2 => N t
  have hL3 (i : Fin 3) : MemLp (L3 i) 2 P := by
    fin_cases i <;> [exact hX.memLp_init; exact hA2 t; exact hM2 t]
  have hR3 (j : Fin 3) : MemLp (R3 j) 2 P := by
    fin_cases j <;> [exact hY.memLp_init; exact hC2 t; exact hN2 t]
  have hexpand : ∫ ω, X t ω * Y t ω ∂P =
      (∫ ω, X₀ ω * Y₀ ω ∂P) + (∫ ω, X₀ ω * C t ω ∂P) + (∫ ω, X₀ ω * N t ω ∂P) +
      (∫ ω, A t ω * Y₀ ω ∂P) + (∫ ω, A t ω * C t ω ∂P) + (∫ ω, A t ω * N t ω ∂P) +
      (∫ ω, M t ω * Y₀ ω ∂P) + (∫ ω, M t ω * C t ω ∂P) + (∫ ω, M t ω * N t ω ∂P) := by
    have hae_mul : (fun ω ↦ X t ω * Y t ω) =ᵐ[P]
        fun ω ↦ ∑ p : Fin 3 × Fin 3, L3 p.1 ω * R3 p.2 ω := by
      filter_upwards [hX.ae_eq t, hY.ae_eq t] with ω hx hy
      rw [hx, hy, Fintype.sum_prod_type]; simp only [Fin.sum_univ_three, L3, R3, A, C, M, N]; ring
    rw [integral_congr_ae hae_mul,
      integral_finsetSum Finset.univ fun p _ ↦ (hL3 p.1).integrable_mul (hR3 p.2),
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, L3, R3]; ring
  have hterm2 : ∫ ω, X₀ ω * C t ω ∂P = ∫ p, X₀ p.2 * c p.1 p.2 ∂μ := by
    have hint : Integrable (fun p : ℝ≥0 × Ω ↦ X₀ p.2 * c p.1 p.2) μ :=
      (hX.memLp_init.comp_snd (timeMeasure t)).integrable_mul
        (hY.brownianIntegrable_drift.memLp_timeMeasure t)
    refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans (integral_prod_symm _ hint).symm
    dsimp only [C]; rw [← integral_const_mul, ← timeMeasure_eq_nnvolume_restrict]
  have hterm3 : ∫ ω, X₀ ω * N t ω ∂P = 0 := by
    rw [integral_mul_martingale_eq hN_mart hN2 zero_le hX.stronglyMeasurable_init hX.memLp_init]
    have hz : (fun ω ↦ X₀ ω * N 0 ω) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hN0.mono fun _ hω ↦ by dsimp only [N] at hω ⊢; rw [hω, mul_zero]
    rw [integral_congr_ae hz, integral_zero]
  have hterm4 : ∫ ω, A t ω * Y₀ ω ∂P = ∫ p, Y₀ p.2 * a p.1 p.2 ∂μ := by
    have hint : Integrable (fun p : ℝ≥0 × Ω ↦ Y₀ p.2 * a p.1 p.2) μ :=
      (hY.memLp_init.comp_snd (timeMeasure t)).integrable_mul
        (hX.brownianIntegrable_drift.memLp_timeMeasure t)
    refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans (integral_prod_symm _ hint).symm
    dsimp only [A]; rw [mul_comm, ← integral_const_mul, ← timeMeasure_eq_nnvolume_restrict]
  have hterm5 := integral_drift_mul_drift_eq hX.brownianIntegrable_drift
    hY.brownianIntegrable_drift t
  have hterm6 : ∫ ω, A t ω * N t ω ∂P = ∫ p, N p.1 p.2 * a p.1 p.2 ∂μ := by
    rw [integral_drift_mul_martingale_eq hX.brownianIntegrable_drift hN_mart hN2 hN_prod t]
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  have hterm7 : ∫ ω, M t ω * Y₀ ω ∂P = 0 := by
    rw [integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _),
      integral_mul_martingale_eq hM_mart hM2 zero_le hY.stronglyMeasurable_init hY.memLp_init]
    have hz : (fun ω ↦ Y₀ ω * M 0 ω) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hM0.mono fun _ hω ↦ by dsimp only [M] at hω ⊢; rw [hω, mul_zero]
    rw [integral_congr_ae hz, integral_zero]
  have hterm8 : ∫ ω, M t ω * C t ω ∂P = ∫ p, M p.1 p.2 * c p.1 p.2 ∂μ := by
    rw [integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _),
      integral_drift_mul_martingale_eq hY.brownianIntegrable_drift hM_mart hM2 hM_prod t]
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  have hterm9 := integral_multiItoSum_mul_eq hW_cont hW_orth hX.brownianIntegrable_diff
    hY.brownianIntegrable_diff t
  let U6 : Fin 6 → ℝ≥0 × Ω → ℝ
    | 0 => fun p ↦ X₀ p.2 * c p.1 p.2
    | 1 => fun p ↦ Y₀ p.2 * a p.1 p.2
    | 2 => fun p ↦ A p.1 p.2 * c p.1 p.2 + C p.1 p.2 * a p.1 p.2
    | 3 => fun p ↦ N p.1 p.2 * a p.1 p.2
    | 4 => fun p ↦ M p.1 p.2 * c p.1 p.2
    | 5 => fun p ↦ ∑ j : ι, b j p.1 p.2 * d j p.1 p.2
  have hU6_int (i : Fin 6) : Integrable (U6 i) μ := by
    fin_cases i
    · exact (hX.memLp_init.comp_snd (timeMeasure t)).integrable_mul
        (hY.brownianIntegrable_drift.memLp_timeMeasure t)
    · exact (hY.memLp_init.comp_snd (timeMeasure t)).integrable_mul
        (hX.brownianIntegrable_drift.memLp_timeMeasure t)
    · exact (hA_prod.integrable_mul (hY.brownianIntegrable_drift.memLp_timeMeasure t)).add
        (hC_prod.integrable_mul (hX.brownianIntegrable_drift.memLp_timeMeasure t))
    · exact (hN_prod t).integrable_mul (hX.brownianIntegrable_drift.memLp_timeMeasure t)
    · exact (hM_prod t).integrable_mul (hY.brownianIntegrable_drift.memLp_timeMeasure t)
    · exact integrable_finsetSum Finset.univ fun j _ ↦
        ((hX.brownianIntegrable_diff j).memLp_timeMeasure t).integrable_mul
          ((hY.brownianIntegrable_diff j).memLp_timeMeasure t)
  have hsum_eq : (∫ ω, X t ω * Y t ω ∂P) - (∫ ω, X₀ ω * Y₀ ω ∂P) =
      ∫ p, (∑ i : Fin 6, U6 i p) ∂μ := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hU6_int i, Fin.sum_univ_six]
    dsimp only [U6, A, C, M, N] at hterm5 hterm9 ⊢
    linarith [hexpand, hterm2, hterm3, hterm4, hterm5, hterm6, hterm7, hterm8, hterm9]
  rw [hsum_eq]
  have hX_ae_prod : (fun p : ℝ≥0 × Ω ↦ X p.1 p.2) =ᵐ[μ] fun p ↦ X₀ p.2 + A p.1 p.2 + M p.1 p.2 :=
    (Measure.ae_prod_iff_ae_ae <| measurableSet_eq_fun
      (hX.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
      ((((hX.stronglyMeasurable_init.mono (ℱ.le 0)).measurable.comp measurable_snd).add
        (isStronglyPredictable_integral_Ioc hX.brownianIntegrable_drift.isStronglyPredictable
          |>.mono ℱ.predictable_le_prod).measurable).add
        (hM_pred.mono ℱ.predictable_le_prod).measurable)).mpr (.of_forall fun s ↦ hX.ae_eq s)
  have hY_ae_prod : (fun p : ℝ≥0 × Ω ↦ Y p.1 p.2) =ᵐ[μ] fun p ↦ Y₀ p.2 + C p.1 p.2 + N p.1 p.2 :=
    (Measure.ae_prod_iff_ae_ae <| measurableSet_eq_fun
      (hY.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
      ((((hY.stronglyMeasurable_init.mono (ℱ.le 0)).measurable.comp measurable_snd).add
        (isStronglyPredictable_integral_Ioc hY.brownianIntegrable_drift.isStronglyPredictable
          |>.mono ℱ.predictable_le_prod).measurable).add
        (hN_pred.mono ℱ.predictable_le_prod).measurable)).mpr (.of_forall fun s ↦ hY.ae_eq s)
  refine integral_congr_ae ?_
  filter_upwards [hX_ae_prod, hY_ae_prod] with p hx hy
  rw [Fin.sum_univ_six]; dsimp only [U6]; rw [hx, hy]; ring

/-- **Full $L^2$ multi-Brownian Itô integration-by-parts expectation formula (time-outer Fubini
form)**:
$\mathbb{E}[X_t Y_t] - \mathbb{E}[X_0 Y_0] =
\int_0^t \mathbb{E}\bigl[X_s c_s + Y_s a_s + \sum_{j \in \iota} b^{(j)}_s d^{(j)}_s\bigr]\,ds$. -/
theorem IsMultiItoProcess.integral_mul_sub_eq_time_omega
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ} {a c : ℝ≥0 → Ω → ℝ} {b d : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (hY : IsMultiItoProcess ℱ W P hW Y Y₀ c d)
    (t : ℝ≥0) :
    (∫ ω, X t ω * Y t ω ∂P) - (∫ ω, X₀ ω * Y₀ ω ∂P) =
      ∫ s in Set.Ioc 0 t,
        (∫ ω, (X s ω * c s ω + Y s ω * a s ω + ∑ j : ι, b j s ω * d j s ω) ∂P) ∂nnvolume := by
  rw [hX.integral_mul_sub_eq hW_cont hW_orth hY t,
    integral_prod _ (hX.integrable_ibp_integrand hW_cont hY t),
    timeMeasure_eq_nnvolume_restrict]

/-- **Full $L^2$ multi-Brownian Itô integration-by-parts expectation formula (expectation-outer
Fubini form)**:
$\mathbb{E}[X_t Y_t] - \mathbb{E}[X_0 Y_0] =
\mathbb{E}\Bigl[\int_0^t \bigl(X_s c_s + Y_s a_s +
\sum_{j \in \iota} b^{(j)}_s d^{(j)}_s\bigr)\,ds\Bigr]$. -/
theorem IsMultiItoProcess.integral_mul_sub_eq_omega_time
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ} {a c : ℝ≥0 → Ω → ℝ} {b d : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (hY : IsMultiItoProcess ℱ W P hW Y Y₀ c d)
    (t : ℝ≥0) :
    (∫ ω, X t ω * Y t ω ∂P) - (∫ ω, X₀ ω * Y₀ ω ∂P) =
      ∫ ω, (∫ s in Set.Ioc 0 t,
        (X s ω * c s ω + Y s ω * a s ω + ∑ j : ι, b j s ω * d j s ω) ∂nnvolume) ∂P := by
  rw [hX.integral_mul_sub_eq hW_cont hW_orth hY t,
    integral_prod_symm _ (hX.integrable_ibp_integrand hW_cont hY t)]
  simp only [timeMeasure_eq_nnvolume_restrict]

end ExpectationProductRule

/-! ### 4. Continuous-Time $L^2$ Maximal Estimate for Multi-Brownian Itô Processes -/

section MaximalEstimate

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
  {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}

private lemma memLp_and_integral_sq_sSup_abs_le_core
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) 2 P ∧
      ∫ ω, (sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤
        3 * (∫ ω, (X₀ ω) ^ 2 ∂P) +
          3 * (T : ℝ) * (∫ p, (a p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) +
          12 * (Fintype.card ι : ℝ) *
            ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  let S_X (ω : Ω) : ℝ := sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)
  let A_abs (ω : Ω) : ℝ := ∫ s in Set.Ioc 0 T, |a s ω| ∂nnvolume
  let S_M (j : ι) (ω : Ω) : ℝ :=
    sSup ((fun s ↦ |(hW j).itoIntegral (b j) s ω|) '' Set.Icc 0 T)
  obtain ⟨hA_lp, hA_sq⟩ :=
    memLp_and_integral_sq_setIntegral_abs_le_general hX.brownianIntegrable_drift T
  have hSM_lp (j : ι) : MemLp (S_M j) 2 P :=
    (hW j).memLp_sSup_abs_itoIntegral (hW_cont j) (hX.brownianIntegrable_diff j) T
  have hSM_sq (j : ι) : ∫ ω, (S_M j ω) ^ 2 ∂P ≤
      4 * ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) :=
    (hW j).integral_sq_sSup_abs_itoIntegral_le (hW_cont j) (hX.brownianIntegrable_diff j) T
  have ha_ae : ∀ᵐ ω ∂P, (∀ U : ℝ≥0, IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 U) nnvolume) ∧
      Continuous (fun s : ℝ≥0 ↦ ∫ u in Set.Ioc 0 s, a u ω ∂nnvolume) := by
    have hnat (n : ℕ) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 (n : ℝ≥0)) nnvolume := by
      filter_upwards [((hX.brownianIntegrable_drift.memLp_timeMeasure (n : ℝ≥0)).integrable
        one_le_two).prod_left_ae] with ω hω
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
        Function.uncurry_apply_pair] using hω
    filter_upwards [ae_all_iff.mpr hnat] with ω hω
    have hint : ∀ U : ℝ≥0, IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 U) nnvolume := fun U ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge U
      exact (hω n).mono_set (Set.Ioc_subset_Ioc_right hn)
    exact ⟨hint, continuous_integral_Ioc_of_forall_integrable hint⟩
  have hrhs_cont : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 ↦
      X₀ ω + (∫ u in Set.Ioc 0 s, a u ω ∂nnvolume) +
        ∑ j : ι, (hW j).itoIntegral (b j) s ω) := by
    filter_upwards [ha_ae, ae_all_iff.mpr fun j : ι ↦
      (hW j).ae_continuous_itoIntegral (hW_cont j) (hX.brownianIntegrable_diff j)] with ω hωa hωb
    have hc_sum : Continuous (fun s : ℝ≥0 ↦ ∑ j : ι, (hW j).itoIntegral (b j) s ω) := by
      fun_prop
    exact (continuous_const.add hωa.2).add hc_sum
  have hind : X ≡ᵐ[P] fun s ω ↦
      X₀ ω + (∫ u in Set.Ioc 0 s, a u ω ∂nnvolume) + ∑ j : ι, (hW j).itoIntegral (b j) s ω :=
    (indist_iff_forall_ae_eq hX.ae_continuous_X hrhs_cont).mpr hX.ae_eq
  -- Measurability of S_X via a countable dense subset of [0, T].
  have hSX_aem : AEStronglyMeasurable S_X P := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
    let _ : Countable D := hDc.to_subtype
    have hX_meas (s : ℝ≥0) : Measurable (fun ω ↦ |X s ω|) :=
      ((hX.isStronglyPredictable_X.stronglyAdapted s).mono (ℱ.le s)).norm.measurable
    have hsup_meas : Measurable (fun ω ↦ ⨆ d : D, ENNReal.ofReal |X d.val.val ω|) :=
      Measurable.iSup (fun d : D ↦ (hX_meas d.val.val).ennreal_ofReal)
    refine (hsup_meas.ennreal_toReal.aestronglyMeasurable).congr ?_
    filter_upwards [hX.ae_continuous_X] with ω hω
    have hcont : Continuous (fun s : Set.Icc (0 : ℝ≥0) T ↦ |X s.val ω|) :=
      hω.abs.comp continuous_subtypeVal
    have hbdd : BddAbove ((fun s ↦ |X s ω|) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hω.abs).bddAbove
    have hS_nn : 0 ≤ S_X ω :=
      (abs_nonneg (X 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    have hfin : (⨆ d : D, ENNReal.ofReal |X d.val.val ω|) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (iSup_le fun d ↦
        ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨d.val.val, d.val.property, rfl⟩))
        ENNReal.ofReal_lt_top)
    have heq_enn : ENNReal.ofReal (S_X ω) = ⨆ d : D, ENNReal.ofReal |X d.val.val ω| := by
      refine le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_)
        (iSup_le fun d ↦
          ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨d.val.val, d.val.property, rfl⟩))
      refine csSup_le ⟨|X 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
        (hcont.continuousAt (x := ⟨t, ht⟩)) ε hε
      obtain ⟨d, hdist, hdD⟩ := Metric.dense_iff.mp hDd ⟨t, ht⟩ δ hδ
      have hlt : dist |X d.val ω| |X t ω| < ε := hclose (Metric.mem_ball.mp hdist)
      rw [Real.dist_eq] at hlt
      have hle_sup : |X d.val ω| ≤ (⨆ x : D, ENNReal.ofReal |X x.val.val ω|).toReal := by
        rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
        exact le_iSup (fun x : D ↦ ENNReal.ofReal |X x.val.val ω|) ⟨d, hdD⟩
      linarith [(abs_lt.mp hlt).1]
    rw [← heq_enn, ENNReal.toReal_ofReal hS_nn]
  -- Pointwise domination: S_X ω ≤ |X₀ ω| + A_abs ω + ∑ j, S_M j ω a.e.
  have hdom_ae : ∀ᵐ ω ∂P, 0 ≤ S_X ω ∧ S_X ω ≤ |X₀ ω| + A_abs ω + ∑ j : ι, S_M j ω := by
    filter_upwards [hind, hX.ae_continuous_X, ha_ae, ae_all_iff.mpr fun j : ι ↦
      (hW j).ae_continuous_itoIntegral (hW_cont j) (hX.brownianIntegrable_diff j)]
      with ω hω_eq hω_cont hω_a hω_b
    have hbdd_X : BddAbove ((fun s ↦ |X s ω|) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hω_cont.abs).bddAbove
    refine ⟨(abs_nonneg (X 0 ω)).trans (le_csSup hbdd_X ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩),
      csSup_le ⟨|X 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    dsimp only; rw [hω_eq s]
    have hA_le : |∫ u in Set.Ioc 0 s, a u ω ∂nnvolume| ≤ A_abs ω :=
      abs_integral_le_integral_abs.trans
        (setIntegral_mono_set (hω_a.1 T).abs (.of_forall fun _ ↦ abs_nonneg _)
          (.of_forall fun _ hu ↦ Set.Ioc_subset_Ioc_right hs.2 hu))
    have hM_le : |∑ j : ι, (hW j).itoIntegral (b j) s ω| ≤ ∑ j : ι, S_M j ω :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦
        le_csSup (isCompact_Icc.image (hω_b j).abs).bddAbove ⟨s, hs, rfl⟩
    have htri1 := abs_add_le (X₀ ω + ∫ u in Set.Ioc 0 s, a u ω ∂nnvolume)
      (∑ j : ι, (hW j).itoIntegral (b j) s ω)
    have htri2 := abs_add_le (X₀ ω) (∫ u in Set.Ioc 0 s, a u ω ∂nnvolume)
    linarith
  have hRHS_lp : MemLp (fun ω ↦ |X₀ ω| + A_abs ω + ∑ j : ι, S_M j ω) 2 P :=
    (hX.memLp_init.abs.add hA_lp).add (memLp_finsetSum Finset.univ fun j _ ↦ hSM_lp j)
  have hSX_lp : MemLp S_X 2 P :=
    hRHS_lp.mono hSX_aem (hdom_ae.mono fun ω ⟨h0, hle⟩ ↦ by
      rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]; exact hle)
  have hsq_ae : ∀ᵐ ω ∂P, (S_X ω) ^ 2 ≤
      3 * (X₀ ω) ^ 2 + 3 * (A_abs ω) ^ 2 + 3 * (Fintype.card ι : ℝ) * ∑ j : ι, (S_M j ω) ^ 2 := by
    filter_upwards [hdom_ae] with ω ⟨h0, hle⟩
    have h1 : (S_X ω) ^ 2 ≤ (|X₀ ω| + A_abs ω + ∑ j : ι, S_M j ω) ^ 2 :=
      pow_le_pow_left₀ h0 hle 2
    have h2 := sq_add_three_le |X₀ ω| (A_abs ω) (∑ j : ι, S_M j ω)
    rw [sq_abs] at h2
    have h3 : (∑ j : ι, S_M j ω) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j : ι, (S_M j ω) ^ 2 := by
      simpa only [Finset.card_univ] using
        sq_finset_sum_le_card_mul_sum_sq Finset.univ fun j ↦ S_M j ω
    linarith
  have h1 : Integrable (fun ω ↦ 3 * (X₀ ω) ^ 2) P := hX.memLp_init.integrable_sq.const_mul 3
  have h2 : Integrable (fun ω ↦ 3 * (A_abs ω) ^ 2) P := hA_lp.integrable_sq.const_mul 3
  have h3 : Integrable (fun ω ↦ 3 * (Fintype.card ι : ℝ) * ∑ j : ι, (S_M j ω) ^ 2) P :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hSM_lp j).integrable_sq).const_mul _
  have h12 : Integrable (fun ω ↦ 3 * (X₀ ω) ^ 2 + 3 * (A_abs ω) ^ 2) P := h1.add h2
  refine ⟨hSX_lp, ?_⟩
  calc ∫ ω, (S_X ω) ^ 2 ∂P
      ≤ ∫ ω, (3 * (X₀ ω) ^ 2 + 3 * (A_abs ω) ^ 2 +
          3 * (Fintype.card ι : ℝ) * ∑ j : ι, (S_M j ω) ^ 2) ∂P :=
        integral_mono_ae hSX_lp.integrable_sq (h12.add h3) hsq_ae
    _ = 3 * (∫ ω, (X₀ ω) ^ 2 ∂P) + 3 * (∫ ω, (A_abs ω) ^ 2 ∂P) +
          3 * (Fintype.card ι : ℝ) * ∑ j : ι, ∫ ω, (S_M j ω) ^ 2 ∂P := by
        rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul,
          integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun j _ ↦ (hSM_lp j).integrable_sq]
    _ ≤ 3 * (∫ ω, (X₀ ω) ^ 2 ∂P) +
          3 * ((T : ℝ) * ∫ p, (a p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) +
          3 * (Fintype.card ι : ℝ) *
            ∑ j : ι, (4 * ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) := by
        gcongr; exact hSM_sq _
    _ = 3 * (∫ ω, (X₀ ω) ^ 2 ∂P) +
          3 * (T : ℝ) * (∫ p, (a p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) +
          12 * (Fintype.card ι : ℝ) *
            ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
        rw [← Finset.mul_sum]; ring

/-- The running supremum `ω ↦ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)` of an $L^2$ multi-Brownian
Itô process belongs to `L²(P)`. -/
theorem IsMultiItoProcess.memLp_sSup_abs_Icc
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) 2 P :=
  (memLp_and_integral_sq_sSup_abs_le_core hW_cont hX T).1

/-- **Continuous-time $L^2$ maximal estimate for multi-Brownian Itô processes**:
$$\mathbb{E}\!\left[\Bigl(\sup_{s \in [0, T]} |X_s|\Bigr)^2\right]
  \le 3\,\mathbb{E}[X_0^2] + 3 T\,\mathbb{E}\!\left[\int_0^T a_s^2\,ds\right]
  + 12\,|\iota| \sum_{j \in \iota} \mathbb{E}\!\left[\int_0^T (b^{(j)}_s)^2\,ds\right].$$ -/
theorem IsMultiItoProcess.integral_sq_sSup_abs_le
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    ∫ ω, (sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      3 * (∫ ω, (X₀ ω) ^ 2 ∂P) +
        3 * (T : ℝ) * (∫ p, (a p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) +
        12 * (Fintype.card ι : ℝ) * ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) :=
  (memLp_and_integral_sq_sSup_abs_le_core hW_cont hX T).2

end MaximalEstimate

/-! ### 5. $L^2$ Grönwall Stability and Uniqueness for Multi-Brownian Itô Processes -/

section GronwallStability

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
  {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}

private lemma integral_timeMeasure_eq_intervalIntegral {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s, f s ∂(timeMeasure T) = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← map_coe_timeMeasure T,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

private lemma continuousOn_integral_sq_Icc
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    ContinuousOn (fun r : ℝ ↦ ∫ ω, (X r.toNNReal ω) ^ 2 ∂P) (Set.Icc 0 (T : ℝ)) := by
  let S (ω : Ω) : ℝ := sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated
    (bound := fun ω ↦ (S ω) ^ 2)
    (fun r ↦ (hX.memLp_X r.val.toNNReal).integrable_sq.aestronglyMeasurable)
    (fun r ↦ ?_) (hX.memLp_sSup_abs_Icc hW_cont T).integrable_sq ?_
  · filter_upwards [hX.ae_continuous_X] with ω hω
    have hr_le : r.val.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.property.1]; exact r.property.2
    have hle : |X r.val.toNNReal ω| ≤ S ω :=
      le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨r.val.toNNReal, ⟨zero_le, hr_le⟩, rfl⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (X r.val.toNNReal ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  · filter_upwards [hX.ae_continuous_X] with ω hω
    exact (hω.comp (continuous_real_toNNReal.comp continuous_subtypeVal)).pow 2

/-- **$L^2$ Grönwall stability (pointwise second-moment form)** for a multi-Brownian Itô process:
if $\mathbb{E}[a_s^2] + \sum_j \mathbb{E}[(b^{(j)}_s)^2] \le C(\varepsilon_s + \mathbb{E}[X_s^2])$
for $s \in [0, T]$ with $C \ge 0$ and $\varepsilon \in L^1(\mathrm{timeMeasure}\,T)$ nonnegative,
then for every $t \le T$,
$$\mathbb{E}[X_t^2] \le \Bigl(3\,\mathbb{E}[X_0^2] + K \int_0^T \varepsilon_s\,ds\Bigr)\,
  e^{K\,t}, \qquad K \coloneqq 3 C \bigl(T + |\iota|\bigr).$$ -/
theorem IsMultiItoProcess.integral_sq_le_exp_of_coeff_sq_le
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) {T : ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    {ε : ℝ≥0 → ℝ} (hε_nn : ∀ s ≤ T, 0 ≤ ε s) (hε_int : Integrable ε (timeMeasure T))
    (hcoeff : ∀ s ≤ T,
      (∫ ω, (a s ω) ^ 2 ∂P) + ∑ j : ι, (∫ ω, (b j s ω) ^ 2 ∂P) ≤
        C * (ε s + ∫ ω, (X s ω) ^ 2 ∂P))
    {t : ℝ≥0} (ht : t ≤ T) :
    let K : ℝ := 3 * C * ((T : ℝ) + (Fintype.card ι : ℝ))
    ∫ ω, (X t ω) ^ 2 ∂P ≤
      (3 * (∫ ω, (X₀ ω) ^ 2 ∂P) + K * ∫ s in Set.Ioc 0 T, ε s ∂nnvolume) *
        Real.exp (K * (t : ℝ)) := by
  intro K
  let φ (r : ℝ) : ℝ := ∫ ω, (X r.toNNReal ω) ^ 2 ∂P
  let c₀ : ℝ := 3 * (∫ ω, (X₀ ω) ^ 2 ∂P) + K * ∫ s in Set.Ioc 0 T, ε s ∂nnvolume
  have hK_nn : 0 ≤ K := by positivity
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (T : ℝ)) :=
    continuousOn_integral_sq_Icc hW_cont hX T
  have hφ_ineq : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ c₀ + K * ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr
    let s : ℝ≥0 := r.toNNReal
    have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1
    have hsT : s ≤ T := by rw [← NNReal.coe_le_coe, hs_coe]; exact hr.2
    have hstep := hX.integral_sq_le_of_le hW_cont (T := s) le_rfl
    have ha_fub : ∫ p, (a p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) =
        ∫ u, (∫ ω, (a u ω) ^ 2 ∂P) ∂(timeMeasure s) :=
      integral_prod _ (hX.brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq
    have hb_fub (j : ι) : ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) =
        ∫ u, (∫ ω, (b j u ω) ^ 2 ∂P) ∂(timeMeasure s) :=
      integral_prod _ ((hX.brownianIntegrable_diff j).memLp_timeMeasure s).integrable_sq
    have ha_int : Integrable (fun u ↦ ∫ ω, (a u ω) ^ 2 ∂P) (timeMeasure s) :=
      (hX.brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq.integral_prod_left
    have hb_int (j : ι) : Integrable (fun u ↦ ∫ ω, (b j u ω) ^ 2 ∂P) (timeMeasure s) :=
      ((hX.brownianIntegrable_diff j).memLp_timeMeasure s).integrable_sq.integral_prod_left
    have hX_int : Integrable (fun u ↦ ∫ ω, (X u ω) ^ 2 ∂P) (timeMeasure s) :=
      (hX.memLp_timeMeasure hW_cont s).integrable_sq.integral_prod_left
    have hle_ms : timeMeasure s ≤ timeMeasure T := by
      rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
      exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl
    have hε_s : Integrable ε (timeMeasure s) := hε_int.mono_measure hle_ms
    have ha_nn : 0 ≤ ∫ u, (∫ ω, (a u ω) ^ 2 ∂P) ∂(timeMeasure s) :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hb_nn : 0 ≤ ∑ j : ι, ∫ u, (∫ ω, (b j u ω) ^ 2 ∂P) ∂(timeMeasure s) :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hcomb :
        3 * (s : ℝ) * (∫ p, (a p.1 p.2) ^ 2 ∂((timeMeasure s).prod P)) +
        3 * (Fintype.card ι : ℝ) * ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) ≤
        3 * ((T : ℝ) + (Fintype.card ι : ℝ)) *
          ∫ u, ((∫ ω, (a u ω) ^ 2 ∂P) + ∑ j : ι, ∫ ω, (b j u ω) ^ 2 ∂P) ∂(timeMeasure s) := by
      rw [ha_fub]; simp_rw [hb_fub]
      rw [integral_add ha_int (integrable_finsetSum Finset.univ fun j _ ↦ hb_int j),
        integral_finsetSum Finset.univ fun j _ ↦ hb_int j]
      have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
      have hcard_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
      nlinarith [T.coe_nonneg]
    have hmono :
        ∫ u, ((∫ ω, (a u ω) ^ 2 ∂P) + ∑ j : ι, ∫ ω, (b j u ω) ^ 2 ∂P) ∂(timeMeasure s) ≤
        C * ((∫ u, ε u ∂(timeMeasure s)) + ∫ u, (∫ ω, (X u ω) ^ 2 ∂P) ∂(timeMeasure s)) := by
      rw [← integral_add hε_s hX_int, ← integral_const_mul]
      refine integral_mono_ae (ha_int.add (integrable_finsetSum Finset.univ fun j _ ↦ hb_int j))
        ((hε_s.add hX_int).const_mul C) ?_
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hcoeff u (hu.2.trans hsT)
    have hε_mono : ∫ u, ε u ∂(timeMeasure s) ≤ ∫ u in Set.Ioc 0 T, ε u ∂nnvolume := by
      rw [← timeMeasure_eq_nnvolume_restrict]
      refine integral_mono_measure hle_ms ?_ hε_int
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hε_nn u hu.2
    have hX_eq : ∫ u, (∫ ω, (X u ω) ^ 2 ∂P) ∂(timeMeasure s) = ∫ u in (0 : ℝ)..r, φ u := by
      rw [integral_timeMeasure_eq_intervalIntegral s, hs_coe]
    have hmul := mul_le_mul_of_nonneg_left hmono
      (by positivity : (0 : ℝ) ≤ 3 * ((T : ℝ) + (Fintype.card ι : ℝ)))
    rw [hX_eq] at hmul
    have hKeq : 3 * ((T : ℝ) + (Fintype.card ι : ℝ)) * C = K := by dsimp only [K]; ring
    change ∫ ω, (X s ω) ^ 2 ∂P ≤ c₀ + K * ∫ u in (0 : ℝ)..r, φ u
    dsimp only [c₀]; nlinarith
  have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simpa only [φ, Real.toNNReal_coe, sub_zero, c₀] using
    TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc hK_nn
      ((ae_restrict_mem measurableSet_Icc).mono hφ_ineq) ht_mem (hφ_ineq (t : ℝ) ht_mem)

/-- **$L^2$ Grönwall maximal stability estimate** for a multi-Brownian Itô process:
under
$\mathbb{E}[a_s^2] + \sum_j \mathbb{E}[(b^{(j)}_s)^2] \le C(\varepsilon_s + \mathbb{E}[X_s^2])$
on $[0, T]$, the running supremum $\sup_{s \in [0, T]} |X_s|$ satisfies
$$\mathbb{E}\!\left[\Bigl(\sup_{s \in [0, T]} |X_s|\Bigr)^2\right]
  \le \Bigl(3\,\mathbb{E}[X_0^2] + M \int_0^T \varepsilon_s\,ds\Bigr)\,(1 + M T e^{K T})$$
with $K = 3 C (T + |\iota|)$ and $M = 3 C (T + 4 |\iota|)$. -/
theorem IsMultiItoProcess.integral_sq_sSup_abs_le_of_coeff_sq_le
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) {T : ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    {ε : ℝ≥0 → ℝ} (hε_nn : ∀ s ≤ T, 0 ≤ ε s) (hε_int : Integrable ε (timeMeasure T))
    (hcoeff : ∀ s ≤ T,
      (∫ ω, (a s ω) ^ 2 ∂P) + ∑ j : ι, (∫ ω, (b j s ω) ^ 2 ∂P) ≤
        C * (ε s + ∫ ω, (X s ω) ^ 2 ∂P)) :
    let K : ℝ := 3 * C * ((T : ℝ) + (Fintype.card ι : ℝ))
    let M : ℝ := 3 * C * ((T : ℝ) + 4 * (Fintype.card ι : ℝ))
    ∫ ω, (sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      (3 * (∫ ω, (X₀ ω) ^ 2 ∂P) + M * ∫ s in Set.Ioc 0 T, ε s ∂nnvolume) *
        (1 + M * (T : ℝ) * Real.exp (K * (T : ℝ))) := by
  intro K M
  have hmax := hX.integral_sq_sSup_abs_le hW_cont T
  have ha_int : Integrable (fun s ↦ ∫ ω, (a s ω) ^ 2 ∂P) (timeMeasure T) :=
    (hX.brownianIntegrable_drift.memLp_timeMeasure T).integrable_sq.integral_prod_left
  have hb_int (j : ι) : Integrable (fun s ↦ ∫ ω, (b j s ω) ^ 2 ∂P) (timeMeasure T) :=
    ((hX.brownianIntegrable_diff j).memLp_timeMeasure T).integrable_sq.integral_prod_left
  have hX_int : Integrable (fun s ↦ ∫ ω, (X s ω) ^ 2 ∂P) (timeMeasure T) :=
    (hX.memLp_timeMeasure hW_cont T).integrable_sq.integral_prod_left
  have ha_nn : 0 ≤ ∫ s, (∫ ω, (a s ω) ^ 2 ∂P) ∂(timeMeasure T) :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hb_nn : 0 ≤ ∑ j : ι, ∫ s, (∫ ω, (b j s ω) ^ 2 ∂P) ∂(timeMeasure T) :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hcomb :
      3 * (T : ℝ) * (∫ p, (a p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) +
      12 * (Fintype.card ι : ℝ) * ∑ j : ι, ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤
      3 * ((T : ℝ) + 4 * (Fintype.card ι : ℝ)) *
        ∫ s, ((∫ ω, (a s ω) ^ 2 ∂P) + ∑ j : ι, ∫ ω, (b j s ω) ^ 2 ∂P) ∂(timeMeasure T) := by
    rw [integral_prod (fun p : ℝ≥0 × Ω ↦ (a p.1 p.2) ^ 2)
      (hX.brownianIntegrable_drift.memLp_timeMeasure T).integrable_sq]
    simp_rw [fun j ↦ integral_prod (fun p : ℝ≥0 × Ω ↦ (b j p.1 p.2) ^ 2)
      ((hX.brownianIntegrable_diff j).memLp_timeMeasure T).integrable_sq]
    rw [integral_add ha_int (integrable_finsetSum Finset.univ fun j _ ↦ hb_int j),
      integral_finsetSum Finset.univ fun j _ ↦ hb_int j]
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    nlinarith [T.coe_nonneg]
  have hmono :
      ∫ s, ((∫ ω, (a s ω) ^ 2 ∂P) + ∑ j : ι, ∫ ω, (b j s ω) ^ 2 ∂P) ∂(timeMeasure T) ≤
      C * ((∫ s in Set.Ioc 0 T, ε s ∂nnvolume) +
        ∫ s, (∫ ω, (X s ω) ^ 2 ∂P) ∂(timeMeasure T)) := by
    rw [← timeMeasure_eq_nnvolume_restrict, ← integral_add hε_int hX_int, ← integral_const_mul]
    refine integral_mono_ae (ha_int.add (integrable_finsetSum Finset.univ fun j _ ↦ hb_int j))
      ((hε_int.add hX_int).const_mul C) ?_
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hcoeff s hs.2
  have hK_nn : 0 ≤ K := by positivity
  have hM_nn : 0 ≤ M := by positivity
  have hK_le_M : K ≤ M := by
    dsimp only [K, M]; have : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _; nlinarith
  have hε_int_nn : 0 ≤ ∫ s in Set.Ioc 0 T, ε s ∂nnvolume := by
    rw [← timeMeasure_eq_nnvolume_restrict]; refine integral_nonneg_of_ae ?_
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hε_nn s hs.2
  set E₀ : ℝ := 3 * (∫ ω, (X₀ ω) ^ 2 ∂P)
  set Iε : ℝ := ∫ s in Set.Ioc 0 T, ε s ∂nnvolume
  have hE0_nn : 0 ≤ E₀ := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hX_int_bound : ∫ s, (∫ ω, (X s ω) ^ 2 ∂P) ∂(timeMeasure T) ≤
      (E₀ + M * Iε) * Real.exp (K * (T : ℝ)) * (T : ℝ) := by
    calc ∫ s, (∫ ω, (X s ω) ^ 2 ∂P) ∂(timeMeasure T)
        ≤ ∫ _s, (E₀ + M * Iε) * Real.exp (K * (T : ℝ)) ∂(timeMeasure T) := by
          refine integral_mono_ae hX_int (integrable_const _) ?_
          rw [timeMeasure_eq_nnvolume_restrict]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hgr := hX.integral_sq_le_exp_of_coeff_sq_le hW_cont hC hε_nn hε_int hcoeff hs.2
          have hexp_le : Real.exp (K * (s : ℝ)) ≤ Real.exp (K * (T : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hK_nn)
          exact hgr.trans (mul_le_mul (by nlinarith) hexp_le (Real.exp_pos _).le (by positivity))
      _ = (E₀ + M * Iε) * Real.exp (K * (T : ℝ)) * (T : ℝ) := by
          rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ,
            ENNReal.coe_toReal, mul_comm]
  have hmul := mul_le_mul_of_nonneg_left hmono
    (by positivity : (0 : ℝ) ≤ 3 * ((T : ℝ) + 4 * (Fintype.card ι : ℝ)))
  have hmul2 := mul_le_mul_of_nonneg_left hX_int_bound hM_nn
  have hMeq : 3 * ((T : ℝ) + 4 * (Fintype.card ι : ℝ)) * C = M := by dsimp only [M]; ring
  nlinarith

/-- **Zero-initial $L^2$ Grönwall maximal stability estimate**: if $X_0 = 0$ a.s. and
$\mathbb{E}[a_s^2] + \sum_j \mathbb{E}[(b^{(j)}_s)^2] \le C(\varepsilon_s + \mathbb{E}[X_s^2])$
on $[0, T]$, then $\mathbb{E}[\sup_{s \le T} |X_s|^2] \le C' \int_0^T \varepsilon_s\,ds$ with
$C' = M (1 + M T e^{K T})$. -/
theorem IsMultiItoProcess.integral_sq_sSup_abs_le_of_zero_ae_eq
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (hX₀ : X₀ =ᵐ[P] 0)
    {T : ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    {ε : ℝ≥0 → ℝ} (hε_nn : ∀ s ≤ T, 0 ≤ ε s) (hε_int : Integrable ε (timeMeasure T))
    (hcoeff : ∀ s ≤ T,
      (∫ ω, (a s ω) ^ 2 ∂P) + ∑ j : ι, (∫ ω, (b j s ω) ^ 2 ∂P) ≤
        C * (ε s + ∫ ω, (X s ω) ^ 2 ∂P)) :
    let K : ℝ := 3 * C * ((T : ℝ) + (Fintype.card ι : ℝ))
    let M : ℝ := 3 * C * ((T : ℝ) + 4 * (Fintype.card ι : ℝ))
    ∫ ω, (sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      (M * (1 + M * (T : ℝ) * Real.exp (K * (T : ℝ)))) *
        ∫ s in Set.Ioc 0 T, ε s ∂nnvolume := by
  intro K M
  have hX0_sq : ∫ ω, (X₀ ω) ^ 2 ∂P = 0 := by
    have hz : (fun ω ↦ (X₀ ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hX₀.mono fun ω hω ↦ (congrArg (· ^ 2) hω).trans (by simp)
    rw [integral_congr_ae hz, integral_zero]
  have hle := hX.integral_sq_sSup_abs_le_of_coeff_sq_le hW_cont hC hε_nn hε_int hcoeff
  dsimp only at hle
  rw [hX0_sq, mul_zero, zero_add] at hle
  linarith

/-- **$L^2$ uniqueness via Grönwall** for a multi-Brownian Itô process: if $X_0 = 0$ a.s. and on
every finite horizon $T$ there exists $C_T \ge 0$ with
$\mathbb{E}[a_s^2] + \sum_j \mathbb{E}[(b^{(j)}_s)^2] \le C_T \mathbb{E}[X_s^2]$ for all
$s \le T$, then $X$ is indistinguishable from $0$. -/
theorem IsMultiItoProcess.indist_zero_of_coeff_sq_le
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (hX₀ : X₀ =ᵐ[P] 0)
    (hcoeff : ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ T,
      (∫ ω, (a s ω) ^ 2 ∂P) + ∑ j : ι, (∫ ω, (b j s ω) ^ 2 ∂P) ≤
        C * ∫ ω, (X s ω) ^ 2 ∂P) :
    X ≡ᵐ[P] 0 := by
  refine (indist_iff_forall_ae_eq (Y := 0) hX.ae_continuous_X
    (.of_forall fun _ ↦ continuous_const)).mpr fun t ↦ ?_
  obtain ⟨C, hC, hC_le⟩ := hcoeff t
  have hle := hX.integral_sq_sSup_abs_le_of_zero_ae_eq hW_cont hX₀ hC (T := t) (ε := 0)
    (fun _ _ ↦ le_rfl) (integrable_zero _ _ _)
    (fun s hs ↦ by simpa only [Pi.zero_apply, zero_add] using hC_le s hs)
  dsimp only at hle
  simp only [Pi.zero_apply, integral_zero, mul_zero] at hle
  have hXt_le : ∫ ω, (X t ω) ^ 2 ∂P ≤
      ∫ ω, (sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 t)) ^ 2 ∂P :=
    integral_mono_ae (hX.memLp_X t).integrable_sq (hX.memLp_sSup_abs_Icc hW_cont t).integrable_sq
      (hX.ae_continuous_X.mono fun ω hω ↦ by
        dsimp only; rw [← sq_abs (X t ω)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩) 2)
  have hsq0 : ∫ ω, (X t ω) ^ 2 ∂P = 0 :=
    le_antisymm (hXt_le.trans hle) (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (hX.memLp_X t).integrable_sq).mp hsq0] with ω hω
  exact sq_eq_zero_iff.mp hω

end GronwallStability

/-! ### 6. Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- **Positive witness**: on the nontrivial two-dimensional product Wiener space
`MultiWienerSpace (Fin 2)`, the coordinate Brownian motions are cross-orthogonal,
$X_t = W^{(0)}_t$ and $Y_t = W^{(0)}_t + 2 W^{(1)}_t$ are `IsMultiItoProcess` processes, and the
$L^2$ Itô integration-by-parts expectation formula gives $\mathbb{E}[X_t Y_t] = t$ for every
$t \in \mathbb{R}_{\ge 0}$. -/
theorem exists_isMultiItoProcess_integral_mul_eq :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
      (X Y : ℝ≥0 → Ω → ℝ) (X₀ Y₀ : Ω → ℝ) (a c : ℝ≥0 → Ω → ℝ) (b d : Fin 2 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ (∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      IsCrossOrthogonalBrownian ℱ W P hW ∧
      IsMultiItoProcess ℱ W P hW X X₀ a b ∧
      IsMultiItoProcess ℱ W P hW Y Y₀ c d ∧
      ∀ t : ℝ≥0, ∫ ω, X t ω * Y t ω ∂P = (t : ℝ) := by
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let W := multiWienerCoord (κ := Fin 2)
  let hW := fun j : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) j
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩
  have hW_cont : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  let X : ℝ≥0 → Ω → ℝ := W 0
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ W 0 t ω + 2 * W 1 t ω
  let b : Fin 2 → ℝ≥0 → Ω → ℝ | 0 => 1 | 1 => 0
  let d : Fin 2 → ℝ≥0 → Ω → ℝ | 0 => 1 | 1 => fun _ _ ↦ 2
  have hbi_const (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  have hb_bi (j : Fin 2) : BrownianIntegrable ℱ P (b j) := by
    fin_cases j <;> [exact hbi_const 1; exact hbi_const 0]
  have hd_bi (j : Fin 2) : BrownianIntegrable ℱ P (d j) := by
    fin_cases j <;> [exact hbi_const 1; exact hbi_const 2]
  have hW_lp (j : Fin 2) (t : ℝ≥0) : MemLp (W j t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 2) j (zero_le : (0 : ℝ≥0) ≤ t) 2
  have hW_pred (j : Fin 2) : IsStronglyPredictable ℱ (W j) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (adapted_multiWienerCoord j t).stronglyMeasurable)
      (continuous_multiWienerCoord j)
  have hI0_1 : (hW 0).itoIntegral 1 ≡ᵐ[P] W 0 := (hW 0).itoIntegral_one_indist (hW_cont 0)
  have hI1_0 : (hW 1).itoIntegral 0 ≡ᵐ[P] 0 := (hW 1).itoIntegral_zero_indist (hW_cont 1)
  have hI1_2 : (hW 1).itoIntegral (fun _ _ ↦ (2 : ℝ)) ≡ᵐ[P] fun t ω ↦ 2 * W 1 t ω := by
    filter_upwards [(hW 1).itoIntegral_const_mul_indist (hW_cont 1) (H := 1) (hbi_const 1) 2,
      (hW 1).itoIntegral_one_indist (hW_cont 1)] with ω hω1 hω2 t
    have ha := hω1 t
    simp only [Pi.one_apply, mul_one] at ha
    exact ha.trans (congrArg (2 * ·) (hω2 t))
  have hX : IsMultiItoProcess ℱ W P hW X 0 0 b := by
    refine ⟨stronglyMeasurable_zero, MemLp.zero, hW_pred 0, hW_cont 0, hW_lp 0, hbi_const 0,
      hb_bi, fun t ↦ ?_⟩
    filter_upwards [hI0_1.ae_eq_eval t, hI1_0.ae_eq_eval t] with ω h0 h1
    simp only [X, Pi.zero_apply, integral_zero, add_zero, zero_add, Fin.sum_univ_two, b]
    have h0' : (hW 0).itoIntegral 1 t ω = W 0 t ω := h0
    have h1' : (hW 1).itoIntegral 0 t ω = 0 := h1
    rw [h0', h1', add_zero]
  have hY : IsMultiItoProcess ℱ W P hW Y 0 0 d := by
    refine ⟨stronglyMeasurable_zero, MemLp.zero, (hW_pred 0).add ((hW_pred 1).const_mul 2),
      .of_forall fun ω ↦ (continuous_multiWienerCoord 0 ω).add
        (continuous_const.mul (continuous_multiWienerCoord 1 ω)),
      fun t ↦ (hW_lp 0 t).add ((hW_lp 1 t).const_mul 2), hbi_const 0, hd_bi, fun t ↦ ?_⟩
    filter_upwards [hI0_1.ae_eq_eval t, hI1_2.ae_eq_eval t] with ω h0 h1
    simp only [Y, Pi.zero_apply, integral_zero, add_zero, zero_add, Fin.sum_univ_two, d]
    have h0' : (hW 0).itoIntegral 1 t ω = W 0 t ω := h0
    have h1' : (hW 1).itoIntegral (fun _ _ ↦ (2 : ℝ)) t ω = 2 * W 1 t ω := h1
    rw [h0', h1']
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, X, Y, 0, 0, 0, 0, b, d, hnt, hW_cont,
    isCrossOrthogonalBrownian_multiWienerCoord, hX, hY, fun t ↦ ?_⟩
  have hibp := hX.integral_mul_sub_eq hW_cont isCrossOrthogonalBrownian_multiWienerCoord hY t
  simp only [Pi.zero_apply, mul_zero, integral_zero, sub_zero, add_zero, zero_add,
    Fin.sum_univ_two, b, d, Pi.one_apply, mul_one, zero_mul] at hibp
  have huniv : ((timeMeasure t).prod P) Set.univ = t := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]
  rw [hibp, integral_const, smul_eq_mul, mul_one, Measure.real, huniv, ENNReal.coe_toReal]

/-- **Negative witness**: cross-orthogonality fails when two components of a family of filtered
Brownian motions coincide ($W^{(0)} = W^{(1)}$ on `MultiWienerSpace (Fin 1)`), since
$\mathbb{E}[W^{(0)}_1 W^{(1)}_1] = 1 \ne 0$. -/
theorem exists_not_isCrossOrthogonalBrownian :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P),
      Nontrivial Ω ∧ (∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      ¬ IsCrossOrthogonalBrownian ℱ W P hW := by
  let Ω := MultiWienerSpace (Fin 1)
  let P := multiWienerMeasure (Fin 1)
  let ℱ := multiWienerFiltration (Fin 1)
  let W : Fin 2 → ℝ≥0 → Ω → ℝ := fun _ ↦ multiWienerCoord (κ := Fin 1) 0
  let hW : ∀ j : Fin 2, IsFilteredPreBrownianReal ℱ (W j) P :=
    fun _ ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) 0
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩
  have hW_cont : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun _ ↦ .of_forall (continuous_multiWienerCoord 0)
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, hnt, hW_cont, fun horth ↦ ?_⟩
  have h1 : BrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have h0 := horth 0 1 (by decide) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) h1 h1 1
  have huniv : ((timeMeasure 1).prod P) Set.univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one,
      ENNReal.coe_one]
  have hsq : ∫ ω, (hW 0).itoIntegral (fun _ _ ↦ (1 : ℝ)) 1 ω *
      (hW 1).itoIntegral (fun _ _ ↦ (1 : ℝ)) 1 ω ∂P = 1 := by
    have heq := (hW 0).integral_sq_itoIntegral (hW_cont 0) h1 1
    simp only [sq] at heq
    rw [show (hW 1).itoIntegral (fun _ _ ↦ (1 : ℝ)) 1 =
      (hW 0).itoIntegral (fun _ _ ↦ (1 : ℝ)) 1 from rfl, heq,
      show (fun _ : ℝ≥0 × Ω ↦ (1 : ℝ) * 1) = fun _ ↦ (1 : ℝ) by ext; norm_num,
      integral_const, smul_eq_mul, mul_one, Measure.real, huniv, ENNReal.toReal_one]
  linarith

end Witnesses

end ProbabilityTheory

end
end
