module

public import PaperLib.Optimization.OptimalSearch.WaterFilling

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform-Homogeneous Explicit Water-Filling and Asymptotic Detection Certainty

Explicit equal-sharing closed forms for Stone's canonical water-filling search plan under uniform
prior distributions and spatially homogeneous sensors (including Koopman's homogeneous random-search
law), together with pointwise effort divergence on the positive-density support and asymptotic
certainty of target detection as cumulative search effort diverges to `+∞`.

## Main declarations

- `Optimization.OptimalSearch.waterFillingPlan_uniform_homogeneous`,
  `Optimization.OptimalSearch.subjectiveDetectionProb_waterFillingPlan_uniform_homogeneous`,
  `Optimization.OptimalSearch.subjectiveDetectionProb_waterFillingPlan_uniform_one_sub_exp`.
- `Optimization.OptimalSearch.gt_invMarginalReturn_invTotalMarginal`,
  `Optimization.OptimalSearch.tendsto_invMarginalReturn_invTotalMarginal_atTop`,
  `Optimization.OptimalSearch.tendsto_waterFillingPlan_atTop`,
  `Optimization.OptimalSearch.tendsto_subjectiveDetectionProb_waterFillingPlan_atTop`.

## References

* Liang Hong, *The true detection probability versus the subjective detection probability of a
  uniformly optimal search plan*, arXiv:2601.00350 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Optimization.OptimalSearch

section UniformAndAsymptotics

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}

/-- Uniform-prior homogeneous-sensor explicit solution: when `0 < μ s < ⊤`,
`π x = 1 / (μ s).toReal` on `s`, and `d` is regular and spatially homogeneous on `s` with profile
`d₀`, the water-filling plan shares effort equally as `E t / (μ s).toReal` across `s`. -/
theorem waterFillingPlan_uniform_homogeneous {d₀ : ℝ → ℝ} (hπ : IsTargetDensityOn μ s π)
    (hμ_pos : 0 < μ s) (hμ_fin : μ s ≠ ⊤) (hπ_unif : ∀ x ∈ s, π x = 1 / (μ s).toReal)
    (hd : IsRegularDetectionOn s d) (hd_hom : IsHomogeneousDetectionOn s d d₀) {E : ℝ → ℝ} :
    ∀ x ∈ s, ∀ t, 0 ≤ E t → waterFillingPlan μ s π d E x t = E t / (μ s).toReal := by
  have hd_meas := aestronglyMeasurable_detection_mul_of_homogeneous hπ hd_hom
  have hμ_real_pos : 0 < (μ s).toReal := ENNReal.toReal_pos hμ_pos.ne' hμ_fin
  obtain ⟨x₀, hx₀⟩ : s.Nonempty := ne_empty_iff_nonempty.mp fun he ↦ by simp [he] at hμ_pos
  have hd_eq : ∀ x ∈ s, detectionDeriv d x = detectionDeriv (fun _ ↦ d₀) x₀ := by
    intro x hx; ext y; by_cases hy : 0 ≤ y
    · exact Filter.EventuallyEq.derivWithin_eq
        (eventually_nhdsWithin_of_forall fun z hz ↦
          isHomogeneousDetectionOn_iff.mp hd_hom x hx z hz)
        (isHomogeneousDetectionOn_iff.mp hd_hom x hx y hy)
    · have hnot : y ∉ closure (Ici (0 : ℝ)) := by rw [closure_Ici]; exact hy
      rw [detectionDeriv_def, detectionDeriv_def, derivWithin_zero_of_notMem_closure hnot,
        derivWithin_zero_of_notMem_closure hnot]
  intro x hx t hEt
  rcases hEt.eq_or_lt with h0 | hpos
  · simp [← h0]
  · let yStar : ℝ := E t / (μ s).toReal
    have hyStar_pos : 0 < yStar := div_pos hpos hμ_real_pos
    let r : ℝ := marginalReturn s π d x₀ yStar
    have hπx₀ : 0 < π x₀ := by rw [hπ_unif x₀ hx₀]; positivity
    have hr_pos : 0 < r := marginalReturn_pos hd hx₀ hπx₀ hyStar_pos.le
    have hmr_const : ∀ z ∈ s, marginalReturn s π d z yStar = r := fun z hz ↦ by
      dsimp [r]; rw [marginalReturn_of_mem hz, marginalReturn_of_mem hx₀, hπ_unif z hz,
        hπ_unif x₀ hx₀, hd_eq z hz, hd_eq x₀ hx₀]
    have hinv_const : ∀ z ∈ s, invMarginalReturn s π d z (ENNReal.ofReal r) = yStar := fun z hz ↦
      invMarginalReturn_eq_of_marginalReturn_eq hd hz hyStar_pos.le hr_pos (hmr_const z hz)
    have htot_eq : totalInvMarginal μ s π d (ENNReal.ofReal r) = E t := by
      have hfun : (fun z ↦ invMarginalReturn s π d z (ENNReal.ofReal r)) = fun z ↦ E t * π z := by
        ext z; by_cases hzs : z ∈ s
        · rw [hinv_const z hzs, hπ_unif z hzs]; dsimp [yStar]; field_simp [hμ_real_pos.ne']
        · simp [hzs, (isTargetDensityOn_iff.mp hπ).2.1 z hzs]
      rw [totalInvMarginal_def, hfun, integral_const_mul, (isTargetDensityOn_iff.mp hπ).2.2.2,
        mul_one]
    rw [waterFillingPlan_def,
      invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq hπ hd hd_meas hpos hr_pos htot_eq]
    exact hinv_const x hx

/-- Uniform-prior homogeneous-sensor subjective detection probability: under the assumptions of
`waterFillingPlan_uniform_homogeneous`,
`subjectiveDetectionProb μ s π d (fun x ↦ waterFillingPlan μ s π d E x t) = d₀ (E t / (μ s).toReal)`
for all `t` with `0 ≤ E t`. -/
theorem subjectiveDetectionProb_waterFillingPlan_uniform_homogeneous {d₀ : ℝ → ℝ}
    (hπ : IsTargetDensityOn μ s π) (hμ_pos : 0 < μ s) (hμ_fin : μ s ≠ ⊤)
    (hπ_unif : ∀ x ∈ s, π x = 1 / (μ s).toReal) (hd : IsRegularDetectionOn s d)
    (hd_hom : IsHomogeneousDetectionOn s d d₀) {E : ℝ → ℝ} :
    ∀ t, 0 ≤ E t →
      subjectiveDetectionProb μ s π d (fun x ↦ waterFillingPlan μ s π d E x t) =
        d₀ (E t / (μ s).toReal) := by
  intro t hEt
  have hy_nonneg : 0 ≤ E t / (μ s).toReal :=
    div_nonneg hEt (ENNReal.toReal_pos hμ_pos.ne' hμ_fin).le
  have hfun : (fun x ↦ d x (waterFillingPlan μ s π d E x t) * π x) =
      fun x ↦ d₀ (E t / (μ s).toReal) * π x := by
    ext x; by_cases hx : x ∈ s
    · rw [waterFillingPlan_uniform_homogeneous hπ hμ_pos hμ_fin hπ_unif hd hd_hom x hx t hEt,
        isHomogeneousDetectionOn_iff.mp hd_hom x hx _ hy_nonneg]
    · simp [(isTargetDensityOn_iff.mp hπ).2.1 x hx]
  rw [subjectiveDetectionProb_def, hfun, integral_const_mul, (isTargetDensityOn_iff.mp hπ).2.2.2,
    mul_one]

/-- Uniform-prior homogeneous Koopman exponential sensor detection probability: under `0 < μ s < ⊤`,
`π x = 1 / (μ s).toReal` on `s`, and `d x y = 1 - exp (-w * y)` (`w > 0`), Stone's water-filling
plan achieves `1 - exp (-w * (E t / (μ s).toReal))` whenever `0 ≤ E t`. -/
theorem subjectiveDetectionProb_waterFillingPlan_uniform_one_sub_exp (hπ : IsTargetDensityOn μ s π)
    (hμ_pos : 0 < μ s) (hμ_fin : μ s ≠ ⊤) (hπ_unif : ∀ x ∈ s, π x = 1 / (μ s).toReal)
    {w : ℝ} (hw : 0 < w) {E : ℝ → ℝ} :
    ∀ t, 0 ≤ E t →
      subjectiveDetectionProb μ s π (fun _ y ↦ 1 - Real.exp (-w * y))
        (fun x ↦ waterFillingPlan μ s π (fun _ y ↦ 1 - Real.exp (-w * y)) E x t) =
          1 - Real.exp (-w * (E t / (μ s).toReal)) :=
  subjectiveDetectionProb_waterFillingPlan_uniform_homogeneous hπ hμ_pos hμ_fin hπ_unif
    (isRegularDetectionOn_one_sub_exp s hw) (isHomogeneousDetectionOn_iff.mpr fun _ _ _ _ ↦ rfl)

/-- Explicit budget threshold guaranteeing local effort above `M > 0`: for `x ∈ s` with `0 < π x`
and `0 < M`, whenever `1 / marginalReturn s π d x M < K`, we have
`M < invMarginalReturn s π d x (invTotalMarginal μ s π d K)`. -/
theorem gt_invMarginalReturn_invTotalMarginal (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {x : X} (hx : x ∈ s) (hπx : 0 < π x) {M K : ℝ} (hM : 0 < M)
    (hK : 1 / marginalReturn s π d x M < K) :
    M < invMarginalReturn s π d x (invTotalMarginal μ s π d K) := by
  have hqM_pos : 0 < marginalReturn s π d x M := marginalReturn_pos hd hx hπx hM.le
  have hK_pos : 0 < K := (div_pos one_pos hqM_pos).trans hK
  have hmul : 1 < K * marginalReturn s π d x M := (div_lt_iff₀ hqM_pos).mp hK
  have hdiv_lt : 1 / K < marginalReturn s π d x M := by rw [div_lt_iff₀ hK_pos]; linarith
  rw [lt_invMarginalReturn_iff hd x (invTotalMarginal_pos hπ hd hd_meas K) hM.le]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (invTotalMarginal_ne_top hπ hd hd_meas hK_pos)).mpr
    ((toReal_invTotalMarginal_le_one_div hπ hd hd_meas hK_pos).trans_lt hdiv_lt)

/-- Pointwise divergence `lim_{K → ∞} invMarginalReturn s π d x (invTotalMarginal μ s π d K) = +∞`
at every point `x ∈ s` with `0 < π x`. -/
theorem tendsto_invMarginalReturn_invTotalMarginal_atTop (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {x : X} (hx : x ∈ s) (hπx : 0 < π x) :
    Tendsto (fun K : ℝ ↦ invMarginalReturn s π d x (invTotalMarginal μ s π d K)) atTop atTop := by
  rw [tendsto_atTop]; intro B
  let M : ℝ := max 1 B
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  filter_upwards [eventually_gt_atTop (1 / marginalReturn s π d x M)] with K hK
  exact (le_max_right 1 B).trans
    (gt_invMarginalReturn_invTotalMarginal hπ hd hd_meas hx hπx hM_pos hK).le

/-- Pointwise cumulative effort divergence `lim_{t → ∞} waterFillingPlan μ s π d E x t = +∞`
for `x ∈ s` with `0 < π x` whenever `lim_{t → ∞} E t = +∞`. -/
theorem tendsto_waterFillingPlan_atTop (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {E : ℝ → ℝ} {x : X} (hx : x ∈ s) (hπx : 0 < π x) (hE : Tendsto E atTop atTop) :
    Tendsto (waterFillingPlan μ s π d E x) atTop atTop :=
  (tendsto_invMarginalReturn_invTotalMarginal_atTop hπ hd hd_meas hx hπx).comp hE

/-- Asymptotic certainty of detection: if `lim_{t → ∞} E t = +∞` and `lim_{y → ∞} d x y = 1`
for `μ.restrict s`-almost every `x` with `0 < π x`, then the subjective detection probability under
Stone's water-filling plan converges to `1` as `t → ∞`. -/
theorem tendsto_subjectiveDetectionProb_waterFillingPlan_atTop (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {E : ℝ → ℝ} (hE : Tendsto E atTop atTop)
    (hd_lim : ∀ᶠ x in ae (μ.restrict s), 0 < π x → Tendsto (d x) atTop (𝓝 1)) :
    Tendsto (fun t ↦ subjectiveDetectionProb μ s π d (fun x ↦ waterFillingPlan μ s π d E x t))
      atTop (𝓝 1) := by
  have hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y := fun x hx y hy ↦
    ((hd.continuousOn hx) y hy).mono (Ici_subset_Ici.mpr hy)
  rw [← (isTargetDensityOn_iff.mp hπ).2.2.2]
  refine tendsto_integral_filter_of_dominated_convergence π
    (Eventually.of_forall fun t ↦ aestronglyMeasurable_detection_comp_mul hπ hd_rcont hd_meas
      (isAllocationOn_waterFillingPlan hπ hd hd_meas E t)) ?_ hπ.integrable_restrict ?_
  · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ s
    · obtain ⟨hd0, hd1⟩ := (isDetectionFunctionOn_iff.mp (isRegularDetectionOn_iff.mp hd).1).1 x hx
        _ ((isAllocationOn_waterFillingPlan hπ hd hd_meas E t).nonneg x)
      rw [Real.norm_of_nonneg (mul_nonneg hd0 (hπ.nonneg x))]
      exact mul_le_of_le_one_left (hπ.nonneg x) hd1
    · simp [(isTargetDensityOn_iff.mp hπ).2.1 x hx]
  · filter_upwards [hd_lim] with x hx_lim
    by_cases hx : x ∈ s
    · by_cases hπx : 0 < π x
      · simpa [one_mul] using
          ((hx_lim hπx).comp (tendsto_waterFillingPlan_atTop hπ hd hd_meas hx hπx hE)).mul_const
            (π x)
      · simp [le_antisymm (not_lt.mp hπx) ((isTargetDensityOn_iff.mp hπ).1 x hx)]
    · simp [(isTargetDensityOn_iff.mp hπ).2.1 x hx]

end UniformAndAsymptotics

end Optimization.OptimalSearch
