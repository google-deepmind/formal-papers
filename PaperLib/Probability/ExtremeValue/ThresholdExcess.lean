module

public import PaperLib.Probability.ExtremeValue.MaxStability
public import PaperLib.Probability.ExtremeValue.MeanResidualLife

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf

/-!
# Peaks Over Threshold and the Balkema–de Haan–Pickands Theorem

Equivalence between block-maximum domains of attraction `InMaxDomainOfAttraction μ
(generalizedExtremeValueMeasure 0 1 ξ)` and pointwise, uniform Kolmogorov (`sSup`), and weak
`ProbabilityMeasure ℝ` convergence of rescaled threshold excess laws `thresholdExcessMeasure μ u` to
`generalizedParetoMeasure 1 ξ` as `u` approaches `rightEndpoint μ` from below.

## Main declarations
* `ProbabilityTheory.scaledThresholdExcessProbabilityMeasure`,
  `ProbabilityTheory.bddAbove_range_abs_cdf_thresholdExcessMeasure_sub`: rescaled threshold excess
  `ProbabilityMeasure ℝ` family and boundedness of uniform CDF discrepancy.
* `ProbabilityTheory.inMaxDomainOfAttraction_generalizedExtremeValueMeasure_iff`,
  `ProbabilityTheory.tfae_inMaxDomainOfAttraction_thresholdExcess`,
  `ProbabilityTheory.inMaxDomainOfAttraction_iff_tendsto_cdf_thresholdExcessMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_iff_tendsto_sSup_cdf_thresholdExcessMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_iff_tendsto_scaledThresholdExcess`:
  Balkema–de Haan–Pickands four-way equivalence and pairwise characterizations.
* `ProbabilityTheory.inMaxDomainOfAttraction_generalizedParetoMeasure`,
  `ProbabilityTheory.exists_inMaxDomainOfAttraction_thresholdExcess_witness`,
  `ProbabilityTheory.exists_not_inMaxDomainOfAttraction_generalizedExtremeValueMeasure`:
  generalized Pareto attraction and separating non-vacuity/non-tautology witnesses.

## References

* Ehyter M. Martín-González, Carlos Galván-Galván, Eduardo Calvo-Martínez, *How fast extinction
  occurs in bisexual populations with size-depending mating dynamics?*, arXiv:2501.14879 (2025)
  (source licensed under CC BY 4.0).
-/
public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory
/-- Rescaled threshold excess law as a `ProbabilityMeasure ℝ`: equals
`(thresholdExcessMeasure μ u).map (fun y ↦ y / s)` whenever `cdf μ u < 1`, and defaults to
`generalizedParetoMeasure 1 ξ` when `cdf μ u = 1`. -/
noncomputable def scaledThresholdExcessProbabilityMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s ξ u : ℝ) : ProbabilityMeasure ℝ :=
  if hu : cdf μ u < 1 then
    ⟨(thresholdExcessMeasure μ u).map (fun y ↦ y / s), by
      let _ := isProbabilityMeasure_thresholdExcessMeasure (μ := μ) hu; infer_instance⟩
  else ⟨generalizedParetoMeasure 1 ξ, isProbabilityMeasure_generalizedParetoMeasure zero_lt_one ξ⟩

/-- Definitional unfolding of `scaledThresholdExcessProbabilityMeasure`. -/
theorem scaledThresholdExcessProbabilityMeasure_def (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s ξ u : ℝ) : scaledThresholdExcessProbabilityMeasure μ s ξ u =
      if hu : cdf μ u < 1 then (⟨(thresholdExcessMeasure μ u).map (fun y ↦ y / s), by
        let _ := isProbabilityMeasure_thresholdExcessMeasure (μ := μ) hu; infer_instance⟩ :
        ProbabilityMeasure ℝ)
      else ⟨generalizedParetoMeasure 1 ξ,
        isProbabilityMeasure_generalizedParetoMeasure zero_lt_one ξ⟩ := by rfl

/-- When `cdf μ u < 1`, `scaledThresholdExcessProbabilityMeasure μ s ξ u` coerces to
`(thresholdExcessMeasure μ u).map (fun y ↦ y / s)`. -/
@[simp, grind =] theorem coe_scaledThresholdExcessProbabilityMeasure_of_cdf_lt_one {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {s ξ u : ℝ} (hu : cdf μ u < 1) :
    (scaledThresholdExcessProbabilityMeasure μ s ξ u : Measure ℝ) =
      (thresholdExcessMeasure μ u).map (fun y ↦ y / s) := by
  rw [scaledThresholdExcessProbabilityMeasure_def, dite_eq_left hu]; rfl

/-- When `cdf μ u = 1`, `scaledThresholdExcessProbabilityMeasure μ s ξ u` coerces to
`generalizedParetoMeasure 1 ξ`. -/
@[simp] theorem coe_scaledThresholdExcessProbabilityMeasure_of_cdf_eq_one {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {s ξ u : ℝ} (hu : cdf μ u = 1) :
    (scaledThresholdExcessProbabilityMeasure μ s ξ u : Measure ℝ) = generalizedParetoMeasure 1 ξ :=
  by rw [scaledThresholdExcessProbabilityMeasure_def, dite_eq_right (by linarith)]; rfl

/-- For any Borel measures `μ, ν` on `ℝ`, threshold `u : ℝ`, and scale `s : ℝ`, the range of
`y ↦ |cdf (thresholdExcessMeasure μ u) (s * y) - cdf ν y|` is bounded above. -/
theorem bddAbove_range_abs_cdf_thresholdExcessMeasure_sub (μ ν : Measure ℝ) (u s : ℝ) :
    BddAbove (range fun y : ℝ ↦ |cdf (thresholdExcessMeasure μ u) (s * y) - cdf ν y|) :=
  ⟨2, by
    rintro _ ⟨y, rfl⟩
    exact (abs_sub _ _).trans (by
      linarith [abs_of_nonneg (cdf_nonneg (thresholdExcessMeasure μ u) (s * y)),
        cdf_le_one (thresholdExcessMeasure μ u) (s * y),
        abs_of_nonneg (cdf_nonneg ν y), cdf_le_one ν y])⟩

/-- For any `m : ℝ`, `0 < s`, and `ξ : ℝ`, membership in `InMaxDomainOfAttraction μ` is invariant
between `generalizedExtremeValueMeasure m s ξ` and `generalizedExtremeValueMeasure 0 1 ξ`. -/
theorem inMaxDomainOfAttraction_generalizedExtremeValueMeasure_iff (μ : Measure ℝ) {s : ℝ}
    (hs : 0 < s) (m ξ : ℝ) :
    InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s ξ) ↔
      InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ) := by
  have htype := (samePosAffineType_generalizedExtremeValueMeasure_iff hs zero_lt_one
    (m₁ := m) (m₂ := 0) (ξ₁ := ξ)).mpr rfl
  exact ⟨fun h ↦ h.of_samePosAffineType htype, fun h ↦ h.of_samePosAffineType htype.symm⟩

private noncomputable def gevTail (ξ x : ℝ) : ℝ :=
  if ξ = 0 then exp (-x) else (1 + ξ * x) ^ (-1 / ξ)

private theorem gevTail_def (ξ : ℝ) :
    gevTail ξ = fun x ↦ if ξ = 0 then exp (-x) else (1 + ξ * x) ^ (-1 / ξ) := rfl

private noncomputable def gevInvTail (ξ τ : ℝ) : ℝ :=
  if ξ = 0 then -log τ else (τ ^ (-ξ) - 1) / ξ

private theorem gevInvTail_def (ξ : ℝ) :
    gevInvTail ξ = fun τ ↦ if ξ = 0 then -log τ else (τ ^ (-ξ) - 1) / ξ := rfl

private theorem gevTail_pos {ξ x : ℝ} (hw : 0 < 1 + ξ * x) : 0 < gevTail ξ x := by
  dsimp only [gevTail]; split_ifs <;> positivity

private theorem continuousAt_gevTail {ξ x : ℝ} (hw : 0 < 1 + ξ * x) :
    ContinuousAt (gevTail ξ) x := by
  rw [gevTail_def]; by_cases hξ : ξ = 0
  · simp only [hξ, ↓reduceIte]; fun_prop
  · simp only [hξ, ↓reduceIte]; fun_prop (disch := left; exact hw.ne')

private theorem strictAntiOn_gevTail (ξ : ℝ) : StrictAntiOn (gevTail ξ) {x : ℝ | 0 < 1 + ξ * x} :=
    fun x hx _ hy hxy ↦ by
  dsimp only [gevTail]; by_cases hξ : ξ = 0
  · simp only [hξ, ↓reduceIte]; exact exp_lt_exp.mpr (neg_lt_neg hxy)
  · simp only [hξ, ↓reduceIte]; rcases lt_or_gt_of_ne hξ with hneg | hpos
    · exact Real.rpow_lt_rpow hy.le (by nlinarith) (div_pos_of_neg_of_neg (by norm_num) hneg)
    · exact Real.rpow_lt_rpow_of_neg hx (by nlinarith) (div_neg_of_neg_of_pos (by norm_num) hpos)

private theorem cdf_gev_zero_one_eq_exp_neg {ξ x : ℝ} (hw : 0 < 1 + ξ * x) :
    cdf (generalizedExtremeValueMeasure 0 1 ξ) x = exp (-gevTail ξ x) := by
  by_cases hξ : ξ = 0
  · subst hξ; rw [cdf_generalizedExtremeValueMeasure_zero zero_lt_one]; simp [gevTail]
  · rw [cdf_generalizedExtremeValueMeasure_eq zero_lt_one hξ,
      ite_eq_left (by simpa using hw : 0 < 1 + ξ * ((x - 0) / 1))]; simp [gevTail, hξ]

private theorem survival_gpd_one_eq_gevTail {ξ y : ℝ} (hy : 0 ≤ y) (hw : 0 < 1 + ξ * y) :
    1 - cdf (generalizedParetoMeasure 1 ξ) y = gevTail ξ y := by
  rw [cdf_generalizedParetoMeasure_eq zero_lt_one]; rcases hy.eq_or_lt with rfl | hy_pos
  · simp [gevTail]
  · rw [ite_eq_right hy_pos.not_ge]; by_cases hξ : ξ = 0 <;> simp [hξ, hw, gevTail]

private theorem one_add_mul_gevInvTail {ξ τ : ℝ} (hτ : 0 < τ) : 0 < 1 + ξ * gevInvTail ξ τ := by
  dsimp only [gevInvTail]; by_cases hξ : ξ = 0
  · simp [hξ]
  · simp only [hξ, ↓reduceIte,
      show 1 + ξ * ((τ ^ (-ξ) - 1) / ξ) = τ ^ (-ξ) by field_simp [hξ]; ring]
    exact rpow_pos_of_pos hτ _

private theorem gevTail_gevInvTail {ξ τ : ℝ} (hτ : 0 < τ) : gevTail ξ (gevInvTail ξ τ) = τ := by
  by_cases hξ : ξ = 0
  · simp [gevTail, gevInvTail, hξ, exp_log hτ]
  · simp only [gevTail, gevInvTail, hξ, ↓reduceIte,
      show 1 + ξ * ((τ ^ (-ξ) - 1) / ξ) = τ ^ (-ξ) by field_simp [hξ]; ring,
      ← rpow_mul hτ.le, show -ξ * (-1 / ξ) = 1 by field_simp [hξ], rpow_one]

private theorem gevInvTail_gevTail {ξ x : ℝ} (hw : 0 < 1 + ξ * x) :
    gevInvTail ξ (gevTail ξ x) = x := by
  by_cases hξ : ξ = 0
  · simp [gevTail, gevInvTail, hξ]
  · simp only [gevTail, gevInvTail, hξ, ↓reduceIte, ← rpow_mul hw.le,
      show (-1 / ξ) * -ξ = 1 by field_simp [hξ], rpow_one]; field_simp [hξ]; ring

private theorem continuousOn_gevInvTail (ξ : ℝ) : ContinuousOn (gevInvTail ξ) (Ioi 0) :=
    fun τ (hτ : 0 < τ) ↦ by
  rw [gevInvTail_def]; by_cases hξ : ξ = 0
  · simp only [hξ, ↓reduceIte]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hτ.ne'))
  · simp only [hξ, ↓reduceIte]; exact ContinuousAt.continuousWithinAt
      (by fun_prop (disch := first | exact hξ | left; exact hτ.ne'))

private theorem strictAntiOn_gevInvTail (ξ : ℝ) : StrictAntiOn (gevInvTail ξ) (Ioi 0) :=
    fun u (hu : 0 < u) v (hv : 0 < v) huv ↦ by
  by_contra hnot; have hle := not_lt.mp hnot
  rcases hle.eq_or_lt with heq | hlt
  · have hcon := congrArg (gevTail ξ) heq
    rw [gevTail_gevInvTail hu, gevTail_gevInvTail hv] at hcon; exact huv.ne hcon
  · have hanti : gevTail ξ (gevInvTail ξ v) < gevTail ξ (gevInvTail ξ u) :=
      strictAntiOn_gevTail ξ (one_add_mul_gevInvTail hu) (one_add_mul_gevInvTail hv) hlt
    rw [gevTail_gevInvTail hu, gevTail_gevInvTail hv] at hanti; exact huv.not_gt hanti

private theorem one_add_mul_pos_of_le_inv_two_abs_add_one {ξ y : ℝ}
    (hy : |y| ≤ 1 / (2 * (|ξ| + 1))) : 0 < 1 + ξ * y := by
  have h1 : |ξ * y| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hy (abs_nonneg ξ)).trans <| by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith [abs_nonneg ξ]
  linarith [neg_abs_le (ξ * y)]

private theorem bddAbove_range_pot_survival_diff (μ : Measure ℝ) {σ : ℝ → ℝ} (hσ : ∀ u, 0 < σ u)
    (ξ u : ℝ) : BddAbove (range fun z : ℝ ↦
      |(if z < 0 then 0 else 1 - survivalFun μ (u + σ u * z) / survivalFun μ u) -
        cdf (generalizedParetoMeasure 1 ξ) z|) := by
  refine ⟨2, ?_⟩; rintro _ ⟨z, rfl⟩; dsimp only; split_ifs with hz
  · rw [zero_sub, abs_neg, abs_of_nonneg (cdf_nonneg _ z)]
    linarith [cdf_le_one (generalizedParetoMeasure 1 ξ) z]
  · have hrat_nn : 0 ≤ survivalFun μ (u + σ u * z) / survivalFun μ u :=
      div_nonneg (survivalFun_nonneg μ _) (survivalFun_nonneg μ _)
    have hrat_le1 : survivalFun μ (u + σ u * z) / survivalFun μ u ≤ 1 := by
      by_cases hS0 : survivalFun μ u = 0
      · simp [hS0]
      · exact (div_le_one (lt_of_le_of_ne (survivalFun_nonneg μ _) (Ne.symm hS0))).mpr
          (antitone_survivalFun μ (le_add_of_nonneg_right (mul_nonneg (hσ u).le (not_lt.mp hz))))
    exact (abs_sub _ _).trans (by
      linarith [abs_of_nonneg (sub_nonneg.mpr hrat_le1),
        abs_of_nonneg (cdf_nonneg (generalizedParetoMeasure 1 ξ) z),
        cdf_le_one (generalizedParetoMeasure 1 ξ) z])

private theorem tendsto_mul_survivalFun_comp {ι : Type*} {l : Filter ι} {μ : Measure ℝ} {ξ : ℝ}
    {σ : ℝ → ℝ} {u : ι → ℝ} {s : ι → ℝ} {τ c : ℝ} (hc : 0 ≤ c)
    (hpt : ∀ y ≥ 0, Tendsto (fun v ↦ survivalFun μ (v + σ v * y) / survivalFun μ v)
      (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y)))
    (hu_end : Tendsto u l (rightEndpointLeftFilter μ))
    (hs_surv : Tendsto (fun i ↦ s i * survivalFun μ (u i)) l (𝓝 τ)) :
    Tendsto (fun i ↦ s i * survivalFun μ (u i + σ (u i) * c)) l
      (𝓝 (τ * (1 - cdf (generalizedParetoMeasure 1 ξ) c))) := by
  refine (hs_surv.mul ((hpt c hc).comp hu_end)).congr' ?_
  filter_upwards [hu_end.eventually (eventually_cdf_lt_one_rightEndpointLeftFilter μ)] with i hlt1
  have hS_ne := (survivalFun_pos_iff_cdf_lt_one.mpr hlt1).ne'
  change s i * survivalFun μ (u i) * (survivalFun μ (u i + σ (u i) * c) / survivalFun μ (u i)) = _
  field_simp [hS_ne]

private theorem forward_pot_survival {μ : Measure ℝ} {ξ : ℝ}
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ)) :
    ∃ σ : ℝ → ℝ, (∀ u : ℝ, 0 < σ u) ∧
      ∀ y ≥ 0, Tendsto (fun u ↦ survivalFun μ (u + σ u * y) / survivalFun μ u)
        (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y)) := by
  obtain ⟨a, b, hdoa_ab⟩ := inMaxDomainOfAttraction_iff.mp hdoa
  obtain ⟨_, _, ha_pos, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp hdoa_ab
  have hcont_gev := continuous_cdf_generalizedExtremeValueMeasure zero_lt_one 0 ξ
  have htail (x : ℝ) (hx : 0 < 1 + ξ * x) :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (b n + a n * x)) atTop (𝓝 (gevTail ξ x)) := by
    have hcdf_pos : 0 < cdf (generalizedExtremeValueMeasure 0 1 ξ) x :=
      cdf_gev_zero_one_eq_exp_neg hx ▸ exp_pos _
    have hm := (tendsto_cdf_pow_iff_tendsto_mul_one_sub_cdf a b hcdf_pos).mp
      (hlim x hcont_gev.continuousAt)
    simp_rw [← survivalFun_def] at hm
    rwa [cdf_gev_zero_one_eq_exp_neg hx, log_exp, neg_neg] at hm
  have hS_zero : Tendsto (survivalFun μ) (rightEndpointLeftFilter μ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    have h0 := htail 0 (by simp); rw [show gevTail ξ 0 = 1 by simp [gevTail]] at h0
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((h0.eventually (Ioo_mem_nhds zero_lt_one one_lt_two)).and
      (eventually_gt_atTop (⌈2 / δ⌉₊ + 1)))
    obtain ⟨⟨h1, h2⟩, hNgt⟩ := hN N le_rfl; rw [mul_zero, add_zero] at h1 h2
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans (Nat.succ_pos _) hNgt)
    have hSN_pos : 0 < survivalFun μ (b N) := pos_of_mul_pos_right h1 hNpos.le
    have hSN_lt : survivalFun μ (b N) < δ := by
      have hδN := (div_lt_iff₀ hδ).mp (by linarith [Nat.le_ceil (2 / δ),
        (by exact_mod_cast hNgt.le : (⌈2 / δ⌉₊ : ℝ) + 1 ≤ N)] : 2 / δ < (N : ℝ))
      nlinarith
    have hbN_lt := (coe_lt_rightEndpoint_iff μ).mpr (survivalFun_pos_iff_cdf_lt_one.mp hSN_pos)
    filter_upwards [eventually_gt_rightEndpointLeftFilter hbN_lt] with u hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (survivalFun_nonneg μ u)]
    exact (antitone_survivalFun μ hu.le).trans_lt hSN_lt
  let nu : ℝ → ℕ := fun u ↦ max ⌊(survivalFun μ u)⁻¹⌋₊ 1; let σ : ℝ → ℝ := fun u ↦ a (nu u)
  have hσ_pos (u : ℝ) : 0 < σ u := ha_pos (nu u) (le_max_right _ _)
  have hS_pos_ev : ∀ᶠ u in rightEndpointLeftFilter μ, 0 < survivalFun μ u :=
    (eventually_cdf_lt_one_rightEndpointLeftFilter μ).mono fun _ hu ↦
      survivalFun_pos_iff_cdf_lt_one.mpr hu
  have hnu_atTop : Tendsto nu (rightEndpointLeftFilter μ) atTop := tendsto_atTop.mpr fun m ↦ by
    have hinv : Tendsto (fun u ↦ (survivalFun μ u)⁻¹) (rightEndpointLeftFilter μ) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hS_zero, hS_pos_ev⟩)
    filter_upwards [hinv.eventually (eventually_ge_atTop ((m : ℝ) + 1))] with u hu
    exact le_trans (Nat.le_floor (by linarith)) (le_max_left _ _)
  have hnu_mul : Tendsto (fun u ↦ (nu u : ℝ) * survivalFun μ u) (rightEndpointLeftFilter μ)
      (𝓝 1) := by
    have h_bounds : ∀ᶠ u in rightEndpointLeftFilter μ,
        1 - survivalFun μ u ≤ (nu u : ℝ) * survivalFun μ u ∧ (nu u : ℝ) * survivalFun μ u ≤ 1 := by
      filter_upwards [hS_pos_ev, hS_zero.eventually (Iio_mem_nhds zero_lt_one)] with u hpos hlt1
      have hnu_eq : nu u = ⌊(survivalFun μ u)⁻¹⌋₊ :=
        max_eq_left (Nat.le_floor (by exact_mod_cast (one_le_inv₀ hpos).mpr hlt1.le))
      rw [hnu_eq]
      have h1 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (survivalFun μ u)⁻¹).le hpos.le
      have h2 := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hpos.le)) hpos.le
      rw [inv_mul_cancel₀ hpos.ne', add_mul, one_mul] at h1; rw [inv_mul_cancel₀ hpos.ne'] at h2
      exact ⟨by linarith, h2⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hS_zero)
      tendsto_const_nhds (h_bounds.mono fun _ h ↦ h.1) (h_bounds.mono fun _ h ↦ h.2)
  have hshift_zero : Tendsto (fun u ↦ (u - b (nu u)) / σ u) (rightEndpointLeftFilter μ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 2) (1 / (2 * (|ξ| + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
    have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hw_pos := one_add_mul_pos_of_le_inv_two_abs_add_one (ξ := ξ) (y := δ)
      (by rw [abs_of_pos hδ_pos]; exact min_le_right _ _)
    have hw_neg := one_add_mul_pos_of_le_inv_two_abs_add_one (ξ := ξ) (y := -δ)
      (by rw [abs_neg, abs_of_pos hδ_pos]; exact min_le_right _ _)
    have ht_zero : gevTail ξ 0 = 1 := by simp [gevTail]
    have ht_lt : gevTail ξ δ < 1 := ht_zero ▸ strictAntiOn_gevTail ξ (by simp) hw_pos hδ_pos
    have ht_gt : 1 < gevTail ξ (-δ) :=
      ht_zero ▸ strictAntiOn_gevTail ξ hw_neg (by simp) (neg_neg_of_pos hδ_pos)
    filter_upwards [
      (hnu_mul.sub ((htail δ hw_pos).comp hnu_atTop)).eventually (Ioi_mem_nhds (sub_pos.mpr ht_lt)),
      (((htail (-δ) hw_neg).comp hnu_atTop).sub hnu_mul).eventually
        (Ioi_mem_nhds (sub_pos.mpr ht_gt)),
      hnu_atTop.eventually (eventually_gt_atTop 0)] with u h1 h2 hnu0
    have hnR_pos : (0 : ℝ) < nu u := Nat.cast_pos.mpr hnu0
    have hu_lt : u < b (nu u) + σ u * δ := by
      by_contra! hge; have hle := mul_le_mul_of_nonneg_left (antitone_survivalFun μ hge) hnR_pos.le
      have h1' : 0 < (nu u : ℝ) * survivalFun μ u -
        (nu u : ℝ) * survivalFun μ (b (nu u) + σ u * δ) := h1; linarith
    have hu_gt : b (nu u) + σ u * (-δ) < u := by
      by_contra! hle'
      have hle := mul_le_mul_of_nonneg_left (antitone_survivalFun μ hle') hnR_pos.le
      have h2' : 0 < (nu u : ℝ) * survivalFun μ (b (nu u) + σ u * (-δ)) -
        (nu u : ℝ) * survivalFun μ u := h2; linarith
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hσ_pos u), div_lt_iff₀ (hσ_pos u), abs_lt]
    exact ⟨by nlinarith [hσ_pos u, hδ_lt_ε], by nlinarith [hσ_pos u, hδ_lt_ε]⟩
  have hratio_interior (z : ℝ) (hwz : 0 < 1 + ξ * z) :
      Tendsto (fun u ↦ survivalFun μ (u + σ u * z) / survivalFun μ u)
        (rightEndpointLeftFilter μ) (𝓝 (gevTail ξ z)) := by
    have hlin_cont : Continuous fun w : ℝ ↦ 1 + ξ * w := by fun_prop
    have hnum : Tendsto (fun u ↦ (nu u : ℝ) * survivalFun μ (u + σ u * z))
        (rightEndpointLeftFilter μ) (𝓝 (gevTail ξ z)) :=
      tendsto_order.2 ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩
    · have hquot := hnum.div hnu_mul one_ne_zero; rw [div_one] at hquot
      refine hquot.congr' ?_
      filter_upwards [hnu_atTop.eventually (eventually_gt_atTop 0)] with u hnu0
      exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hnu0.ne')
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        ((hlin_cont.continuousAt.eventually (Ioi_mem_nhds hwz)).and
          ((continuousAt_gevTail hwz).eventually (Ioi_mem_nhds hc)))
      have hmem_p : z + r / 2 ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      obtain ⟨hw_p, hc_p⟩ := hball hmem_p
      filter_upwards [hshift_zero.eventually (Iio_mem_nhds (half_pos hr)),
        ((htail (z + r / 2) hw_p).comp hnu_atTop).eventually (Ioi_mem_nhds hc_p)] with u hsh hlim_u
      have hle_arg : u + σ u * z ≤ b (nu u) + σ u * (z + r / 2) := by
        have := (div_lt_iff₀ (hσ_pos u)).mp hsh; linarith
      exact lt_of_lt_of_le hlim_u
        (mul_le_mul_of_nonneg_left (antitone_survivalFun μ hle_arg) (Nat.cast_nonneg _))
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        ((hlin_cont.continuousAt.eventually (Ioi_mem_nhds hwz)).and
          ((continuousAt_gevTail hwz).eventually (Iio_mem_nhds hd)))
      have hmem_m : z - r / 2 ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      obtain ⟨hw_m, hd_m⟩ := hball hmem_m
      filter_upwards [hshift_zero.eventually (Ioi_mem_nhds (neg_neg_of_pos (half_pos hr))),
        ((htail (z - r / 2) hw_m).comp hnu_atTop).eventually (Iio_mem_nhds hd_m)] with u hsh hlim_u
      have hge_arg : b (nu u) + σ u * (z - r / 2) ≤ u + σ u * z := by
        have := (lt_div_iff₀ (hσ_pos u)).mp hsh; linarith
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (antitone_survivalFun μ hge_arg) (Nat.cast_nonneg _)) hlim_u
  refine ⟨σ, hσ_pos, fun y hy ↦ ?_⟩
  by_cases hwy : 0 < 1 + ξ * y
  · rw [survival_gpd_one_eq_gevTail hy hwy]; exact hratio_interior y hwy
  · have hξ_neg : ξ < 0 := by by_contra h; nlinarith [not_lt.mp h, hy]
    have hy_ge : -1 / ξ ≤ y := (div_le_iff_of_neg hξ_neg).mpr (by linarith [not_lt.mp hwy])
    rw [cdf_generalizedParetoMeasure_eq_one_of_neg_div_le zero_lt_one hξ_neg (by simpa using hy_ge),
      sub_self]
    refine tendsto_order.2 ⟨fun c hc ↦ Eventually.of_forall fun u ↦ hc.trans_le
      (div_nonneg (survivalFun_nonneg μ _) (survivalFun_nonneg μ _)), fun d hd ↦ ?_⟩
    have hpow_pos : 0 < -1 / ξ := div_pos_of_neg_of_neg (by norm_num) hξ_neg
    have hc_end : ContinuousAt (fun z : ℝ ↦ (1 + ξ * z) ^ (-1 / ξ)) (-1 / ξ) := by
      fun_prop (disch := right; exact hpow_pos.le)
    have hval : (1 + ξ * (-1 / ξ)) ^ (-1 / ξ) = 0 := by
      rw [show 1 + ξ * (-1 / ξ) = 0 by field_simp [hξ_neg.ne]; ring, Real.zero_rpow hpow_pos.ne']
    have hlim_end : Tendsto (fun z : ℝ ↦ (1 + ξ * z) ^ (-1 / ξ)) (𝓝[<] (-1 / ξ)) (𝓝 0) :=
      hval ▸ hc_end.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (-1 / ξ)))
    have hev_z : ∀ᶠ z : ℝ in 𝓝[<] (-1 / ξ), z ∈ Ioo 0 (-1 / ξ) ∧ (1 + ξ * z) ^ (-1 / ξ) < d := by
      filter_upwards [Ioo_mem_nhdsLT hpow_pos, hlim_end.eventually (Iio_mem_nhds hd)]
        with z hz1 hz2 using ⟨hz1, hz2⟩
    obtain ⟨z, hz_mem, hz_lt⟩ := hev_z.exists
    have hzv : 0 < 1 + ξ * z := by have := (lt_div_iff_of_neg hξ_neg).mp hz_mem.2; linarith
    filter_upwards [(hratio_interior z hzv).eventually
      (Iio_mem_nhds (by simpa [gevTail, hξ_neg.ne] using hz_lt))] with u hu_lt
    have hzy : z ≤ y := hz_mem.2.le.trans hy_ge
    exact (div_le_div_of_nonneg_right (antitone_survivalFun μ (by nlinarith [hσ_pos u]))
      (survivalFun_nonneg μ u)).trans_lt hu_lt

private theorem exists_pos_interior_gpd_point (ξ : ℝ) :
    ∃ y₀ > 0, 0 < 1 + ξ * y₀ ∧ 0 < 1 - cdf (generalizedParetoMeasure 1 ξ) y₀ ∧
      1 - cdf (generalizedParetoMeasure 1 ξ) y₀ < 1 := by
  let y₀ : ℝ := if ξ < 0 then -1 / (2 * ξ) else 1; have hy₀_pos : 0 < y₀ := by
    dsimp only [y₀]; split_ifs with h
    · exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
    · exact zero_lt_one
  have hw₀ : 0 < 1 + ξ * y₀ := by
    dsimp only [y₀]; split_ifs with h
    · have : ξ * (-1 / (2 * ξ)) = -1 / 2 := by field_simp [h.ne]
      linarith
    · nlinarith [not_lt.mp h]
  refine ⟨y₀, hy₀_pos, hw₀, ?_, ?_⟩
  · rw [survival_gpd_one_eq_gevTail hy₀_pos.le hw₀]; exact gevTail_pos hw₀
  · rw [survival_gpd_one_eq_gevTail hy₀_pos.le hw₀]
    exact (show gevTail ξ 0 = 1 by simp [gevTail]) ▸ strictAntiOn_gevTail ξ (by simp) hw₀ hy₀_pos

private theorem tendsto_survivalFun_zero_of_pot {μ : Measure ℝ}
    {ξ : ℝ} {σ : ℝ → ℝ}
    (hpt : ∀ y ≥ 0, Tendsto (fun u ↦ survivalFun μ (u + σ u * y) / survivalFun μ u)
      (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y))) :
    Tendsto (survivalFun μ) (rightEndpointLeftFilter μ) (𝓝 0) := by
  obtain ⟨y₀, hy₀_pos, _, hG₀_pos, hG₀_lt⟩ := exists_pos_interior_gpd_point ξ
  let r : ℝ := (1 + (1 - cdf (generalizedParetoMeasure 1 ξ) y₀)) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hev_step : ∀ᶠ u in rightEndpointLeftFilter μ,
      0 < survivalFun μ (u + σ u * y₀) ∧ survivalFun μ (u + σ u * y₀) < r * survivalFun μ u := by
    have hmid : 1 - cdf (generalizedParetoMeasure 1 ξ) y₀ < r := by dsimp [r]; linarith
    filter_upwards [eventually_cdf_lt_one_rightEndpointLeftFilter μ,
      (hpt y₀ hy₀_pos.le).eventually (Ioo_mem_nhds hG₀_pos hmid)] with u hu hrat
    have hSu := survivalFun_pos_iff_cdf_lt_one.mpr hu
    exact ⟨by linarith [(lt_div_iff₀ hSu).mp hrat.1], by linarith [(div_lt_iff₀ hSu).mp hrat.2]⟩
  let Sset : Set ℝ := (survivalFun μ) '' {u : ℝ | (u : EReal) < rightEndpoint μ}
  obtain ⟨u₀, hu₀⟩ := (eventually_cdf_lt_one_rightEndpointLeftFilter μ).exists
  have hS_ne : Sset.Nonempty := ⟨survivalFun μ u₀, u₀, (coe_lt_rightEndpoint_iff μ).mpr hu₀, rfl⟩
  have hS_bdd : BddBelow Sset := ⟨0, by rintro _ ⟨u, -, rfl⟩; exact survivalFun_nonneg μ u⟩
  let L : ℝ := sInf Sset; have hlim_L : Tendsto (survivalFun μ) (rightEndpointLeftFilter μ) (𝓝 L) :=
    tendsto_order.2 ⟨fun c hc ↦ (eventually_cdf_lt_one_rightEndpointLeftFilter μ).mono fun u hu ↦
      hc.trans_le (csInf_le hS_bdd ⟨u, (coe_lt_rightEndpoint_iff μ).mpr hu, rfl⟩), fun d hd ↦ by
      obtain ⟨_, ⟨u₁, hu₁, rfl⟩, hu₁d⟩ := exists_lt_of_csInf_lt hS_ne hd
      exact (eventually_gt_rightEndpointLeftFilter hu₁).mono fun u hu ↦
        (antitone_survivalFun μ hu.le).trans_lt hu₁d⟩
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne
      (le_csInf hS_ne (by rintro _ ⟨u, -, rfl⟩; exact survivalFun_nonneg μ u)) (Ne.symm hne)
    have hLr_gt : L < L / r := (lt_div_iff₀ hr_pos).mpr (by nlinarith)
    obtain ⟨u, _, hu_step, hu_close⟩ := ((eventually_cdf_lt_one_rightEndpointLeftFilter μ).and
      (hev_step.and (hlim_L.eventually (Iio_mem_nhds hLr_gt)))).exists
    have hLv : L ≤ survivalFun μ (u + σ u * y₀) := csInf_le hS_bdd ⟨u + σ u * y₀,
      (coe_lt_rightEndpoint_iff μ).mpr (survivalFun_pos_iff_cdf_lt_one.mp hu_step.1), rfl⟩
    linarith [hu_step.2, (lt_div_iff₀ hr_pos).mp hu_close]
  rwa [hL_zero] at hlim_L

private theorem tendsto_measureReal_Ici_div_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ξ : ℝ} {σ : ℝ → ℝ}
    (hpt : ∀ y ≥ 0, Tendsto (fun u ↦ survivalFun μ (u + σ u * y) / survivalFun μ u)
      (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y))) :
    Tendsto (fun u ↦ μ.real (Ici u) / survivalFun μ u) (rightEndpointLeftFilter μ) (𝓝 1) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩
  · filter_upwards [eventually_cdf_lt_one_rightEndpointLeftFilter μ] with u hu
    refine hc.trans_le ((one_le_div (survivalFun_pos_iff_cdf_lt_one.mpr hu)).mpr ?_)
    rw [survivalFun_eq_measureReal_Ioi]; exact measureReal_mono Ioi_subset_Ici_self
  · by_contra hnot
    have hfreq : ∃ᶠ u in rightEndpointLeftFilter μ, d ≤ μ.real (Ici u) / survivalFun μ u := by
      simpa only [not_eventually, not_lt] using hnot
    have hd_pos : 0 < d := zero_lt_one.trans hd
    have hcont_gpd : Continuous (fun y ↦ 1 - cdf (generalizedParetoMeasure 1 ξ) y) :=
      continuous_const.sub (continuous_cdf_generalizedParetoMeasure zero_lt_one ξ)
    have hval0 : 1 - cdf (generalizedParetoMeasure 1 ξ) 0 = 1 := by
      rw [cdf_generalizedParetoMeasure_of_nonpos zero_lt_one ξ le_rfl, sub_zero]
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp
      ((hcont_gpd.continuousAt (x := 0)).eventually
      (Ioi_mem_nhds (hval0 ▸ inv_lt_one_of_one_lt₀ hd)))
    let ε : ℝ := min (r / 2) (1 / (2 * (|ξ| + 1)))
    have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (by positivity)
    have hGε_gt : d⁻¹ < 1 - cdf (generalizedParetoMeasure 1 ξ) ε := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hwε := one_add_mul_pos_of_le_inv_two_abs_add_one (ξ := ξ) (y := ε)
      (by rw [abs_of_pos hε_pos]; exact min_le_right _ _)
    have hGε_lt1 : 1 - cdf (generalizedParetoMeasure 1 ξ) ε < 1 := by
      rw [survival_gpd_one_eq_gevTail hε_pos.le hwε]
      exact (show gevTail ξ 0 = 1 by simp [gevTail]) ▸ strictAntiOn_gevTail ξ (by simp) hwε hε_pos
    let m₁ : ℝ := (d⁻¹ + (1 - cdf (generalizedParetoMeasure 1 ξ) ε)) / 2
    let m₂ : ℝ := ((1 - cdf (generalizedParetoMeasure 1 ξ) ε) + 1) / 2
    have hm₁_gt : d⁻¹ < m₁ := by dsimp [m₁]; linarith
    have hm₁_lt : m₁ < 1 - cdf (generalizedParetoMeasure 1 ξ) ε := by dsimp [m₁]; linarith
    have hm₂_gt : 1 - cdf (generalizedParetoMeasure 1 ξ) ε < m₂ := by dsimp [m₂]; linarith
    have hm₂_lt1 : m₂ < 1 := by dsimp [m₂]; linarith
    have hev_band : ∀ᶠ v in rightEndpointLeftFilter μ, cdf μ v < 1 ∧
        m₁ < survivalFun μ (v + σ v * ε) / survivalFun μ v ∧
        survivalFun μ (v + σ v * ε) / survivalFun μ v < m₂ := by
      filter_upwards [eventually_cdf_lt_one_rightEndpointLeftFilter μ,
        (hpt ε hε_pos.le).eventually (Ioo_mem_nhds hm₁_lt hm₂_gt)] with v hv hrat
      exact ⟨hv, hrat.1, hrat.2⟩
    rw [rightEndpointLeftFilter_def, eventually_comap] at hev_band
    obtain ⟨V, hV_open, hV_mem, hV_sub⟩ := mem_nhdsWithin.mp hev_band
    have hev_V : ∀ᶠ u : ℝ in rightEndpointLeftFilter μ, (u : EReal) ∈ V ∧ cdf μ u < 1 := by
      refine Filter.Eventually.and ?_ (eventually_cdf_lt_one_rightEndpointLeftFilter μ)
      rw [rightEndpointLeftFilter_def, eventually_comap]
      filter_upwards [nhdsWithin_le_nhds (hV_open.mem_nhds hV_mem)] with z hz u rfl using hz
    obtain ⟨u, hu_d, hu_V, hu_cdf⟩ := (hfreq.and_eventually hev_V).exists
    have hSu_pos := survivalFun_pos_iff_cdf_lt_one.mpr hu_cdf
    have hIci_pos : 0 < μ.real (Ici u) := lt_of_lt_of_le hSu_pos
      (by rw [survivalFun_eq_measureReal_Ioi]; exact measureReal_mono Ioi_subset_Ici_self)
    have hv_in_V : ∀ᶠ v : ℝ in 𝓝[<] u, (v : EReal) ∈ V :=
      (continuous_coe_real_ereal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio u))).eventually (hV_open.mem_nhds hu_V)
    have hm₂_pos : 0 < m₂ := by linarith [inv_pos.mpr hd_pos]
    have h_upper : μ.real (Ici u) < (1 / m₂) * μ.real (Ici u) := by
      nlinarith [(one_lt_div hm₂_pos).mpr hm₂_lt1]
    have hev_v : ∀ᶠ v : ℝ in 𝓝[<] u,
        v < u ∧ (v : EReal) ∈ V ∧ survivalFun μ v < (1 / m₂) * μ.real (Ici u) := by
      filter_upwards [self_mem_nhdsWithin, hv_in_V,
        (tendsto_survivalFun_nhdsLT μ u).eventually (Iio_mem_nhds h_upper)] with v h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨v, hvu, hvV, hv_lt_top⟩ := hev_v.exists
    have hv_cdf : cdf μ v < 1 := (monotone_cdf μ hvu.le).trans_lt hu_cdf
    obtain ⟨_, hv_gt_m1, hv_lt_m2⟩ := hV_sub ⟨hvV, (coe_lt_rightEndpoint_iff μ).mpr hv_cdf⟩ v rfl
    have hSv_pos := survivalFun_pos_iff_cdf_lt_one.mpr hv_cdf
    have hSv_ge_Ici : μ.real (Ici u) ≤ survivalFun μ v := by
      rw [survivalFun_eq_measureReal_Ioi]; exact measureReal_mono fun x hx ↦ hvu.trans_le hx
    rcases lt_or_ge (v + σ v * ε) u with h_lt_u | h_ge_u
    · have hS_step_ge : μ.real (Ici u) ≤ survivalFun μ (v + σ v * ε) := by
        rw [survivalFun_eq_measureReal_Ioi]; exact measureReal_mono fun x hx ↦ h_lt_u.trans_le hx
      have hmul := mul_lt_mul_of_pos_left hv_lt_top hm₂_pos
      rw [← mul_assoc, mul_one_div_cancel hm₂_pos.ne', one_mul] at hmul
      linarith [(div_lt_iff₀ hSv_pos).mp hv_lt_m2]
    · have hdu := (le_div_iff₀ hSu_pos).mp hu_d
      have : m₁ * (d * survivalFun μ u) ≤ m₁ * survivalFun μ v :=
        mul_le_mul_of_nonneg_left (hdu.trans hSv_ge_Ici) ((inv_pos.mpr hd_pos).trans hm₁_gt).le
      nlinarith [antitone_survivalFun μ h_ge_u, (lt_div_iff₀ hSv_pos).mp hv_gt_m1,
        (inv_lt_iff_one_lt_mul₀ hd_pos).mp hm₁_gt]

private theorem tendsto_quantile_one_sub_div_endpointFilter {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ξ : ℝ} {σ : ℝ → ℝ}
    (hpt : ∀ y ≥ 0, Tendsto (fun u ↦ survivalFun μ (u + σ u * y) / survivalFun μ u)
      (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y))) {τ : ℝ}
    (hτ : 0 < τ) :
    Tendsto (fun n : ℕ ↦ μ.quantile (1 - τ / n)) atTop (rightEndpointLeftFilter μ) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (μ.quantile (1 - τ / n))) atTop (𝓝 τ) := by
  have hS_zero := tendsto_survivalFun_zero_of_pot hpt
  have hlevel : Tendsto (fun n : ℕ ↦ 1 - τ / (n : ℝ)) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_gt_atTop 0).mono fun n hn ↦
      mem_Iio.mpr (by linarith [div_pos hτ (Nat.cast_pos.mpr hn)])⟩
    have h0 : Tendsto (fun n : ℕ ↦ τ * (n : ℝ)⁻¹) atTop (𝓝 (τ * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h0; simpa only [sub_zero, div_eq_mul_inv] using tendsto_const_nhds.sub h0
  have hp_mem : ∀ᶠ n : ℕ in atTop, 0 < 1 - τ / (n : ℝ) ∧ 1 - τ / (n : ℝ) < 1 := by
    filter_upwards [eventually_gt_atTop (⌈τ⌉₊ + 1)] with n hn
    have hn_gt : τ < (n : ℝ) := by
      linarith [Nat.le_ceil τ, (by exact_mod_cast hn.le : (⌈τ⌉₊ : ℝ) + 1 ≤ n)]
    have hn_pos : (0 : ℝ) < n := by linarith
    exact ⟨by linarith [(div_lt_one hn_pos).mpr hn_gt], by linarith [div_pos hτ hn_pos]⟩
  have hcdf_lt1 : ∀ᶠ n : ℕ in atTop, cdf μ (μ.quantile (1 - τ / n)) < 1 := by
    filter_upwards [hp_mem, eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    obtain ⟨u, hu_lt1, hu_small⟩ := ((eventually_cdf_lt_one_rightEndpointLeftFilter μ).and
      (hS_zero.eventually (Iio_mem_nhds (div_pos hτ (by positivity : 0 < 2 * (n : ℝ)))))).exists
    have hhalf : τ / (2 * (n : ℝ)) ≤ τ / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hnR]; nlinarith
    exact (monotone_cdf μ ((Measure.quantile_le_iff μ hn.1 hn.2).mpr
      (by rw [survivalFun_def] at hu_small; linarith))).trans_lt hu_lt1
  have hq_end := tendsto_rightEndpointLeftFilter_of_tendsto_lt
    ((tendsto_quantile_nhdsLT_one_rightEndpoint μ).comp hlevel) hcdf_lt1
  refine ⟨hq_end, ?_⟩
  have h_hi : ∀ᶠ n : ℕ in atTop, (n : ℝ) * survivalFun μ (μ.quantile (1 - τ / n)) ≤ τ := by
    filter_upwards [hp_mem, eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hS_le : survivalFun μ (μ.quantile (1 - τ / n)) ≤ τ / n := by
      rw [survivalFun_def]; linarith [Measure.le_cdf_quantile μ hn.2]
    exact (mul_le_mul_of_nonneg_left hS_le hnR.le).trans_eq (mul_div_cancel₀ τ hnR.ne')
  have h_lo_fun : Tendsto (fun n : ℕ ↦ τ / (μ.real (Ici (μ.quantile (1 - τ / n))) /
      survivalFun μ (μ.quantile (1 - τ / n)))) atTop (𝓝 τ) := by
    have hd := (tendsto_const_nhds (x := τ)).div
      ((tendsto_measureReal_Ici_div_survivalFun hpt).comp hq_end) one_ne_zero
    rw [div_one] at hd; exact hd.congr fun _ ↦ rfl
  have h_lo : ∀ᶠ n : ℕ in atTop, τ / (μ.real (Ici (μ.quantile (1 - τ / n))) /
      survivalFun μ (μ.quantile (1 - τ / n))) ≤
      (n : ℝ) * survivalFun μ (μ.quantile (1 - τ / n)) := by
    filter_upwards [hp_mem, hcdf_lt1, eventually_gt_atTop 0] with n hn hlt1 hn0
    have hS_pos := survivalFun_pos_iff_cdf_lt_one.mpr hlt1
    have hIci_ge : τ / (n : ℝ) ≤ μ.real (Ici (μ.quantile (1 - τ / n))) := by
      rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
      linarith [Measure.measureReal_Iio_quantile_le μ hn.1]
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hIci_pos := lt_of_lt_of_le (div_pos hτ hnR) hIci_ge
    rw [div_div_eq_mul_div, div_le_iff₀ hIci_pos]; nlinarith [(div_le_iff₀' hnR).mp hIci_ge]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_fun tendsto_const_nhds h_lo h_hi

private theorem tendsto_quantile_shift_of_pot {μ : Measure ℝ} [IsProbabilityMeasure μ] {ξ : ℝ}
    {σ : ℝ → ℝ} (hσ : ∀ u : ℝ, 0 < σ u)
    (hpt : ∀ y ≥ 0, Tendsto (fun u ↦ survivalFun μ (u + σ u * y) / survivalFun μ u)
      (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y)))
    (hunif : Tendsto (fun u ↦ sSup (range fun y : ℝ ↦
      |(if y < 0 then 0 else 1 - survivalFun μ (u + σ u * y) / survivalFun μ u) -
        cdf (generalizedParetoMeasure 1 ξ) y|)) (rightEndpointLeftFilter μ) (𝓝 0))
    {τ : ℝ} (hτ1 : 1 < τ) :
    Tendsto (fun n : ℕ ↦ (μ.quantile (1 - τ / n) - μ.quantile (1 - 1 / n)) /
      σ (μ.quantile (1 - 1 / n))) atTop (𝓝 (gevInvTail ξ τ)) := by
  let un : ℝ → ℕ → ℝ := fun r n ↦ μ.quantile (1 - r / n)
  let b : ℕ → ℝ := fun n ↦ un 1 n; let a : ℕ → ℝ := fun n ↦ σ (b n)
  obtain ⟨hb_end, hb_surv⟩ := tendsto_quantile_one_sub_div_endpointFilter hpt zero_lt_one
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ1
  obtain ⟨hu_end, hu_surv⟩ := tendsto_quantile_one_sub_div_endpointFilter hpt hτ_pos
  have hτ_inv_pos : 0 < τ⁻¹ := inv_pos.mpr hτ_pos
  have hw_yτ := one_add_mul_gevInvTail (ξ := ξ) hτ_inv_pos
  have htail_yτ := gevTail_gevInvTail (ξ := ξ) hτ_inv_pos
  have hyτ_pos : 0 < gevInvTail ξ (τ⁻¹) := (show gevInvTail ξ 1 = 0 by simp [gevInvTail]) ▸
    strictAntiOn_gevInvTail ξ hτ_inv_pos (mem_Ioi.mpr zero_lt_one) (inv_lt_one_of_one_lt₀ hτ1)
  let yn : ℕ → ℝ := fun n ↦ (b n - un τ n) / σ (un τ n)
  have hyn_lim : Tendsto yn atTop (𝓝 (gevInvTail ξ (τ⁻¹))) := by
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩
    · let c' : ℝ := max c (gevInvTail ξ (τ⁻¹) / 2)
      have hc'_pos : 0 < c' := lt_of_lt_of_le (half_pos hyτ_pos) (le_max_right _ _)
      have hc'_lt : c' < gevInvTail ξ (τ⁻¹) := max_lt hc (half_lt_self hyτ_pos)
      have hw_c' : 0 < 1 + ξ * c' := by
        rcases le_or_gt 0 ξ <;> nlinarith [hc'_pos, hc'_lt, hw_yτ]
      have hgt_one : 1 < τ * (1 - cdf (generalizedParetoMeasure 1 ξ) c') := by
        rw [survival_gpd_one_eq_gevTail hc'_pos.le hw_c']
        have hgt := strictAntiOn_gevTail ξ hw_c' hw_yτ hc'_lt
        rw [htail_yτ] at hgt; exact (inv_lt_iff_one_lt_mul₀' hτ_pos).mp hgt
      have hprod_c' := tendsto_mul_survivalFun_comp hc'_pos.le hpt hu_end hu_surv
      filter_upwards [(hprod_c'.sub hb_surv).eventually (Ioi_mem_nhds (sub_pos.mpr hgt_one)),
        eventually_gt_atTop 0] with n hdiff hn0
      have h_arg_lt : un τ n + σ (un τ n) * c' < b n := by
        by_contra! hge
        have hle := mul_le_mul_of_nonneg_left (antitone_survivalFun μ hge) (Nat.cast_nonneg n)
        have hdiff' : 0 < (n : ℝ) * survivalFun μ (un τ n + σ (un τ n) * c') -
          (n : ℝ) * survivalFun μ (b n) := hdiff; linarith
      exact (le_max_left c _).trans_lt ((lt_div_iff₀ (hσ _)).mpr (by linarith))
    · have hca : ContinuousAt (fun w ↦ 1 + ξ * w) (gevInvTail ξ (τ⁻¹)) :=
        (by fun_prop : Continuous fun w ↦ 1 + ξ * w).continuousAt
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hca.eventually (Ioi_mem_nhds hw_yτ))
      let η₀ := min ((d - gevInvTail ξ (τ⁻¹)) / 2) (r / 2)
      have hη₀_pos : 0 < η₀ := lt_min (by linarith) (half_pos hr)
      let d' := gevInvTail ξ (τ⁻¹) + η₀; have hd'_pos : 0 < d' := add_pos hyτ_pos hη₀_pos
      have hw_d' : 0 < 1 + ξ * d' := hball <| by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη₀_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hr)
      have hlt_one : τ * (1 - cdf (generalizedParetoMeasure 1 ξ) d') < 1 := by
        rw [survival_gpd_one_eq_gevTail hd'_pos.le hw_d']
        have hlt := strictAntiOn_gevTail ξ hw_yτ hw_d' (lt_add_of_pos_right _ hη₀_pos)
        rw [htail_yτ] at hlt
        simpa [mul_inv_cancel₀ hτ_pos.ne'] using mul_lt_mul_of_pos_left hlt hτ_pos
      have hprod_d' := tendsto_mul_survivalFun_comp hd'_pos.le hpt hu_end hu_surv
      filter_upwards [(hb_surv.sub hprod_d').eventually (Ioi_mem_nhds (sub_pos.mpr hlt_one)),
        eventually_gt_atTop 0] with n hdiff _
      have h_arg_gt : b n < un τ n + σ (un τ n) * d' := by
        by_contra! hle'
        have hle := mul_le_mul_of_nonneg_left (antitone_survivalFun μ hle') (Nat.cast_nonneg n)
        have hdiff' : 0 < (n : ℝ) * survivalFun μ (b n) -
          (n : ℝ) * survivalFun μ (un τ n + σ (un τ n) * d') := hdiff; linarith
      have hyn_lt : yn n < d' := by dsimp only [yn]; rw [div_lt_iff₀ (hσ _)]; linarith
      refine hyn_lt.trans_le ?_
      dsimp [d', η₀]; linarith [min_le_left ((d - gevInvTail ξ (τ⁻¹)) / 2) (r / 2)]
  let rn : ℕ → ℝ := fun n ↦ σ (b n) / σ (un τ n)
  obtain ⟨z, hz_pos, hw_z, _, _⟩ := exists_pos_interior_gpd_point ξ
  let w_target : ℝ := gevInvTail ξ (τ⁻¹) + (1 + ξ * gevInvTail ξ (τ⁻¹)) * z
  have hw_wt : 0 < 1 + ξ * w_target := by
    rw [show 1 + ξ * w_target = (1 + ξ * gevInvTail ξ (τ⁻¹)) * (1 + ξ * z) by
      dsimp [w_target]; ring]
    exact mul_pos hw_yτ hw_z
  have htail_wt : gevTail ξ w_target = τ⁻¹ * gevTail ξ z := by
    rw [← htail_yτ]; by_cases hξ0 : ξ = 0
    · simp [gevTail, w_target, hξ0, exp_add, mul_comm]
    · simp only [gevTail, hξ0, ↓reduceIte,
        show 1 + ξ * w_target = (1 + ξ * gevInvTail ξ (τ⁻¹)) * (1 + ξ * z) by
          dsimp [w_target]; ring,
        mul_rpow hw_yτ.le hw_z.le]
  let wn : ℕ → ℝ := fun n ↦ yn n + rn n * z; have hwn_ev_pos : ∀ᶠ n in atTop, 0 < wn n :=
    (hyn_lim.eventually (Ioi_mem_nhds hyτ_pos)).mono fun n hyn_pos ↦
      add_pos hyn_pos (mul_pos (div_pos (hσ _) (hσ _)) hz_pos)
  have hemp_lim : Tendsto (fun n : ℕ ↦
      survivalFun μ (un τ n + σ (un τ n) * wn n) / survivalFun μ (un τ n)) atTop
      (𝓝 (gevTail ξ w_target)) := by
    have h1 := (hb_surv.div hu_surv hτ_pos.ne').mul ((hpt z hz_pos.le).comp hb_end)
    rw [one_div, survival_gpd_one_eq_gevTail hz_pos.le hw_z, ← htail_wt] at h1
    refine h1.congr' ?_
    filter_upwards [hb_end.eventually (eventually_cdf_lt_one_rightEndpointLeftFilter μ),
      hu_end.eventually (eventually_cdf_lt_one_rightEndpointLeftFilter μ), eventually_gt_atTop 0]
      with n hb_lt hu_lt hn0
    have hn_ne := Nat.cast_ne_zero (R := ℝ).mpr hn0.ne'
    have hSb_ne : survivalFun μ (b n) ≠ 0 := (survivalFun_pos_iff_cdf_lt_one.mpr hb_lt).ne'
    have hSu_ne : survivalFun μ (un τ n) ≠ 0 := (survivalFun_pos_iff_cdf_lt_one.mpr hu_lt).ne'
    have harg : un τ n + σ (un τ n) * wn n = b n + σ (b n) * z := by
      dsimp only [wn, yn, rn]; field_simp [(hσ (un τ n)).ne']; ring
    change ((n : ℝ) * survivalFun μ (b n) / ((n : ℝ) * survivalFun μ (un τ n))) *
        (survivalFun μ (b n + σ (b n) * z) / survivalFun μ (b n)) =
      survivalFun μ (un τ n + σ (un τ n) * wn n) / survivalFun μ (un τ n)
    rw [harg]; field_simp [hn_ne, hSb_ne, hSu_ne]
  have hgpd_wn_lim : Tendsto (fun n : ℕ ↦ 1 - cdf (generalizedParetoMeasure 1 ξ) (wn n))
      atTop (𝓝 (gevTail ξ w_target)) := by
    have hdiff_zero : Tendsto (fun n : ℕ ↦ (1 - cdf (generalizedParetoMeasure 1 ξ) (wn n)) -
        survivalFun μ (un τ n + σ (un τ n) * wn n) / survivalFun μ (un τ n)) atTop (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hunif.comp hu_end))
      filter_upwards [hwn_ev_pos] with n hwn_pos
      rw [sub_zero, Real.norm_eq_abs, show |(1 - cdf (generalizedParetoMeasure 1 ξ) (wn n)) -
          survivalFun μ (un τ n + σ (un τ n) * wn n) / survivalFun μ (un τ n)| =
        |(if wn n < 0 then 0 else
          1 - survivalFun μ (un τ n + σ (un τ n) * wn n) / survivalFun μ (un τ n)) -
          cdf (generalizedParetoMeasure 1 ξ) (wn n)| by
        rw [ite_eq_right hwn_pos.not_gt]; congr 1; ring]
      exact le_csSup (bddAbove_range_pot_survival_diff μ hσ ξ (un τ n)) ⟨wn n, rfl⟩
    simpa using hdiff_zero.add hemp_lim
  have hwn_lim : Tendsto wn atTop (𝓝 w_target) := by
    have hwt_pos : 0 < gevTail ξ w_target := gevTail_pos hw_wt
    have hev_in_dom : ∀ᶠ n in atTop, 0 < 1 + ξ * wn n := by
      filter_upwards [hwn_ev_pos, hgpd_wn_lim.eventually (Ioi_mem_nhds hwt_pos)] with n hpos hgt
      simpa using (cdf_generalizedParetoMeasure_lt_one_iff zero_lt_one hpos.le).mp (by linarith)
    have htail_wn : Tendsto (fun n ↦ gevTail ξ (wn n)) atTop (𝓝 (gevTail ξ w_target)) :=
      hgpd_wn_lim.congr' (by filter_upwards [hwn_ev_pos, hev_in_dom] with n hp hd using
        survival_gpd_one_eq_gevTail hp.le hd)
    have hcomp : Tendsto (fun n ↦ gevInvTail ξ (gevTail ξ (wn n))) atTop
        (𝓝 (gevInvTail ξ (gevTail ξ w_target))) :=
      ((continuousOn_gevInvTail ξ).continuousWithinAt hwt_pos).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨htail_wn, hev_in_dom.mono fun _ h ↦ gevTail_pos h⟩)
    rw [gevInvTail_gevTail hw_wt] at hcomp
    exact hcomp.congr' (hev_in_dom.mono fun _ hdom ↦ gevInvTail_gevTail hdom)
  have hrn_lim : Tendsto rn atTop (𝓝 (1 + ξ * gevInvTail ξ (τ⁻¹))) := by
    have h := (hwn_lim.sub hyn_lim).div_const z
    rw [show (w_target - gevInvTail ξ (τ⁻¹)) / z = 1 + ξ * gevInvTail ξ (τ⁻¹) by
      dsimp only [w_target]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hz_pos.ne']] at h
    exact h.congr fun n ↦ by
      dsimp only [wn]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hz_pos.ne']
  have hquot := (hyn_lim.neg).div hrn_lim hw_yτ.ne'
  have htarget_eq : -gevInvTail ξ (τ⁻¹) / (1 + ξ * gevInvTail ξ (τ⁻¹)) = gevInvTail ξ τ := by
    dsimp only [gevInvTail]; by_cases hξ0 : ξ = 0
    · simp [hξ0, log_inv]
    · simp only [hξ0, ↓reduceIte, inv_rpow hτ_pos.le, ← rpow_neg hτ_pos.le, neg_neg,
        show 1 + ξ * ((τ ^ ξ - 1) / ξ) = τ ^ ξ by field_simp [hξ0]; ring]
      rw [rpow_neg hτ_pos.le]; field_simp [hξ0, (rpow_pos_of_pos hτ_pos ξ).ne']; ring
  rw [htarget_eq] at hquot; refine hquot.congr fun n ↦ ?_
  change -yn n / rn n = (un τ n - b n) / a n; dsimp only [yn, rn, a]
  field_simp [(hσ (un τ n)).ne', (hσ (b n)).ne']; ring

private theorem reverse_pot_survival {μ : Measure ℝ} [IsProbabilityMeasure μ] {ξ : ℝ}
    {σ : ℝ → ℝ} (hσ : ∀ u : ℝ, 0 < σ u)
    (hpt : ∀ y ≥ 0, Tendsto (fun u ↦ survivalFun μ (u + σ u * y) / survivalFun μ u)
      (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y)))
    (hunif : Tendsto (fun u ↦ sSup (range fun y : ℝ ↦
      |(if y < 0 then 0 else 1 - survivalFun μ (u + σ u * y) / survivalFun μ u) -
        cdf (generalizedParetoMeasure 1 ξ) y|)) (rightEndpointLeftFilter μ) (𝓝 0)) :
    InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ) := by
  let un : ℝ → ℕ → ℝ := fun τ n ↦ μ.quantile (1 - τ / n)
  let b : ℕ → ℝ := fun n ↦ un 1 n; let a : ℕ → ℝ := fun n ↦ σ (b n)
  obtain ⟨hb_end, hb_surv⟩ := tendsto_quantile_one_sub_div_endpointFilter hpt zero_lt_one
  have h_quant_shift (τ : ℝ) (hτ1 : 1 < τ) :
      Tendsto (fun n : ℕ ↦ (un τ n - b n) / a n) atTop (𝓝 (gevInvTail ξ τ)) :=
    tendsto_quantile_shift_of_pot hσ hpt hunif hτ1
  let _ := isProbabilityMeasure_generalizedExtremeValueMeasure zero_lt_one 0 ξ
  refine inMaxDomainOfAttraction_iff.mpr ⟨a, b, inMaxDomainOfAttractionAlong_iff.mpr
    ⟨inferInstance, inferInstance, fun n _ ↦ hσ (b n), fun x _ ↦ ?_⟩⟩
  by_cases hwx : 0 < 1 + ξ * x
  · have hcdf_pos : 0 < cdf (generalizedExtremeValueMeasure 0 1 ξ) x :=
      cdf_gev_zero_one_eq_exp_neg hwx ▸ exp_pos _
    rw [tendsto_cdf_pow_iff_tendsto_mul_one_sub_cdf a b hcdf_pos,
      cdf_gev_zero_one_eq_exp_neg hwx, log_exp, neg_neg]; simp_rw [← survivalFun_def]
    rcases le_or_gt 0 x with hx_nn | hx_neg
    · have hm := tendsto_mul_survivalFun_comp hx_nn hpt hb_end hb_surv
      rwa [one_mul, survival_gpd_one_eq_gevTail hx_nn hwx] at hm
    · have hτ_gt1 : 1 < gevTail ξ x := (show gevTail ξ 0 = 1 by simp [gevTail]) ▸
        strictAntiOn_gevTail ξ hwx (by simp) hx_neg
      refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩
      · let τ₁ : ℝ := max ((c + gevTail ξ x) / 2) ((1 + gevTail ξ x) / 2)
        have hτ₁_gt1 : 1 < τ₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hx_lt_x1 : x < gevInvTail ξ τ₁ := (gevInvTail_gevTail hwx).symm ▸
          strictAntiOn_gevInvTail ξ (zero_lt_one.trans hτ₁_gt1) (zero_lt_one.trans hτ_gt1)
            (max_lt (by linarith) (by linarith))
        obtain ⟨_, hu1_surv⟩ := tendsto_quantile_one_sub_div_endpointFilter hpt
          (zero_lt_one.trans hτ₁_gt1)
        have hc_lt_τ₁ : c < τ₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        filter_upwards [(h_quant_shift τ₁ hτ₁_gt1).eventually (Ioi_mem_nhds hx_lt_x1),
          hu1_surv.eventually (Ioi_mem_nhds hc_lt_τ₁)]
          with n hsh hsurv
        exact lt_of_lt_of_le hsurv (mul_le_mul_of_nonneg_left (antitone_survivalFun μ
          (by linarith [(lt_div_iff₀ (hσ (b n))).mp hsh])) (Nat.cast_nonneg _))
      · let τ₂ : ℝ := (gevTail ξ x + d) / 2
        have hτ_lt_τ₂ : gevTail ξ x < τ₂ := by dsimp [τ₂]; linarith
        have hτ₂_gt1 : 1 < τ₂ := hτ_gt1.trans hτ_lt_τ₂
        have hx2_lt_x : gevInvTail ξ τ₂ < x := (gevInvTail_gevTail hwx).symm ▸
          strictAntiOn_gevInvTail ξ (zero_lt_one.trans hτ_gt1) (zero_lt_one.trans hτ₂_gt1) hτ_lt_τ₂
        obtain ⟨_, hu2_surv⟩ := tendsto_quantile_one_sub_div_endpointFilter hpt
          (zero_lt_one.trans hτ₂_gt1)
        filter_upwards [(h_quant_shift τ₂ hτ₂_gt1).eventually (Iio_mem_nhds hx2_lt_x),
          hu2_surv.eventually (Iio_mem_nhds (by dsimp [τ₂]; linarith : τ₂ < d))] with n hsh hsurv
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (antitone_survivalFun μ
          (by linarith [(div_lt_iff₀ (hσ (b n))).mp hsh])) (Nat.cast_nonneg _)) hsurv
  · have hξ_ne : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hwx
    rcases lt_or_gt_of_ne hξ_ne with hξ_neg | hξ_pos
    · have hx_ge : -1 / ξ ≤ x := (div_le_iff_of_neg hξ_neg).mpr (by linarith [not_lt.mp hwx])
      have hx_pos : 0 < x := lt_of_lt_of_le (div_pos_of_neg_of_neg (by norm_num) hξ_neg) hx_ge
      have hgev1 : cdf (generalizedExtremeValueMeasure 0 1 ξ) x = 1 := by
        rw [cdf_generalizedExtremeValueMeasure_eq zero_lt_one hξ_ne,
          ite_eq_right (by simpa using hwx), ite_eq_right (not_lt.mpr hξ_neg.le)]
      have hcdf_pos : 0 < cdf (generalizedExtremeValueMeasure 0 1 ξ) x := by rw [hgev1]; norm_num
      rw [tendsto_cdf_pow_iff_tendsto_mul_one_sub_cdf a b hcdf_pos, hgev1, log_one,
        neg_zero]; simp_rw [← survivalFun_def]
      have hm := tendsto_mul_survivalFun_comp hx_pos.le hpt hb_end hb_surv
      rwa [cdf_generalizedParetoMeasure_eq_one_of_neg_div_le zero_lt_one hξ_neg
        (by simpa using hx_ge), sub_self, mul_zero] at hm
    · have hgev0 : cdf (generalizedExtremeValueMeasure 0 1 ξ) x = 0 := by
        rw [cdf_generalizedExtremeValueMeasure_eq zero_lt_one hξ_ne,
          ite_eq_right (by simpa using hwx), ite_eq_left hξ_pos]
      rw [tendsto_cdf_pow_zero_iff_tendsto_mul_one_sub_cdf_atTop a b hgev0]
      refine tendsto_atTop.mpr fun M ↦ ?_
      let τ' : ℝ := max M 2 + 1
      have hτ'_gt1 : 1 < τ' := by dsimp [τ']; linarith [le_max_right M 2]
      have hx_lt' : x < gevInvTail ξ τ' := by
        by_contra! hge
        linarith [one_add_mul_gevInvTail (ξ := ξ) (zero_lt_one.trans hτ'_gt1), not_lt.mp hwx,
          mul_le_mul_of_nonneg_left hge hξ_pos.le]
      obtain ⟨_, hu'_surv⟩ := tendsto_quantile_one_sub_div_endpointFilter hpt
        (zero_lt_one.trans hτ'_gt1)
      filter_upwards [(h_quant_shift τ' hτ'_gt1).eventually (Ioi_mem_nhds hx_lt'),
        hu'_surv.eventually (Ioi_mem_nhds (by dsimp [τ']; linarith [le_max_left M 2] : M < τ'))]
        with n hsh hsurv
      rw [← survivalFun_def]
      exact hsurv.le.trans (mul_le_mul_of_nonneg_left (antitone_survivalFun μ
        (by linarith [(lt_div_iff₀ (hσ (b n))).mp hsh])) (Nat.cast_nonneg _))

/-- **Balkema–de Haan–Pickands peaks-over-threshold theorem** (`List.TFAE` form): for any Borel
probability measure `μ` on `ℝ` and shape `ξ : ℝ`, the following four statements are equivalent:
1. `InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ)`;
2. pointwise convergence of `cdf (thresholdExcessMeasure μ u) (σ u * y)` to
   `cdf (generalizedParetoMeasure 1 ξ) y` for all `y ≥ 0` along `u → rightEndpoint μ⁻`;
3. uniform `sSup` convergence of `|cdf (thresholdExcessMeasure μ u) (σ u * y) -
   cdf (generalizedParetoMeasure 1 ξ) y|` to `0` on `ℝ` along `u → rightEndpoint μ⁻`;
4. weak convergence in `ProbabilityMeasure ℝ` of
   `scaledThresholdExcessProbabilityMeasure μ (σ u) ξ u` (equal to
   `(thresholdExcessMeasure μ u).map (· / σ u)` whenever `cdf μ u < 1`) to
   `generalizedParetoMeasure 1 ξ` along `u → rightEndpoint μ⁻` with `0 < σ u` for all `u : ℝ`. -/
theorem tfae_inMaxDomainOfAttraction_thresholdExcess (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ξ : ℝ) : List.TFAE [
      InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ),
      ∃ σ : ℝ → ℝ, (∀ᶠ u in rightEndpointLeftFilter μ, 0 < σ u) ∧
        ∀ y ≥ 0, Tendsto (fun u ↦ cdf (thresholdExcessMeasure μ u) (σ u * y))
          (rightEndpointLeftFilter μ) (𝓝 (cdf (generalizedParetoMeasure 1 ξ) y)),
      ∃ σ : ℝ → ℝ, (∀ᶠ u in rightEndpointLeftFilter μ, 0 < σ u) ∧
        Tendsto (fun u ↦ sSup (range fun y : ℝ ↦
          |cdf (thresholdExcessMeasure μ u) (σ u * y) - cdf (generalizedParetoMeasure 1 ξ) y|))
          (rightEndpointLeftFilter μ) (𝓝 0),
      ∃ σ : ℝ → ℝ, (∀ u : ℝ, 0 < σ u) ∧
        Tendsto (β := ProbabilityMeasure ℝ)
          (fun u ↦ scaledThresholdExcessProbabilityMeasure μ (σ u) ξ u)
          (rightEndpointLeftFilter μ)
          (𝓝 ⟨generalizedParetoMeasure 1 ξ,
            isProbabilityMeasure_generalizedParetoMeasure zero_lt_one ξ⟩) ] := by
  let gpP : ProbabilityMeasure ℝ :=
    ⟨generalizedParetoMeasure 1 ξ, isProbabilityMeasure_generalizedParetoMeasure zero_lt_one ξ⟩
  let _ : NullSingletonClass (gpP : Measure ℝ) := nullSingletonClass_generalizedParetoMeasure 1 ξ
  tfae_have 1 → 2
  | hdoa => by
    obtain ⟨σ, hσ_pos, hsurv⟩ := forward_pot_survival hdoa
    refine ⟨σ, Eventually.of_forall hσ_pos, fun y hy ↦ ?_⟩
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub (hsurv y hy); rw [sub_sub_cancel] at h1
    refine h1.congr' ((eventually_cdf_lt_one_rightEndpointLeftFilter μ).mono fun u hu ↦ ?_)
    have hsf := survivalFun_thresholdExcessMeasure hu (mul_nonneg (hσ_pos u).le hy)
    rw [survivalFun_def] at hsf; linarith
  tfae_have 2 → 4
  | ⟨σ, hσ, hpt⟩ => by
    let σ' : ℝ → ℝ := fun u ↦ if 0 < σ u then σ u else 1
    have hσ'_pos (u : ℝ) : 0 < σ' u := by dsimp [σ']; split_ifs <;> linarith
    refine ⟨σ', hσ'_pos, ProbabilityMeasure.tendsto_iff_tendsto_cdf.mpr fun y ↦ ?_⟩
    rcases lt_or_ge y 0 with hy | hy
    · rw [show cdf (gpP : Measure ℝ) y = 0 from
        cdf_generalizedParetoMeasure_of_nonpos zero_lt_one ξ hy.le]
      refine tendsto_const_nhds.congr'
        ((eventually_cdf_lt_one_rightEndpointLeftFilter μ).mono fun u hu ↦ ?_)
      dsimp only; rw [coe_scaledThresholdExcessProbabilityMeasure_of_cdf_lt_one hu]
      let _ := isProbabilityMeasure_thresholdExcessMeasure (μ := μ) hu
      rw [show (fun z : ℝ ↦ z / σ' u) = fun z ↦ (z - 0) / σ' u by ext z; simp,
        cdf_map_sub_div_of_pos _ (hσ'_pos u), zero_add, cdf_thresholdExcessMeasure hu,
        ite_eq_left (mul_neg_of_pos_of_neg (hσ'_pos u) hy)]
    · refine (hpt y hy).congr' ?_
      have hσ'_ev : σ' =ᶠ[rightEndpointLeftFilter μ] σ := hσ.mono fun u hu ↦ ite_eq_left hu
      filter_upwards [eventually_cdf_lt_one_rightEndpointLeftFilter μ, hσ'_ev] with u hu hσu
      rw [coe_scaledThresholdExcessProbabilityMeasure_of_cdf_lt_one hu]
      let _ := isProbabilityMeasure_thresholdExcessMeasure (μ := μ) hu
      rw [show (fun z : ℝ ↦ z / σ' u) = fun z ↦ (z - 0) / σ' u by ext z; simp,
        cdf_map_sub_div_of_pos _ (hσ'_pos u), zero_add, hσu]
  tfae_have 4 → 3
  | ⟨σ, hσ, hweak⟩ => by
    refine ⟨σ, Eventually.of_forall hσ, ?_⟩
    refine ((ProbabilityMeasure.tendsto_iff_tendsto_sSup_abs_cdf_sub
      (l := rightEndpointLeftFilter μ) (μ := gpP)).mp hweak).congr' ?_
    filter_upwards [eventually_cdf_lt_one_rightEndpointLeftFilter μ] with u hu
    rw [coe_scaledThresholdExcessProbabilityMeasure_of_cdf_lt_one hu]
    let _ := isProbabilityMeasure_thresholdExcessMeasure (μ := μ) hu
    congr 1; ext v; constructor <;> rintro ⟨y, rfl⟩ <;> refine ⟨y, ?_⟩ <;>
      (dsimp only
       rw [show (fun z : ℝ ↦ z / σ u) = fun z ↦ (z - 0) / σ u by ext z; simp,
         cdf_map_sub_div_of_pos _ (hσ u), zero_add]
       rfl)
  tfae_have 3 → 1
  | ⟨σ, hσ, hsup⟩ => by
    let σ' : ℝ → ℝ := fun u ↦ if 0 < σ u then σ u else 1
    have hσ'_pos (u : ℝ) : 0 < σ' u := by dsimp [σ']; split_ifs <;> linarith
    have hsup' : Tendsto (fun u ↦ sSup (range fun y : ℝ ↦
        |(if y < 0 then 0 else 1 - survivalFun μ (u + σ' u * y) / survivalFun μ u) -
          cdf (generalizedParetoMeasure 1 ξ) y|)) (rightEndpointLeftFilter μ) (𝓝 0) := by
      refine hsup.congr' ?_
      have hσ'_ev : σ' =ᶠ[rightEndpointLeftFilter μ] σ := hσ.mono fun u hu ↦ ite_eq_left hu
      filter_upwards [eventually_cdf_lt_one_rightEndpointLeftFilter μ, hσ'_ev] with u hu hσu
      congr 1; ext v; constructor <;> rintro ⟨y, rfl⟩ <;> refine ⟨y, ?_⟩ <;>
      · dsimp only; rw [hσu, cdf_thresholdExcessMeasure hu]
        by_cases hy : y < 0
        · rw [ite_eq_left (mul_neg_of_pos_of_neg (hσu ▸ hσ'_pos u) hy), ite_eq_left hy]
        · rw [ite_eq_right (not_lt.mpr (mul_nonneg (hσu ▸ hσ'_pos u).le (not_lt.mp hy))),
            ite_eq_right hy]; congr 2; rw [survivalFun_def, survivalFun_def]
          field_simp [(sub_pos.mpr hu).ne']; ring
    have hpt' (y : ℝ) (hy : 0 ≤ y) :
        Tendsto (fun u ↦ survivalFun μ (u + σ' u * y) / survivalFun μ u)
          (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y)) := by
      have h1 : Tendsto (fun u ↦ 1 - survivalFun μ (u + σ' u * y) / survivalFun μ u)
          (rightEndpointLeftFilter μ) (𝓝 (cdf (generalizedParetoMeasure 1 ξ) y)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ?_) hsup')
        rw [Real.norm_eq_abs, show |1 - survivalFun μ (u + σ' u * y) / survivalFun μ u -
            cdf (generalizedParetoMeasure 1 ξ) y| =
          |(if y < 0 then 0 else 1 - survivalFun μ (u + σ' u * y) / survivalFun μ u) -
            cdf (generalizedParetoMeasure 1 ξ) y| by rw [ite_eq_right hy.not_gt]]
        exact le_csSup (bddAbove_range_pot_survival_diff μ hσ'_pos ξ u) ⟨y, rfl⟩
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    exact reverse_pot_survival hσ'_pos hpt' hsup'
  tfae_finish

/-- Pairwise equivalence between `InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ)`
and pointwise convergence of rescaled threshold excess CDFs to `generalizedParetoMeasure 1 ξ`. -/
theorem inMaxDomainOfAttraction_iff_tendsto_cdf_thresholdExcessMeasure
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (ξ : ℝ) :
    InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ) ↔
      ∃ σ : ℝ → ℝ, (∀ᶠ u in rightEndpointLeftFilter μ, 0 < σ u) ∧
        ∀ y ≥ 0, Tendsto (fun u ↦ cdf (thresholdExcessMeasure μ u) (σ u * y))
          (rightEndpointLeftFilter μ) (𝓝 (cdf (generalizedParetoMeasure 1 ξ) y)) :=
  (tfae_inMaxDomainOfAttraction_thresholdExcess μ ξ).out 1 2

/-- Pairwise equivalence between `InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ)`
and uniform `sSup` convergence of rescaled threshold excess CDFs to `generalizedParetoMeasure 1 ξ`.
-/
theorem inMaxDomainOfAttraction_iff_tendsto_sSup_cdf_thresholdExcessMeasure
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (ξ : ℝ) :
    InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ) ↔
      ∃ σ : ℝ → ℝ, (∀ᶠ u in rightEndpointLeftFilter μ, 0 < σ u) ∧
        Tendsto (fun u ↦ sSup (range fun y : ℝ ↦
          |cdf (thresholdExcessMeasure μ u) (σ u * y) - cdf (generalizedParetoMeasure 1 ξ) y|))
          (rightEndpointLeftFilter μ) (𝓝 0) :=
  (tfae_inMaxDomainOfAttraction_thresholdExcess μ ξ).out 1 3

/-- Pairwise equivalence between `InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ)`
and weak convergence in `ProbabilityMeasure ℝ` of `scaledThresholdExcessProbabilityMeasure` to
`generalizedParetoMeasure 1 ξ`. -/
theorem inMaxDomainOfAttraction_iff_tendsto_scaledThresholdExcess
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (ξ : ℝ) :
    InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ) ↔
      ∃ σ : ℝ → ℝ, (∀ u : ℝ, 0 < σ u) ∧
        Tendsto (β := ProbabilityMeasure ℝ)
          (fun u ↦ scaledThresholdExcessProbabilityMeasure μ (σ u) ξ u)
          (rightEndpointLeftFilter μ)
          (𝓝 ⟨generalizedParetoMeasure 1 ξ,
            isProbabilityMeasure_generalizedParetoMeasure zero_lt_one ξ⟩) :=
  (tfae_inMaxDomainOfAttraction_thresholdExcess μ ξ).out 1 4

/-- Every positive-scale generalized Pareto law `generalizedParetoMeasure s ξ` (`0 < s`) lies in
`InMaxDomainOfAttraction (generalizedParetoMeasure s ξ) (generalizedExtremeValueMeasure 0 1 ξ)`. -/
theorem inMaxDomainOfAttraction_generalizedParetoMeasure {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    InMaxDomainOfAttraction (generalizedParetoMeasure s ξ)
      (generalizedExtremeValueMeasure 0 1 ξ) := by
  let μ := generalizedParetoMeasure s ξ
  let _ := isProbabilityMeasure_generalizedParetoMeasure hs ξ
  let _ := isProbabilityMeasure_generalizedParetoMeasure zero_lt_one ξ
  have h0_lt : ((0 : ℝ) : EReal) < rightEndpoint μ := (coe_lt_rightEndpoint_iff μ).mpr
    (by rw [cdf_generalizedParetoMeasure_of_nonpos hs ξ le_rfl]; exact zero_lt_one)
  have hev_pos : ∀ᶠ u : ℝ in rightEndpointLeftFilter μ, 0 ≤ u ∧ 0 < s + ξ * u := by
    filter_upwards [eventually_gt_rightEndpointLeftFilter h0_lt,
      eventually_cdf_lt_one_rightEndpointLeftFilter μ] with u hu0 hu1
    exact ⟨hu0.le, (cdf_generalizedParetoMeasure_lt_one_iff hs hu0.le).mp hu1⟩
  refine (inMaxDomainOfAttraction_iff_tendsto_cdf_thresholdExcessMeasure μ ξ).mpr
    ⟨fun u ↦ s + ξ * u, hev_pos.mono fun _ h ↦ h.2, fun y _ ↦ tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hev_pos] with u ⟨hu0, hsu⟩
  have hmap := map_mul_generalizedParetoMeasure hsu 1 ξ
  rw [mul_one] at hmap; rw [thresholdExcessMeasure_generalizedParetoMeasure hs hu0 hsu, ← hmap,
    show (fun x : ℝ ↦ (s + ξ * u) * x) = fun x : ℝ ↦ 0 + (s + ξ * u) * x by ext; ring,
    cdf_map_affine_of_pos hsu, sub_zero, mul_div_cancel_left₀ y hsu.ne']

/-- Active non-vacuity witness for the Balkema–de Haan–Pickands theorem across every real shape
`ξ : ℝ`: `generalizedParetoMeasure 1 ξ` satisfies both maximum-domain attraction and weak
threshold-excess convergence. -/
theorem exists_inMaxDomainOfAttraction_thresholdExcess_witness (ξ : ℝ) :
    ∃ μ : Measure ℝ, ∃ _ : IsProbabilityMeasure μ,
      InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ) ∧
      ∃ σ : ℝ → ℝ, (∀ u : ℝ, 0 < σ u) ∧
        Tendsto (β := ProbabilityMeasure ℝ)
          (fun u ↦ scaledThresholdExcessProbabilityMeasure μ (σ u) ξ u)
          (rightEndpointLeftFilter μ)
          (𝓝 ⟨generalizedParetoMeasure 1 ξ,
            isProbabilityMeasure_generalizedParetoMeasure zero_lt_one ξ⟩) := by
  let _ := isProbabilityMeasure_generalizedParetoMeasure zero_lt_one ξ
  have hdoa := inMaxDomainOfAttraction_generalizedParetoMeasure zero_lt_one ξ
  exact ⟨generalizedParetoMeasure 1 ξ, inferInstance, hdoa,
    (inMaxDomainOfAttraction_iff_tendsto_scaledThresholdExcess _ ξ).mp hdoa⟩

/-- Non-tautology witness: for distinct shapes `ξ₁ ≠ ξ₂`, `generalizedParetoMeasure 1 ξ₁` does not
lie in `InMaxDomainOfAttraction _ (generalizedExtremeValueMeasure 0 1 ξ₂)`. -/
theorem exists_not_inMaxDomainOfAttraction_generalizedExtremeValueMeasure {ξ₁ ξ₂ : ℝ}
    (hne : ξ₁ ≠ ξ₂) : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsNonDegenerateLaw μ ∧
      ¬ InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ₂) := by
  let _ := isProbabilityMeasure_generalizedParetoMeasure zero_lt_one ξ₁
  have hnd : IsNonDegenerateLaw (generalizedParetoMeasure 1 ξ₁) := by
    obtain ⟨y₀, _, _, hpos, hlt1⟩ := exists_pos_interior_gpd_point ξ₁
    exact isNonDegenerateLaw_iff_exists_cdf_mem_Ioo.mpr ⟨y₀, by linarith, by linarith⟩
  refine ⟨generalizedParetoMeasure 1 ξ₁, inferInstance, hnd, fun h2 ↦ hne ?_⟩
  let _ := isNonDegenerateLaw_generalizedExtremeValueMeasure zero_lt_one 0 ξ₁
  let _ := isNonDegenerateLaw_generalizedExtremeValueMeasure zero_lt_one 0 ξ₂
  exact (samePosAffineType_generalizedExtremeValueMeasure_iff zero_lt_one zero_lt_one).mp
    (samePosAffineType_of_inMaxDomainOfAttraction
      (inMaxDomainOfAttraction_generalizedParetoMeasure zero_lt_one ξ₁) h2)

end ProbabilityTheory
