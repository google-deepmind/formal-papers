module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.FractionalSphereMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Polar Directional Moment Bounds and Euclidean Coordinate Hessian Moments

This module establishes the weighted polar directional integral identities on balls and
principal-value annuli, together with the coordinate-symmetry Beta-moment identities for
`p`-Laplace Hessian weights on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `PDE.integrableOn_ball_radial_mul_unit`, `PDE.integral_ball_radial_mul_unit`,
  `PDE.volume_real_ball_eq_toSphere_mul_rpow`,
  `PDE.tendsto_integral_annulus_of_integrableOn`.
* `PDE.integrableOn_ball_abs_inner_direction_rpow`,
  `PDE.setAverage_ball_abs_inner_direction_rpow`,
  `PDE.tendsto_setAverage_annulus_abs_inner_direction_rpow`,
  `PDE.integrableOn_ball_abs_inner_direction_rpow_div_norm`,
  `PDE.integral_ball_abs_inner_direction_rpow_div_norm`,
  `PDE.tendsto_integral_annulus_abs_inner_direction_rpow_div_norm`.
* `PDE.integrable_pLaplace_hessian_uniformSphereMeasure`,
  `PDE.integral_euclidean_rpow_mul_quad`.

## Formalization notes

None.

## References

* Félix del Teso, María Medina, Pablo Ochoa, *Higher-order asymptotic expansions and finite
  difference schemes for the fractional p-Laplacian*, arXiv:2303.02502 (2023) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Real Topology

namespace PDE

open TauCeti.PDE

/-! ### Polar directional moment identities -/

section PolarMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Polar integrability on `B_r` for `y \mapsto G(\|y\|^{-1} y) \|y\|^\beta` when `\beta > -d`
and `G` is integrable on `uniformSphereMeasure E`. -/
theorem integrableOn_ball_radial_mul_unit (hd : 1 ≤ Module.finrank ℝ E)
    {G : E → ℝ} (hG_meas : Measurable G)
    (hG_int : Integrable (fun u : Metric.sphere (0 : E) 1 ↦ G (u : E)) (uniformSphereMeasure E))
    {β r : ℝ} (hr : 0 < r) (hβ : -((Module.finrank ℝ E : ℝ)) < β) :
    IntegrableOn (fun y : E ↦ G (‖y‖⁻¹ • y) * ‖y‖ ^ β) (Metric.ball (0 : E) r) volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set d : ℕ := Module.finrank ℝ E
  let F : E → ℝ := fun y ↦ G (‖y‖⁻¹ • y) * ‖y‖ ^ β
  have hF_meas : Measurable F :=
    (hG_meas.comp ((measurable_norm.inv).smul measurable_id)).mul (measurable_norm.pow_const β)
  have hG_toSphere : ∫⁻ u : Metric.sphere (0 : E) 1, ‖G (u : E)‖ₑ ∂(volume : Measure E).toSphere <
      ⊤ := by
    have hsmul : (volume : Measure E).toSphere =
        (volume : Measure E).toSphere Set.univ • uniformSphereMeasure E := by
      rw [uniformSphereMeasure_def, smul_smul,
        ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
          (measure_ne_top (volume : Measure E).toSphere Set.univ), one_smul]
    rw [hsmul, lintegral_smul_measure]
    exact ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr (measure_ne_top (volume : Measure E).toSphere Set.univ)) hG_int.2
  have hrad_int : IntegrableOn (fun t : ℝ ↦ t ^ ((d : ℝ) - 1 + β)) (Ioo (0 : ℝ) r) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr (by linarith)
  have hrad_lt : ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (d - 1)) * ‖t ^ β‖ₑ < ⊤ := by
    have heq : ∀ t ∈ Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (d - 1)) * ‖t ^ β‖ₑ =
        ENNReal.ofReal (t ^ ((d : ℝ) - 1 + β)) := by
      intro t ht
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
        ← ENNReal.ofReal_mul (pow_nonneg ht.1.le _), ← Real.rpow_natCast t (d - 1),
        Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add ht.1]
    rw [setLIntegral_congr_fun measurableSet_Ioo heq]
    calc ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ ((d : ℝ) - 1 + β))
        ≤ ∫⁻ t in Ioo (0 : ℝ) r, ‖t ^ ((d : ℝ) - 1 + β)‖ₑ :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      _ < ⊤ := hrad_int.2
  have hpolar : ∫⁻ y : E, ‖(Metric.ball (0 : E) r).indicator F y‖ₑ =
      (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (d - 1)) * ‖t ^ β‖ₑ) *
        ∫⁻ u : Metric.sphere (0 : E) 1, ‖G (u : E)‖ₑ ∂(volume : Measure E).toSphere := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      ((hF_meas.indicator isOpen_ball.measurableSet).eNorm)]
    have hinner (u : Metric.sphere (0 : E) 1) :
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (d - 1)) *
          ‖(Metric.ball (0 : E) r).indicator F (t • (u : E))‖ₑ) =
          (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (d - 1)) * ‖t ^ β‖ₑ) * ‖G (u : E)‖ₑ := by
      have heq_t : ∀ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (d - 1)) * ‖(Metric.ball (0 : E) r).indicator F (t • (u : E))‖ₑ =
            (Ioo (0 : ℝ) r).indicator
              (fun t ↦ (ENNReal.ofReal (t ^ (d - 1)) * ‖t ^ β‖ₑ) * ‖G (u : E)‖ₑ) t := by
        intro t (ht : 0 < t)
        have hnorm : ‖t • (u : E)‖ = t := by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg ht.le]
        have hdir : t⁻¹ • (t • (u : E)) = (u : E) := by
          rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
        by_cases htr : t < r
        · have hmem : t • (u : E) ∈ Metric.ball (0 : E) r := by simpa [hnorm] using htr
          rw [indicator_of_mem (mem_Ioo.mpr ⟨ht, htr⟩), indicator_of_mem hmem]
          simp only [F, hnorm, hdir, eNorm_mul]
          rw [mul_comm ‖G (u : E)‖ₑ ‖t ^ β‖ₑ, ← mul_assoc]
        · have hnot : t • (u : E) ∉ Metric.ball (0 : E) r := by
            rw [mem_ball, dist_zero_right, hnorm]
            exact htr
          rw [indicator_of_notMem hnot, indicator_of_notMem (by simp [htr]), eNorm_zero, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi heq_t,
        setLIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioi,
        max_eq_right (le_refl (0 : ℝ)), lintegral_mul_const _ (by fun_prop)]
    have hcongr : ∫⁻ u : Metric.sphere (0 : E) 1,
          (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (d - 1)) *
            ‖(Metric.ball (0 : E) r).indicator F (t • (u : E))‖ₑ) ∂(volume : Measure E).toSphere =
        ∫⁻ u : Metric.sphere (0 : E) 1,
          (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (d - 1)) * ‖t ^ β‖ₑ) * ‖G (u : E)‖ₑ
          ∂(volume : Measure E).toSphere := lintegral_congr hinner
    rw [hcongr]
    exact lintegral_const_mul _ (hG_meas.comp measurable_subtypeVal).eNorm
  rw [← integrable_indicator_iff isOpen_ball.measurableSet]
  exact ⟨(hF_meas.indicator isOpen_ball.measurableSet).aestronglyMeasurable,
    by rw [HasFiniteIntegral, hpolar]; exact ENNReal.mul_lt_top hrad_lt hG_toSphere⟩

/-- Exact polar integration formula on `B_r` for `y \mapsto G(\|y\|^{-1} y) \|y\|^\beta`. -/
theorem integral_ball_radial_mul_unit (hd : 1 ≤ Module.finrank ℝ E)
    {G : E → ℝ} (hG_meas : Measurable G)
    (hG_int : Integrable (fun u : Metric.sphere (0 : E) 1 ↦ G (u : E)) (uniformSphereMeasure E))
    {β r : ℝ} (hr : 0 < r) (hβ : -((Module.finrank ℝ E : ℝ)) < β) :
    ∫ y in Metric.ball (0 : E) r, G (‖y‖⁻¹ • y) * ‖y‖ ^ β =
      (volume : Measure E).toSphere.real Set.univ *
        (r ^ ((Module.finrank ℝ E : ℝ) + β) / ((Module.finrank ℝ E : ℝ) + β)) *
        ∫ u : Metric.sphere (0 : E) 1, G (u : E) ∂uniformSphereMeasure E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set d : ℕ := Module.finrank ℝ E
  have hint := integrableOn_ball_radial_mul_unit hd hG_meas hG_int hr hβ
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint]
  have htoSphere : ∫ u : Metric.sphere (0 : E) 1, G (u : E) ∂(volume : Measure E).toSphere =
      (volume : Measure E).toSphere.real Set.univ *
        ∫ u : Metric.sphere (0 : E) 1, G (u : E) ∂uniformSphereMeasure E := by
    have hsmul : (volume : Measure E).toSphere =
        (volume : Measure E).toSphere Set.univ • uniformSphereMeasure E := by
      rw [uniformSphereMeasure_def, smul_smul,
        ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
          (measure_ne_top (volume : Measure E).toSphere Set.univ), one_smul]
    conv_lhs => rw [hsmul, integral_smul_measure]
    rw [smul_eq_mul, measureReal_def]
  have hinner : ∀ t ∈ Ioo (0 : ℝ) r,
      t ^ (d - 1) • ∫ u : Metric.sphere (0 : E) 1,
        G (‖t • (u : E)‖⁻¹ • (t • (u : E))) * ‖t • (u : E)‖ ^ β ∂(volume : Measure E).toSphere =
      t ^ ((d : ℝ) - 1 + β) * ((volume : Measure E).toSphere.real Set.univ *
        ∫ u : Metric.sphere (0 : E) 1, G (u : E) ∂uniformSphereMeasure E) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hnorm (u : Metric.sphere (0 : E) 1) : ‖t • (u : E)‖ = t := by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg ht0.le]
    have hdir (u : Metric.sphere (0 : E) 1) :
        ‖t • (u : E)‖⁻¹ • (t • (u : E)) = (u : E) := by
      rw [hnorm u, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    simp_rw [hdir, hnorm, integral_mul_const, htoSphere, smul_eq_mul]
    rw [← mul_assoc, mul_right_comm _ _ (t ^ β), ← Real.rpow_natCast t (d - 1),
      Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add ht0]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_mul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  have hexp : (d : ℝ) - 1 + β + 1 = (d : ℝ) + β := by ring
  rw [hexp]
  ring

/-- Volume of `Metric.ball (0 : E) r` in terms of `toSphere.real Set.univ`. -/
theorem volume_real_ball_eq_toSphere_mul_rpow (hd : 1 ≤ Module.finrank ℝ E)
    {r : ℝ} (hr : 0 < r) :
    (volume : Measure E).real (Metric.ball (0 : E) r) =
      (r ^ (Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).toSphere.real Set.univ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (μ := (volume : Measure E)) (R := r)
  have hne : Module.finrank ℝ E - 1 + 1 ≠ 0 := by omega
  have hcast : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = Module.finrank ℝ E := by
    rw [Nat.cast_sub hd, Nat.cast_one]; ring
  have hrad : ∫ t in Ioo (0 : ℝ) r, t ^ (Module.finrank ℝ E - 1) =
      r ^ (Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_pow, zero_pow hne, sub_zero, Nat.sub_add_cancel hd, hcast, Real.rpow_natCast]
  rw [hrad] at h
  exact h.symm

/-- Convergence of annulus integrals `\int_{B_r \setminus B_\varepsilon} f` as
`\varepsilon \to 0^+` for any `f` integrable on `B_r`. -/
theorem tendsto_integral_annulus_of_integrableOn {f : E → ℝ} {r : ℝ}
    (hint : IntegrableOn f (Metric.ball (0 : E) r)) [Nontrivial E] :
    Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε, f y)
      (𝓝[>] 0) (𝓝 (∫ y in Metric.ball (0 : E) r, f y)) := by
  have hmeas : ∀ ε : ℝ, AEStronglyMeasurable
      ((Metric.ball (0 : E) r \ Metric.ball (0 : E) ε).indicator f) volume := fun ε ↦
    ((hint.mono_set Set.sdiff_subset).integrable_indicator
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)).aestronglyMeasurable
  have hbd : ∀ ε : ℝ, ∀ᵐ y ∂volume,
      ‖(Metric.ball (0 : E) r \ Metric.ball (0 : E) ε).indicator f y‖ ≤
        ‖(Metric.ball (0 : E) r).indicator f y‖ := fun ε ↦ ae_of_all _ fun y ↦ by
    by_cases hyr : y ∈ Metric.ball (0 : E) r
    · rw [indicator_of_mem hyr]
      by_cases hye : y ∈ Metric.ball (0 : E) ε <;> simp [hyr, hye]
    · simp [hyr]
  have hlim : ∀ᵐ y ∂volume, Tendsto
      (fun ε : ℝ ↦ (Metric.ball (0 : E) r \ Metric.ball (0 : E) ε).indicator f y)
      (𝓝[>] 0) (𝓝 ((Metric.ball (0 : E) r).indicator f y)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
    by_cases hyr : y ∈ Metric.ball (0 : E) r
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hy)] with ε hε
      have hmem : y ∈ Metric.ball (0 : E) r \ Metric.ball (0 : E) ε :=
        ⟨hyr, by simpa using hε.2.le⟩
      rw [indicator_of_mem hmem, indicator_of_mem hyr]
    · simp [hyr]
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ ‖(Metric.ball (0 : E) r).indicator f y‖) (Eventually.of_forall hmeas)
    (Eventually.of_forall hbd)
    (hint.integrable_indicator isOpen_ball.measurableSet).norm hlim
  rw [← integral_indicator isOpen_ball.measurableSet]
  refine ht.congr fun ε ↦ ?_
  exact integral_indicator (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)

/-- Integrability of `y \mapsto |\langle v, \|y\|^{-1} y \rangle|^\alpha` on `B_r`. -/
theorem integrableOn_ball_abs_inner_direction_rpow (hd : 1 ≤ Module.finrank ℝ E)
    {v : E} {α r : ℝ} (hα : -1 < α) (hv : α ≤ 0 → v ≠ 0) (hr : 0 < r) :
    IntegrableOn (fun y : E ↦ |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α) (Metric.ball (0 : E) r) volume := by
  have hβ : -(Module.finrank ℝ E : ℝ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr hd)
  have h := integrableOn_ball_radial_mul_unit hd (G := fun w ↦ |⟪v, w⟫_ℝ| ^ α)
    ((continuous_const.inner continuous_id).abs.measurable.pow_const α)
    (integrable_abs_inner_rpow_uniformSphereMeasure hd hα hv) hr hβ
  refine h.congr_fun (fun y _ ↦ ?_) isOpen_ball.measurableSet
  simp [Real.rpow_zero]

/-- Exact ball average
`\fint_{B_r} |\langle v, \|y\|^{-1} y \rangle|^\alpha \, dy = \mu_\alpha \|v\|^\alpha`. -/
theorem setAverage_ball_abs_inner_direction_rpow (hd : 1 ≤ Module.finrank ℝ E)
    {v : E} {α r : ℝ} (hα : -1 < α) (hv : α ≤ 0 → v ≠ 0) (hr : 0 < r) :
    ⨍ y in Metric.ball (0 : E) r, |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α =
      unitSphereProjMoment E α * ‖v‖ ^ α := by
  have hβ : -(Module.finrank ℝ E : ℝ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr hd)
  have hint : ∫ y in Metric.ball (0 : E) r, |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α =
      (volume : Measure E).toSphere.real Set.univ *
        (r ^ (Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (unitSphereProjMoment E α * ‖v‖ ^ α) := by
    have h := integral_ball_radial_mul_unit hd (G := fun w ↦ |⟪v, w⟫_ℝ| ^ α)
      ((continuous_const.inner continuous_id).abs.measurable.pow_const α)
      (integrable_abs_inner_rpow_uniformSphereMeasure hd hα hv) hr hβ
    rw [integral_abs_inner_rpow_uniformSphereMeasure hd hα hv] at h
    simpa [Real.rpow_zero] using h
  rw [setAverage_eq, hint, volume_real_ball_eq_toSphere_mul_rpow hd hr, smul_eq_mul]
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd
  have hsig : (volume : Measure E).toSphere.real Set.univ ≠ 0 := (toSphere_real_univ_pos hd).ne'
  have hr_ne : r ^ (Module.finrank ℝ E : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  field_simp [hd_pos.ne', hsig, hr_ne]

/-- Principal-value annulus average
`\lim_{\varepsilon \to 0^+} \frac{1}{|B_r|} \int_{B_r \setminus B_\varepsilon}`
for `|\langle v, \|y\|^{-1} y \rangle|^\alpha`. -/
theorem tendsto_setAverage_annulus_abs_inner_direction_rpow (hd : 1 ≤ Module.finrank ℝ E)
    {v : E} {α r : ℝ} (hα : -1 < α) (hv : α ≤ 0 → v ≠ 0) (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
        ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε, |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α)
      (𝓝[>] 0) (𝓝 (unitSphereProjMoment E α * ‖v‖ ^ α)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have ht := (tendsto_integral_annulus_of_integrableOn
    (integrableOn_ball_abs_inner_direction_rpow hd hα hv hr)).const_mul
    ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹
  rwa [← smul_eq_mul, ← setAverage_eq,
    setAverage_ball_abs_inner_direction_rpow hd hα hv hr] at ht

/-- Integrability of `y \mapsto |\langle v, \|y\|^{-1} y \rangle|^\alpha / \|y\|^{d - (1-s)p}`
on `B_r`. -/
theorem integrableOn_ball_abs_inner_direction_rpow_div_norm (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp : 0 < p) {v : E} {α r : ℝ} (hα : -1 < α)
    (hv : α ≤ 0 → v ≠ 0) (hr : 0 < r) :
    IntegrableOn (fun y : E ↦
        |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
      (Metric.ball (0 : E) r) volume := by
  have hβ : -((Module.finrank ℝ E : ℝ)) < -((Module.finrank ℝ E : ℝ) - (1 - s) * p) := by
    have : 0 < (1 - s) * p := mul_pos (sub_pos.mpr hs₁) hp
    linarith
  have h := integrableOn_ball_radial_mul_unit hd (G := fun w ↦ |⟪v, w⟫_ℝ| ^ α)
    ((continuous_const.inner continuous_id).abs.measurable.pow_const α)
    (integrable_abs_inner_rpow_uniformSphereMeasure hd hα hv) hr hβ
  refine h.congr_fun (fun y _ ↦ ?_) isOpen_ball.measurableSet
  dsimp only
  rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg y)]

/-- Exact fractional weighted polar directional integral on `B_r`. -/
theorem integral_ball_abs_inner_direction_rpow_div_norm (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp : 0 < p) {v : E} {α r : ℝ} (hα : -1 < α)
    (hv : α ≤ 0 → v ≠ 0) (hr : 0 < r) :
    ∫ y in Metric.ball (0 : E) r,
        |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p) =
      (((volume : Measure E).toSphere.real Set.univ * unitSphereProjMoment E α) /
          ((1 - s) * p)) *
        ‖v‖ ^ α * r ^ ((1 - s) * p) := by
  set β : ℝ := -((Module.finrank ℝ E : ℝ) - (1 - s) * p)
  have hβ : -((Module.finrank ℝ E : ℝ)) < β := by
    have : 0 < (1 - s) * p := mul_pos (sub_pos.mpr hs₁) hp
    dsimp [β]; linarith
  have h := integral_ball_radial_mul_unit hd (G := fun w ↦ |⟪v, w⟫_ℝ| ^ α)
    ((continuous_const.inner continuous_id).abs.measurable.pow_const α)
    (integrable_abs_inner_rpow_uniformSphereMeasure hd hα hv) hr hβ
  rw [integral_abs_inner_rpow_uniformSphereMeasure hd hα hv] at h
  have heq : ∫ y in Metric.ball (0 : E) r,
      |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p) =
      ∫ y in Metric.ball (0 : E) r, |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α * ‖y‖ ^ β :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun y _ ↦ by
      rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg y)]
  rw [heq, h]
  have hexp : (Module.finrank ℝ E : ℝ) + β = (1 - s) * p := by simp [β]
  rw [hexp]
  ring

/-- Principal-value annulus limit for the fractional weighted directional moment on `B_r`. -/
theorem tendsto_integral_annulus_abs_inner_direction_rpow_div_norm (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp : 0 < p) {v : E} {α r : ℝ} (hα : -1 < α)
    (hv : α ≤ 0 → v ≠ 0) (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
        |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
      (𝓝[>] 0)
      (𝓝 ((((volume : Measure E).toSphere.real Set.univ * unitSphereProjMoment E α) /
          ((1 - s) * p)) *
        ‖v‖ ^ α * r ^ ((1 - s) * p))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have ht := tendsto_integral_annulus_of_integrableOn
    (integrableOn_ball_abs_inner_direction_rpow_div_norm hd hs₁ hp hα hv hr)
  rwa [integral_ball_abs_inner_direction_rpow_div_norm hd hs₁ hp hα hv hr] at ht

end PolarMoments

/-! ### Euclidean coordinate symmetries for `p`-Laplace Hessian moments -/

section EuclideanHessianMoments

private def coordNegEquiv {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun j ↦ if j = i then -x j else x j)
  invFun x := WithLp.toLp 2 (fun j ↦ if j = i then -x j else x j)
  map_add' x y := by ext j; by_cases hj : j = i <;> simp [hj]; ring
  map_smul' c x := by ext j; by_cases hj : j = i <;> simp [hj]
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i <;> simp [hj]

private lemma integrable_coord_sq_mul_uniformSphereMeasure {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : 1 < p) (i j : Fin d) :
    Integrable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) *
          (w : EuclideanSpace ℝ (Fin d)) i * (w : EuclideanSpace ℝ (Fin d)) j)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have hd1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; omega
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hint0 : Integrable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      |⟪e₀, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ (p - 2))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    integrable_abs_inner_rpow_uniformSphereMeasure hd1 (by linarith) fun _ h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, by omega⟩) h
      simp [e₀] at this
  have hmeas : Measurable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) *
        (w : EuclideanSpace ℝ (Fin d)) i * (w : EuclideanSpace ℝ (Fin d)) j) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨0, by omega⟩).comp
        continuous_subtypeVal).abs.measurable.pow_const _).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        continuous_subtypeVal).measurable |>.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp
        continuous_subtypeVal).measurable
  refine hint0.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  have hwi : |(w : EuclideanSpace ℝ (Fin d)) i| ≤ 1 := by
    simpa [norm_eq_of_mem_sphere w] using
      PiLp.norm_apply_le (w : EuclideanSpace ℝ (Fin d)) i
  have hwj : |(w : EuclideanSpace ℝ (Fin d)) j| ≤ 1 := by
    simpa [norm_eq_of_mem_sphere w] using
      PiLp.norm_apply_le (w : EuclideanSpace ℝ (Fin d)) j
  have he₀w : ⟪e₀, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      (w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩ := by
    simp [e₀, EuclideanSpace.inner_single_left]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    he₀w]
  calc |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) *
        |(w : EuclideanSpace ℝ (Fin d)) i| * |(w : EuclideanSpace ℝ (Fin d)) j|
      ≤ |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) * 1 * 1 := by gcongr
    _ = |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) := by ring

private lemma integral_coord_mul_eq_zero_of_ne {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 < p)
    {i j : Fin d} (hij : i ≠ j) :
    ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) *
          (w : EuclideanSpace ℝ (Fin d)) i * (w : EuclideanSpace ℝ (Fin d)) j
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
  let R := coordNegEquiv i
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map R fun x hx ↦ by simpa using hx
  have hg : Measurable g := R.continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map g =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
    R.map_uniformSphereMeasure
  have hint := integrable_coord_sq_mul_uniformSphereMeasure hd hp i j
  have heq : ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) *
          (w : EuclideanSpace ℝ (Fin d)) i * (w : EuclideanSpace ℝ (Fin d)) j
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      -∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) *
          (w : EuclideanSpace ℝ (Fin d)) i * (w : EuclideanSpace ℝ (Fin d)) j
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    rw [← integral_neg]
    conv_lhs => rw [← hmap]
    rw [integral_map hg.aemeasurable (by rw [hmap]; exact hint.aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have h0 : |(R (w : EuclideanSpace ℝ (Fin d))) ⟨0, by omega⟩| =
        |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| := by
      change |(if (⟨0, by omega⟩ : Fin d) = i then -(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩
        else (w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩)| = _
      split_ifs <;> simp
    have hi : (R (w : EuclideanSpace ℝ (Fin d))) i = -(w : EuclideanSpace ℝ (Fin d)) i := by
      simp [R, coordNegEquiv]
    have hj : (R (w : EuclideanSpace ℝ (Fin d))) j = (w : EuclideanSpace ℝ (Fin d)) j := by
      simp [R, coordNegEquiv, hij.symm]
    change |(R (w : EuclideanSpace ℝ (Fin d))) ⟨0, by omega⟩| ^ (p - 2) *
        (R (w : EuclideanSpace ℝ (Fin d))) i * (R (w : EuclideanSpace ℝ (Fin d))) j = _
    rw [h0, hi, hj]
    ring
  linarith

private lemma integral_coord_zero_sq_mul_sq_of_ne_zero {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 < p)
    {i k : Fin d} (hi0 : i ≠ ⟨0, by omega⟩) (hk0 : k ≠ ⟨0, by omega⟩) :
    ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) *
          ((w : EuclideanSpace ℝ (Fin d)) i) ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) *
          ((w : EuclideanSpace ℝ (Fin d)) k) ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let S : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map S fun x hx ↦ by simpa using hx
  have hg : Measurable g := S.continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map g =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := S.map_uniformSphereMeasure
  have hint := integrable_coord_sq_mul_uniformSphereMeasure hd hp i i
  conv_lhs => rw [← hmap]
  rw [integral_map hg.aemeasurable (by
    rw [hmap]
    exact (hint.congr (ae_of_all _ fun w ↦ by simp [sq, mul_assoc])).aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hswap0 : Equiv.swap i k ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne hi0.symm hk0.symm
  have h0 : (S (w : EuclideanSpace ℝ (Fin d))) ⟨0, by omega⟩ =
      (w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩ := by
    simp [S, hswap0]
  have hi : (S (w : EuclideanSpace ℝ (Fin d))) i = (w : EuclideanSpace ℝ (Fin d)) k := by
    simp [S]
  change |(S (w : EuclideanSpace ℝ (Fin d))) ⟨0, by omega⟩| ^ (p - 2) *
      ((S (w : EuclideanSpace ℝ (Fin d))) i) ^ 2 = _
  rw [h0, hi]

private lemma integral_coord_zero_sq_mul_sq_val {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 < p)
    {i : Fin d} (hi0 : i ≠ ⟨0, by omega⟩) :
    (p - 1) * ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) *
          ((w : EuclideanSpace ℝ (Fin d)) i) ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₁ : i₁ ≠ i₀ := by simp [i₁, i₀, Fin.ext_iff]
  have hd_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hd2' : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by omega
  let J₀ := unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p
  let Joff := ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
        ((w : EuclideanSpace ℝ (Fin d)) i₁) ^ 2
    ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hJ0 : ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
          ((w : EuclideanSpace ℝ (Fin d)) i₀) ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = J₀ := by
    have he₀ : ‖(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have hpt : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
            ((w : EuclideanSpace ℝ (Fin d)) i₀) ^ 2) =
        fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          |⟪EuclideanSpace.single i₀ (1 : ℝ), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p := by
      ext w
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
      set t := (w : EuclideanSpace ℝ (Fin d)) i₀
      rcases eq_or_ne t 0 with ht | ht
      · simp [ht, Real.zero_rpow (by linarith : p ≠ 0)]
      · rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_add (abs_pos.mpr ht)]
        congr 1; push_cast; ring
    rw [hpt, ← unitSphereProjMoment_eq_integral he₀ p]
  have hsum_int :
      ∑ j : Fin d, ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
            ((w : EuclideanSpace ℝ (Fin d)) j) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
        unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) (p - 2) := by
    have he₀ : ‖(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    rw [← integral_finsetSum _ fun j _ ↦ by
      simpa [sq, mul_assoc] using integrable_coord_sq_mul_uniformSphereMeasure hd hp j j]
    have hpt : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ∑ j : Fin d, |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
            ((w : EuclideanSpace ℝ (Fin d)) j) ^ 2) =
        fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          |⟪EuclideanSpace.single i₀ (1 : ℝ), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ (p - 2) := by
      ext w
      rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq (w : EuclideanSpace ℝ (Fin d)),
        norm_eq_of_mem_sphere w, one_pow, mul_one]
      simp [EuclideanSpace.inner_single_left]
    rw [hpt, ← unitSphereProjMoment_eq_integral he₀ (p - 2)]
  have hsplit_sum :
      ∑ j : Fin d, ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
            ((w : EuclideanSpace ℝ (Fin d)) j) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = J₀ + ((d : ℝ) - 1) * Joff := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hJ0]
    have hoff : ∀ j ∈ Finset.univ.erase i₀,
        ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
              ((w : EuclideanSpace ℝ (Fin d)) j) ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = Joff := fun j hj ↦
      integral_coord_zero_sq_mul_sq_of_ne_zero hd hp (Finset.ne_of_mem_erase hj) hi₁
    rw [Finset.sum_congr rfl hoff, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hbeta : unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) (p - 2) =
      (((p + (d : ℝ) - 2) / (p - 1)) * J₀) := by
    dsimp only [J₀]
    rw [unitSphereProjMoment_eq_beta_div hd2' (by linarith),
      unitSphereProjMoment_eq_beta_div hd2' (by linarith : -1 < p), hd_fin]
    have ha : 0 < (p - 1) / 2 := by linarith
    have hb : 0 < ((d : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
      linarith
    have hstep := ProbabilityTheory.beta_add_one_left ha.ne' (add_pos ha hb).ne'
    have hexp1 : (1 + (p - 2)) / 2 = (p - 1) / 2 := by ring
    have hexp2 : (1 + p) / 2 = (p - 1) / 2 + 1 := by ring
    rw [hexp1, hexp2, hstep]
    have hβ_pos : beta ((p - 1) / 2) (((d : ℝ) - 1) / 2) ≠ 0 := (beta_pos ha hb).ne'
    have hβ_half : beta (1 / 2) (((d : ℝ) - 1) / 2) ≠ 0 := (beta_pos (by norm_num) hb).ne'
    have hd_ne : ((d : ℝ) - 1) / 2 + (p - 1) / 2 ≠ 0 := (add_pos hb ha).ne'
    have hp1 : p - 1 ≠ 0 := by linarith
    have hpd2 : -2 + p + (d : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
      linarith
    field_simp [hβ_pos, hβ_half, hd_ne, hp1, hpd2]
    rw [eq_div_iff (by have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith)]
    ring
  have hJoff : (p - 1) * Joff = J₀ := by
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
      linarith
    have hlin : ((d : ℝ) - 1) * Joff = (((p + (d : ℝ) - 2) / (p - 1)) - 1) * J₀ := by
      linarith [hsum_int, hsplit_sum, hbeta]
    have hp1 : p - 1 ≠ 0 := by linarith
    have hlin2 : ((d : ℝ) - 1) * ((p - 1) * Joff) = ((d : ℝ) - 1) * J₀ := by
      calc ((d : ℝ) - 1) * ((p - 1) * Joff) = (p - 1) * (((d : ℝ) - 1) * Joff) := by ring
        _ = (p - 1) * ((((p + (d : ℝ) - 2) / (p - 1)) - 1) * J₀) := by rw [hlin]
        _ = ((d : ℝ) - 1) * J₀ := by field_simp [hp1]; ring
    exact mul_left_cancel₀ hd1_ne hlin2
  rw [integral_coord_zero_sq_mul_sq_of_ne_zero hd hp hi0 hi₁, hJoff]

/-- Exact coordinate quadratic moment on the Euclidean unit sphere `S^{d-1}` for `2 \le d` and
`1 < p`. -/
theorem integral_euclidean_rpow_mul_quad {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 < p)
    (H' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (p - 1) * ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |(w : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩| ^ (p - 2) *
          ⟪H' (w : EuclideanSpace ℝ (Fin d)), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p *
        ((∑ i : Fin d, ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ) +
          (p - 2) * ⟪H' (EuclideanSpace.single ⟨0, by omega⟩ 1),
            EuclideanSpace.single ⟨0, by omega⟩ 1⟫_ℝ) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hbasis (w : EuclideanSpace ℝ (Fin d)) :
      w = ∑ i : Fin d, (w i) • EuclideanSpace.single i 1 := by
    have h := ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' w).symm
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using h
  have hsum_fn : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
          ⟪H' (w : EuclideanSpace ℝ (Fin d)), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ) =
      fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ∑ i : Fin d, ∑ j : Fin d,
        ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ *
          (|(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
            (w : EuclideanSpace ℝ (Fin d)) i * (w : EuclideanSpace ℝ (Fin d)) j) := by
    ext w
    have hinn : ⟪H' (w : EuclideanSpace ℝ (Fin d)), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        ∑ i : Fin d, ∑ j : Fin d,
          ((w : EuclideanSpace ℝ (Fin d)) i * (w : EuclideanSpace ℝ (Fin d)) j) *
            ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
      conv_lhs => rw [hbasis (w : EuclideanSpace ℝ (Fin d))]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hinn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint_ij (i j : Fin d) :
      Integrable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ *
          (|(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
            (w : EuclideanSpace ℝ (Fin d)) i * (w : EuclideanSpace ℝ (Fin d)) j))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_coord_sq_mul_uniformSphereMeasure hd hp i j).const_mul _
  have hint_i (i : Fin d) :
      Integrable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ∑ j : Fin d,
        ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ *
          (|(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
            (w : EuclideanSpace ℝ (Fin d)) i * (w : EuclideanSpace ℝ (Fin d)) j))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    integrable_finsetSum _ fun j _ ↦ hint_ij i j
  rw [hsum_fn, integral_finsetSum _ fun i _ ↦ hint_i i, Finset.mul_sum]
  have hterm : ∀ i : Fin d,
      (p - 1) * ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∑ j : Fin d,
        ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ *
          (|(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
            (w : EuclideanSpace ℝ (Fin d)) i * (w : EuclideanSpace ℝ (Fin d)) j)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
        if i = i₀ then
          unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p * ((p - 1) *
            ⟪H' (EuclideanSpace.single i₀ 1), EuclideanSpace.single i₀ 1⟫_ℝ)
        else
          unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p *
            ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
    intro i
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    have hj_eq : ∀ j : Fin d,
        (∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ *
            (|(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
              (w : EuclideanSpace ℝ (Fin d)) i * (w : EuclideanSpace ℝ (Fin d)) j)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
          if j = i then
            ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ *
              ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
                |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
                  ((w : EuclideanSpace ℝ (Fin d)) i) ^ 2
              ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
          else 0 := by
      intro j
      rw [integral_const_mul]
      by_cases hij : j = i
      · subst hij; simp [sq, mul_assoc]
      · simp only [hij, ↓reduceIte]
        rw [show i₀ = ⟨0, by omega⟩ from rfl,
          integral_coord_mul_eq_zero_of_ne hd hp (Ne.symm hij), mul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hj_eq j, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hi0 : i = i₀
    · subst hi0
      have he₀ : ‖(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
      have hJ0 : ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
              ((w : EuclideanSpace ℝ (Fin d)) i₀) ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
          unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p := by
        have hpt : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
                ((w : EuclideanSpace ℝ (Fin d)) i₀) ^ 2) =
            fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              |⟪EuclideanSpace.single i₀ (1 : ℝ),
                (w : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p := by
          ext w
          simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
          set t := (w : EuclideanSpace ℝ (Fin d)) i₀
          rcases eq_or_ne t 0 with ht | ht
          · simp [ht, Real.zero_rpow (by linarith : p ≠ 0)]
          · rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_add (abs_pos.mpr ht)]
            congr 1; push_cast; ring
        rw [hpt, ← unitSphereProjMoment_eq_integral he₀ p]
      simp only [↓reduceIte, hJ0]; ring
    · simp only [hi0, ↓reduceIte]
      have hval := integral_coord_zero_sq_mul_sq_val hd hp hi0
      calc (p - 1) * (⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ *
              ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
                |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
                  ((w : EuclideanSpace ℝ (Fin d)) i) ^ 2
                ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
          = ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ *
              ((p - 1) * ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
                |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
                  ((w : EuclideanSpace ℝ (Fin d)) i) ^ 2
                ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by ring
        _ = unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p *
              ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
            rw [hval, mul_comm]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ (fun i : Fin d ↦
      ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ) (Finset.mem_univ i₀)]
  simp only [↓reduceIte]
  have hsum_rest :
      ∑ i ∈ Finset.univ.erase i₀,
        (if i = i₀ then
          unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p * ((p - 1) *
            ⟪H' (EuclideanSpace.single i₀ 1), EuclideanSpace.single i₀ 1⟫_ℝ)
        else
          unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p *
            ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ) =
        unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p *
          ∑ i ∈ Finset.univ.erase i₀,
            ⟪H' (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
  rw [hsum_rest]
  ring

/-- Integrability of `u \mapsto (p - 1) |\langle v, u \rangle|^{p - 2} \langle H u, u \rangle`
on `uniformSphereMeasure E`. -/
theorem integrable_pLaplace_hessian_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 1 < p) (v : E) (H : E →L[ℝ] E)
    (hv : p < 2 → v ≠ 0) :
    Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        (p - 1) * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (u : E), (u : E)⟫_ℝ)
      (uniformSphereMeasure E) := by
  have hint_v : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
      |⟪v, (u : E)⟫_ℝ| ^ (p - 2)) (uniformSphereMeasure E) := by
    by_cases hv0 : v = 0
    · have hp2 : 2 ≤ p := not_lt.mp fun h ↦ hv h hv0
      rcases eq_or_lt_of_le hp2 with rfl | hp2'
      · simp
      · simp [hv0, Real.zero_rpow (sub_pos.mpr hp2').ne']
    · exact integrable_abs_inner_rpow_uniformSphereMeasure hd (by linarith) fun _ ↦ hv0
  have hmeas : Measurable (fun u : Metric.sphere (0 : E) 1 ↦
      (p - 1) * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (u : E), (u : E)⟫_ℝ) :=
    (measurable_const.mul
      ((continuous_const.inner continuous_subtypeVal).abs.measurable.pow_const _)).mul
      ((H.continuous.comp continuous_subtypeVal).inner continuous_subtypeVal).measurable
  refine (hint_v.const_mul (|p - 1| * ‖H‖)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hHu : |⟪H (u : E), (u : E)⟫_ℝ| ≤ ‖H‖ := by
    calc |⟪H (u : E), (u : E)⟫_ℝ| ≤ ‖H (u : E)‖ * ‖(u : E)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖H‖ * ‖(u : E)‖) * ‖(u : E)‖ :=
        mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
      _ = ‖H‖ := by rw [hu, mul_one, mul_one]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc |p - 1| * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) * |⟪H (u : E), (u : E)⟫_ℝ|
      ≤ |p - 1| * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) * ‖H‖ := by gcongr
    _ = |p - 1| * ‖H‖ * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) := by ring

end EuclideanHessianMoments

end PDE
