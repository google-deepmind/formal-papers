module

public import PaperLib.Probability.CentralLimitTheorem.MultivariateStableCLT
public import PaperLib.Probability.CentralLimitTheorem.TruncatedCharacteristics
public import PaperLib.Probability.CentralLimitTheorem.VagueConvergence

import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Polar Bridge, Radial Lévy Characteristics, and Truncated Moment Bounds

Develops the polar-to-triangular-array bridge for multivariate $\alpha$-stable domains of
attraction ($\alpha \in (0, 2)$) on a finite-dimensional real inner product space $E$:

1. **Domain-of-attraction centering** (`ProbabilityTheory.stableAttractionCentering`,
   `ProbabilityTheory.stableAttractionCentering_def`,
   `ProbabilityTheory.tendsto_inv_smul_stableAttractionCentering`): canonical truncated mean
   centering adjusted by the indicator-truncation stable drift coefficient.
2. **Radial Lévy measure and infinitely divisible triplet**
   (`ProbabilityTheory.radialLevyMeasure`, `ProbabilityTheory.stableInfDivChar`,
   `ProbabilityTheory.infDivExponent_stableInfDivChar`,
   `ProbabilityTheory.infDivMeasure_stableInfDivChar`): representation of
   `multivariateStableMeasure α Γ` via the infinitely divisible characteristics on
   `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`.
3. **Vague convergence equivalence**
   (`ProbabilityTheory.tendstoVagueAwayFromZero_of_hasMultivariateStableTail`,
   `ProbabilityTheory.hasMultivariateStableTail_of_tendstoVagueAwayFromZero`): equivalence
   between the polar tail condition `HasMultivariateStableTail μ α Γ` and vague convergence away
   from zero of the rescaled row jump measures `n • μ_n → radialLevyMeasure α Γ`.
4. **Uniform tail and truncated moment bounds**
   (`ProbabilityTheory.tail_rpow_le_of_hasMultivariateStableTail`,
   `ProbabilityTheory.nat_mul_setIntegral_norm_sq_ball_le`,
   `ProbabilityTheory.nat_mul_setIntegral_norm_ball_le`,
   `ProbabilityTheory.nat_mul_setIntegral_norm_ge_le`): uniform bounds for small-ball second
   moments, small-ball first moments ($\alpha < 1$), and large-ball first moments ($\alpha > 1$).

## Main declarations

* `ProbabilityTheory.stableAttractionCentering`,
  `ProbabilityTheory.stableAttractionCentering_def`,
  `ProbabilityTheory.tendsto_inv_smul_stableAttractionCentering`.
* `ProbabilityTheory.radialLevyMeasure`, `ProbabilityTheory.radialLevyMeasure_def`,
  `ProbabilityTheory.radialLevyMeasure_isLevyMeasure`,
  `ProbabilityTheory.radialLevyMeasure_sphere_eq_zero`,
  `ProbabilityTheory.radialLevyMeasure_real_polar_gt`.
* `ProbabilityTheory.stableInfDivChar`, `ProbabilityTheory.stableInfDivChar_cov`,
  `ProbabilityTheory.stableInfDivChar_drift`, `ProbabilityTheory.stableInfDivChar_levyMeasure`,
  `ProbabilityTheory.infDivExponent_stableInfDivChar`,
  `ProbabilityTheory.infDivMeasure_stableInfDivChar`.
* `ProbabilityTheory.tendstoVagueAwayFromZero_of_hasMultivariateStableTail`,
  `ProbabilityTheory.hasMultivariateStableTail_of_tendstoVagueAwayFromZero`.
* `ProbabilityTheory.tail_rpow_le_of_hasMultivariateStableTail`,
  `ProbabilityTheory.nat_mul_norm_gt_le_of_tail`,
  `ProbabilityTheory.nat_mul_setIntegral_norm_sq_ball_le`,
  `ProbabilityTheory.nat_mul_setIntegral_norm_ball_le`,
  `ProbabilityTheory.nat_mul_setIntegral_norm_ge_le`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def toFin {d : ℕ} (μ : Measure (Euc d)) [h : IsFiniteMeasure μ] :
    FiniteMeasure (Euc d) := ⟨μ, h⟩

@[simp] private lemma coe_toFin {d : ℕ} (μ : Measure (Euc d)) [IsFiniteMeasure μ] :
    (toFin μ : Measure (Euc d)) = μ := rfl

private abbrev scaledIsoMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (α : ℝ) (n : ℕ) :
    E → Euc (Module.finrank ℝ E) :=
  (stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·)

private lemma measurable_scaledIsoMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (α : ℝ) (n : ℕ) :
    Measurable (scaledIsoMap (E := E) α n) :=
  (stdOrthonormalBasis ℝ E).repr.continuous.measurable.comp
    (continuous_const.smul continuous_id).measurable

private abbrev scaledIsoMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) (α : ℝ) (n : ℕ) : Measure (Euc (Module.finrank ℝ E)) :=
  μ.map (scaledIsoMap (E := E) α n)

private lemma isProbabilityMeasure_scaledIsoMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (α : ℝ) (n : ℕ) :
    IsProbabilityMeasure (scaledIsoMeasure μ α n) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_scaledIsoMap (E := E) α n).aemeasurable).mpr inferInstance

private lemma exists_sphere_null {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [SFinite μ] (d : E) {a b : ℝ} (hab : a < b) :
    ∃ ρ ∈ Set.Ioo a b, μ (Metric.sphere d ρ) = 0 := by
  have hcnt : {ρ : ℝ | 0 < μ ((fun x : E ↦ dist x d) ⁻¹' {ρ})}.Countable :=
    Measure.countable_meas_level_set_pos (μ := μ) (continuous_id.dist continuous_const).measurable
  have hpos : 0 < ENNReal.ofReal (b - a) := by simp [hab]
  rw [← Real.volume_Ioo, ← measure_sdiff_null (hcnt.measure_zero volume)] at hpos
  obtain ⟨ρ, hρ1, hρ2⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨ρ, hρ1, ?_⟩
  rw [show Metric.sphere d ρ = (fun x : E ↦ dist x d) ⁻¹' {ρ} from by ext x; simp [dist_eq_norm]]
  by_contra hne; exact hρ2 (pos_iff_ne_zero.mpr hne)

/-! ### Centering and radial Lévy triplet -/

section Centering

private def stableIndDriftDiff (r : ℝ) : ℝ :=
  (if |r| ≤ 1 then r else 0) - Real.sin r

private def stableIndDriftCoeff (α : ℝ) : ℝ :=
  (if α = 1 then 0 else Real.tan (Real.pi * α / 2)) +
    ∫ r : ℝ, stableIndDriftDiff r ∂(TauCeti.Probability.stableLevyMeasure α 1)

section CenteringDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Canonical centering vector for the multivariate $\alpha$-stable domain of attraction:
`n • ∫_{\|y\| < n^(1/α)} (n^(-(1/α)) • y) dμ - κ_α * ∫ s dΓ`, where `κ_α` is the classical
indicator-truncation stable drift coefficient. -/
def stableAttractionCentering (μ : Measure E) (α : ℝ) (Γ : Measure E) (n : ℕ) : E :=
  (n : ℝ) • (∫ y in {y : E | ‖y‖ < (n : ℝ) ^ (1 / α)},
    ((n : ℝ) ^ (-(1 / α))) • y ∂μ) -
    stableIndDriftCoeff α • ∫ s, s ∂Γ

/-- Defining equation for `ProbabilityTheory.stableAttractionCentering`. -/
theorem stableAttractionCentering_def (μ : Measure E) (α : ℝ) (Γ : Measure E) (n : ℕ) :
    stableAttractionCentering μ α Γ n =
      (n : ℝ) • (∫ y in {y : E | ‖y‖ < (n : ℝ) ^ (1 / α)},
        ((n : ℝ) ^ (-(1 / α))) • y ∂μ) -
        ((if α = 1 then 0 else Real.tan (Real.pi * α / 2)) +
          ∫ r : ℝ, ((if |r| ≤ 1 then r else 0) - Real.sin r)
            ∂(TauCeti.Probability.stableLevyMeasure α 1)) • ∫ s, s ∂Γ := by
  rw [stableAttractionCentering, stableIndDriftCoeff]; rfl

/-- The normalized centering vectors `(n : ℝ)⁻¹ • stableAttractionCentering μ α Γ n` converge
to `0` as `n → ∞`. -/
theorem tendsto_inv_smul_stableAttractionCentering [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) (Γ : Measure E) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • stableAttractionCentering μ α Γ n) atTop (𝓝 (0 : E)) := by
  let F : ℕ → E → E := fun n y ↦ if ‖y‖ < (n : ℝ) ^ (1 / α) then ((n : ℝ) ^ (-(1 / α))) • y else 0
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦
    (Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
      (continuous_const.smul continuous_id).measurable measurable_const).aestronglyMeasurable
  have hF_bd : ∀ n : ℕ, ∀ᵐ y ∂μ, ‖F n y‖ ≤ (1 : ℝ) := fun n ↦ ae_of_all _ fun y ↦ by
    dsimp only [F]; split_ifs with hy
    · by_cases hn0 : n = 0
      · subst hn0; simp only [Nat.cast_zero, Real.zero_rpow (one_div_pos.mpr hα).ne'] at hy
        linarith [norm_nonneg y]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
        calc (n : ℝ) ^ (-(1 / α)) * ‖y‖ ≤ (n : ℝ) ^ (-(1 / α)) * (n : ℝ) ^ (1 / α) :=
              mul_le_mul_of_nonneg_left hy.le (by positivity)
          _ = 1 := by rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    · simp
  have hF_lim : ∀ᵐ y ∂μ, Tendsto (fun n ↦ F n y) atTop (𝓝 (0 : E)) :=
    ae_of_all _ fun y ↦ by
      have hsc : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-(1 / α))) • y) atTop (𝓝 (0 : E)) := by
        simpa using ((tendsto_rpow_neg_atTop (one_div_pos.mpr hα)).comp
          tendsto_natCast_atTop_atTop).smul (tendsto_const_nhds (x := y))
      refine hsc.congr' ?_
      filter_upwards [((tendsto_rpow_atTop (one_div_pos.mpr hα)).comp
        tendsto_natCast_atTop_atTop).eventually_gt_atTop ‖y‖] with n hn
      dsimp only [F, Function.comp_def] at hn ⊢
      rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim]
  have h_int_tend : Tendsto (fun n ↦ ∫ y, F n y ∂μ) atTop (𝓝 (0 : E)) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
      (integrable_const (1 : ℝ)) hF_bd hF_lim
  have h_tail : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (stableIndDriftCoeff α • ∫ s, s ∂Γ))
      atTop (𝓝 (0 : E)) := by
    rw [← zero_smul ℝ (stableIndDriftCoeff α • ∫ s, s ∂Γ)]
    exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).smul tendsto_const_nhds
  have heq : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ • stableAttractionCentering μ α Γ n =
      ∫ y, F n y ∂μ - (n : ℝ)⁻¹ • (stableIndDriftCoeff α • ∫ s, s ∂Γ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [stableAttractionCentering, smul_sub, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    congr 1
    rw [← integral_indicator (isOpen_lt continuous_norm continuous_const).measurableSet]; rfl
  simpa using (h_int_tend.sub h_tail).congr' (EventuallyEq.symm heq)

end CenteringDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isFiniteMeasure_stableLevyMeasure_compl_ball (α : ℝ) :
    IsFiniteMeasure
      ((TauCeti.Probability.stableLevyMeasure α 1).restrict (Metric.ball (0 : ℝ) 1)ᶜ) := by
  have hsub : (Metric.ball (0 : ℝ) 1)ᶜ ⊆ {x : ℝ | (1 / 2 : ℝ) < |x|} := fun x hx ↦ by
    have hge : 1 ≤ |x| := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    change (1 / 2 : ℝ) < |x|; linarith
  have hfin := TauCeti.Probability.isFiniteMeasure_stableLevyMeasure_restrict_abs_gt
    (α := α) (β := 1) (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨lt_of_le_of_lt (by simpa [Measure.restrict_apply_univ] using measure_mono hsub)
    hfin.measure_univ_lt_top⟩

private lemma integrable_min_sq_one_stableLevyMeasure (α : ℝ) :
    Integrable (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) (TauCeti.Probability.stableLevyMeasure α 1) := by
  let ν := TauCeti.Probability.stableLevyMeasure α 1
  have hm : Measurable (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) :=
    (measurable_id.pow_const 2).min measurable_const
  have hb : IntegrableOn (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) (Metric.ball (0 : ℝ) 1) ν :=
    (TauCeti.Probability.integrableOn_sq_stableLevyMeasure α 1 1).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg r) zero_le_one)]
        exact min_le_left _ _)
  have := isFiniteMeasure_stableLevyMeasure_compl_ball α
  have hc : IntegrableOn (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) (Metric.ball (0 : ℝ) 1)ᶜ ν :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg r) zero_le_one)]
      exact min_le_right _ _)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]; exact hb.union hc

private lemma integrable_stableIndDriftDiff (α : ℝ) :
    Integrable stableIndDriftDiff (TauCeti.Probability.stableLevyMeasure α 1) := by
  let ν := TauCeti.Probability.stableLevyMeasure α 1
  have hm : Measurable stableIndDriftDiff :=
    (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const).sub Real.continuous_sin.measurable
  have hb : IntegrableOn stableIndDriftDiff (Metric.ball (0 : ℝ) 1) ν := by
    refine (TauCeti.Probability.integrableOn_sq_stableLevyMeasure α 1 1).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with r hr
    have hr1 : |r| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hr
    rw [Real.norm_eq_abs, stableIndDriftDiff, ite_eq_left_iff.mpr (fun h ↦ (h hr1.le).elim)]
    calc |r - Real.sin r| ≤ |r| ^ 3 / 6 := Real.abs_sub_sin_le r
      _ ≤ |r| ^ 2 := by nlinarith [sq_nonneg |r|, hr1]
      _ = r ^ 2 := sq_abs r
  have := isFiniteMeasure_stableLevyMeasure_compl_ball α
  have hc : IntegrableOn stableIndDriftDiff (Metric.ball (0 : ℝ) 1)ᶜ ν :=
    (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun r ↦ by
      rw [Real.norm_eq_abs, stableIndDriftDiff]; split_ifs
      · linarith [abs_sub r (Real.sin r), Real.abs_sin_le_one r]
      · rw [zero_sub, abs_neg]; linarith [Real.abs_sin_le_one r])
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]; exact hb.union hc

/-- Radial spectral pushforward Lévy measure on `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`
associated with stability index `α` and spherical spectral measure `Γ`. -/
def radialLevyMeasure (α : ℝ) (Γ : Measure E) :
    Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ).map
    (fun p : ℝ × E ↦ (stdOrthonormalBasis ℝ E).repr (p.1 • p.2))

omit [BorelSpace E] in
/-- Defining equation for `ProbabilityTheory.radialLevyMeasure`. -/
theorem radialLevyMeasure_def (α : ℝ) (Γ : Measure E) :
    radialLevyMeasure α Γ = ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ).map
      (fun p : ℝ × E ↦ (stdOrthonormalBasis ℝ E).repr (p.1 • p.2)) := by
  rw [radialLevyMeasure]

/-- `radialLevyMeasure α Γ` is a Lévy measure whenever `Γ` is a spectral measure. -/
theorem radialLevyMeasure_isLevyMeasure {α : ℝ} {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) : IsLevyMeasure (radialLevyMeasure α Γ) := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let f : ℝ × E → Euc (Module.finrank ℝ E) := fun p ↦ iso (p.1 • p.2)
  have hf : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
  have h0 : radialLevyMeasure α Γ {0} = 0 := by
    rw [radialLevyMeasure, Measure.map_apply hf.measurable (measurableSet_singleton 0)]
    have hsub : f ⁻¹' {0} ⊆ ({0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ) :=
      fun p hp ↦ by
        rcases (by simpa [f] using hp : p.1 = 0 ∨ p.2 = 0) with h1 | h2
        · exact Or.inl ⟨h1, Set.mem_univ _⟩
        · exact Or.inr ⟨Set.mem_univ _, by simp [h2]⟩
    exact measure_mono_null hsub (measure_union_null
      (by rw [Measure.prod_prod, measure_singleton, zero_mul])
      (by rw [Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]))
  have hint : Integrable (fun p : ℝ × E ↦ min (‖f p‖ ^ 2) (1 : ℝ))
      ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ) := by
    refine ((integrable_min_sq_one_stableLevyMeasure α).mul_prod (integrable_const (1 : ℝ))).congr
      ?_
    have hae : ∀ᵐ p ∂((TauCeti.Probability.stableLevyMeasure α 1).prod Γ),
        p.2 ∈ Metric.sphere (0 : E) 1 := by
      rw [ae_iff, show {p : ℝ × E | ¬ p.2 ∈ Metric.sphere (0 : E) 1} =
          Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ from by ext p; simp]
      rw [Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]
    filter_upwards [hae] with p hp
    have hp1 : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
    simp [f, iso.norm_map, norm_smul, hp1, sq_abs]
  exact ⟨h0, ((integrable_map_measure ((continuous_norm.pow 2).min
    continuous_const).aestronglyMeasurable hf.aemeasurable).mpr hint).lintegral_lt_top⟩

/-- Infinitely divisible characteristics `(0, κ_α • ∫ s dΓ, radialLevyMeasure α Γ)` representing
`multivariateStableMeasure α Γ` on `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. -/
def stableInfDivChar (α : ℝ) (Γ : Measure E) (hΓ : IsAmbientSpectralMeasure Γ) :
    InfDivCharacteristics (Module.finrank ℝ E) where
  cov := 0
  cov_posSemidef := Matrix.PosSemidef.zero
  drift := (stdOrthonormalBasis ℝ E).repr (stableIndDriftCoeff α • ∫ s, s ∂Γ)
  levyMeasure := radialLevyMeasure α Γ
  isLevyMeasure := radialLevyMeasure_isLevyMeasure hΓ

/-- The Gaussian covariance of `stableInfDivChar` vanishes. -/
theorem stableInfDivChar_cov (α : ℝ) (Γ : Measure E) (hΓ : IsAmbientSpectralMeasure Γ) :
    (stableInfDivChar α Γ hΓ).cov = 0 := by
  unfold stableInfDivChar; rfl

/-- Explicit drift vector formula for `stableInfDivChar`. -/
theorem stableInfDivChar_drift (α : ℝ) (Γ : Measure E) (hΓ : IsAmbientSpectralMeasure Γ) :
    (stableInfDivChar α Γ hΓ).drift = (stdOrthonormalBasis ℝ E).repr
      (((if α = 1 then 0 else Real.tan (Real.pi * α / 2)) +
        ∫ r : ℝ, ((if |r| ≤ 1 then r else 0) - Real.sin r)
          ∂(TauCeti.Probability.stableLevyMeasure α 1)) • ∫ s, s ∂Γ) := by
  unfold stableInfDivChar stableIndDriftCoeff; rfl

/-- The Lévy measure of `stableInfDivChar` is `radialLevyMeasure α Γ`. -/
theorem stableInfDivChar_levyMeasure (α : ℝ) (Γ : Measure E) (hΓ : IsAmbientSpectralMeasure Γ) :
    (stableInfDivChar α Γ hΓ).levyMeasure = radialLevyMeasure α Γ := by
  unfold stableInfDivChar; rfl

/-- Identification of the characteristic exponent of `stableInfDivChar α Γ hΓ` with
`multivariateStableExponent α Γ`. -/
theorem infDivExponent_stableInfDivChar {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (u : E) :
    infDivExponent (stableInfDivChar α Γ hΓ) ((stdOrthonormalBasis ℝ E).repr u) =
      multivariateStableExponent α Γ u := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let c := stableInfDivChar α Γ hΓ
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  let f : ℝ × E → Euc (Module.finrank ℝ E) := fun p ↦ iso (p.1 • p.2)
  have hf : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
  have hker_int : Integrable (fun z : Euc (Module.finrank ℝ E) ↦
      Complex.exp (Complex.I * (⟪iso u, z⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, z⟫ : ℂ) * (if ‖z‖ ≤ 1 then (1 : ℂ) else 0)) c.levyMeasure := by
    have htrunc : Integrable (fun z : Euc (Module.finrank ℝ E) ↦
        ((if ‖z‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖z‖ ^ 2)) • z) c.levyMeasure := by
      have hm1 : Measurable fun z : Euc (Module.finrank ℝ E) ↦
          if ‖z‖ ≤ 1 then (1 : ℝ) else 0 :=
        Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
          measurable_const measurable_const
      have hm2 : Measurable fun z : Euc (Module.finrank ℝ E) ↦ 1 / (1 + ‖z‖ ^ 2) :=
        (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
          fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne').measurable
      refine c.isLevyMeasure.integrable_min_one_norm_sq.mono'
        ((hm1.sub hm2).smul measurable_id).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
      rw [norm_smul, Real.norm_eq_abs]; by_cases hz : ‖z‖ ≤ 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hz).elim), min_eq_right (by nlinarith [norm_nonneg z]),
          show 1 - 1 / (1 + ‖z‖ ^ 2) = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) by field_simp [hden.ne']; ring,
          abs_of_nonneg (by positivity)]
        exact (mul_le_mul (div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖z‖]))
          hz (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
      · have hlt : 1 < ‖z‖ := not_le.mp hz
        rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), zero_sub, abs_neg,
          abs_of_pos (by positivity), min_eq_left (by nlinarith), one_div, inv_mul_eq_div,
          div_le_one hden]; nlinarith [sq_nonneg (‖z‖ - 1)]
    have h2 : Integrable (fun z : Euc (Module.finrank ℝ E) ↦
        Complex.I * (((((if ‖z‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖z‖ ^ 2)) *
          ⟪iso u, z⟫ : ℝ) : ℂ))) c.levyMeasure := by
      have hinner : Integrable (fun z : Euc (Module.finrank ℝ E) ↦
          ((if ‖z‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖z‖ ^ 2)) * ⟪iso u, z⟫) c.levyMeasure := by
        simpa [innerSL_apply_apply, real_inner_smul_right] using
          (innerSL ℝ (E := Euc (Module.finrank ℝ E)) (iso u)).integrable_comp htrunc
      exact hinner.ofReal.const_mul Complex.I
    convert (integrable_levyKhintchineKernel c.isLevyMeasure (iso u)).sub h2 using 1
    ext z; dsimp only [Pi.sub_apply]
    rw [levyKhintchineKernel_def, real_inner_comm z (iso u), mul_comm Complex.I (⟪z, iso u⟫ : ℂ)]
    split_ifs <;> simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_zero] <;> ring
  have hprod_int : Integrable (fun p : ℝ × E ↦
      Complex.exp (Complex.I * (⟪iso u, f p⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, f p⟫ : ℂ) * (if ‖f p‖ ≤ 1 then (1 : ℂ) else 0)) (ν₁.prod Γ) := by
    change Integrable ((fun z : Euc (Module.finrank ℝ E) ↦
      Complex.exp (Complex.I * (⟪iso u, z⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, z⟫ : ℂ) * (if ‖z‖ ≤ 1 then (1 : ℂ) else 0)) ∘ f) (ν₁.prod Γ)
    exact (integrable_map_measure hker_int.aestronglyMeasurable hf.aemeasurable).mp hker_int
  have hint_id : Integrable (fun s : E ↦ s) Γ := (integrable_const (1 : ℝ)).mono'
    aestronglyMeasurable_id (by filter_upwards [hΓ.ae_norm_eq_one] with s hs; exact hs.le)
  have hint_in : Integrable (fun s : E ↦ ⟪u, s⟫_ℝ) Γ := (integrable_const ‖u‖).mono'
    (continuous_const.inner continuous_id).aestronglyMeasurable
    (by filter_upwards [hΓ.ae_norm_eq_one] with s hs; simpa [hs] using abs_real_inner_le_norm u s)
  have hdrift : Complex.I * (⟪iso u, c.drift⟫_ℝ : ℂ) =
      ∫ s, ((stableIndDriftCoeff α * ⟪u, s⟫_ℝ : ℝ) : ℂ) * Complex.I ∂Γ := by
    have hinner : ⟪iso u, c.drift⟫_ℝ = stableIndDriftCoeff α * ∫ s, ⟪u, s⟫_ℝ ∂Γ := by
      change ⟪iso u, iso (stableIndDriftCoeff α • ∫ s, s ∂Γ)⟫_ℝ = _
      rw [iso.inner_map_map, real_inner_smul_right, integral_inner hint_id u]
    have hcomp : ((∫ s, ⟪u, s⟫_ℝ ∂Γ : ℝ) : ℂ) = ∫ s, (⟪u, s⟫_ℝ : ℂ) ∂Γ :=
      (Complex.ofRealCLM.integral_comp_comm hint_in).symm
    rw [hinner, Complex.ofReal_mul, hcomp, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all Γ fun s ↦ by simp only [Complex.ofReal_mul]; ring)
  have hsphere : ∀ᵐ s ∂Γ, ((stableIndDriftCoeff α * ⟪u, s⟫_ℝ : ℝ) : ℂ) * Complex.I +
        ∫ r, (Complex.exp (Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ)) - 1 -
          Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ) *
            (if ‖iso (r • s)‖ ≤ 1 then (1 : ℂ) else 0)) ∂ν₁ =
        -(if α = 1 then ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) * (1 + Complex.I * (2 / Real.pi : ℂ) *
            (Real.sign ⟪u, s⟫_ℝ : ℂ) * (Real.log |⟪u, s⟫_ℝ| : ℂ))
          else ((|⟪u, s⟫_ℝ| ^ α : ℝ) : ℂ) * (1 - Complex.I * (Real.sign ⟪u, s⟫_ℝ : ℂ) *
            (Real.tan (Real.pi * α / 2) : ℂ))) := by
    filter_upwards [hΓ.ae_norm_eq_one] with s hs
    have hdiff_int : Integrable
        (fun r : ℝ ↦ ((⟪u, s⟫_ℝ * stableIndDriftDiff r : ℝ) : ℂ) * Complex.I) ν₁ :=
      (Complex.ofRealCLM.integrable_comp
        ((integrable_stableIndDriftDiff α).const_mul ⟪u, s⟫_ℝ)).mul_const Complex.I
    have hsplit : (fun r : ℝ ↦ Complex.exp (Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ) * (if ‖iso (r • s)‖ ≤ 1 then (1 : ℂ) else 0)) =
        fun r : ℝ ↦ (Complex.exp ((⟪u, s⟫_ℝ * r : ℝ) * Complex.I) - 1 -
          ((⟪u, s⟫_ℝ * Real.sin r : ℝ) : ℂ) * Complex.I) -
        ((⟪u, s⟫_ℝ * stableIndDriftDiff r : ℝ) : ℂ) * Complex.I := by
      ext r
      rw [iso.inner_map_map, real_inner_smul_right, iso.norm_map, norm_smul, hs, mul_one,
        Real.norm_eq_abs, mul_comm r ⟪u, s⟫_ℝ, mul_comm Complex.I ((⟪u, s⟫_ℝ * r : ℝ) : ℂ)]
      simp only [stableIndDriftDiff]
      split_ifs <;> simp only [mul_one, mul_zero, sub_zero, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_zero] <;> ring
    have hrad : ∫ r, (Complex.exp (Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ)) - 1 -
          Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ) *
            (if ‖iso (r • s)‖ ≤ 1 then (1 : ℂ) else 0)) ∂ν₁ =
        TauCeti.Probability.stableCharacteristicExponent α 1 ⟪u, s⟫_ℝ -
          ((⟪u, s⟫_ℝ * ∫ r, stableIndDriftDiff r ∂ν₁ : ℝ) : ℂ) * Complex.I := by
      rw [hsplit, integral_sub
          (TauCeti.Probability.integrable_exp_sub_one_sub_sin_stableLevyMeasure α 1 ⟪u, s⟫_ℝ)
          hdiff_int, TauCeti.Probability.integral_exp_sub_one_sub_sin_stableLevyMeasure
          hα (by norm_num) ⟪u, s⟫_ℝ]
      congr 1
      have hc : ((∫ r, ⟪u, s⟫_ℝ * stableIndDriftDiff r ∂ν₁ : ℝ) : ℂ) =
          ∫ r, ((⟪u, s⟫_ℝ * stableIndDriftDiff r : ℝ) : ℂ) ∂ν₁ :=
        (Complex.ofRealCLM.integral_comp_comm
          ((integrable_stableIndDriftDiff α).const_mul ⟪u, s⟫_ℝ)).symm
      rw [integral_mul_const, ← hc, integral_const_mul]
    rw [hrad, stableIndDriftCoeff]; by_cases hα1 : α = 1
    · subst hα1
      simp only [↓reduceIte, zero_add, TauCeti.Probability.stableCharacteristicExponent_one]
      have hms : |⟪u, s⟫_ℝ| * Real.sign ⟪u, s⟫_ℝ = ⟪u, s⟫_ℝ := by
        rcases lt_trichotomy ⟪u, s⟫_ℝ 0 with h | h0 | h
        · rw [abs_of_neg h, Real.sign_of_neg h]; ring
        · simp [h0]
        · rw [abs_of_pos h, Real.sign_of_pos h, mul_one]
      have hcast : ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) * (Real.sign ⟪u, s⟫_ℝ : ℂ) = (⟪u, s⟫_ℝ : ℂ) := by
        rw [← Complex.ofReal_mul, hms]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, mul_one]
      rw [← hcast]; ring
    · simp only [hα1, ↓reduceIte]; by_cases hus : ⟪u, s⟫_ℝ = 0
      · simp [hus, Real.zero_rpow hα.1.ne', TauCeti.Probability.stableCharacteristicExponent_zero]
      · rw [TauCeti.Probability.stableCharacteristicExponent_of_ne_one_of_ne_zero hα1 1 hus]
        simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
          one_mul]; ring
  have hint_dr : Integrable
      (fun s : E ↦ ((stableIndDriftCoeff α * ⟪u, s⟫_ℝ : ℝ) : ℂ) * Complex.I) Γ :=
    (Complex.ofRealCLM.integrable_comp (hint_in.const_mul _)).mul_const _
  rw [infDivExponent_def]
  change Complex.I * (⟪iso u, c.drift⟫_ℝ : ℂ) -
      (1 / 2 : ℂ) * (((iso u).ofLp ⬝ᵥ (0 : Matrix _ _ ℝ).mulVec (iso u).ofLp : ℝ) : ℂ) +
      ∫ z, (Complex.exp (Complex.I * (⟪iso u, z⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, z⟫ : ℂ) * (if ‖z‖ ≤ 1 then (1 : ℂ) else 0)) ∂c.levyMeasure = _
  rw [Matrix.zero_mulVec, dotProduct_zero, Complex.ofReal_zero, mul_zero, sub_zero,
    show ∫ z, _ ∂c.levyMeasure = ∫ s, ∫ r, _ ∂ν₁ ∂Γ from by
      change ∫ z, _ ∂(radialLevyMeasure α Γ) = _
      rw [radialLevyMeasure, integral_map hf.aemeasurable hker_int.aestronglyMeasurable,
        integral_prod_symm _ hprod_int],
    hdrift, ← integral_add hint_dr hprod_int.integral_prod_right,
    integral_congr_ae hsphere, integral_neg, multivariateStableExponent_def]
  by_cases hα1 : α = 1 <;> simp [hα1]

/-- Pushforward identification `infDivMeasure (stableInfDivChar α Γ hΓ)` with
`(multivariateStableMeasure α Γ).map (stdOrthonormalBasis ℝ E).repr`. -/
theorem infDivMeasure_stableInfDivChar {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    infDivMeasure (stableInfDivChar α Γ hΓ) =
      (multivariateStableMeasure α Γ).map (stdOrthonormalBasis ℝ E).repr := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  have : IsProbabilityMeasure ((multivariateStableMeasure α Γ).map iso) :=
    (Measure.isProbabilityMeasure_map_iff iso.continuous.aemeasurable).mpr inferInstance
  refine (infDivMeasure_eq_of_charFun fun v ↦ ?_).symm
  rw [charFun_apply, integral_map iso.continuous.aemeasurable (by fun_prop),
    show (fun x : E ↦ Complex.exp ((⟪iso x, v⟫_ℝ : ℂ) * Complex.I)) =
        fun x ↦ Complex.exp ((⟪x, iso.symm v⟫_ℝ : ℂ) * Complex.I) from funext fun x ↦ by
      rw [show ⟪iso x, v⟫_ℝ = ⟪x, iso.symm v⟫_ℝ by simpa using iso.inner_map_map x (iso.symm v)],
    ← charFun_apply, charFun_multivariateStableMeasure hα hΓ (iso.symm v),
    ← infDivExponent_stableInfDivChar hα hΓ (iso.symm v)]
  simp [iso]

private lemma ae_pos_stableLevyMeasure_one (α : ℝ) :
    ∀ᵐ r : ℝ ∂(TauCeti.Probability.stableLevyMeasure α 1), 0 < r := by
  have hnn : ∀ᵐ r : ℝ ∂(TauCeti.Probability.stableLevyMeasure α 1), 0 ≤ r := by
    filter_upwards [TauCeti.Probability.ae_mul_nonpos_stableLevyMeasure
      (α := α) (β := 1) (t := -1) (by norm_num) (by norm_num)] with r hr; linarith
  filter_upwards [hnn, (by rw [ae_iff]; simp :
    ∀ᵐ r : ℝ ∂(TauCeti.Probability.stableLevyMeasure α 1), r ≠ 0)] with r h1 h2
  exact lt_of_le_of_ne h1 h2.symm

/-- For every radius `r`, `radialLevyMeasure α Γ` assigns zero mass to `{z | ‖z‖ = r}`. -/
theorem radialLevyMeasure_sphere_eq_zero {α : ℝ} {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) (r : ℝ) :
    radialLevyMeasure α Γ {z | ‖z‖ = r} = 0 := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let f : ℝ × E → Euc (Module.finrank ℝ E) := fun p ↦ iso (p.1 • p.2)
  have hf : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
  change (Measure.map f ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ)) _ = 0
  rw [Measure.map_apply hf.measurable (isClosed_eq continuous_norm continuous_const).measurableSet]
  have hsub : f ⁻¹' {z | ‖z‖ = r} ⊆
      ({r, -r} ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ) := fun p hp ↦ by
    by_cases hp2 : p.2 ∈ Metric.sphere (0 : E) 1
    · refine Or.inl ⟨?_, Set.mem_univ _⟩
      have hnorm : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp2
      have habs : |p.1| = r := by
        simpa [f, iso.norm_map, norm_smul, hnorm, Real.norm_eq_abs] using hp
      exact abs_eq ((abs_nonneg p.1).trans_eq habs) |>.mp habs
    · exact Or.inr ⟨Set.mem_univ _, hp2⟩
  exact measure_mono_null hsub (measure_union_null
    (by rw [Measure.prod_prod, show ({r, -r} : Set ℝ) = {r} ∪ {-r} from rfl,
          measure_union_null (measure_singleton r) (measure_singleton (-r)), zero_mul])
    (by rw [Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]))

private lemma measurableSet_iso_image {B : Set E} (hBm : MeasurableSet B) :
    MeasurableSet ((stdOrthonormalBasis ℝ E).repr '' B) := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  rw [show iso '' B = iso.symm ⁻¹' B from by ext z; simp [iso.image_eq_preimage_symm]]
  exact hBm.preimage iso.symm.continuous.measurable

private lemma measurableSet_polarSector_euc (r : ℝ) {B : Set E} (hBm : MeasurableSet B) :
    MeasurableSet {z : Euc (Module.finrank ℝ E) |
      r < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ (stdOrthonormalBasis ℝ E).repr '' B} :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    ((measurableSet_iso_image (E := E) hBm).preimage
      (continuous_norm.measurable.inv.smul measurable_id))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma preimage_polarSector_euc {α : ℝ} {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (B : Set E) :
    scaledIsoMap (E := E) α n ⁻¹'
        {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ (stdOrthonormalBasis ℝ E).repr '' B} =
      {y : E | (n : ℝ) ^ (1 / α) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < (n : ℝ) ^ (-(1 / α)) := Real.rpow_pos_of_pos hn_pos _
  ext y
  have hnorm_iff : x < (n : ℝ) ^ (-(1 / α)) * ‖y‖ ↔ (n : ℝ) ^ (1 / α) * x < ‖y‖ := by
    rw [Real.rpow_neg hn_pos.le, inv_mul_eq_div, lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    ring_nf
  have hunit : ((n : ℝ) ^ (-(1 / α)) * ‖y‖)⁻¹ • iso ((n : ℝ) ^ (-(1 / α)) • y) =
      iso (‖y‖⁻¹ • y) := by
    rw [← iso.map_smul, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one]
  simp only [Set.mem_preimage, scaledIsoMap, Function.comp_apply, Set.mem_ofPred_eq]
  rw [iso.norm_map, norm_smul, Real.norm_of_nonneg hc_pos.le, hunit, hnorm_iff,
    iso.injective.mem_set_image]

/-- Polar evaluation formula for `radialLevyMeasure α Γ` on
`{z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' B}`. -/
theorem radialLevyMeasure_real_polar_gt {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) {x : ℝ} (hx : 0 < x)
    {B : Set E} (hBm : MeasurableSet B) :
    (radialLevyMeasure α Γ).real
        {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ (stdOrthonormalBasis ℝ E).repr '' B} =
      twoSidedStableTailConst α * x ^ (-α) * Γ.real B := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  let f : ℝ × E → Euc (Module.finrank ℝ E) := fun p ↦ iso (p.1 • p.2)
  have hIic : ν₁ (Set.Iic 0) = 0 := by
    rw [show (Set.Iic (0 : ℝ)) = {r | ¬ (0 < r)} from by ext r; simp, ← ae_iff]
    exact ae_pos_stableLevyMeasure_one α
  have hae_prod : ∀ᵐ p ∂(ν₁.prod Γ), 0 < p.1 ∧ ‖p.2‖ = 1 := by
    rw [ae_iff]
    refine measure_mono_null (s := {p : ℝ × E | ¬ (0 < p.1 ∧ ‖p.2‖ = 1)})
      (t := (Set.Iic 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ))
      (fun p hp ↦ ?_) (measure_union_null (by rw [Measure.prod_prod, hIic, zero_mul])
        (by rw [Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]))
    by_cases hp1 : 0 < p.1
    · exact Or.inr ⟨Set.mem_univ _, fun h ↦ hp ⟨hp1, by simpa [Metric.mem_sphere] using h⟩⟩
    · exact Or.inl ⟨not_lt.mp hp1, Set.mem_univ _⟩
  have hpre_ae : f ⁻¹' {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' B} =ᵐ[ν₁.prod Γ]
      (Set.Ioi x ×ˢ B) := by
    filter_upwards [hae_prod] with p ⟨hp1, hp2⟩
    have hnorm : ‖f p‖ = p.1 := by simp [f, iso.norm_map, norm_smul, hp2, abs_of_pos hp1]
    have hunit : ‖f p‖⁻¹ • f p = iso p.2 := by
      rw [hnorm]; change p.1⁻¹ • iso (p.1 • p.2) = iso p.2
      rw [← iso.map_smul, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
    rw [Set.mem_preimage, Set.mem_ofPred_eq, hunit, hnorm, iso.injective.mem_set_image]; rfl
  have hf : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
  change ((Measure.map f (ν₁.prod Γ)) _).toReal = _
  rw [Measure.map_apply hf.measurable (measurableSet_polarSector_euc (E := E) x hBm),
    measure_congr hpre_ae, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]
  have h := TauCeti.Probability.rpow_mul_toReal_stableLevyMeasure_Ioi (β := 1) hα (by norm_num) hx
  rw [← measureReal_def] at h
  rw [show ν₁.real (Set.Ioi x) = twoSidedStableTailConst α * x ^ (-α) from by
    calc ν₁.real (Set.Ioi x) = x ^ (-α) * (x ^ α * ν₁.real (Set.Ioi x)) := by
          rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = twoSidedStableTailConst α * x ^ (-α) := by rw [h, twoSidedStableTailConst_def]; ring]

private lemma radialLevyMeasure_frontier_polar_gt_eq_zero {α : ℝ} {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) {x : ℝ} (hx : 0 < x) {B : Set E}
    (hB : Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0) :
    radialLevyMeasure α Γ
      (frontier {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ (stdOrthonormalBasis ℝ E).repr '' B}) = 0 := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let A : Set (Euc (Module.finrank ℝ E)) := {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' B}
  let F : Set E := Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)
  have hsub_front : frontier A ⊆ {z | ‖z‖ = x} ∪ {z | x < ‖z‖ ∧ iso.symm (‖z‖⁻¹ • z) ∈ F} := by
    intro z hz
    have hcl_ge : x ≤ ‖z‖ := (isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr
      (fun (w : Euc (Module.finrank ℝ E)) (hw : w ∈ A) ↦ hw.1.le) hz.1
    rcases eq_or_lt_of_le hcl_ge with hxz | hxz
    · exact Or.inl hxz.symm
    · refine Or.inr ⟨hxz, ?_⟩
      let s₀ : Metric.sphere (0 : E) 1 := ⟨iso.symm (‖z‖⁻¹ • z), by
        simp only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (norm_pos_iff.mp (hx.trans hxz)))⟩
      refine ⟨s₀, ?_, rfl⟩
      let π : {w : Euc (Module.finrank ℝ E) | x < ‖w‖} → Metric.sphere (0 : E) 1 := fun w ↦
        ⟨iso.symm (‖w.val‖⁻¹ • w.val), by
          simp only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_norm]
          exact inv_mul_cancel₀ (hx.trans (Set.mem_ofPred_eq.mp w.property)).ne'⟩
      have hπ_cont : Continuous π := Continuous.subtype_mk (iso.symm.continuous.comp
        (((continuous_norm.comp continuous_subtypeVal).inv₀
          (fun (w : {w : Euc (Module.finrank ℝ E) | x < ‖w‖}) ↦
            (hx.trans (Set.mem_ofPred_eq.mp w.property)).ne' :
              ∀ w : {w : Euc (Module.finrank ℝ E) | x < ‖w‖},
                ((fun a : Euc (Module.finrank ℝ E) ↦ ‖a‖) ∘ Subtype.val) w ≠ 0)).smul
          continuous_subtypeVal)) _
      have hU_open : IsOpen {w : Euc (Module.finrank ℝ E) | x < ‖w‖} :=
        isOpen_lt continuous_const continuous_norm
      by_contra hs_not
      rw [frontier_eq_closure_inter_closure, Set.mem_inter_iff, not_and_or] at hs_not
      rcases hs_not with h_not_cl | h_not_cl_c
      · rw [mem_closure_iff_nhds, not_forall] at h_not_cl
        obtain ⟨U₀, hU₀⟩ := h_not_cl; rw [not_imp] at hU₀
        obtain ⟨V, hVU, hVo, hsV⟩ := mem_nhds_iff.mp hU₀.1
        have hdisj : Disjoint ((Subtype.val : {w | x < ‖w‖} → _) '' (π ⁻¹' V)) A := by
          rw [Set.disjoint_left]; rintro w ⟨⟨w', hw'⟩, hwV, rfl⟩ hwA; apply hU₀.2
          obtain ⟨b, hbB, hbeq⟩ := hwA.2
          exact ⟨π ⟨w', hw'⟩, hVU hwV, by
            change iso.symm (‖w'‖⁻¹ • w') ∈ B; rw [← hbeq, iso.symm_apply_apply]; exact hbB⟩
        exact (hdisj.closure_right (hU_open.isOpenMap_subtypeVal _
          (hπ_cont.isOpen_preimage V hVo))).notMem_of_mem_left ⟨⟨z, hxz⟩, hsV, rfl⟩ hz.1
      · obtain ⟨V, hVB, hVo, hsV⟩ := mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp
          (by simpa [closure_compl] using h_not_cl_c :
            s₀ ∈ interior ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)))
        have hWA : (Subtype.val : {w | x < ‖w‖} → _) '' (π ⁻¹' V) ⊆ A := by
          rintro w ⟨⟨w', hw'⟩, hwV, rfl⟩; exact ⟨hw', _, hVB hwV, iso.apply_symm_apply _⟩
        exact hz.2 (interior_maximal hWA (hU_open.isOpenMap_subtypeVal _
          (hπ_cont.isOpen_preimage V hVo)) ⟨⟨z, hxz⟩, hsV, rfl⟩)
  have hnull2 : radialLevyMeasure α Γ {z | x < ‖z‖ ∧ iso.symm (‖z‖⁻¹ • z) ∈ F} = 0 := by
    let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
    let f : ℝ × E → Euc (Module.finrank ℝ E) := fun p ↦ iso (p.1 • p.2)
    have hf : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
    have hmF : MeasurableSet {z : Euc (Module.finrank ℝ E) |
        x < ‖z‖ ∧ iso.symm (‖z‖⁻¹ • z) ∈ F} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        ((Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.isClosedMap _
          isClosed_frontier).measurableSet.preimage
          (iso.symm.continuous.measurable.comp (continuous_norm.measurable.inv.smul measurable_id)))
    have hsub_pre : f ⁻¹' {z | x < ‖z‖ ∧ iso.symm (‖z‖⁻¹ • z) ∈ F} ⊆
        (Set.Iic 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ) ∪ (Set.univ ×ˢ F) := by
      intro p hp; by_cases hp1 : 0 < p.1
      · by_cases hp2 : p.2 ∈ Metric.sphere (0 : E) 1
        · refine Or.inr ⟨Set.mem_univ _, ?_⟩
          have hnorm : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp2
          have hfp : ‖f p‖ = p.1 := by simp [f, iso.norm_map, norm_smul, hnorm, abs_of_pos hp1]
          have hunit : iso.symm (‖f p‖⁻¹ • f p) = p.2 := by
            rw [hfp]; change iso.symm (p.1⁻¹ • iso (p.1 • p.2)) = p.2
            rw [← iso.map_smul, iso.symm_apply_apply, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
          simpa [hunit] using hp.2
        · exact Or.inl (Or.inr ⟨Set.mem_univ _, hp2⟩)
      · exact Or.inl (Or.inl ⟨not_lt.mp hp1, Set.mem_univ _⟩)
    change (Measure.map f (ν₁.prod Γ)) _ = 0
    rw [Measure.map_apply hf.measurable hmF]
    exact measure_mono_null hsub_pre (measure_union_null (measure_union_null
      (by rw [Measure.prod_prod, show (Set.Iic (0 : ℝ)) = {r | ¬ (0 < r)} from by ext; simp,
            ae_iff.mp (ae_pos_stableLevyMeasure_one α), zero_mul])
      (by rw [Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]))
      (by rw [Measure.prod_prod, hB, mul_zero]))
  exact measure_mono_null hsub_front
    (measure_union_null (radialLevyMeasure_sphere_eq_zero hΓ x) hnull2)

/-- Polar tail condition deduced from vague convergence away from zero to
`radialLevyMeasure α Γ`. -/
theorem hasMultivariateStableTail_of_tendstoVagueAwayFromZero {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ)
    (hvague : TendstoVagueAwayFromZero
      (fun n : ℕ ↦ (n : ℝ≥0∞) •
        (μ.map ((stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·))))
      (radialLevyMeasure α Γ)) :
    HasMultivariateStableTail μ α Γ := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  let μs := scaledIsoMeasure μ α
  have _ := isProbabilityMeasure_scaledIsoMeasure μ α
  have _ : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • μs n) := fun n ↦ ⟨by simp⟩
  rw [hasMultivariateStableTail_def]; intro x hx B hBm hB
  let A : Set (Euc (Module.finrank ℝ E)) := {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' B}
  have hAm := measurableSet_polarSector_euc (E := E) x hBm
  have hmeas_tend := hvague.tendsto_measureReal (radialLevyMeasure_isLevyMeasure hΓ) hx hAm
    (fun _ hz ↦ hz.1.le) (radialLevyMeasure_frontier_polar_gt_eq_zero (α := α) hΓ hx hB)
  rw [radialLevyMeasure_real_polar_gt hα hΓ hx hBm] at hmeas_tend
  refine hmeas_tend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  change ((n : ℝ≥0∞) • μs n).real A = _
  rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← measureReal_def]
  dsimp only [μs, scaledIsoMeasure]
  rw [map_measureReal_apply (measurable_scaledIsoMap (E := E) α n) hAm,
    preimage_polarSector_euc hn x B]

end Centering

/-! ### Bridge (a): Vague convergence away from zero from polar tail -/

section VagueBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma tendsto_nat_mul_polar_gt {μ : Measure E}
    {α : ℝ} {Γ : Measure E} (htail : HasMultivariateStableTail μ α Γ)
    {x : ℝ} (hx : 0 < x) {B : Set E} (hBm : MeasurableSet B)
    (hB : Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * (μ.map (scaledIsoMap (E := E) α n)).real
          {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ (stdOrthonormalBasis ℝ E).repr '' B})
      atTop (𝓝 (twoSidedStableTailConst α * x ^ (-α) * Γ.real B)) := by
  refine ((hasMultivariateStableTail_iff μ α Γ).mp htail hx hBm hB).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [map_measureReal_apply (measurable_scaledIsoMap (E := E) α n)
    (measurableSet_polarSector_euc (E := E) x hBm), preimage_polarSector_euc hn x B]

private lemma tendsto_nat_mul_polar_ge {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} {Γ : Measure E} (htail : HasMultivariateStableTail μ α Γ)
    {b : ℝ} (hb : 0 < b) {B : Set E} (hBm : MeasurableSet B)
    (hB : Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * (μ.map (scaledIsoMap (E := E) α n)).real
          {z | b ≤ ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ (stdOrthonormalBasis ℝ E).repr '' B})
      atTop (𝓝 (twoSidedStableTailConst α * b ^ (-α) * Γ.real B)) := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  let μs := scaledIsoMeasure μ α
  have _ := isProbabilityMeasure_scaledIsoMeasure μ α
  let L : ℝ → ℝ := fun t ↦ twoSidedStableTailConst α * t ^ (-α) * Γ.real B
  rw [Metric.tendsto_nhds]; intro η hη
  have hcont : ContinuousAt L b :=
    ((continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hb.ne'))).mul
      continuousAt_const)
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (by positivity)
  let b' : ℝ := max (b / 2) (b - δ / 2)
  have hb'0 : 0 < b' := lt_max_of_lt_left (by positivity)
  have hb'b : b' < b := max_lt (by linarith) (by linarith)
  have hL_diff : |L b' - L b| < η / 2 := hδ_lim (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb'b)]; linarith [le_max_right (b / 2) (b - δ / 2)])
  filter_upwards
    [((tendsto_nat_mul_polar_gt htail hb hBm hB).eventually
      (Metric.ball_mem_nhds (L b) (half_pos hη))),
     ((tendsto_nat_mul_polar_gt htail hb'0 hBm hB).eventually
      (Metric.ball_mem_nhds (L b') (half_pos hη)))] with n hn1 hn2
  have hle1 : (n : ℝ) * (μs n).real {z | b < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' B} ≤
      (n : ℝ) * (μs n).real {z | b ≤ ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' B} :=
    mul_le_mul_of_nonneg_left
      (measureReal_mono (fun z hz ↦ ⟨hz.1.le, hz.2⟩) (measure_ne_top _ _)) (Nat.cast_nonneg n)
  have hle2 : (n : ℝ) * (μs n).real {z | b ≤ ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' B} ≤
      (n : ℝ) * (μs n).real {z | b' < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' B} :=
    mul_le_mul_of_nonneg_left
      (measureReal_mono (fun z hz ↦ ⟨hb'b.trans_le hz.1, hz.2⟩) (measure_ne_top _ _))
      (Nat.cast_nonneg n)
  rw [Real.dist_eq] at hn1 hn2 ⊢; rw [abs_lt] at hn1 hn2 hL_diff ⊢
  constructor <;> linarith

private lemma coe_normalize_real {d : ℕ} (ρ : Measure (Euc d)) [IsFiniteMeasure ρ]
    (hpos : 0 < ρ.real Set.univ) (A : Set (Euc d)) :
    (((toFin ρ).normalize : ProbabilityMeasure (Euc d)) A : ℝ) = ρ.real A / ρ.real Set.univ := by
  have hne : toFin ρ ≠ 0 := fun h0 ↦ by
    have heq : ρ = 0 := by simpa using congrArg FiniteMeasure.toMeasure h0
    simp [heq] at hpos
  rw [ProbabilityMeasure.coeFn_def]; dsimp only
  rw [(toFin ρ).toMeasure_normalize_eq_of_ne_zero hne, Measure.coe_nnreal_smul_apply]
  change ((((toFin ρ).mass⁻¹ : ℝ≥0) : ℝ≥0∞) * ρ A).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv]
  change ((toFin ρ).mass : ℝ)⁻¹ * ρ.real A = _; rw [inv_mul_eq_div]; rfl

private lemma integral_normalize_eq {d : ℕ} (ρ : Measure (Euc d)) [IsFiniteMeasure ρ]
    (hpos : 0 < ρ.real Set.univ) (f : BoundedContinuousFunction (Euc d) ℝ) :
    ∫ z, f z ∂ρ = ρ.real Set.univ * ∫ z, f z ∂((toFin ρ).normalize : Measure (Euc d)) := by
  have hne : toFin ρ ≠ 0 := fun h0 ↦ by
    have heq : ρ = 0 := by simpa using congrArg FiniteMeasure.toMeasure h0
    simp [heq] at hpos
  rw [(toFin ρ).toMeasure_normalize_eq_of_ne_zero hne, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.coe_inv, smul_eq_mul, coe_toFin]
  have hm_ne : ((toFin ρ).mass : ℝ) ≠ 0 := hpos.ne'
  rw [show ρ.real Set.univ = ((toFin ρ).mass : ℝ) from rfl, ← mul_assoc,
    mul_inv_cancel₀ hm_ne, one_mul]

/-- Vague convergence away from zero of the rescaled measures `n • μ_n → radialLevyMeasure α Γ`
deduced from `HasMultivariateStableTail μ α Γ`. -/
theorem tendstoVagueAwayFromZero_of_hasMultivariateStableTail {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) (htail : HasMultivariateStableTail μ α Γ) :
    TendstoVagueAwayFromZero
      (fun n : ℕ ↦ (n : ℝ≥0∞) •
        (μ.map ((stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·))))
      (radialLevyMeasure α Γ) := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let μs := scaledIsoMeasure μ α
  have _ := isProbabilityMeasure_scaledIsoMeasure μ α
  have _ : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • μs n) := fun n ↦ ⟨by simp⟩
  have hν_levy : IsLevyMeasure (radialLevyMeasure α Γ) := radialLevyMeasure_isLevyMeasure hΓ
  rw [tendstoVagueAwayFromZero_iff]; intro f ⟨ε, hε, hf⟩
  have hfront_univ : Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹'
      Set.univ)) = 0 := by simp
  by_cases hΓ0 : Γ Set.univ = 0
  · have hΓz : Γ = 0 := Measure.measure_univ_eq_zero.mp hΓ0
    have hν0 : radialLevyMeasure α Γ = 0 := by simp [radialLevyMeasure, hΓz]
    rw [hν0, integral_zero_measure]
    have hlim0 : Tendsto (fun n : ℕ ↦ ‖f‖ * ((n : ℝ) * (μs n).real
        {z | ε / 2 < ‖z‖})) atTop (𝓝 0) := by
      have h0 := tendsto_nat_mul_polar_gt htail (half_pos hε) MeasurableSet.univ (by simp [hΓz])
      have hΓr : Γ.real Set.univ = 0 := by simp [hΓz]
      rw [hΓr, mul_zero] at h0
      have hS_eq : {z : Euc (Module.finrank ℝ E) | ε / 2 < ‖z‖} =
          {z | ε / 2 < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' Set.univ} := by
        ext z; simp [iso.image_eq_preimage_symm]
      have h0' := h0.const_mul ‖f‖
      rw [mul_zero] at h0'
      refine h0'.congr fun n ↦ ?_
      dsimp only [μs]; rw [hS_eq]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hlim0)
    intro n; rw [Real.norm_eq_abs]
    have hm : MeasurableSet {z : Euc (Module.finrank ℝ E) | ε / 2 < ‖z‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    calc |∫ z, f z ∂((n : ℝ≥0∞) • μs n)| ≤ ∫ z, |f z| ∂((n : ℝ≥0∞) • μs n) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, ({z : Euc (Module.finrank ℝ E) | ε / 2 < ‖z‖}.indicator
            (fun _ ↦ ‖f‖) z) ∂((n : ℝ≥0∞) • μs n) := by
          refine integral_mono (f.integrable _).abs ((integrable_const ‖f‖).indicator hm) fun z ↦ ?_
          by_cases hz : ε / 2 < ‖z‖
          · rw [Set.indicator_of_mem hz]; simpa [Real.norm_eq_abs] using f.norm_coe_le_norm z
          · rw [Set.indicator_of_notMem hz, hf z (by linarith [not_lt.mp hz]), abs_zero]
      _ = ‖f‖ * ((n : ℝ) * (μs n).real {z | ε / 2 < ‖z‖}) := by
          rw [integral_indicator hm, setIntegral_const, smul_eq_mul, measureReal_def, smul_apply,
            smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def]; ring
  · have hΓ_pos : 0 < Γ.real Set.univ := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      exact ⟨pos_iff_ne_zero.mpr hΓ0, measure_lt_top _ _⟩
    let r : ℝ := ε / 2; have hr : 0 < r := half_pos hε
    let S : Set (Euc (Module.finrank ℝ E)) := {z | r < ‖z‖}
    have hSo : IsOpen S := isOpen_lt continuous_const continuous_norm
    let μn : ℕ → Measure (Euc (Module.finrank ℝ E)) := fun n ↦ ((n : ℝ≥0∞) • μs n).restrict S
    let νS : Measure (Euc (Module.finrank ℝ E)) := (radialLevyMeasure α Γ).restrict S
    have _ : ∀ n, IsFiniteMeasure (μn n) := fun _ ↦ inferInstance
    have hν_fin : IsFiniteMeasure νS := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (fun (z : Euc (Module.finrank ℝ E)) (hz : z ∈ S) ↦
        (show r < ‖z‖ from hz).le)).trans_lt (hν_levy.measure_norm_ge_lt_top hr)⟩
    have hS_eq : S = {z : Euc (Module.finrank ℝ E) | r < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' Set.univ} := by
      ext z; simp [S, iso.image_eq_preimage_symm]
    have hνS_mass : νS.real Set.univ = twoSidedStableTailConst α * r ^ (-α) * Γ.real Set.univ := by
      rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def, hS_eq]
      exact radialLevyMeasure_real_polar_gt hα hΓ hr MeasurableSet.univ
    have hνS_pos : 0 < νS.real Set.univ := by
      rw [hνS_mass]; have := twoSidedStableTailConst_pos hα; positivity
    have hmass : Tendsto (fun n : ℕ ↦ (μn n).real Set.univ) atTop (𝓝 (νS.real Set.univ)) := by
      rw [hνS_mass]
      refine (tendsto_nat_mul_polar_gt htail hr MeasurableSet.univ hfront_univ).congr fun n ↦ ?_
      dsimp only [μn, μs]; simp_rw [measureReal_def]
      rw [Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, hS_eq]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hmass.eventually (Ioi_mem_nhds hνS_pos))
    let P : ℕ → ProbabilityMeasure (Euc (Module.finrank ℝ E)) :=
      fun k ↦ (toFin (μn (k + N))).normalize
    let Q : ProbabilityMeasure (Euc (Module.finrank ℝ E)) := (toFin νS).normalize
    let ι : Metric.sphere (0 : E) 1 → E := Subtype.val
    let Pcal : Set (Set (Euc (Module.finrank ℝ E))) :=
      {A | A = ∅ ∨ (∃ b : ℝ, 0 < b ∧ b ≤ r ∧ A = {w | ‖w‖ < b}) ∨
        (∃ a b : ℝ, ∃ B : Set E, 0 < a ∧ a < b ∧ IsOpen B ∧ Γ (ι '' frontier (ι ⁻¹' B)) = 0 ∧
          A = {w | a < ‖w‖ ∧ ‖w‖ < b ∧ (‖w‖⁻¹ • w) ∈ iso '' B})}
    have hpolar_open : ∀ {a b : ℝ} {B : Set E}, 0 < a → IsOpen B →
        IsOpen {w : Euc (Module.finrank ℝ E) | a < ‖w‖ ∧ ‖w‖ < b ∧ (‖w‖⁻¹ • w) ∈ iso '' B} := by
      intro a b B ha hBo; rw [isOpen_iff_forall_mem_open]; intro w ⟨hwa, hwb, hwB⟩
      have hU : IsOpen {z : Euc (Module.finrank ℝ E) | a < ‖z‖ ∧ ‖z‖ < b} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hc : ContinuousOn (fun z : Euc (Module.finrank ℝ E) ↦ iso.symm (‖z‖⁻¹ • z))
          {z | a < ‖z‖} := iso.symm.continuous.comp_continuousOn
        ((continuous_norm.continuousOn.inv₀
          fun z hz ↦ (ha.trans (show a < ‖z‖ from hz)).ne').smul continuousOn_id)
      refine ⟨{z | a < ‖z‖ ∧ ‖z‖ < b} ∩ ({z | a < ‖z‖} ∩
          ((fun z ↦ iso.symm (‖z‖⁻¹ • z)) ⁻¹' B)),
        fun z ⟨⟨hza, hzb⟩, _, hzB⟩ ↦ ⟨hza, hzb, _, hzB, iso.apply_symm_apply _⟩,
        hU.inter (hc.isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm) hBo),
        ⟨⟨hwa, hwb⟩, hwa, ?_⟩⟩
      obtain ⟨s, hsB, hseq⟩ := hwB
      change iso.symm (‖w‖⁻¹ • w) ∈ B; rwa [← hseq, iso.symm_apply_apply]
    have hP_pi : IsPiSystem Pcal := by
      rintro A₁ h₁ A₂ h₂ ⟨z₀, hz₁, hz₂⟩
      rcases h₁ with rfl | ⟨b₁, hb₁0, hb₁r, rfl⟩ | ⟨a₁, b₁, B₁, ha₁0, hab₁, hBo₁, hBf₁, rfl⟩
      · exact False.elim hz₁
      · rcases h₂ with rfl | ⟨b₂, hb₂0, hb₂r, rfl⟩ | ⟨a₂, b₂, B₂, ha₂0, hab₂, hBo₂, hBf₂, rfl⟩
        · exact False.elim hz₂
        · exact Or.inr (Or.inl ⟨min b₁ b₂, lt_min hb₁0 hb₂0, (min_le_left _ _).trans hb₁r,
            by ext w; simp [lt_min_iff]⟩)
        · refine Or.inr (Or.inr ⟨a₂, min b₁ b₂, B₂, ha₂0,
            lt_min (hz₂.1.trans (show ‖z₀‖ < b₁ from hz₁)) hab₂, hBo₂, hBf₂, ?_⟩)
          ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, lt_min_iff]; tauto
      · rcases h₂ with rfl | ⟨b₂, hb₂0, hb₂r, rfl⟩ | ⟨a₂, b₂, B₂, ha₂0, hab₂, hBo₂, hBf₂, rfl⟩
        · exact False.elim hz₂
        · refine Or.inr (Or.inr ⟨a₁, min b₁ b₂, B₁, ha₁0,
            lt_min hab₁ (hz₁.1.trans (show ‖z₀‖ < b₂ from hz₂)), hBo₁, hBf₁, ?_⟩)
          ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, lt_min_iff]; tauto
        · refine Or.inr (Or.inr ⟨max a₁ a₂, min b₁ b₂, B₁ ∩ B₂, lt_max_of_lt_left ha₁0,
            lt_min ((max_lt hz₁.1 hz₂.1).trans hz₁.2.1) ((max_lt hz₁.1 hz₂.1).trans hz₂.2.1),
            hBo₁.inter hBo₂, ?_, ?_⟩)
          · have hsub : ι '' frontier (ι ⁻¹' (B₁ ∩ B₂)) ⊆
                (ι '' frontier (ι ⁻¹' B₁)) ∪ (ι '' frontier (ι ⁻¹' B₂)) := by
              rintro _ ⟨s, hs, rfl⟩
              rcases frontier_inter_subset (ι ⁻¹' B₁) (ι ⁻¹' B₂) hs with h | h
              · exact Or.inl ⟨s, h.1, rfl⟩
              · exact Or.inr ⟨s, h.2, rfl⟩
            exact measure_mono_null hsub (measure_union_null hBf₁ hBf₂)
          · ext w
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, max_lt_iff, lt_min_iff,
              Set.image_inter iso.injective]; tauto
    have hP_meas : ∀ A ∈ Pcal, MeasurableSet A := by
      rintro A (rfl | ⟨b, _, _, rfl⟩ | ⟨a, b, B, ha, _, hBo, _, rfl⟩)
      · exact MeasurableSet.empty
      · exact (isOpen_lt continuous_norm continuous_const).measurableSet
      · exact (hpolar_open ha hBo).measurableSet
    have hP_nbhd : ∀ U : Set (Euc (Module.finrank ℝ E)), IsOpen U → ∀ z ∈ U,
        ∃ A ∈ Pcal, A ∈ 𝓝 z ∧ A ⊆ U := by
      intro U hU z hzU
      obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.mp hU z hzU
      by_cases hz0 : z = 0
      · subst hz0
        refine ⟨{w | ‖w‖ < min r η}, Or.inr (Or.inl ⟨min r η, lt_min hr hη, min_le_left _ _, rfl⟩),
          (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using lt_min hr hη),
          fun w hw ↦ hηU (by simpa [Metric.mem_ball, dist_zero_right] using
            (Set.mem_ofPred_eq.mp hw).trans_le (min_le_right _ _))⟩
      · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        let δ₁ := min (‖z‖ / 2) (η / 3)
        have hδ₁ : 0 < δ₁ := lt_min (half_pos hzn) (by positivity)
        let a := ‖z‖ - δ₁; let b := ‖z‖ + δ₁
        have ha : 0 < a := by linarith [min_le_left (‖z‖ / 2) (η / 3)]
        let s₀ : E := iso.symm (‖z‖⁻¹ • z)
        have hs₀ : ‖s₀‖ = 1 := by simp [s₀, norm_smul, inv_mul_cancel₀ hzn.ne']
        obtain ⟨ρ, hρ1, hρ_null⟩ := exists_sphere_null Γ s₀
          (by positivity : 0 < η / (3 * (‖z‖ + δ₁)))
        have hfront_B : ι '' frontier (ι ⁻¹' Metric.ball s₀ ρ) ⊆ Metric.sphere s₀ ρ := by
          rintro _ ⟨s, hs, rfl⟩
          exact Metric.frontier_ball_subset_sphere
            ⟨continuous_subtypeVal.closure_preimage_subset _ hs.1, fun hint ↦ hs.2
              (preimage_interior_subset_interior_preimage continuous_subtypeVal hint)⟩
        refine ⟨{w | a < ‖w‖ ∧ ‖w‖ < b ∧ (‖w‖⁻¹ • w) ∈ iso '' Metric.ball s₀ ρ},
          Or.inr (Or.inr ⟨a, b, Metric.ball s₀ ρ, ha, by linarith, Metric.isOpen_ball,
            measure_mono_null hfront_B hρ_null, rfl⟩),
          (hpolar_open ha Metric.isOpen_ball).mem_nhds ⟨by linarith, by linarith, s₀,
            Metric.mem_ball_self hρ1.1, by simp [s₀]⟩, fun w ⟨hwa, hwb, s, hsB, hseq⟩ ↦ hηU ?_⟩
        have hw0 : w ≠ 0 := norm_pos_iff.mp (ha.trans hwa)
        have hsw : w = ‖w‖ • iso s := by
          rw [hseq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul]
        have hzs : z = ‖z‖ • iso s₀ := by simp [s₀, smul_smul, mul_inv_cancel₀ hzn.ne']
        have hds : ‖iso s - iso s₀‖ < ρ := by
          rw [← iso.map_sub, iso.norm_map]; simpa [Metric.mem_ball, dist_eq_norm] using hsB
        have hiso : ‖iso s₀‖ = 1 := by simpa [iso.norm_map] using hs₀
        have hdiff_wz : w - z = ‖w‖ • (iso s - iso s₀) + (‖w‖ - ‖z‖) • iso s₀ := by
          conv_lhs => rw [hsw, hzs]
          rw [smul_sub, sub_smul]; abel
        have hnorm_lt : ‖w - z‖ < η := calc
          ‖w - z‖ = ‖‖w‖ • (iso s - iso s₀) + (‖w‖ - ‖z‖) • iso s₀‖ := by rw [hdiff_wz]
          _ ≤ ‖‖w‖ • (iso s - iso s₀)‖ + ‖(‖w‖ - ‖z‖) • iso s₀‖ := norm_add_le _ _
          _ = ‖w‖ * ‖iso s - iso s₀‖ + |‖w‖ - ‖z‖| := by simp [norm_smul, hiso]
          _ < (‖z‖ + δ₁) * ρ + δ₁ := add_lt_add
              (mul_lt_mul' hwb.le hds (norm_nonneg _) (by positivity))
              (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
          _ < (‖z‖ + δ₁) * (η / (3 * (‖z‖ + δ₁))) + η / 3 := add_lt_add_of_lt_of_le
              (mul_lt_mul_of_pos_left hρ1.2 (by positivity)) (min_le_right _ _)
          _ = 2 * η / 3 := by
              have hne : ‖z‖ + δ₁ ≠ 0 := by positivity
              field_simp [hne]; ring
          _ < η := by linarith
        simpa [Metric.mem_ball, dist_eq_norm] using hnorm_lt
    have hP_tend : ∀ A ∈ Pcal, Tendsto (fun k ↦ P k A) atTop (𝓝 (Q A)) := by
      intro A hA
      have hrealA : Tendsto (fun n ↦ (μn n).real A) atTop (𝓝 (νS.real A)) := by
        rcases hA with rfl | ⟨b, hb0, hbr, rfl⟩ | ⟨a, b, B, ha0, hab, hBo, hBf, rfl⟩
        · simp
        · have hemp : {w : Euc (Module.finrank ℝ E) | ‖w‖ < b} ∩ S = ∅ := by
            ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and, not_lt, S]; exact fun hw ↦ hw.le.trans hbr
          simp [μn, νS, measureReal_def, Measure.restrict_apply
            (isOpen_lt continuous_norm continuous_const).measurableSet, hemp]
        · have hAm := (hpolar_open (b := b) ha0 hBo).measurableSet
          by_cases hba : b ≤ max a r
          · have hemp : {w : Euc (Module.finrank ℝ E) |
                a < ‖w‖ ∧ ‖w‖ < b ∧ (‖w‖⁻¹ • w) ∈ iso '' B} ∩ S = ∅ := by
              ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_and, not_lt, S]
              rintro ⟨h1, h2, _⟩
              exact ((lt_max_iff.mp (h2.trans_le hba)).resolve_left h1.not_gt).le
            have hzero : ∀ (ρ : Measure (Euc (Module.finrank ℝ E))), (ρ.restrict S).real
                {w | a < ‖w‖ ∧ ‖w‖ < b ∧ (‖w‖⁻¹ • w) ∈ iso '' B} = 0 := fun ρ ↦ by
              rw [measureReal_def, Measure.restrict_apply hAm, hemp]; simp
            rw [show (fun n ↦ (μn n).real
                {w | a < ‖w‖ ∧ ‖w‖ < b ∧ (‖w‖⁻¹ • w) ∈ iso '' B}) = fun _ ↦ 0 from
                funext fun n ↦ hzero ((n : ℝ≥0∞) • μs n),
              hzero (radialLevyMeasure α Γ)]; exact tendsto_const_nhds
          · have hab' : max a r < b := not_le.mp hba
            let a' := max a r; have ha' : 0 < a' := lt_max_of_lt_left ha0
            let S₁ : Set (Euc (Module.finrank ℝ E)) :=
              {w | a' < ‖w‖ ∧ (‖w‖⁻¹ • w) ∈ iso '' B}
            let S₂ : Set (Euc (Module.finrank ℝ E)) :=
              {w | b ≤ ‖w‖ ∧ (‖w‖⁻¹ • w) ∈ iso '' B}
            have hS₂_sub : S₂ ⊆ S₁ := fun w hw ↦ ⟨hab'.trans_le hw.1, hw.2⟩
            have hS₂m : MeasurableSet S₂ :=
              (isClosed_le continuous_const continuous_norm).measurableSet.inter
                ((measurableSet_iso_image (E := E) hBo.measurableSet).preimage
                  (continuous_norm.measurable.inv.smul measurable_id))
            have hdiff : {w : Euc (Module.finrank ℝ E) |
                a < ‖w‖ ∧ ‖w‖ < b ∧ (‖w‖⁻¹ • w) ∈ iso '' B} ∩ S = S₁ \ S₂ := by
              ext w; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, S, S₁, S₂,
                a', max_lt_iff, not_and']
              exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨⟨⟨h1, h4⟩, h3⟩, fun _ ↦ h2.not_ge⟩,
                fun ⟨⟨⟨h1, h4⟩, h3⟩, h2⟩ ↦ ⟨⟨h1, lt_of_not_ge (h2 h3), h3⟩, h4⟩⟩
            have hν₁_fin : radialLevyMeasure α Γ S₁ ≠ ⊤ :=
              ((measure_mono fun (w : Euc (Module.finrank ℝ E)) (hw : w ∈ S₁) ↦
                hw.1.le).trans_lt (hν_levy.measure_norm_ge_lt_top ha')).ne
            have hν_eq : νS.real {w | a < ‖w‖ ∧ ‖w‖ < b ∧ (‖w‖⁻¹ • w) ∈ iso '' B} =
                twoSidedStableTailConst α * a' ^ (-α) * Γ.real B -
                  twoSidedStableTailConst α * b ^ (-α) * Γ.real B := by
              rw [measureReal_def, Measure.restrict_apply hAm, hdiff, measure_sdiff hS₂_sub
                hS₂m.nullMeasurableSet (ne_top_of_le_ne_top hν₁_fin (measure_mono hS₂_sub)),
                ENNReal.toReal_sub_of_le (measure_mono hS₂_sub) hν₁_fin, ← measureReal_def,
                ← measureReal_def, radialLevyMeasure_real_polar_gt hα hΓ ha' hBo.measurableSet]
              have hae_sph : ∀ᵐ w ∂(radialLevyMeasure α Γ), ‖w‖ ≠ b := by
                rw [ae_iff]; simpa using radialLevyMeasure_sphere_eq_zero (α := α) hΓ b
              have hS₂_eq : (radialLevyMeasure α Γ).real S₂ =
                  (radialLevyMeasure α Γ).real {w | b < ‖w‖ ∧ (‖w‖⁻¹ • w) ∈ iso '' B} := by
                rw [measureReal_def, measureReal_def]; congr 1
                refine measure_congr ?_
                filter_upwards [hae_sph] with w hw
                simp only [Set.mem_ofPred_eq, S₂]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hw), h2⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
              rw [hS₂_eq, radialLevyMeasure_real_polar_gt hα hΓ (ha'.trans hab') hBo.measurableSet]
            rw [hν_eq]
            refine ((tendsto_nat_mul_polar_gt htail ha' hBo.measurableSet hBf).sub
              (tendsto_nat_mul_polar_ge htail (ha'.trans hab') hBo.measurableSet hBf)).congr
              fun n ↦ Eq.symm ?_
            dsimp only [μn]; rw [measureReal_def, Measure.restrict_apply hAm, hdiff,
              measure_sdiff hS₂_sub hS₂m.nullMeasurableSet (measure_ne_top _ _),
              ENNReal.toReal_sub_of_le (measure_mono hS₂_sub) (measure_ne_top _ _),
              smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul,
              ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def]
      rw [← NNReal.tendsto_coe]
      have hP_val : ∀ k, ((P k A : ℝ≥0) : ℝ) = (μn (k + N)).real A / (μn (k + N)).real Set.univ :=
        fun k ↦ coe_normalize_real (μn (k + N)) (hN _ (Nat.le_add_left N _)) A
      have hQ_val : ((Q A : ℝ≥0) : ℝ) = νS.real A / νS.real Set.univ :=
        coe_normalize_real νS hνS_pos A
      simp_rw [hP_val, hQ_val]
      exact (hrealA.comp (tendsto_add_atTop_nat N)).div
        (hmass.comp (tendsto_add_atTop_nat N)) hνS_pos.ne'
    have hint_norm : Tendsto (fun k ↦ ∫ z, f z ∂(P k : Measure (Euc (Module.finrank ℝ E))))
        atTop (𝓝 (∫ z, f z ∂(Q : Measure (Euc (Module.finrank ℝ E))))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
        (hP_pi.tendsto_probabilityMeasure_of_tendsto_of_mem hP_meas hP_nbhd hP_tend) f
    have hint_res : Tendsto (fun k ↦ ∫ z, f z ∂μn (k + N)) atTop (𝓝 (∫ z, f z ∂νS)) := by
      rw [integral_normalize_eq νS hνS_pos f]
      refine ((hmass.comp (tendsto_add_atTop_nat N)).mul hint_norm).congr fun k ↦ ?_
      exact (integral_normalize_eq (μn (k + N)) (hN _ (Nat.le_add_left N _)) f).symm
    have hdrop : ∀ (ρ : Measure (Euc (Module.finrank ℝ E))),
        ∫ z, f z ∂(ρ.restrict S) = ∫ z, f z ∂ρ := fun ρ ↦ by
      rw [← integral_indicator hSo.measurableSet]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ S
        · rw [Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz, hf z (by
            have hzr : ‖z‖ ≤ r := not_lt.mp (show ¬ r < ‖z‖ from hz)
            dsimp only [r] at hzr; linarith)])
    simp_rw [μn, νS, hdrop] at hint_res
    rwa [← tendsto_add_atTop_iff_nat N]

end VagueBridge

/-! ### Truncated moments and uniform tail bounds -/

section TailBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Uniform power-law tail bound `r ^ α * μ.real {y | r < ‖y‖} ≤ M` for all `r > 0`
deduced from `HasMultivariateStableTail μ α Γ`. -/
theorem tail_rpow_le_of_hasMultivariateStableTail {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (htail : HasMultivariateStableTail μ α Γ) :
    ∃ M > 0, ∀ r > 0, r ^ α * μ.real {y : E | r < ‖y‖} ≤ M := by
  have := hΓ.isFiniteMeasure
  have ht := tendsto_rpow_mul_norm_gt_inter_of_discrete hα htail MeasurableSet.univ (by simp)
  let L := twoSidedStableTailConst α * Γ.real Set.univ
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds (lt_add_one L)))
  let R := max R₀ 1; have hR : 1 ≤ R := le_max_right R₀ 1
  refine ⟨max (L + 1) (R ^ α) + 1, by positivity, fun r hr ↦ ?_⟩
  by_cases hrr : R ≤ r
  · have h := (hR₀ r ((le_max_left R₀ 1).trans hrr)).le
    simpa [Set.mem_univ] using h.trans (le_trans (le_max_left _ _) (by linarith))
  · have hlt : r < R := not_le.mp hrr
    calc r ^ α * μ.real {y | r < ‖y‖} ≤ R ^ α * 1 :=
          mul_le_mul (Real.rpow_le_rpow hr.le hlt.le hα.le) measureReal_le_one
            measureReal_nonneg (by positivity)
      _ ≤ max (L + 1) (R ^ α) + 1 := by linarith [le_max_right (L + 1) (R ^ α)]

end TailBound

section AttractionMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform rowwise tail bound `(n : ℝ) * μ_n.real {z | t < ‖z‖} ≤ M * t ^ (-α)` for all `n` and
`t > 0` from a uniform radial tail bound `r ^ α * μ.real {y | r < ‖y‖} ≤ M`. -/
theorem nat_mul_norm_gt_le_of_tail {μ : Measure E}
    {α : ℝ} (hα : 0 < α) {M : ℝ} (hM : 0 < M)
    (hbd : ∀ r > 0, r ^ α * μ.real {y : E | r < ‖y‖} ≤ M) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (n : ℝ) *
        (μ.map ((stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·))).real
          {z | t < ‖z‖} ≤
      M * t ^ (-α) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]; positivity
  · let iso := (stdOrthonormalBasis ℝ E).repr
    have hS : {z : Euc (Module.finrank ℝ E) | t < ‖z‖} =
        {z | t < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' Set.univ} := by
      ext z; simp [iso.image_eq_preimage_symm]
    rw [hS, map_measureReal_apply (measurable_scaledIsoMap (E := E) α n)
      (measurableSet_polarSector_euc (E := E) t MeasurableSet.univ),
      preimage_polarSector_euc hn t Set.univ]
    simp only [Set.mem_univ, and_true]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let r := (n : ℝ) ^ (1 / α) * t
    have hr : 0 < r := mul_pos (Real.rpow_pos_of_pos hn_pos _) ht
    have hr_pow : r ^ α = (n : ℝ) * t ^ α := by
      rw [Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) ht.le,
        ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hpow_t : t ^ α * t ^ (-α) = 1 := by
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    calc (n : ℝ) * μ.real {y : E | (n : ℝ) ^ (1 / α) * t < ‖y‖}
        = (n : ℝ) * (μ.real {y : E | (n : ℝ) ^ (1 / α) * t < ‖y‖} * (t ^ α * t ^ (-α))) := by
            rw [hpow_t, mul_one]
      _ = ((n : ℝ) * t ^ α * μ.real {y : E | (n : ℝ) ^ (1 / α) * t < ‖y‖}) * t ^ (-α) := by ring
      _ = (r ^ α * μ.real {y : E | r < ‖y‖}) * t ^ (-α) := by rw [hr_pow]
      _ ≤ M * t ^ (-α) := mul_le_mul_of_nonneg_right (hbd r hr) (Real.rpow_nonneg ht.le _)

private lemma nat_mul_norm_gt_ennreal_le {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {M : ℝ} (hM : 0 < M)
    (hbd : ∀ r > 0, r ^ α * μ.real {y : E | r < ‖y‖} ≤ M) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (n : ℝ≥0∞) * (μ.map (scaledIsoMap (E := E) α n)) {z | t < ‖z‖} ≤
      ENNReal.ofReal (M * t ^ (-α)) := by
  let μs := μ.map (scaledIsoMap (E := E) α n)
  have _ : IsProbabilityMeasure μs :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaledIsoMap (E := E) α n).aemeasurable).mpr
      inferInstance
  have hmul : (n : ℝ≥0∞) * μs {z | t < ‖z‖} =
      ENNReal.ofReal ((n : ℝ) * μs.real {z | t < ‖z‖}) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hmul.symm ▸ ENNReal.ofReal_le_ofReal (nat_mul_norm_gt_le_of_tail hα hM hbd n ht)

/-- Uniform small-ball truncated second-moment bound for `α ∈ (0, 2)`:
`n * ∫_{\|z\| < δ} ‖z‖^2 dμ_n ≤ (M / (1 - α / 2)) * δ^(2 - α)`. -/
theorem nat_mul_setIntegral_norm_sq_ball_le {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {M : ℝ} (hM : 0 < M)
    (hbd : ∀ r > 0, r ^ α * μ.real {y : E | r < ‖y‖} ≤ M) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ) * ∫ z in {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | ‖z‖ < δ}, ‖z‖ ^ 2
        ∂(μ.map ((stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·))) ≤
      (M / (1 - α / 2)) * δ ^ (2 - α) := by
  let μs := μ.map (scaledIsoMap (E := E) α n)
  have _ : IsProbabilityMeasure μs :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaledIsoMap (E := E) α n).aemeasurable).mpr
      inferInstance
  have hm : MeasurableSet {z : Euc (Module.finrank ℝ E) | ‖z‖ < δ} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  let g : Euc (Module.finrank ℝ E) → ℝ := fun z ↦ if ‖z‖ < δ then ‖z‖ ^ 2 else 0
  have hg_m : Measurable g := Measurable.ite hm (continuous_norm.pow 2).measurable measurable_const
  have hg_nn : 0 ≤ᵐ[μs] g := ae_of_all _ fun z ↦ by dsimp [g]; split_ifs <;> positivity
  have hg_int : Integrable g μs := (integrable_const (δ ^ 2)).mono' hg_m.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      dsimp [g]; split_ifs with hz
      · rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [norm_nonneg z]) hz.le
      · rw [abs_zero]; positivity)
  have heq : ∫ z in {z | ‖z‖ < δ}, ‖z‖ ^ 2 ∂μs = ∫ z, g z ∂μs := by
    rw [← integral_indicator hm]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp [g]; by_cases hz : ‖z‖ < δ <;> simp [hz]
  have hden : 0 < 1 - α / 2 := by linarith [hα.2]
  have hlt : (n : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (g z) ∂μs ≤
      ENNReal.ofReal ((M / (1 - α / 2)) * δ ^ (2 - α)) := by
    rw [lintegral_eq_lintegral_meas_lt μs hg_nn hg_m.aemeasurable,
      ← lintegral_const_mul' (n : ℝ≥0∞) _ (ENNReal.natCast_ne_top n)]
    have hstep : ∫⁻ t in Set.Ioi (0 : ℝ), (n : ℝ≥0∞) * μs {z | t < g z} ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) (δ ^ 2), ENNReal.ofReal (M * t ^ (-α / 2)) := by
      have hsub_le : ∫⁻ t in Set.Ioi (0 : ℝ), (n : ℝ≥0∞) * μs {z | t < g z} ≤
          ∫⁻ t in Set.Ioi (0 : ℝ),
            (Set.Ioo (0 : ℝ) (δ ^ 2)).indicator (fun t ↦ ENNReal.ofReal (M * t ^ (-α / 2))) t := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht0 ↦ ?_
        have ht_pos : 0 < t := Set.mem_Ioi.mp ht0
        by_cases ht : t < δ ^ 2
        · rw [Set.indicator_of_mem (⟨ht_pos, ht⟩ : t ∈ Set.Ioo 0 (δ ^ 2))]
          have hsub : {z | t < g z} ⊆ {z | Real.sqrt t < ‖z‖} := fun z hz ↦ by
            dsimp [g] at hz; split_ifs at hz with hzδ
            · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z)
                (sq_pos_iff.mp (lt_trans ht_pos (by simpa using hz))).symm
              exact (Real.sqrt_lt' hz_pos).mpr hz
            · linarith
          calc (n : ℝ≥0∞) * μs {z | t < g z}
                ≤ (n : ℝ≥0∞) * μs {z | Real.sqrt t < ‖z‖} :=
                  mul_le_mul_right (measure_mono hsub) _
            _ ≤ ENNReal.ofReal (M * (Real.sqrt t) ^ (-α)) :=
                  nat_mul_norm_gt_ennreal_le hα.1 hM hbd n (Real.sqrt_pos.mpr ht_pos)
            _ = ENNReal.ofReal (M * t ^ (-α / 2)) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; ring_nf
        · have hemp : {z | t < g z} = ∅ := by
            ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
            dsimp [g]; split_ifs with hzδ
            · exact (sq_lt_sq' (by linarith [norm_nonneg z]) hzδ).le.trans (not_lt.mp ht)
            · exact ht_pos.le
          rw [Set.indicator_of_notMem (fun (h : t ∈ Set.Ioo 0 (δ ^ 2)) ↦ ht h.2), hemp,
            measure_empty, mul_zero]
      refine hsub_le.trans_eq ?_
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    refine hstep.trans_eq ?_
    have hf_int : IntegrableOn (fun t : ℝ ↦ M * t ^ (-α / 2)) (Set.Ioo 0 (δ ^ 2)) :=
      ((intervalIntegral.intervalIntegrable_rpow'
        (by linarith [hα.2] : -1 < -α / 2)).1.mono_set Set.Ioo_subset_Ioc_self).const_mul M
    have hf_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) (δ ^ 2))),
        0 ≤ M * t ^ (-α / 2) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        mul_nonneg hM.le (Real.rpow_nonneg ht.1.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sq_nonneg δ),
      intervalIntegral.integral_const_mul,
      _root_.integral_rpow (Or.inl (by linarith [hα.2] : -1 < -α / 2)),
      Real.zero_rpow (by linarith [hα.2] : -α / 2 + 1 ≠ 0), sub_zero]
    have hpow : (δ ^ 2) ^ (-α / 2 + 1) = δ ^ (2 - α) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]; ring_nf
    rw [hpow, show -α / 2 + 1 = 1 - α / 2 by ring]; ring_nf
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn),
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hM.le hden.le)
      (Real.rpow_nonneg hδ.le _))] at hreal
  rw [← heq] at hreal
  exact hreal

/-- Uniform small-ball truncated first-moment bound for `α ∈ (0, 1)`:
`n * ∫_{\|z\| < δ} ‖z‖ dμ_n ≤ (M / (1 - α)) * δ^(1 - α)`. -/
theorem nat_mul_setIntegral_norm_ball_le {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {M : ℝ} (hM : 0 < M)
    (hbd : ∀ r > 0, r ^ α * μ.real {y : E | r < ‖y‖} ≤ M) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ) * ∫ z in {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | ‖z‖ < δ}, ‖z‖
        ∂(μ.map ((stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·))) ≤
      (M / (1 - α)) * δ ^ (1 - α) := by
  let μs := μ.map (scaledIsoMap (E := E) α n)
  have _ : IsProbabilityMeasure μs :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaledIsoMap (E := E) α n).aemeasurable).mpr
      inferInstance
  have hm : MeasurableSet {z : Euc (Module.finrank ℝ E) | ‖z‖ < δ} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  let g : Euc (Module.finrank ℝ E) → ℝ := fun z ↦ if ‖z‖ < δ then ‖z‖ else 0
  have hg_m : Measurable g := Measurable.ite hm continuous_norm.measurable measurable_const
  have hg_nn : 0 ≤ᵐ[μs] g := ae_of_all _ fun z ↦ by dsimp [g]; split_ifs <;> positivity
  have hg_int : Integrable g μs := (integrable_const δ).mono' hg_m.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      dsimp [g]; split_ifs with hz
      · rw [abs_of_nonneg (norm_nonneg _)]; exact hz.le
      · rw [abs_zero]; exact hδ.le)
  have heq : ∫ z in {z | ‖z‖ < δ}, ‖z‖ ∂μs = ∫ z, g z ∂μs := by
    rw [← integral_indicator hm]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp [g]; by_cases hz : ‖z‖ < δ <;> simp [hz]
  have hden : 0 < 1 - α := by linarith [hα.2]
  have hlt : (n : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (g z) ∂μs ≤
      ENNReal.ofReal ((M / (1 - α)) * δ ^ (1 - α)) := by
    rw [lintegral_eq_lintegral_meas_lt μs hg_nn hg_m.aemeasurable,
      ← lintegral_const_mul' (n : ℝ≥0∞) _ (ENNReal.natCast_ne_top n)]
    have hstep : ∫⁻ t in Set.Ioi (0 : ℝ), (n : ℝ≥0∞) * μs {z | t < g z} ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (M * t ^ (-α)) := by
      have hsub_le : ∫⁻ t in Set.Ioi (0 : ℝ), (n : ℝ≥0∞) * μs {z | t < g z} ≤
          ∫⁻ t in Set.Ioi (0 : ℝ),
            (Set.Ioo (0 : ℝ) δ).indicator (fun t ↦ ENNReal.ofReal (M * t ^ (-α))) t := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht0 ↦ ?_
        have ht_pos : 0 < t := Set.mem_Ioi.mp ht0
        by_cases ht : t < δ
        · rw [Set.indicator_of_mem (⟨ht_pos, ht⟩ : t ∈ Set.Ioo 0 δ)]
          have hsub : {z | t < g z} ⊆ {z | t < ‖z‖} := fun z hz ↦ by
            dsimp [g] at hz; split_ifs at hz
            · exact hz
            · linarith
          exact (mul_le_mul_right (measure_mono hsub) _).trans
            (nat_mul_norm_gt_ennreal_le hα.1 hM hbd n ht_pos)
        · have hemp : {z | t < g z} = ∅ := by
            ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
            dsimp [g]; split_ifs with hzδ
            · exact hzδ.le.trans (not_lt.mp ht)
            · exact ht_pos.le
          rw [Set.indicator_of_notMem (fun (h : t ∈ Set.Ioo 0 δ) ↦ ht h.2), hemp,
            measure_empty, mul_zero]
      refine hsub_le.trans_eq ?_
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    refine hstep.trans_eq ?_
    have hf_int : IntegrableOn (fun t : ℝ ↦ M * t ^ (-α)) (Set.Ioo 0 δ) :=
      ((intervalIntegral.intervalIntegrable_rpow'
        (by linarith [hα.2] : -1 < -α)).1.mono_set Set.Ioo_subset_Ioc_self).const_mul M
    have hf_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) δ)), 0 ≤ M * t ^ (-α) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        mul_nonneg hM.le (Real.rpow_nonneg ht.1.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
      intervalIntegral.integral_const_mul,
      _root_.integral_rpow (Or.inl (by linarith [hα.2] : -1 < -α)),
      Real.zero_rpow (by linarith [hα.2] : -α + 1 ≠ 0), sub_zero]
    rw [show -α + 1 = 1 - α by ring]; ring_nf
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn),
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hM.le hden.le)
      (Real.rpow_nonneg hδ.le _))] at hreal
  rw [← heq] at hreal
  exact hreal

/-- Uniform outer-ball first-moment bound for `α ∈ (1, 2)` and `R ≥ 1`:
`n * ∫_{R ≤ ‖z‖} ‖z‖ dμ_n ≤ M * (2^α + (α - 1)⁻¹) * R^(1 - α)`. -/
theorem nat_mul_setIntegral_norm_ge_le {μ : Measure E} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo 1 2) {M : ℝ} (hM : 0 < M)
    (hbd : ∀ r > 0, r ^ α * μ.real {y : E | r < ‖y‖} ≤ M) (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    (n : ℝ) * ∫ z in {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | R ≤ ‖z‖}, ‖z‖
        ∂(μ.map ((stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·))) ≤
      M * (2 ^ α + (α - 1)⁻¹) * R ^ (1 - α) := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  let μs := μ.map (scaledIsoMap (E := E) α n)
  have _ : IsProbabilityMeasure μs :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaledIsoMap (E := E) α n).aemeasurable).mpr
      inferInstance
  have hnorm_int : Integrable (norm : Euc (Module.finrank ℝ E) → ℝ) μs := by
    refine (integrable_map_measure continuous_norm.aestronglyMeasurable
      (measurable_scaledIsoMap (E := E) α n).aemeasurable).mpr ?_
    refine (hint.norm.const_mul ((n : ℝ) ^ (-(1 / α)))).congr (ae_of_all _ fun y ↦ ?_)
    dsimp [scaledIsoMap, Function.comp_def]
    rw [iso.norm_map, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have hm : MeasurableSet {z : Euc (Module.finrank ℝ E) | R ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  let g : Euc (Module.finrank ℝ E) → ℝ := fun z ↦ if R ≤ ‖z‖ then ‖z‖ else 0
  have hg_m : Measurable g := Measurable.ite hm continuous_norm.measurable measurable_const
  have hg_nn : 0 ≤ᵐ[μs] g := ae_of_all _ fun z ↦ by dsimp [g]; split_ifs <;> positivity
  have hg_int : Integrable g μs := hnorm_int.mono' hg_m.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by dsimp [g]; split_ifs <;> simp [norm_nonneg])
  have heq : ∫ z in {z | R ≤ ‖z‖}, ‖z‖ ∂μs = ∫ z, g z ∂μs := by
    rw [← integral_indicator hm]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp [g]; by_cases hz : R ≤ ‖z‖ <;> simp [hz]
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hlt : (n : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (g z) ∂μs ≤
      ENNReal.ofReal (M * (2 ^ α + (α - 1)⁻¹) * R ^ (1 - α)) := by
    rw [lintegral_eq_lintegral_meas_lt μs hg_nn hg_m.aemeasurable,
      ← lintegral_const_mul' (n : ℝ≥0∞) _ (ENNReal.natCast_ne_top n)]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 R ∪ Set.Ici R := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun ht ↦ (lt_or_ge t R).imp (fun h ↦ ⟨ht, h⟩) id,
        fun h ↦ h.elim And.left (fun h ↦ lt_of_lt_of_le (by linarith) h)⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) R) (Set.Ici R) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ h1.2.not_ge h2
    rw [hsplit, Measure.restrict_union hdisj measurableSet_Ici, lintegral_add_measure,
      Measure.restrict_congr_set (Ioi_ae_eq_Ici.symm)]
    have h1 : ∫⁻ t in Set.Ioo (0 : ℝ) R, (n : ℝ≥0∞) * μs {z | t < g z} ≤
        ENNReal.ofReal (R * (M * (R / 2) ^ (-α))) := by
      have hsub_le : ∫⁻ t in Set.Ioo (0 : ℝ) R, (n : ℝ≥0∞) * μs {z | t < g z} ≤
          ∫⁻ _ in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (M * (R / 2) ^ (-α)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        have hsub : {z | t < g z} ⊆ {z | R / 2 < ‖z‖} := fun z hz ↦ by
          dsimp [g] at hz; split_ifs at hz with hzR
          · exact (by linarith [hR0] : R / 2 < R).trans_le hzR
          · exact (not_lt.mpr ht.1.le hz).elim
        exact (mul_le_mul_right (measure_mono hsub) _).trans
          (nat_mul_norm_gt_ennreal_le hα0 hM hbd n (by positivity))
      refine hsub_le.trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      ring_nf
    have h2 : ∫⁻ t in Set.Ioi R, (n : ℝ≥0∞) * μs {z | t < g z} ≤
        ENNReal.ofReal (M * (R ^ (1 - α) / (α - 1))) := by
      have hsub_le : ∫⁻ t in Set.Ioi R, (n : ℝ≥0∞) * μs {z | t < g z} ≤
          ∫⁻ t in Set.Ioi R, ENNReal.ofReal (M * t ^ (-α)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        have hsub : {z | t < g z} ⊆ {z | t < ‖z‖} := fun z hz ↦ by
          dsimp [g] at hz; split_ifs at hz
          · exact hz
          · linarith [Set.mem_Ioi.mp ht, hR]
        exact (mul_le_mul_right (measure_mono hsub) _).trans
          (nat_mul_norm_gt_ennreal_le hα0 hM hbd n (by linarith [Set.mem_Ioi.mp ht]))
      refine hsub_le.trans_eq ?_
      have hf2 : IntegrableOn (fun t : ℝ ↦ M * t ^ (-α)) (Set.Ioi R) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith [hα.1] : -α < -1) hR0).const_mul M
      have hf2_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioi R)), 0 ≤ M * t ^ (-α) :=
        (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          mul_nonneg hM.le (Real.rpow_nonneg (hR0.trans (Set.mem_Ioi.mp ht)).le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hf2 hf2_nn,
        integral_const_mul, integral_Ioi_rpow_of_lt (by linarith [hα.1] : -α < -1) hR0]
      congr 1
      rw [show -α + 1 = 1 - α by ring]
      field_simp [hα1.ne', (by linarith : 1 - α ≠ 0)]
      ring
    refine (add_le_add h1 h2).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [Real.div_rpow (by linarith) zero_le_two, Real.rpow_neg (by linarith),
      Real.rpow_neg zero_le_two, div_eq_mul_inv, inv_inv]
    have hR1 : R * (R ^ α)⁻¹ = R ^ (1 - α) := by
      rw [Real.rpow_sub hR0, Real.rpow_one, div_eq_mul_inv]
    calc R * (M * ((R ^ α)⁻¹ * 2 ^ α)) + M * (R ^ (1 - α) / (α - 1))
          = M * (2 ^ α * (R * (R ^ α)⁻¹)) + M * (R ^ (1 - α) * (α - 1)⁻¹) := by ring
      _ = M * (2 ^ α + (α - 1)⁻¹) * R ^ (1 - α) := by rw [hR1]; ring
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hM.le (by positivity))
      (Real.rpow_nonneg hR0.le _))] at hreal
  rw [← heq] at hreal
  exact hreal

end AttractionMoments

end ProbabilityTheory

end
