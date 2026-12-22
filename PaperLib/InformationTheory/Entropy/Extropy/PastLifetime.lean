module

public import PaperLib.InformationTheory.Entropy.Extropy.Basic
public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Statistics.Survival.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Quantile

/-!
# Past and Residual Extropy on the Real Line

This module develops dynamic extropy measures for conditional lifetime distributions on `ℝ`:

- `PaperLib.InformationTheory.pastLifetimeMeasure`: the reversed residual lifetime law
  $(t - X \mid X < t)$;
- `PaperLib.InformationTheory.residualLifetimeMeasure`: the residual lifetime law
  $(X - t \mid X > t)$;
- `PaperLib.InformationTheory.pastExtropy` and `PaperLib.InformationTheory.residualExtropy`:
  Lebesgue extropy of the past and residual lifetime laws;
- `PaperLib.InformationTheory.reversedHazardRate`: the reversed hazard rate
  $\tau(t) = f(t) / F(t)$.

It proves general Radon--Nikodym and Lebesgue-density integral formulas, limit behavior at
`atTop`/`atBot`, the functional decomposition relating `extropy μ`, `pastExtropy μ t`, and
`residualExtropy μ t`, the differential equation and `-(1/4) * τ` monotonicity characterizations
of past extropy, unique determination and integral reconstruction of `pastExtropy` from `τ`, and
sufficient monotonicity criteria via `f ∘ μ.quantile` and likelihood-ratio/stochastic dominance.

## Main declarations

- `PaperLib.InformationTheory.pastLifetimeMeasure`,
  `PaperLib.InformationTheory.residualLifetimeMeasure`
- `PaperLib.InformationTheory.pastExtropy`, `PaperLib.InformationTheory.residualExtropy`
- `PaperLib.InformationTheory.reversedHazardRate`
- `PaperLib.InformationTheory.pastExtropy_eq_integral_rnDeriv`,
  `PaperLib.InformationTheory.pastExtropy_eq_integral_of_eq_withDensity`
- `PaperLib.InformationTheory.tendsto_pastExtropy_atTop`,
  `PaperLib.InformationTheory.cdf_sq_mul_pastExtropy_add_survivalFun_sq_mul_residualExtropy`
- `PaperLib.InformationTheory.hasDerivAt_pastExtropy`,
  `PaperLib.InformationTheory.monotoneOn_pastExtropy_iff`,
  `PaperLib.InformationTheory.antitoneOn_pastExtropy_iff`
- `PaperLib.InformationTheory.pastExtropy_eq_integral_reversedHazardRate`,
  `PaperLib.InformationTheory.eq_of_reversedHazardRate_ae_eq`,
  `PaperLib.InformationTheory.pastExtropy_eq_of_reversedHazardRate_ae_eq`
- `PaperLib.InformationTheory.monotoneOn_pastExtropy_of_antitoneOn_comp_quantile`

## References

- Guoxin Qiu and Kang Jia, *The residual extropy of order statistics*,
  *Statistics & Probability Letters* 133 (2018), 15–22, DOI `10.1016/j.spl.2017.09.014`.
- E. I. Abdul Sathar and R. Dhanya Nair, *On dynamic survival extropy*,
  *Communications in Statistics - Theory and Methods* 50 (2021), 1295–1313,
  DOI `10.1080/03610926.2019.1649426`.
- Moshe Shaked and J. George Shanthikumar, *Stochastic Orders*, Springer, New York, 2007,
  DOI `10.1007/978-0-387-34675-5`.
- V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  DOI `10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.
* Osman Kamari, Francesco Buono, *On extropy of past lifetime distribution*, arXiv:2009.02056
  (2020) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Conditional Lifetime Measures and Dynamic Extropy -/

section CoreDefs

/-- The **past (reversed residual) lifetime measure** at age `t` associated to a real measure `μ`:
the law of `t - X` given `X < t`. -/
@[expose] noncomputable def pastLifetimeMeasure (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  (ProbabilityTheory.cond μ (Set.Iio t)).map (fun x ↦ t - x)

/-- Definitional unfolding of `pastLifetimeMeasure`. -/
theorem pastLifetimeMeasure_def (μ : Measure ℝ) (t : ℝ) :
    pastLifetimeMeasure μ t = (ProbabilityTheory.cond μ (Set.Iio t)).map (fun x ↦ t - x) := rfl

/-- The **residual lifetime measure** at age `t` associated to a real measure `μ`:
the law of `X - t` given `X > t`. -/
@[expose] noncomputable def residualLifetimeMeasure (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  (ProbabilityTheory.cond μ (Set.Ioi t)).map (fun x ↦ x - t)

/-- Definitional unfolding of `residualLifetimeMeasure`. -/
theorem residualLifetimeMeasure_def (μ : Measure ℝ) (t : ℝ) :
    residualLifetimeMeasure μ t = (ProbabilityTheory.cond μ (Set.Ioi t)).map (fun x ↦ x - t) :=
  rfl

private lemma cond_congr_set {μ : Measure ℝ} {s₁ s₂ : Set ℝ} (h : s₁ =ᵐ[μ] s₂) :
    ProbabilityTheory.cond μ s₁ = ProbabilityTheory.cond μ s₂ := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr h, Measure.restrict_congr_set h]

/-- Past lifetime measure of the zero measure vanishes. -/
@[simp, grind =]
theorem pastLifetimeMeasure_zero (t : ℝ) : pastLifetimeMeasure (0 : Measure ℝ) t = 0 := by
  simp [pastLifetimeMeasure_def, ProbabilityTheory.cond]

/-- Residual lifetime measure of the zero measure vanishes. -/
@[simp, grind =]
theorem residualLifetimeMeasure_zero (t : ℝ) : residualLifetimeMeasure (0 : Measure ℝ) t = 0 := by
  simp [residualLifetimeMeasure_def, ProbabilityTheory.cond]

/-- Any past lifetime measure is finite. -/
theorem isFiniteMeasure_pastLifetimeMeasure (μ : Measure ℝ) (t : ℝ) :
    IsFiniteMeasure (pastLifetimeMeasure μ t) :=
  Measure.isFiniteMeasure_map _ _

/-- Any residual lifetime measure is finite. -/
theorem isFiniteMeasure_residualLifetimeMeasure (μ : Measure ℝ) (t : ℝ) :
    IsFiniteMeasure (residualLifetimeMeasure μ t) :=
  Measure.isFiniteMeasure_map _ _

/-- When `μ` has no atom at `t`, conditioning on `Iio t` agrees with conditioning on `Iic t`. -/
theorem pastLifetimeMeasure_eq_map_cond_Iic {μ : Measure ℝ} {t : ℝ} (ht : μ {t} = 0) :
    pastLifetimeMeasure μ t = (ProbabilityTheory.cond μ (Set.Iic t)).map (fun x ↦ t - x) := by
  rw [pastLifetimeMeasure_def, cond_congr_set (Iio_ae_eq_Iic' ht)]

/-- When `μ` has no atom at `t`, conditioning on `Ioi t` agrees with conditioning on `Ici t`. -/
theorem residualLifetimeMeasure_eq_map_cond_Ici {μ : Measure ℝ} {t : ℝ} (ht : μ {t} = 0) :
    residualLifetimeMeasure μ t = (ProbabilityTheory.cond μ (Set.Ici t)).map (fun x ↦ x - t) := by
  rw [residualLifetimeMeasure_def, cond_congr_set (Ioi_ae_eq_Ici' ht)]

/-- When `μ` is finite and assigns positive mass to `(-∞, t)`, `pastLifetimeMeasure μ t` is a
probability measure. -/
theorem isProbabilityMeasure_pastLifetimeMeasure {μ : Measure ℝ} [IsFiniteMeasure μ] {t : ℝ}
    (ht : μ (Set.Iio t) ≠ 0) : IsProbabilityMeasure (pastLifetimeMeasure μ t) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond μ (Set.Iio t)) :=
    cond_isProbabilityMeasure ht
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- When `μ` is finite and assigns positive mass to `(t, ∞)`, `residualLifetimeMeasure μ t` is a
probability measure. -/
theorem isProbabilityMeasure_residualLifetimeMeasure {μ : Measure ℝ} [IsFiniteMeasure μ] {t : ℝ}
    (ht : μ (Set.Ioi t) ≠ 0) : IsProbabilityMeasure (residualLifetimeMeasure μ t) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond μ (Set.Ioi t)) :=
    cond_isProbabilityMeasure ht
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The **past extropy** at time `t` of a real measure `μ`: $J({}_t X) = J(t - X \mid X < t)$. -/
@[expose] noncomputable def pastExtropy (μ : Measure ℝ) (t : ℝ) : ℝ :=
  extropy (pastLifetimeMeasure μ t)

/-- Definitional unfolding of `pastExtropy`. -/
theorem pastExtropy_def (μ : Measure ℝ) (t : ℝ) :
    pastExtropy μ t = extropy (pastLifetimeMeasure μ t) := rfl

/-- The **residual extropy** at time `t` of a real measure `μ`:
$J(X_t) = J(X - t \mid X > t)$. -/
@[expose] noncomputable def residualExtropy (μ : Measure ℝ) (t : ℝ) : ℝ :=
  extropy (residualLifetimeMeasure μ t)

/-- Definitional unfolding of `residualExtropy`. -/
theorem residualExtropy_def (μ : Measure ℝ) (t : ℝ) :
    residualExtropy μ t = extropy (residualLifetimeMeasure μ t) := rfl

/-- Past extropy is always nonpositive. -/
theorem pastExtropy_nonpos (μ : Measure ℝ) (t : ℝ) : pastExtropy μ t ≤ 0 :=
  extropy_nonpos _

/-- Residual extropy is always nonpositive. -/
theorem residualExtropy_nonpos (μ : Measure ℝ) (t : ℝ) : residualExtropy μ t ≤ 0 :=
  extropy_nonpos _

/-- Past extropy of the zero measure vanishes. -/
@[simp, grind =]
theorem pastExtropy_zero (t : ℝ) : pastExtropy (0 : Measure ℝ) t = 0 := by
  simp [pastExtropy_def]

/-- Residual extropy of the zero measure vanishes. -/
@[simp, grind =]
theorem residualExtropy_zero (t : ℝ) : residualExtropy (0 : Measure ℝ) t = 0 := by
  simp [residualExtropy_def]

/-- The **reversed hazard (failure) rate** $\tau(t) = f(t) / F(t)$ associated to a measure `μ`
and density function `f`. -/
@[expose] noncomputable def reversedHazardRate (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t / cdf μ t

/-- Definitional unfolding of `reversedHazardRate`. -/
theorem reversedHazardRate_def (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    reversedHazardRate μ f t = f t / cdf μ t := rfl

/-- Reversed hazard rate is nonnegative wherever `f` is nonnegative. -/
theorem reversedHazardRate_nonneg {μ : Measure ℝ} {f : ℝ → ℝ} {t : ℝ} (hft : 0 ≤ f t) :
    0 ≤ reversedHazardRate μ f t :=
  div_nonneg hft (cdf_nonneg μ t)

/-- Affine invariance reduces past extropy at time `t` to the extropy of `μ[|Iio t]`. -/
theorem pastExtropy_eq_extropy_cond_Iio (μ : Measure ℝ) (t : ℝ) :
    pastExtropy μ t = extropy (ProbabilityTheory.cond μ (Set.Iio t)) := by
  rw [pastExtropy_def, pastLifetimeMeasure_def]
  have hfun : (fun x : ℝ ↦ t - x) = fun x ↦ (-1 : ℝ) * x + t := by funext x; ring
  rw [hfun, extropy_map_affine (μ := ProbabilityTheory.cond μ (Set.Iio t)) (by norm_num) t,
    abs_neg, abs_one, div_one]

/-- When `μ` has no atom at `t`, past extropy equals the extropy of `μ[|Iic t]`. -/
theorem pastExtropy_eq_extropy_cond_Iic {μ : Measure ℝ} {t : ℝ} (ht : μ {t} = 0) :
    pastExtropy μ t = extropy (ProbabilityTheory.cond μ (Set.Iic t)) := by
  rw [pastExtropy_eq_extropy_cond_Iio, cond_congr_set (Iio_ae_eq_Iic' ht)]

/-- Translation invariance reduces residual extropy at time `t` to the extropy of `μ[|Ioi t]`. -/
theorem residualExtropy_eq_extropy_cond_Ioi (μ : Measure ℝ) (t : ℝ) :
    residualExtropy μ t = extropy (ProbabilityTheory.cond μ (Set.Ioi t)) := by
  rw [residualExtropy_def, residualLifetimeMeasure_def]
  have hfun : (fun x : ℝ ↦ x - t) = (· + (-t)) := by funext x; ring
  rw [hfun, extropy_map_add_const]

end CoreDefs

/-! ### General Radon--Nikodym and Density Integral Representations -/

section Representations

private lemma ae_sq_rnDeriv_cond_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Set ℝ}
    (hs : MeasurableSet s) (hμs : μ s ≠ 0) :
    (fun x ↦ (((ProbabilityTheory.cond μ s).rnDeriv volume x).toReal) ^ 2) =ᵐ[volume]
      s.indicator (fun x ↦ (μ.real s)⁻¹ ^ 2 * ((μ.rnDeriv volume x).toReal) ^ 2) := by
  let c : ℝ≥0∞ := (μ s)⁻¹
  have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hμs
  have hc_real : c.toReal = (μ.real s)⁻¹ := by simp [c, measureReal_def]
  have hcond : ProbabilityTheory.cond μ s = c • μ.restrict s := rfl
  have hrn₁ : (ProbabilityTheory.cond μ s).rnDeriv volume =ᵐ[volume]
      c • (μ.restrict s).rnDeriv volume := by
    rw [hcond]
    exact Measure.rnDeriv_smul_left_of_ne_top (μ.restrict s) volume hc_top
  have hrn₂ : (μ.restrict s).rnDeriv volume =ᵐ[volume] s.indicator (μ.rnDeriv volume) :=
    Measure.rnDeriv_restrict μ volume hs
  filter_upwards [hrn₁, hrn₂] with x hx₁ hx₂
  by_cases hxs : x ∈ s
  · have hx_eq : (ProbabilityTheory.cond μ s).rnDeriv volume x = c * μ.rnDeriv volume x := by
      simpa [hx₂, Set.indicator_of_mem hxs, smul_eq_mul] using hx₁
    rw [hx_eq, ENNReal.toReal_mul, hc_real, mul_pow, Set.indicator_of_mem hxs]
  · have hx_eq : (ProbabilityTheory.cond μ s).rnDeriv volume x = 0 := by
      simpa [hx₂, Set.indicator_of_notMem hxs, smul_eq_mul] using hx₁
    simp [hx_eq, Set.indicator_of_notMem hxs]

/-- **General Radon--Nikodym formula for conditional extropy.** For any finite measure `μ` on `ℝ`
and measurable set `s`, `extropy (μ[|s])` equals `-(1 / (2 * μ.real s ^ 2))` times the restricted
`L²` integral of `μ.rnDeriv volume` over `s` (both vanishing when `μ s = 0`). -/
theorem extropy_cond_eq_integral_rnDeriv {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Set ℝ}
    (hs : MeasurableSet s) :
    extropy (ProbabilityTheory.cond μ s) =
      -(1 / (2 * μ.real s ^ 2)) * ∫ x in s, ((μ.rnDeriv volume x).toReal) ^ 2 := by
  by_cases hμs : μ s = 0
  · simp [cond_eq_zero_of_meas_eq_zero hμs, measureReal_def, hμs]
  · rw [extropy_def, integral_congr_ae (ae_sq_rnDeriv_cond_eq hs hμs),
      integral_indicator hs, integral_const_mul, ← mul_assoc]
    have hm_ne : μ.real s ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ s)).mpr hμs
    congr 1
    field_simp

/-- **General Radon--Nikodym formula for past extropy.** -/
theorem pastExtropy_eq_integral_rnDeriv (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    pastExtropy μ t =
      -(1 / (2 * μ.real (Set.Iio t) ^ 2)) *
        ∫ x in Set.Iio t, ((μ.rnDeriv volume x).toReal) ^ 2 := by
  rw [pastExtropy_eq_extropy_cond_Iio, extropy_cond_eq_integral_rnDeriv measurableSet_Iio]

/-- **General Radon--Nikodym formula for residual extropy.** -/
theorem residualExtropy_eq_integral_rnDeriv (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    residualExtropy μ t =
      -(1 / (2 * μ.real (Set.Ioi t) ^ 2)) *
        ∫ x in Set.Ioi t, ((μ.rnDeriv volume x).toReal) ^ 2 := by
  rw [residualExtropy_eq_extropy_cond_Ioi, extropy_cond_eq_integral_rnDeriv measurableSet_Ioi]

private lemma measureReal_Iio_eq_cdf_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (t : ℝ) :
    μ.real (Set.Iio t) = cdf μ t := by
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' (measure_singleton t))]

private lemma sq_rnDeriv_ae_eq_sq_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    (fun x ↦ ((μ.rnDeriv volume x).toReal) ^ 2) =ᵐ[volume] fun x ↦ f x ^ 2 := by
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    hμ ▸ Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal
  filter_upwards [hrn, hnn] with x hx hfx
  simp [hx, ENNReal.toReal_ofReal hfx]

/-- **Lebesgue-density formula for past extropy.** For any probability law `μ` presented by a
nonnegative density `f`, `pastExtropy μ t = -(1 / (2 * cdf μ t ^ 2)) * ∫ x in Iio t, f x ^ 2`. -/
theorem pastExtropy_eq_integral_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (t : ℝ) :
    pastExtropy μ t = -(1 / (2 * cdf μ t ^ 2)) * ∫ x in Set.Iio t, f x ^ 2 := by
  rw [pastExtropy_eq_integral_rnDeriv, measureReal_Iio_eq_cdf_of_eq_withDensity hμ t]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (sq_rnDeriv_ae_eq_sq_of_eq_withDensity hμ hfm hnn))

/-- **Interval-integral formula for past extropy** when `μ` assigns no mass to `(-∞, 0)`. -/
theorem pastExtropy_eq_intervalIntegral_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    pastExtropy μ t = -(1 / (2 * cdf μ t ^ 2)) * ∫ x in (0 : ℝ)..t, f x ^ 2 := by
  have hzero_ae : (fun x ↦ f x ^ 2) =ᵐ[volume.restrict (Set.Iio 0)] fun _ ↦ (0 : ℝ) := by
    have hle : volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) (Set.Iio 0) = 0 := hμ ▸ h0
    rw [withDensity_apply _ measurableSet_Iio, lintegral_eq_zero_iff'
      (hfm.ennreal_ofReal.mono_measure Measure.restrict_le_self)] at hle
    filter_upwards [hle, ae_restrict_of_ae hnn] with x hx hfx
    have hfx0 : f x = 0 := by
      have := congrArg ENNReal.toReal hx
      simpa [ENNReal.toReal_ofReal hfx] using this
    simp [hfx0]
  have hint0 : ∫ x in Set.Iio (0 : ℝ), f x ^ 2 = 0 := by
    rw [integral_congr_ae hzero_ae, integral_zero]
  have hsplit : Set.Iio t = Set.Iio 0 ∪ Set.Ico 0 t := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ico]
    constructor
    · intro hxt
      rcases lt_or_ge x 0 with hx0 | hx0
      · exact Or.inl hx0
      · exact Or.inr ⟨hx0, hxt⟩
    · rintro (hx0 | ⟨_, hxt⟩)
      · exact hx0.trans_le ht
      · exact hxt
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ico 0 t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2.1
  have hint_split : ∫ x in Set.Iio t, f x ^ 2 = ∫ x in Set.Ico (0 : ℝ) t, f x ^ 2 := by
    by_cases hIic : IntegrableOn (fun x ↦ f x ^ 2) (Set.Iio t) volume
    · rw [hsplit, setIntegral_union hdisj measurableSet_Ico
        (hIic.mono_set (Set.Iio_subset_Iio ht))
        (hIic.mono_set fun _ hx ↦ hx.2), hint0, zero_add]
    · have hnot : ¬ IntegrableOn (fun x ↦ f x ^ 2) (Set.Ico (0 : ℝ) t) volume := by
        intro hIco
        have hI0 : IntegrableOn (fun x ↦ f x ^ 2) (Set.Iio 0) volume :=
          integrableOn_zero.congr_fun_ae hzero_ae.symm
        exact hIic (hsplit ▸ hI0.union hIco)
      rw [integral_undef hIic, integral_undef hnot]
  rw [pastExtropy_eq_integral_of_eq_withDensity hμ hfm hnn t, hint_split,
    intervalIntegral.integral_of_le ht, setIntegral_congr_set Ico_ae_eq_Ioc]

/-- **Lebesgue-density formula for residual extropy.** -/
theorem residualExtropy_eq_integral_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (t : ℝ) :
    residualExtropy μ t = -(1 / (2 * survivalFun μ t ^ 2)) * ∫ x in Set.Ioi t, f x ^ 2 := by
  rw [residualExtropy_eq_integral_rnDeriv, ← survivalFun_eq_measureReal_Ioi]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (sq_rnDeriv_ae_eq_sq_of_eq_withDensity hμ hfm hnn))

/-- Lebesgue-density presentation of `pastLifetimeMeasure μ t` whenever `0 < cdf μ t`. -/
theorem pastLifetimeMeasure_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {t : ℝ} (htF : 0 < cdf μ t) :
    pastLifetimeMeasure μ t =
      volume.withDensity fun x ↦ ENNReal.ofReal ((Set.Ioi 0).indicator
        (fun x ↦ f (t - x) / cdf μ t) x) := by
  have hm_sub : Measurable (fun x : ℝ ↦ t - x) := by fun_prop
  have hvol_sub : MeasurePreserving (fun x : ℝ ↦ t - x) volume volume := by
    refine ⟨hm_sub, ?_⟩
    have hfun : (fun x : ℝ ↦ t - x) = (· + t) ∘ ((-1 : ℝ) * ·) := by
      funext x; dsimp only [Function.comp_apply]; ring
    rw [hfun, ← Measure.map_map (measurable_add_const t) (measurable_const_mul (-1 : ℝ)),
      Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0),
      show |(-1 : ℝ)⁻¹| = (1 : ℝ) by norm_num,
      ENNReal.ofReal_one, one_smul, map_add_right_eq_self]
  have hmeas_Iio : μ (Set.Iio t) = ENNReal.ofReal (cdf μ t) := by
    rw [← measureReal_Iio_eq_cdf_of_eq_withDensity hμ t, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hcond_eq : ProbabilityTheory.cond μ (Set.Iio t) =
      volume.withDensity ((ENNReal.ofReal (cdf μ t))⁻¹ •
        (Set.Iio t).indicator (fun x ↦ ENNReal.ofReal (f x))) := by
    calc ProbabilityTheory.cond μ (Set.Iio t)
        = (ENNReal.ofReal (cdf μ t))⁻¹ • μ.restrict (Set.Iio t) := by
            rw [ProbabilityTheory.cond, hmeas_Iio]
      _ = (ENNReal.ofReal (cdf μ t))⁻¹ •
            ((volume.restrict (Set.Iio t)).withDensity fun x ↦ ENNReal.ofReal (f x)) := by
            rw [hμ, restrict_withDensity measurableSet_Iio]
      _ = (ENNReal.ofReal (cdf μ t))⁻¹ •
            volume.withDensity ((Set.Iio t).indicator fun x ↦ ENNReal.ofReal (f x)) := by
            rw [← withDensity_indicator measurableSet_Iio]
      _ = volume.withDensity ((ENNReal.ofReal (cdf μ t))⁻¹ •
            (Set.Iio t).indicator fun x ↦ ENNReal.ofReal (f x)) :=
            (withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr htF).ne')).symm
  rw [pastLifetimeMeasure_def, hcond_eq]
  ext s hs
  rw [Measure.map_apply hm_sub hs, withDensity_apply _ (hm_sub hs), withDensity_apply _ hs]
  have hpre_eq : ∀ᵐ x ∂volume.restrict s,
      ((ENNReal.ofReal (cdf μ t))⁻¹ •
        (Set.Iio t).indicator (fun z ↦ ENNReal.ofReal (f z))) (t - x) =
      ENNReal.ofReal ((Set.Ioi 0).indicator (fun x ↦ f (t - x) / cdf μ t) x) := by
    have hnn_sub : ∀ᵐ x ∂volume, 0 ≤ f (t - x) := hvol_sub.quasiMeasurePreserving.ae hnn
    filter_upwards [ae_restrict_of_ae hnn_sub] with x hfx
    by_cases hx0 : (0 : ℝ) < x
    · have hxt : t - x ∈ Set.Iio t := mem_Iio.mpr (sub_lt_self t hx0)
      rw [Set.indicator_of_mem hx0, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hxt,
        div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr htF.le),
        ENNReal.ofReal_inv_of_pos htF]
    · have hxt : t - x ∉ Set.Iio t := by simp only [mem_Iio, not_lt] at hx0 ⊢; linarith
      rw [Set.indicator_of_notMem hx0, Pi.smul_apply, smul_eq_mul, Set.indicator_of_notMem hxt,
        mul_zero, ENNReal.ofReal_zero]
  have hpush : ∫⁻ x in (fun x : ℝ ↦ t - x) ⁻¹' s,
      ((ENNReal.ofReal (cdf μ t))⁻¹ •
        (Set.Iio t).indicator (fun z ↦ ENNReal.ofReal (f z))) x =
      ∫⁻ x in s, ((ENNReal.ofReal (cdf μ t))⁻¹ •
        (Set.Iio t).indicator (fun z ↦ ENNReal.ofReal (f z))) (t - x) := by
    let g : ℝ → ℝ≥0∞ := (ENNReal.ofReal (cdf μ t))⁻¹ •
      (Set.Iio t).indicator (fun z ↦ ENNReal.ofReal (f z))
    let F : ℝ → ℝ≥0∞ := ((fun x : ℝ ↦ t - x) ⁻¹' s).indicator g
    have hF_meas : AEMeasurable F ((volume : Measure ℝ).map (fun x ↦ t - x)) := by
      rw [hvol_sub.map_eq]
      exact ((hfm.ennreal_ofReal.indicator measurableSet_Iio).const_smul _).indicator (hm_sub hs)
    calc ∫⁻ x in (fun x : ℝ ↦ t - x) ⁻¹' s, g x
        = ∫⁻ x, F x := (lintegral_indicator (hm_sub hs) g).symm
      _ = ∫⁻ x, F x ∂((volume : Measure ℝ).map (fun x ↦ t - x)) := by rw [hvol_sub.map_eq]
      _ = ∫⁻ x, F (t - x) := lintegral_map' hF_meas hm_sub.aemeasurable
      _ = ∫⁻ x, s.indicator (fun x ↦ g (t - x)) x :=
            lintegral_congr fun x ↦ by
              by_cases hx : x ∈ s <;> simp [F, hx]
      _ = ∫⁻ x in s, g (t - x) := lintegral_indicator hs (fun x ↦ g (t - x))
  rw [hpush, lintegral_congr_ae hpre_eq]

end Representations

/-! ### Asymptotic Limits and Functional Decomposition -/

section LimitsAndFunctionalRelation

private lemma tendsto_measureReal_Iio_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun t ↦ μ.real (Set.Iio t)) atTop (𝓝 1) := by
  have hlow : ∀ t : ℝ, cdf μ (t - 1) ≤ μ.real (Set.Iio t) := fun t ↦ by
    rw [cdf_eq_real]
    exact measureReal_mono (Set.Iic_subset_Iio.mpr (by linarith))
  have hsub : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop :=
    tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + 1, fun x hx ↦ by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((tendsto_cdf_atTop μ).comp hsub) tendsto_const_nhds hlow
    fun _ ↦ measureReal_le_one

private lemma tendsto_measureReal_Ioi_atBot (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun t ↦ μ.real (Set.Ioi t)) atBot (𝓝 1) := by
  have hlow : ∀ t : ℝ, 1 - cdf μ t ≤ μ.real (Set.Ioi t) := fun t ↦ by
    rw [← survivalFun_def, survivalFun_eq_measureReal_Ioi]
  have hlim : Tendsto (fun t : ℝ ↦ 1 - cdf μ t) atBot (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atBot μ)
    rwa [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow
    fun _ ↦ measureReal_le_one

/-- **Upper limit of past extropy.** For any probability measure `μ` on `ℝ` with square-integrable
Lebesgue Radon--Nikodym derivative, `pastExtropy μ t` tends to `extropy μ` as `t → ∞`. -/
theorem tendsto_pastExtropy_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun x ↦ ((μ.rnDeriv volume x).toReal) ^ 2) volume) :
    Tendsto (pastExtropy μ) atTop (𝓝 (extropy μ)) := by
  let g : ℝ → ℝ := fun x ↦ ((μ.rnDeriv volume x).toReal) ^ 2
  have hint_lim : Tendsto (fun t : ℝ ↦ ∫ x in Set.Iio t, g x) atTop (𝓝 (∫ x, g x)) := by
    have hrw : (fun t : ℝ ↦ ∫ x in Set.Iio t, g x) =
        fun t ↦ ∫ x, (Set.Iio t).indicator g x := by
      funext t; rw [integral_indicator measurableSet_Iio]
    rw [hrw]
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun t ↦ hsq.aestronglyMeasurable.indicator measurableSet_Iio)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        by_cases hx : x < t
        · simp [hx, g]
        · simp [hx, g])
      hsq (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioi_mem_atTop x] with t (ht : x < t)
    exact (Set.indicator_of_mem ht _).symm
  have hcoef : Tendsto (fun t : ℝ ↦ -(1 / (2 * μ.real (Set.Iio t) ^ 2))) atTop
      (𝓝 (-(1 / 2 : ℝ))) := by
    have hlim := ((tendsto_measureReal_Iio_atTop μ).pow 2).const_mul (2 : ℝ)
    have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).div hlim (by norm_num)).neg
    simpa [one_pow] using hdiv
  have hprod := hcoef.mul hint_lim
  rw [← extropy_def] at hprod
  exact hprod.congr fun t ↦ (pastExtropy_eq_integral_rnDeriv μ t).symm

/-- **Dual limit of residual extropy.** For any probability measure `μ` on `ℝ` with
square-integrable Lebesgue Radon--Nikodym derivative, `residualExtropy μ t` tends to `extropy μ`
as `t → -∞`. -/
theorem tendsto_residualExtropy_atBot {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun x ↦ ((μ.rnDeriv volume x).toReal) ^ 2) volume) :
    Tendsto (residualExtropy μ) atBot (𝓝 (extropy μ)) := by
  let g : ℝ → ℝ := fun x ↦ ((μ.rnDeriv volume x).toReal) ^ 2
  have hint_lim : Tendsto (fun t : ℝ ↦ ∫ x in Set.Ioi t, g x) atBot (𝓝 (∫ x, g x)) := by
    have hrw : (fun t : ℝ ↦ ∫ x in Set.Ioi t, g x) =
        fun t ↦ ∫ x, (Set.Ioi t).indicator g x := by
      funext t; rw [integral_indicator measurableSet_Ioi]
    rw [hrw]
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun t ↦ hsq.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        by_cases hx : t < x
        · simp [hx, g]
        · simp [hx, g])
      hsq (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [Iio_mem_atBot x] with t (ht : t < x)
    exact (Set.indicator_of_mem ht _).symm
  have hcoef : Tendsto (fun t : ℝ ↦ -(1 / (2 * μ.real (Set.Ioi t) ^ 2))) atBot
      (𝓝 (-(1 / 2 : ℝ))) := by
    have hlim := ((tendsto_measureReal_Ioi_atBot μ).pow 2).const_mul (2 : ℝ)
    have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).div hlim (by norm_num)).neg
    simpa [one_pow] using hdiv
  have hprod := hcoef.mul hint_lim
  rw [← extropy_def] at hprod
  exact hprod.congr fun t ↦ (residualExtropy_eq_integral_rnDeriv μ t).symm

private lemma setIntegral_sq_rnDeriv_eq_zero_of_measure_eq_zero {μ : Measure ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hμs : μ s = 0) :
    ∫ x in s, ((μ.rnDeriv volume x).toReal) ^ 2 = 0 := by
  have hle : (volume.withDensity (μ.rnDeriv volume)) s = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.withDensity_rnDeriv_le μ volume s).trans hμs.le)
  have hrn_ae : AEMeasurable (μ.rnDeriv volume) (volume.restrict s) :=
    (Measure.measurable_rnDeriv μ volume).aemeasurable.mono_measure Measure.restrict_le_self
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff' hrn_ae] at hle
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hle] with x hx
  simp [hx]

/-- **Functional decomposition relating total, past, and residual extropy.** For any probability
measure `μ` on `ℝ`, point `t` with `μ {t} = 0`, and square-integrable Radon--Nikodym derivative,
$F(t)^2 J({}_t X) + \overline{F}(t)^2 J(X_t) = J(X)$. -/
theorem cdf_sq_mul_pastExtropy_add_survivalFun_sq_mul_residualExtropy {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {t : ℝ} (ht : μ {t} = 0)
    (hsq : Integrable (fun x ↦ ((μ.rnDeriv volume x).toReal) ^ 2) volume) :
    cdf μ t ^ 2 * pastExtropy μ t + survivalFun μ t ^ 2 * residualExtropy μ t = extropy μ := by
  have hcdf_eq : μ.real (Set.Iio t) = cdf μ t := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' ht)]
  have hsurv_eq : μ.real (Set.Ioi t) = survivalFun μ t :=
    (survivalFun_eq_measureReal_Ioi μ t).symm
  have hterm₁ : cdf μ t ^ 2 * pastExtropy μ t =
      -(1 / 2 : ℝ) * ∫ x in Set.Iio t, ((μ.rnDeriv volume x).toReal) ^ 2 := by
    rw [pastExtropy_eq_integral_rnDeriv, hcdf_eq]
    by_cases hF : cdf μ t = 0
    · have hIic0 : μ (Set.Iic t) = 0 := by
        rw [cdf_eq_real, measureReal_def, ENNReal.toReal_eq_zero_iff] at hF
        exact hF.resolve_right (measure_ne_top μ _)
      have hIio0 : μ (Set.Iio t) = 0 := measure_mono_null Set.Iio_subset_Iic_self hIic0
      simp [hF, setIntegral_sq_rnDeriv_eq_zero_of_measure_eq_zero measurableSet_Iio hIio0]
    · field_simp
  have hterm₂ : survivalFun μ t ^ 2 * residualExtropy μ t =
      -(1 / 2 : ℝ) * ∫ x in Set.Ioi t, ((μ.rnDeriv volume x).toReal) ^ 2 := by
    rw [residualExtropy_eq_integral_rnDeriv, hsurv_eq]
    by_cases hS : survivalFun μ t = 0
    · have hIoi0 : μ (Set.Ioi t) = 0 := by
        rw [← hsurv_eq, measureReal_def, ENNReal.toReal_eq_zero_iff] at hS
        exact hS.resolve_right (measure_ne_top μ _)
      simp [hS, setIntegral_sq_rnDeriv_eq_zero_of_measure_eq_zero measurableSet_Ioi hIoi0]
    · field_simp
  have hunion : (Set.Iio t ∪ Set.Ioi t) = ({t} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact lt_or_lt_iff_ne
  have hdisj : Disjoint (Set.Iio t) (Set.Ioi t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  have hint_sum :
      (∫ x in Set.Iio t, ((μ.rnDeriv volume x).toReal) ^ 2) +
        (∫ x in Set.Ioi t, ((μ.rnDeriv volume x).toReal) ^ 2) =
      ∫ x, ((μ.rnDeriv volume x).toReal) ^ 2 := by
    rw [← setIntegral_union hdisj measurableSet_Ioi hsq.integrableOn hsq.integrableOn, hunion,
      setIntegral_congr_set (ae_eq_univ.2 (by simp)), setIntegral_univ]
  rw [hterm₁, hterm₂, ← mul_add, hint_sum, ← extropy_def]

end LimitsAndFunctionalRelation

/-! ### Differential Equation and Monotonicity Characterizations -/

section ODEAndMonotonicity

private lemma nonneg_of_continuousAt_of_ae_nonneg {f : ℝ → ℝ} {t : ℝ}
    (hnn : 0 ≤ᵐ[volume] f) (hft : ContinuousAt f t) : 0 ≤ f t := by
  by_contra! hlt
  have hev : ∀ᶠ x in 𝓝 t, f x < 0 := hft.eventually (gt_mem_nhds hlt)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hsub : Set.Ioo (t - r) (t + r) ⊆ {x : ℝ | ¬ 0 ≤ f x} := fun x hx ↦
    not_le_of_gt (hball (Metric.mem_ball.mpr (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
  have h0 : volume (Set.Ioo (t - r) (t + r)) = 0 := measure_mono_null hsub (ae_iff.mp hnn)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

private lemma hasDerivAt_setIntegral_Iio {g : ℝ → ℝ} {t : ℝ}
    (hg : Integrable g volume) (hgt : ContinuousAt g t) :
    HasDerivAt (fun s ↦ ∫ x in Set.Iio s, g x) (g t) t := by
  let a : ℝ := t - 1
  have ha_lt : a < t := by dsimp [a]; linarith
  have hbase : HasDerivAt (fun s ↦ (∫ x in Set.Iic a, g x) + ∫ x in a..s, g x) (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right hg.intervalIntegrable
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hgt).const_add _
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ha_lt] with s (hs : a < s)
  have hsplit : Set.Iic s = Set.Iic a ∪ Set.Ioc a s := (Set.Iic_union_Ioc_eq_Iic hs.le).symm
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a s) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1
  rw [setIntegral_congr_set Iio_ae_eq_Iic, hsplit,
    setIntegral_union hdisj measurableSet_Ioc hg.integrableOn hg.integrableOn,
    intervalIntegral.integral_of_le hs.le]

/-- **Differential equation for past extropy.** At any point `t` with `0 < cdf μ t` where the
density `f` is continuous, `pastExtropy μ` satisfies
`J'({}_t X) = -2 * τ(t) * J({}_t X) - (1 / 2) * τ(t)^2`. -/
theorem hasDerivAt_pastExtropy {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) {t : ℝ}
    (htF : 0 < cdf μ t) (hft : ContinuousAt f t) :
    HasDerivAt (pastExtropy μ)
      (-2 * reversedHazardRate μ f t * pastExtropy μ t - (1 / 2 : ℝ) * reversedHazardRate μ f t ^ 2)
      t := by
  have hcdf_deriv : HasDerivAt (cdf μ) (f t) t :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn hft
  have hI_deriv : HasDerivAt (fun s ↦ ∫ x in Set.Iio s, f x ^ 2) (f t ^ 2) t :=
    hasDerivAt_setIntegral_Iio hsq (hft.pow 2)
  have hq_deriv := (hI_deriv.div (hcdf_deriv.pow 2) (pow_ne_zero 2 htF.ne')).const_mul
    (-(1 / 2 : ℝ))
  have hcongr : (pastExtropy μ) =
      fun s ↦ -(1 / 2 : ℝ) * ((∫ x in Set.Iio s, f x ^ 2) / cdf μ s ^ 2) := by
    funext s
    rw [pastExtropy_eq_integral_of_eq_withDensity hμ hfm hnn s]
    ring
  rw [hcongr]
  refine hq_deriv.congr_deriv ?_
  rw [reversedHazardRate_def]
  dsimp only [Pi.pow_apply]
  have htF_ne : cdf μ t ≠ 0 := htF.ne'
  field_simp
  ring

private lemma nonneg_of_monotoneOn_hasDerivAt {J : ℝ → ℝ} {D : Set ℝ} {t J' : ℝ}
    (hD : Convex ℝ D) (hD_nt : D.Nontrivial) (ht : t ∈ D) (hmono : MonotoneOn J D)
    (hderiv : HasDerivAt J J' t) : 0 ≤ J' := by
  obtain ⟨s, hs, hst⟩ := hD_nt.exists_ne t
  let φ : ℝ → ℝ := fun u ↦ t + u * (s - t)
  have hφ_lim : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
      have h0 : Tendsto φ (𝓝 (0 : ℝ)) (𝓝 t) := by
        simpa [φ] using hφ_cont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact fun heq ↦ (mul_ne_zero hu.ne' (sub_ne_zero.mpr hst)) (by simpa [φ] using heq)
  have htend : Tendsto (fun u ↦ slope J t (φ u)) (𝓝[>] (0 : ℝ)) (𝓝 J') :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).comp hφ_lim
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  have hφ_mem : φ u ∈ D := by
    have hcomb : (1 - u) • t + u • s = φ u := by simp [φ, smul_eq_mul]; ring
    rw [← hcomb]
    exact hD ht hs (sub_nonneg.mpr hu.2.le) hu.1.le (by ring)
  rw [slope_def_field]
  rcases lt_trichotomy s t with hlt | heq | hgt
  · have hφ_lt : φ u < t := by
      have : u * (s - t) < 0 := mul_neg_of_pos_of_neg hu.1 (sub_neg.mpr hlt)
      dsimp [φ]; linarith
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmono hφ_mem ht hφ_lt.le))
      (sub_neg.mpr hφ_lt).le
  · exact (hst heq).elim
  · have ht_lt : t < φ u := by
      have : 0 < u * (s - t) := mul_pos hu.1 (sub_pos.mpr hgt)
      dsimp [φ]; linarith
    exact div_nonneg (sub_nonneg.mpr (hmono ht hφ_mem ht_lt.le)) (sub_pos.mpr ht_lt).le

private lemma nonpos_of_antitoneOn_hasDerivAt {J : ℝ → ℝ} {D : Set ℝ} {t J' : ℝ}
    (hD : Convex ℝ D) (hD_nt : D.Nontrivial) (ht : t ∈ D) (hanti : AntitoneOn J D)
    (hderiv : HasDerivAt J J' t) : J' ≤ 0 := by
  have hneg := nonneg_of_monotoneOn_hasDerivAt hD hD_nt ht hanti.neg hderiv.neg
  linarith

/-- Sufficient condition for monotonicity: if
`pastExtropy μ t ≤ -(1 / 4) * reversedHazardRate μ f t` everywhere on a convex set `D` where
`0 < cdf μ t` and `f` is continuous, then `pastExtropy μ` is monotone on `D`. -/
theorem monotoneOn_pastExtropy_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) {D : Set ℝ}
    (hD : Convex ℝ D) (hF : ∀ t ∈ D, 0 < cdf μ t) (hcont : ∀ t ∈ D, ContinuousAt f t)
    (hle : ∀ t ∈ D, pastExtropy μ t ≤ -(1 / 4 : ℝ) * reversedHazardRate μ f t) :
    MonotoneOn (pastExtropy μ) D := by
  have hderiv : ∀ t ∈ D, HasDerivAt (pastExtropy μ)
      (-2 * reversedHazardRate μ f t * pastExtropy μ t - (1 / 2 : ℝ) * reversedHazardRate μ f t ^ 2)
      t := fun t ht ↦ hasDerivAt_pastExtropy hμ hfm hnn hsq (hF t ht) (hcont t ht)
  refine monotoneOn_of_deriv_nonneg hD
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have htD : t ∈ D := interior_subset ht
  rw [(hderiv t htD).deriv]
  have hτ : 0 ≤ reversedHazardRate μ f t :=
    reversedHazardRate_nonneg (nonneg_of_continuousAt_of_ae_nonneg hnn (hcont t htD))
  have hfactor : -2 * reversedHazardRate μ f t * pastExtropy μ t -
      (1 / 2 : ℝ) * reversedHazardRate μ f t ^ 2 =
      -2 * reversedHazardRate μ f t * (pastExtropy μ t + (1 / 4 : ℝ) * reversedHazardRate μ f t) :=
    by ring
  rw [hfactor]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hle t htD])

/-- Necessary condition for monotonicity: if `pastExtropy μ` is monotone on a nontrivial convex set
`D` where `0 < cdf μ t` and `f` is continuous, then
`pastExtropy μ t ≤ -(1 / 4) * reversedHazardRate μ f t` on `D`. -/
theorem pastExtropy_le_of_monotoneOn {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) {D : Set ℝ}
    (hD : Convex ℝ D) (hD_nt : D.Nontrivial) (hF : ∀ t ∈ D, 0 < cdf μ t)
    (hcont : ∀ t ∈ D, ContinuousAt f t) (hmono : MonotoneOn (pastExtropy μ) D) :
    ∀ t ∈ D, pastExtropy μ t ≤ -(1 / 4 : ℝ) * reversedHazardRate μ f t := by
  intro t ht
  have hderiv := hasDerivAt_pastExtropy hμ hfm hnn hsq (hF t ht) (hcont t ht)
  have hderiv_nonneg : 0 ≤ -2 * reversedHazardRate μ f t * pastExtropy μ t -
      (1 / 2 : ℝ) * reversedHazardRate μ f t ^ 2 :=
    nonneg_of_monotoneOn_hasDerivAt hD hD_nt ht hmono hderiv
  have hτ_nn : 0 ≤ reversedHazardRate μ f t :=
    reversedHazardRate_nonneg (nonneg_of_continuousAt_of_ae_nonneg hnn (hcont t ht))
  rcases hτ_nn.eq_or_lt with hτ0 | hτ_pos
  · rw [← hτ0, mul_zero]
    exact pastExtropy_nonpos μ t
  · nlinarith

/-- **Increasing past extropy characterization.** On any nontrivial convex set `D` where
`0 < cdf μ t` and `f` is continuous, `pastExtropy μ` is monotone on `D` if and only if
$J({}_t X) \le -\frac{1}{4}\tau(t)$ on `D`. -/
theorem monotoneOn_pastExtropy_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) {D : Set ℝ}
    (hD : Convex ℝ D) (hD_nt : D.Nontrivial) (hF : ∀ t ∈ D, 0 < cdf μ t)
    (hcont : ∀ t ∈ D, ContinuousAt f t) :
    MonotoneOn (pastExtropy μ) D ↔
      ∀ t ∈ D, pastExtropy μ t ≤ -(1 / 4 : ℝ) * reversedHazardRate μ f t :=
  ⟨pastExtropy_le_of_monotoneOn hμ hfm hnn hsq hD hD_nt hF hcont,
    monotoneOn_pastExtropy_of_le hμ hfm hnn hsq hD hF hcont⟩

/-- Sufficient condition for antitonicity: if
`-(1 / 4) * reversedHazardRate μ f t ≤ pastExtropy μ t` everywhere on a convex set `D` where
`0 < cdf μ t` and `f` is continuous, then `pastExtropy μ` is antitone on `D`. -/
theorem antitoneOn_pastExtropy_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) {D : Set ℝ}
    (hD : Convex ℝ D) (hF : ∀ t ∈ D, 0 < cdf μ t) (hcont : ∀ t ∈ D, ContinuousAt f t)
    (hle : ∀ t ∈ D, -(1 / 4 : ℝ) * reversedHazardRate μ f t ≤ pastExtropy μ t) :
    AntitoneOn (pastExtropy μ) D := by
  have hderiv : ∀ t ∈ D, HasDerivAt (pastExtropy μ)
      (-2 * reversedHazardRate μ f t * pastExtropy μ t - (1 / 2 : ℝ) * reversedHazardRate μ f t ^ 2)
      t := fun t ht ↦ hasDerivAt_pastExtropy hμ hfm hnn hsq (hF t ht) (hcont t ht)
  refine antitoneOn_of_deriv_nonpos hD
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have htD : t ∈ D := interior_subset ht
  rw [(hderiv t htD).deriv]
  have hτ : 0 ≤ reversedHazardRate μ f t :=
    reversedHazardRate_nonneg (nonneg_of_continuousAt_of_ae_nonneg hnn (hcont t htD))
  have hfactor : -2 * reversedHazardRate μ f t * pastExtropy μ t -
      (1 / 2 : ℝ) * reversedHazardRate μ f t ^ 2 =
      -2 * reversedHazardRate μ f t * (pastExtropy μ t + (1 / 4 : ℝ) * reversedHazardRate μ f t) :=
    by ring
  rw [hfactor]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hle t htD])

/-- Necessary condition for antitonicity on a nontrivial convex set `D` where `0 < f` and
`0 < cdf μ`. Positivity of `f` prevents the boundary degeneracy `τ(t) = 0`. -/
theorem le_pastExtropy_of_antitoneOn {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) {D : Set ℝ}
    (hD : Convex ℝ D) (hD_nt : D.Nontrivial) (hF : ∀ t ∈ D, 0 < cdf μ t)
    (hcont : ∀ t ∈ D, ContinuousAt f t) (hf_pos : ∀ t ∈ D, 0 < f t)
    (hanti : AntitoneOn (pastExtropy μ) D) :
    ∀ t ∈ D, -(1 / 4 : ℝ) * reversedHazardRate μ f t ≤ pastExtropy μ t := by
  intro t ht
  have hderiv := hasDerivAt_pastExtropy hμ hfm hnn hsq (hF t ht) (hcont t ht)
  have hderiv_nonpos : -2 * reversedHazardRate μ f t * pastExtropy μ t -
      (1 / 2 : ℝ) * reversedHazardRate μ f t ^ 2 ≤ 0 :=
    nonpos_of_antitoneOn_hasDerivAt hD hD_nt ht hanti hderiv
  have hτ_pos : 0 < reversedHazardRate μ f t := div_pos (hf_pos t ht) (hF t ht)
  nlinarith

/-- **Decreasing past extropy characterization.** On any nontrivial convex set `D` where
`0 < cdf μ t`, `0 < f t`, and `f` is continuous, `pastExtropy μ` is antitone on `D` if and only if
$J({}_t X) \ge -\frac{1}{4}\tau(t)$ on `D`. -/
theorem antitoneOn_pastExtropy_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) {D : Set ℝ}
    (hD : Convex ℝ D) (hD_nt : D.Nontrivial) (hF : ∀ t ∈ D, 0 < cdf μ t)
    (hcont : ∀ t ∈ D, ContinuousAt f t) (hf_pos : ∀ t ∈ D, 0 < f t) :
    AntitoneOn (pastExtropy μ) D ↔
      ∀ t ∈ D, -(1 / 4 : ℝ) * reversedHazardRate μ f t ≤ pastExtropy μ t :=
  ⟨le_pastExtropy_of_antitoneOn hμ hfm hnn hsq hD hD_nt hF hcont hf_pos,
    antitoneOn_pastExtropy_of_le hμ hfm hnn hsq hD hF hcont⟩

end ODEAndMonotonicity

/-! ### Reversed-Hazard Integral Formula and Uniqueness -/

section ReversedHazardUniqueness

private lemma intervalIntegrable_reversedHazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {a b : ℝ} (hab : a ≤ b) (ha : 0 < cdf μ a) :
    IntervalIntegrable (reversedHazardRate μ f) volume a b := by
  refine (TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
    hμ hfm hnn a b).intervalIntegrable_div_of_ae_hasDerivAt ?_
    ((TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn).mono fun _ h _ ↦ h)
  intro s hs
  rw [uIcc_of_le hab] at hs
  exact (ha.trans_le (monotone_cdf μ hs.1)).ne'

/-- On any interval `[a, b]` with `0 < cdf μ a`, `∫ s in a..b, τ(s) = log F(b) - log F(a)`. -/
theorem intervalIntegral_reversedHazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {a b : ℝ} (hab : a ≤ b) (ha : 0 < cdf μ a) :
    ∫ s in a..b, reversedHazardRate μ f s = Real.log (cdf μ b) - Real.log (cdf μ a) := by
  refine (TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
    hμ hfm hnn a b).integral_div_eq_log_sub_log ?_
    ((TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn).mono fun _ h _ ↦ h)
  intro s hs
  rw [uIcc_of_le hab] at hs
  exact (ha.trans_le (monotone_cdf μ hs.1)).ne'

/-- Wherever `0 < cdf μ t`, `reversedHazardRate μ f` is integrable on `(t, ∞)`. -/
theorem integrableOn_reversedHazardRate_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {t : ℝ} (htF : 0 < cdf μ t) :
    IntegrableOn (reversedHazardRate μ f) (Set.Ioi t) := by
  have hid : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (-Real.log (cdf μ t)) t
    (fun b ↦ ?_) hid ?_
  · by_cases htb : t ≤ b
    · exact (intervalIntegrable_reversedHazardRate hμ hfm hnn htb htF).1
    · rw [Set.Ioc_eq_empty_of_le (not_le.mp htb).le]
      exact integrableOn_empty
  · filter_upwards [Ici_mem_atTop t] with b (htb : t ≤ b)
    have hnorm_ae : (fun s ↦ ‖reversedHazardRate μ f s‖) =ᵐ[volume] reversedHazardRate μ f := by
      filter_upwards [hnn] with s hs
      rw [Real.norm_of_nonneg (reversedHazardRate_nonneg hs)]
    rw [intervalIntegral.integral_congr_ae (hnorm_ae.mono fun _ h _ ↦ h),
      intervalIntegral_reversedHazardRate hμ hfm hnn htb htF]
    have hlog : Real.log (cdf μ b) ≤ 0 :=
      Real.log_nonpos (cdf_nonneg μ b) (cdf_le_one μ b)
    linarith

/-- Wherever `0 < cdf μ t`, `∫ s in Ioi t, τ(s) = -log (cdf μ t)`. -/
theorem integral_reversedHazardRate_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {t : ℝ} (htF : 0 < cdf μ t) :
    ∫ s in Set.Ioi t, reversedHazardRate μ f s = -Real.log (cdf μ t) := by
  have hint := integrableOn_reversedHazardRate_Ioi hμ hfm hnn htF
  have htend₁ := intervalIntegral_tendsto_integral_Ioi t hint tendsto_id
  have htend₂ : Tendsto (fun b : ℝ ↦ Real.log (cdf μ b) - Real.log (cdf μ t)) atTop
      (𝓝 (-Real.log (cdf μ t))) := by
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_cdf_atTop μ)).sub_const
      (Real.log (cdf μ t))
    simpa [Real.log_one] using hlog
  have htend₁' : Tendsto (fun b : ℝ ↦ Real.log (cdf μ b) - Real.log (cdf μ t)) atTop
      (𝓝 (∫ s in Set.Ioi t, reversedHazardRate μ f s)) := by
    refine htend₁.congr' ?_
    filter_upwards [Ici_mem_atTop t] with b (htb : t ≤ b)
    exact intervalIntegral_reversedHazardRate hμ hfm hnn htb htF
  exact tendsto_nhds_unique htend₁' htend₂

/-- **Explicit ODE integral formula for past extropy.** Whenever `0 < cdf μ t` and `f^2` is
Lebesgue integrable, `pastExtropy μ t` is recovered explicitly from `extropy μ` and the tail
integrals of `reversedHazardRate μ f`. -/
theorem pastExtropy_eq_integral_reversedHazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) {t : ℝ}
    (htF : 0 < cdf μ t) :
    pastExtropy μ t =
      Real.exp (2 * ∫ s in Set.Ioi t, reversedHazardRate μ f s) *
        (extropy μ + ∫ s in Set.Ioi t, (1 / 2 : ℝ) * reversedHazardRate μ f s ^ 2 *
          Real.exp (-2 * ∫ y in Set.Ioi s, reversedHazardRate μ f y)) := by
  have heq_on : (fun s ↦ (1 / 2 : ℝ) * reversedHazardRate μ f s ^ 2 *
      Real.exp (-2 * ∫ y in Set.Ioi s, reversedHazardRate μ f y)) =ᵐ[volume.restrict (Set.Ioi t)]
      fun s ↦ (1 / 2 : ℝ) * f s ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
    have hsF : 0 < cdf μ s := htF.trans_le (monotone_cdf μ hs.le)
    rw [integral_reversedHazardRate_Ioi hμ hfm hnn hsF, neg_mul_neg, ← Real.log_rpow hsF,
      Real.exp_log (rpow_pos_of_pos hsF _), reversedHazardRate_def]
    norm_cast
    field_simp
  have hint_eq : ∫ s in Set.Ioi t, (1 / 2 : ℝ) * reversedHazardRate μ f s ^ 2 *
      Real.exp (-2 * ∫ y in Set.Ioi s, reversedHazardRate μ f y) =
      (1 / 2 : ℝ) * ∫ s in Set.Ioi t, f s ^ 2 := by
    rw [integral_congr_ae heq_on, integral_const_mul]
  have hsplit : ∫ x, f x ^ 2 = (∫ x in Set.Iio t, f x ^ 2) + ∫ x in Set.Ioi t, f x ^ 2 := by
    have hunion : (Set.Iio t ∪ Set.Ioi t) = ({t} : Set ℝ)ᶜ := by
      ext x
      simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
      exact lt_or_lt_iff_ne
    have hdisj : Disjoint (Set.Iio t) (Set.Ioi t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
    rw [← setIntegral_union hdisj measurableSet_Ioi hsq.integrableOn hsq.integrableOn, hunion,
      setIntegral_congr_set (ae_eq_univ.2 (by simp)), setIntegral_univ]
  rw [integral_reversedHazardRate_Ioi hμ hfm hnn htF, hint_eq,
    extropy_eq_of_eq_withDensity hμ hfm hnn, hsplit,
    pastExtropy_eq_integral_of_eq_withDensity hμ hfm hnn t]
  have hexp_t : Real.exp (2 * -Real.log (cdf μ t)) = (cdf μ t ^ 2)⁻¹ := by
    rw [mul_neg, Real.exp_neg, ← Real.log_rpow htF, Real.exp_log (rpow_pos_of_pos htF _)]
    norm_cast
  rw [hexp_t]
  field_simp
  ring

/-- **Measure uniqueness from reversed hazard rate.** Two probability laws `μ` and `ν` with
nonnegative densities whose reversed hazard rates agree Lebesgue almost everywhere are equal. -/
theorem eq_of_reversedHazardRate_ae_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g)
    (hτ : reversedHazardRate μ f =ᵐ[volume] reversedHazardRate ν g) : μ = ν := by
  have h_pos : ∀ s, 0 < cdf μ s → 0 < cdf ν s → cdf μ s = cdf ν s := by
    intro s hsμ hsν
    have hint_eq : ∫ y in Set.Ioi s, reversedHazardRate μ f y =
        ∫ y in Set.Ioi s, reversedHazardRate ν g y :=
      integral_congr_ae (ae_restrict_of_ae hτ)
    rw [integral_reversedHazardRate_Ioi hμ hfm hnn hsμ,
      integral_reversedHazardRate_Ioi hν hgm gnn hsν] at hint_eq
    exact Real.log_injOn_pos hsμ hsν (by linarith)
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have _ : NullSingletonClass ν := by rw [hν]; infer_instance
  have hcont_μ : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hcont_ν : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
  have h_le : ∀ (μ₁ ν₁ : Measure ℝ) (f₁ g₁ : ℝ → ℝ),
      IsProbabilityMeasure μ₁ → IsProbabilityMeasure ν₁ →
      μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) → AEMeasurable f₁ → 0 ≤ᵐ[volume] f₁ →
      ν₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (g₁ x)) → AEMeasurable g₁ → 0 ≤ᵐ[volume] g₁ →
      Continuous (cdf μ₁) → Continuous (cdf ν₁) →
      (∀ s, 0 < cdf μ₁ s → 0 < cdf ν₁ s → cdf μ₁ s = cdf ν₁ s) →
      ∀ s, cdf μ₁ s = 0 → cdf ν₁ s = 0 := by
    intro μ₁ ν₁ f₁ g₁ hP₁ hP₂ h1 hf1 hnn1 h2 hg2 gnn2 hc1 hc2 heq s hs1
    by_contra! hne
    have hs2 : 0 < cdf ν₁ s := (cdf_nonneg ν₁ s).lt_of_ne' hne
    let A : Set ℝ := {x : ℝ | s ≤ x ∧ 0 < cdf μ₁ x}
    have hAne : A.Nonempty := by
      have hev : ∀ᶠ x in atTop, (1 / 2 : ℝ) < cdf μ₁ x :=
        (tendsto_cdf_atTop μ₁).eventually (eventually_gt_nhds (by norm_num))
      obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hev
      exact ⟨max s x₀, le_max_left s x₀, by linarith [hx₀ (max s x₀) (le_max_right s x₀)]⟩
    have hAbdd : BddBelow A := ⟨s, fun _ hx ↦ hx.1⟩
    let a : ℝ := sInf A
    have hsa : s ≤ a := le_csInf hAne fun _ hx ↦ hx.1
    have habove : ∀ x > a, cdf μ₁ x = cdf ν₁ x := by
      intro x hx
      obtain ⟨y, hyA, hyx⟩ := exists_lt_of_csInf_lt hAne hx
      exact heq x (hyA.2.trans_le (monotone_cdf μ₁ hyx.le))
        (hs2.trans_le (monotone_cdf ν₁ (hsa.trans hx.le)))
    have ha_eq : cdf μ₁ a = cdf ν₁ a := by
      refine tendsto_nhds_unique
        ((hc1.tendsto a).mono_left (nhdsWithin_le_nhds (s := Set.Ioi a))) ?_
      refine ((hc2.tendsto a).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi a))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
      exact (habove x hx).symm
    have hμ_a0 : cdf μ₁ a = 0 := by
      rcases hsa.eq_or_lt with hsa_eq | hlt
      · rw [← hsa_eq]
        exact hs1
      · refine tendsto_nhds_unique
          (((hc1.tendsto a).mono_left (nhdsWithin_le_nhds (s := Set.Iio a))).congr' ?_)
          tendsto_const_nhds
        filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
        by_contra hy0
        have hyA : y ∈ A := ⟨hy.1.le, (cdf_nonneg μ₁ y).lt_of_ne' hy0⟩
        exact (not_lt_of_ge (csInf_le hAbdd hyA)) hy.2
    have hν_pos : 0 < cdf ν₁ a := hs2.trans_le (monotone_cdf ν₁ hsa)
    linarith
  refine (Measure.cdf_eq_iff μ ν).mp (StieltjesFunction.ext fun s ↦ ?_)
  rcases (cdf_nonneg μ s).eq_or_lt with hμ0 | hμpos
  · exact hμ0.symm.trans (h_le μ ν f g ‹_› ‹_› hμ hfm hnn hν hgm gnn hcont_μ hcont_ν h_pos s
      hμ0.symm).symm
  · rcases (cdf_nonneg ν s).eq_or_lt with hν0 | hνpos
    · have := h_le ν μ g f ‹_› ‹_› hν hgm gnn hμ hfm hnn hcont_ν hcont_μ
        (fun s h1 h2 ↦ (h_pos s h2 h1).symm) s hν0.symm
      linarith
    · exact h_pos s hμpos hνpos

/-- **Past extropy uniqueness from reversed hazard rate.** -/
theorem pastExtropy_eq_of_reversedHazardRate_ae_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g)
    (hτ : reversedHazardRate μ f =ᵐ[volume] reversedHazardRate ν g) (t : ℝ) :
    pastExtropy μ t = pastExtropy ν t := by
  rw [eq_of_reversedHazardRate_ae_eq hμ hfm hnn hν hgm gnn hτ]

end ReversedHazardUniqueness

/-! ### Quantile Monotonicity via Likelihood-Ratio and Stochastic Dominance -/

section QuantileMonotonicity

private lemma uniformPDFReal_nonneg (a b x : ℝ) :
    0 ≤ TauCeti.Probability.uniformPDFReal a b x := by
  by_cases hx : x ∈ Set.Ioc a b
  · by_cases hab : a < b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
      exact inv_nonneg.mpr (sub_pos.mpr hab).le
    · exact (hab (hx.1.trans_le hx.2)).elim
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]

private lemma isLikelihoodRatioDominated_uniformPDFReal_zero {a b : ℝ} (hab : a ≤ b) :
    IsLikelihoodRatioDominated (TauCeti.Probability.uniformPDFReal 0 a)
      (TauCeti.Probability.uniformPDFReal 0 b) := by
  refine isLikelihoodRatioDominated_iff.2 ⟨uniformPDFReal_nonneg 0 a, uniformPDFReal_nonneg 0 b,
    fun x y hxy ↦ ?_⟩
  by_cases hy : y ∈ Set.Ioc 0 a
  · by_cases hx : x ∈ Set.Ioc 0 b
    · have hxa : x ∈ Set.Ioc 0 a := ⟨hx.1, hxy.trans hy.2⟩
      have hyb : y ∈ Set.Ioc 0 b := ⟨hy.1, hy.2.trans hab⟩
      rw [TauCeti.Probability.uniformPDFReal_of_mem hy,
        TauCeti.Probability.uniformPDFReal_of_mem hx,
        TauCeti.Probability.uniformPDFReal_of_mem hxa,
        TauCeti.Probability.uniformPDFReal_of_mem hyb]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx, mul_zero]
      exact mul_nonneg (uniformPDFReal_nonneg 0 a x) (uniformPDFReal_nonneg 0 b y)
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem hy, zero_mul]
    exact mul_nonneg (uniformPDFReal_nonneg 0 a x) (uniformPDFReal_nonneg 0 b y)

/-- For `0 < a ≤ b`, `uniformMeasure 0 a` is stochastically dominated by `uniformMeasure 0 b`. -/
theorem isStochasticallyDominated_uniformMeasure_zero {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsStochasticallyDominated (TauCeti.Probability.uniformMeasure 0 a)
      (TauCeti.Probability.uniformMeasure 0 b) := by
  have hb : 0 < b := ha.trans_le hab
  have hμa : TauCeti.Probability.uniformMeasure 0 a =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 a x) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    congr 1; funext x
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x
  have hμb : TauCeti.Probability.uniformMeasure 0 b =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 b x) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    congr 1; funext x
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x
  let _ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 a x)) := by
    rw [← hμa]; exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure ha
  let _ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 b x)) := by
    rw [← hμb]; exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure hb
  rw [hμa, hμb]
  have hdom : IsLikelihoodRatioDominated (TauCeti.Probability.uniformPDFReal 0 a)
      (TauCeti.Probability.uniformPDFReal 0 b) :=
    isLikelihoodRatioDominated_uniformPDFReal_zero hab
  exact hdom.isStochasticallyDominated_volume_withDensity
    TauCeti.Probability.measurable_uniformPDFReal TauCeti.Probability.measurable_uniformPDFReal

private lemma integral_le_of_isStochasticallyDominated_antitoneOn {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : IsStochasticallyDominated μ ν)
    {S : Set ℝ} (hS : MeasurableSet S) (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) {g : ℝ → ℝ}
    (hg_anti : AntitoneOn g S) (hg_μ : Integrable g μ) (hg_ν : Integrable g ν) :
    ∫ y, g y ∂ν ≤ ∫ x, g x ∂μ := by
  obtain ⟨γ, hγ⟩ := (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real μ ν).2 h
  let _ : IsProbabilityMeasure γ := hγ.isCoupling.isProbabilityMeasure
  have hae₁ : ∀ᵐ z ∂γ, z.1 ∈ S := by
    rw [ae_iff, show {z : ℝ × ℝ | ¬ z.1 ∈ S} = Sᶜ ×ˢ Set.univ by ext z; simp,
      hγ.isCoupling.measure_prod_univ hS.compl, hμS]
  have hae₂ : ∀ᵐ z ∂γ, z.2 ∈ S := by
    rw [ae_iff, show {z : ℝ × ℝ | ¬ z.2 ∈ S} = Set.univ ×ˢ Sᶜ by ext z; simp,
      hγ.isCoupling.measure_univ_prod hS.compl, hνS]
  have hg_fst : Integrable (fun z : ℝ × ℝ ↦ g z.1) γ :=
    hγ.isCoupling.integrable_comp_fst hg_μ
  have hg_snd : Integrable (fun z : ℝ × ℝ ↦ g z.2) γ :=
    hγ.isCoupling.integrable_comp_snd hg_ν
  have hle_γ : ∫ z, g z.2 ∂γ ≤ ∫ z, g z.1 ∂γ := by
    refine integral_mono_ae hg_snd hg_fst ?_
    filter_upwards [hae₁, hae₂, hγ.ae_le] with z hz₁ hz₂ hle
    exact hg_anti hz₁ hz₂ hle
  rwa [hγ.isCoupling.integral_comp_fst hg_μ.aestronglyMeasurable,
    hγ.isCoupling.integral_comp_snd hg_ν.aestronglyMeasurable] at hle_γ

private lemma integrable_comp_quantile_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) :
    Integrable (fun u ↦ f (μ.quantile u)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hf_int_μ : Integrable f μ := by
    rw [hμ]
    refine (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hfm hnn).2 ?_
    simpa [smul_eq_mul, sq] using hsq
  have hmp : MeasurePreserving μ.quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) μ :=
    Measure.measurePreserving_quantile μ
  exact (hmp.integrable_comp hf_int_μ.aestronglyMeasurable).2 hf_int_μ

private lemma uniformMeasure_zero_compl_Ioo {c : ℝ} (hc1 : c ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 c (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, smul_apply, smul_eq_mul,
    Measure.restrict_apply₀ measurableSet_Ioo.compl.nullMeasurableSet,
    show (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Ioc 0 c =
      if c = 1 then ({(1 : ℝ)} : Set ℝ) else ∅ by
      ext x
      split_ifs with h
      · subst h
        simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, not_and, not_lt,
          mem_Ioc, mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact le_antisymm h3 (h1 h2)
        · rintro rfl
          exact ⟨fun _ ↦ le_rfl, zero_lt_one, le_rfl⟩
      · have hclt : c < 1 := lt_of_le_of_ne hc1 h
        simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, not_and, not_lt, mem_Ioc,
          mem_empty_iff_false, iff_false, not_and]
        intro h1 h2 h3
        exact not_le_of_gt (h3.trans_lt hclt) (h1 h2)]
  split_ifs <;> simp

/-- **Quantile expectation formula for past extropy.** Whenever `0 < cdf μ t`,
$J({}_t X) = -\frac{1}{2 F(t)} \mathbb{E}[f(F^{-1}(U_{F(t)}))]$ where
$U_{F(t)} \sim U(0, F(t))$. -/
theorem pastExtropy_eq_neg_div_mul_integral_uniformMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {t : ℝ} (htF : 0 < cdf μ t) :
    pastExtropy μ t =
      -(1 / (2 * cdf μ t)) *
        ∫ u, f (μ.quantile u) ∂TauCeti.Probability.uniformMeasure 0 (cdf μ t) := by
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have htF1 : cdf μ t ≤ 1 := cdf_le_one μ t
  have hU_eq : TauCeti.Probability.uniformMeasure 0 (cdf μ t) =
      (ENNReal.ofReal (cdf μ t)⁻¹) • volume.restrict (Set.Ioc 0 (cdf μ t)) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_inv_of_pos htF]
  have hIoo_ae : (Set.Iio t).indicator f ∘ μ.quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (Set.Ioo 0 (cdf μ t)).indicator (fun u ↦ f (μ.quantile u)) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [volume.ae_ne (cdf μ t)] with u (hu_ne : u ≠ cdf μ t) hu
    have hlt_iff : μ.quantile u < t ↔ u < cdf μ t := by
      constructor
      · intro hqt
        exact ((Measure.quantile_le_iff μ hu.1 hu.2).mp hqt.le).lt_of_ne hu_ne
      · intro huF
        have hle : μ.quantile u ≤ t := (Measure.quantile_le_iff μ hu.1 hu.2).mpr huF.le
        refine hle.lt_of_ne fun heq ↦ hu_ne ?_
        have hcdf := Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2
        exact (heq ▸ hcdf).symm
    by_cases hqu : u < cdf μ t
    · have hqu' : μ.quantile u ∈ Set.Iio t := hlt_iff.mpr hqu
      have huIoo : u ∈ Set.Ioo (0 : ℝ) (cdf μ t) := ⟨hu.1, hqu⟩
      simp [Set.indicator_of_mem hqu', Set.indicator_of_mem huIoo]
    · have hqu' : μ.quantile u ∉ Set.Iio t := fun h ↦ hqu (hlt_iff.mp h)
      have huIoo : u ∉ Set.Ioo (0 : ℝ) (cdf μ t) := fun h ↦ hqu h.2
      simp [Set.indicator_of_notMem hqu', Set.indicator_of_notMem huIoo]
  have hstep1 : ∫ x in Set.Iio t, f x ^ 2 = ∫ x, (Set.Iio t).indicator f x ∂μ := by
    rw [hμ, TauCeti.MeasureTheory.integral_withDensity_ofReal hfm hnn]
    have hfun : (fun x ↦ f x • (Set.Iio t).indicator f x) =
        (Set.Iio t).indicator (fun x ↦ f x ^ 2) := by
      funext x
      by_cases hx : x ∈ Set.Iio t <;> simp [hx, smul_eq_mul, sq]
    rw [hfun, integral_indicator measurableSet_Iio]
  have hstep2 : ∫ x, (Set.Iio t).indicator f x ∂μ =
      ∫ u in Set.Ioo (0 : ℝ) (cdf μ t), f (μ.quantile u) := by
    have hmp : MeasurePreserving μ.quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) μ :=
      Measure.measurePreserving_quantile μ
    have hmeas_ind : AEStronglyMeasurable ((Set.Iio t).indicator f)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile) := by
      rw [hmp.map_eq]
      have hμ_ac : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
      exact (hfm.indicator measurableSet_Iio).aestronglyMeasurable.mono_ac hμ_ac
    calc ∫ x, (Set.Iio t).indicator f x ∂μ
        = ∫ x, (Set.Iio t).indicator f x ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile) :=
          by rw [hmp.map_eq]
      _ = ∫ u in Set.Ioo (0 : ℝ) 1, ((Set.Iio t).indicator f ∘ μ.quantile) u :=
          integral_map hmp.measurable.aemeasurable hmeas_ind
      _ = ∫ u in Set.Ioo (0 : ℝ) (cdf μ t), f (μ.quantile u) := by
          rw [integral_congr_ae hIoo_ae, integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo,
            show Set.Ioo 0 (cdf μ t) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (cdf μ t) by
              ext u; simp only [mem_inter_iff, mem_Ioo]; constructor <;> intro h
              · exact h.1
              · exact ⟨h, h.1, h.2.trans_le htF1⟩]
  have hstep3 : ∫ u in Set.Ioo (0 : ℝ) (cdf μ t), f (μ.quantile u) =
      cdf μ t * ∫ u, f (μ.quantile u) ∂TauCeti.Probability.uniformMeasure 0 (cdf μ t) := by
    rw [hU_eq, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr htF.le),
      smul_eq_mul, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have htF_ne : cdf μ t ≠ 0 := htF.ne'
    field_simp
  rw [pastExtropy_eq_integral_of_eq_withDensity hμ hfm hnn t, hstep1, hstep2, hstep3]
  have htF_ne : cdf μ t ≠ 0 := htF.ne'
  field_simp

/-- **Quantile monotonicity theorem for past extropy.** If `u ↦ f (μ.quantile u)` is antitone on
`(0, 1)` (with `f^2` integrable), then `pastExtropy μ` is monotone on `{t | 0 < cdf μ t}`. -/
theorem monotoneOn_pastExtropy_of_antitoneOn_comp_quantile {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume)
    (hanti : AntitoneOn (fun u ↦ f (μ.quantile u)) (Set.Ioo 0 1)) :
    MonotoneOn (pastExtropy μ) {t : ℝ | 0 < cdf μ t} := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  let a : ℝ := cdf μ t₁
  let b : ℝ := cdf μ t₂
  have ha : 0 < a := ht₁
  have hab : a ≤ b := monotone_cdf μ ht₁₂
  have hb : 0 < b := ha.trans_le hab
  have ha1 : a ≤ 1 := cdf_le_one μ t₁
  have hb1 : b ≤ 1 := cdf_le_one μ t₂
  let Ua := TauCeti.Probability.uniformMeasure 0 a
  let Ub := TauCeti.Probability.uniformMeasure 0 b
  have _ : IsProbabilityMeasure Ua := TauCeti.Probability.isProbabilityMeasure_uniformMeasure ha
  have _ : IsProbabilityMeasure Ub := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hb
  have hint_Ioo := integrable_comp_quantile_Ioo hμ hfm hnn hsq
  have hint_unif : ∀ {c : ℝ}, 0 < c → c ≤ 1 →
      Integrable (fun u ↦ f (μ.quantile u)) (TauCeti.Probability.uniformMeasure 0 c) := by
    intro c hc0 hc1
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero]
    refine (IntegrableOn.integrable ?_).smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc0).ne')
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hint_Ioo.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hc1) le_rfl)
  have hsd : IsStochasticallyDominated Ua Ub := isStochasticallyDominated_uniformMeasure_zero ha hab
  have hle_exp : ∫ u, f (μ.quantile u) ∂Ub ≤ ∫ u, f (μ.quantile u) ∂Ua :=
    integral_le_of_isStochasticallyDominated_antitoneOn hsd measurableSet_Ioo
      (uniformMeasure_zero_compl_Ioo ha1) (uniformMeasure_zero_compl_Ioo hb1)
      hanti (hint_unif ha ha1) (hint_unif hb hb1)
  have hnonneg_Ub : 0 ≤ ∫ u, f (μ.quantile u) ∂Ub := by
    refine integral_nonneg_of_ae ?_
    have hnn_μ : 0 ≤ᵐ[μ] f := (hμ ▸ withDensity_absolutelyContinuous _ _).ae_le hnn
    have hnn_Ioo : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun u ↦ f (μ.quantile u) :=
      (Measure.measurePreserving_quantile μ).quasiMeasurePreserving.ae hnn_μ
    dsimp [Ub]
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero]
    refine Measure.ae_smul_measure ?_ _
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hnn_Ioo.filter_mono
      (ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hb1) le_rfl))
  have hcoef : (1 : ℝ) / (2 * b) ≤ 1 / (2 * a) := by
    gcongr
  rw [pastExtropy_eq_neg_div_mul_integral_uniformMeasure hμ hfm hnn ht₁,
    pastExtropy_eq_neg_div_mul_integral_uniformMeasure hμ hfm hnn ht₂]
  have hprod : (1 / (2 * b)) * ∫ u, f (μ.quantile u) ∂Ub ≤
      (1 / (2 * a)) * ∫ u, f (μ.quantile u) ∂Ua :=
    mul_le_mul hcoef hle_exp hnonneg_Ub (by positivity)
  linarith

/-- Corollary of `monotoneOn_pastExtropy_of_antitoneOn_comp_quantile` on `(0, ∞)` whenever
`0 < cdf μ t` for all `t > 0`. -/
theorem monotoneOn_pastExtropy_Ioi_zero_of_antitoneOn_comp_quantile {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume)
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < cdf μ t)
    (hanti : AntitoneOn (fun u ↦ f (μ.quantile u)) (Set.Ioo 0 1)) :
    MonotoneOn (pastExtropy μ) (Set.Ioi 0) :=
  (monotoneOn_pastExtropy_of_antitoneOn_comp_quantile hμ hfm hnn hsq hanti).mono hF

end QuantileMonotonicity

end PaperLib.InformationTheory
