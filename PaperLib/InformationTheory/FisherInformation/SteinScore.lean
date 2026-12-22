module

public import PaperLib.InformationTheory.FisherInformation.Location

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Gaussian Fisher Information Distance and General Stein Score Representation

For a probability measure `μ` on `ℝ`, the Gaussian Fisher information distance
`I_G(μ) := J(μ) - Var[id; μ]⁻¹ ∈ [0, ∞]` measures the Cramér–Rao excess of its nonparametric
location Fisher information `J(μ)` over the Gaussian baseline of matching variance. Keeping
`I_G(μ)` in `ℝ≥0∞` preserves the distinction between non-degenerate Gaussians (`I_G = 0`),
regular non-Gaussian laws (`0 < I_G < ∞`), and singular laws such as Dirac point masses (`I_G = ∞`).

Whenever a real random variable `F` on a probability space `(Ω, P)` satisfies a general Stein
integration-by-parts identity `E[f'(F)] = E[f(F) H]` against bounded `C¹` test functions with
bounded derivative and an integrable Stein weight `H ∈ L¹(P)`, the canonical Stein density
`p_F(x) := E[1_{F > x} H]` is continuous, nonnegative, integrable with total mass `1`, and gives the
exact Lebesgue density of the law `P.map F`. Under `H ∈ L¹(P)` alone, the Radon–Nikodym conditional
expectation `w(x) = E[H | F = x]` belongs to `L¹(P.map F)`, satisfies `w * p_F ∈ L¹(volume)`,
represents `p_F(x) = ∫_{x}^{∞} w(u) p_F(u) du`, and yields global absolute continuity
`p_F(b) - p_F(a) = -∫_a^b w(u) p_F(u) du` on every compact interval. When moreover `H ∈ L²(P)`,
Fréchet–Riesz projection in `L²(P.map F)` produces the unique Stein location score `ρ` of `P.map F`
(agreeing `P.map F`-a.e. with `w`), represents `p_F(x) = ∫_{x}^{∞} ρ(u) p_F(u) du`, and yields
quantitative `L²` upper bounds on both `locationFisherInfo (P.map F)` and
`gaussianFisherInfoDistance (P.map F)`.

## Main declarations

- `InformationTheory.gaussianFisherInfoDistance`,
  `InformationTheory.HasLocationScore.gaussianFisherInfoDistance_eq_ofReal_integral_sq`,
  `InformationTheory.HasLocationScore.gaussianFisherInfoDistance_eq_zero_iff`,
  `InformationTheory.gaussianFisherInfoDistance_map_affine`:
  extended-real Gaussian Fisher information distance, `L²` score-defect formula, Gaussian rigidity
  characterization, and affine scaling.
- `InformationTheory.steinDensity`,
  `InformationTheory.integral_eq_integral_mul_steinDensity_of_hasCompactSupport`,
  `InformationTheory.steinDensity_nonneg`, `InformationTheory.map_eq_withDensity_steinDensity`,
  `InformationTheory.continuous_steinDensity`, `InformationTheory.integrable_steinDensity`,
  `InformationTheory.integral_steinDensity_eq_one`:
  canonical Stein density from integration by parts, Lebesgue density representation, and
  continuity.
- `InformationTheory.steinCondExpWeight`, `InformationTheory.measurable_steinCondExpWeight`,
  `InformationTheory.integrable_steinCondExpWeight`,
  `InformationTheory.setIntegral_steinCondExpWeight`,
  `InformationTheory.integral_mul_steinCondExpWeight_of_bdd`,
  `InformationTheory.ae_eq_steinCondExpWeight_of_setIntegral_eq`,
  `InformationTheory.steinCondExpWeight_id_ae_eq`,
  `InformationTheory.integral_deriv_eq_integral_mul_steinCondExpWeight`,
  `InformationTheory.integrable_steinCondExpWeight_mul_steinDensity`,
  `InformationTheory.steinDensity_eq_setIntegral_Ioi_mul_steinCondExpWeight`,
  `InformationTheory.steinDensity_sub_eq_neg_intervalIntegral`,
  `InformationTheory.steinDensity_sub_eq_neg_intervalIntegral_steinCondExpWeight`,
  `InformationTheory.exists_condExp_score_of_stein_ibp`:
  `L¹` Radon–Nikodym conditional-expectation Stein weight `E[H | F = ·]`, tail-integral
  representation, and global absolute continuity of `steinDensity P F H` under `H ∈ L¹(P)`.
- `InformationTheory.steinLocationScore`,
  `InformationTheory.steinCondExpWeight_ae_eq_steinLocationScore`,
  `InformationTheory.exists_hasLocationScore_map_of_stein_ibp`,
  `InformationTheory.steinDensity_eq_setIntegral_Ioi_mul_score`,
  `InformationTheory.locationFisherInfo_map_le_of_stein_ibp`,
  `InformationTheory.gaussianFisherInfoDistance_map_le_of_stein_ibp`,
  `InformationTheory.gaussianFisherInfoDistance_map_le_of_stein_ibp_std`:
  Riesz projection construction of the Stein location score, tail integral score identity, and
  quantitative Fisher information distance bounds.
- `InformationTheory.steinDensity_gaussianReal_std`,
  `InformationTheory.gaussianFisherInfoDistance_bimodalGaussianMixture_pos`,
  `InformationTheory.gaussianFisherInfoDistance_bimodalGaussianMixture_ne_top`:
  non-vacuity witnesses separating `I_G = 0`, `0 < I_G < ∞`, and `I_G = ∞`.

## References

* Nguyen Tien Dung, *Rates of Fisher information convergence in the central limit theorem for
  nonlinear statistics*, arXiv:2205.14446 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace CompactlySupported

namespace InformationTheory

section GaussianFisherInfoDistance

/-- The extended-real *Gaussian Fisher information distance*
`I_G(μ) := locationFisherInfo μ - ENNReal.ofReal (Var[id; μ])⁻¹ ∈ [0, ∞]` of a Borel measure `μ`
on `ℝ`. Keeping the value in `ℝ≥0∞` ensures that singular measures (such as Dirac point masses)
evaluate to `∞` rather than collapsing to `0` under real truncation. -/
noncomputable def gaussianFisherInfoDistance (μ : Measure ℝ) : ℝ≥0∞ :=
  locationFisherInfo μ - ENNReal.ofReal (ProbabilityTheory.variance id μ)⁻¹

/-- Definitional unfolding of `gaussianFisherInfoDistance`. -/
lemma gaussianFisherInfoDistance_def (μ : Measure ℝ) :
    gaussianFisherInfoDistance μ =
      locationFisherInfo μ - ENNReal.ofReal (ProbabilityTheory.variance id μ)⁻¹ := by rfl

/-- Any Borel measure on `ℝ` admitting a Stein location score has finite Gaussian Fisher
information distance. -/
theorem HasLocationScore.gaussianFisherInfoDistance_ne_top {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (hρ : HasLocationScore μ ρ) : gaussianFisherInfoDistance μ ≠ ∞ :=
  ne_top_of_le_ne_top hρ.locationFisherInfo_ne_top tsub_le_self

/-- Under `HasLocationScore μ ρ`, `gaussianFisherInfoDistance μ` equals the `ENNReal.ofReal`
difference `(locationFisherInfo μ).toReal - (Var[id; μ])⁻¹`. -/
theorem HasLocationScore.gaussianFisherInfoDistance_eq_ofReal_sub {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (hρ : HasLocationScore μ ρ) :
    gaussianFisherInfoDistance μ =
      ENNReal.ofReal ((locationFisherInfo μ).toReal - (ProbabilityTheory.variance id μ)⁻¹) := by
  rw [gaussianFisherInfoDistance_def,
    ENNReal.ofReal_sub _ (inv_nonneg.mpr (variance_nonneg id μ)),
    ENNReal.ofReal_toReal hρ.locationFisherInfo_ne_top]

/-- Under `HasLocationScore μ ρ` and `MemLp id 2 μ`, `gaussianFisherInfoDistance μ` equals
`ENNReal.ofReal` of the `L²(μ)` squared distance between `ρ` and the linear score
`x ↦ (x - E[id; μ]) / Var[id; μ]`. -/
theorem HasLocationScore.gaussianFisherInfoDistance_eq_ofReal_integral_sq {μ : Measure ℝ}
    {ρ : Lp ℝ 2 μ} (hρ : HasLocationScore μ ρ) (h2 : MemLp id 2 μ) :
    gaussianFisherInfoDistance μ =
      ENNReal.ofReal (∫ x, (ρ x - (x - ∫ y, y ∂μ) / ProbabilityTheory.variance id μ) ^ 2 ∂μ) := by
  rw [hρ.gaussianFisherInfoDistance_eq_ofReal_sub, hρ.integral_sub_linear_sq_eq h2]

/-- Real-valued difference formula for `gaussianFisherInfoDistance μ` under `HasLocationScore μ ρ`
and `MemLp id 2 μ`. -/
theorem HasLocationScore.toReal_gaussianFisherInfoDistance_eq_sub {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (hρ : HasLocationScore μ ρ) (h2 : MemLp id 2 μ) :
    (gaussianFisherInfoDistance μ).toReal =
      (locationFisherInfo μ).toReal - (ProbabilityTheory.variance id μ)⁻¹ := by
  rw [hρ.gaussianFisherInfoDistance_eq_ofReal_sub,
    ENNReal.toReal_ofReal (hρ.integral_sub_linear_sq_eq h2 ▸ integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Real-valued `L²(μ)` score-defect formula for `gaussianFisherInfoDistance μ` under
`HasLocationScore μ ρ` and `MemLp id 2 μ`. -/
theorem HasLocationScore.toReal_gaussianFisherInfoDistance_eq_integral_sq {μ : Measure ℝ}
    {ρ : Lp ℝ 2 μ} (hρ : HasLocationScore μ ρ) (h2 : MemLp id 2 μ) :
    (gaussianFisherInfoDistance μ).toReal =
      ∫ x, (ρ x - (x - ∫ y, y ∂μ) / ProbabilityTheory.variance id μ) ^ 2 ∂μ := by
  rw [hρ.gaussianFisherInfoDistance_eq_ofReal_integral_sq h2,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Every non-degenerate Gaussian law `gaussianReal m v` (`v ≠ 0`) has zero Gaussian Fisher
information distance. -/
@[simp]
theorem gaussianFisherInfoDistance_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianFisherInfoDistance (gaussianReal m v) = 0 := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianFisherInfoDistance_def, locationFisherInfo_gaussianReal, variance_id_gaussianReal,
    ENNReal.ofReal_inv_of_pos hv_pos, ENNReal.ofReal_coe_nnreal, tsub_self]

/-- Every Dirac point mass on `ℝ` has infinite Gaussian Fisher information distance. -/
@[simp]
theorem gaussianFisherInfoDistance_dirac (c : ℝ) :
    gaussianFisherInfoDistance (Measure.dirac c) = ∞ := by
  rw [gaussianFisherInfoDistance_def, locationFisherInfo_dirac,
    ENNReal.top_sub ENNReal.ofReal_ne_top]

/-- **Gaussian rigidity for `gaussianFisherInfoDistance`**: under `HasLocationScore μ ρ` and
`MemLp id 2 μ`, `gaussianFisherInfoDistance μ = 0` holds if and only if `μ` is a non-degenerate
Gaussian law with mean `∫ x, x ∂μ`. -/
theorem HasLocationScore.gaussianFisherInfoDistance_eq_zero_iff {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (hρ : HasLocationScore μ ρ) (h2 : MemLp id 2 μ) :
    gaussianFisherInfoDistance μ = 0 ↔
      ∃ v : ℝ≥0, v ≠ 0 ∧ μ = ProbabilityTheory.gaussianReal (∫ x, x ∂μ) v := by
  rw [← hρ.locationFisherInfo_mul_variance_eq_one_iff h2,
    hρ.gaussianFisherInfoDistance_eq_ofReal_sub, ENNReal.ofReal_eq_zero]
  have hv_pos : 0 < ProbabilityTheory.variance id μ := hρ.variance_id_pos h2
  have hcr := hρ.one_le_locationFisherInfo_mul_variance h2
  constructor
  · intro hle
    have h1 : (locationFisherInfo μ).toReal ≤ (ProbabilityTheory.variance id μ)⁻¹ :=
      sub_nonpos.mp hle
    have h2' : (locationFisherInfo μ).toReal * ProbabilityTheory.variance id μ ≤ 1 := by
      simpa [inv_mul_cancel₀ hv_pos.ne'] using mul_le_mul_of_nonneg_right h1 hv_pos.le
    exact le_antisymm h2' hcr
  · intro heq
    have hJ : (locationFisherInfo μ).toReal = (ProbabilityTheory.variance id μ)⁻¹ := by
      field_simp [hv_pos.ne'] at heq ⊢; linarith
    linarith

/-- Affine scaling law for Gaussian Fisher information distance: for any probability measure `μ` on
`ℝ`, `a ≠ 0`, and `b : ℝ`, `gaussianFisherInfoDistance (μ.map (fun x ↦ a * x + b))` scales by
`ENNReal.ofReal (a ^ 2)⁻¹`. -/
theorem gaussianFisherInfoDistance_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    gaussianFisherInfoDistance (μ.map (fun x ↦ a * x + b)) =
      ENNReal.ofReal (a ^ 2)⁻¹ * gaussianFisherInfoDistance μ := by
  have hvar : ProbabilityTheory.variance id (μ.map (fun x ↦ a * x + b)) =
      a ^ 2 * ProbabilityTheory.variance id μ := by
    rw [variance_map aemeasurable_id (by fun_prop)]
    exact (variance_add_const
      (by fun_prop : Continuous fun x : ℝ ↦ a * x).aestronglyMeasurable b).trans
      (variance_const_mul a id μ)
  rw [gaussianFisherInfoDistance_def, gaussianFisherInfoDistance_def,
    locationFisherInfo_map_affine μ ha b, hvar, inv_pow,
    mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a)),
    ENNReal.mul_sub (fun _ _ ↦ ENNReal.ofReal_ne_top)]

end GaussianFisherInfoDistance

section SteinDensity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The canonical *Stein density* `p_F(x) := ∫ ω, 1_{x < F(ω)} H(ω) ∂P` associated to a real
random variable `F` and a Stein weight `H` on a measure space `(Ω, P)`. -/
noncomputable def steinDensity (P : Measure Ω) (F H : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, Set.indicator {ω | x < F ω} H ω ∂P

/-- Definitional unfolding of `steinDensity`. -/
lemma steinDensity_def (P : Measure Ω) (F H : Ω → ℝ) (x : ℝ) :
    steinDensity P F H x = ∫ ω, Set.indicator {ω | x < F ω} H ω ∂P := by rfl

private lemma steinDensity_congr_ae {P : Measure Ω} {F F' H : Ω → ℝ} (hFF' : F =ᵐ[P] F') (x : ℝ) :
    steinDensity P F H x = steinDensity P F' H x :=
  integral_congr_ae (hFF'.mono fun ω hω ↦ by
    by_cases hx : x < F ω
    · have hx' : x < F' ω := hω ▸ hx
      rw [Set.indicator_of_mem (show ω ∈ {ω | x < F ω} from hx),
        Set.indicator_of_mem (show ω ∈ {ω | x < F' ω} from hx')]
    · have hx' : ¬ x < F' ω := hω ▸ hx
      rw [Set.indicator_of_notMem (show ω ∉ {ω | x < F ω} from hx),
        Set.indicator_of_notMem (show ω ∉ {ω | x < F' ω} from hx')])

private lemma abs_steinDensity_le {P : Measure Ω} {F H : Ω → ℝ} (hH : Integrable H P) (x : ℝ) :
    |steinDensity P F H x| ≤ ∫ ω, |H ω| ∂P := by
  rw [steinDensity_def]
  by_cases hint : Integrable (Set.indicator {ω | x < F ω} H) P
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm hH.norm fun ω ↦ ?_)
    change |Set.indicator {ω | x < F ω} H ω| ≤ |H ω|
    by_cases hω : x < F ω <;> simp [hω, abs_nonneg]
  · rw [integral_undef hint, abs_zero]; exact integral_nonneg fun _ ↦ abs_nonneg _

private lemma stronglyMeasurable_steinDensity {P : Measure Ω} [SFinite P] {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH : Integrable H P) :
    StronglyMeasurable (steinDensity P F H) := by
  let F' : Ω → ℝ := hF.mk F
  have hH_m : AEStronglyMeasurable H P := hH.aestronglyMeasurable
  let H' : Ω → ℝ := hH_m.mk H
  have hset : MeasurableSet {p : ℝ × Ω | p.1 < F' p.2} :=
    measurableSet_lt measurable_fst (hF.measurable_mk.comp measurable_snd)
  have hsm : StronglyMeasurable (fun x : ℝ ↦
      ∫ ω, Set.indicator {p : ℝ × Ω | p.1 < F' p.2} (fun p : ℝ × Ω ↦ H' p.2) (x, ω) ∂P) :=
    ((hH_m.stronglyMeasurable_mk.comp_measurable measurable_snd).indicator
      hset).integral_prod_right'
  have heq : (fun x : ℝ ↦
      ∫ ω, Set.indicator {p : ℝ × Ω | p.1 < F' p.2} (fun p : ℝ × Ω ↦ H' p.2) (x, ω) ∂P) =
      steinDensity P F H := by
    ext x
    rw [steinDensity_congr_ae hF.ae_eq_mk x, steinDensity_def]
    refine integral_congr_ae (hH_m.ae_eq_mk.symm.mono fun ω hω ↦ ?_)
    dsimp only
    by_cases hx : x < F' ω
    · rw [Set.indicator_of_mem (show (x, ω) ∈ {p : ℝ × Ω | p.1 < F' p.2} from hx),
        Set.indicator_of_mem (show ω ∈ {ω | x < hF.mk F ω} from hx)]
      exact hω
    · rw [Set.indicator_of_notMem (show (x, ω) ∉ {p : ℝ × Ω | p.1 < F' p.2} from hx),
        Set.indicator_of_notMem (show ω ∉ {ω | x < hF.mk F ω} from hx)]
  exact heq ▸ hsm

private lemma continuousWithinAt_Ici_steinDensity {P : Measure Ω} {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH : Integrable H P) (x : ℝ) :
    ContinuousWithinAt (steinDensity P F H) (Set.Ici x) x := by
  let F' : Ω → ℝ := hF.mk F
  have hcongr (y : ℝ) : steinDensity P F H y = steinDensity P F' H y :=
    steinDensity_congr_ae hF.ae_eq_mk y
  have hconv : Tendsto (fun y : ℝ ↦ ∫ ω, Set.indicator {ω | y < F' ω} H ω ∂P) (𝓝[Set.Ici x] x)
      (𝓝 (∫ ω, Set.indicator {ω | x < F' ω} H ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖H ω‖)
      (Eventually.of_forall fun y ↦
        hH.aestronglyMeasurable.indicator (measurableSet_lt measurable_const hF.measurable_mk))
      (Eventually.of_forall fun y ↦ ae_of_all _ fun ω ↦ by
        by_cases hω : y < F' ω <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hω])
      hH.norm (ae_of_all _ fun ω ↦ ?_)
    by_cases hx : x < F' ω
    · refine tendsto_const_nhds.congr' (Filter.mem_of_superset
        (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx)) fun y (hy : y < F' ω) ↦ by
          simp [Set.indicator_of_mem, hx, hy])
    · refine tendsto_const_nhds.congr'
        (Filter.mem_of_superset self_mem_nhdsWithin fun y hy ↦ by
          simp [Set.indicator_of_notMem, hx, not_lt.mpr ((not_lt.mp hx).trans hy)])
  rw [ContinuousWithinAt, hcongr x, steinDensity_def]
  exact hconv.congr fun y ↦ (hcongr y).symm

/-- Under the Stein integration-by-parts identity `E[f'(F)] = E[f(F) H]`, the expectation of any
continuous compactly supported test function `φ` evaluated at `F` equals its Lebesgue integral
against `steinDensity P F H`. -/
theorem integral_eq_integral_mul_steinDensity_of_hasCompactSupport {P : Measure Ω}
    [IsProbabilityMeasure P] {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    ∫ ω, φ (F ω) ∂P = ∫ x, φ x * steinDensity P F H x := by
  let F' : Ω → ℝ := hF.mk F
  have hF'_m : Measurable F' := hF.measurable_mk
  have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_cs
  obtain ⟨a, ha⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max a 0
  have hφ_zero_left : ∀ u < -R, φ u = 0 := fun u hu ↦ by
    by_contra hne
    have hmem : u ∈ Metric.closedBall (0 : ℝ) a := ha (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [neg_le_abs u, le_max_left a 0, abs_le.mp hmem]
  let Φ : ℝ → ℝ := fun y ↦ ∫ u in (-R)..y, φ u
  have hΦ_hd (y : ℝ) : HasDerivAt Φ (φ y) y :=
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable _ _)
      (hφ_cont.stronglyMeasurableAtFilter _ _) hφ_cont.continuousAt
  have hΦ_der : deriv Φ = φ := funext fun y ↦ (hΦ_hd y).deriv
  have hΦ_c1 : ContDiff ℝ 1 Φ :=
    contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hΦ_hd y).differentiableAt, hΦ_der ▸ hφ_cont⟩
  have hΦ_bdd : ∃ A, ∀ y, |Φ y| ≤ A := ⟨∫ u, |φ u|, fun y ↦ by
    dsimp only [Φ]
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    have hle := setIntegral_le_integral (μ := volume) (s := Set.uIoc (-R) y)
      hφ_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    simpa only [Real.norm_eq_abs] using hle⟩
  obtain ⟨B, hB⟩ := hφ_cs.exists_bound_of_continuous hφ_cont
  have hΦ_der_bdd : ∃ B', ∀ y, |deriv Φ y| ≤ B' := ⟨B, fun y ↦ by
    rw [hΦ_der, ← Real.norm_eq_abs]; exact hB y⟩
  have hΦ_eq_Iio (y : ℝ) : Φ y = ∫ u, Set.indicator (Set.Iio y) φ u := by
    rw [integral_indicator measurableSet_Iio]
    rcases lt_trichotomy (-R) y with hy | rfl | hy
    · have hpart : Set.Iio y = Set.Iic (-R) ∪ Set.Ioo (-R) y := (Set.Iic_union_Ioo_eq_Iio hy).symm
      have hdisj : Disjoint (Set.Iic (-R)) (Set.Ioo (-R) y) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2.1
      rw [show Φ y = ∫ u in Set.Ioo (-R) y, φ u by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le],
        hpart, setIntegral_union hdisj measurableSet_Ioo hφ_int.integrableOn hφ_int.integrableOn]
      have hzero : ∫ u in Set.Iic (-R), φ u = 0 := by
        rw [integral_Iic_eq_integral_Iio]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hφ_zero_left u hu
      rw [hzero, zero_add]
    · rw [show Φ (-R) = 0 from intervalIntegral.integral_same,
        setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hφ_zero_left u hu]
    · rw [show Φ y = 0 by
            dsimp only [Φ]
            rw [intervalIntegral.integral_of_ge hy.le, integral_Ioc_eq_integral_Ioo,
              setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioo y (-R))
                (fun u hu ↦ hφ_zero_left u hu.2), neg_zero],
        setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hφ_zero_left u (lt_trans hu hy)]
  have hstep := hstein Φ hΦ_c1 hΦ_bdd hΦ_der_bdd
  rw [hΦ_der] at hstep
  have hprod_int : Integrable (fun p : Ω × ℝ ↦
      Set.indicator {p : Ω × ℝ | p.2 < F' p.1} (fun p : Ω × ℝ ↦ φ p.2 * H p.1) p)
      (P.prod volume) := by
    have hset : MeasurableSet {p : Ω × ℝ | p.2 < F' p.1} :=
      measurableSet_lt measurable_snd (hF'_m.comp measurable_fst)
    refine (hH.abs.mul_prod hφ_int.abs).mono'
      (((hφ_cont.measurable.comp measurable_snd).aestronglyMeasurable.mul
        (hH.aestronglyMeasurable.comp_fst)).indicator hset)
      (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p.2 < F' p.1
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, mul_comm]
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc
    ∫ ω, φ (F ω) ∂P = ∫ ω, Φ (F ω) * H ω ∂P := hstep
    _ = ∫ ω, Φ (F' ω) * H ω ∂P :=
        integral_congr_ae (hF.ae_eq_mk.mono fun ω hω ↦ by dsimp only; rw [hω])
    _ = ∫ ω, ∫ u, Set.indicator {p : Ω × ℝ | p.2 < F' p.1}
          (fun p : Ω × ℝ ↦ φ p.2 * H p.1) (ω, u) ∂volume ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [hΦ_eq_Iio (F' ω), ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        by_cases hu : u < F' ω
        · rw [Set.indicator_of_mem (show u ∈ Set.Iio (F' ω) from hu),
            Set.indicator_of_mem (show (ω, u) ∈ {p : Ω × ℝ | p.2 < F' p.1} from hu)]
        · rw [Set.indicator_of_notMem (show u ∉ Set.Iio (F' ω) from hu), zero_mul,
            Set.indicator_of_notMem (show (ω, u) ∉ {p : Ω × ℝ | p.2 < F' p.1} from hu)]
    _ = ∫ u, ∫ ω, Set.indicator {p : Ω × ℝ | p.2 < F' p.1}
          (fun p : Ω × ℝ ↦ φ p.2 * H p.1) (ω, u) ∂P ∂volume :=
        integral_integral_swap hprod_int
    _ = ∫ u, φ u * steinDensity P F H u := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [steinDensity_congr_ae hF.ae_eq_mk u, steinDensity_def, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        by_cases hu : u < F' ω
        · rw [Set.indicator_of_mem (show (ω, u) ∈ {p : Ω × ℝ | p.2 < F' p.1} from hu),
            Set.indicator_of_mem (show ω ∈ {ω | u < hF.mk F ω} from hu)]
        · rw [Set.indicator_of_notMem (show (ω, u) ∉ {p : Ω × ℝ | p.2 < F' p.1} from hu),
            Set.indicator_of_notMem (show ω ∉ {ω | u < hF.mk F ω} from hu), mul_zero]

/-- Under Stein integration by parts, the canonical Stein density `steinDensity P F H` is
nonnegative everywhere on `ℝ`. -/
theorem steinDensity_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P)
    (x : ℝ) : 0 ≤ steinDensity P F H x := by
  by_contra hlt
  push Not at hlt
  have hmem : {u : ℝ | steinDensity P F H u < 0} ∈ 𝓝[Set.Ici x] x :=
    (continuousWithinAt_Ici_steinDensity hF hH x).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hlt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  let r : ℝ := δ / 4
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  let c : ℝ := x + r
  let φ : ℝ → ℝ := fun u ↦ max 0 (r - |u - c|)
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_nn (u : ℝ) : 0 ≤ φ u := le_max_left _ _
  have hφ_zero_out {u : ℝ} (hu : u ∉ Set.Icc x (x + 2 * r)) : φ u = 0 := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    dsimp only [φ, c]; apply max_eq_left
    rcases hu with h1 | h2
    · linarith [neg_le_abs (u - (x + r))]
    · linarith [le_abs_self (u - (x + r))]
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x) (b := x + 2 * r))
      fun u hu ↦ by by_contra hnot; exact hu (hφ_zero_out hnot)
  have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_cs
  have hneg_on {u : ℝ} (hu : u ∈ Set.Icc x (x + 2 * r)) : steinDensity P F H u < 0 := by
    refine hδ ⟨?_, hu.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    dsimp only [r] at hu ⊢; linarith [hu.2]
  have hprod_int : Integrable (fun u ↦ -(φ u * steinDensity P F H u)) volume := by
    refine (hφ_int.norm.const_mul (∫ ω, |H ω| ∂P)).mono'
      ((hφ_cont.measurable.aestronglyMeasurable.mul
        (stronglyMeasurable_steinDensity hF hH).aestronglyMeasurable).neg)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_neg, abs_mul, Real.norm_eq_abs, mul_comm (∫ ω, |H ω| ∂P)]
    exact mul_le_mul_of_nonneg_left (abs_steinDensity_le hH u) (abs_nonneg _)
  have hneg_nn (u : ℝ) : 0 ≤ -(φ u * steinDensity P F H u) := by
    by_cases hu : u ∈ Set.Icc x (x + 2 * r)
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hφ_nn u) (hneg_on hu).le)
    · rw [hφ_zero_out hu, zero_mul, neg_zero]
  have hsupp : Set.Ioo x (x + 2 * r) ⊆
      Function.support (fun u ↦ -(φ u * steinDensity P F H u)) := by
    intro u hu
    rw [Function.mem_support, neg_ne_zero]
    have hφ_pos : 0 < φ u := by
      dsimp only [φ, c]; refine lt_max_of_lt_right ?_
      rw [sub_pos, abs_lt]; constructor <;> linarith [hu.1, hu.2]
    exact (mul_neg_of_pos_of_neg hφ_pos (hneg_on ⟨hu.1.le, hu.2.le⟩)).ne
  have hpos_int : 0 < ∫ u, -(φ u * steinDensity P F H u) := by
    rw [integral_pos_iff_support_of_nonneg hneg_nn hprod_int]
    refine lt_of_lt_of_le ?_ (measure_mono hsupp)
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have h0_le : 0 ≤ ∫ u, φ u * steinDensity P F H u := by
    rw [← integral_eq_integral_mul_steinDensity_of_hasCompactSupport hF hH hstein hφ_cont hφ_cs]
    exact integral_nonneg fun ω ↦ hφ_nn (F ω)
  rw [integral_neg] at hpos_int; linarith

/-- **Stein density law representation**: under Stein integration by parts, the law `P.map F` is
absolutely continuous with respect to Lebesgue measure on `ℝ` with density `steinDensity P F H`. -/
theorem map_eq_withDensity_steinDensity {P : Measure Ω} [IsProbabilityMeasure P] {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    P.map F = volume.withDensity (fun x ↦ ENNReal.ofReal (steinDensity P F H x)) := by
  let p : ℝ → ℝ := steinDensity P F H
  have hp_meas : Measurable p := (stronglyMeasurable_steinDensity hF hH).measurable
  have hp_nn : ∀ x, 0 ≤ p x := steinDensity_nonneg hF hH hstein
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have hν_loc : IsLocallyFiniteMeasure ν := by
    refine ⟨fun x ↦ ⟨Set.Ioo (x - 1) (x + 1), isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, ?_⟩⟩
    dsimp only [ν]; rw [withDensity_apply _ measurableSet_Ioo]
    refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun u _ ↦
      ENNReal.ofReal_le_ofReal ((le_abs_self (p u)).trans (abs_steinDensity_le hH u))) ?_
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have h1 : ∫ x, f x ∂(P.map F) = ∫ x, f x * steinDensity P F H x := by
    rw [integral_map (f := fun x ↦ f x) hF f.continuous.aestronglyMeasurable]
    exact integral_eq_integral_mul_steinDensity_of_hasCompactSupport hF hH hstein
      f.continuous f.hasCompactSupport
  have h2 : ∫ x, f x ∂ν = ∫ x, f x * steinDensity P F H x := by
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (f : ℝ → ℝ)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x), mul_comm])
  exact h1.trans h2.symm

/-- Under Stein integration by parts, `steinDensity P F H` is Lebesgue integrable on `ℝ`. -/
theorem integrable_steinDensity {P : Measure Ω} [IsProbabilityMeasure P] {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    Integrable (steinDensity P F H) volume := by
  have : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance
  have hlint : ∫⁻ x, ENNReal.ofReal (steinDensity P F H x) = 1 := by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ Set.univ)
      (map_eq_withDensity_steinDensity hF hH hstein)
    simpa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ] using h1.symm
  refine ⟨(stronglyMeasurable_steinDensity hF hH).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (steinDensity_nonneg hF hH hstein x), hlint]
  exact ENNReal.one_lt_top

/-- Under Stein integration by parts, `steinDensity P F H` has unit Lebesgue integral on `ℝ`. -/
theorem integral_steinDensity_eq_one {P : Measure Ω} [IsProbabilityMeasure P] {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    ∫ x, steinDensity P F H x = 1 := by
  have : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance
  have hlint : ∫⁻ x, ENNReal.ofReal (steinDensity P F H x) = 1 := by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ Set.univ)
      (map_eq_withDensity_steinDensity hF hH hstein)
    simpa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ] using h1.symm
  have hof := ofReal_integral_eq_lintegral_ofReal (integrable_steinDensity hF hH hstein)
    (ae_of_all _ (steinDensity_nonneg hF hH hstein))
  rw [hlint, ← ENNReal.ofReal_one] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (steinDensity_nonneg hF hH hstein)) zero_le_one).mp hof

/-- Under Stein integration by parts, the law of `F` is atomless: `P {ω | F ω = x} = 0` for every
`x : ℝ`. -/
theorem measure_preimage_singleton_eq_zero_of_stein_ibp {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P)
    (x : ℝ) : P {ω | F ω = x} = 0 := by
  have hmap_sing : (P.map F) {x} = 0 := by
    rw [map_eq_withDensity_steinDensity hF hH hstein,
      withDensity_apply _ (measurableSet_singleton x), lintegral_singleton _ x,
      measure_singleton, mul_zero]
  have hpre : P (hF.mk F ⁻¹' {x}) = 0 := by
    rw [← Measure.map_apply hF.measurable_mk (measurableSet_singleton x),
      ← Measure.map_congr hF.ae_eq_mk]
    exact hmap_sing
  have hae : P {ω | F ω = x} = P (hF.mk F ⁻¹' {x}) :=
    measure_congr (hF.ae_eq_mk.mono fun ω hω ↦ by simp [hω])
  rw [hae, hpre]

/-- Under Stein integration by parts, `steinDensity P F H` is continuous everywhere on `ℝ`. -/
theorem continuous_steinDensity {P : Measure Ω} [IsProbabilityMeasure P] {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    Continuous (steinDensity P F H) := by
  let F' : Ω → ℝ := hF.mk F
  have hF'_m : Measurable F' := hF.measurable_mk
  rw [continuous_iff_continuousAt]; intro x
  have hcongr (y : ℝ) : steinDensity P F H y = steinDensity P F' H y :=
    steinDensity_congr_ae hF.ae_eq_mk y
  have hne_ae : ∀ᵐ ω ∂P, F' ω ≠ x := by
    have hae : P {ω | F' ω = x} = P {ω | F ω = x} :=
      measure_congr (hF.ae_eq_mk.symm.mono fun ω hω ↦ by
        change F' ω = x ↔ F ω = x; dsimp only [F']; rw [hω])
    have h0' : P {ω | F' ω = x} = 0 :=
      hae.trans (measure_preimage_singleton_eq_zero_of_stein_ibp hF hH hstein x)
    exact ae_iff.mpr (by simpa using h0')
  have hconv : Tendsto (fun y : ℝ ↦ ∫ ω, Set.indicator {ω | y < F' ω} H ω ∂P) (𝓝 x)
      (𝓝 (∫ ω, Set.indicator {ω | x < F' ω} H ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖H ω‖)
      (Eventually.of_forall fun y ↦
        hH.aestronglyMeasurable.indicator (measurableSet_lt measurable_const hF'_m))
      (Eventually.of_forall fun y ↦ ae_of_all _ fun ω ↦ by
        by_cases hω : y < F' ω <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hω])
      hH.norm (hne_ae.mono fun ω hω ↦ ?_)
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · refine tendsto_const_nhds.congr'
        (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hlt) fun y (hy : F' ω < y) ↦ by
          simp [Set.indicator_of_notMem, not_lt.mpr hlt.le, not_lt.mpr hy.le])
    · refine tendsto_const_nhds.congr'
        (Filter.mem_of_superset (isOpen_Iio.mem_nhds hgt) fun y (hy : y < F' ω) ↦ by
          simp [Set.indicator_of_mem, hgt, hy])
  rw [ContinuousAt, hcongr x, steinDensity_def]
  exact hconv.congr fun y ↦ (hcongr y).symm

end SteinDensity

section SteinCondExp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The canonical Radon–Nikodym representative `w(x) = E[H | F = x]` of the conditional
expectation of `H` given `F`, constructed as the difference of Radon–Nikodym derivatives of the
positive and negative `H`-weighted pushforward measures with respect to `P.map F`. -/
noncomputable def steinCondExpWeight (P : Measure Ω) (F H : Ω → ℝ) (x : ℝ) : ℝ :=
  (((P.withDensity fun ω ↦ ENNReal.ofReal (H ω)).map F).rnDeriv (P.map F) x).toReal -
    (((P.withDensity fun ω ↦ ENNReal.ofReal (-H ω)).map F).rnDeriv (P.map F) x).toReal

/-- Definitional unfolding of `steinCondExpWeight`. -/
lemma steinCondExpWeight_def (P : Measure Ω) (F H : Ω → ℝ) (x : ℝ) :
    steinCondExpWeight P F H x =
      (((P.withDensity fun ω ↦ ENNReal.ofReal (H ω)).map F).rnDeriv (P.map F) x).toReal -
        (((P.withDensity fun ω ↦ ENNReal.ofReal (-H ω)).map F).rnDeriv (P.map F) x).toReal := by
  rfl

/-- `steinCondExpWeight P F H` is Borel measurable on `ℝ`. -/
theorem measurable_steinCondExpWeight (P : Measure Ω) (F H : Ω → ℝ) :
    Measurable (steinCondExpWeight P F H) :=
  ((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal)

/-- Whenever `H` is `P`-integrable, `steinCondExpWeight P F H` is integrable with respect to the
pushforward measure `P.map F`. -/
theorem integrable_steinCondExpWeight {P : Measure Ω} {F H : Ω → ℝ} (hH : Integrable H P) :
    Integrable (steinCondExpWeight P F H) (P.map F) := by
  have : IsFiniteMeasure (P.withDensity fun ω ↦ ENNReal.ofReal (H ω)) :=
    isFiniteMeasure_withDensity_ofReal hH.hasFiniteIntegral
  have : IsFiniteMeasure (P.withDensity fun ω ↦ ENNReal.ofReal (-H ω)) :=
    isFiniteMeasure_withDensity_ofReal hH.neg.hasFiniteIntegral
  have : IsFiniteMeasure ((P.withDensity fun ω ↦ ENNReal.ofReal (H ω)).map F) :=
    Measure.isFiniteMeasure_map _ F
  have : IsFiniteMeasure ((P.withDensity fun ω ↦ ENNReal.ofReal (-H ω)).map F) :=
    Measure.isFiniteMeasure_map _ F
  exact Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv

/-- **Conditional-expectation set-integral identity**: for any finite measure `P`, `AEMeasurable`
map `F`, `P`-integrable `H`, and Borel set `s : Set ℝ`,
`∫ x in s, steinCondExpWeight P F H x ∂(P.map F) = ∫ ω in F ⁻¹' s, H ω ∂P`. -/
theorem setIntegral_steinCondExpWeight {P : Measure Ω} [IsFiniteMeasure P] {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH : Integrable H P) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, steinCondExpWeight P F H x ∂(P.map F) = ∫ ω in F ⁻¹' s, H ω ∂P := by
  let νp : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (H ω)
  let νn : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (-H ω)
  have hνp_fin : IsFiniteMeasure νp := isFiniteMeasure_withDensity_ofReal hH.hasFiniteIntegral
  have hνn_fin : IsFiniteMeasure νn := isFiniteMeasure_withDensity_ofReal hH.neg.hasFiniteIntegral
  have hμp_fin : IsFiniteMeasure (νp.map F) := Measure.isFiniteMeasure_map νp F
  have hμn_fin : IsFiniteMeasure (νn.map F) := Measure.isFiniteMeasure_map νn F
  have hmap_fin : IsFiniteMeasure (P.map F) := Measure.isFiniteMeasure_map P F
  have hνp_ac : νp ≪ P := withDensity_absolutelyContinuous P _
  have hνn_ac : νn ≪ P := withDensity_absolutelyContinuous P _
  have hμp_ac : νp.map F ≪ P.map F := hνp_ac.map_of_aemeasurable hF
  have hμn_ac : νn.map F ≪ P.map F := hνn_ac.map_of_aemeasurable hF
  have hF'm : Measurable (hF.mk F) := hF.measurable_mk
  have hpre_m : MeasurableSet (hF.mk F ⁻¹' s) := hF'm hs
  have hset_ae : (F ⁻¹' s : Set Ω) =ᵐ[P] hF.mk F ⁻¹' s :=
    hF.ae_eq_mk.mono fun ω hω ↦ by simp [Set.mem_preimage, hω]
  have hμp_eval : (νp.map F) s = ∫⁻ ω in hF.mk F ⁻¹' s, ENNReal.ofReal (H ω) ∂P := by
    rw [Measure.map_congr (hνp_ac hF.ae_eq_mk), Measure.map_apply hF'm hs,
      withDensity_apply _ hpre_m]
  have hμn_eval : (νn.map F) s = ∫⁻ ω in hF.mk F ⁻¹' s, ENNReal.ofReal (-H ω) ∂P := by
    rw [Measure.map_congr (hνn_ac hF.ae_eq_mk), Measure.map_apply hF'm hs,
      withDensity_apply _ hpre_m]
  have hsub : ∫ x in s, steinCondExpWeight P F H x ∂(P.map F) =
      (∫ x in s, ((νp.map F).rnDeriv (P.map F) x).toReal ∂(P.map F)) -
        (∫ x in s, ((νn.map F).rnDeriv (P.map F) x).toReal ∂(P.map F)) :=
    integral_sub Measure.integrable_toReal_rnDeriv.integrableOn
      Measure.integrable_toReal_rnDeriv.integrableOn
  rw [hsub, Measure.setIntegral_toReal_rnDeriv hμp_ac s,
    Measure.setIntegral_toReal_rnDeriv hμn_ac s, measureReal_def, measureReal_def, hμp_eval,
    hμn_eval, ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hH.integrableOn,
    Measure.restrict_congr_set hset_ae.symm]

private lemma integral_mul_rnDeriv_withDensity_ofReal {P : Measure Ω} [IsFiniteMeasure P]
    {F K : Ω → ℝ} (hF : AEMeasurable F P) (hK : Integrable K P) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (P.map F)) :
    let ν : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (K ω)
    ∫ x, g x * ((ν.map F).rnDeriv (P.map F) x).toReal ∂(P.map F) =
      ∫ ω, g (F ω) * (ENNReal.ofReal (K ω)).toReal ∂P := by
  intro ν
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hK.hasFiniteIntegral
  have hμ_fin : IsFiniteMeasure (ν.map F) := Measure.isFiniteMeasure_map ν F
  have hmap_fin : IsFiniteMeasure (P.map F) := Measure.isFiniteMeasure_map P F
  have hν_ac : ν ≪ P := withDensity_absolutelyContinuous P _
  have hμ_ac : ν.map F ≪ P.map F := hν_ac.map_of_aemeasurable hF
  have hK_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (K ω)) P :=
    hK.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  calc
    ∫ x, g x * ((ν.map F).rnDeriv (P.map F) x).toReal ∂(P.map F) =
        ∫ x, ((ν.map F).rnDeriv (P.map F) x).toReal • g x ∂(P.map F) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [smul_eq_mul, mul_comm]
    _ = ∫ x, g x ∂((P.map F).withDensity ((ν.map F).rnDeriv (P.map F))) :=
      (integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        (Measure.rnDeriv_lt_top _ _) g).symm
    _ = ∫ x, g x ∂(ν.map F) := by rw [Measure.withDensity_rnDeriv_eq _ _ hμ_ac]
    _ = ∫ ω, g (F ω) ∂ν := integral_map (hF.mono_ac hν_ac) (hg.mono_ac hμ_ac)
    _ = ∫ ω, (ENNReal.ofReal (K ω)).toReal • g (F ω) ∂P :=
      integral_withDensity_eq_integral_toReal_smul₀ hK_aem
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun ω ↦ g (F ω))
    _ = ∫ ω, g (F ω) * (ENNReal.ofReal (K ω)).toReal ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [smul_eq_mul, mul_comm]

/-- Bounded test-function conditional-expectation identity for `steinCondExpWeight`: for every
bounded `AEStronglyMeasurable` function `g : ℝ → ℝ`,
`∫ x, g x * steinCondExpWeight P F H x ∂(P.map F) = ∫ ω, g (F ω) * H ω ∂P`. -/
theorem integral_mul_steinCondExpWeight_of_bdd {P : Measure Ω} [IsFiniteMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (P.map F)) (hbdd : ∃ A, ∀ x, |g x| ≤ A) :
    ∫ x, g x * steinCondExpWeight P F H x ∂(P.map F) = ∫ ω, g (F ω) * H ω ∂P := by
  obtain ⟨A, hA⟩ := hbdd
  let νp : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (H ω)
  let νn : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (-H ω)
  have hνp_fin : IsFiniteMeasure νp := isFiniteMeasure_withDensity_ofReal hH.hasFiniteIntegral
  have hνn_fin : IsFiniteMeasure νn := isFiniteMeasure_withDensity_ofReal hH.neg.hasFiniteIntegral
  have hμp_fin : IsFiniteMeasure (νp.map F) := Measure.isFiniteMeasure_map νp F
  have hμn_fin : IsFiniteMeasure (νn.map F) := Measure.isFiniteMeasure_map νn F
  have hint_lhs_p : Integrable (fun x ↦ g x * ((νp.map F).rnDeriv (P.map F) x).toReal) (P.map F) :=
    (Measure.integrable_toReal_rnDeriv).bdd_mul hg
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hA x)
  have hint_lhs_n : Integrable (fun x ↦ g x * ((νn.map F).rnDeriv (P.map F) x).toReal) (P.map F) :=
    (Measure.integrable_toReal_rnDeriv).bdd_mul hg
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hA x)
  have hgF : AEStronglyMeasurable (fun ω ↦ g (F ω)) P := hg.comp_aemeasurable hF
  have hint_Hp : Integrable (fun ω ↦ (ENNReal.ofReal (H ω)).toReal) P := by
    refine hH.abs.mono'
      hH.aestronglyMeasurable.aemeasurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hω : 0 ≤ H ω
    · rw [ENNReal.toReal_ofReal hω]; exact le_abs_self _
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hω), ENNReal.toReal_zero]; exact abs_nonneg _
  have hint_Hn : Integrable (fun ω ↦ (ENNReal.ofReal (-H ω)).toReal) P := by
    refine hH.abs.mono'
      hH.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hω : 0 ≤ -H ω
    · rw [ENNReal.toReal_ofReal hω]; exact (le_abs_self (-H ω)).trans_eq (abs_neg _)
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hω), ENNReal.toReal_zero]; exact abs_nonneg _
  have hint_rhs_p : Integrable (fun ω ↦ g (F ω) * (ENNReal.ofReal (H ω)).toReal) P :=
    hint_Hp.bdd_mul hgF (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hA (F ω))
  have hint_rhs_n : Integrable (fun ω ↦ g (F ω) * (ENNReal.ofReal (-H ω)).toReal) P :=
    hint_Hn.bdd_mul hgF (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hA (F ω))
  calc
    ∫ x, g x * steinCondExpWeight P F H x ∂(P.map F) =
        ∫ x, (g x * ((νp.map F).rnDeriv (P.map F) x).toReal -
          g x * ((νn.map F).rnDeriv (P.map F) x).toReal) ∂(P.map F) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [steinCondExpWeight_def, mul_sub]
    _ = (∫ x, g x * ((νp.map F).rnDeriv (P.map F) x).toReal ∂(P.map F)) -
          (∫ x, g x * ((νn.map F).rnDeriv (P.map F) x).toReal ∂(P.map F)) :=
      integral_sub hint_lhs_p hint_lhs_n
    _ = (∫ ω, g (F ω) * (ENNReal.ofReal (H ω)).toReal ∂P) -
          (∫ ω, g (F ω) * (ENNReal.ofReal (-H ω)).toReal ∂P) := by
      rw [integral_mul_rnDeriv_withDensity_ofReal (K := H) hF hH hg,
        integral_mul_rnDeriv_withDensity_ofReal (K := fun ω ↦ -H ω) hF hH.neg hg]
    _ = ∫ ω, (g (F ω) * (ENNReal.ofReal (H ω)).toReal -
          g (F ω) * (ENNReal.ofReal (-H ω)).toReal) ∂P := (integral_sub hint_rhs_p hint_rhs_n).symm
    _ = ∫ ω, g (F ω) * H ω ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [← mul_sub]
      congr 1
      by_cases hω : 0 ≤ H ω
      · rw [ENNReal.toReal_ofReal hω, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hω),
          ENNReal.toReal_zero, sub_zero]
      · have hle : H ω ≤ 0 := le_of_not_ge hω
        rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (neg_nonneg.mpr hle), zero_sub, neg_neg]

/-- Almost-everywhere uniqueness of the `L¹(P.map F)` conditional-expectation density: any
`P.map F`-integrable function `w` satisfying the conditional-expectation set-integral identity
agrees `(P.map F)`-almost everywhere with `steinCondExpWeight P F H`. -/
theorem ae_eq_steinCondExpWeight_of_setIntegral_eq {P : Measure Ω} [IsFiniteMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P) {w : ℝ → ℝ}
    (hw : Integrable w (P.map F))
    (hset : ∀ s : Set ℝ, MeasurableSet s →
      ∫ x in s, w x ∂(P.map F) = ∫ ω in F ⁻¹' s, H ω ∂P) :
    w =ᵐ[P.map F] steinCondExpWeight P F H := by
  have : IsFiniteMeasure (P.map F) := Measure.isFiniteMeasure_map P F
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := P.map F)
    (fun _ _ _ ↦ hw.integrableOn)
    (fun _ _ _ ↦ (integrable_steinCondExpWeight hH).integrableOn)
    fun s hs _ ↦ ?_
  rw [hset s hs, setIntegral_steinCondExpWeight hF hH hs]

/-- When `F = id`, the conditional-expectation weight `steinCondExpWeight P id H` agrees `P`-almost
everywhere with `H`. -/
theorem steinCondExpWeight_id_ae_eq {P : Measure ℝ} [IsFiniteMeasure P] {H : ℝ → ℝ}
    (hH : Integrable H P) :
    steinCondExpWeight P id H =ᵐ[P] H := by
  have h := ae_eq_steinCondExpWeight_of_setIntegral_eq (P := P) (F := id) (H := H)
    aemeasurable_id hH (by simpa using hH) (fun s _ ↦ by simp)
  simpa using h.symm

/-- **`L¹` Stein integration-by-parts score identity**: under Stein integration by parts with only
`H ∈ L¹(P)`, `steinCondExpWeight P F H` satisfies `E[f'(F)] = ∫ f(x) w(x) d(P.map F)` for every
bounded `C¹` test function `f` with bounded derivative. -/
theorem integral_deriv_eq_integral_mul_steinCondExpWeight {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hA : ∃ A, ∀ x, |f x| ≤ A)
    (hB : ∃ B, ∀ x, |deriv f x| ≤ B) :
    ∫ x, deriv f x ∂(P.map F) = ∫ x, f x * steinCondExpWeight P F H x ∂(P.map F) := by
  rw [integral_map hF (hf.continuous_deriv le_rfl).aestronglyMeasurable, hstein f hf hA hB,
    ← integral_mul_steinCondExpWeight_of_bdd hF hH hf.continuous.aestronglyMeasurable hA]

/-- Under Stein integration by parts with `H ∈ L¹(P)`, the product
`u ↦ steinCondExpWeight P F H u * steinDensity P F H u` is Lebesgue integrable on `ℝ`. -/
theorem integrable_steinCondExpWeight_mul_steinDensity {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    Integrable (fun u ↦ steinCondExpWeight P F H u * steinDensity P F H u) volume := by
  have hw : Integrable (steinCondExpWeight P F H) (P.map F) := integrable_steinCondExpWeight hH
  rw [map_eq_withDensity_steinDensity hF hH hstein] at hw
  have hp_meas : Measurable (steinDensity P F H) :=
    (stronglyMeasurable_steinDensity hF hH).measurable
  have hp_nn : ∀ u, 0 ≤ steinDensity P F H u := steinDensity_nonneg hF hH hstein
  have hw' := (integrable_withDensity_iff_integrable_smul' hp_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hw
  refine hw'.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn u), mul_comm]

/-- **`L¹` tail-integral representation of the Stein density**: under Stein integration by parts
with only `H ∈ L¹(P)`, for every `x : ℝ`,
`steinDensity P F H x = ∫ u in Set.Ioi x, steinCondExpWeight P F H u * steinDensity P F H u`. -/
theorem steinDensity_eq_setIntegral_Ioi_mul_steinCondExpWeight {P : Measure Ω}
    [IsProbabilityMeasure P] {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) (x : ℝ) :
    steinDensity P F H x =
      ∫ u in Set.Ioi x, steinCondExpWeight P F H u * steinDensity P F H u := by
  have hF'm : Measurable (hF.mk F) := hF.measurable_mk
  have hset_ae : (hF.mk F ⁻¹' Set.Ioi x : Set Ω) =ᵐ[P] F ⁻¹' Set.Ioi x :=
    hF.ae_eq_mk.symm.mono fun ω hω ↦ by simp [Set.mem_preimage, hω]
  have hp_meas : Measurable (steinDensity P F H) :=
    (stronglyMeasurable_steinDensity hF hH).measurable
  have hp_nn : ∀ u, 0 ≤ steinDensity P F H u := steinDensity_nonneg hF hH hstein
  calc
    steinDensity P F H x = steinDensity P (hF.mk F) H x := steinDensity_congr_ae hF.ae_eq_mk x
    _ = ∫ ω in hF.mk F ⁻¹' Set.Ioi x, H ω ∂P := by
      rw [steinDensity_def, ← integral_indicator (hF'm measurableSet_Ioi)]; rfl
    _ = ∫ ω in F ⁻¹' Set.Ioi x, H ω ∂P := by rw [Measure.restrict_congr_set hset_ae]
    _ = ∫ u in Set.Ioi x, steinCondExpWeight P F H u ∂(P.map F) :=
      (setIntegral_steinCondExpWeight hF hH measurableSet_Ioi).symm
    _ = ∫ u in Set.Ioi x, steinCondExpWeight P F H u ∂(volume.withDensity fun y ↦
          ENNReal.ofReal (steinDensity P F H y)) := by
      rw [map_eq_withDensity_steinDensity hF hH hstein]
    _ = ∫ u in Set.Ioi x, steinCondExpWeight P F H u * steinDensity P F H u := by
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hp_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (steinCondExpWeight P F H) measurableSet_Ioi]
      refine setIntegral_congr_ae measurableSet_Ioi (ae_of_all _ fun u _ ↦ ?_)
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn u), mul_comm]

/-- **Absolute-continuity interval-integral identity**: whenever `w * steinDensity P F H` is
Lebesgue integrable and represents `steinDensity P F H` as its upper tail integral, then
`steinDensity P F H b - steinDensity P F H a = -∫ u in a..b, w u * steinDensity P F H u` for all
`a, b : ℝ`. -/
theorem steinDensity_sub_eq_neg_intervalIntegral {P : Measure Ω} {F H : Ω → ℝ} {w : ℝ → ℝ}
    (hw_int : Integrable (fun u ↦ w u * steinDensity P F H u) volume)
    (hrep : ∀ x : ℝ, steinDensity P F H x = ∫ u in Set.Ioi x, w u * steinDensity P F H u)
    (a b : ℝ) :
    steinDensity P F H b - steinDensity P F H a =
      -∫ u in a..b, w u * steinDensity P F H u := by
  rw [hrep b, hrep a, ← neg_sub,
    intervalIntegral.integral_Ioi_sub_Ioi' hw_int.integrableOn hw_int.integrableOn]

/-- Under Stein integration by parts with only `H ∈ L¹(P)`, `steinDensity P F H` is globally
absolutely continuous on every compact interval `[a, b]` with Lebesgue integrable derivative
`u ↦ -(steinCondExpWeight P F H u * steinDensity P F H u)`. -/
theorem steinDensity_sub_eq_neg_intervalIntegral_steinCondExpWeight {P : Measure Ω}
    [IsProbabilityMeasure P] {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) (a b : ℝ) :
    steinDensity P F H b - steinDensity P F H a =
      -∫ u in a..b, steinCondExpWeight P F H u * steinDensity P F H u :=
  steinDensity_sub_eq_neg_intervalIntegral
    (integrable_steinCondExpWeight_mul_steinDensity hF hH hstein)
    (steinDensity_eq_setIntegral_Ioi_mul_steinCondExpWeight hF hH hstein) a b

/-- **`L¹` conditional-expectation score and absolute-continuity representation of the Stein
density**: under Stein integration by parts with only `H ∈ L¹(P)` (without requiring `H ∈ L²(P)`),
there exists a Borel measurable `w ∈ L¹(P.map F)` representing the conditional expectation
`E[H | F = ·]` such that `w * steinDensity P F H ∈ L¹(volume)`,
`steinDensity P F H x = ∫_{x}^{∞} w(u) p_F(u) du` for all `x : ℝ`, and
`steinDensity P F H b - steinDensity P F H a = -∫_a^b w(u) p_F(u) du` for all `a, b : ℝ`. -/
theorem exists_condExp_score_of_stein_ibp {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    ∃ w : ℝ → ℝ, Measurable w ∧ Integrable w (P.map F) ∧
      (∀ s : Set ℝ, MeasurableSet s →
        ∫ x in s, w x ∂(P.map F) = ∫ ω in F ⁻¹' s, H ω ∂P) ∧
      Integrable (fun u ↦ w u * steinDensity P F H u) volume ∧
      (∀ x : ℝ, steinDensity P F H x = ∫ u in Set.Ioi x, w u * steinDensity P F H u) ∧
      (∀ a b : ℝ, steinDensity P F H b - steinDensity P F H a =
        -∫ u in a..b, w u * steinDensity P F H u) :=
  ⟨steinCondExpWeight P F H,
    measurable_steinCondExpWeight P F H,
    integrable_steinCondExpWeight hH,
    fun _ hs ↦ setIntegral_steinCondExpWeight hF hH hs,
    integrable_steinCondExpWeight_mul_steinDensity hF hH hstein,
    steinDensity_eq_setIntegral_Ioi_mul_steinCondExpWeight hF hH hstein,
    steinDensity_sub_eq_neg_intervalIntegral_steinCondExpWeight hF hH hstein⟩

end SteinCondExp

section SteinScoreProjection

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma mp_mk {P : Measure Ω} {F : Ω → ℝ} (hF : AEMeasurable F P) :
    MeasurePreserving (hF.mk F) P (P.map F) :=
  ⟨hF.measurable_mk, (Measure.map_congr hF.ae_eq_mk).symm⟩

private lemma l2_inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {m : Measure α}
    {u v : Lp ℝ 2 m} {U V : α → ℝ} (hu : (u : α → ℝ) =ᵐ[m] U) (hv : (v : α → ℝ) =ᵐ[m] V) :
    ⟪u, v⟫_ℝ = ∫ x, U x * V x ∂m := by
  rw [L2.inner_def]
  refine integral_congr_ae ((hu.and hv).mono fun x ⟨hx, hy⟩ ↦ ?_)
  dsimp only; rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

private noncomputable def pullMapL2 {P : Measure Ω} {F : Ω → ℝ} (hF : AEMeasurable F P) :
    Lp ℝ 2 (P.map F) →ₗ[ℝ] Lp ℝ 2 P :=
  Lp.compMeasurePreservingₗ (E := ℝ) (p := 2) ℝ (hF.mk F) (mp_mk hF)

private lemma coeFn_pullMapL2 {P : Measure Ω} {F : Ω → ℝ} (hF : AEMeasurable F P)
    (g : Lp ℝ 2 (P.map F)) :
    (pullMapL2 hF g : Ω → ℝ) =ᵐ[P] fun ω ↦ g (F ω) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving g (mp_mk hF), hF.ae_eq_mk] with ω hω hFω
  rw [show pullMapL2 hF g = Lp.compMeasurePreserving (hF.mk F) (mp_mk hF) g from rfl, hω,
    Function.comp_apply, hFω]

private lemma norm_pullMapL2 {P : Measure Ω} {F : Ω → ℝ} (hF : AEMeasurable F P)
    (g : Lp ℝ 2 (P.map F)) : ‖pullMapL2 hF g‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving g (mp_mk hF)

private lemma inner_pullMapL2 {P : Measure Ω} {F : Ω → ℝ} (hF : AEMeasurable F P)
    (g₁ g₂ : Lp ℝ 2 (P.map F)) :
    ⟪pullMapL2 hF g₁, pullMapL2 hF g₂⟫_ℝ = ⟪g₁, g₂⟫_ℝ := by
  have h1 := l2_inner_eq_integral_mul (coeFn_pullMapL2 hF g₁) (coeFn_pullMapL2 hF g₂)
  have h2 := l2_inner_eq_integral_mul
    (Filter.EventuallyEq.rfl : (g₁ : ℝ → ℝ) =ᵐ[P.map F] g₁)
    (Filter.EventuallyEq.rfl : (g₂ : ℝ → ℝ) =ᵐ[P.map F] g₂)
  rw [h1, h2]
  exact (integral_map hF ((Lp.aestronglyMeasurable g₁).mul (Lp.aestronglyMeasurable g₂))).symm

private lemma ae_eq_comp_map {P : Measure Ω} {F : Ω → ℝ} (hF : AEMeasurable F P)
    {g₁ g₂ : ℝ → ℝ} (hg : g₁ =ᵐ[P.map F] g₂) :
    (fun ω ↦ g₁ (F ω)) =ᵐ[P] fun ω ↦ g₂ (F ω) := by
  have hcomp := (mp_mk hF).quasiMeasurePreserving.ae_eq_comp hg
  filter_upwards [hcomp, hF.ae_eq_mk] with ω hω hFω
  dsimp only [Function.comp_apply] at hω
  rw [hFω, hω]

private lemma integrable_comp_mul_of_memLp {P : Measure Ω} {F H : Ω → ℝ} (hF : AEMeasurable F P)
    (hH2 : MemLp H 2 P) (g : Lp ℝ 2 (P.map F)) :
    Integrable (fun ω ↦ g (F ω) * H ω) P :=
  ((Lp.memLp (pullMapL2 hF g)).integrable_mul hH2).congr
    ((coeFn_pullMapL2 hF g).mono fun ω hω ↦ by
      change pullMapL2 hF g ω * H ω = g (F ω) * H ω
      rw [hω])

private lemma abs_integral_comp_mul_le {P : Measure Ω} {F H : Ω → ℝ} (hF : AEMeasurable F P)
    (hH2 : MemLp H 2 P) (g : Lp ℝ 2 (P.map F)) :
    |∫ ω, g (F ω) * H ω ∂P| ≤ ‖hH2.toLp H‖ * ‖g‖ := by
  have heq : ∫ ω, g (F ω) * H ω ∂P = ⟪pullMapL2 hF g, hH2.toLp H⟫_ℝ :=
    (l2_inner_eq_integral_mul (coeFn_pullMapL2 hF g) hH2.coeFn_toLp).symm
  rw [heq]
  exact (abs_real_inner_le_norm (pullMapL2 hF g) (hH2.toLp H)).trans_eq
    (by rw [norm_pullMapL2 hF g, mul_comm])

private noncomputable def steinScoreDual {P : Measure Ω} {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH2 : MemLp H 2 P) : StrongDual ℝ (Lp ℝ 2 (P.map F)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ ω, g (F ω) * H ω ∂P
      map_add' := fun g₁ g₂ ↦ by
        rw [integral_congr_ae ((ae_eq_comp_map hF (Lp.coeFn_add g₁ g₂)).mono fun ω hω ↦ by
          change (g₁ + g₂) (F ω) * H ω = g₁ (F ω) * H ω + g₂ (F ω) * H ω
          dsimp only at hω; rw [hω, Pi.add_apply, add_mul])]
        exact integral_add (integrable_comp_mul_of_memLp hF hH2 g₁)
          (integrable_comp_mul_of_memLp hF hH2 g₂)
      map_smul' := fun c g ↦ by
        rw [integral_congr_ae ((ae_eq_comp_map hF (Lp.coeFn_smul c g)).mono fun ω hω ↦ by
          change (c • g) (F ω) * H ω = c * (g (F ω) * H ω)
          dsimp only at hω; rw [hω, Pi.smul_apply, smul_eq_mul, mul_assoc]),
          integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    ‖hH2.toLp H‖ fun g ↦ by rw [Real.norm_eq_abs]; exact abs_integral_comp_mul_le hF hH2 g

/-- The `L²(P.map F)` Riesz representative `ρ = E[H | F]` of the bounded linear functional
`g ↦ ∫ ω, g (F ω) * H ω ∂P` on `Lp ℝ 2 (P.map F)`. Under Stein integration by parts, this is the
unique Stein location score of `P.map F`. -/
noncomputable def steinLocationScore {P : Measure Ω} {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH2 : MemLp H 2 P) : Lp ℝ 2 (P.map F) :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 (P.map F))).symm (steinScoreDual hF hH2)

/-- Adjoint projection identity for `steinLocationScore`: for every `g ∈ L²(P.map F)`,
`∫ x, g x * steinLocationScore hF hH2 x ∂(P.map F) = ∫ ω, g (F ω) * H ω ∂P`. -/
@[simp]
theorem integral_mul_steinLocationScore {P : Measure Ω} {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH2 : MemLp H 2 P) (g : Lp ℝ 2 (P.map F)) :
    ∫ x, g x * steinLocationScore hF hH2 x ∂(P.map F) = ∫ ω, g (F ω) * H ω ∂P := by
  have hin := l2_inner_eq_integral_mul
    (Filter.EventuallyEq.rfl : (steinLocationScore hF hH2 : ℝ → ℝ) =ᵐ[P.map F]
      steinLocationScore hF hH2)
    (Filter.EventuallyEq.rfl : (g : ℝ → ℝ) =ᵐ[P.map F] g)
  simp_rw [mul_comm (steinLocationScore hF hH2 _) (g _)] at hin
  rw [← hin]
  change ⟪(InnerProductSpace.toDual ℝ (Lp ℝ 2 (P.map F))).symm (steinScoreDual hF hH2), g⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]; rfl

/-- When `H ∈ L²(P)` on a finite measure space, the `L¹` Radon–Nikodym conditional-expectation
weight `steinCondExpWeight P F H` agrees `(P.map F)`-almost everywhere with the `L²` Fréchet–Riesz
location score `steinLocationScore hF hH2`. -/
theorem steinCondExpWeight_ae_eq_steinLocationScore {P : Measure Ω} [IsFiniteMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH2 : MemLp H 2 P) :
    steinCondExpWeight P F H =ᵐ[P.map F] (steinLocationScore hF hH2 : ℝ → ℝ) := by
  have : IsFiniteMeasure (P.map F) := Measure.isFiniteMeasure_map P F
  have hH : Integrable H P := hH2.integrable one_le_two
  have hρ_int : Integrable (steinLocationScore hF hH2 : ℝ → ℝ) (P.map F) :=
    (Lp.memLp (steinLocationScore hF hH2)).integrable one_le_two
  refine (ae_eq_steinCondExpWeight_of_setIntegral_eq hF hH hρ_int fun s hs ↦ ?_).symm
  let g : Lp ℝ 2 (P.map F) :=
    indicatorConstLp 2 hs (measure_ne_top (P.map F) s) (1 : ℝ)
  have hg_ae : (g : ℝ → ℝ) =ᵐ[P.map F] Set.indicator s (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hF'm : Measurable (hF.mk F) := hF.measurable_mk
  have hset_ae : (hF.mk F ⁻¹' s : Set Ω) =ᵐ[P] F ⁻¹' s :=
    hF.ae_eq_mk.symm.mono fun ω hω ↦ by simp [Set.mem_preimage, hω]
  calc
    ∫ x in s, steinLocationScore hF hH2 x ∂(P.map F) =
        ∫ x, g x * steinLocationScore hF hH2 x ∂(P.map F) := by
      rw [← integral_indicator hs]
      refine integral_congr_ae (hg_ae.symm.mono fun x hx ↦ ?_)
      change Set.indicator s (steinLocationScore hF hH2 : ℝ → ℝ) x =
        g x * steinLocationScore hF hH2 x
      rw [← hx]
      by_cases hx' : x ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx']
    _ = ∫ ω, g (F ω) * H ω ∂P := integral_mul_steinLocationScore hF hH2 g
    _ = ∫ ω, Set.indicator (hF.mk F ⁻¹' s) H ω ∂P := by
      refine integral_congr_ae ((ae_eq_comp_map hF hg_ae).and hF.ae_eq_mk |>.mono
        fun ω ⟨hω, hFω⟩ ↦ ?_)
      dsimp only at hω ⊢
      rw [hω, hFω]
      by_cases hx' : hF.mk F ω ∈ s <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_preimage, hx']
    _ = ∫ ω in hF.mk F ⁻¹' s, H ω ∂P := integral_indicator (hF'm hs)
    _ = ∫ ω in F ⁻¹' s, H ω ∂P := by rw [Measure.restrict_congr_set hset_ae]

private lemma norm_sub_steinLocationScore_sq_le {P : Measure Ω} {F H : Ω → ℝ}
    (hF : AEMeasurable F P) (hH2 : MemLp H 2 P) (q : Lp ℝ 2 (P.map F)) :
    ‖steinLocationScore hF hH2 - q‖ ^ 2 ≤ ‖hH2.toLp H - pullMapL2 hF q‖ ^ 2 := by
  let ρ := steinLocationScore hF hH2
  let h_lp := hH2.toLp H
  let d : Lp ℝ 2 (P.map F) := ρ - q
  have horth : ⟪h_lp - pullMapL2 hF ρ, pullMapL2 hF d⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_pullMapL2 hF ρ d]
    have h1 : ⟪h_lp, pullMapL2 hF d⟫_ℝ = ⟪ρ, d⟫_ℝ := by
      have hrq_eq : ⟪ρ, d⟫_ℝ = ∫ x, ρ x * d x ∂(P.map F) :=
        l2_inner_eq_integral_mul (Filter.EventuallyEq.rfl : (ρ : ℝ → ℝ) =ᵐ[P.map F] ρ)
          (Filter.EventuallyEq.rfl : (d : ℝ → ℝ) =ᵐ[P.map F] d)
      rw [real_inner_comm, l2_inner_eq_integral_mul (coeFn_pullMapL2 hF d) hH2.coeFn_toLp,
        ← integral_mul_steinLocationScore hF hH2 d, hrq_eq]
      exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    rw [h1, sub_self]
  have hdecomp : h_lp - pullMapL2 hF q = (h_lp - pullMapL2 hF ρ) + pullMapL2 hF d := by
    dsimp only [d]; rw [map_sub]; abel
  rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero, norm_pullMapL2 hF d]
  linarith [sq_nonneg ‖h_lp - pullMapL2 hF ρ‖]

/-- Under Stein integration by parts and `MemLp H 2 P`, `steinLocationScore hF hH2` is a Stein
location score of `P.map F`. -/
theorem hasLocationScore_map_steinLocationScore {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH2 : MemLp H 2 P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    HasLocationScore (P.map F) (steinLocationScore hF hH2) := by
  have : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance
  refine hasLocationScore_iff.mpr ⟨inferInstance, fun φ hφ ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_⟩
  have hφ_lp : MemLp φ 2 (P.map F) := MemLp.of_bound hφ.continuous.aestronglyMeasurable A
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hA x)
  let g : Lp ℝ 2 (P.map F) := hφ_lp.toLp φ
  have hg_ae : (g : ℝ → ℝ) =ᵐ[P.map F] φ := hφ_lp.coeFn_toLp
  calc
    ∫ x, deriv φ x ∂(P.map F) = ∫ ω, deriv φ (F ω) ∂P :=
      integral_map hF (hφ.continuous_deriv le_rfl).aestronglyMeasurable
    _ = ∫ ω, φ (F ω) * H ω ∂P := hstein φ hφ ⟨A, hA⟩ ⟨B, hB⟩
    _ = ∫ ω, g (F ω) * H ω ∂P :=
      integral_congr_ae ((ae_eq_comp_map hF hg_ae.symm).mono fun ω hω ↦ by
        change φ (F ω) * H ω = g (F ω) * H ω; dsimp only at hω; rw [hω])
    _ = ∫ x, g x * steinLocationScore hF hH2 x ∂(P.map F) :=
      (integral_mul_steinLocationScore hF hH2 g).symm
    _ = ∫ x, φ x * steinLocationScore hF hH2 x ∂(P.map F) :=
      integral_congr_ae (hg_ae.mono fun x hx ↦ by
        change g x * steinLocationScore hF hH2 x = φ x * steinLocationScore hF hH2 x; rw [hx])

/-- Score tail-integral representation of the Stein density: under Stein integration by parts and
`MemLp H 2 P`, if `ρ` is the Stein location score of `P.map F`, then for every `x : ℝ`,
`steinDensity P F H x = ∫ u in Set.Ioi x, ρ u * steinDensity P F H u`. -/
theorem steinDensity_eq_setIntegral_Ioi_mul_score {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH2 : MemLp H 2 P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P)
    {ρ : Lp ℝ 2 (P.map F)} (hρ : HasLocationScore (P.map F) ρ) (x : ℝ) :
    steinDensity P F H x = ∫ u in Set.Ioi x, ρ u * steinDensity P F H u := by
  have : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance
  have hH : Integrable H P := hH2.integrable one_le_two
  have hρ_eq : ρ = steinLocationScore hF hH2 :=
    hρ.unique (hasLocationScore_map_steinLocationScore hF hH2 hstein)
  let g : Lp ℝ 2 (P.map F) :=
    indicatorConstLp 2 measurableSet_Ioi (measure_ne_top (P.map F) (Set.Ioi x)) (1 : ℝ)
  have hg_ae : (g : ℝ → ℝ) =ᵐ[P.map F] Set.indicator (Set.Ioi x) (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hmap := map_eq_withDensity_steinDensity hF hH hstein
  have hp_meas : Measurable (steinDensity P F H) :=
    (stronglyMeasurable_steinDensity hF hH).measurable
  have hp_nn : ∀ u, 0 ≤ steinDensity P F H u := steinDensity_nonneg hF hH hstein
  calc
    steinDensity P F H x = ∫ ω, Set.indicator {ω | x < F ω} H ω ∂P := rfl
    _ = ∫ ω, g (F ω) * H ω ∂P :=
      integral_congr_ae ((ae_eq_comp_map hF hg_ae).mono fun ω hω ↦ by
        change Set.indicator {ω | x < F ω} H ω = g (F ω) * H ω
        dsimp only at hω; rw [hω]
        by_cases hx : x < F ω <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx])
    _ = ∫ u, g u * ρ u ∂(P.map F) := by rw [hρ_eq, integral_mul_steinLocationScore hF hH2 g]
    _ = ∫ u in Set.Ioi x, ρ u ∂(P.map F) := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (hg_ae.mono fun u hu ↦ ?_)
        change g u * ρ u = Set.indicator (Set.Ioi x) (ρ : ℝ → ℝ) u; rw [hu]
        by_cases hx : x < u <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    _ = ∫ u in Set.Ioi x, ρ u * steinDensity P F H u := by
        have h1 : ∫ u in Set.Ioi x, ρ u ∂(P.map F) =
            ∫ u in Set.Ioi x, (ρ : ℝ → ℝ) u ∂(volume.withDensity fun y ↦
              ENNReal.ofReal (steinDensity P F H y)) := by simp_rw [← hmap]
        rw [h1, setIntegral_withDensity_eq_setIntegral_toReal_smul hp_meas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (ρ : ℝ → ℝ) measurableSet_Ioi]
        refine setIntegral_congr_ae measurableSet_Ioi (ae_of_all _ fun u _ ↦ ?_)
        rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn u), mul_comm]

/-- **Existence and uniqueness of the Stein location score via Fréchet–Riesz projection**: under
Stein integration by parts and `MemLp H 2 P`, there is a unique `ρ : Lp ℝ 2 (P.map F)` that is a
Stein location score of `P.map F`, satisfies `∫ x, g x * ρ x ∂(P.map F) = ∫ ω, g (F ω) * H ω ∂P`
for all `g ∈ L²(P.map F)`, and represents `steinDensity P F H x = ∫_{x}^{∞} ρ(u) p_F(u) du`. -/
theorem exists_hasLocationScore_map_of_stein_ibp {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH2 : MemLp H 2 P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    ∃! ρ : Lp ℝ 2 (P.map F), HasLocationScore (P.map F) ρ ∧
      (∀ g : Lp ℝ 2 (P.map F), ∫ x, g x * ρ x ∂(P.map F) = ∫ ω, g (F ω) * H ω ∂P) ∧
      (∀ x : ℝ, steinDensity P F H x = ∫ u in Set.Ioi x, ρ u * steinDensity P F H u) := by
  have hscore := hasLocationScore_map_steinLocationScore hF hH2 hstein
  exact ⟨steinLocationScore hF hH2,
    ⟨hscore, integral_mul_steinLocationScore hF hH2,
      steinDensity_eq_setIntegral_Ioi_mul_score hF hH2 hstein hscore⟩,
    fun _ ⟨hρ', _, _⟩ ↦ hρ'.unique hscore⟩

/-- Upper bound `locationFisherInfo (P.map F) ≤ ENNReal.ofReal (∫ ω, H ω ^ 2 ∂P)` from Stein
integration by parts and `MemLp H 2 P`. -/
theorem locationFisherInfo_map_le_of_stein_ibp {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH2 : MemLp H 2 P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    locationFisherInfo (P.map F) ≤ ENNReal.ofReal (∫ ω, H ω ^ 2 ∂P) := by
  rw [(hasLocationScore_map_steinLocationScore hF hH2 hstein).locationFisherInfo_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle := norm_sub_steinLocationScore_sq_le hF hH2 0
  rw [sub_zero, map_zero, sub_zero, hH2.norm_toLp_sq] at hle
  simpa only [Real.norm_eq_abs, sq_abs] using hle

/-- Real-valued upper bound `(locationFisherInfo (P.map F)).toReal ≤ ∫ ω, H ω ^ 2 ∂P` from Stein
integration by parts and `MemLp H 2 P`. -/
theorem toReal_locationFisherInfo_map_le_of_stein_ibp {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH2 : MemLp H 2 P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    (locationFisherInfo (P.map F)).toReal ≤ ∫ ω, H ω ^ 2 ∂P :=
  ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
    (locationFisherInfo_map_le_of_stein_ibp hF hH2 hstein)

/-- Strict positivity of variance `0 < Var[F; P]` under Stein integration by parts with
`MemLp F 2 P` and `MemLp H 2 P`. -/
theorem variance_pos_of_stein_ibp {P : Measure Ω} [IsProbabilityMeasure P] {F H : Ω → ℝ}
    (hF2 : MemLp F 2 P) (hH2 : MemLp H 2 P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    0 < ProbabilityTheory.variance F P := by
  have hF : AEMeasurable F P := hF2.aestronglyMeasurable.aemeasurable
  have hvar : ProbabilityTheory.variance id (P.map F) = ProbabilityTheory.variance F P := by
    rw [variance_map aemeasurable_id hF]; rfl
  exact hvar ▸ (hasLocationScore_map_steinLocationScore hF hH2 hstein).variance_id_pos
    ((memLp_map_measure_iff aestronglyMeasurable_id hF).mpr hF2)

/-- **Quantitative Stein projection bound on Gaussian Fisher information distance**: under Stein
integration by parts with `MemLp F 2 P` and `MemLp H 2 P`,
`gaussianFisherInfoDistance (P.map F) ≤ ENNReal.ofReal (∫ ω, (H ω - (F ω - E[F]) / Var[F])² ∂P)`.
-/
theorem gaussianFisherInfoDistance_map_le_of_stein_ibp {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ} (hF2 : MemLp F 2 P) (hH2 : MemLp H 2 P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    gaussianFisherInfoDistance (P.map F) ≤
      ENNReal.ofReal (∫ ω,
        (H ω - (F ω - ∫ y, F y ∂P) / ProbabilityTheory.variance F P) ^ 2 ∂P) := by
  have hF : AEMeasurable F P := hF2.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance
  have hscore := hasLocationScore_map_steinLocationScore hF hH2 hstein
  have hid2 : MemLp id 2 (P.map F) := (memLp_map_measure_iff aestronglyMeasurable_id hF).mpr hF2
  set m : ℝ := ∫ y, F y ∂P
  set v : ℝ := ProbabilityTheory.variance F P
  have hm_map : ∫ y, y ∂(P.map F) = m := integral_map hF aestronglyMeasurable_id
  have hv_map : ProbabilityTheory.variance id (P.map F) = v := by
    rw [variance_map aemeasurable_id hF]; rfl
  have hq_mem : MemLp (fun x : ℝ ↦ (x - m) / v) 2 (P.map F) :=
    ((hid2.sub (memLp_const m)).const_mul v⁻¹).congr_norm (by fun_prop)
      (ae_of_all _ fun x ↦ by rw [div_eq_inv_mul]; rfl)
  let q : Lp ℝ 2 (P.map F) := hq_mem.toLp (fun x ↦ (x - m) / v)
  rw [hscore.gaussianFisherInfoDistance_eq_ofReal_integral_sq hid2, hm_map, hv_map]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlhs : ∫ x, (steinLocationScore hF hH2 x - (x - m) / v) ^ 2 ∂(P.map F) =
      ‖steinLocationScore hF hH2 - q‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae
      ((Lp.coeFn_sub (steinLocationScore hF hH2) q).and hq_mem.coeFn_toLp |>.mono
        fun x ⟨hsub, hq⟩ ↦ by dsimp only at hsub hq ⊢; rw [hsub, Pi.sub_apply, hq, Real.norm_eq_abs,
          sq_abs])
  have hrhs : ‖hH2.toLp H - pullMapL2 hF q‖ ^ 2 = ∫ ω, (H ω - (F ω - m) / v) ^ 2 ∂P := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae
      (((Lp.coeFn_sub (hH2.toLp H) (pullMapL2 hF q)).and
        (hH2.coeFn_toLp.and ((coeFn_pullMapL2 hF q).trans
          (ae_eq_comp_map hF hq_mem.coeFn_toLp)))).mono fun ω ⟨hsub, hHω, hqω⟩ ↦ by
        dsimp only at hsub hHω hqω ⊢; rw [hsub, Pi.sub_apply, hHω, hqω, Real.norm_eq_abs, sq_abs])
  rw [hlhs, ← hrhs]
  exact norm_sub_steinLocationScore_sq_le hF hH2 q

/-- Real-valued quantitative Stein projection bound on Gaussian Fisher information distance. -/
theorem toReal_gaussianFisherInfoDistance_map_le_of_stein_ibp {P : Measure Ω}
    [IsProbabilityMeasure P] {F H : Ω → ℝ} (hF2 : MemLp F 2 P) (hH2 : MemLp H 2 P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    (gaussianFisherInfoDistance (P.map F)).toReal ≤
      ∫ ω, (H ω - (F ω - ∫ y, F y ∂P) / ProbabilityTheory.variance F P) ^ 2 ∂P :=
  ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
    (gaussianFisherInfoDistance_map_le_of_stein_ibp hF2 hH2 hstein)

/-- Standardized quantitative Stein projection bound: when `E[F] = 0` and `Var[F] = 1`,
`gaussianFisherInfoDistance (P.map F) ≤ ENNReal.ofReal (∫ ω, (H ω - F ω) ^ 2 ∂P)`. -/
theorem gaussianFisherInfoDistance_map_le_of_stein_ibp_std {P : Measure Ω} [IsProbabilityMeasure P]
    {F H : Ω → ℝ} (hF2 : MemLp F 2 P) (hH2 : MemLp H 2 P)
    (hm : ∫ ω, F ω ∂P = 0) (hv : ProbabilityTheory.variance F P = 1)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    gaussianFisherInfoDistance (P.map F) ≤ ENNReal.ofReal (∫ ω, (H ω - F ω) ^ 2 ∂P) := by
  simpa only [hm, hv, sub_zero, div_one] using
    gaussianFisherInfoDistance_map_le_of_stein_ibp hF2 hH2 hstein

/-- Real-valued standardized quantitative Stein projection bound: when `E[F] = 0` and `Var[F] = 1`,
`(gaussianFisherInfoDistance (P.map F)).toReal ≤ ∫ ω, (H ω - F ω) ^ 2 ∂P`. -/
theorem toReal_gaussianFisherInfoDistance_map_le_of_stein_ibp_std {P : Measure Ω}
    [IsProbabilityMeasure P] {F H : Ω → ℝ} (hF2 : MemLp F 2 P) (hH2 : MemLp H 2 P)
    (hm : ∫ ω, F ω ∂P = 0) (hv : ProbabilityTheory.variance F P = 1)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    (gaussianFisherInfoDistance (P.map F)).toReal ≤ ∫ ω, (H ω - F ω) ^ 2 ∂P :=
  ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
    (gaussianFisherInfoDistance_map_le_of_stein_ibp_std hF2 hH2 hm hv hstein)

end SteinScoreProjection

section Witnesses

/-- For the standard Gaussian `gaussianReal 0 1` with `F = H = id`, the canonical Stein density
recovers the standard Gaussian density `gaussianPDFReal 0 1` everywhere on `ℝ`. -/
theorem steinDensity_gaussianReal_std (x : ℝ) :
    steinDensity (gaussianReal 0 1) id id x = gaussianPDFReal 0 1 x := by
  have hscore := hasLocationScore_gaussianReal 0 one_ne_zero
  have hae : (gaussianLocationScore 0 1 : ℝ → ℝ) =ᵐ[gaussianReal 0 1] id :=
    (gaussianLocationScore_ae_eq 0 1).mono fun y hy ↦ by simpa [id_eq] using hy
  have hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ y, |f y| ≤ A) →
      (∃ B, ∀ y, |deriv f y| ≤ B) →
      ∫ y, deriv f (id y) ∂gaussianReal 0 1 = ∫ y, f (id y) * id y ∂gaussianReal 0 1 := by
    intro f hf hA hB
    rw [show (fun y ↦ deriv f (id y)) = deriv f from rfl, hscore.integral_deriv_eq hf hA hB]
    exact integral_congr_ae (hae.mono fun y hy ↦ by
      change f y * gaussianLocationScore 0 1 y = f y * y; rw [hy, id_eq])
  have hH_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable one_le_two
  have hmap := map_eq_withDensity_steinDensity (P := gaussianReal 0 1) (F := id) (H := id)
    aemeasurable_id hH_int hstein
  have hcont := continuous_steinDensity aemeasurable_id hH_int hstein
  have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def 0 1]; fun_prop
  have hmap_eq : volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (steinDensity (gaussianReal 0 1) id id y)) := by
    have h1 : volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y)) =
        (gaussianReal 0 1).map id := by
      rw [Measure.map_id, gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
    exact h1.trans hmap
  have hae_real : gaussianPDFReal 0 1 =ᵐ[volume] steinDensity (gaussianReal 0 1) id id :=
    ((withDensity_eq_iff_of_sigmaFinite (measurable_gaussianPDF 0 1).aemeasurable
      hcont.measurable.ennreal_ofReal.aemeasurable).mp hmap_eq).mono fun y hy ↦
      (ENNReal.ofReal_eq_ofReal_iff (gaussianPDFReal_nonneg 0 1 y)
        (steinDensity_nonneg aemeasurable_id hH_int hstein y)).mp hy
  exact (congrFun (Measure.eq_of_ae_eq hae_real hcont_pdf hcont) x).symm

/-- `bimodalGaussianMixture` has strictly positive Gaussian Fisher information distance. -/
theorem gaussianFisherInfoDistance_bimodalGaussianMixture_pos :
    0 < gaussianFisherInfoDistance bimodalGaussianMixture := by
  obtain ⟨ρ, hρ⟩ := exists_hasLocationScore_bimodalGaussianMixture
  rw [hρ.gaussianFisherInfoDistance_eq_ofReal_sub, ENNReal.ofReal_pos, sub_pos,
    inv_lt_iff_one_lt_mul₀' (hρ.variance_id_pos memLp_id_two_bimodalGaussianMixture), mul_comm]
  exact one_lt_locationFisherInfo_mul_variance_bimodalGaussianMixture

/-- `bimodalGaussianMixture` has finite Gaussian Fisher information distance. -/
theorem gaussianFisherInfoDistance_bimodalGaussianMixture_ne_top :
    gaussianFisherInfoDistance bimodalGaussianMixture ≠ ∞ :=
  let ⟨_, hρ⟩ := exists_hasLocationScore_bimodalGaussianMixture
  hρ.gaussianFisherInfoDistance_ne_top

/-- Nontrivial witness achieving `gaussianFisherInfoDistance μ = 0` (`gaussianReal 0 1`). -/
theorem exists_gaussianFisherInfoDistance_eq_zero :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧
      gaussianFisherInfoDistance μ = 0 :=
  ⟨gaussianReal 0 1, inferInstance, memLp_id_gaussianReal' 2 (by norm_num),
    gaussianFisherInfoDistance_gaussianReal 0 one_ne_zero⟩

/-- Nontrivial witness achieving `0 < gaussianFisherInfoDistance μ < ∞`
(`bimodalGaussianMixture`). -/
theorem exists_gaussianFisherInfoDistance_pos_and_ne_top :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧
      0 < gaussianFisherInfoDistance μ ∧ gaussianFisherInfoDistance μ ≠ ∞ :=
  ⟨bimodalGaussianMixture, inferInstance, memLp_id_two_bimodalGaussianMixture,
    gaussianFisherInfoDistance_bimodalGaussianMixture_pos,
    gaussianFisherInfoDistance_bimodalGaussianMixture_ne_top⟩

/-- Nontrivial witness achieving `gaussianFisherInfoDistance μ = ∞` (`Measure.dirac 0`). -/
theorem exists_gaussianFisherInfoDistance_eq_top :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧
      gaussianFisherInfoDistance μ = ∞ :=
  ⟨Measure.dirac 0, inferInstance,
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_dirac (by simp)),
    gaussianFisherInfoDistance_dirac 0⟩

end Witnesses

end InformationTheory
