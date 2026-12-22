/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Weighted Bergman Spaces $A_\alpha^p(\mathbb{D})$ on the Open Unit Disc

Constructs the weighted area measure `Complex.weightedDiskAreaMeasure α` ($\alpha > -1$) on the
open unit disc `Metric.ball (0 : ℂ) 1` with unnormalized radial weight
$(1 - |z|^2)^\alpha\,\mathrm{d}A(z)$ and the weighted Bergman Banach spaces
`Complex.DiskWeightedBergmanSpace p α` ($1 \le p < \infty$, $\alpha > -1$), establishing finite
total mass $(1 + \alpha)^{-1}$, polar/radial Fubini integration, conjugation invariance,
completeness, the sharp interior point-evaluation bound
$|f(z)| \le (1 + \alpha)^{1/p} (1 - |z|^2)^{-(\alpha + 2)/p} \|f\|_{A_\alpha^p}$, Taylor
coefficient functionals, explicit Gamma/Beta monomial norms, and Schwarz conjugation involution.

## Main declarations

* `Complex.weightedDiskAreaMeasure`, `Complex.weightedDiskAreaMeasure_univ`,
  `Complex.weightedDiskAreaMeasure_real_univ`,
  `Complex.instIsFiniteMeasureWeightedDiskAreaMeasure`,
  `Complex.integral_one_sub_norm_sq_rpow_diskAreaMeasure`,
  `Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage`,
  `Complex.ae_mem_ball_weightedDiskAreaMeasure`,
  `Complex.measurePreserving_star_weightedDiskAreaMeasure`:
  weighted disc area measure, exact total mass $(\alpha + 1)^{-1}$, radial Fubini, and conjugation
  invariance.
* `Complex.DiskWeightedBergmanSpace`,
  `Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn`,
  `Complex.DiskWeightedBergmanSpace.toLp`,
  `Complex.DiskWeightedBergmanSpace.norm_rpow_eq_integral`,
  `Complex.DiskWeightedBergmanSpace.norm_rpow_eq_integral_diskAreaMeasure`,
  `Complex.DiskWeightedBergmanSpace.instCompleteSpace`,
  `Complex.DiskWeightedBergmanSpace.norm_eval_le`,
  `Complex.DiskWeightedBergmanSpace.evalCLM`,
  `Complex.DiskWeightedBergmanSpace.taylorCoeffCLM`,
  `Complex.DiskWeightedBergmanSpace.hasSum_taylorCoeffCLM_mul_pow`,
  `Complex.DiskWeightedBergmanSpace.ext_of_taylorCoeffCLM_eq`:
  Banach space structure, `Lp` isometry, sharp point evaluation, and Taylor functionals.
* `Complex.DiskWeightedBergmanSpace.monomial`,
  `Complex.DiskWeightedBergmanSpace.instNontrivial`,
  `Complex.DiskWeightedBergmanSpace.norm_monomial_rpow`,
  `Complex.DiskWeightedBergmanSpace.conjInvolution`:
  monomials, Gamma/Beta monomial norms, and Schwarz conjugation involution.

## References

* Jean-Pierre Gazeau, Mariano A. del Olmo, Hamed Pejhan, *Holomorphic Discrete Series of
  SU(1,1): Orthogonality Relations, Character Formulas, and Multiplicities in Tensor Product
  Decompositions*, arXiv:2504.03901 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Complex

/-! ### Weighted Disc Area Measure $(1 - |z|^2)^\alpha\,\mathrm{d}A(z)$ -/

section WeightedDiskAreaMeasure

/-- The unnormalized weighted area measure
$\mathrm{d}A_\alpha(z) = (1 - |z|^2)^\alpha\,\mathrm{d}A(z)$ on the open unit disc
`Metric.ball (0 : ℂ) 1` (without the $(\alpha + 1)$ normalization factor). -/
def weightedDiskAreaMeasure (α : ℝ) : Measure ℂ :=
  diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α))

/-- Definitional expansion of `Complex.weightedDiskAreaMeasure`. -/
theorem weightedDiskAreaMeasure_def (α : ℝ) :
    weightedDiskAreaMeasure α =
      diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
  rfl

/-- At weight `α = 0`, `Complex.weightedDiskAreaMeasure 0` coincides with
`Complex.diskAreaMeasure`. -/
@[simp]
theorem weightedDiskAreaMeasure_zero : weightedDiskAreaMeasure 0 = diskAreaMeasure := by
  rw [weightedDiskAreaMeasure_def]; simp

private lemma measurable_ennreal_weight (α : ℝ) :
    Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
  ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal

private lemma one_sub_norm_sq_pos_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- `Complex.weightedDiskAreaMeasure α` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_weightedDiskAreaMeasure (α : ℝ) :
    ∀ᵐ z ∂weightedDiskAreaMeasure α, z ∈ ball (0 : ℂ) 1 := by
  rw [weightedDiskAreaMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le ae_mem_ball_diskAreaMeasure

/-- Almost every point with respect to `Complex.weightedDiskAreaMeasure α` satisfies `‖z‖ < 1`. -/
theorem ae_norm_lt_one_weightedDiskAreaMeasure (α : ℝ) :
    ∀ᵐ z ∂weightedDiskAreaMeasure α, ‖z‖ < 1 :=
  (ae_mem_ball_weightedDiskAreaMeasure α).mono fun _ hz ↦ mem_ball_zero_iff.mp hz

/-- Any function continuous on `Metric.ball (0 : ℂ) 1` is `AEStronglyMeasurable` with respect to
`Complex.weightedDiskAreaMeasure α`. -/
theorem aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] {α : ℝ} {g : ℂ → E} (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable g (weightedDiskAreaMeasure α) := by
  rw [weightedDiskAreaMeasure_def]
  exact (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hg).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- Bochner integration against `Complex.weightedDiskAreaMeasure α` equals integration against
`Complex.diskAreaMeasure` weighted by `(1 - ‖z‖ ^ 2) ^ α`. -/
theorem integral_weightedDiskAreaMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (g : ℂ → E) :
    ∫ z, g z ∂weightedDiskAreaMeasure α =
      ∫ z, ((1 - ‖z‖ ^ 2) ^ α) • g z ∂diskAreaMeasure := by
  rw [weightedDiskAreaMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_ennreal_weight α)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (one_sub_norm_sq_pos_of_mem hz).le _)]

/-- Integrability with respect to `Complex.weightedDiskAreaMeasure α` is equivalent to
integrability of `z ↦ ((1 - ‖z‖ ^ 2) ^ α) • g z` with respect to `Complex.diskAreaMeasure`. -/
theorem integrable_weightedDiskAreaMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} {g : ℂ → E} :
    Integrable g (weightedDiskAreaMeasure α) ↔
      Integrable (fun z ↦ ((1 - ‖z‖ ^ 2) ^ α) • g z) diskAreaMeasure := by
  rw [weightedDiskAreaMeasure_def,
    integrable_withDensity_iff_integrable_smul' (measurable_ennreal_weight α)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (one_sub_norm_sq_pos_of_mem hz).le _)]

/-- Complex conjugation `star : ℂ → ℂ` preserves `Complex.weightedDiskAreaMeasure α`. -/
theorem measurePreserving_star_weightedDiskAreaMeasure (α : ℝ) :
    MeasurePreserving (star : ℂ → ℂ) (weightedDiskAreaMeasure α) (weightedDiskAreaMeasure α) := by
  refine ⟨continuous_star.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply continuous_star.measurable hs, weightedDiskAreaMeasure_def,
    withDensity_apply _ (continuous_star.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (continuous_star.measurable hs), ← lintegral_indicator hs,
    ← measurePreserving_star_diskAreaMeasure.lintegral_comp_emb
      Complex.conjCLE.toHomeomorph.measurableEmbedding
      (s.indicator fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α))]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : star z ∈ s
  · rw [indicator_of_mem hz, indicator_of_mem (mem_preimage.mpr hz), norm_star]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mem_preimage.not.mpr hz)]

/-- Conjugation invariance of integrals against `Complex.weightedDiskAreaMeasure α`. -/
theorem integral_star_weightedDiskAreaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (g : ℂ → E) :
    ∫ z, g (star z) ∂weightedDiskAreaMeasure α = ∫ z, g z ∂weightedDiskAreaMeasure α :=
  (measurePreserving_star_weightedDiskAreaMeasure α).integral_comp
    Complex.conjCLE.toHomeomorph.measurableEmbedding g

/-- If `g : ℂ → ℝ` is integrable against `Complex.weightedDiskAreaMeasure α`, then its weighted
radial `circleAverage` density is integrable on `(0, 1)`. -/
theorem integrableOn_radial_circleAverage_weighted {α : ℝ} {g : ℂ → ℝ}
    (hg : Integrable g (weightedDiskAreaMeasure α)) :
    IntegrableOn (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ ^ 2) ^ α * Real.circleAverage g 0 ρ)
      (Ioo (0 : ℝ) 1) volume := by
  have hg' : Integrable (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * g z) diskAreaMeasure := by
    simpa [smul_eq_mul] using integrable_weightedDiskAreaMeasure_iff.mp hg
  refine (integrableOn_radial_circleAverage hg').congr_fun (fun ρ ⟨hρ0, _⟩ ↦ ?_)
    measurableSet_Ioo
  have havg : Real.circleAverage (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * g z) 0 ρ =
      (1 - ρ ^ 2) ^ α * Real.circleAverage g 0 ρ := by
    rw [← smul_eq_mul, ← Real.circleAverage_smul]
    refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
    have hwn : ‖w‖ = ρ := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ0] using hw
    simp [hwn, smul_eq_mul]
  dsimp only
  rw [havg]; ring

/-- Radial `circleAverage` Fubini formula for `Complex.weightedDiskAreaMeasure α`
(vector-valued form). -/
theorem integral_weightedDiskAreaMeasure_eq_integral_circleAverage {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} {g : ℂ → E}
    (hg : Integrable g (weightedDiskAreaMeasure α)) :
    ∫ z, g z ∂weightedDiskAreaMeasure α =
      ∫ r in Ioo (0 : ℝ) 1, (2 * r * (1 - r ^ 2) ^ α) • Real.circleAverage g 0 r := by
  rw [integral_weightedDiskAreaMeasure_eq,
    integral_diskAreaMeasure_eq_integral_circleAverage
      (integrable_weightedDiskAreaMeasure_iff.mp hg)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, _⟩ ↦ ?_
  have havg : Real.circleAverage (fun z ↦ ((1 - ‖z‖ ^ 2) ^ α) • g z) 0 r =
      ((1 - r ^ 2) ^ α) • Real.circleAverage g 0 r := by
    rw [← Real.circleAverage_smul]
    refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
    have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
    simp [hwn]
  rw [havg, smul_smul]

/-- Radial `circleAverage` Fubini formula for real-valued functions against
`Complex.weightedDiskAreaMeasure α`. -/
theorem integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real {α : ℝ} {g : ℂ → ℝ}
    (hg : Integrable g (weightedDiskAreaMeasure α)) :
    ∫ z, g z ∂weightedDiskAreaMeasure α =
      ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * Real.circleAverage g 0 r := by
  simpa [smul_eq_mul] using integral_weightedDiskAreaMeasure_eq_integral_circleAverage hg

/-- Interval-integral radial `circleAverage` Fubini formula for
`Complex.weightedDiskAreaMeasure α`. -/
theorem integral_weightedDiskAreaMeasure_eq_intervalIntegral_circleAverage {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} {g : ℂ → E}
    (hg : Integrable g (weightedDiskAreaMeasure α)) :
    ∫ z, g z ∂weightedDiskAreaMeasure α =
      ∫ r in (0 : ℝ)..1, (2 * r * (1 - r ^ 2) ^ α) • Real.circleAverage g 0 r := by
  rw [integral_weightedDiskAreaMeasure_eq_integral_circleAverage hg,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

/-- Exact integral of `r ↦ 2 * r * (1 - r ^ 2) ^ α` over `(0, R)` for `0 < R < 1` and
`α > -1`. -/
theorem setIntegral_Ioo_two_mul_r_mul_one_sub_sq_rpow {α R : ℝ} (hα : -1 < α)
    (hR0 : 0 < R) (hR1 : R < 1) :
    ∫ r in Ioo (0 : ℝ) R, 2 * r * (1 - r ^ 2) ^ α =
      (1 - (1 - R ^ 2) ^ (α + 1)) / (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun x : ℝ ↦ -((1 - x ^ 2) ^ (α + 1)) / (α + 1))
        (2 * r * (1 - r ^ 2) ^ α) r := fun r hr ↦ by
    rw [uIcc_of_le hR0.le] at hr
    have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
    have hpow := (hsub.rpow_const (p := α + 1) (Or.inl hpos.ne')).neg.div_const (α + 1)
    convert hpow using 1
    rw [show α + 1 - 1 = α by ring]; field_simp [hα1.ne']
  have hcont : ContinuousOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α) (uIcc 0 R) := by
    rw [uIcc_of_le hR0.le]
    exact (continuous_const.mul continuous_id).continuousOn.mul
      ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun r hr ↦
        Or.inl (by nlinarith [hr.1, hr.2] : 0 < 1 - r ^ 2).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.one_rpow] at hint
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR0.le, hint]
  ring

/-- Exact `ℝ≥0∞` Lebesgue integral of `r ↦ ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α)` over
`Set.Ioo (0 : ℝ) 1` for `-1 < α`. -/
theorem setLIntegral_two_mul_r_mul_one_sub_sq_rpow {α : ℝ} (hα : -1 < α) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α) =
      ENNReal.ofReal (α + 1)⁻¹ := by
  have hα1 : 0 < α + 1 := by linarith
  let f : ℝ → ℝ := fun r ↦ 2 * r * (1 - r ^ 2) ^ α
  let R : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ by
    dsimp only [R]; have hn : (0 : ℝ) < n + 2 := by positivity
    rw [sub_pos, div_lt_one hn]; linarith
  have hR_lt : ∀ n : ℕ, R n < 1 := fun n ↦ by
    dsimp only [R]; have hn : (0 : ℝ) < n + 2 := by positivity
    linarith [div_pos one_pos hn]
  have hR_mono : Monotone R := fun m n hmn ↦ by
    dsimp only [R]
    have hm : (0 : ℝ) < m + 2 := by positivity
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    linarith [one_div_le_one_div_of_le hm hle]
  have hR_lim : Tendsto R atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa [R] using tendsto_const_nhds.sub h0
  have hIoo_eval : ∀ n : ℕ,
      ∫⁻ r in Ioo (0 : ℝ) (R n), ENNReal.ofReal (f r) =
        ENNReal.ofReal ((1 - (1 - (R n) ^ 2) ^ (α + 1)) / (α + 1)) := fun n ↦ by
    have hcont : ContinuousOn f (Icc 0 (R n)) :=
      (continuous_const.mul continuous_id).continuousOn.mul
        ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun r hr ↦
          Or.inl (by nlinarith [hr.1, hr.2, hR_lt n] : 0 < 1 - r ^ 2).ne')
    have hnn : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) (R n)), 0 ≤ f r :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        mul_nonneg (by linarith [hr.1])
          (Real.rpow_nonneg (by nlinarith [hr.1, hr.2, hR_lt n]) α)
    rw [← setIntegral_Ioo_two_mul_r_mul_one_sub_sq_rpow hα (hR_pos n) (hR_lt n),
      ofReal_integral_eq_lintegral_ofReal
        ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) hnn]
  have hmeas_f : Measurable f :=
    (continuous_const.mul continuous_id).measurable.mul
      ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α)
  have hmono_ind : ∀ᵐ r ∂volume,
      Monotone (fun n : ℕ ↦ (Ioo (0 : ℝ) (R n)).indicator (fun r ↦ ENNReal.ofReal (f r)) r) :=
    Eventually.of_forall fun r m n hmn ↦
      indicator_le_indicator_of_subset (Ioo_subset_Ioo_right (hR_mono hmn))
        (fun _ ↦ bot_le) r
  have htend_ind : ∀ r : ℝ,
      Tendsto (fun n : ℕ ↦ (Ioo (0 : ℝ) (R n)).indicator (fun r ↦ ENNReal.ofReal (f r)) r)
        atTop (𝓝 ((Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (f r)) r)) := fun r ↦ by
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hR_lim).1 r hr.2)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      rw [indicator_of_mem hr, indicator_of_mem (mem_Ioo.mpr ⟨hr.1, hN n hn⟩)]
    · have hnot : ∀ n : ℕ, r ∉ Ioo (0 : ℝ) (R n) := fun n hn ↦ hr ⟨hn.1, hn.2.trans (hR_lt n)⟩
      simp [indicator_of_notMem hr, indicator_of_notMem (hnot _)]
  have hLHS : Tendsto (fun n : ℕ ↦ ∫⁻ r in Ioo (0 : ℝ) (R n), ENNReal.ofReal (f r)) atTop
      (𝓝 (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (f r))) := by
    simp_rw [← lintegral_indicator measurableSet_Ioo]
    exact lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hmeas_f.ennreal_ofReal.indicator measurableSet_Ioo).aemeasurable) hmono_ind
      (Eventually.of_forall htend_ind)
  have hRHS : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 - (1 - (R n) ^ 2) ^ (α + 1)) / (α + 1)))
      atTop (𝓝 (ENNReal.ofReal (α + 1)⁻¹)) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + 1)) :=
      (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hα1.le
    have hpow : Tendsto (fun n : ℕ ↦ (1 - (R n) ^ 2) ^ (α + 1)) atTop (𝓝 (0 : ℝ)) := by
      have h1 : (fun n : ℕ ↦ (1 - (R n) ^ 2) ^ (α + 1)) =
          (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + 1)) ∘ R := rfl
      rw [h1, show (0 : ℝ) = (1 - (1 : ℝ) ^ 2) ^ (α + 1) by
        rw [one_pow, sub_self, Real.zero_rpow hα1.ne']]
      exact hcont.continuousAt.tendsto.comp hR_lim
    have hdiv : Tendsto (fun n : ℕ ↦ (1 - (1 - (R n) ^ 2) ^ (α + 1)) / (α + 1)) atTop
        (𝓝 ((1 - 0) / (α + 1))) := (tendsto_const_nhds.sub hpow).div_const _
    rw [sub_zero, one_div] at hdiv
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hIoo_eval n).symm)

/-- Total mass of `Complex.weightedDiskAreaMeasure α` in `ℝ≥0∞` is `ENNReal.ofReal (1 / (α + 1))`
for `-1 < α`. -/
theorem weightedDiskAreaMeasure_univ (α : ℝ) [Fact (-1 < α)] :
    weightedDiskAreaMeasure α univ = ENNReal.ofReal (1 / (α + 1)) := by
  rw [weightedDiskAreaMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_diskAreaMeasure_eq_polar _ (measurable_ennreal_weight α)]
  have hmeas_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r * (1 - r ^ 2) ^ α)) :=
    (continuous_id.measurable.mul
      ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α)).ennreal_ofReal
  have hcongr : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r * (1 - r ^ 2) ^ α) := by
    rw [← lintegral_const_mul _ hmeas_r]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
    have hnorm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
      rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le, norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hnorm, setLIntegral_const, Real.volume_Ioo,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hr0.le, mul_comm _ (ENNReal.ofReal (2 * Real.pi))]
  rw [hcongr, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le,
    show Real.pi⁻¹ * (2 * Real.pi) = 2 by field_simp [Real.pi_ne_zero],
    ← lintegral_const_mul _ hmeas_r]
  have hcongr2 :
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal 2 * ENNReal.ofReal (r * (1 - r ^ 2) ^ α) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
      rw [← ENNReal.ofReal_mul zero_le_two, mul_assoc]
  rw [hcongr2, setLIntegral_two_mul_r_mul_one_sub_sq_rpow (Fact.out : -1 < α), one_div]

/-- `Complex.weightedDiskAreaMeasure α` is a finite measure whenever `-1 < α`. -/
instance instIsFiniteMeasureWeightedDiskAreaMeasure (α : ℝ) [Fact (-1 < α)] :
    IsFiniteMeasure (weightedDiskAreaMeasure α) :=
  ⟨by rw [weightedDiskAreaMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Real total mass `(weightedDiskAreaMeasure α).real univ = 1 / (α + 1)` for `-1 < α`. -/
theorem weightedDiskAreaMeasure_real_univ (α : ℝ) [Fact (-1 < α)] :
    (weightedDiskAreaMeasure α).real univ = 1 / (α + 1) := by
  have hα1 : 0 ≤ 1 / (α + 1) := div_nonneg zero_le_one (by linarith [(Fact.out : -1 < α)])
  rw [Measure.real, weightedDiskAreaMeasure_univ, ENNReal.toReal_ofReal hα1]

/-- For `-1 < α`, the weight `z ↦ (1 - ‖z‖ ^ 2) ^ α` is integrable against
`Complex.diskAreaMeasure`. -/
theorem integrable_one_sub_norm_sq_rpow_diskAreaMeasure (α : ℝ) [Fact (-1 < α)] :
    Integrable (fun z ↦ (1 - ‖z‖ ^ 2) ^ α) diskAreaMeasure := by
  have h1 : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (weightedDiskAreaMeasure α) := integrable_const 1
  simpa [smul_eq_mul, mul_one] using integrable_weightedDiskAreaMeasure_iff.mp h1

/-- Exact integral of the Bergman weight against `Complex.diskAreaMeasure`:
`∫ z, (1 - ‖z‖ ^ 2) ^ α ∂diskAreaMeasure = (α + 1)⁻¹` for `-1 < α`. -/
theorem integral_one_sub_norm_sq_rpow_diskAreaMeasure (α : ℝ) [Fact (-1 < α)] :
    ∫ z, (1 - ‖z‖ ^ 2) ^ α ∂diskAreaMeasure = (α + 1)⁻¹ := by
  have h := integral_weightedDiskAreaMeasure_eq α (fun _ : ℂ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, weightedDiskAreaMeasure_real_univ,
    one_div] at h
  exact h.symm

end WeightedDiskAreaMeasure

/-! ### The Weighted Bergman Space `DiskWeightedBergmanSpace p α` -/

/-- The weighted Bergman space $A_\alpha^p(\mathbb{D})$ ($1 \le p < \infty$, $\alpha > -1$) of
holomorphic functions on `Metric.ball (0 : ℂ) 1` (normalized to `0` outside
`Metric.ball (0 : ℂ) 1`) belonging to $L^p(\mathbb{D}, \mathrm{d}A_\alpha)$, where
$\mathrm{d}A_\alpha(z) = (1 - |z|^2)^\alpha\,\mathrm{d}A(z)$. -/
structure DiskWeightedBergmanSpace (p α : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- `L^p` integrability with respect to `Complex.weightedDiskAreaMeasure α`. -/
  memLp' : MemLp toFun (ENNReal.ofReal p) (weightedDiskAreaMeasure α)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace DiskWeightedBergmanSpace

section BasicAPI

variable {p α : ℝ}

/-- `FunLike` instance viewing an element of `DiskWeightedBergmanSpace p α` as a function
`ℂ → ℂ`. -/
instance instFunLike : FunLike (DiskWeightedBergmanSpace p α) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure α))
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hm, h0⟩ : DiskWeightedBergmanSpace p α) z = f z := rfl

/-- Every element of `DiskWeightedBergmanSpace p α` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : DiskWeightedBergmanSpace p α) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.differentiableOn'

/-- Every element of `DiskWeightedBergmanSpace p α` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : DiskWeightedBergmanSpace p α) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every element of `DiskWeightedBergmanSpace p α` is analytic at any point of
`Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z := f.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)

/-- Every element of `DiskWeightedBergmanSpace p α` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : DiskWeightedBergmanSpace p α) :
    AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := f.differentiableOn.analyticOnNhd isOpen_ball

/-- Every element of `DiskWeightedBergmanSpace p α` belongs to
`MemLp _ (ENNReal.ofReal p) (weightedDiskAreaMeasure α)`. -/
theorem memLp (f : DiskWeightedBergmanSpace p α) :
    MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := f.memLp'

/-- Every element of `DiskWeightedBergmanSpace p α` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem eq_zero_of_notMem (f : DiskWeightedBergmanSpace p α) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' hz

/-- Two elements of `DiskWeightedBergmanSpace p α` coincide iff they agree on
`Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : DiskWeightedBergmanSpace p α}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Construct an element of `DiskWeightedBergmanSpace p α` from any holomorphic `L^p` function on
the open unit disc by extending it by `0` outside `Metric.ball (0 : ℂ) 1`. -/
def mkOfDifferentiableOn (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure α)) :
    DiskWeightedBergmanSpace p α where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  memLp' := hm.ae_eq <|
    (ae_mem_ball_weightedDiskAreaMeasure α).mono fun _ hz ↦ (indicator_of_mem hz f).symm
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `DiskWeightedBergmanSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure α)) (z : ℂ) :
    mkOfDifferentiableOn p α f hf hm z = (ball (0 : ℂ) 1).indicator f z := rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure α))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p α f hf hm z = f z := indicator_of_mem hz f

/-- Outside `ball 0 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure α))
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p α f hf hm z = 0 := indicator_of_notMem hz f

/-- Zero element of `DiskWeightedBergmanSpace p α`. -/
instance instZero : Zero (DiskWeightedBergmanSpace p α) where
  zero := ⟨0, differentiableOn_const 0, MemLp.zero, fun _ _ ↦ rfl⟩

/-- Pointwise addition on `DiskWeightedBergmanSpace p α`. -/
instance instAdd : Add (DiskWeightedBergmanSpace p α) where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn, f.memLp.add g.memLp,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]⟩

/-- Pointwise negation on `DiskWeightedBergmanSpace p α`. -/
instance instNeg : Neg (DiskWeightedBergmanSpace p α) where
  neg f := ⟨-f, f.differentiableOn.neg, f.memLp.neg, fun _ hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

/-- Pointwise subtraction on `DiskWeightedBergmanSpace p α`. -/
instance instSub : Sub (DiskWeightedBergmanSpace p α) where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn, f.memLp.sub g.memLp,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]⟩

/-- Complex scalar multiplication on `DiskWeightedBergmanSpace p α`. -/
instance instSMulComplex : SMul ℂ (DiskWeightedBergmanSpace p α) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c, f.memLp.const_smul c,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

/-- Real scalar multiplication on `DiskWeightedBergmanSpace p α`. -/
instance instSMulReal : SMul ℝ (DiskWeightedBergmanSpace p α) where
  smul c f := ⟨c • (f : ℂ → ℂ),
    by simpa [Complex.real_smul] using f.differentiableOn.const_smul (c : ℂ),
    f.memLp.const_smul c, fun _ hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : DiskWeightedBergmanSpace p α) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : DiskWeightedBergmanSpace p α) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : DiskWeightedBergmanSpace p α) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := by change c • f z = _; rw [Complex.real_smul]

/-- `AddCommGroup` structure on `DiskWeightedBergmanSpace p α`. -/
instance instAddCommGroup : AddCommGroup (DiskWeightedBergmanSpace p α) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `DiskWeightedBergmanSpace p α`. -/
instance instModuleComplex : Module ℂ (DiskWeightedBergmanSpace p α) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `DiskWeightedBergmanSpace p α`. -/
instance instModuleReal : Module ℝ (DiskWeightedBergmanSpace p α) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp; ring
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → DiskWeightedBergmanSpace p α`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskWeightedBergmanSpace p α) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

/-- The canonical `ℂ`-linear map embedding `DiskWeightedBergmanSpace p α` into
`Lp ℂ (ENNReal.ofReal p) (weightedDiskAreaMeasure α)`. -/
def toLpLinearMap (p α : ℝ) :
    DiskWeightedBergmanSpace p α →ₗ[ℂ] Lp ℂ (ENNReal.ofReal p) (weightedDiskAreaMeasure α) where
  toFun f := f.memLp.toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (f + g).memLp,
      Lp.coeFn_add (f.memLp.toLp f) (g.memLp.toLp g),
      MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]; rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (c • f).memLp,
      Lp.coeFn_smul c (f.memLp.toLp f), MemLp.coeFn_toLp f.memLp] with z hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]; rfl

/-- The canonical embedding `toLpLinearMap p α` is injective. -/
theorem toLpLinearMap_injective (p α : ℝ) : Function.Injective (toLpLinearMap p α) := by
  intro f g hfg
  have hcoe : ((f.memLp.toLp f : Lp ℂ (ENNReal.ofReal p) (weightedDiskAreaMeasure α)) : ℂ → ℂ) =
      ((g.memLp.toLp g : Lp ℂ (ENNReal.ofReal p) (weightedDiskAreaMeasure α)) : ℂ → ℂ) := by
    change ((toLpLinearMap p α f :
        Lp ℂ (ENNReal.ofReal p) (weightedDiskAreaMeasure α)) : ℂ → ℂ) =
      ((toLpLinearMap p α g :
        Lp ℂ (ENNReal.ofReal p) (weightedDiskAreaMeasure α)) : ℂ → ℂ)
    rw [hfg]
  have hae : (f : ℂ → ℂ) =ᵐ[weightedDiskAreaMeasure α] (g : ℂ → ℂ) := by
    filter_upwards [MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hf hg
    rw [← hf, ← hg, hcoe]
  have hae_disk : (f : ℂ → ℂ) =ᵐ[diskAreaMeasure] (g : ℂ → ℂ) := by
    rw [weightedDiskAreaMeasure_def] at hae
    filter_upwards [(ae_withDensity_iff (measurable_ennreal_weight α)).mp hae,
      ae_mem_ball_diskAreaMeasure] with z hz hzB
    exact hz (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (one_sub_norm_sq_pos_of_mem hzB) α)).ne'
  rw [diskAreaMeasure_def] at hae_disk
  exact ext (Measure.eqOn_open_of_ae_eq
    (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
      hae_disk)
    isOpen_ball f.continuousOn g.continuousOn)

end BasicAPI

section Monomials

variable (p α : ℝ) [Fact (-1 < α)]

/-- The analytic monomial $z \mapsto z^n$ in `DiskWeightedBergmanSpace p α` for `-1 < α`. -/
def monomial (n : ℕ) : DiskWeightedBergmanSpace p α :=
  mkOfDifferentiableOn p α (fun z ↦ z ^ n) (differentiableOn_pow n) <|
    MemLp.of_bound (continuous_pow n).aestronglyMeasurable 1 <|
      (ae_norm_lt_one_weightedDiskAreaMeasure α).mono fun z hz ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz.le

/-- Definitional expansion of `DiskWeightedBergmanSpace.monomial`. -/
theorem monomial_def (n : ℕ) (z : ℂ) :
    monomial p α n z = (ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z := rfl

@[simp, grind =]
theorem monomial_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial p α n z = z ^ n := mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz

/-- Outside `ball 0 1`, `monomial p α n` vanishes. -/
@[grind =]
theorem monomial_apply_of_notMem (n : ℕ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomial p α n z = 0 := mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz

/-- `DiskWeightedBergmanSpace p α` is nontrivial whenever `-1 < α`
(witnessed by `monomial p α 0 ≠ 0`). -/
instance instNontrivial : Nontrivial (DiskWeightedBergmanSpace p α) :=
  ⟨⟨monomial p α 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : DiskWeightedBergmanSpace p α ↦ f 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

end Monomials

section NormedStructure

variable {p α : ℝ} [Fact (1 ≤ p)]

/-- Lift `Fact (1 ≤ p)` to `Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)`. -/
instance instFactOneLeOfReal : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Fact.out : 1 ≤ p)⟩

private lemma p_pos : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma ofReal_p_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr p_pos).ne'

/-- `NormedAddCommGroup` structure on `DiskWeightedBergmanSpace p α` induced by its embedding
into `Lp ℂ (ENNReal.ofReal p) (weightedDiskAreaMeasure α)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DiskWeightedBergmanSpace p α) :=
  NormedAddCommGroup.induced (DiskWeightedBergmanSpace p α)
    (Lp ℂ (ENNReal.ofReal p) (weightedDiskAreaMeasure α))
    (toLpLinearMap p α).toAddMonoidHom (toLpLinearMap_injective p α)

/-- Complex `NormedSpace` structure on `DiskWeightedBergmanSpace p α`. -/
instance instNormedSpace : NormedSpace ℂ (DiskWeightedBergmanSpace p α) :=
  NormedSpace.induced ℂ (DiskWeightedBergmanSpace p α)
    (Lp ℂ (ENNReal.ofReal p) (weightedDiskAreaMeasure α))
    (toLpLinearMap p α)

/-- Real `NormedSpace` structure on `DiskWeightedBergmanSpace p α`. -/
instance instNormedSpaceReal : NormedSpace ℝ (DiskWeightedBergmanSpace p α) :=
  NormedSpace.restrictScalars ℝ ℂ (DiskWeightedBergmanSpace p α)

end NormedStructure

section ToLp

variable (p α : ℝ) [Fact (1 ≤ p)]

/-- The canonical linear isometry
`DiskWeightedBergmanSpace p α →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) (weightedDiskAreaMeasure α)`. -/
def toLp :
    DiskWeightedBergmanSpace p α →ₗᵢ[ℂ]
      Lp ℂ (ENNReal.ofReal p) (weightedDiskAreaMeasure α) where
  toLinearMap := toLpLinearMap p α
  norm_map' _ := rfl

end ToLp

section NormedLemmas

variable {p α : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskWeightedBergmanSpace.toLp`. -/
theorem toLp_def (f : DiskWeightedBergmanSpace p α) : toLp p α f = f.memLp.toLp f := rfl

/-- `toLp p α f` agrees almost everywhere with `f` under `Complex.weightedDiskAreaMeasure α`. -/
theorem toLp_coeFn_ae (f : DiskWeightedBergmanSpace p α) :
    (toLp p α f : ℂ → ℂ) =ᵐ[weightedDiskAreaMeasure α] f := f.memLp.coeFn_toLp

/-- The norm of `f : DiskWeightedBergmanSpace p α` equals the `eLpNorm` of `f`. -/
theorem norm_eq_eLpNorm (f : DiskWeightedBergmanSpace p α) :
    ‖f‖ = (eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α)).toReal := by
  change ‖f.memLp.toLp f‖ = _; exact Lp.norm_toLp f f.memLp

/-- For `f : DiskWeightedBergmanSpace p α`, `z ↦ ‖f z‖ ^ p` is integrable against
`Complex.weightedDiskAreaMeasure α`. -/
theorem integrable_norm_rpow (f : DiskWeightedBergmanSpace p α) :
    Integrable (fun z ↦ ‖f z‖ ^ p) (weightedDiskAreaMeasure α) := by
  simpa [ENNReal.toReal_ofReal p_pos.le] using
    f.memLp.integrable_norm_rpow ofReal_p_ne_zero ENNReal.ofReal_ne_top

/-- The `p`-th power of the weighted Bergman norm equals the integral of `‖f z‖ ^ p` against
`Complex.weightedDiskAreaMeasure α`. -/
theorem norm_rpow_eq_integral (f : DiskWeightedBergmanSpace p α) :
    ‖f‖ ^ p = ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  rw [norm_eq_eLpNorm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal ofReal_p_ne_zero ENNReal.ofReal_ne_top
      f.memLp.aestronglyMeasurable,
    ENNReal.toReal_ofReal p_pos.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel p_pos.ne', Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) f.integrable_norm_rpow.aestronglyMeasurable]
  congr 1; refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p_pos.le]

/-- Explicit `diskAreaMeasure` integral formula for `‖f‖ ^ p`:
`‖f‖ ^ p = ∫ z, ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α ∂diskAreaMeasure`. -/
theorem norm_rpow_eq_integral_diskAreaMeasure (f : DiskWeightedBergmanSpace p α) :
    ‖f‖ ^ p = ∫ z, ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α ∂diskAreaMeasure := by
  rw [norm_rpow_eq_integral, integral_weightedDiskAreaMeasure_eq]
  refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z _ ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]

/-- Explicit area integral over `Metric.ball (0 : ℂ) 1` for `‖f‖ ^ p`:
`‖f‖ ^ p = Real.pi⁻¹ * ∫ z in ball (0 : ℂ) 1, ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α`. -/
theorem norm_rpow_eq_setIntegral_ball (f : DiskWeightedBergmanSpace p α) :
    ‖f‖ ^ p = Real.pi⁻¹ * ∫ z in ball (0 : ℂ) 1, ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α := by
  rw [norm_rpow_eq_integral_diskAreaMeasure, integral_diskAreaMeasure_eq, smul_eq_mul]

/-- If `‖f z‖ ≤ C` on `Metric.ball (0 : ℂ) 1` (`0 ≤ C`) and `-1 < α`, then
`‖f‖ ≤ (α + 1) ^ (-(1 / p)) * C`. -/
theorem norm_le_of_forall_mem_ball_norm_le [Fact (-1 < α)]
    {f : DiskWeightedBergmanSpace p α} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) :
    ‖f‖ ≤ (α + 1) ^ (-(1 / p)) * C := by
  have hp0 : 0 < p := p_pos
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hpow : ‖f‖ ^ p ≤ ((α + 1) ^ (-(1 / p)) * C) ^ p := by
    rw [norm_rpow_eq_integral, Real.mul_rpow (Real.rpow_nonneg hα1.le _) hC,
      ← Real.rpow_mul hα1.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
    calc ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α
        ≤ ∫ _z, C ^ p ∂weightedDiskAreaMeasure α := by
          refine integral_mono_ae f.integrable_norm_rpow (integrable_const _) ?_
          filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with z hz
          exact Real.rpow_le_rpow (norm_nonneg _) (h z hz) hp0.le
      _ = (α + 1)⁻¹ * C ^ p := by
          rw [integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hα1.le _) hC) hp0).mp hpow

/-- Exact $A_\alpha^p$-norm of the constant monomial `1`:
`‖monomial p α 0‖ ^ p = 1 / (α + 1)`. -/
theorem norm_monomial_zero_rpow [Fact (-1 < α)] :
    ‖monomial p α 0‖ ^ p = 1 / (α + 1) := by
  rw [norm_rpow_eq_integral]
  have heq : ∫ z, ‖monomial p α 0 z‖ ^ p ∂weightedDiskAreaMeasure α =
      ∫ _z, (1 : ℝ) ∂weightedDiskAreaMeasure α := by
    refine integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    simp [hz]
  rw [heq, integral_const, weightedDiskAreaMeasure_real_univ, smul_eq_mul, mul_one]

/-- Exact $A_\alpha^p$-norm of monomials in terms of `Real.Gamma`:
`‖monomial p α n‖ ^ p =
  Real.Gamma (n * p / 2 + 1) * Real.Gamma (α + 1) / Real.Gamma (n * p / 2 + α + 2)`. -/
theorem norm_monomial_rpow [Fact (-1 < α)] (n : ℕ) :
    ‖monomial p α n‖ ^ p =
      Real.Gamma ((n : ℝ) * p / 2 + 1) * Real.Gamma (α + 1) /
        Real.Gamma ((n : ℝ) * p / 2 + α + 2) := by
  have hp0 : 0 < p := p_pos
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  rw [norm_rpow_eq_integral,
    integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
      (monomial p α n).integrable_norm_rpow]
  have havg : ∀ r ∈ Ioo (0 : ℝ) 1,
      2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖monomial p α n z‖ ^ p) 0 r =
        ((1 - r ^ 2) ^ α * (r ^ 2) ^ ((n : ℝ) * p / 2)) * (2 * r) := fun r ⟨hr0, hr1⟩ ↦ by
    have hcongr : Real.circleAverage (fun z ↦ ‖monomial p α n z‖ ^ p) 0 r =
        Real.circleAverage (fun _ ↦ r ^ ((n : ℝ) * p)) 0 r := by
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
      have hwm : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwn]; exact hr1
      rw [monomial_apply_of_mem _ _ _ hwm, norm_pow, hwn, ← Real.rpow_natCast,
        ← Real.rpow_mul hr0.le]
    rw [hcongr, Real.circleAverage_const,
      show (r ^ (2 : ℕ)) ^ ((n : ℝ) * p / 2) = (r ^ (2 : ℝ)) ^ ((n : ℝ) * p / 2) by norm_cast,
      ← Real.rpow_mul hr0.le, show (2 : ℝ) * ((n : ℝ) * p / 2) = (n : ℝ) * p by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo havg,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r)
    (g := fun t : ℝ ↦ (1 - t) ^ α * t ^ ((n : ℝ) * p / 2))
    (continuous_pow 2).continuousOn (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
    fun x hx ↦ by rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx; linarith [hx.1]
  simp only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    one_pow] at hsub
  rw [hsub]
  let u : ℂ := ((n : ℝ) * p / 2 + 1 : ℝ)
  let v : ℂ := (α + 1 : ℝ)
  have hu : 0 < u.re := by
    simp only [u, Complex.ofReal_re]; linarith [mul_nonneg (Nat.cast_nonneg n) hp0.le]
  have hv : 0 < v.re := by simp only [v, Complex.ofReal_re]; linarith
  have hbeta_re : (Complex.betaIntegral u v).re =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ α * t ^ ((n : ℝ) * p / 2) := by
    rw [Complex.betaIntegral, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm (Complex.betaIntegral_convergent hu hv),
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, ht1⟩ ↦ ?_
    have hu1 : u - 1 = ((n : ℝ) * p / 2 : ℝ) := by simp [u]
    have hv1 : v - 1 = (α : ℝ) := by simp [v]
    rw [hu1, hv1, ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow (sub_pos.mpr ht1).le, ← Complex.ofReal_mul, Complex.reCLM_apply,
      Complex.ofReal_re, mul_comm]
  rw [← hbeta_re]
  have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
  have huv_pos : 0 < (n : ℝ) * p / 2 + α + 2 := by
    linarith [mul_nonneg (Nat.cast_nonneg n) hp0.le]
  have huv_eq : u + v = ((n : ℝ) * p / 2 + α + 2 : ℝ) := by simp [u, v]; ring
  have hGc_uv : Complex.Gamma (u + v) ≠ 0 := by
    rw [huv_eq, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos huv_pos).ne'
  have hbeta_eq : Complex.betaIntegral u v =
      Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v) := by
    field_simp [hGc_uv]; rw [mul_comm (Complex.betaIntegral u v)]; exact hgamma.symm
  rw [hbeta_eq, huv_eq, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  norm_cast

end NormedLemmas

/-! ### Sharp Point Evaluation, Completeness, and Taylor Coefficients -/

section PointEvaluationAndCompleteness

variable {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]

private lemma norm_apply_zero_rpow_le_integral {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgp : Integrable (fun z ↦ ‖g z‖ ^ p) (weightedDiskAreaMeasure α)) :
    ‖g 0‖ ^ p ≤ (α + 1) * ∫ z, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α := by
  have hp0 : 0 < p := p_pos
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hconst_int : Integrable (fun _ : ℂ ↦ ‖g 0‖ ^ p) (weightedDiskAreaMeasure α) :=
    integrable_const _
  have havg_le : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖g 0‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r := fun r ⟨hr0, hr1⟩ ↦ by
    have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
    have hball_sub : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hr0]; exact sphere_subset_closedBall.trans hsub
    have hd_cl : DiffContOnCl ℂ g (ball (0 : ℂ) |r|) := by
      rw [abs_of_pos hr0]
      exact ⟨hg.mono (ball_subset_ball hr1.le),
        hg.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
    have hmvp : g 0 = Real.circleAverage g 0 r := hd_cl.circleAverage.symm
    let μ : Measure ℝ := ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))
    have hμ_prob : IsProbabilityMeasure μ := ⟨by
      change (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))) univ = 1
      rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (inv_pos.mpr Real.two_pi_pos).le,
        inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]⟩
    have hcont : Continuous (fun θ : ℝ ↦ g (circleMap 0 r θ)) :=
      (hg.continuousOn.mono hball_sub).comp_continuous (continuous_circleMap 0 r)
        fun θ ↦ circleMap_mem_sphere' 0 r θ
    have hint1 : Integrable (fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖) μ :=
      ((hcont.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
    have hintp : Integrable (fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖ ^ p) μ :=
      (((hcont.norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
    have hnorm_le : ‖g 0‖ ≤ ∫ θ, ‖g (circleMap 0 r θ)‖ ∂μ := by
      rw [hmvp, Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in Ioc 0 (2 * Real.pi), g (circleMap 0 r θ)‖
          ≤ (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), ‖g (circleMap 0 r θ)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = ∫ θ, ‖g (circleMap 0 r θ)‖ ∂μ := by
            rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le,
              smul_eq_mul]
    have hjensen := DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := p) hint1 hintp
    have hp_eq : ∫ θ, ‖g (circleMap 0 r θ)‖ ^ p ∂μ =
        Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le,
        Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [hp_eq] at hjensen
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp0.le).trans hjensen
  have hint_const : ∫ _z, ‖g 0‖ ^ p ∂weightedDiskAreaMeasure α = (α + 1)⁻¹ * ‖g 0‖ ^ p := by
    rw [integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul]
  have hint_mono : (α + 1)⁻¹ * ‖g 0‖ ^ p ≤ ∫ z, ‖g z‖ ^ p ∂weightedDiskAreaMeasure α := by
    rw [← hint_const,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hconst_int,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hgp]
    refine setIntegral_mono_on (integrableOn_radial_circleAverage_weighted hconst_int)
      (integrableOn_radial_circleAverage_weighted hgp) measurableSet_Ioo fun r hr ↦ ?_
    rw [Real.circleAverage_const]
    exact mul_le_mul_of_nonneg_left (havg_le r hr)
      (mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _))
  have hmul := mul_le_mul_of_nonneg_left hint_mono hα1.le
  rwa [← mul_assoc, mul_inv_cancel₀ hα1.ne', one_mul] at hmul

/-- Sharp evaluation bound at the origin: `‖f 0‖ ≤ (α + 1) ^ (1 / p) * ‖f‖`. -/
theorem norm_apply_zero_le (f : DiskWeightedBergmanSpace p α) :
    ‖f 0‖ ≤ (α + 1) ^ (1 / p) * ‖f‖ := by
  have hp0 : 0 < p := p_pos
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have h := norm_apply_zero_rpow_le_integral (p := p) (α := α)
    f.differentiableOn f.integrable_norm_rpow
  rw [← norm_rpow_eq_integral] at h
  have hpow : ‖f 0‖ ^ p ≤ ((α + 1) ^ (1 / p) * ‖f‖) ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hα1.le _) (norm_nonneg f),
      ← Real.rpow_mul hα1.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact h
  exact (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hα1.le _) (norm_nonneg f)) hp0).mp hpow

private lemma one_sub_norm_moebius_sq {a w : ℂ} (hden : 1 - (starRingEnd ℂ) a * w ≠ 0) :
    1 - ‖(w - a) / (1 - (starRingEnd ℂ) a * w)‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 := by
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  rw [norm_div, div_pow, one_sub_div hden_pos.ne']
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.one_im,
    Complex.mul_im]
  ring

/-- **Sharp interior point-evaluation bound for $A_\alpha^p(\mathbb{D})$**:
for every `f : DiskWeightedBergmanSpace p α` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖f z‖ ≤ (α + 1) ^ (1 / p) * (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p)) * ‖f‖`. -/
theorem norm_eval_le (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (α + 1) ^ (1 / p) * (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p)) * ‖f‖ := by
  have hp0 : 0 < p := p_pos
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let a : ℂ := -z
  have ha_lt : ‖a‖ < 1 := by simpa [a] using hz_lt
  let ψ : ℂ → ℂ := fun w ↦ (w - a) / (1 - (starRingEnd ℂ) a * w)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hψ_bij : BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    refine ⟨hψ_maps, (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).injOn, ?_⟩
    intro u hu
    refine ⟨(u - (-a)) / (1 - (starRingEnd ℂ) (-a) * u),
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using ha_lt) hu, ?_⟩
    simpa [ψ] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
      (a := -a) (by simpa using ha_lt) hu
  have hden_slit : ∀ w ∈ ball (0 : ℂ) 1, 1 - (starRingEnd ℂ) a * w ∈ slitPlane := fun w hw ↦ by
    refine Or.inl ?_
    have hmul : ‖(starRingEnd ℂ) a * w‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg w, mem_ball_zero_iff.mp hw]
    have hre := Complex.re_le_norm ((starRingEnd ℂ) a * w)
    simp only [sub_re, one_re]; linarith
  have hden_ne : ∀ w ∈ ball (0 : ℂ) 1, 1 - (starRingEnd ℂ) a * w ≠ 0 :=
    fun w hw ↦ slitPlane_ne_zero (hden_slit w hw)
  let c : ℝ := (1 - ‖z‖ ^ 2) ^ ((α + 2) / p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos h1z_pos _
  let g : ℂ → ℂ := fun w ↦
    f (ψ w) * (c : ℂ) * (1 - (starRingEnd ℂ) a * w) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ((f.differentiableOn.comp hψ_diff hψ_maps).mul (differentiableOn_const _)).mul
      fun w hw ↦ (((differentiableAt_const _).sub ((differentiableAt_const _).mul
        differentiableAt_id)).cpow_const (hden_slit w hw)).differentiableWithinAt
  have hderiv_norm : ∀ w ∈ ball (0 : ℂ) 1,
      ‖deriv ψ w‖ = (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 := fun w hw ↦ by
    rw [(TauCeti.hasDerivAt_unitDiscMoebiusFormula a w (hden_ne w hw)).deriv, norm_div, norm_pow]
    congr 1
    have hza : (starRingEnd ℂ) a * a = ((‖z‖ ^ 2 : ℝ) : ℂ) := by simp [a, Complex.conj_mul']
    rw [hza, show (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg h1z_pos.le]
  let h : ℂ → ℂ := fun u ↦ f u * (((1 - ‖u‖ ^ 2) ^ (α / p) : ℝ) : ℂ)
  have hh_norm : ∀ u ∈ ball (0 : ℂ) 1,
      ‖h u‖ ^ p = ‖f u‖ ^ p * (1 - ‖u‖ ^ 2) ^ α := fun u hu ↦ by
    have h1u : 0 < 1 - ‖u‖ ^ 2 := one_sub_norm_sq_pos_of_mem hu
    dsimp only [h]
    rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg h1u.le _),
      Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg h1u.le _),
      ← Real.rpow_mul h1u.le, div_mul_cancel₀ α hp0.ne']
  have hgnorm : ∀ w ∈ ball (0 : ℂ) 1,
      ‖g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α = ‖h (ψ w)‖ ^ p * ‖deriv ψ w‖ ^ 2 := fun w hw ↦ by
    have h1w : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_of_mem hw
    have hden_pos : 0 < ‖1 - (starRingEnd ℂ) a * w‖ := norm_pos_iff.mpr (hden_ne w hw)
    have hcpow : ‖(1 - (starRingEnd ℂ) a * w) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)‖ =
        ‖1 - (starRingEnd ℂ) a * w‖ ^ (-(2 * (α + 2) / p)) := by
      rw [Complex.norm_cpow_of_ne_zero (hden_ne w hw)]; simp
    have hψ_1sq : 1 - ‖ψ w‖ ^ 2 =
        (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 := by
      dsimp only [ψ]; rw [one_sub_norm_moebius_sq (hden_ne w hw)]; simp [a]
    have hgw_rpow : ‖g w‖ ^ p =
        ‖f (ψ w)‖ ^ p * (1 - ‖z‖ ^ 2) ^ (α + 2) *
          ‖1 - (starRingEnd ℂ) a * w‖ ^ (-(2 * (α + 2))) := by
      simp only [g, norm_mul, Complex.norm_of_nonneg hc_pos.le, hcpow]
      rw [Real.mul_rpow (mul_nonneg (norm_nonneg _) hc_pos.le) (Real.rpow_nonneg hden_pos.le _),
        Real.mul_rpow (norm_nonneg _) hc_pos.le, ← Real.rpow_mul h1z_pos.le,
        div_mul_cancel₀ (α + 2) hp0.ne', ← Real.rpow_mul hden_pos.le, neg_mul,
        div_mul_cancel₀ (2 * (α + 2)) hp0.ne']
    rw [hgw_rpow, hh_norm (ψ w) (hψ_maps hw), hψ_1sq, hderiv_norm w hw]
    have hden_sq_pos : 0 < ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 := sq_pos_of_pos hden_pos
    rw [Real.div_rpow (mul_nonneg h1z_pos.le h1w.le) hden_sq_pos.le,
      Real.mul_rpow h1z_pos.le h1w.le, div_pow,
      show (‖1 - (starRingEnd ℂ) a * w‖ ^ 2) ^ α =
        ‖1 - (starRingEnd ℂ) a * w‖ ^ (2 * α) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le]; norm_num,
      show (‖1 - (starRingEnd ℂ) a * w‖ ^ 2) ^ 2 =
        ‖1 - (starRingEnd ℂ) a * w‖ ^ (4 : ℝ) by norm_cast; ring,
      show (1 - ‖z‖ ^ 2) ^ (α + 2) = (1 - ‖z‖ ^ 2) ^ α * (1 - ‖z‖ ^ 2) ^ (2 : ℝ) by
        rw [← Real.rpow_add h1z_pos],
      show ‖1 - (starRingEnd ℂ) a * w‖ ^ (-(2 * (α + 2))) =
        (‖1 - (starRingEnd ℂ) a * w‖ ^ (2 * α) *
          ‖1 - (starRingEnd ℂ) a * w‖ ^ (4 : ℝ))⁻¹ by
        rw [← Real.rpow_add hden_pos, ← Real.rpow_neg hden_pos.le]; congr 1; ring]
    norm_cast; ring
  have hh_int : Integrable (fun u ↦ ‖h u‖ ^ p) diskAreaMeasure := by
    have hf_int : Integrable (fun u ↦ ‖f u‖ ^ p * (1 - ‖u‖ ^ 2) ^ α) diskAreaMeasure :=
      (integrable_weightedDiskAreaMeasure_iff.mp f.integrable_norm_rpow).congr
        (ae_mem_ball_diskAreaMeasure.mono fun u _ ↦ by simp [smul_eq_mul, mul_comm])
    exact hf_int.congr (ae_mem_ball_diskAreaMeasure.mono fun u hu ↦ (hh_norm u hu).symm)
  have hg_int : Integrable (fun w ↦ ‖g w‖ ^ p) (weightedDiskAreaMeasure α) := by
    rw [integrable_weightedDiskAreaMeasure_iff]
    exact ((integrable_norm_rpow_mul_norm_deriv_sq_of_injOn (p := p) hψ_diff hψ_maps hψ_bij.injOn
      hh_int).congr (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ (hgnorm w hw).symm)).congr
        (ae_mem_ball_diskAreaMeasure.mono fun w _ ↦ by simp [smul_eq_mul, mul_comm])
  have hg_eq : ∫ w, ‖g w‖ ^ p ∂weightedDiskAreaMeasure α =
      ∫ u, ‖f u‖ ^ p ∂weightedDiskAreaMeasure α := by
    rw [integral_weightedDiskAreaMeasure_eq, integral_weightedDiskAreaMeasure_eq]
    calc ∫ w, ((1 - ‖w‖ ^ 2) ^ α) • ‖g w‖ ^ p ∂diskAreaMeasure
        = ∫ w, ‖h (ψ w)‖ ^ p * ‖deriv ψ w‖ ^ 2 ∂diskAreaMeasure :=
          integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by
            dsimp only; rw [smul_eq_mul, mul_comm, hgnorm w hw])
      _ = ∫ u, ‖h u‖ ^ p ∂diskAreaMeasure :=
          integral_norm_rpow_mul_norm_deriv_sq_eq_of_bijOn hψ_diff hψ_bij
      _ = ∫ u, ((1 - ‖u‖ ^ 2) ^ α) • ‖f u‖ ^ p ∂diskAreaMeasure :=
          integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun u hu ↦ by
            dsimp only; rw [hh_norm u hu, smul_eq_mul, mul_comm])
  have hbound0 := norm_apply_zero_rpow_le_integral (p := p) (α := α) hg_diff hg_int
  rw [hg_eq, ← norm_rpow_eq_integral] at hbound0
  have hbound1 : ‖g 0‖ ≤ (α + 1) ^ (1 / p) * ‖f‖ := by
    have hpow : ‖g 0‖ ^ p ≤ ((α + 1) ^ (1 / p) * ‖f‖) ^ p := by
      rw [Real.mul_rpow (Real.rpow_nonneg hα1.le _) (norm_nonneg f),
        ← Real.rpow_mul hα1.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      exact hbound0
    exact (Real.rpow_le_rpow_iff (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hα1.le _) (norm_nonneg f)) hp0).mp hpow
  rw [show g 0 = f z * (c : ℂ) by simp [g, ψ, a], norm_mul,
    Complex.norm_of_nonneg hc_pos.le] at hbound1
  have hmul := mul_le_mul_of_nonneg_left hbound1 (Real.rpow_nonneg h1z_pos.le (-((α + 2) / p)))
  have hcancel : (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p)) * (‖f z‖ * c) = ‖f z‖ := by
    rw [mul_left_comm, ← Real.rpow_add h1z_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hcancel] at hmul; linarith

/-- Uniform pointwise bound on any compact subset of `Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_eval_le_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : DiskWeightedBergmanSpace p α, ∀ z ∈ K, ‖f z‖ ≤ C * ‖f‖ := by
  have hp0 : 0 < p := p_pos
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hα2 : 0 < α + 2 := by linarith
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have hpos : 0 < 1 - ‖z₀‖ ^ 2 := one_sub_norm_sq_pos_of_mem (hKsub hz₀)
    refine ⟨(α + 1) ^ (1 / p) * (1 - ‖z₀‖ ^ 2) ^ (-((α + 2) / p)),
      mul_nonneg (Real.rpow_nonneg hα1.le _) (Real.rpow_nonneg hpos.le _), fun f z hz ↦ ?_⟩
    have hz_le : ‖z‖ ≤ ‖z₀‖ := hmax hz
    have hpow := Real.rpow_le_rpow_of_nonpos hpos
      (show 1 - ‖z₀‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z, norm_nonneg z₀, hz_le])
      (neg_nonpos.mpr (div_nonneg hα2.le hp0.le))
    have hC := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hα1.le (1 / p))
    exact (f.norm_eval_le (hKsub hz)).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg f))
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun _ _ hz ↦ (hne ▸ hz).elim⟩

/-- `DiskWeightedBergmanSpace p α` ($1 \le p < \infty$, $\alpha > -1$) is a complete normed space
(Banach space). -/
instance instCompleteSpace : CompleteSpace (DiskWeightedBergmanSpace p α) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    ((toLp p α).isometry.uniformContinuous.comp_cauchySeq hf)
  have hunif : ∀ K : Set ℂ, K ⊆ ball (0 : ℂ) 1 → IsCompact K →
      UniformCauchySeqOn (fun n z ↦ f n z) atTop K := fun K hKsub hK ↦ by
    obtain ⟨C, _, hC⟩ := exists_norm_eval_le_on_compact (p := p) (α := α) hK hKsub
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hbound := hC (f m - f n) z hz; rw [sub_apply, ← dist_eq_norm] at hbound
    calc dist (f m z) (f n z) ≤ C * ‖f m - f n‖ := hbound
      _ ≤ (C + 1) * dist (f m) (f n) := by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hpoint : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z hz ↦
    ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
      (mem_singleton z)).tendsto_limUnder
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ f n z) g atTop (ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
      (hunif K hKsub hK).tendstoUniformlyOn_of_tendsto fun z hz ↦ hpoint z (hKsub hz)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hloc.differentiableOn (Eventually.of_forall fun n ↦ (f n).differentiableOn) isOpen_ball
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hu_ae : (u : ℂ → ℂ) =ᵐ[weightedDiskAreaMeasure α] g := by
    filter_upwards [hns_lim, ae_all_iff.mpr fun n ↦ (f n).toLp_coeFn_ae,
      ae_mem_ball_weightedDiskAreaMeasure α] with z hz hzf hzB
    exact tendsto_nhds_unique hz
      (((hpoint z hzB).comp hns.tendsto_atTop).congr fun n ↦ (hzf (ns n)).symm)
  let F : DiskWeightedBergmanSpace p α :=
    mkOfDifferentiableOn p α g hg_diff ((Lp.memLp u).ae_eq hu_ae)
  have hF_toLp : toLp p α F = u := by
    apply Lp.ext
    filter_upwards [F.toLp_coeFn_ae, hu_ae, ae_mem_ball_weightedDiskAreaMeasure α] with z h1 h2 hzB
    rw [h1, mkOfDifferentiableOn_apply_of_mem p α _ _ _ hzB, ← h2]
  refine ⟨F, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn
  rw [← (toLp p α).isometry.dist_eq, hF_toLp]; exact hn

end PointEvaluationAndCompleteness

section Functionals

variable (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]

/-- Bounded point-evaluation functional `f ↦ f z` on `DiskWeightedBergmanSpace p α`
for `z ∈ Metric.ball (0 : ℂ) 1`. -/
def evalCLM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    DiskWeightedBergmanSpace p α →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    ((α + 1) ^ (1 / p) * (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p))) (fun f ↦ f.norm_eval_le hz)

/-- Bounded `n`-th Taylor coefficient functional `f ↦ (n!)⁻¹ * iteratedDeriv n f 0`
on `DiskWeightedBergmanSpace p α`. -/
def taylorCoeffCLM (n : ℕ) : DiskWeightedBergmanSpace p α →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
      map_add' := fun f g ↦ by
        have hfc : ContDiffAt ℂ n f 0 :=
          (f.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
        have hgc : ContDiffAt ℂ n g 0 :=
          (g.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
        change (n.factorial : ℂ)⁻¹ * iteratedDeriv n ((f : ℂ → ℂ) + (g : ℂ → ℂ)) 0 = _
        rw [iteratedDeriv_add hfc hgc, mul_add]
      map_smul' := fun c f ↦ by
        change (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z ↦ c * f z) 0 = _
        rw [iteratedDeriv_const_mul_field c, RingHom.id_apply, smul_eq_mul]; ring }
    (2 ^ n * ((α + 1) ^ (1 / p) * (3 / 4 : ℝ) ^ (-((α + 2) / p))))
    (fun f ↦ by
      have hdiff : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (0 : ℂ) (1 / 2)) :=
        ⟨f.differentiableOn.mono (ball_subset_ball (by norm_num)),
          f.continuousOn.mono (closure_ball_subset_closedBall.trans
            (closedBall_subset_ball (by norm_num)))⟩
      let C : ℝ := (α + 1) ^ (1 / p) * (3 / 4 : ℝ) ^ (-((α + 2) / p))
      have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
        (R := 1 / 2) (C := C * ‖f‖) (by norm_num) hdiff fun w hw ↦ by
          have hw_norm : ‖w‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hw
          have hev := f.norm_eval_le (by rw [mem_ball_zero_iff, hw_norm]; norm_num)
          have hwn_eq : (1 : ℝ) - ‖w‖ ^ 2 = 3 / 4 := by rw [hw_norm]; norm_num
          rwa [hwn_eq] at hev
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
      calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖
          ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * (C * ‖f‖) / (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
        _ = 2 ^ n * C * ‖f‖ := by rw [one_div, inv_pow, div_inv_eq_mul]; field_simp [hfac.ne'])

end Functionals

section FunctionalLemmas

variable {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]

@[simp, grind =]
theorem evalCLM_apply (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1)
    (f : DiskWeightedBergmanSpace p α) : evalCLM p α z hz f = f z := rfl

/-- Sharp operator norm bound
`‖evalCLM p α z hz‖ ≤ (α + 1) ^ (1 / p) * (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p))`. -/
theorem norm_evalCLM_le (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖evalCLM p α z hz‖ ≤ (α + 1) ^ (1 / p) * (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p)) := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg (Real.rpow_nonneg hα1.le _)
      (Real.rpow_nonneg (one_sub_norm_sq_pos_of_mem hz).le _)) _

@[simp, grind =]
theorem taylorCoeffCLM_apply (n : ℕ) (f : DiskWeightedBergmanSpace p α) :
    taylorCoeffCLM p α n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := rfl

/-- Every `f : DiskWeightedBergmanSpace p α` is represented on `Metric.ball (0 : ℂ) 1` by its
Taylor series with coefficients `taylorCoeffCLM p α n f`. -/
theorem hasSum_taylorCoeffCLM_mul_pow (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM p α n f * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hz).congr_fun fun n ↦ by
    simp only [taylorCoeffCLM_apply, sub_zero, smul_eq_mul]; ring

/-- The `n`-th Taylor coefficient of `monomial p α m` is `1` if `n = m` and `0` otherwise. -/
theorem taylorCoeffCLM_monomial (n m : ℕ) :
    taylorCoeffCLM p α n (monomial p α m) = if n = m then 1 else 0 := by
  have hev : (monomial p α m : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ m) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact monomial_apply_of_mem p α m hz
  rw [taylorCoeffCLM_apply, hev.iteratedDeriv_eq n, iteratedDeriv_fun_pow_zero]
  by_cases h : n = m
  · subst h; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · simp [h]

/-- Two elements of `DiskWeightedBergmanSpace p α` with identical Taylor coefficients at `0` are
equal. -/
theorem ext_of_taylorCoeffCLM_eq {f g : DiskWeightedBergmanSpace p α}
    (h : ∀ n : ℕ, taylorCoeffCLM p α n f = taylorCoeffCLM p α n g) : f = g :=
  ext fun z hz ↦ (f.hasSum_taylorCoeffCLM_mul_pow hz).unique
    (by simpa [h] using g.hasSum_taylorCoeffCLM_mul_pow hz)

end FunctionalLemmas

/-! ### Conjugation Involution -/

section ConjugationInvolution

/-- If `f : DiskWeightedBergmanSpace p α`, then `z ↦ star (f (star z))` is in
`L^p(weightedDiskAreaMeasure α)`. -/
theorem memLp_conj_comp_conj {p α : ℝ} (f : DiskWeightedBergmanSpace p α) :
    MemLp (fun z ↦ star (f (star z))) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hcomp : MemLp (fun z ↦ f (star z)) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) :=
    f.memLp.comp_measurePreserving (measurePreserving_star_weightedDiskAreaMeasure α)
  exact MemLp.of_le_mul hcomp (c := 1)
    (continuous_star.comp_aestronglyMeasurable hcomp.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by simp)

/-- Conjugate-linear isometric involution `f ↦ (z ↦ star (f (star z)))` on
`DiskWeightedBergmanSpace p α`. -/
def conjInvolution (p α : ℝ) [Fact (1 ≤ p)] :
    DiskWeightedBergmanSpace p α ≃ₗᵢ⋆[ℂ] DiskWeightedBergmanSpace p α where
  toFun f := mkOfDifferentiableOn p α (fun z ↦ star (f (star z)))
    (DiskBergmanSpace.differentiableOn_conj_comp_conj f.differentiableOn)
    (memLp_conj_comp_conj f)
  invFun f := mkOfDifferentiableOn p α (fun z ↦ star (f (star z)))
    (DiskBergmanSpace.differentiableOn_conj_comp_conj f.differentiableOn)
    (memLp_conj_comp_conj f)
  map_add' f g := by ext z hz; simp [hz]
  map_smul' c f := by ext z hz; simp [hz]
  left_inv f := by
    ext z hz
    have hsz : (starRingEnd ℂ) z ∈ ball (0 : ℂ) 1 := by simpa using hz
    simp only [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz, Complex.star_def,
      mkOfDifferentiableOn_apply_of_mem p α _ _ _ hsz]
    simp
  right_inv f := by
    ext z hz
    have hsz : (starRingEnd ℂ) z ∈ ball (0 : ℂ) 1 := by simpa using hz
    simp only [mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz, Complex.star_def,
      mkOfDifferentiableOn_apply_of_mem p α _ _ _ hsz]
    simp
  norm_map' f := by
    let F : DiskWeightedBergmanSpace p α :=
      mkOfDifferentiableOn p α (fun z ↦ star (f (star z)))
        (DiskBergmanSpace.differentiableOn_conj_comp_conj f.differentiableOn)
        (memLp_conj_comp_conj f)
    have hpow : ‖F‖ ^ p = ‖f‖ ^ p := by
      rw [norm_rpow_eq_integral, norm_rpow_eq_integral]
      calc ∫ z, ‖F z‖ ^ p ∂weightedDiskAreaMeasure α
          = ∫ z, ‖f (star z)‖ ^ p ∂weightedDiskAreaMeasure α :=
            integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
              simp [F, hz])
        _ = ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α :=
            integral_star_weightedDiskAreaMeasure α (fun z ↦ ‖f z‖ ^ p)
    exact Real.rpow_left_injOn (p_pos (p := p)).ne' (norm_nonneg F) (norm_nonneg f) hpow

variable {p α : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskWeightedBergmanSpace.conjInvolution`. -/
theorem conjInvolution_def (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    conjInvolution p α f z = (ball (0 : ℂ) 1).indicator (fun w ↦ star (f (star w))) z := rfl

@[simp, grind =]
theorem conjInvolution_apply_of_mem (f : DiskWeightedBergmanSpace p α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    conjInvolution p α f z = star (f (star z)) := by
  rw [conjInvolution_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `conjInvolution p α f` vanishes. -/
@[grind =]
theorem conjInvolution_apply_of_notMem (f : DiskWeightedBergmanSpace p α) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    conjInvolution p α f z = 0 := by
  rw [conjInvolution_def, indicator_of_notMem hz]

@[simp]
theorem conjInvolution_symm : (conjInvolution p α).symm = conjInvolution p α := rfl

end ConjugationInvolution

end DiskWeightedBergmanSpace

end Complex
