module

public import PaperLib.Statistics.GoodnessOfFit.RankedProbabilityScore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Continuous Ranked Probability Score of Real Measures

Measure-theoretic Continuous Ranked Probability Score ($\mathrm{CRPS}$) for Borel measures on
$\mathbb{R}$, bridging finite-sample `Statistics.ensembleCrps` via the empirical probability
measure, establishing CDF tail-integral layer-cake identities, the Cram\'er--Gneiting--Raftery
energy representation, the general midpoint-CDF expectation identity (and its atomless
specialization), nonnegative-support formulas, affine equivariance, strict properness on integrable
real probability laws, closed-form evaluation for the exponential law, and an atomless sharpness
counterexample at `Measure.dirac 1`.

## Main declarations

- `Statistics.crps`, `Statistics.crps_nonneg`, `Statistics.crps_dirac`,
  `Statistics.crps_eq_zero_iff`: measure-theoretic Continuous Ranked Probability Score
  $\int_{\mathbb{R}} (F_\mu(x) - \mathbf{1}_{[y, \infty)}(x))^2 \,\mathrm{d}x$, nonnegativity,
  exact Dirac evaluation $|x - y|$, and zero characterization for integrable probability laws.
- `Statistics.empiricalMeasure`, `Statistics.isProbabilityMeasure_empiricalMeasure`,
  `Statistics.cdf_empiricalMeasure`, `Statistics.crps_empiricalMeasure_eq_ensembleCrps`:
  finite-sample empirical probability measure and exact bridge identifying `Statistics.crps` on
  `Statistics.empiricalMeasure` with `Statistics.ensembleCrps`.
- `Statistics.integrableOn_cdf_Iic`, `Statistics.integral_cdf_Iic`,
  `Statistics.integrableOn_one_sub_cdf_Ioi`, `Statistics.integral_one_sub_cdf_Ioi`,
  `Statistics.integrable_sq_cdf_sub_indicator`: tail integrability and layer-cake expectation
  identities on $(-\infty, y]$ and $(y, \infty)$, together with global $L^2(\mathbb{R})$
  integrability of the CDF discrepancy.
- `Statistics.midCdf`, `Statistics.midCdf_eq_cdf_of_nullSingletonClass`,
  `Statistics.crps_eq_integral_abs_sub_half_integral_prod`,
  `Statistics.crps_eq_expectation_sub_midCdf`, `Statistics.crps_eq_expectation_sub`,
  `Statistics.crps_eq_expectation_add_sub`: Cram\'er--Gneiting--Raftery energy identity for all
  integrable probability laws, midpoint-CDF expectation formula without atomlessness, and
  standard atomless expectation identities under `[NullSingletonClass μ]`.
- `Statistics.integral_crps_sub_self_eq_integral_sq_cdf_sub`,
  `Statistics.integral_crps_self_le`, `Statistics.integral_crps_strict_proper`: expected excess
  CRPS equals the integrated squared CDF distance $\int_{\mathbb{R}} (F_\mu(x) - F_\nu(x))^2
  \,\mathrm{d}x$, establishing strict properness of $\mathrm{CRPS}$.
- `Statistics.integral_abs_sub_eq_of_measure_Iio_eq_zero`,
  `Statistics.crps_of_measure_Iio_eq_zero_of_nonpos`, `Statistics.crps_add_const`,
  `Statistics.crps_neg`, `Statistics.crps_mul_const`: nonnegative-support identities and
  translation, reflection, and scale equivariance.
- `Statistics.crps_expMeasure`, `Statistics.crps_expMeasure_one_zero`,
  `Statistics.exists_crps_ne_expectation_sub_dirac`: closed-form exponential CRPS and sharpness
  witness showing `[NullSingletonClass μ]` cannot be dropped from
  `Statistics.crps_eq_expectation_sub`.

## References

* Matthew LeDuc, *The Continuous Rank Probability Score of a Generalized Beta-Prime Distribution
  and Some Special Cases*, arXiv:2603.13622 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Statistics

/-! ### Step-Function Integrals and Right-Continuity Helpers -/

private lemma sq_step_sub_eq_indicator_Ico (x z t : ℝ) :
    ((if x ≤ t then (1 : ℝ) else 0) - if z ≤ t then 1 else 0) ^ 2 =
      (Set.Ico (min x z) (max x z)).indicator (1 : ℝ → ℝ) t := by
  by_cases hx : x ≤ t <;> by_cases hz : z ≤ t
  · have hmem : t ∉ Set.Ico (min x z) (max x z) := fun hm ↦
      not_lt_of_ge (max_le hx hz) hm.2
    simp [hx, hz, hmem]
  · have hlt : t < z := lt_of_not_ge hz
    have hmem : t ∈ Set.Ico (min x z) (max x z) :=
      ⟨(min_le_left x z).trans hx, hlt.trans_le (le_max_right x z)⟩
    simp [hx, hz, hmem]
  · have hlt : t < x := lt_of_not_ge hx
    have hmem : t ∈ Set.Ico (min x z) (max x z) :=
      ⟨(min_le_right x z).trans hz, hlt.trans_le (le_max_left x z)⟩
    simp [hx, hz, hmem]
  · have hmem : t ∉ Set.Ico (min x z) (max x z) := fun hm ↦
      not_le_of_gt (lt_min (lt_of_not_ge hx) (lt_of_not_ge hz)) hm.1
    simp [hx, hz, hmem]

private lemma integrable_sq_step_sub (x z : ℝ) :
    Integrable (fun t : ℝ ↦ ((if x ≤ t then (1 : ℝ) else 0) - if z ≤ t then 1 else 0) ^ 2) := by
  have hfun : (fun t : ℝ ↦ ((if x ≤ t then (1 : ℝ) else 0) - if z ≤ t then 1 else 0) ^ 2) =
      (Set.Ico (min x z) (max x z)).indicator (1 : ℝ → ℝ) := by
    ext t; exact sq_step_sub_eq_indicator_Ico x z t
  rw [hfun, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (hs := by simp [Real.volume_Ico])

private lemma integral_sq_step_sub (x z : ℝ) :
    (∫ t : ℝ, ((if x ≤ t then (1 : ℝ) else 0) - if z ≤ t then 1 else 0) ^ 2) = |x - z| := by
  have hfun : (fun t : ℝ ↦ ((if x ≤ t then (1 : ℝ) else 0) - if z ≤ t then 1 else 0) ^ 2) =
      (Set.Ico (min x z) (max x z)).indicator (1 : ℝ → ℝ) := by
    ext t; exact sq_step_sub_eq_indicator_Ico x z t
  rw [hfun, integral_indicator_one measurableSet_Ico,
    Real.volume_real_Ico_of_le (min_le_max (a := x) (b := z)), max_sub_min_eq_abs, abs_sub_comm]

private lemma step_mul_eq_polarization (a b y t : ℝ) :
    ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) =
      (((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 +
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 -
        ((if a ≤ t then (1 : ℝ) else 0) - if b ≤ t then 1 else 0) ^ 2) / 2 := by
  ring

private lemma integrable_step_mul (a b y : ℝ) :
    Integrable (fun t : ℝ ↦
      ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0)) := by
  have hfun : (fun t : ℝ ↦
      ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0)) =
      fun t : ℝ ↦ (((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 +
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 -
        ((if a ≤ t then (1 : ℝ) else 0) - if b ≤ t then 1 else 0) ^ 2) / 2 := by
    ext t; exact step_mul_eq_polarization a b y t
  rw [hfun]
  exact (((integrable_sq_step_sub a y).add (integrable_sq_step_sub b y)).sub
    (integrable_sq_step_sub a b)).div_const 2

private lemma integral_step_mul (a b y : ℝ) :
    (∫ t : ℝ,
      ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0)) =
      (|a - y| + |b - y| - |a - b|) / 2 := by
  have hfun : (fun t : ℝ ↦
      ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) *
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0)) =
      fun t : ℝ ↦ (((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 +
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 -
        ((if a ≤ t then (1 : ℝ) else 0) - if b ≤ t then 1 else 0) ^ 2) / 2 := by
    ext t; exact step_mul_eq_polarization a b y t
  have h1 := integrable_sq_step_sub a y
  have h2 := integrable_sq_step_sub b y
  have h3 := integrable_sq_step_sub a b
  have h12 : Integrable (fun t : ℝ ↦
      ((if a ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2 +
        ((if b ≤ t then (1 : ℝ) else 0) - if y ≤ t then 1 else 0) ^ 2) := h1.add h2
  rw [hfun, integral_div, integral_sub h12 h3, integral_add h1 h2,
    integral_sq_step_sub, integral_sq_step_sub, integral_sq_step_sub]

private lemma eq_of_ae_eq_of_rightContinuous {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume] g) (hf : ∀ x, ContinuousWithinAt f (Set.Ici x) x)
    (hg : ∀ x, ContinuousWithinAt g (Set.Ici x) x) :
    f = g := by
  ext x
  have hseq : ∀ n : ℕ, ∃ t ∈ Set.Ioo x (x + ((n : ℝ) + 1)⁻¹), f t = g t := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hvol : volume (Set.Ioo x (x + ((n : ℝ) + 1)⁻¹)) ≠ 0 := by
      rw [Real.volume_Ioo]
      simp only [add_sub_cancel_left]
      exact (ENNReal.ofReal_pos.mpr hpos).ne'
    have hnot : ¬ ∀ t ∈ Set.Ioo x (x + ((n : ℝ) + 1)⁻¹), f t ≠ g t := by
      intro hall
      have hsub : Set.Ioo x (x + ((n : ℝ) + 1)⁻¹) ⊆ {t | f t ≠ g t} := hall
      exact hvol (measure_mono_null hsub (ae_iff.mp hfg))
    push Not at hnot
    exact hnot
  choose t ht_mem ht_eq using hseq
  have ht_tendsto : Tendsto t atTop (𝓝[Set.Ici x] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (ht_mem n).1.le⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ (ht_mem n).1.le) (fun n ↦ (ht_mem n).2.le)
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  exact tendsto_nhds_unique ((hf x).tendsto.comp ht_tendsto)
    (((hg x).tendsto.comp ht_tendsto).congr fun n ↦ (ht_eq n).symm)

/-! ### Definition, Dirac Evaluation, Zero Criterion, and Empirical Bridge -/

section BasicCrps

/-- Measure-theoretic Continuous Ranked Probability Score
$\int_{\mathbb{R}} (F_\mu(x) - \mathbf{1}_{[y, \infty)}(x))^2 \,\mathrm{d}x$ comparing the
cumulative distribution function of a real Borel measure $\mu$ against the Heaviside step
function at a realized observation $y \in \mathbb{R}$. -/
noncomputable def crps (μ : Measure ℝ) (y : ℝ) : ℝ :=
  ∫ x : ℝ, (cdf μ x - if y ≤ x then (1 : ℝ) else 0) ^ 2

/-- Definitional expansion of `Statistics.crps`. -/
lemma crps_def (μ : Measure ℝ) (y : ℝ) :
    crps μ y = ∫ x : ℝ, (cdf μ x - if y ≤ x then (1 : ℝ) else 0) ^ 2 := rfl

/-- Unconditional nonnegativity of `Statistics.crps`. -/
theorem crps_nonneg (μ : Measure ℝ) (y : ℝ) : 0 ≤ crps μ y :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact evaluation of `Statistics.crps` on a Dirac point mass:
$\mathrm{CRPS}(\delta_x, y) = |x - y|$. -/
theorem crps_dirac (x y : ℝ) : crps (Measure.dirac x) y = |x - y| := by
  rw [crps_def]
  simp_rw [TauCeti.Probability.cdf_dirac]
  exact integral_sq_step_sub x y

/-- Empirical measure $|s|^{-1} \sum_{i \in s} \delta_{u_i}$ on $\mathbb{R}$ associated to a
finite ensemble $u : \iota \to \mathbb{R}$ over $s : \mathrm{Finset}\ \iota$, evaluating to the
zero measure when $s = \emptyset$. -/
noncomputable def empiricalMeasure {ι : Type*} (s : Finset ι) (u : ι → ℝ) : Measure ℝ :=
  (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (u i)

/-- Definitional expansion of `Statistics.empiricalMeasure`. -/
lemma empiricalMeasure_def {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    empiricalMeasure s u = (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (u i) := rfl

/-- The empirical measure of an empty ensemble is the zero measure. -/
@[simp, grind =]
lemma empiricalMeasure_empty {ι : Type*} (u : ι → ℝ) :
    empiricalMeasure (∅ : Finset ι) u = 0 := by
  simp [empiricalMeasure_def]

/-- For any nonempty finite set `s`, `Statistics.empiricalMeasure s u` is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (u : ι → ℝ) : IsProbabilityMeasure (empiricalMeasure s u) := by
  refine ⟨?_⟩
  rw [empiricalMeasure_def, smul_apply, smul_eq_mul, sum_apply]
  simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hs.card_ne_zero)
    (ENNReal.natCast_ne_top s.card)

/-- For any nonempty finite set `s`, the cumulative distribution function of
`Statistics.empiricalMeasure s u` equals `Statistics.empiricalCdf s u`. -/
theorem cdf_empiricalMeasure {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (u : ι → ℝ) (t : ℝ) :
    cdf (empiricalMeasure s u) t = empiricalCdf s u t := by
  have _ : IsProbabilityMeasure (empiricalMeasure s u) :=
    isProbabilityMeasure_empiricalMeasure hs u
  rw [cdf_eq_real, measureReal_def, empiricalMeasure_def, smul_apply, smul_eq_mul, sum_apply]
  have hcard :
      ∑ i ∈ s, Measure.dirac (u i) (Set.Iic t) =
        ((s.filter fun i ↦ u i ≤ t).card : ℝ≥0∞) := by
    calc
      ∑ i ∈ s, Measure.dirac (u i) (Set.Iic t)
          = ∑ i ∈ s, if u i ≤ t then (1 : ℝ≥0∞) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : u i ≤ t <;>
              simp [Measure.dirac_apply' _ measurableSet_Iic, hi]
      _ = ((s.filter fun i ↦ u i ≤ t).card : ℝ≥0∞) := by rw [Finset.sum_boole]
  rw [hcard, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div, empiricalCdf_def]

/-- Exact bridge between the measure-theoretic score `Statistics.crps` on
`Statistics.empiricalMeasure s u` and the finite-ensemble score `Statistics.ensembleCrps s u y` for
any nonempty finite set `s`. -/
theorem crps_empiricalMeasure_eq_ensembleCrps {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (u : ι → ℝ) (y : ℝ) :
    crps (empiricalMeasure s u) y = ensembleCrps s u y := by
  rw [crps_def]
  simp_rw [cdf_empiricalMeasure hs u]
  exact integral_sq_empiricalCdf_sub_indicator hs u y

end BasicCrps

/-! ### Tail Integrals and Global $L^2(\mathbb{R})$ Integrability -/

section TailIntegrals

private lemma lintegral_ofReal_cdf_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ] (y : ℝ) :
    ∫⁻ x in Set.Iic y, ENNReal.ofReal (cdf μ x) =
      ∫⁻ t, ENNReal.ofReal (max (y - t) 0) ∂μ := by
  have h1 : ∫⁻ x in Set.Iic y, ENNReal.ofReal (cdf μ x) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (cdf μ (y - s)) := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
      ← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_sub_left_eq_self _ y]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioi (0 : ℝ)
    · have hmem : y - s ∈ Set.Iio y := sub_lt_self y hs
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
    · have hnmem : y - s ∉ Set.Iio y := fun h ↦ hs (by simpa [Set.mem_Iio] using h)
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hs]
  rw [h1]
  have hmeas : AEMeasurable (fun t : ℝ ↦ max (y - t) 0) μ := by fun_prop
  have hnn : 0 ≤ᵐ[μ] fun t : ℝ ↦ max (y - t) 0 := ae_of_all _ fun _ ↦ le_max_right _ _
  rw [lintegral_eq_lintegral_meas_le μ hnn hmeas]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [ofReal_cdf]
  congr 1; ext t
  simp only [Set.mem_Iic, Set.mem_ofPred_eq, le_max_iff]
  constructor
  · intro ht; exact Or.inl (by linarith)
  · rintro (ht | ht)
    · linarith
    · exact absurd (hs.trans_le ht) (lt_irrefl 0)

private lemma lintegral_ofReal_one_sub_cdf_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] (y : ℝ) :
    ∫⁻ x in Set.Ioi y, ENNReal.ofReal (1 - cdf μ x) =
      ∫⁻ t, ENNReal.ofReal (max (t - y) 0) ∂μ := by
  have h1 : ∫⁻ x in Set.Ioi y, ENNReal.ofReal (1 - cdf μ x) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 - cdf μ (y + s)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_left_eq_self _ y]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioi (0 : ℝ)
    · have hmem : y + s ∈ Set.Ioi y := lt_add_of_pos_right y hs
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
    · have hnmem : y + s ∉ Set.Ioi y := fun h ↦ hs (by simpa [Set.mem_Ioi] using h)
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hs]
  rw [h1]
  have hmeas : AEMeasurable (fun t : ℝ ↦ max (t - y) 0) μ := by fun_prop
  have hnn : 0 ≤ᵐ[μ] fun t : ℝ ↦ max (t - y) 0 := ae_of_all _ fun _ ↦ le_max_right _ _
  rw [lintegral_eq_lintegral_meas_lt μ hnn hmeas]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ _)]
  congr 1; ext t
  simp only [Set.mem_Ioi, Set.mem_ofPred_eq, lt_max_iff]
  constructor
  · intro ht; exact Or.inl (by linarith)
  · rintro (ht | ht)
    · linarith
    · exact absurd (hs.trans ht) (lt_irrefl 0)

/-- Lower-tail integrability of the CDF: for any integrable real probability measure `μ`, `cdf μ`
is Lebesgue integrable on `(-∞, y]`. -/
theorem integrableOn_cdf_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (y : ℝ) : IntegrableOn (cdf μ) (Set.Iic y) := by
  have hmax : Integrable (fun t : ℝ ↦ max (y - t) 0) μ :=
    ((integrable_const y).sub hint).sup (integrable_const 0)
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (monotone_cdf μ).measurable.aestronglyMeasurable
    (ae_of_all _ fun x ↦ cdf_nonneg μ x), lintegral_ofReal_cdf_Iic]
  exact (lintegral_ofReal_ne_top_iff_integrable hmax.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ le_max_right _ _)).mpr hmax

/-- Lower-tail layer-cake identity: $\int_{(-\infty, y]} F_\mu(x)\,\mathrm{d}x =
\int \max(y - t, 0)\,\mathrm{d}\mu(t)$. -/
theorem integral_cdf_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (y : ℝ) :
    (∫ x in Set.Iic y, cdf μ x) = ∫ t, max (y - t) 0 ∂μ := by
  have hmax : Integrable (fun t : ℝ ↦ max (y - t) 0) μ :=
    ((integrable_const y).sub hint).sup (integrable_const 0)
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Set.Iic y))
    (ae_of_all _ fun x ↦ cdf_nonneg μ x) (monotone_cdf μ).measurable.aestronglyMeasurable
  have h2 := integral_eq_lintegral_of_nonneg_ae (μ := μ)
    (f := fun t : ℝ ↦ max (y - t) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _) hmax.aestronglyMeasurable
  rw [h1, lintegral_ofReal_cdf_Iic, ← h2]

/-- Upper-tail integrability of the survival function: for any integrable real probability measure
`μ`, `fun x ↦ 1 - cdf μ x` is Lebesgue integrable on `(y, ∞)`. -/
theorem integrableOn_one_sub_cdf_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (y : ℝ) : IntegrableOn (fun x ↦ 1 - cdf μ x) (Set.Ioi y) := by
  have hmax : Integrable (fun t : ℝ ↦ max (t - y) 0) μ :=
    (hint.sub (integrable_const y)).sup (integrable_const 0)
  have hm : Measurable (fun x ↦ 1 - cdf μ x) := measurable_const.sub (monotone_cdf μ).measurable
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ sub_nonneg.mpr (cdf_le_one μ x)), lintegral_ofReal_one_sub_cdf_Ioi]
  exact (lintegral_ofReal_ne_top_iff_integrable hmax.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ le_max_right _ _)).mpr hmax

/-- Upper-tail layer-cake identity: $\int_{(y, \infty)} (1 - F_\mu(x))\,\mathrm{d}x =
\int \max(t - y, 0)\,\mathrm{d}\mu(t)$. -/
theorem integral_one_sub_cdf_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (y : ℝ) :
    (∫ x in Set.Ioi y, (1 - cdf μ x)) = ∫ t, max (t - y) 0 ∂μ := by
  have hmax : Integrable (fun t : ℝ ↦ max (t - y) 0) μ :=
    (hint.sub (integrable_const y)).sup (integrable_const 0)
  have hm : Measurable (fun x ↦ 1 - cdf μ x) := measurable_const.sub (monotone_cdf μ).measurable
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Set.Ioi y))
    (ae_of_all _ fun x ↦ sub_nonneg.mpr (cdf_le_one μ x)) hm.aestronglyMeasurable
  have h2 := integral_eq_lintegral_of_nonneg_ae (μ := μ)
    (f := fun t : ℝ ↦ max (t - y) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _) hmax.aestronglyMeasurable
  rw [h1, lintegral_ofReal_one_sub_cdf_Ioi, ← h2]

/-- Global Lebesgue integrability of $x \mapsto (F_\mu(x) - \mathbf{1}_{[y, \infty)}(x))^2$ for
any integrable real probability measure `μ`. -/
theorem integrable_sq_cdf_sub_indicator {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (y : ℝ) :
    Integrable (fun x : ℝ ↦ (cdf μ x - if y ≤ x then (1 : ℝ) else 0) ^ 2) := by
  have hm : Measurable (fun x : ℝ ↦ (cdf μ x - if y ≤ x then (1 : ℝ) else 0) ^ 2) :=
    ((monotone_cdf μ).measurable.sub
      (measurable_const.ite measurableSet_Ici measurable_const)).pow_const 2
  have hIio : IntegrableOn (fun x : ℝ ↦ (cdf μ x - if y ≤ x then (1 : ℝ) else 0) ^ 2)
      (Set.Iio y) := by
    refine ((integrableOn_cdf_Iic hint y).mono_set Set.Iio_subset_Iic_self).mono'
      hm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Iio fun x (hx : x < y) ↦ ?_
    have hnot : ¬ y ≤ x := not_le_of_gt hx
    rw [ite_eq_right hnot, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_left (cdf_nonneg μ x) (cdf_le_one μ x)
  have hIic : IntegrableOn (fun x : ℝ ↦ (cdf μ x - if y ≤ x then (1 : ℝ) else 0) ^ 2)
      (Set.Iic y) := by
    rw [IntegrableOn, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    exact hIio
  have hIoi : IntegrableOn (fun x : ℝ ↦ (cdf μ x - if y ≤ x then (1 : ℝ) else 0) ^ 2)
      (Set.Ioi y) := by
    refine (integrableOn_one_sub_cdf_Ioi hint y).mono' hm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : y < x) ↦ ?_
    rw [ite_eq_left hx.le, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq : (cdf μ x - 1) ^ 2 = (1 - cdf μ x) ^ 2 := by ring
    rw [hsq, sq]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (cdf_le_one μ x))
      (sub_le_self 1 (cdf_nonneg μ x))
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := y)]
  exact hIic.union hIoi

/-- Exact zero characterization of `Statistics.crps` for integrable real probability measures:
$\mathrm{CRPS}(\mu, y) = 0$ if and only if $\mu = \delta_y$. -/
theorem crps_eq_zero_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (y : ℝ) :
    crps μ y = 0 ↔ μ = Measure.dirac y := by
  constructor
  · intro hzero
    rw [crps_def, integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_sq_cdf_sub_indicator hint y)] at hzero
    have hae : ⇑(cdf μ) =ᵐ[volume] ⇑(cdf (Measure.dirac y)) := by
      filter_upwards [hzero] with x hx
      rw [TauCeti.Probability.cdf_dirac]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hcdf : cdf μ = cdf (Measure.dirac y) := by
      ext x
      have hfun := eq_of_ae_eq_of_rightContinuous hae
        (fun t ↦ (cdf μ).right_continuous t)
        (fun t ↦ (cdf (Measure.dirac y)).right_continuous t)
      exact congrFun hfun x
    exact Measure.eq_of_cdf μ (Measure.dirac y) hcdf
  · intro hμ
    rw [hμ, crps_dirac, sub_self, abs_zero]

end TailIntegrals

/-! ### Cramér--Gneiting--Raftery Identity, Midpoint CDF, and Strict Properness -/

section EnergyAndMidCdf

/-- Cram\'er--Gneiting--Raftery energy identity for every integrable real probability measure
$\mu$ (without atomlessness): $\mathrm{CRPS}(\mu, y) = \mathbb{E}_\mu[|X - y|] -
\frac{1}{2}\mathbb{E}_{\mu \otimes \mu}[|X_1 - X_2|]$. -/
theorem crps_eq_integral_abs_sub_half_integral_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (y : ℝ) :
    crps μ y = (∫ t, |t - y| ∂μ) - (1 / 2 : ℝ) * ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ) := by
  let F : ℝ → ℝ × ℝ → ℝ := fun x z ↦
    ((if z.1 ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0) *
      ((if z.2 ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hm1 : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ if p.2.1 ≤ p.1 then (1 : ℝ) else 0) :=
      measurable_const.ite (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst)
        measurable_const
    have hm2 : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ if p.2.2 ≤ p.1 then (1 : ℝ) else 0) :=
      measurable_const.ite (measurableSet_le (measurable_snd.comp measurable_snd) measurable_fst)
        measurable_const
    have hm3 : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ if y ≤ p.1 then (1 : ℝ) else 0) :=
      measurable_const.ite (measurableSet_le measurable_const measurable_fst) measurable_const
    exact (hm1.sub hm3).mul (hm2.sub hm3)
  have h1 : Integrable (fun z : ℝ × ℝ ↦ |z.1 - y|) (μ.prod μ) :=
    ((hint.sub (integrable_const y)).norm).comp_fst μ
  have h2 : Integrable (fun z : ℝ × ℝ ↦ |z.2 - y|) (μ.prod μ) :=
    ((hint.sub (integrable_const y)).norm).comp_snd μ
  have h12 : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (μ.prod μ) :=
    ((hint.comp_fst μ).sub (hint.comp_snd μ)).norm
  have hF_int : Integrable (Function.uncurry F) (volume.prod (μ.prod μ)) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦ integrable_step_mul z.1 z.2 y, ?_⟩
    refine ((h1.add h2).div_const 2).mono'
      (hF_meas.aestronglyMeasurable.prod_swap.norm.integral_prod_right')
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hpt : ∀ x : ℝ, ‖F x z‖ ≤
        (((if z.1 ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0) ^ 2 +
          ((if z.2 ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0) ^ 2) / 2 := by
      intro x
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|(if z.1 ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0| -
          |(if z.2 ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0|),
        sq_abs ((if z.1 ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0),
        sq_abs ((if z.2 ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0)]
    calc
      ∫ x, ‖F x z‖
          ≤ ∫ x, (((if z.1 ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0) ^ 2 +
              ((if z.2 ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0) ^ 2) / 2 :=
            integral_mono (integrable_step_mul z.1 z.2 y).norm
              (((integrable_sq_step_sub z.1 y).add (integrable_sq_step_sub z.2 y)).div_const 2)
              hpt
      _ = (|z.1 - y| + |z.2 - y|) / 2 := by
            rw [integral_div, integral_add (integrable_sq_step_sub z.1 y)
              (integrable_sq_step_sub z.2 y), integral_sq_step_sub, integral_sq_step_sub]
  have hinner_mu (x : ℝ) :
      (∫ t, ((if t ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0) ∂μ) =
        cdf μ x - if y ≤ x then 1 else 0 := by
    have hi : (fun t : ℝ ↦ if t ≤ x then (1 : ℝ) else 0) =
        (Set.Iic x).indicator (1 : ℝ → ℝ) := by
      ext t; simp [Set.indicator_apply]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic |>.congr
        (ae_of_all _ fun t ↦ (congrFun hi t).symm)) (integrable_const _),
      hi, integral_indicator_one measurableSet_Iic, ← cdf_eq_real, integral_const,
      probReal_univ, one_smul]
  have hcrps_eq : crps μ y = ∫ x, ∫ z, F x z ∂(μ.prod μ) := by
    rw [crps_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [F]
    rw [integral_prod_mul (μ := μ) (ν := μ)
        (fun t ↦ (if t ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0)
        (fun t ↦ (if t ≤ x then (1 : ℝ) else 0) - if y ≤ x then 1 else 0),
      hinner_mu x, sq]
  rw [hcrps_eq, integral_integral_swap hF_int]
  have hswap_inner : (∫ z : ℝ × ℝ, (∫ x : ℝ, F x z) ∂(μ.prod μ)) =
      ∫ z : ℝ × ℝ, (|z.1 - y| + |z.2 - y| - |z.1 - z.2|) / 2 ∂(μ.prod μ) :=
    integral_congr_ae (ae_of_all _ fun z ↦ integral_step_mul z.1 z.2 y)
  have h1p2 : Integrable (fun z : ℝ × ℝ ↦ |z.1 - y| + |z.2 - y|) (μ.prod μ) := h1.add h2
  rw [hswap_inner, integral_div, integral_sub h1p2 h12, integral_add h1 h2,
    integral_fun_fst (fun t : ℝ ↦ |t - y|), integral_fun_snd (fun t : ℝ ↦ |t - y|),
    probReal_univ, one_smul]
  ring

/-- Midpoint cumulative distribution function $\tilde{F}_\mu(x) := \frac{1}{2}(F_\mu(x) +
\mu((-\infty, x)))$ of a real Borel measure $\mu$. -/
noncomputable def midCdf (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (cdf μ x + μ.real (Set.Iio x)) / 2

/-- Definitional expansion of `Statistics.midCdf`. -/
lemma midCdf_def (μ : Measure ℝ) (x : ℝ) :
    midCdf μ x = (cdf μ x + μ.real (Set.Iio x)) / 2 := rfl

/-- Nonnegativity of `Statistics.midCdf`. -/
lemma midCdf_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ midCdf μ x :=
  div_nonneg (add_nonneg (cdf_nonneg μ x) measureReal_nonneg) (by norm_num)

/-- Unit upper bound `Statistics.midCdf μ x ≤ 1` for any probability measure `μ`. -/
lemma midCdf_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : midCdf μ x ≤ 1 := by
  rw [midCdf_def]
  have h1 : cdf μ x ≤ 1 := cdf_le_one μ x
  have h2 : μ.real (Set.Iio x) ≤ 1 := measureReal_le_one
  linarith

/-- For any atomless real probability measure `μ`, `Statistics.midCdf μ` coincides everywhere with
`ProbabilityTheory.cdf μ`. -/
theorem midCdf_eq_cdf_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : ℝ) :
    midCdf μ x = cdf μ x := by
  rw [midCdf_def, measureReal_congr (Iio_ae_eq_Iic (a := x)), ← cdf_eq_real]
  ring

/-- General midpoint-CDF expectation representation of `Statistics.crps` for every integrable
real probability measure $\mu$ (valid with or without atoms):
$\mathrm{CRPS}(\mu, y) = \mathbb{E}_\mu[|X - y|] - \mathbb{E}_\mu[X (2\tilde{F}_\mu(X) - 1)]$.
-/
theorem crps_eq_expectation_sub_midCdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (y : ℝ) :
    crps μ y = (∫ x, |x - y| ∂μ) - ∫ x, x * (2 * midCdf μ x - 1) ∂μ := by
  rw [crps_eq_integral_abs_sub_half_integral_prod hint y]
  congr 1
  let G : ℝ × ℝ → ℝ := fun z ↦
    z.1 * ((if z.2 < z.1 then (1 : ℝ) else 0) - if z.1 < z.2 then 1 else 0)
  have hG_meas : Measurable G :=
    measurable_fst.mul ((measurable_const.ite (measurableSet_lt measurable_snd measurable_fst)
      measurable_const).sub (measurable_const.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_const))
  have hG_int : Integrable G (μ.prod μ) := by
    refine (hint.comp_fst μ).norm.mono' hG_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg z.1) ?_
    by_cases h1 : z.2 < z.1 <;> by_cases h2 : z.1 < z.2
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hsplit : ∀ z : ℝ × ℝ, |z.1 - z.2| = G z + G z.swap := by
    rintro ⟨a, b⟩
    dsimp only [G, Prod.fst_swap, Prod.snd_swap]
    rcases lt_trichotomy a b with h | rfl | h
    · have hnot : ¬ b < a := not_lt.mpr h.le
      rw [ite_eq_right hnot, ite_eq_left h, abs_of_neg (sub_neg.mpr h)]
      ring
    · simp
    · have hnot : ¬ a < b := not_lt.mpr h.le
      rw [ite_eq_left h, ite_eq_right hnot, abs_of_pos (sub_pos.mpr h)]
      ring
  have hswap_int : Integrable (fun z : ℝ × ℝ ↦ G z.swap) (μ.prod μ) := hG_int.swap
  have hhalf : (1 / 2 : ℝ) * ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ) =
      ∫ z : ℝ × ℝ, G z ∂(μ.prod μ) := by
    have hsum : (∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ)) =
        (∫ z : ℝ × ℝ, G z ∂(μ.prod μ)) + ∫ z : ℝ × ℝ, G z.swap ∂(μ.prod μ) := by
      calc
        (∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ))
            = ∫ z : ℝ × ℝ, (G z + G z.swap) ∂(μ.prod μ) :=
              integral_congr_ae (ae_of_all _ hsplit)
        _ = (∫ z : ℝ × ℝ, G z ∂(μ.prod μ)) + ∫ z : ℝ × ℝ, G z.swap ∂(μ.prod μ) :=
              integral_add hG_int hswap_int
    rw [hsum, integral_prod_swap G]
    ring
  rw [hhalf, integral_prod G hG_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [G]
  rw [integral_const_mul]
  congr 1
  have hlt_ind : (fun t : ℝ ↦ if t < x then (1 : ℝ) else 0) =
      (Set.Iio x).indicator (1 : ℝ → ℝ) := by
    ext t; simp [Set.indicator_apply]
  have hgt_ind : (fun t : ℝ ↦ if x < t then (1 : ℝ) else 0) =
      (Set.Ioi x).indicator (1 : ℝ → ℝ) := by
    ext t; simp [Set.indicator_apply]
  have hi1 : Integrable (fun t : ℝ ↦ if t < x then (1 : ℝ) else 0) μ :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iio).congr
      (ae_of_all _ fun t ↦ (congrFun hlt_ind t).symm)
  have hi2 : Integrable (fun t : ℝ ↦ if x < t then (1 : ℝ) else 0) μ :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).congr
      (ae_of_all _ fun t ↦ (congrFun hgt_ind t).symm)
  rw [integral_sub hi1 hi2, hlt_ind, hgt_ind,
    integral_indicator_one measurableSet_Iio, integral_indicator_one measurableSet_Ioi,
    Measure.measureReal_Ioi_eq_one_sub_cdf, midCdf_def]
  ring

/-- Atomless Cram\'er--Gneiting--Raftery expectation identity: under `[NullSingletonClass μ]`,
$\mathrm{CRPS}(\mu, y) = \mathbb{E}_\mu[|X - y|] - \mathbb{E}_\mu[X (2 F_\mu(X) - 1)]$. -/
theorem crps_eq_expectation_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : Integrable id μ) (y : ℝ) :
    crps μ y = (∫ x, |x - y| ∂μ) - ∫ x, x * (2 * cdf μ x - 1) ∂μ := by
  rw [crps_eq_expectation_sub_midCdf hint y]
  simp_rw [midCdf_eq_cdf_of_nullSingletonClass]

/-- Atomless split expectation identity: under `[NullSingletonClass μ]`,
$\mathrm{CRPS}(\mu, y) = \mathbb{E}_\mu[|X - y|] + \mathbb{E}_\mu[X] - 2\mathbb{E}_\mu[X F_\mu(X)]$.
-/
theorem crps_eq_expectation_add_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) (y : ℝ) :
    crps μ y = (∫ x, |x - y| ∂μ) + (∫ x, x ∂μ) - 2 * ∫ x, x * cdf μ x ∂μ := by
  rw [crps_eq_expectation_sub hint y]
  have hint' : Integrable (fun x : ℝ ↦ x) μ := hint
  have hmul : Integrable (fun x : ℝ ↦ x * cdf μ x) μ := by
    refine hint.norm.mono' (measurable_id.mul (monotone_cdf μ).measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg μ x)]
    exact mul_le_of_le_one_right (abs_nonneg x) (cdf_le_one μ x)
  have hrew : (fun x : ℝ ↦ x * (2 * cdf μ x - 1)) = fun x : ℝ ↦ 2 * (x * cdf μ x) - x := by
    ext x; ring
  rw [hrew, integral_sub (hmul.const_mul 2) hint', integral_const_mul]
  ring

private lemma integrable_crps {ρ ν : Measure ℝ} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] (hρ : Integrable id ρ) (hν : Integrable id ν) :
    Integrable (crps ρ) ν := by
  have hrew : crps ρ = fun y ↦ (∫ t, |t - y| ∂ρ) -
      (1 / 2 : ℝ) * ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ρ.prod ρ) := by
    ext y; exact crps_eq_integral_abs_sub_half_integral_prod hρ y
  rw [hrew]
  refine Integrable.sub ?_ (integrable_const _)
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ ∫ t, |t - y| ∂ρ) ν :=
    ((measurable_fst.sub measurable_snd).norm :
      Measurable (fun p : ℝ × ℝ ↦ |p.1 - p.2|)).aestronglyMeasurable.prod_swap.integral_prod_right'
  have hρ_abs : Integrable (fun t : ℝ ↦ |t|) ρ := hρ.norm
  have hν_abs : Integrable (fun y : ℝ ↦ |y|) ν := hν.norm
  refine ((integrable_const (∫ t, |t| ∂ρ)).add hν_abs).mono' hm (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  calc
    ∫ t, |t - y| ∂ρ ≤ ∫ t, (|t| + |y|) ∂ρ :=
      integral_mono (hρ.sub (integrable_const y)).norm (hρ_abs.add (integrable_const _))
        fun t ↦ abs_sub t y
    _ = (∫ t, |t| ∂ρ) + |y| := by
      rw [integral_add hρ_abs (integrable_const _), integral_const, probReal_univ, one_smul]

/-- Excess expected CRPS identity: for any two integrable real probability measures `μ` and `ν`,
$\mathbb{E}_\nu[\mathrm{CRPS}(\mu, Y) - \mathrm{CRPS}(\nu, Y)] =
\int_{\mathbb{R}} (F_\mu(x) - F_\nu(x))^2 \,\mathrm{d}x$. -/
theorem integral_crps_sub_self_eq_integral_sq_cdf_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∫ y, (crps μ y - crps ν y) ∂ν) = ∫ x, (cdf μ x - cdf ν x) ^ 2 := by
  let H : Measure ℝ → ℝ × ℝ → ℝ := fun ρ p ↦
    (cdf ρ p.1 - if p.2 ≤ p.1 then (1 : ℝ) else 0) ^ 2
  have hH_int (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : Integrable id ρ) :
      Integrable (H ρ) (volume.prod ν) := by
    have hm : Measurable (H ρ) :=
      (((monotone_cdf ρ).measurable.comp measurable_fst).sub
        (measurable_const.ite (measurableSet_le measurable_snd measurable_fst)
          measurable_const)).pow_const 2
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y ↦ integrable_sq_cdf_sub_indicator hρ y, ?_⟩
    have hρ_abs : Integrable (fun t : ℝ ↦ |t|) ρ := hρ.norm
    have hν_abs : Integrable (fun y : ℝ ↦ |y|) ν := hν.norm
    have hcrps_bound : ∀ y : ℝ, ∫ x, ‖H ρ (x, y)‖ ≤ (∫ t, |t| ∂ρ) + |y| := by
      intro y
      have hnonneg : ∫ x, ‖H ρ (x, y)‖ = crps ρ y := by
        rw [crps_def]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [H]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [hnonneg, crps_eq_integral_abs_sub_half_integral_prod hρ y]
      have hhalf_nn : 0 ≤ (1 / 2 : ℝ) * ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ρ.prod ρ) :=
        mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)
      have habs_le : ∫ t, |t - y| ∂ρ ≤ (∫ t, |t| ∂ρ) + |y| := by
        calc
          ∫ t, |t - y| ∂ρ ≤ ∫ t, (|t| + |y|) ∂ρ :=
            integral_mono (hρ.sub (integrable_const y)).norm (hρ_abs.add (integrable_const _))
              fun t ↦ abs_sub t y
          _ = (∫ t, |t| ∂ρ) + |y| := by
            rw [integral_add hρ_abs (integrable_const _), integral_const, probReal_univ,
              one_smul]
      linarith
    refine ((integrable_const (∫ t, |t| ∂ρ)).add hν_abs).mono'
      hm.aestronglyMeasurable.prod_swap.norm.integral_prod_right' (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hcrps_bound y
  have hswap : (∫ y, (crps μ y - crps ν y) ∂ν) =
      ∫ x, ∫ y, (H μ (x, y) - H ν (x, y)) ∂ν := by
    have hlhs : (fun y : ℝ ↦ crps μ y - crps ν y) =
        fun y : ℝ ↦ ∫ x, (H μ (x, y) - H ν (x, y)) := by
      ext y
      rw [crps_def, crps_def,
        integral_sub (integrable_sq_cdf_sub_indicator hμ y)
          (integrable_sq_cdf_sub_indicator hν y)]
    rw [hlhs]
    exact integral_integral_swap ((hH_int μ hμ).sub (hH_int ν hν)).swap
  rw [hswap]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hind : Integrable (fun y : ℝ ↦ if y ≤ x then (1 : ℝ) else 0) ν := by
    have h : (fun y : ℝ ↦ if y ≤ x then (1 : ℝ) else 0) =
        (Set.Iic x).indicator (1 : ℝ → ℝ) := by
      ext y; simp [Set.indicator_apply]
    exact ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).congr
      (ae_of_all _ fun y ↦ (congrFun h y).symm)
  have hpoly : ∀ y : ℝ, H μ (x, y) - H ν (x, y) =
      (cdf μ x - cdf ν x) ^ 2 +
        2 * (cdf μ x - cdf ν x) * (cdf ν x - if y ≤ x then (1 : ℝ) else 0) := by
    intro y; dsimp only [H]; ring
  have hint_const : Integrable (fun _ : ℝ ↦ (cdf μ x - cdf ν x) ^ 2) ν := integrable_const _
  have hint_lin : Integrable
      (fun y : ℝ ↦ 2 * (cdf μ x - cdf ν x) * (cdf ν x - if y ≤ x then (1 : ℝ) else 0)) ν :=
    ((integrable_const (cdf ν x)).sub hind).const_mul _
  have hzero_lin : (∫ y : ℝ, cdf ν x - if y ≤ x then (1 : ℝ) else 0 ∂ν) = 0 := by
    have hi : (fun y : ℝ ↦ if y ≤ x then (1 : ℝ) else 0) =
        (Set.Iic x).indicator (1 : ℝ → ℝ) := by
      ext y; simp [Set.indicator_apply]
    rw [integral_sub (integrable_const _) hind, integral_const, probReal_univ, one_smul,
      hi, integral_indicator_one measurableSet_Iic, ← cdf_eq_real, sub_self]
  simp_rw [hpoly]
  rw [integral_add hint_const hint_lin, integral_const, probReal_univ, one_smul,
    integral_const_mul, hzero_lin, mul_zero, add_zero]

/-- Properness of `Statistics.crps`: for any integrable real probability measures `μ` and `ν`,
$\mathbb{E}_\nu[\mathrm{CRPS}(\nu, Y)] \le \mathbb{E}_\nu[\mathrm{CRPS}(\mu, Y)]$. -/
theorem integral_crps_self_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∫ y, crps ν y ∂ν) ≤ ∫ y, crps μ y ∂ν := by
  have hdiff := integral_crps_sub_self_eq_integral_sq_cdf_sub hμ hν
  rw [integral_sub (integrable_crps hμ hν) (integrable_crps hν hν)] at hdiff
  have hnonneg : 0 ≤ (∫ y, crps μ y ∂ν) - ∫ y, crps ν y ∂ν := by
    rw [hdiff]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Strict properness of `Statistics.crps`: for integrable real probability measures `μ` and `ν`,
$\mathbb{E}_\nu[\mathrm{CRPS}(\mu, Y)] = \mathbb{E}_\nu[\mathrm{CRPS}(\nu, Y)]$ if and only if
`μ = ν`. -/
theorem integral_crps_strict_proper {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∫ y, crps μ y ∂ν) = (∫ y, crps ν y ∂ν) ↔ μ = ν := by
  constructor
  · intro heq
    have hdiff := integral_crps_sub_self_eq_integral_sq_cdf_sub hμ hν
    have hzero : ∫ x, (cdf μ x - cdf ν x) ^ 2 = 0 := by
      have heq_sub : (∫ y, (crps μ y - crps ν y) ∂ν) = 0 := by
        rw [integral_sub (integrable_crps hμ hν) (integrable_crps hν hν), heq, sub_self]
      rw [heq_sub] at hdiff
      exact hdiff.symm
    have hint_sq : Integrable (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2) := by
      have hm : Measurable (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2) :=
        ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable).pow_const 2
      have h0 : Integrable (fun x : ℝ ↦
          2 * (cdf μ x - if (0 : ℝ) ≤ x then (1 : ℝ) else 0) ^ 2 +
            2 * (cdf ν x - if (0 : ℝ) ≤ x then (1 : ℝ) else 0) ^ 2) :=
        ((integrable_sq_cdf_sub_indicator hμ 0).const_mul 2).add
          ((integrable_sq_cdf_sub_indicator hν 0).const_mul 2)
      refine h0.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      let s := if (0 : ℝ) ≤ x then (1 : ℝ) else 0
      nlinarith [sq_nonneg ((cdf μ x - s) + (cdf ν x - s))]
    rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq] at hzero
    have hae : ⇑(cdf μ) =ᵐ[volume] ⇑(cdf ν) := by
      filter_upwards [hzero] with x hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hcdf : cdf μ = cdf ν := by
      ext x
      exact congrFun (eq_of_ae_eq_of_rightContinuous hae
        (fun t ↦ (cdf μ).right_continuous t) (fun t ↦ (cdf ν).right_continuous t)) x
    exact Measure.eq_of_cdf μ ν hcdf
  · intro hμν; rw [hμν]

end EnergyAndMidCdf

/-! ### Nonnegative-Support Identities and Affine Equivariance -/

section NonnegSupportAndEquivariance

/-- For any integrable probability measure `μ` supported on `[0, ∞)` (`μ (Iio 0) = 0`) and
`0 ≤ y`, $\mathbb{E}_\mu[|X - y|] = \mathbb{E}_\mu[X] - y + 2 \int_0^y F_\mu(x)\,\mathrm{d}x$.
-/
theorem integral_abs_sub_eq_of_measure_Iio_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (h0 : μ (Set.Iio 0) = 0) {y : ℝ} (hy : 0 ≤ y) :
    (∫ x, |x - y| ∂μ) = (∫ x, x ∂μ) - y + 2 * ∫ x in (0 : ℝ)..y, cdf μ x := by
  have hpt : (fun x : ℝ ↦ |x - y|) = fun x : ℝ ↦ (x - y) + 2 * max (y - x) 0 := by
    ext x
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), max_eq_left (sub_nonneg.mpr hxy)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_right (sub_nonpos.mpr hyx)]
      ring
  have hint' : Integrable (fun x : ℝ ↦ x) μ := hint
  have hsub : Integrable (fun x : ℝ ↦ x - y) μ := hint'.sub (integrable_const y)
  have hmax : Integrable (fun x : ℝ ↦ max (y - x) 0) μ :=
    ((integrable_const y).sub hint').sup (integrable_const 0)
  rw [hpt, integral_add hsub (hmax.const_mul 2),
    integral_sub hint' (integrable_const y), integral_const, probReal_univ, one_smul,
    integral_const_mul, ← integral_cdf_Iic hint y]
  have hIic0 : ∫ x in Set.Iic (0 : ℝ), cdf μ x = 0 := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ h0 hx
  have hsplit : ∫ x in Set.Iic y, cdf μ x =
      (∫ x in Set.Iic (0 : ℝ), cdf μ x) + ∫ x in Set.Ioc 0 y, cdf μ x := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        ((integrableOn_cdf_Iic hint y).mono_set (Set.Iic_subset_Iic.mpr hy))
        ((integrableOn_cdf_Iic hint y).mono_set Set.Ioc_subset_Iic_self),
      Set.Iic_union_Ioc_eq_Iic hy]
  rw [hsplit, hIic0, zero_add, ← intervalIntegral.integral_of_le hy]

/-- For any integrable probability measure `μ` supported on `[0, ∞)` (`μ (Iio 0) = 0`) and
`y ≤ 0`, $\mathrm{CRPS}(\mu, y) = \mathrm{CRPS}(\mu, 0) - y$. -/
theorem crps_of_measure_Iio_eq_zero_of_nonpos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (h0 : μ (Set.Iio 0) = 0) {y : ℝ} (hy : y ≤ 0) :
    crps μ y = crps μ 0 - y := by
  rw [crps_eq_integral_abs_sub_half_integral_prod hint y,
    crps_eq_integral_abs_sub_half_integral_prod hint 0]
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]; convert h0 using 2; ext x; simp
  have hdiff : ∫ x, |x - y| ∂μ = (∫ x, |x - 0| ∂μ) - y := by
    have hpt : (fun x : ℝ ↦ |x - y|) =ᵐ[μ] fun x : ℝ ↦ |x - 0| - y := by
      filter_upwards [hae] with x hx
      rw [sub_zero, abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    have h0_int : Integrable (fun x : ℝ ↦ |x - 0|) μ := (hint.sub (integrable_const 0)).norm
    rw [integral_congr_ae hpt, integral_sub h0_int (integrable_const y), integral_const,
      probReal_univ, one_smul]
  rw [hdiff]
  ring

/-- Translation invariance of `Statistics.crps`. -/
theorem crps_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (y c : ℝ) :
    crps (μ.map (· + c)) (y + c) = crps μ y := by
  have hcdf (x : ℝ) : cdf (μ.map (· + c)) x = cdf μ (x - c) := by
    have hpre : (· + c) ⁻¹' Set.Iic x = Set.Iic (x - c) := by
      ext t; simp [le_sub_iff_add_le]
    rw [Measure.cdf_map _ _ (by fun_prop), hpre, ← cdf_eq_real]
  rw [crps_def, crps_def]
  have hfun : (fun x : ℝ ↦ (cdf (μ.map (· + c)) x - if y + c ≤ x then (1 : ℝ) else 0) ^ 2) =
      fun x : ℝ ↦ (cdf μ (x - c) - if y ≤ x - c then (1 : ℝ) else 0) ^ 2 := by
    ext x
    rw [hcdf x]
    simp only [le_sub_iff_add_le]
  rw [hfun, integral_sub_right_eq_self (fun t : ℝ ↦ (cdf μ t - if y ≤ t then (1 : ℝ) else 0) ^ 2) c]

/-- Reflection invariance of `Statistics.crps`. -/
theorem crps_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    crps (μ.map fun x : ℝ ↦ -x) (-y) = crps μ y := by
  have hcdf (x : ℝ) : cdf (μ.map fun t : ℝ ↦ -t) x = 1 - μ.real (Set.Iio (-x)) := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iic x = (Set.Iio (-x))ᶜ := by
      ext t; simp
    rw [Measure.cdf_map _ _ measurable_neg.aemeasurable, hpre,
      probReal_compl_eq_one_sub measurableSet_Iio]
  have hcount : {t : ℝ | μ.real (Set.Iio t) ≠ cdf μ t}.Countable := by
    have h := (cdf μ).countable_leftLim_ne
    refine h.mono fun t ht ↦ ?_
    rwa [Set.mem_ofPred_eq, Measure.leftLim_cdf]
  have hnull_cdf : ∀ᵐ x ∂(volume : Measure ℝ), μ.real (Set.Iio (-x)) = cdf μ (-x) := by
    have hpre_count : ((fun x : ℝ ↦ -x) ⁻¹' {t : ℝ | μ.real (Set.Iio t) ≠ cdf μ t}).Countable :=
      hcount.preimage neg_injective
    rw [ae_iff]
    exact hpre_count.measure_zero (volume : Measure ℝ)
  have hnull_pt : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ -y := by
    rw [ae_iff]
    have hsing : volume {x : ℝ | ¬ x ≠ -y} = volume ({-y} : Set ℝ) := by
      congr 1; ext x; simp
    rw [hsing]
    exact measure_singleton (-y)
  rw [crps_def, crps_def,
    ← integral_neg_eq_self (fun t : ℝ ↦ (cdf μ t - if y ≤ t then (1 : ℝ) else 0) ^ 2)]
  refine integral_congr_ae ?_
  filter_upwards [hnull_cdf, hnull_pt] with x hx_cdf hx_pt
  rw [hcdf x, hx_cdf]
  by_cases hyx : -y ≤ x
  · have hnot : ¬ y ≤ -x := fun h ↦ hx_pt (by linarith)
    rw [ite_eq_left hyx, ite_eq_right hnot]
    ring
  · have hle : y ≤ -x := by linarith
    rw [ite_eq_right hyx, ite_eq_left hle]
    ring

/-- Scale equivariance of `Statistics.crps` for every real scale factor `c : ℝ`. -/
theorem crps_mul_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (c y : ℝ) :
    crps (μ.map (c * ·)) (c * y) = |c| * crps μ y := by
  have hpos (a : ℝ) (ha : 0 < a) (z : ℝ) :
      crps (μ.map (a * ·)) (a * z) = a * crps μ z := by
    have hcdf (x : ℝ) : cdf (μ.map (a * ·)) x = cdf μ (x / a) := by
      have hpre : (a * ·) ⁻¹' Set.Iic x = Set.Iic (x / a) := by
        ext t; simp [le_div_iff₀' ha]
      rw [Measure.cdf_map _ _ (by fun_prop), hpre, ← cdf_eq_real]
    rw [crps_def, crps_def]
    have hfun : (fun x : ℝ ↦ (cdf (μ.map (a * ·)) x - if a * z ≤ x then (1 : ℝ) else 0) ^ 2) =
        fun x : ℝ ↦ (cdf μ (x / a) - if z ≤ x / a then (1 : ℝ) else 0) ^ 2 := by
      ext x
      rw [hcdf x]
      simp only [le_div_iff₀' ha]
    rw [hfun,
      Measure.integral_comp_div
        (fun t : ℝ ↦ (cdf μ t - if z ≤ t then (1 : ℝ) else 0) ^ 2) a,
      smul_eq_mul, abs_of_pos ha]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hmap : μ.map (c * ·) = (μ.map ((-c) * ·)).map (fun x : ℝ ↦ -x) := by
      rw [Measure.map_map measurable_neg (measurable_const_mul (-c))]
      congr 1; ext x; simp only [Function.comp_apply]; ring
    have hcy : c * y = -((-c) * y) := by ring
    rw [hmap, hcy, crps_neg, hpos (-c) (neg_pos.mpr hc) y, abs_of_neg hc]
  · have hmap : μ.map ((0 : ℝ) * ·) = Measure.dirac 0 := by
      have hconst : ((0 : ℝ) * ·) = fun _ : ℝ ↦ (0 : ℝ) := by ext x; ring
      rw [hconst, Measure.map_const, measure_univ, one_smul]
    rw [hmap, zero_mul, crps_dirac, sub_self, abs_zero, zero_mul]
  · rw [hpos c hc y, abs_of_pos hc]

end NonnegSupportAndEquivariance

/-! ### Exponential Distribution Formula and Atomless Sharpness Witness -/

section ExponentialAndWitnesses

/-- Closed-form Continuous Ranked Probability Score of a positive-rate exponential distribution
$\mathrm{Exp}(r)$ ($r > 0$) at $y \ge 0$:
$\mathrm{CRPS}(\mathrm{Exp}(r), y) = y + \frac{2 e^{-r y} - 3/2}{r}$. -/
theorem crps_expMeasure {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) :
    crps (ProbabilityTheory.expMeasure r) y =
      y + (2 * Real.exp (-(r * y)) - 3 / 2) / r := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have _ : NullSingletonClass (ProbabilityTheory.expMeasure r) :=
    TauCeti.Probability.nullSingletonClass_expMeasure r
  have hint : Integrable id (ProbabilityTheory.expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 1).congr
      (ae_of_all _ fun x ↦ pow_one x)
  have hint' : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure r) := hint
  have h0 : ProbabilityTheory.expMeasure r (Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx hlt ↦ hx.not_gt hlt)
  have hcdf_int : (∫ x in (0 : ℝ)..y, cdf (ProbabilityTheory.expMeasure r) x) =
      y + (Real.exp (-(r * y)) - 1) / r := by
    have hcongr : ∫ x in (0 : ℝ)..y, cdf (ProbabilityTheory.expMeasure r) x =
        ∫ x in (0 : ℝ)..y, (1 - Real.exp (-(r * x))) := by
      rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        ProbabilityTheory.cdf_expMeasure_eq hr x ▸ ite_eq_left hx.1.le
    have hderiv : ∀ x ∈ Set.uIcc 0 y,
        HasDerivAt (fun s ↦ s + Real.exp (-(r * s)) / r) (1 - Real.exp (-(r * x))) x := by
      intro x _
      have hd := (hasDerivAt_id x).add
        (((hasDerivAt_id x).const_mul (-r)).exp.div_const r)
      convert hd using 1
      · ext s; simp [neg_mul]
      · simp only [id_eq, neg_mul]
        field_simp [hr.ne']
        ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 y)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    field_simp [hr.ne']
    ring
  have hxexp_int : (∫ x, x * Real.exp (-(r * x)) ∂ProbabilityTheory.expMeasure r) =
      1 / (4 * r) := by
    have hr2 : 0 < 2 * r := by positivity
    have h_ae : (fun x : ℝ ↦ (r * Real.exp (-(r * x))) • (x * Real.exp (-(r * x)))) =
        fun x : ℝ ↦ (1 / 2 : ℝ) * (((2 * r) * Real.exp (-((2 * r) * x))) • x) := by
      ext x
      rw [smul_eq_mul, smul_eq_mul]
      have hexp : Real.exp (-(r * x)) * Real.exp (-(r * x)) = Real.exp (-((2 * r) * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        r * Real.exp (-(r * x)) * (x * Real.exp (-(r * x)))
            = r * x * (Real.exp (-(r * x)) * Real.exp (-(r * x))) := by ring
        _ = r * x * Real.exp (-((2 * r) * x)) := by rw [hexp]
        _ = (1 / 2 : ℝ) * (2 * r * Real.exp (-((2 * r) * x)) * x) := by ring
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr, h_ae, integral_const_mul,
      ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr2,
      TauCeti.Probability.integral_id_expMeasure hr2]
    ring
  have hxcdf_int : (∫ x, x * cdf (ProbabilityTheory.expMeasure r) x
      ∂ProbabilityTheory.expMeasure r) = 3 / (4 * r) := by
    have hae : (fun x : ℝ ↦ x * cdf (ProbabilityTheory.expMeasure r) x) =ᵐ[
        ProbabilityTheory.expMeasure r] fun x : ℝ ↦ x - x * Real.exp (-(r * x)) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
      rw [ProbabilityTheory.cdf_expMeasure_eq hr x, ite_eq_left hx.le]
      ring
    have hint_exp : Integrable (fun x : ℝ ↦ x * Real.exp (-(r * x)))
        (ProbabilityTheory.expMeasure r) := by
      refine hint.norm.mono' (by fun_prop) ?_
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg x)
        (Real.exp_le_one_iff.mpr (by nlinarith))
    rw [integral_congr_ae hae, integral_sub hint' hint_exp,
      TauCeti.Probability.integral_id_expMeasure hr, hxexp_int]
    field_simp [hr.ne']
    ring
  rw [crps_eq_expectation_add_sub hint y,
    integral_abs_sub_eq_of_measure_Iio_eq_zero hint h0 hy,
    TauCeti.Probability.integral_id_expMeasure hr, hcdf_int, hxcdf_int]
  field_simp [hr.ne']
  ring

/-- Unit-rate exponential CRPS evaluated at zero:
$\mathrm{CRPS}(\mathrm{Exp}(1), 0) = \frac{1}{2}$. -/
theorem crps_expMeasure_one_zero :
    crps (ProbabilityTheory.expMeasure 1) 0 = 1 / 2 := by
  rw [crps_expMeasure zero_lt_one le_rfl]
  norm_num

/-- Sharpness witness showing `[NullSingletonClass μ]` cannot be omitted from
`Statistics.crps_eq_expectation_sub`: for `μ = Measure.dirac 1` and `y = 0`, `crps μ y = 1`
whereas `(∫ x, |x - y| ∂μ) - ∫ x, x * (2 * cdf μ x - 1) ∂μ = 0`. -/
theorem exists_crps_ne_expectation_sub_dirac :
    ∃ (μ : Measure ℝ) (y : ℝ),
      IsProbabilityMeasure μ ∧ Integrable id μ ∧
        crps μ y = 1 ∧
        (∫ x, |x - y| ∂μ) - ∫ x, x * (2 * cdf μ x - 1) ∂μ = 0 ∧
        crps μ y ≠ (∫ x, |x - y| ∂μ) - ∫ x, x * (2 * cdf μ x - 1) ∂μ := by
  refine ⟨Measure.dirac 1, 0, inferInstance, integrable_dirac (by simp), ?_, ?_, ?_⟩
  · rw [crps_dirac, sub_zero, abs_one]
  · simp [TauCeti.Probability.cdf_dirac]; norm_num
  · rw [crps_dirac]
    simp [TauCeti.Probability.cdf_dirac]; norm_num

end ExponentialAndWitnesses

end Statistics
