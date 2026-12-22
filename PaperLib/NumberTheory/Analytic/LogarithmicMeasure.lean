module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Logarithmic Measure and Gallagher's Finite-Logarithmic-Measure Refinement

This module develops the logarithmic measure $dt / t$ on $[2, \infty)$ together with Gallagher's
1980 finite-logarithmic-measure refinement for oscillatory zero sums arising from explicit formulas
in analytic number theory.

## Main declarations

- **Logarithmic measure (`MeasureTheory.logMeasure`, `MeasureTheory.HasFiniteLogMeasure`)**:
  the Borel measure $(dt / t)\mathbf{1}_{[2, \infty)}$ on $\mathbb{R}$, proved equal to the
  pushforward of Lebesgue measure on $[\log 2, \infty)$ under $\exp$
  (`MeasureTheory.logMeasure_eq_map_exp`), with atomlessness (`NullSingletonClass`), interval
  evaluations (`logMeasure_Icc`, `logMeasure_Ioc`, `logMeasure_Ico`, `logMeasure_Ioo`,
  `logMeasure_exp_Ico`), closure properties (`hasFiniteLogMeasure_empty`, `hasFiniteLogMeasure_Icc`,
  `HasFiniteLogMeasure.mono`, `HasFiniteLogMeasure.union`,
  `HasFiniteLogMeasure.iUnion_of_summable`), Markov inequalities on $[e^a, e^{a+1})$
  (`logMeasure_markov_exp_Ico`, `logMeasure_markov_sq_exp_Ico`), and non-vacuity witnesses
  (`hasFiniteLogMeasure_Icc_two_four`, `not_hasFiniteLogMeasure_Ici_two`).
- **Oscillatory integrals and Gallagher's $L^2$ kernel bound**: elementary bound
  `AnalyticNumberTheory.norm_integral_exp_I_mul_le_min` ($\le \min(1, 2/|\gamma|)$ for
  $\gamma \ne 0$) and unit-interval $L^2$ bound
  `AnalyticNumberTheory.integral_norm_sq_oscillatorySum_le` for high-frequency sums
  ($|\gamma_i| > k^2$, $k \ge 3$).
- **Gallagher's refinement (`AnalyticNumberTheory.exists_hasFiniteLogMeasure_norm_le_log_log_sq`)**:
  pure-proof under standard Lean axioms that an explicit-formula approximation with critical-line
  zeros, logarithmic
  unit-interval density, and block-constant truncation yields
  $\|\psi(x)\| \le C_1 \sqrt{x}\,(\log\log x)^2$ outside a measurable set of finite logarithmic
  measure, together with a block-indexed corollary
  (`AnalyticNumberTheory.exists_hasFiniteLogMeasure_norm_le_log_log_sq_of_block`) and a sharpness
  counterexample (`AnalyticNumberTheory.not_exists_hasFiniteLogMeasure_without_block_const`).

## References

* Arshay Sheth, *Euler Products at the Centre and Applications to Chebyshev's Bias*,
  arXiv:2405.01512 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

/-! ### Logarithmic Measure on `[2, ∞)` -/

/-- The logarithmic measure $dt / t$ supported on $[2, \infty)$. -/
noncomputable def logMeasure : Measure ℝ :=
  (volume.restrict (Set.Ici (2 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal t⁻¹)

/-- Definitional equality for `MeasureTheory.logMeasure`. -/
theorem logMeasure_def :
    logMeasure =
      (volume.restrict (Set.Ici (2 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal t⁻¹) :=
  rfl

/-- A subset of $\mathbb{R}$ has finite logarithmic measure if its `logMeasure` is finite. -/
def HasFiniteLogMeasure (S : Set ℝ) : Prop :=
  logMeasure S < ⊤

/-- Definitional equality for `MeasureTheory.HasFiniteLogMeasure`. -/
theorem hasFiniteLogMeasure_def (S : Set ℝ) :
    HasFiniteLogMeasure S ↔ logMeasure S < ⊤ :=
  Iff.rfl

/-- Characterization of `MeasureTheory.HasFiniteLogMeasure`. -/
@[simp, grind =]
theorem hasFiniteLogMeasure_iff {S : Set ℝ} :
    HasFiniteLogMeasure S ↔ logMeasure S < ⊤ :=
  Iff.rfl

private lemma measurableEmbedding_exp : MeasurableEmbedding Real.exp := by
  refine ⟨Real.exp_injective, Real.continuous_exp.measurable, fun s hs ↦ ?_⟩
  have h : Real.exp '' s = Set.Ioi 0 ∩ Real.log ⁻¹' s := by
    ext t; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage]
    exact ⟨fun ⟨u, hu, htu⟩ ↦ htu ▸ ⟨Real.exp_pos u, by rwa [Real.log_exp]⟩,
      fun ⟨ht, hlog⟩ ↦ ⟨Real.log t, hlog, Real.exp_log ht⟩⟩
  rw [h]; exact measurableSet_Ioi.inter (Real.measurable_log hs)

private lemma two_le_exp_iff {u : ℝ} : (2 : ℝ) ≤ Real.exp u ↔ Real.log 2 ≤ u :=
  ⟨fun h ↦ by simpa [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 2) h,
   fun h ↦ by rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_le_exp.mpr h⟩

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [← two_le_exp_iff]; linarith [Real.add_one_le_exp (1 : ℝ)]

/-- The logarithmic measure on $[2, \infty)$ equals the pushforward of Lebesgue measure on
$[\log 2, \infty)$ under `Real.exp`. -/
theorem logMeasure_eq_map_exp :
    logMeasure = Measure.map Real.exp (volume.restrict (Set.Ici (Real.log 2))) := by
  ext s hs
  rw [Measure.map_apply Real.continuous_exp.measurable hs,
    Measure.restrict_apply (Real.continuous_exp.measurable hs),
    logMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs]
  have himg : Real.exp '' (Real.exp ⁻¹' s ∩ Set.Ici (Real.log 2)) = s ∩ Set.Ici (2 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun ⟨u, ⟨hu1, hu2⟩, htu⟩ ↦ htu ▸ ⟨hu1, two_le_exp_iff.mpr hu2⟩, fun ⟨ht1, ht2⟩ ↦ by
      have ht_pos : (0 : ℝ) < t := by linarith
      exact ⟨Real.log t, ⟨by rwa [Real.exp_log ht_pos], Real.log_le_log (by norm_num) ht2⟩,
        Real.exp_log ht_pos⟩⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul
    ((Real.continuous_exp.measurable hs).inter measurableSet_Ici)
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  have hconst : ∀ u : ℝ,
      ENNReal.ofReal |Real.exp u| * ENNReal.ofReal (Real.exp u)⁻¹ = 1 := fun u ↦ by
    rw [abs_of_pos (Real.exp_pos u), ← ENNReal.ofReal_mul (Real.exp_pos u).le,
      mul_inv_cancel₀ (Real.exp_pos u).ne', ENNReal.ofReal_one]
  simp_rw [hconst]; simp

/-- Evaluation of `MeasureTheory.logMeasure` via pullback under `Real.exp`. -/
theorem logMeasure_apply (s : Set ℝ) :
    logMeasure s = volume (Real.exp ⁻¹' s ∩ Set.Ici (Real.log 2)) := by
  rw [logMeasure_eq_map_exp, measurableEmbedding_exp.map_apply,
    Measure.restrict_apply' measurableSet_Ici]

/-- Evaluation of `MeasureTheory.logMeasure` on the exponential image of a subset of
$[\log 2, \infty)$. -/
theorem logMeasure_image_exp {E : Set ℝ} (hE : E ⊆ Set.Ici (Real.log 2)) :
    logMeasure (Real.exp '' E) = volume E := by
  rw [logMeasure_apply, Real.exp_injective.preimage_image, Set.inter_eq_left.mpr hE]

/-- `MeasureTheory.logMeasure` has no atoms (singletons have measure zero). -/
instance instNullSingletonClassLogMeasure : NullSingletonClass logMeasure where
  measure_singleton x := by
    rw [logMeasure_apply]
    refine measure_mono_null (t := {Real.log x}) ?_ Real.volume_singleton
    rintro u ⟨hux, _⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hux ⊢; rw [← hux, Real.log_exp]

/-- Any subset of $(-\infty, 2)$ has zero logarithmic measure. -/
theorem logMeasure_lt_two {S : Set ℝ} (hS : S ⊆ Set.Iio (2 : ℝ)) :
    logMeasure S = 0 := by
  rw [logMeasure_apply]
  have hempty : Real.exp ⁻¹' S ∩ Set.Ici (Real.log 2) = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false,
      not_and]
    exact fun hu1 hu2 ↦ by linarith [show Real.exp u < 2 from hS hu1, two_le_exp_iff.mpr hu2]
  rw [hempty, measure_empty]

/-- The open ray $(-\infty, 2)$ has zero logarithmic measure. -/
@[simp]
theorem logMeasure_Iio_two : logMeasure (Set.Iio (2 : ℝ)) = 0 :=
  logMeasure_lt_two Set.Subset.rfl

/-- The logarithmic measure of a closed interval $[a, b] \subseteq [2, \infty)$ is
$\log(b / a)$. -/
theorem logMeasure_Icc {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    logMeasure (Set.Icc a b) = ENNReal.ofReal (Real.log (b / a)) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hlog2 : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) ha
  have hset : Real.exp ⁻¹' Set.Icc a b ∩ Set.Ici (Real.log 2) =
      Set.Icc (Real.log a) (Real.log b) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦
        ⟨by simpa [Real.log_exp] using Real.log_le_log ha_pos h1,
         by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos u) h2⟩,
      fun ⟨h1, h2⟩ ↦
        ⟨⟨by rw [← Real.exp_log ha_pos]; exact Real.exp_le_exp.mpr h1,
          by rw [← Real.exp_log hb_pos]; exact Real.exp_le_exp.mpr h2⟩, hlog2.trans h1⟩⟩
  rw [logMeasure_apply, hset, Real.volume_Icc, Real.log_div hb_pos.ne' ha_pos.ne']

/-- The logarithmic measure of $(a, b] \subseteq [2, \infty)$ is $\log(b / a)$. -/
theorem logMeasure_Ioc {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    logMeasure (Set.Ioc a b) = ENNReal.ofReal (Real.log (b / a)) := by
  rw [measure_congr (Ioc_ae_eq_Icc (μ := logMeasure)), logMeasure_Icc ha hab]

/-- The logarithmic measure of $[a, b) \subseteq [2, \infty)$ is $\log(b / a)$. -/
theorem logMeasure_Ico {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    logMeasure (Set.Ico a b) = ENNReal.ofReal (Real.log (b / a)) := by
  rw [measure_congr (Ico_ae_eq_Icc (μ := logMeasure)), logMeasure_Icc ha hab]

/-- The logarithmic measure of $(a, b) \subseteq [2, \infty)$ is $\log(b / a)$. -/
theorem logMeasure_Ioo {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    logMeasure (Set.Ioo a b) = ENNReal.ofReal (Real.log (b / a)) := by
  rw [measure_congr (Ioo_ae_eq_Icc (μ := logMeasure)), logMeasure_Icc ha hab]

/-- Every unit logarithmic block $[e^a, e^{a + 1})$ with $a \ge 1$ has logarithmic measure $1$. -/
theorem logMeasure_exp_Ico {a : ℝ} (ha : 1 ≤ a) :
    logMeasure (Set.Ico (Real.exp a) (Real.exp (a + 1))) = 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp a := two_le_exp_iff.mpr (log_two_le_one.trans ha)
  have hle : Real.exp a ≤ Real.exp (a + 1) := Real.exp_le_exp.mpr (by linarith)
  rw [logMeasure_Ico h2 hle, ← Real.exp_sub, show a + 1 - a = 1 by ring, Real.log_exp,
    ENNReal.ofReal_one]

/-- The empty set has finite logarithmic measure. -/
theorem hasFiniteLogMeasure_empty : HasFiniteLogMeasure ∅ := by simp [hasFiniteLogMeasure_iff]

/-- Every compact interval $[a, b] \subseteq \mathbb{R}$ has finite logarithmic measure. -/
theorem hasFiniteLogMeasure_Icc (a b : ℝ) : HasFiniteLogMeasure (Set.Icc a b) := by
  rw [hasFiniteLogMeasure_iff]
  have hsub : Set.Icc a b ⊆ Set.Iio (2 : ℝ) ∪ Set.Icc (2 : ℝ) (max b 2) := fun x hx ↦
    (lt_or_ge x 2).imp id fun hge ↦ ⟨hge, hx.2.trans (le_max_left b 2)⟩
  calc logMeasure (Set.Icc a b)
      ≤ logMeasure (Set.Iio (2 : ℝ)) + logMeasure (Set.Icc (2 : ℝ) (max b 2)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (Real.log (max b 2 / 2)) := by
        rw [logMeasure_Iio_two, zero_add, logMeasure_Icc le_rfl (le_max_right b 2)]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Monotonicity of `MeasureTheory.HasFiniteLogMeasure` under set inclusion. -/
theorem HasFiniteLogMeasure.mono {S T : Set ℝ} (hS : HasFiniteLogMeasure S) (hTS : T ⊆ S) :
    HasFiniteLogMeasure T :=
  lt_of_le_of_lt (measure_mono hTS) hS

/-- Finite unions preserve `MeasureTheory.HasFiniteLogMeasure`. -/
theorem HasFiniteLogMeasure.union {S T : Set ℝ}
    (hS : HasFiniteLogMeasure S) (hT : HasFiniteLogMeasure T) :
    HasFiniteLogMeasure (S ∪ T) :=
  lt_of_le_of_lt (measure_union_le S T) (ENNReal.add_lt_top.mpr ⟨hS, hT⟩)

/-- A countable union of sets whose logarithmic measures have finite sum has finite logarithmic
measure. -/
theorem HasFiniteLogMeasure.iUnion_of_tsum_lt_top {ι : Type*} [Countable ι]
    {S : ι → Set ℝ} (h : (∑' i, logMeasure (S i)) < ⊤) :
    HasFiniteLogMeasure (⋃ i, S i) :=
  lt_of_le_of_lt (measure_iUnion_le S) h

/-- A countable union of sets whose logarithmic measures are dominated by a summable real sequence
has finite logarithmic measure. -/
theorem HasFiniteLogMeasure.iUnion_of_summable {ι : Type*} [Countable ι]
    {S : ι → Set ℝ} {b : ι → ℝ} (hb : Summable b)
    (hS : ∀ i, logMeasure (S i) ≤ ENNReal.ofReal (b i)) :
    HasFiniteLogMeasure (⋃ i, S i) := by
  refine HasFiniteLogMeasure.iUnion_of_tsum_lt_top (lt_of_le_of_lt (tsum_le_tsum hS) ?_)
  have hnn : Summable (fun i ↦ max (b i) 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun i ↦ max_le (le_abs_self _) (abs_nonneg _)) hb.abs
  have hsum : (∑' i, ENNReal.ofReal (b i)) = ENNReal.ofReal (∑' i, max (b i) 0) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ le_max_right _ _) hnn]; congr 1 with i
    rcases le_total 0 (b i) with h0 | h0
    · rw [max_eq_left h0]
    · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
  rw [hsum]; exact ENNReal.ofReal_lt_top

/-- Markov inequality for `MeasureTheory.logMeasure` on a unit logarithmic block
$[e^a, e^{a + 1})$ ($a \ge 1$). -/
theorem logMeasure_markov_exp_Ico {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    {g : ℝ → ℝ} (hg_nonneg : ∀ u ∈ Set.Ico a (a + 1), 0 ≤ g (Real.exp u))
    (hg_meas : AEMeasurable (fun u ↦ g (Real.exp u)) (volume.restrict (Set.Ico a (a + 1))))
    (hg_int : IntervalIntegrable (fun u ↦ g (Real.exp u)) volume a (a + 1)) :
    logMeasure {x ∈ Set.Ico (Real.exp a) (Real.exp (a + 1)) | c ≤ g x} ≤
      ENNReal.ofReal ((∫ u in a..(a + 1), g (Real.exp u)) / c) := by
  have hsub : {u ∈ Set.Ico a (a + 1) | c ≤ g (Real.exp u)} ⊆ Set.Ici (Real.log 2) :=
    fun _ hu ↦ (log_two_le_one.trans ha).trans hu.1.1
  have himg : Real.exp '' {u ∈ Set.Ico a (a + 1) | c ≤ g (Real.exp u)} =
      {x ∈ Set.Ico (Real.exp a) (Real.exp (a + 1)) | c ≤ g x} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico]
    refine ⟨fun ⟨u, ⟨⟨hu1, hu2⟩, hgu⟩, hux⟩ ↦
      hux ▸ ⟨⟨Real.exp_le_exp.mpr hu1, Real.exp_lt_exp.mpr hu2⟩, hgu⟩, fun ⟨⟨hx1, hx2⟩, hgx⟩ ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos a) hx1
    exact ⟨Real.log x, ⟨⟨by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos a) hx1,
      by simpa [Real.log_exp] using Real.log_lt_log hx_pos hx2⟩, by rwa [Real.exp_log hx_pos]⟩,
      Real.exp_log hx_pos⟩
  rw [← himg, logMeasure_image_exp hsub]
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Set.Ico a (a + 1)))
    (f := fun u ↦ ENNReal.ofReal (g (Real.exp u)))
    (ENNReal.measurable_ofReal.comp_aemeasurable hg_meas) (ENNReal.ofReal c)
  have hset_eq :
      volume.restrict (Set.Ico a (a + 1)) {u | ENNReal.ofReal c ≤ ENNReal.ofReal (g (Real.exp u))} =
        volume {u ∈ Set.Ico a (a + 1) | c ≤ g (Real.exp u)} := by
    rw [Measure.restrict_apply' measurableSet_Ico]; congr 1; ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
    exact ⟨fun ⟨h, hu⟩ ↦ ⟨hu, (ENNReal.ofReal_le_ofReal_iff (hg_nonneg u hu)).mp h⟩,
      fun ⟨hu, h⟩ ↦ ⟨ENNReal.ofReal_le_ofReal h, hu⟩⟩
  have hlint : ∫⁻ u in Set.Ico a (a + 1), ENNReal.ofReal (g (Real.exp u)) =
      ENNReal.ofReal (∫ u in a..(a + 1), g (Real.exp u)) := by
    have ha_le : a ≤ a + 1 := by linarith
    rw [intervalIntegral.integral_of_le ha_le, ← integral_Ico_eq_integral_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le).mp hg_int).congr_set_ae Ico_ae_eq_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ico hg_nonneg)).symm
  rw [hset_eq, hlint] at hmarkov
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hc).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmarkov

/-- $L^2$ Markov inequality for `MeasureTheory.logMeasure` on a unit logarithmic block
$[e^a, e^{a + 1})$ ($a \ge 1$). -/
theorem logMeasure_markov_sq_exp_Ico {E : Type*} [NormedAddCommGroup E]
    {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c) {f : ℝ → E}
    (hf_meas : AEMeasurable (fun u ↦ ‖f (Real.exp u)‖ ^ 2)
      (volume.restrict (Set.Ico a (a + 1))))
    (hf_int : IntervalIntegrable (fun u ↦ ‖f (Real.exp u)‖ ^ 2) volume a (a + 1)) :
    logMeasure {x ∈ Set.Ico (Real.exp a) (Real.exp (a + 1)) | c ≤ ‖f x‖} ≤
      ENNReal.ofReal ((∫ u in a..(a + 1), ‖f (Real.exp u)‖ ^ 2) / c ^ 2) := by
  have hset : {x ∈ Set.Ico (Real.exp a) (Real.exp (a + 1)) | c ≤ ‖f x‖} =
      {x ∈ Set.Ico (Real.exp a) (Real.exp (a + 1)) | c ^ 2 ≤ ‖f x‖ ^ 2} := by
    ext x; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, pow_le_pow_left₀ hc.le h 2⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, by nlinarith [norm_nonneg (f x)]⟩⟩
  rw [hset]
  exact logMeasure_markov_exp_Ico ha (pow_pos hc 2) (fun _ _ ↦ sq_nonneg _) hf_meas hf_int

/-- Non-vacuity witness: the interval $[2, 4]$ has finite logarithmic measure $\log 2$. -/
theorem hasFiniteLogMeasure_Icc_two_four : HasFiniteLogMeasure (Set.Icc (2 : ℝ) 4) :=
  hasFiniteLogMeasure_Icc 2 4

/-- Every upper ray $[a, \infty)$ has infinite logarithmic measure. -/
theorem not_hasFiniteLogMeasure_Ici (a : ℝ) : ¬ HasFiniteLogMeasure (Set.Ici a) := by
  rw [hasFiniteLogMeasure_iff, logMeasure_apply]
  have hsub : Set.Ici (Real.log (max a 2)) ⊆ Real.exp ⁻¹' Set.Ici a ∩ Set.Ici (Real.log 2) := by
    intro u hu; rw [Set.mem_Ici] at hu
    have hge : max a 2 ≤ Real.exp u := by
      rw [← Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_right a 2))]
      exact Real.exp_le_exp.mpr hu
    exact ⟨le_trans (le_max_left a 2) hge,
      (Real.log_le_log (by norm_num) (le_max_right a 2)).trans hu⟩
  have htop : volume (Real.exp ⁻¹' Set.Ici a ∩ Set.Ici (Real.log 2)) = ⊤ :=
    top_unique (by rw [← Real.volume_Ici (a := Real.log (max a 2))]; exact measure_mono hsub)
  rw [htop]; exact lt_irrefl ⊤

/-- Non-vacuity witness: the ray $[2, \infty)$ has infinite logarithmic measure. -/
theorem not_hasFiniteLogMeasure_Ici_two : ¬ HasFiniteLogMeasure (Set.Ici (2 : ℝ)) :=
  not_hasFiniteLogMeasure_Ici 2

end MeasureTheory

namespace AnalyticNumberTheory

open MeasureTheory

/-! ### Elementary Oscillatory Integral Bounds -/

private lemma norm_exp_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma natAbs_cast_eq_abs_cast (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma natAbs_sub_symm (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by
  rw [← Int.natAbs_neg, neg_sub]

/-- Trivial length-$1$ bound on the unit-interval oscillatory integral
$\int_a^{a + 1} e^{i \gamma u}\,du$. -/
theorem norm_integral_exp_I_mul_le_one (γ a : ℝ) :
    ‖∫ u in a..(a + 1), Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ ≤ 1 := by
  have hbound : ‖∫ u in a..(a + 1), Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ ≤
      1 * |(a + 1) - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
    rw [show Complex.I * (γ : ℂ) * (u : ℂ) = Complex.I * ((γ * u : ℝ) : ℂ) by push_cast; ring]
    exact (norm_exp_I_mul_ofReal (γ * u)).le
  simpa using hbound

/-- Oscillatory integral bound $\left|\int_a^{a + 1} e^{i \gamma u}\,du\right| \le
\min(1, 2 / |\gamma|)$ for every nonzero real frequency $\gamma \ne 0$. -/
theorem norm_integral_exp_I_mul_le_min {γ : ℝ} (hγ : γ ≠ 0) (a : ℝ) :
    ‖∫ u in a..(a + 1), Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ ≤
      min 1 (2 / |γ|) := by
  refine le_min (norm_integral_exp_I_mul_le_one γ a) ?_
  have hc_ne : Complex.I * (γ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hγ)
  have hderiv : ∀ u ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ)) / (Complex.I * (γ : ℂ)))
        (Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (γ : ℂ) * (t : ℂ)) (Complex.I * (γ : ℂ)) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (γ : ℂ))
    simpa [mul_div_cancel_right₀ _ hc_ne] using hlin.cexp.div_const (Complex.I * (γ : ℂ))
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a (a + 1)),
    ← sub_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg γ)
  have hev : ∀ t : ℝ, ‖Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [show Complex.I * (γ : ℂ) * (t : ℂ) = Complex.I * ((γ * t : ℝ) : ℂ) by push_cast; ring]
    exact norm_exp_I_mul_ofReal _
  rw [hev (a + 1), hev a]; norm_num

private lemma norm_integral_exp_I_mul_diff_le (γ₁ γ₂ a : ℝ) :
    ‖∫ u in a..(a + 1), Complex.exp (Complex.I * ((γ₁ - γ₂ : ℝ) : ℂ) * (u : ℂ))‖ ≤
      6 / (((⌊γ₁⌋ - ⌊γ₂⌋).natAbs : ℝ) + 1) := by
  set d : ℕ := (⌊γ₁⌋ - ⌊γ₂⌋).natAbs
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  by_cases hd : d ≤ 1
  · refine (norm_integral_exp_I_mul_le_one (γ₁ - γ₂) a).trans ?_
    rw [le_div_iff₀ hd_pos]; have : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    linarith
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    have hdiff_abs : ((d : ℝ) - 1) ≤ |γ₁ - γ₂| := by
      have hd_eq : (d : ℝ) = |(⌊γ₁⌋ : ℝ) - (⌊γ₂⌋ : ℝ)| := by
        dsimp [d]; rw [natAbs_cast_eq_abs_cast, Int.cast_sub]
      rw [hd_eq]
      have htri : |(⌊γ₁⌋ : ℝ) - (⌊γ₂⌋ : ℝ)| ≤ |γ₁ - γ₂| + 1 :=
        abs_le.mpr ⟨by linarith [Int.floor_le γ₁, Int.lt_floor_add_one γ₁, Int.floor_le γ₂,
            Int.lt_floor_add_one γ₂, neg_abs_le (γ₁ - γ₂), le_abs_self (γ₁ - γ₂)],
          by linarith [Int.floor_le γ₁, Int.lt_floor_add_one γ₁, Int.floor_le γ₂,
            Int.lt_floor_add_one γ₂, neg_abs_le (γ₁ - γ₂), le_abs_self (γ₁ - γ₂)]⟩
      linarith
    have hγ_ne : γ₁ - γ₂ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hdiff_abs; linarith
    calc ‖∫ u in a..(a + 1), Complex.exp (Complex.I * ((γ₁ - γ₂ : ℝ) : ℂ) * (u : ℂ))‖
        ≤ 2 / |γ₁ - γ₂| := (norm_integral_exp_I_mul_le_min hγ_ne a).trans (min_le_right _ _)
      _ ≤ 2 / ((d : ℝ) - 1) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hdiff_abs
      _ ≤ 6 / ((d : ℝ) + 1) := by rw [div_le_div_iff₀ (by linarith) hd_pos]; linarith

/-! ### Elementary Harmonic and Dyadic Tail Estimates -/

private lemma one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)]; linarith [Real.exp_one_lt_d9]

private lemma harmonic_sum_le (M : ℕ) :
    ∑ d ∈ Finset.range (M + 1), (1 : ℝ) / ((d : ℝ) + 1) ≤ 1 + Real.log ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ≤
        Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m : ℝ) + 1) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity :
        (0 : ℝ) < ((m : ℝ) + 2) / ((m : ℝ) + 1))
      rw [Real.log_div (by positivity) (by positivity)] at h1
      have hident : 1 - (((m : ℝ) + 2) / ((m : ℝ) + 1))⁻¹ =
          (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) := by push_cast; field_simp; ring
      rw [hident] at h1; simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using h1
    linarith

private lemma geom_three_fourths_sum_le (J : ℕ) :
    ∑ j ∈ Finset.range J, ((3 : ℝ) / 4) ^ j ≤ 4 := by
  rw [geom_sum_eq (by norm_num : (3 : ℝ) / 4 ≠ 1), show (3 : ℝ) / 4 - 1 = -(1 / 4) by norm_num]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) J]

private lemma poly_le_exp_three_halves_one (j : ℕ) :
    ((j : ℝ) + 2) ^ 1 ≤ 4 * ((3 : ℝ) / 2) ^ j := by
  induction j with
  | zero => norm_num
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, pow_succ] at ih ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma poly_le_exp_three_halves_three (j : ℕ) :
    ((j : ℝ) + 2) ^ 3 ≤ 100 * ((3 : ℝ) / 2) ^ j := by
  induction j with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> norm_num
    · have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
      have hratio : ((n : ℝ) + 1 + 2) ^ 3 ≤ (3 / 2 : ℝ) * ((n : ℝ) + 2) ^ 3 := by
        nlinarith [sq_nonneg ((n : ℝ) - 5)]
      calc (((n + 1 : ℕ) : ℝ) + 2) ^ 3 = ((n : ℝ) + 1 + 2) ^ 3 := by push_cast; ring
        _ ≤ (3 / 2 : ℝ) * (100 * ((3 : ℝ) / 2) ^ n) := by linarith
        _ = 100 * ((3 : ℝ) / 2) ^ (n + 1) := by rw [pow_succ]; ring

private lemma dyadic_tail_sum_le {p : ℕ} {C_p : ℝ} (hCp : 0 ≤ C_p)
    (hpoly : ∀ j : ℕ, ((j : ℝ) + 2) ^ p ≤ C_p * ((3 : ℝ) / 2) ^ j)
    {R₀ M : ℕ} (hR₀ : 2 ≤ R₀) :
    ∑ m ∈ Finset.Icc R₀ M, (Real.log ((m : ℝ) + 2)) ^ p / (m : ℝ) ^ 2 ≤
      4 * C_p * (Real.log ((R₀ : ℝ) + 2)) ^ p / (R₀ : ℝ) := by
  have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := by positivity
  have hR₀_ge2 : (2 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
  have hlogR₀_gt1 : (1 : ℝ) < Real.log ((R₀ : ℝ) + 2) :=
    one_lt_log_four.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hlog2_le : Real.log 2 ≤ Real.log ((R₀ : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  set J : ℕ := M + 1
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ)
      (fun j ↦ Finset.Ico (2 ^ j * R₀) (2 ^ (j + 1) * R₀)) := by
    intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro m hm1 hm2
    rw [Finset.mem_Ico] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hm1.2 (not_lt.mpr
        ((Nat.mul_le_mul_right R₀ (Nat.pow_le_pow_right (by decide) hlt)).trans hm2.1))
    · exact absurd hm2.2 (not_lt.mpr
        ((Nat.mul_le_mul_right R₀ (Nat.pow_le_pow_right (by decide) hgt)).trans hm1.1))
  have hsub : Finset.Icc R₀ M ⊆
      (Finset.range J).biUnion (fun j ↦ Finset.Ico (2 ^ j * R₀) (2 ^ (j + 1) * R₀)) := by
    intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_biUnion]
    set j : ℕ := Nat.log 2 (m / R₀)
    have hdiv_pos : 1 ≤ m / R₀ := Nat.div_pos hm.1 (by omega)
    have hm_lo : 2 ^ j * R₀ ≤ m :=
      (Nat.le_div_iff_mul_le (by omega)).mp (Nat.pow_log_le_self 2 (by omega))
    have hm_hi : m < 2 ^ (j + 1) * R₀ :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_pow_succ_log_self (by decide) (m / R₀))
    have hj_lt : j < J := by
      have : j < 2 ^ j := Nat.lt_two_pow_self
      have : 2 ^ j ≤ m := (Nat.le_mul_of_pos_right (2 ^ j) (by omega)).trans hm_lo
      omega
    exact ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_Ico.mpr ⟨hm_lo, hm_hi⟩⟩
  have hnonneg : ∀ m : ℕ, 0 ≤ (Real.log ((m : ℝ) + 2)) ^ p / (m : ℝ) ^ 2 := fun m ↦
    div_nonneg (pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])) p)
      (sq_nonneg _)
  have hblock : ∀ j : ℕ,
      ∑ m ∈ Finset.Ico (2 ^ j * R₀) (2 ^ (j + 1) * R₀),
        (Real.log ((m : ℝ) + 2)) ^ p / (m : ℝ) ^ 2 ≤
      C_p * ((3 : ℝ) / 4) ^ j * ((Real.log ((R₀ : ℝ) + 2)) ^ p / (R₀ : ℝ)) := fun j ↦ by
    have hterm : ∀ m ∈ Finset.Ico (2 ^ j * R₀) (2 ^ (j + 1) * R₀),
        (Real.log ((m : ℝ) + 2)) ^ p / (m : ℝ) ^ 2 ≤
          (((j : ℝ) + 2) * Real.log ((R₀ : ℝ) + 2)) ^ p / ((2 : ℝ) ^ j * (R₀ : ℝ)) ^ 2 := by
      intro m hm; rw [Finset.mem_Ico] at hm
      have hm_lo : (2 : ℝ) ^ j * (R₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hm_hi : (m : ℝ) + 2 ≤ (2 : ℝ) ^ (j + 1) * ((R₀ : ℝ) + 2) := by
        have h1 : (m : ℝ) < (2 : ℝ) ^ (j + 1) * (R₀ : ℝ) := by exact_mod_cast hm.2
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      have hlogm : Real.log ((m : ℝ) + 2) ≤ ((j : ℝ) + 2) * Real.log ((R₀ : ℝ) + 2) := by
        calc Real.log ((m : ℝ) + 2) ≤ Real.log ((2 : ℝ) ^ (j + 1) * ((R₀ : ℝ) + 2)) :=
              Real.log_le_log (by positivity) hm_hi
          _ = ((j + 1 : ℕ) : ℝ) * Real.log 2 + Real.log ((R₀ : ℝ) + 2) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          _ ≤ ((j : ℝ) + 2) * Real.log ((R₀ : ℝ) + 2) := by push_cast; nlinarith
      exact div_le_div₀ (by positivity)
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])) hlogm p)
        (by positivity) (pow_le_pow_left₀ (by positivity) hm_lo 2)
    have hcard : 2 ^ (j + 1) * R₀ - 2 ^ j * R₀ = 2 ^ j * R₀ := by rw [pow_succ]; ring_nf; omega
    calc ∑ m ∈ Finset.Ico (2 ^ j * R₀) (2 ^ (j + 1) * R₀),
            (Real.log ((m : ℝ) + 2)) ^ p / (m : ℝ) ^ 2
        ≤ ((2 ^ j * R₀ : ℕ) : ℝ) *
            ((((j : ℝ) + 2) * Real.log ((R₀ : ℝ) + 2)) ^ p / ((2 : ℝ) ^ j * (R₀ : ℝ)) ^ 2) :=
          (Finset.sum_le_sum hterm).trans_eq (by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, hcard])
      _ = (((j : ℝ) + 2) ^ p / (2 : ℝ) ^ j) * ((Real.log ((R₀ : ℝ) + 2)) ^ p / (R₀ : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]; field_simp
      _ ≤ (C_p * ((3 : ℝ) / 4) ^ j) * ((Real.log ((R₀ : ℝ) + 2)) ^ p / (R₀ : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
          exact (hpoly j).trans_eq (by rw [mul_assoc, ← mul_pow]; norm_num)
  calc ∑ m ∈ Finset.Icc R₀ M, (Real.log ((m : ℝ) + 2)) ^ p / (m : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ico (2 ^ j * R₀) (2 ^ (j + 1) * R₀),
          (Real.log ((m : ℝ) + 2)) ^ p / (m : ℝ) ^ 2 := by
        rw [← Finset.sum_biUnion hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hnonneg m
    _ ≤ C_p * ((Real.log ((R₀ : ℝ) + 2)) ^ p / (R₀ : ℝ)) *
          ∑ j ∈ Finset.range J, ((3 : ℝ) / 4) ^ j :=
        (Finset.sum_le_sum fun j _ ↦ hblock j).trans_eq (by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring)
    _ ≤ 4 * C_p * (Real.log ((R₀ : ℝ) + 2)) ^ p / (R₀ : ℝ) :=
        (mul_le_mul_of_nonneg_left (geom_three_fourths_sum_le J) (by positivity)).trans_eq (by ring)

private lemma sum_filter_natAbs_le_two {S : Finset ℤ} {g : ℕ → ℝ} (hg : ∀ d, 0 ≤ g d)
    (n : ℤ) {U : Finset ℕ} (hU : ∀ l ∈ S, (n - l).natAbs ∈ U) :
    ∑ l ∈ S, g (n - l).natAbs ≤ 2 * ∑ d ∈ U, g d := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun l ↦ (n - l).natAbs) hU, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hsub : S.filter (fun l ↦ (n - l).natAbs = d) ⊆ ({n - (d : ℤ), n + (d : ℤ)} : Finset ℤ) := by
    intro l hl
    rw [Finset.mem_filter] at hl; rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Int.natAbs_eq (n - l) with h | h <;> omega
  have hcard : (S.filter (fun l ↦ (n - l).natAbs = d)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  calc
    ∑ l ∈ S.filter (fun l ↦ (n - l).natAbs = d), g (n - l).natAbs
        = ((S.filter (fun l ↦ (n - l).natAbs = d)).card : ℝ) * g d := by
          rw [Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2],
            Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * g d := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hg d)

private lemma inner_near_sum_le {S_int : Finset ℤ} {W : ℤ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    {n : ℤ} (hr9 : 9 ≤ n.natAbs)
    (hW_le : ∀ l ∈ S_int, W l ≤ B * Real.log ((l.natAbs : ℝ) + 2) / (l.natAbs : ℝ)) :
    ∑ l ∈ S_int.filter (fun l ↦ n.natAbs ≤ l.natAbs ∧ l.natAbs ≤ 2 * n.natAbs),
      W l / (((n - l).natAbs : ℝ) + 1) ≤
    12 * B * (Real.log ((n.natAbs : ℝ) + 2)) ^ 2 / (n.natAbs : ℝ) := by
  set r : ℕ := n.natAbs
  have hr_real : (9 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr9
  have hlogr_gt1 : (1 : ℝ) < Real.log ((r : ℝ) + 2) :=
    one_lt_log_four.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hterm : ∀ l ∈ S_int.filter (fun l ↦ r ≤ l.natAbs ∧ l.natAbs ≤ 2 * r),
      W l / (((n - l).natAbs : ℝ) + 1) ≤
        (B * (2 * Real.log ((r : ℝ) + 2)) / (r : ℝ)) * (1 / (((n - l).natAbs : ℝ) + 1)) := by
    intro l hl
    rw [Finset.mem_filter] at hl
    have hl_lo : (r : ℝ) ≤ (l.natAbs : ℝ) := by exact_mod_cast hl.2.1
    have hl_hi : (l.natAbs : ℝ) + 2 ≤ ((r : ℝ) + 2) ^ 2 := by
      have : (l.natAbs : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hl.2.2
      nlinarith
    have hlogl : Real.log ((l.natAbs : ℝ) + 2) ≤ 2 * Real.log ((r : ℝ) + 2) := by
      calc Real.log ((l.natAbs : ℝ) + 2) ≤ Real.log (((r : ℝ) + 2) ^ 2) :=
            Real.log_le_log (by positivity) hl_hi
        _ = 2 * Real.log ((r : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right ((hW_le l hl.1).trans
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogl hB) (by positivity) hl_lo))
      (by positivity)
  have hmaps : ∀ l ∈ S_int.filter (fun l ↦ r ≤ l.natAbs ∧ l.natAbs ≤ 2 * r),
      (n - l).natAbs ∈ Finset.range (3 * r + 1) := fun l hl ↦ by
    rw [Finset.mem_filter] at hl; rw [Finset.mem_range]
    have := Int.natAbs_sub_le n l; omega
  have hdist :
      ∑ l ∈ S_int.filter (fun l ↦ r ≤ l.natAbs ∧ l.natAbs ≤ 2 * r),
        (1 : ℝ) / (((n - l).natAbs : ℝ) + 1) ≤ 6 * Real.log ((r : ℝ) + 2) := by
    have h1 := sum_filter_natAbs_le_two (g := fun d ↦ (1 : ℝ) / ((d : ℝ) + 1))
      (fun _ ↦ by positivity) n hmaps
    have hh := harmonic_sum_le (3 * r)
    push_cast at hh
    have hlog3 : Real.log (3 * (r : ℝ) + 1) ≤ 2 * Real.log ((r : ℝ) + 2) := by
      calc Real.log (3 * (r : ℝ) + 1) ≤ Real.log (((r : ℝ) + 2) ^ 2) :=
            Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log ((r : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    linarith
  calc
    ∑ l ∈ S_int.filter (fun l ↦ r ≤ l.natAbs ∧ l.natAbs ≤ 2 * r),
        W l / (((n - l).natAbs : ℝ) + 1)
        ≤ (B * (2 * Real.log ((r : ℝ) + 2)) / (r : ℝ)) *
            ∑ l ∈ S_int.filter (fun l ↦ r ≤ l.natAbs ∧ l.natAbs ≤ 2 * r),
              (1 : ℝ) / (((n - l).natAbs : ℝ) + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (B * (2 * Real.log ((r : ℝ) + 2)) / (r : ℝ)) * (6 * Real.log ((r : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = 12 * B * (Real.log ((r : ℝ) + 2)) ^ 2 / (r : ℝ) := by ring

private lemma inner_far_sum_le {S_int : Finset ℤ} {W : ℤ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    {n : ℤ} (hr9 : 9 ≤ n.natAbs)
    (hW_le : ∀ l ∈ S_int, W l ≤ B * Real.log ((l.natAbs : ℝ) + 2) / (l.natAbs : ℝ)) :
    ∑ l ∈ S_int.filter (fun l ↦ 2 * n.natAbs < l.natAbs),
      W l / (((n - l).natAbs : ℝ) + 1) ≤
    128 * B * (Real.log ((n.natAbs : ℝ) + 2)) ^ 2 / (n.natAbs : ℝ) := by
  set r : ℕ := n.natAbs
  set M : ℕ := S_int.sup Int.natAbs
  have hr_real : (9 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr9
  have hlogr_gt1 : (1 : ℝ) < Real.log ((r : ℝ) + 2) :=
    one_lt_log_four.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hterm : ∀ l ∈ S_int.filter (fun l ↦ 2 * r < l.natAbs),
      W l / (((n - l).natAbs : ℝ) + 1) ≤
        2 * B * (Real.log ((l.natAbs : ℝ) + 2) / (l.natAbs : ℝ) ^ 2) := by
    intro l hl
    rw [Finset.mem_filter] at hl
    have hl_pos : (0 : ℝ) < (l.natAbs : ℝ) := by exact_mod_cast (show 0 < l.natAbs by omega)
    have hdiff_lo : (l.natAbs : ℝ) / 2 ≤ ((n - l).natAbs : ℝ) + 1 := by
      have htri : l.natAbs ≤ (n - l).natAbs + n.natAbs := by
        have h := Int.natAbs_add_le (l - n) n
        rwa [sub_add_cancel, natAbs_sub_symm] at h
      have hle : (l.natAbs : ℝ) ≤ 2 * ((n - l).natAbs : ℝ) := by
        exact_mod_cast (show l.natAbs ≤ 2 * (n - l).natAbs by omega)
      linarith
    have hlog_nn : 0 ≤ Real.log ((l.natAbs : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l.natAbs])
    exact (div_le_div₀ (by positivity) (hW_le l hl.1) (by positivity) hdiff_lo).trans_eq
      (by field_simp)
  have hsum_abs :
      ∑ l ∈ S_int.filter (fun l ↦ 2 * r < l.natAbs),
        Real.log ((l.natAbs : ℝ) + 2) / (l.natAbs : ℝ) ^ 2 ≤
      32 * Real.log (((2 * r + 1 : ℕ) : ℝ) + 2) / ((2 * r + 1 : ℕ) : ℝ) := by
    have h0 := sum_filter_natAbs_le_two (S := S_int.filter (fun l ↦ 2 * r < l.natAbs))
      (U := Finset.Icc (2 * r + 1) M)
      (g := fun m ↦ Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 2)
      (fun m ↦ div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]))
        (sq_nonneg _)) 0 (fun l hl ↦ by
          rw [Finset.mem_filter] at hl; rw [zero_sub, Int.natAbs_neg, Finset.mem_Icc]
          exact ⟨by omega, Finset.le_sup (f := Int.natAbs) hl.1⟩)
    simp only [zero_sub, Int.natAbs_neg] at h0
    have htail := dyadic_tail_sum_le (p := 1) (C_p := 4) (by norm_num)
      poly_le_exp_three_halves_one (R₀ := 2 * r + 1) (M := M) (by omega)
    simp only [pow_one] at htail
    exact h0.trans ((mul_le_mul_of_nonneg_left htail (by norm_num)).trans_eq (by ring))
  have hlog2r : Real.log (((2 * r + 1 : ℕ) : ℝ) + 2) ≤ 2 * (Real.log ((r : ℝ) + 2)) ^ 2 := by
    have h1 : Real.log (((2 * r + 1 : ℕ) : ℝ) + 2) ≤ 2 * Real.log ((r : ℝ) + 2) := by
      calc Real.log (((2 * r + 1 : ℕ) : ℝ) + 2) ≤ Real.log (((r : ℝ) + 2) ^ 2) :=
            Real.log_le_log (by positivity) (by push_cast; nlinarith)
        _ = 2 * Real.log ((r : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    nlinarith
  calc
    ∑ l ∈ S_int.filter (fun l ↦ 2 * r < l.natAbs), W l / (((n - l).natAbs : ℝ) + 1)
        ≤ 2 * B * ∑ l ∈ S_int.filter (fun l ↦ 2 * r < l.natAbs),
            Real.log ((l.natAbs : ℝ) + 2) / (l.natAbs : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ 2 * B * (32 * (2 * (Real.log ((r : ℝ) + 2)) ^ 2) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum_abs.trans
            (div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by push_cast; linarith)))
            (by positivity)
    _ = 128 * B * (Real.log ((r : ℝ) + 2)) ^ 2 / (r : ℝ) := by ring

private lemma sum_int_double_kernel_le {S_int : Finset ℤ} {W : ℤ → ℝ} {B : ℝ} {k : ℕ}
    (hB : 0 ≤ B) (hk : 3 ≤ k)
    (hW_nonneg : ∀ n ∈ S_int, 0 ≤ W n)
    (hS_min : ∀ n ∈ S_int, k ^ 2 ≤ n.natAbs)
    (hW_le : ∀ n ∈ S_int, W n ≤ B * Real.log ((n.natAbs : ℝ) + 2) / (n.natAbs : ℝ)) :
    ∑ n ∈ S_int, ∑ l ∈ S_int, W n * W l / (((n - l).natAbs : ℝ) + 1) ≤
      224000 * B ^ 2 * (Real.log (((k ^ 2 : ℕ) : ℝ) + 2)) ^ 3 / ((k ^ 2 : ℕ) : ℝ) := by
  classical
  set M : ℕ := S_int.sup Int.natAbs
  have hsym :
      ∑ n ∈ S_int, ∑ l ∈ S_int, W n * W l / (((n - l).natAbs : ℝ) + 1) ≤
        2 * ∑ n ∈ S_int, ∑ l ∈ S_int.filter (fun l ↦ n.natAbs ≤ l.natAbs),
          W n * W l / (((n - l).natAbs : ℝ) + 1) := by
    have hsum1 := Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun l hl ↦
      show W n * W l / (((n - l).natAbs : ℝ) + 1) ≤
          (if n.natAbs ≤ l.natAbs then W n * W l / (((n - l).natAbs : ℝ) + 1) else 0) +
          (if l.natAbs ≤ n.natAbs then W n * W l / (((n - l).natAbs : ℝ) + 1) else 0) by
        have hnn : 0 ≤ W n * W l / (((n - l).natAbs : ℝ) + 1) :=
          div_nonneg (mul_nonneg (hW_nonneg n hn) (hW_nonneg l hl)) (by positivity)
        split_ifs <;> linarith
    simp_rw [Finset.sum_add_distrib] at hsum1
    have hswap :
        ∑ n ∈ S_int, ∑ l ∈ S_int,
          (if l.natAbs ≤ n.natAbs then W n * W l / (((n - l).natAbs : ℝ) + 1) else 0) =
        ∑ n ∈ S_int, ∑ l ∈ S_int,
          (if n.natAbs ≤ l.natAbs then W n * W l / (((n - l).natAbs : ℝ) + 1) else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [mul_comm (W l) (W n), natAbs_sub_symm]
    rw [hswap, ← two_mul] at hsum1
    simpa only [Finset.sum_filter] using hsum1
  have hinner : ∀ n ∈ S_int,
      ∑ l ∈ S_int.filter (fun l ↦ n.natAbs ≤ l.natAbs), W l / (((n - l).natAbs : ℝ) + 1) ≤
        140 * B * (Real.log ((n.natAbs : ℝ) + 2)) ^ 2 / (n.natAbs : ℝ) := fun n hn ↦ by
    have hr9 : 9 ≤ n.natAbs := (show 9 ≤ k ^ 2 by nlinarith).trans (hS_min n hn)
    have hsplit_f :
        S_int.filter (fun l ↦ n.natAbs ≤ l.natAbs) =
          S_int.filter (fun l ↦ n.natAbs ≤ l.natAbs ∧ l.natAbs ≤ 2 * n.natAbs) ∪
          S_int.filter (fun l ↦ 2 * n.natAbs < l.natAbs) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hl, hle⟩ ↦ (le_or_gt l.natAbs (2 * n.natAbs)).imp (fun h ↦ ⟨hl, hle, h⟩)
          (fun h ↦ ⟨hl, h⟩),
        fun h ↦ h.elim (fun ⟨hl, hle, _⟩ ↦ ⟨hl, hle⟩) (fun ⟨hl, hgt⟩ ↦ ⟨hl, by omega⟩)⟩
    have hdisj : Disjoint
        (S_int.filter (fun l ↦ n.natAbs ≤ l.natAbs ∧ l.natAbs ≤ 2 * n.natAbs))
        (S_int.filter (fun l ↦ 2 * n.natAbs < l.natAbs)) :=
      Finset.disjoint_left.mpr fun l h1 h2 ↦ by rw [Finset.mem_filter] at h1 h2; omega
    rw [hsplit_f, Finset.sum_union hdisj]
    exact (add_le_add (inner_near_sum_le hB hr9 hW_le) (inner_far_sum_le hB hr9 hW_le)).trans_eq
      (by ring)
  have houter :
      ∑ n ∈ S_int, ∑ l ∈ S_int.filter (fun l ↦ n.natAbs ≤ l.natAbs),
        W n * W l / (((n - l).natAbs : ℝ) + 1) ≤
      140 * B ^ 2 * ∑ n ∈ S_int, (Real.log ((n.natAbs : ℝ) + 2)) ^ 3 / (n.natAbs : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hpull :
        ∑ l ∈ S_int.filter (fun l ↦ n.natAbs ≤ l.natAbs),
          W n * W l / (((n - l).natAbs : ℝ) + 1) =
        W n * ∑ l ∈ S_int.filter (fun l ↦ n.natAbs ≤ l.natAbs),
          W l / (((n - l).natAbs : ℝ) + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hpull]
    have hlog_nn : 0 ≤ Real.log ((n.natAbs : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n.natAbs])
    exact (mul_le_mul (hW_le n hn) (hinner n hn)
      (Finset.sum_nonneg fun l hl ↦
        div_nonneg (hW_nonneg l (Finset.mem_filter.mp hl).1) (by positivity))
      (by positivity)).trans_eq (by ring)
  have hsum_outer :
      ∑ n ∈ S_int, (Real.log ((n.natAbs : ℝ) + 2)) ^ 3 / (n.natAbs : ℝ) ^ 2 ≤
      800 * (Real.log (((k ^ 2 : ℕ) : ℝ) + 2)) ^ 3 / ((k ^ 2 : ℕ) : ℝ) := by
    have h0 := sum_filter_natAbs_le_two (S := S_int) (U := Finset.Icc (k ^ 2) M)
      (g := fun r ↦ (Real.log ((r : ℝ) + 2)) ^ 3 / (r : ℝ) ^ 2)
      (fun r ↦ div_nonneg
        (pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])) 3) (sq_nonneg _))
      0 (fun n hn ↦ by
        rw [zero_sub, Int.natAbs_neg, Finset.mem_Icc]
        exact ⟨hS_min n hn, Finset.le_sup (f := Int.natAbs) hn⟩)
    simp only [zero_sub, Int.natAbs_neg] at h0
    have htail3 := dyadic_tail_sum_le (p := 3) (C_p := 100) (by norm_num)
      poly_le_exp_three_halves_three (R₀ := k ^ 2) (M := M) (by nlinarith)
    exact h0.trans ((mul_le_mul_of_nonneg_left htail3 (by norm_num)).trans_eq (by ring))
  exact (hsym.trans (mul_le_mul_of_nonneg_left
    (houter.trans (mul_le_mul_of_nonneg_left hsum_outer (by positivity))) (by norm_num))).trans_eq
    (by ring)

/-! ### Unit-Interval Oscillatory $L^2$ Kernel Bound -/

private lemma integral_norm_sq_oscillatorySum_eq {ι : Type*} (Z : Finset ι)
    (γ : ι → ℝ) (w : ι → ℂ) (a : ℝ) :
    ∫ u in a..(a + 1),
        ‖∑ i ∈ Z, w i * Complex.exp (Complex.I * (γ i : ℂ) * (u : ℂ))‖ ^ 2 =
      ∑ i ∈ Z, ∑ j ∈ Z,
        (w i * starRingEnd ℂ (w j) *
          ∫ u in a..(a + 1), Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ))).re := by
  have hexpand : ∀ u : ℝ,
      ‖∑ i ∈ Z, w i * Complex.exp (Complex.I * (γ i : ℂ) * (u : ℂ))‖ ^ 2 =
        ∑ i ∈ Z, ∑ j ∈ Z,
          (w i * starRingEnd ℂ (w j) *
            Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ))).re := fun u ↦ by
    have hns : ‖∑ i ∈ Z, w i * Complex.exp (Complex.I * (γ i : ℂ) * (u : ℂ))‖ ^ 2 =
        ((∑ i ∈ Z, w i * Complex.exp (Complex.I * (γ i : ℂ) * (u : ℂ))) *
          starRingEnd ℂ (∑ j ∈ Z, w j * Complex.exp (Complex.I * (γ j : ℂ) * (u : ℂ)))).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hns, map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congr_arg Complex.re ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]
    calc
      w i * Complex.exp (Complex.I * (γ i : ℂ) * (u : ℂ)) *
          (starRingEnd ℂ (w j) * Complex.exp (-(Complex.I) * (γ j : ℂ) * (u : ℂ)))
          = w i * starRingEnd ℂ (w j) * (Complex.exp (Complex.I * (γ i : ℂ) * (u : ℂ)) *
              Complex.exp (-(Complex.I) * (γ j : ℂ) * (u : ℂ))) := by ring
      _ = w i * starRingEnd ℂ (w j) *
            Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum (fun _ _ ↦
    (by fun_prop : Continuous _).intervalIntegrable a (a + 1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun _ _ ↦
    (by fun_prop : Continuous _).intervalIntegrable a (a + 1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcont : Continuous (fun u : ℝ ↦ w i * starRingEnd ℂ (w j) *
      Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ))) := by fun_prop
  have hre := Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) a (a + 1))
  change (∫ u in a..(a + 1), Complex.reCLM _) = _
  rw [hre, intervalIntegral.integral_const_mul]; rfl

/-- Unit-interval oscillatory $L^2$ kernel bound: for a finite family of frequencies $\gamma_i$
with $|\gamma_i| > k^2$ ($k \ge 3$) and weights $w_i$ satisfying the unit-band bound
$\sum_{n \le \gamma_i < n + 1} \|w_i\| \le B \log(|n| + 2) / |n|$, the $L^2$ energy on any unit
interval $[a, a + 1]$ is at most $21504000\,B^2 (\log(k + 2))^3 / (k + 1)^2$. -/
theorem integral_norm_sq_oscillatorySum_le {ι : Type*} (Z : Finset ι)
    (γ : ι → ℝ) (w : ι → ℂ) {B : ℝ} (hB : 0 ≤ B) {k : ℕ} (hk : 3 ≤ k) (a : ℝ)
    (hfreq : ∀ i ∈ Z, (k : ℝ) ^ 2 < |γ i|)
    (hunit : ∀ n : ℤ, n ≠ 0 →
      ∑ i ∈ Z.filter (fun i ↦ (n : ℝ) ≤ γ i ∧ γ i < (n : ℝ) + 1), ‖w i‖ ≤
        B * Real.log ((|n| : ℝ) + 2) / (|n| : ℝ)) :
    ∫ u in a..(a + 1),
        ‖∑ i ∈ Z, w i * Complex.exp (Complex.I * (γ i : ℂ) * (u : ℂ))‖ ^ 2 ≤
      21504000 * B ^ 2 * (Real.log ((k : ℝ) + 2)) ^ 3 / ((k : ℝ) + 1) ^ 2 := by
  classical
  rw [integral_norm_sq_oscillatorySum_eq]
  have hbound_pairs :
      ∑ i ∈ Z, ∑ j ∈ Z,
        (w i * starRingEnd ℂ (w j) *
          ∫ u in a..(a + 1), Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ))).re ≤
      6 * ∑ i ∈ Z, ∑ j ∈ Z, ‖w i‖ * ‖w j‖ / (((⌊γ i⌋ - ⌊γ j⌋).natAbs : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      (w i * starRingEnd ℂ (w j) *
          ∫ u in a..(a + 1), Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ))).re
          ≤ ‖w i‖ * ‖w j‖ *
              ‖∫ u in a..(a + 1), Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ))‖ := by
            refine (Complex.re_le_norm _).trans_eq ?_
            rw [norm_mul, norm_mul, RCLike.norm_conj]
      _ ≤ ‖w i‖ * ‖w j‖ * (6 / (((⌊γ i⌋ - ⌊γ j⌋).natAbs : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (norm_integral_exp_I_mul_diff_le (γ i) (γ j) a)
              (by positivity)
      _ = 6 * (‖w i‖ * ‖w j‖ / (((⌊γ i⌋ - ⌊γ j⌋).natAbs : ℝ) + 1)) := by ring
  set S_int : Finset ℤ := Z.image (fun i ↦ ⌊γ i⌋)
  set W : ℤ → ℝ := fun n ↦ ∑ i ∈ Z.filter (fun i ↦ ⌊γ i⌋ = n), ‖w i‖
  have hgroup :
      ∑ i ∈ Z, ∑ j ∈ Z, ‖w i‖ * ‖w j‖ / (((⌊γ i⌋ - ⌊γ j⌋).natAbs : ℝ) + 1) =
        ∑ n ∈ S_int, ∑ l ∈ S_int, W n * W l / (((n - l).natAbs : ℝ) + 1) := by
    have h1 : ∀ i ∈ Z,
        ∑ j ∈ Z, ‖w i‖ * ‖w j‖ / (((⌊γ i⌋ - ⌊γ j⌋).natAbs : ℝ) + 1) =
          ∑ l ∈ S_int, ‖w i‖ * W l / (((⌊γ i⌋ - l).natAbs : ℝ) + 1) := fun i _ ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun j ↦ ⌊γ j⌋)
        (fun j hj ↦ Finset.mem_image_of_mem (fun x ↦ ⌊γ x⌋) hj)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
        ← Finset.sum_div, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to (g := fun i ↦ ⌊γ i⌋)
      (fun i hi ↦ Finset.mem_image_of_mem (fun x ↦ ⌊γ x⌋) hi)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_congr rfl fun i hi ↦
        Finset.sum_congr rfl fun l _ ↦ by rw [(Finset.mem_filter.mp hi).2],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_div, ← Finset.sum_mul]
  have hS_min : ∀ n ∈ S_int, k ^ 2 ≤ n.natAbs := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    have hfi := hfreq i hi
    rcases le_or_gt 0 (γ i) with hp | hm
    · rw [abs_of_nonneg hp] at hfi
      have : ((k ^ 2 : ℕ) : ℤ) ≤ ⌊γ i⌋ := Int.le_floor.mpr (by exact_mod_cast hfi.le)
      omega
    · rw [abs_of_neg hm] at hfi
      have : (⌊γ i⌋ : ℝ) < -((k ^ 2 : ℕ) : ℝ) := by push_cast; linarith [Int.floor_le (γ i)]
      have : ⌊γ i⌋ < -((k ^ 2 : ℕ) : ℤ) := by exact_mod_cast this
      omega
  have hW_le : ∀ n ∈ S_int, W n ≤ B * Real.log ((n.natAbs : ℝ) + 2) / (n.natAbs : ℝ) := by
    intro n hn
    have hmin := hS_min n hn
    have hk9 : 9 ≤ k ^ 2 := by nlinarith
    have hn_ne : n ≠ 0 := by omega
    have hfilt : Z.filter (fun i ↦ ⌊γ i⌋ = n) =
        Z.filter (fun i ↦ (n : ℝ) ≤ γ i ∧ γ i < (n : ℝ) + 1) := by
      ext i; simp only [Finset.mem_filter, Int.floor_eq_iff]
    simpa only [W, hfilt, ← natAbs_cast_eq_abs_cast] using hunit n hn_ne
  have hkernel := sum_int_double_kernel_le hB hk
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hS_min hW_le
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlog_cube : (Real.log (((k ^ 2 : ℕ) : ℝ) + 2)) ^ 3 ≤ 8 * (Real.log ((k : ℝ) + 2)) ^ 3 := by
    have hlogk : Real.log (((k ^ 2 : ℕ) : ℝ) + 2) ≤ 2 * Real.log ((k : ℝ) + 2) := by
      calc Real.log (((k ^ 2 : ℕ) : ℝ) + 2) ≤ Real.log (((k : ℝ) + 2) ^ 2) :=
            Real.log_le_log (by positivity) (by push_cast; nlinarith)
        _ = 2 * Real.log ((k : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    calc
      (Real.log (((k ^ 2 : ℕ) : ℝ) + 2)) ^ 3 ≤ (2 * Real.log ((k : ℝ) + 2)) ^ 3 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (k ^ 2)])) hlogk 3
      _ = 8 * (Real.log ((k : ℝ) + 2)) ^ 3 := by ring
  have hfinal :
      (Real.log (((k ^ 2 : ℕ) : ℝ) + 2)) ^ 3 / ((k ^ 2 : ℕ) : ℝ) ≤
        16 * (Real.log ((k : ℝ) + 2)) ^ 3 / ((k : ℝ) + 1) ^ 2 := by
    have h1 := div_le_div₀ (by positivity) hlog_cube (by positivity)
      (show ((k : ℝ) + 1) ^ 2 / 2 ≤ ((k ^ 2 : ℕ) : ℝ) by push_cast; nlinarith)
    exact h1.trans_eq (by field_simp; ring)
  calc
    ∑ i ∈ Z, ∑ j ∈ Z,
        (w i * starRingEnd ℂ (w j) *
          ∫ u in a..(a + 1), Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ))).re
        ≤ 6 * (224000 * B ^ 2 * (Real.log (((k ^ 2 : ℕ) : ℝ) + 2)) ^ 3 / ((k ^ 2 : ℕ) : ℝ)) :=
          hbound_pairs.trans (by rw [hgroup]; exact mul_le_mul_of_nonneg_left hkernel (by norm_num))
    _ = 1344000 * B ^ 2 * ((Real.log (((k ^ 2 : ℕ) : ℝ) + 2)) ^ 3 / ((k ^ 2 : ℕ) : ℝ)) := by ring
    _ ≤ 1344000 * B ^ 2 * (16 * (Real.log ((k : ℝ) + 2)) ^ 3 / ((k : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 21504000 * B ^ 2 * (Real.log ((k : ℝ) + 2)) ^ 3 / ((k : ℝ) + 1) ^ 2 := by ring

/-! ### Low-Frequency Pointwise Estimate and Gallagher's Refinement -/

private lemma cpow_sub_half_eq_exp {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    (x : ℂ) ^ (ρ - 1 / 2) = Complex.exp (Complex.I * (ρ.im : ℂ) * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
  congr 1
  have hρ : ρ - 1 / 2 = Complex.I * (ρ.im : ℂ) := Complex.ext (by simp [hre]) (by simp)
  rw [hρ]; ring

private lemma norm_rho_ge_natAbs_add_one_div_four {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ((⌊ρ.im⌋.natAbs : ℝ) + 1) / 4 ≤ ‖ρ‖ := by
  have hre_le : (1 : ℝ) / 2 ≤ ‖ρ‖ := by
    simpa [hre, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using Complex.abs_re_le_norm ρ
  have him_le : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
  set n : ℤ := ⌊ρ.im⌋
  have hfl := Int.floor_le ρ.im; have hcl := Int.lt_floor_add_one ρ.im
  rw [natAbs_cast_eq_abs_cast]
  by_cases hn0 : n = 0
  · simp [hn0]; linarith
  · by_cases hnm1 : n = -1
    · simp [hnm1]; linarith
    · rcases lt_or_gt_of_ne hn0 with hneg | hpos
      · have hn2 : (n : ℝ) ≤ -2 := by exact_mod_cast (show n ≤ -2 by omega)
        rw [abs_of_neg (by linarith)]
        have : -(n : ℝ) - 1 ≤ |ρ.im| := by rw [abs_of_neg (by linarith)]; linarith
        linarith
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        rw [abs_of_pos (by linarith)]
        have : (n : ℝ) ≤ |ρ.im| := by rw [abs_of_nonneg (by linarith)]; exact hfl
        linarith

private lemma norm_low_freq_sum_le {Z : Finset ℂ} {m : ℂ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx : 0 < x)
    (hre : ∀ ρ ∈ Z, ρ.re = 1 / 2)
    (hbound : ∀ n : ℤ,
      ∑ ρ ∈ Z.filter (fun ρ ↦ (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1), ‖m ρ‖ ≤
        A * Real.log ((|n| : ℝ) + 2)) :
    ‖∑ ρ ∈ Z.filter (fun ρ ↦ |ρ.im| ≤ (k : ℝ) ^ 2), m ρ * (x : ℂ) ^ (ρ - 1 / 2) / ρ‖ ≤
      96 * A * (Real.log (k : ℝ)) ^ 2 := by
  classical
  set Zlo : Finset ℂ := Z.filter (fun ρ ↦ |ρ.im| ≤ (k : ℝ) ^ 2)
  set I : Finset ℤ := Finset.Icc (-((k ^ 2 : ℕ) : ℤ) - 1) ((k ^ 2 : ℕ) : ℤ)
  have hmaps : ∀ ρ ∈ Zlo, ⌊ρ.im⌋ ∈ I := fun ρ hρ ↦ by
    rw [Finset.mem_filter] at hρ; rw [Finset.mem_Icc]
    have habs := abs_le.mp hρ.2
    exact ⟨by exact_mod_cast (show (-((k ^ 2 : ℕ) : ℤ) - 1 : ℝ) ≤ (⌊ρ.im⌋ : ℝ) by
        push_cast; linarith [Int.lt_floor_add_one ρ.im]),
      by exact_mod_cast (show (⌊ρ.im⌋ : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) by
        push_cast; linarith [Int.floor_le ρ.im])⟩
  have htri :
      ‖∑ ρ ∈ Zlo, m ρ * (x : ℂ) ^ (ρ - 1 / 2) / ρ‖ ≤
        ∑ ρ ∈ Zlo, 4 * ‖m ρ‖ / ((⌊ρ.im⌋.natAbs : ℝ) + 1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    have hρZ : ρ ∈ Z := (Finset.mem_filter.mp hρ).1
    rw [norm_div, norm_mul, cpow_sub_half_eq_exp hx (hre ρ hρZ),
      show Complex.I * (ρ.im : ℂ) * (Real.log x : ℂ) =
        Complex.I * ((ρ.im * Real.log x : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_ofReal, mul_one]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (norm_rho_ge_natAbs_add_one_div_four (hre ρ hρZ))).trans_eq (by field_simp)
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_gt1 : (1 : ℝ) < Real.log (k : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hstep :
      ∑ n ∈ I, ∑ ρ ∈ Zlo.filter (fun ρ ↦ ⌊ρ.im⌋ = n), 4 * ‖m ρ‖ / ((⌊ρ.im⌋.natAbs : ℝ) + 1) ≤
      4 * A * Real.log (((k ^ 2 : ℕ) : ℝ) + 3) * ∑ n ∈ I, (1 : ℝ) / ((n.natAbs : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hsub : Zlo.filter (fun ρ ↦ ⌊ρ.im⌋ = n) ⊆
        Z.filter (fun ρ ↦ (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1) := fun ρ hρ ↦ by
      simp only [Zlo, Finset.mem_filter] at hρ ⊢; exact ⟨hρ.1.1, Int.floor_eq_iff.mp hρ.2⟩
    have hn_abs : n.natAbs ≤ k ^ 2 + 1 := by rw [Finset.mem_Icc] at hn; omega
    have hlogn : Real.log (|(n : ℝ)| + 2) ≤ Real.log (((k ^ 2 : ℕ) : ℝ) + 3) := by
      rw [← natAbs_cast_eq_abs_cast]
      have hle : (n.natAbs : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hn_abs
      exact Real.log_le_log (by positivity) (by linarith)
    calc
      ∑ ρ ∈ Zlo.filter (fun ρ ↦ ⌊ρ.im⌋ = n), 4 * ‖m ρ‖ / ((⌊ρ.im⌋.natAbs : ℝ) + 1)
          = 4 / ((n.natAbs : ℝ) + 1) * ∑ ρ ∈ Zlo.filter (fun ρ ↦ ⌊ρ.im⌋ = n), ‖m ρ‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.mp hρ).2]; ring
      _ ≤ 4 / ((n.natAbs : ℝ) + 1) * (A * Real.log (((k ^ 2 : ℕ) : ℝ) + 3)) :=
            mul_le_mul_of_nonneg_left
              (((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans
                (hbound n)).trans (mul_le_mul_of_nonneg_left hlogn hA)) (by positivity)
      _ = 4 * A * Real.log (((k ^ 2 : ℕ) : ℝ) + 3) * (1 / ((n.natAbs : ℝ) + 1)) := by ring
  have hsum_I :
      ∑ n ∈ I, (1 : ℝ) / ((n.natAbs : ℝ) + 1) ≤ 8 * Real.log (k : ℝ) := by
    have h0 := sum_filter_natAbs_le_two (S := I) (U := Finset.range (k ^ 2 + 2))
      (g := fun d ↦ (1 : ℝ) / ((d : ℝ) + 1)) (fun _ ↦ by positivity) 0 (fun n hn ↦ by
        rw [zero_sub, Int.natAbs_neg, Finset.mem_range]; rw [Finset.mem_Icc] at hn; omega)
    simp only [zero_sub, Int.natAbs_neg] at h0
    have hh : ∑ d ∈ Finset.range (k ^ 2 + 2), (1 : ℝ) / ((d : ℝ) + 1) ≤
        1 + Real.log (((k ^ 2 + 1 : ℕ) : ℝ) + 1) := harmonic_sum_le (k ^ 2 + 1)
    have hlog2 : Real.log (((k ^ 2 + 1 : ℕ) : ℝ) + 1) ≤ 3 * Real.log (k : ℝ) := by
      calc Real.log (((k ^ 2 + 1 : ℕ) : ℝ) + 1) ≤ Real.log ((k : ℝ) ^ 3) :=
            Real.log_le_log (by positivity) (by push_cast; nlinarith)
        _ = 3 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
    linarith
  have hlog3 : Real.log (((k ^ 2 : ℕ) : ℝ) + 3) ≤ 3 * Real.log (k : ℝ) := by
    calc Real.log (((k ^ 2 : ℕ) : ℝ) + 3) ≤ Real.log ((k : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) (by push_cast; nlinarith)
      _ = 3 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Zlo) (t := I)
    (g := fun ρ ↦ ⌊ρ.im⌋) (f := fun ρ ↦ 4 * ‖m ρ‖ / ((⌊ρ.im⌋.natAbs : ℝ) + 1)) hmaps
  calc
    ‖∑ ρ ∈ Zlo, m ρ * (x : ℂ) ^ (ρ - 1 / 2) / ρ‖
        ≤ 4 * A * Real.log (((k ^ 2 : ℕ) : ℝ) + 3) * ∑ n ∈ I, (1 : ℝ) / ((n.natAbs : ℝ) + 1) :=
          htri.trans (by rw [← hfib]; exact hstep)
    _ ≤ (4 * A * (3 * Real.log (k : ℝ))) * (8 * Real.log (k : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog3 (by positivity)) hsum_I
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = 96 * A * (Real.log (k : ℝ)) ^ 2 := by ring

private lemma unit_hi_weight_bound {Z : Finset ℂ} {m : ℂ → ℂ} {A : ℝ} {k : ℕ} (hk : 3 ≤ k)
    (hbound : ∀ n : ℤ,
      ∑ ρ ∈ Z.filter (fun ρ ↦ (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1), ‖m ρ‖ ≤
        A * Real.log ((|n| : ℝ) + 2))
    {n : ℤ} (hn : n ≠ 0) :
    ∑ ρ ∈ (Z.filter (fun ρ ↦ (k : ℝ) ^ 2 < |ρ.im|)).filter
        (fun ρ ↦ (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1), ‖m ρ / ρ‖ ≤
      (2 * A) * Real.log ((|n| : ℝ) + 2) / (|n| : ℝ) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsub : (Z.filter (fun ρ ↦ (k : ℝ) ^ 2 < |ρ.im|)).filter
      (fun ρ ↦ (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1) ⊆
      Z.filter (fun ρ ↦ (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1) :=
    Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  have habs_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hterm : ∀ ρ ∈ (Z.filter (fun ρ ↦ (k : ℝ) ^ 2 < |ρ.im|)).filter
      (fun ρ ↦ (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1),
      ‖m ρ / ρ‖ ≤ 2 / |(n : ℝ)| * ‖m ρ‖ := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have hhi : (k : ℝ) ^ 2 < |ρ.im| := (Finset.mem_filter.mp hρ.1).2
    have h9 : (9 : ℝ) < |ρ.im| := by nlinarith
    have him_ge : |(n : ℝ)| / 2 ≤ ‖ρ‖ := by
      have him_le : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
      rcases le_or_gt 0 ρ.im with hp | hm
      · rw [abs_of_nonneg hp] at h9
        have hn_ge9 : (9 : ℤ) ≤ n :=
          (Int.floor_eq_iff.mpr hρ.2) ▸ Int.le_floor.mpr (by exact_mod_cast h9.le)
        have hn_pos : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
        rw [abs_of_nonneg hn_pos]
        linarith [hρ.2.1, abs_of_nonneg hp]
      · rw [abs_of_neg hm] at h9
        have hn_lt : (n : ℝ) < -9 := by linarith [hρ.2.1]
        rw [abs_of_neg (by linarith)]
        linarith [hρ.2.2, abs_of_neg hm]
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) him_ge).trans_eq
      (by field_simp)
  calc
    ∑ ρ ∈ (Z.filter (fun ρ ↦ (k : ℝ) ^ 2 < |ρ.im|)).filter
        (fun ρ ↦ (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1), ‖m ρ / ρ‖
        ≤ 2 / |(n : ℝ)| * ∑ ρ ∈ (Z.filter (fun ρ ↦ (k : ℝ) ^ 2 < |ρ.im|)).filter
            (fun ρ ↦ (n : ℝ) ≤ ρ.im ∧ ρ.im < (n : ℝ) + 1), ‖m ρ‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ 2 / |(n : ℝ)| * (A * Real.log (|(n : ℝ)| + 2)) :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans
              (hbound n)) (by positivity)
    _ = (2 * A) * Real.log (|(n : ℝ)| + 2) / |(n : ℝ)| := by ring

/-- Gallagher's 1980 finite-logarithmic-measure refinement (under standard Lean axioms):
given an explicit-formula approximation with critical-line zeros, logarithmic unit-interval weight
density, and truncation sets constant on unit logarithmic blocks $[e^k, e^{k + 1})$, there exists a
measurable exceptional set $S \subseteq \mathbb{R}$ of finite logarithmic measure outside which
$\|\psi(x)\| \le C_1 \sqrt{x}\,(\log\log x)^2$ for all sufficiently large $x$. -/
theorem exists_hasFiniteLogMeasure_norm_le_log_log_sq
    (ψ : ℝ → ℂ) (T : ℝ → ℝ) (Z : ℝ → Finset ℂ) (m : ℂ → ℂ) (A C₀ : ℝ)
    (hre : ∀ R ≥ 2, ∀ ρ ∈ Z R, ρ.re = 1 / 2)
    (hbound : ∀ R ≥ 2, ∀ k : ℤ,
      ∑ ρ ∈ (Z R).filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1), ‖m ρ‖ ≤
        A * Real.log ((|k| : ℝ) + 2))
    (hZ_const : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ x ∈ Set.Ico (Real.exp k) (Real.exp (k + 1)), Z (T x) = Z (T (Real.exp k)))
    (happrox : ∀ᶠ x in Filter.atTop, 2 ≤ T x ∧
      ‖ψ x / (Real.sqrt x : ℂ) +
        ∑ ρ ∈ Z (T x), m ρ * (x : ℂ) ^ (ρ - 1 / 2) / ρ‖ ≤
          C₀ * (Real.log (Real.log x)) ^ 2) :
    ∃ S : Set ℝ, MeasurableSet S ∧ HasFiniteLogMeasure S ∧
      ∃ C₁ > 0, ∀ᶠ x in Filter.atTop, x ∉ S →
        ‖ψ x‖ ≤ C₁ * Real.sqrt x * (Real.log (Real.log x)) ^ 2 := by
  classical
  have hA : 0 ≤ A := by
    have h0 := hbound 2 le_rfl 0
    simp only [Int.cast_zero, abs_zero, zero_add] at h0
    have hnn : 0 ≤ ∑ ρ ∈ (Z 2).filter (fun ρ ↦ (0 : ℝ) ≤ ρ.im ∧ ρ.im < 1), ‖m ρ‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp happrox
  have hC₀ : 0 ≤ C₀ := by
    set x₁ : ℝ := max X₀ (Real.exp (Real.exp 1))
    have hx₁ := (hX₀ x₁ (le_max_left _ _)).2
    have h1 : Real.exp 1 ≤ Real.log x₁ := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_max_right X₀ _)
    have h2 : (1 : ℝ) ≤ Real.log (Real.log x₁) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
    have hsq : (0 : ℝ) < (Real.log (Real.log x₁)) ^ 2 := by positivity
    nlinarith [norm_nonneg (ψ x₁ / (Real.sqrt x₁ : ℂ) +
      ∑ ρ ∈ Z (T x₁), m ρ * (x₁ : ℂ) ^ (ρ - 1 / 2) / ρ)]
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp hZ_const
  set k₀ : ℕ := max (max k₁ 3) (Nat.ceil (max X₀ 0) + 1)
  have hk₀_ge : ∀ k ≥ k₀, 3 ≤ k ∧ X₀ ≤ Real.exp k ∧
      ∀ x ∈ Set.Ico (Real.exp k) (Real.exp (k + 1)), Z (T x) = Z (T (Real.exp k)) := fun k hk ↦ by
    have hX : X₀ ≤ Real.exp k := by
      have h1 : max X₀ 0 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by
        exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hk))
      linarith [Real.add_one_le_exp (k : ℝ), le_max_left X₀ 0]
    exact ⟨le_trans (le_trans (le_max_right k₁ 3) (le_max_left _ _)) hk, hX,
      hk₁ k (le_trans (le_trans (le_max_left k₁ 3) (le_max_left _ _)) hk)⟩
  let Z_hi : ℕ → Finset ℂ := fun k ↦ (Z (T (Real.exp k))).filter (fun ρ ↦ (k : ℝ) ^ 2 < |ρ.im|)
  let G : ℕ → ℝ → ℂ := fun k x ↦
    ∑ ρ ∈ Z_hi k, (m ρ / ρ) * Complex.exp (Complex.I * (ρ.im : ℂ) * (Real.log x : ℂ))
  let S_blk : ℕ → Set ℝ := fun k ↦
    if k₀ ≤ k then
      {x ∈ Set.Ico (Real.exp k) (Real.exp (k + 1)) | (Real.log (k : ℝ)) ^ 2 ≤ ‖G k x‖}
    else ∅
  refine ⟨⋃ k : ℕ, S_blk k, ?_, ?_, C₀ + 96 * A + 1, by positivity, ?_⟩
  · refine MeasurableSet.iUnion fun k ↦ ?_
    by_cases hk : k₀ ≤ k
    · simp only [S_blk, hk, ↓reduceIte]
      have hG_meas : Measurable (G k) := Finset.measurable_sum _ fun ρ _ ↦
        (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).const_mul _)).const_mul _
      exact measurableSet_Ico.inter (measurableSet_le measurable_const hG_meas.norm)
    · simp [S_blk, hk]
  · refine HasFiniteLogMeasure.iUnion_of_summable
      (b := fun k : ℕ ↦ 8 * (21504000 * (2 * A) ^ 2) / ((k : ℝ) + 1) ^ 2) ?_ ?_
    · have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
      simpa only [mul_one_div] using hp.mul_left (8 * (21504000 * (2 * A) ^ 2))
    · intro k
      by_cases hk : k₀ ≤ k
      · simp only [S_blk, hk, ↓reduceIte]
        obtain ⟨hk3, hX, _⟩ := hk₀_ge k hk
        have hTk : 2 ≤ T (Real.exp k) := (hX₀ (Real.exp k) hX).1
        have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have hlogk_gt1 : (1 : ℝ) < Real.log (k : ℝ) := by
          rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith [Real.exp_one_lt_d9]
        have hG_exp : ∀ u : ℝ, G k (Real.exp u) =
            ∑ ρ ∈ Z_hi k, (m ρ / ρ) * Complex.exp (Complex.I * (ρ.im : ℂ) * (u : ℂ)) :=
          fun u ↦ by simp [G, Real.log_exp]
        have hcont : Continuous (fun u : ℝ ↦ ‖G k (Real.exp u)‖ ^ 2) := by
          simp_rw [hG_exp]; fun_prop
        have hmarkov := logMeasure_markov_sq_exp_Ico (a := (k : ℝ)) (c := (Real.log (k : ℝ)) ^ 2)
          (by linarith) (by positivity) hcont.measurable.aemeasurable
          (hcont.intervalIntegrable (k : ℝ) ((k : ℝ) + 1))
        have hl2 := integral_norm_sq_oscillatorySum_le (Z_hi k) (fun ρ ↦ ρ.im) (fun ρ ↦ m ρ / ρ)
          (B := 2 * A) (by positivity) hk3 (k : ℝ)
          (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
          (fun n hn ↦ unit_hi_weight_bound hk3 (hbound _ hTk) hn)
        have hlog_ratio : (Real.log ((k : ℝ) + 2)) ^ 3 / ((Real.log (k : ℝ)) ^ 2) ^ 2 ≤ 8 := by
          rw [div_le_iff₀ (by positivity)]
          have hlog_k2 : Real.log ((k : ℝ) + 2) ≤ 2 * Real.log (k : ℝ) := by
            calc Real.log ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) ^ 2) :=
                  Real.log_le_log (by positivity) (by nlinarith)
              _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
          have hcube : (Real.log ((k : ℝ) + 2)) ^ 3 ≤ 8 * (Real.log (k : ℝ)) ^ 3 :=
            (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_k2 3).trans_eq (by ring)
          nlinarith [sq_nonneg (Real.log (k : ℝ))]
        refine hmarkov.trans (ENNReal.ofReal_le_ofReal ?_)
        simp_rw [hG_exp]
        calc
          (∫ u in (k : ℝ)..((k : ℝ) + 1),
              ‖∑ ρ ∈ Z_hi k, (m ρ / ρ) * Complex.exp (Complex.I * (ρ.im : ℂ) * (u : ℂ))‖ ^ 2) /
                ((Real.log (k : ℝ)) ^ 2) ^ 2
              ≤ (21504000 * (2 * A) ^ 2 / ((k : ℝ) + 1) ^ 2) *
                  ((Real.log ((k : ℝ) + 2)) ^ 3 / ((Real.log (k : ℝ)) ^ 2) ^ 2) :=
                (div_le_div_of_nonneg_right hl2 (by positivity)).trans_eq (by ring)
          _ ≤ 8 * (21504000 * (2 * A) ^ 2) / ((k : ℝ) + 1) ^ 2 :=
                (mul_le_mul_of_nonneg_left hlog_ratio (by positivity)).trans_eq (by ring)
      · simp [S_blk, hk]
  · refine Filter.eventually_atTop.mpr ⟨Real.exp k₀, fun x hx hxS ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hlogx_ge : (k₀ : ℝ) ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
    set k : ℕ := Nat.floor (Real.log x)
    have hk_ge : k₀ ≤ k := Nat.le_floor hlogx_ge
    obtain ⟨hk3, hX, hZ_eq⟩ := hk₀_ge k hk_ge
    have hk_le_logx : (k : ℝ) ≤ Real.log x :=
      Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) k₀])
    have hx_mem : x ∈ Set.Ico (Real.exp k) (Real.exp (k + 1)) :=
      ⟨by rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hk_le_logx,
       by rw [← Real.exp_log hx_pos]
          exact Real.exp_lt_exp.mpr (by exact_mod_cast Nat.lt_floor_add_one (Real.log x))⟩
    have happrox_x := hX₀ x (hX.trans hx_mem.1)
    have hTk : 2 ≤ T (Real.exp k) := (hX₀ (Real.exp k) hX).1
    have hhi_lt : ‖G k x‖ ≤ (Real.log (k : ℝ)) ^ 2 := le_of_not_ge fun hge ↦ hxS <|
      Set.mem_iUnion.mpr ⟨k, by
        simp only [S_blk, hk_ge, ↓reduceIte, Set.mem_ofPred_eq]; exact ⟨hx_mem, hge⟩⟩
    have hlogk_sq_le : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (Real.log x)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega)))
        (Real.log_le_log (by positivity) hk_le_logx) 2
    have hsplit_sum :
        ∑ ρ ∈ Z (T x), m ρ * (x : ℂ) ^ (ρ - 1 / 2) / ρ =
          (∑ ρ ∈ (Z (T (Real.exp k))).filter (fun ρ ↦ |ρ.im| ≤ (k : ℝ) ^ 2),
              m ρ * (x : ℂ) ^ (ρ - 1 / 2) / ρ) + G k x := by
      rw [hZ_eq x hx_mem, ← Finset.sum_filter_add_sum_filter_not (Z (T (Real.exp k)))
        (fun ρ ↦ |ρ.im| ≤ (k : ℝ) ^ 2)]
      congr 1
      have hfeq : (Z (T (Real.exp k))).filter (fun ρ ↦ ¬ |ρ.im| ≤ (k : ℝ) ^ 2) = Z_hi k := by
        ext ρ; simp [Z_hi, not_le]
      rw [hfeq]
      exact Finset.sum_congr rfl fun ρ hρ ↦ by
        rw [cpow_sub_half_eq_exp hx_pos (hre _ hTk ρ (Finset.mem_filter.mp hρ).1)]; ring
    have hsum_le :
        ‖∑ ρ ∈ Z (T x), m ρ * (x : ℂ) ^ (ρ - 1 / 2) / ρ‖ ≤
          (96 * A + 1) * (Real.log (Real.log x)) ^ 2 := by
      rw [hsplit_sum]
      have htri := (norm_add_le _ _).trans
        (add_le_add (norm_low_freq_sum_le hA hk3 hx_pos (hre _ hTk) (hbound _ hTk)) hhi_lt)
      nlinarith
    have hdiv_le :
        ‖ψ x / (Real.sqrt x : ℂ)‖ ≤ (C₀ + 96 * A + 1) * (Real.log (Real.log x)) ^ 2 := by
      have h1 : ψ x / (Real.sqrt x : ℂ) =
          (ψ x / (Real.sqrt x : ℂ) + ∑ ρ ∈ Z (T x), m ρ * (x : ℂ) ^ (ρ - 1 / 2) / ρ) -
            (∑ ρ ∈ Z (T x), m ρ * (x : ℂ) ^ (ρ - 1 / 2) / ρ) := by ring
      rw [h1]
      linarith [(norm_sub_le _ _).trans (add_le_add happrox_x.2 hsum_le)]
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos,
      div_le_iff₀ hsqrt_pos] at hdiv_le
    linarith

/-- Block-indexed version of Gallagher's finite-logarithmic-measure refinement: if for all
sufficiently large $k \in \mathbb{N}$ there exists a single truncation height $R \ge 2$ valid across
the entire logarithmic block $[e^k, e^{k + 1})$, then $\|\psi(x)\| \le C_1 \sqrt{x}\,
(\log\log x)^2$ outside a measurable set of finite logarithmic measure. -/
theorem exists_hasFiniteLogMeasure_norm_le_log_log_sq_of_block
    (ψ : ℝ → ℂ) (Z : ℝ → Finset ℂ) (m : ℂ → ℂ) (A C₀ : ℝ)
    (hre : ∀ R ≥ 2, ∀ ρ ∈ Z R, ρ.re = 1 / 2)
    (hbound : ∀ R ≥ 2, ∀ k : ℤ,
      ∑ ρ ∈ (Z R).filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1), ‖m ρ‖ ≤
        A * Real.log ((|k| : ℝ) + 2))
    (happrox : ∀ᶠ k : ℕ in Filter.atTop, ∃ R ≥ 2,
      ∀ x ∈ Set.Ico (Real.exp k) (Real.exp (k + 1)),
        ‖ψ x / (Real.sqrt x : ℂ) +
          ∑ ρ ∈ Z R, m ρ * (x : ℂ) ^ (ρ - 1 / 2) / ρ‖ ≤
            C₀ * (Real.log (Real.log x)) ^ 2) :
    ∃ S : Set ℝ, MeasurableSet S ∧ HasFiniteLogMeasure S ∧
      ∃ C₁ > 0, ∀ᶠ x in Filter.atTop, x ∉ S →
        ‖ψ x‖ ≤ C₁ * Real.sqrt x * (Real.log (Real.log x)) ^ 2 := by
  classical
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp happrox
  let T_blk : ℕ → ℝ := fun k ↦ if h : k₀ ≤ k then (hk₀ k h).choose else 2
  let T : ℝ → ℝ := fun x ↦ T_blk (Nat.floor (Real.log x))
  have hT_const : ∀ k : ℕ, ∀ x ∈ Set.Ico (Real.exp k) (Real.exp (k + 1)),
      T x = T_blk k := fun k x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx.1
    have h1 : (k : ℝ) ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx.1
    have h2 : Real.log x < (k : ℝ) + 1 := by
      simpa [Real.log_exp] using Real.log_lt_log hx_pos hx.2
    simp [T, (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) h1)).mpr ⟨h1, h2⟩]
  refine exists_hasFiniteLogMeasure_norm_le_log_log_sq ψ T Z m A C₀ hre hbound ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨0, fun k _ x hx ↦ by
      rw [hT_const k x hx, hT_const k (Real.exp k) ⟨le_rfl, Real.exp_lt_exp.mpr (by linarith)⟩]⟩
  · refine Filter.eventually_atTop.mpr ⟨Real.exp k₀, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hlogx : (k₀ : ℝ) ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
    set k : ℕ := Nat.floor (Real.log x)
    have hk : k₀ ≤ k := Nat.le_floor hlogx
    have hx_mem : x ∈ Set.Ico (Real.exp k) (Real.exp (k + 1)) :=
      ⟨by rw [← Real.exp_log hx_pos]
          exact Real.exp_le_exp.mpr (Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) k₀])),
       by rw [← Real.exp_log hx_pos]
          exact Real.exp_lt_exp.mpr (by exact_mod_cast Nat.lt_floor_add_one (Real.log x))⟩
    rw [hT_const k x hx_mem]; simp only [T_blk, hk, ↓reduceDIte]
    exact ⟨(hk₀ k hk).choose_spec.1, (hk₀ k hk).choose_spec.2 x hx_mem⟩

/-! ### Sharpness Counterexample Without Block Constancy -/

private lemma counterexample_lower_bound {x : ℝ} (hx : Real.exp (2 * Real.pi) ≤ x) :
    let γ_pt : ℕ → ℝ := fun n ↦
      (Int.ceil ((n : ℝ) * Real.log x / (2 * Real.pi)) : ℝ) * (2 * Real.pi / Real.log x)
    let N : ℕ := Nat.ceil (Real.exp (Real.exp x))
    (∀ n : ℕ, (n : ℝ) ≤ γ_pt n ∧ γ_pt n < (n : ℝ) + 1) ∧
    (Real.exp x - Real.log 2) / 2 ≤
      ‖∑ ρ ∈ (Finset.Icc 1 N).image (fun n ↦ (1 / 2 : ℂ) + (γ_pt n : ℂ) * Complex.I),
        (x : ℂ) ^ (ρ - 1 / 2) / ρ‖ := by
  classical
  intro γ_pt N
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : 2 * Real.pi ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hlogx
  have hγ_mem : ∀ n : ℕ, (n : ℝ) ≤ γ_pt n ∧ γ_pt n < (n : ℝ) + 1 := fun n ↦ by
    have hstep_pos : 0 < 2 * Real.pi / Real.log x := by positivity
    have hstep_le : 2 * Real.pi / Real.log x ≤ 1 := (div_le_one hlogx_pos).mpr hlogx
    have hmul : (n : ℝ) * Real.log x / (2 * Real.pi) * (2 * Real.pi / Real.log x) = (n : ℝ) := by
      field_simp
    exact ⟨hmul.symm ▸ mul_le_mul_of_nonneg_right (Int.le_ceil _) hstep_pos.le,
      by calc γ_pt n < ((n : ℝ) * Real.log x / (2 * Real.pi) + 1) * (2 * Real.pi / Real.log x) :=
              mul_lt_mul_of_pos_right (Int.ceil_lt_add_one _) hstep_pos
            _ = (n : ℝ) + 2 * Real.pi / Real.log x := by rw [add_mul, hmul, one_mul]
            _ ≤ (n : ℝ) + 1 := by linarith⟩
  refine ⟨hγ_mem, ?_⟩
  have hinj : Set.InjOn (fun n : ℕ ↦ (1 / 2 : ℂ) + (γ_pt n : ℂ) * Complex.I)
      (Finset.Icc 1 N : Set ℕ) := fun n₁ _ n₂ _ heq ↦ by
    have him := congr_arg Complex.im heq
    simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
      add_zero, zero_add] at him
    have hm1 : ⌊γ_pt n₁⌋ = (n₁ : ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact hγ_mem n₁)
    have hm2 : ⌊γ_pt n₂⌋ = (n₂ : ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact hγ_mem n₂)
    rw [him] at hm1; exact_mod_cast hm1.symm.trans hm2
  have hsum_eq :
      ∑ ρ ∈ (Finset.Icc 1 N).image (fun n ↦ (1 / 2 : ℂ) + (γ_pt n : ℂ) * Complex.I),
        (x : ℂ) ^ (ρ - 1 / 2) / ρ =
      ∑ n ∈ Finset.Icc 1 N, ((1 / 2 : ℂ) + (γ_pt n : ℂ) * Complex.I)⁻¹ := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [cpow_sub_half_eq_exp hx_pos (by simp),
      show ((1 / 2 : ℂ) + (γ_pt n : ℂ) * Complex.I).im = γ_pt n by simp]
    have harg : Complex.I * (γ_pt n : ℂ) * (Real.log x : ℂ) =
        (Int.ceil ((n : ℝ) * Real.log x / (2 * Real.pi)) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [γ_pt]; push_cast
      have hne : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogx_pos.ne'
      field_simp
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, one_div]
  have him_sum :
      (Real.exp x - Real.log 2) / 2 ≤
        -(∑ n ∈ Finset.Icc 1 N, ((1 / 2 : ℂ) + (γ_pt n : ℂ) * Complex.I)⁻¹).im := by
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) / 2 ≤
          -(((1 / 2 : ℂ) + (γ_pt n : ℂ) * Complex.I)⁻¹).im := fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hγ := hγ_mem n
      have hns : Complex.normSq ((1 / 2 : ℂ) + (γ_pt n : ℂ) * Complex.I) =
          1 / 4 + (γ_pt n) ^ 2 := by simp [Complex.normSq_apply]; ring
      rw [Complex.inv_im, hns]; simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im,
        zero_div, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, zero_add, neg_div, neg_neg]
      have hlog_step : Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
      have hfrac : (1 / ((n : ℝ) + 1)) / 2 ≤ γ_pt n / (1 / 4 + (γ_pt n) ^ 2) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have htelesc : ∀ M : ℕ, 1 ≤ M →
        ∑ n ∈ Finset.Icc 1 M, (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) =
          Real.log ((M : ℝ) + 2) - Real.log 2 := fun M hM ↦ by
      induction M with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; norm_num
        · rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih (by omega)]
          push_cast; rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]; ring
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
    have hN_log : Real.exp x ≤ Real.log ((N : ℝ) + 2) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
        (show Real.exp (Real.exp x) ≤ (N : ℝ) + 2 by linarith [Nat.le_ceil (Real.exp (Real.exp x))])
    calc (Real.exp x - Real.log 2) / 2 ≤ (Real.log ((N : ℝ) + 2) - Real.log 2) / 2 := by linarith
      _ = ∑ n ∈ Finset.Icc 1 N, (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) / 2 := by
            rw [← Finset.sum_div, htelesc N hN1]
      _ ≤ ∑ n ∈ Finset.Icc 1 N, -(((1 / 2 : ℂ) + (γ_pt n : ℂ) * Complex.I)⁻¹).im :=
            Finset.sum_le_sum hterm
  rw [hsum_eq]
  linarith [Complex.abs_im_le_norm (∑ n ∈ Finset.Icc 1 N,
    ((1 / 2 : ℂ) + (γ_pt n : ℂ) * Complex.I)⁻¹), neg_le_abs
    (∑ n ∈ Finset.Icc 1 N, ((1 / 2 : ℂ) + (γ_pt n : ℂ) * Complex.I)⁻¹).im]

/-- Sharpness witness for `AnalyticNumberTheory.exists_hasFiniteLogMeasure_norm_le_log_log_sq`:
without the block-constancy hypothesis on `x ↦ Z (T x)` over $[e^k, e^{k + 1})$, the critical-line,
unit-interval density, and explicit-formula approximation hypotheses do not imply any bound
$\|\psi(x)\| \le C_1 \sqrt{x}\,(\log\log x)^2$ outside a set of finite logarithmic measure. -/
theorem not_exists_hasFiniteLogMeasure_without_block_const :
    ∃ (ψ : ℝ → ℂ) (T : ℝ → ℝ) (Z : ℝ → Finset ℂ) (m : ℂ → ℂ) (A C₀ : ℝ),
      (∀ R ≥ 2, ∀ ρ ∈ Z R, ρ.re = 1 / 2) ∧
      (∀ R ≥ 2, ∀ k : ℤ,
        ∑ ρ ∈ (Z R).filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1), ‖m ρ‖ ≤
          A * Real.log ((|k| : ℝ) + 2)) ∧
      (∀ᶠ x in Filter.atTop, 2 ≤ T x ∧
        ‖ψ x / (Real.sqrt x : ℂ) +
          ∑ ρ ∈ Z (T x), m ρ * (x : ℂ) ^ (ρ - 1 / 2) / ρ‖ ≤
            C₀ * (Real.log (Real.log x)) ^ 2) ∧
      ¬ ∃ S : Set ℝ, MeasurableSet S ∧ HasFiniteLogMeasure S ∧
          ∃ C₁ > 0, ∀ᶠ x in Filter.atTop, x ∉ S →
            ‖ψ x‖ ≤ C₁ * Real.sqrt x * (Real.log (Real.log x)) ^ 2 := by
  classical
  let γ_pt : ℝ → ℕ → ℝ := fun R n ↦
    (Int.ceil ((n : ℝ) * Real.log R / (2 * Real.pi)) : ℝ) * (2 * Real.pi / Real.log R)
  let Z : ℝ → Finset ℂ := fun R ↦
    if Real.exp (2 * Real.pi) ≤ R then
      (Finset.Icc 1 (Nat.ceil (Real.exp (Real.exp R)))).image
        (fun n ↦ (1 / 2 : ℂ) + (γ_pt R n : ℂ) * Complex.I)
    else ∅
  let ψ : ℝ → ℂ := fun x ↦ -(Real.sqrt x : ℂ) * ∑ ρ ∈ Z x, (x : ℂ) ^ (ρ - 1 / 2) / ρ
  refine ⟨ψ, id, Z, fun _ ↦ 1, 2, 1, ?_, ?_, ?_, ?_⟩
  · intro R _ ρ hρ
    by_cases hR : Real.exp (2 * Real.pi) ≤ R
    · simp only [Z, hR, ↓reduceIte, Finset.mem_image] at hρ; obtain ⟨n, _, rfl⟩ := hρ; simp
    · simp [Z, hR] at hρ
  · intro R _ k
    have hlog2 : (1 : ℝ) ≤ 2 * Real.log ((|k| : ℝ) + 2) := by
      have h1 : Real.log 4 ≤ 2 * Real.log (|(k : ℝ)| + 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (by norm_num) (by linarith [abs_nonneg (k : ℝ)])) (by norm_num)
      linarith [one_lt_log_four]
    by_cases hR : Real.exp (2 * Real.pi) ≤ R
    · have hγ := (counterexample_lower_bound hR).1
      have hcard : ((Z R).filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun ρ₁ hρ₁ ρ₂ hρ₂ ↦ ?_
        simp only [Z, hR, ↓reduceIte, Finset.mem_filter, Finset.mem_image] at hρ₁ hρ₂
        obtain ⟨⟨n₁, _, rfl⟩, hk₁⟩ := hρ₁; obtain ⟨⟨n₂, _, rfl⟩, hk₂⟩ := hρ₂
        simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_im,
          Complex.one_im, zero_div, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one,
          add_zero, zero_add] at hk₁ hk₂
        have hf1 := Int.floor_eq_iff.mpr hk₁
        have hf2 := Int.floor_eq_iff.mpr hk₂
        have hm1 : ⌊γ_pt R n₁⌋ = (n₁ : ℤ) := Int.floor_eq_iff.mpr (by simpa using hγ n₁)
        have hm2 : ⌊γ_pt R n₂⌋ = (n₂ : ℤ) := Int.floor_eq_iff.mpr (by simpa using hγ n₂)
        have hn_eq : n₁ = n₂ := by omega
        subst hn_eq; rfl
      calc
        ∑ ρ ∈ (Z R).filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1), ‖(1 : ℂ)‖
            = (((Z R).filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard
        _ ≤ 2 * Real.log ((|k| : ℝ) + 2) := hlog2
    · simp only [Z, hR, ↓reduceIte, Finset.filter_empty, Finset.sum_empty]; linarith
  · refine Filter.eventually_atTop.mpr ⟨2, fun x hx ↦ ⟨hx, ?_⟩⟩
    have hsqrt_ne : (Real.sqrt x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
    have hcancel : ψ x / (Real.sqrt x : ℂ) + ∑ ρ ∈ Z x, 1 * (x : ℂ) ^ (ρ - 1 / 2) / ρ = 0 := by
      simp only [ψ, one_mul, neg_mul, neg_div, mul_div_cancel_left₀ _ hsqrt_ne, neg_add_cancel]
    rw [id_eq, hcancel, norm_zero]; positivity
  · rintro ⟨S, _, hS_fin, C₁, hC₁, hEv⟩
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hEv
    set X₁ : ℝ := max (max X₀ (Real.exp (2 * Real.pi))) (54 * C₁ + 6)
    have hsub_S : Set.Ici X₁ ⊆ S := fun x hx ↦ by
      rw [Set.mem_Ici] at hx; by_contra hxS
      have hxX₀ : X₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
      have hx2pi : Real.exp (2 * Real.pi) ≤ x :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
      have hx_big : 54 * C₁ + 6 ≤ x := le_trans (le_max_right _ _) hx
      have hlo := (counterexample_lower_bound hx2pi).2
      have hψ_lo : Real.sqrt x * (Real.exp x - Real.log 2) / 2 ≤ ‖ψ x‖ := by
        simp only [ψ, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg x), Z, hx2pi, ↓reduceIte]
        nlinarith [Real.sqrt_nonneg x]
      have hlogx_le : Real.log x ≤ x := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
      have hll_le : Real.log (Real.log x) ≤ x := by
        have hpos : 0 < Real.log x := Real.log_pos (by linarith)
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hll_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
          (show Real.exp 1 ≤ x by linarith [Real.exp_one_lt_d9]))
      have hexp_cube : x ^ 3 / 27 ≤ Real.exp x := by
        have h2 := pow_le_pow_left₀ (by linarith)
          (show x / 3 ≤ Real.exp (x / 3) by linarith [Real.add_one_le_exp (x / 3)]) 3
        rw [← Real.exp_natCast_mul, show (3 : ℕ) * (x / 3) = x by push_cast; ring] at h2
        linarith [show (x / 3) ^ 3 = x ^ 3 / 27 by ring]
      have hlog2_le : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
      have hcontra : C₁ * (Real.log (Real.log x)) ^ 2 < (Real.exp x - Real.log 2) / 2 := by
        have hsq : (Real.log (Real.log x)) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hll_nn hll_le 2
        nlinarith [sq_nonneg x]
      nlinarith [hX₀ x hxX₀ hxS, Real.sqrt_pos.mpr (show 0 < x by linarith)]
    exact not_hasFiniteLogMeasure_Ici X₁ (hS_fin.mono hsub_S)

end AnalyticNumberTheory

