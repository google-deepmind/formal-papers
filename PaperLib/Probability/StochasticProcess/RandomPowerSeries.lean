/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Independence.BorelCantelli
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
import PaperLib.Probability.Process.RyllNardzewski
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Random Power Series, Ryll–Nardzewski Natural Boundary, and Exponential Integral Deviation

This module develops probabilistic infrastructure for random complex power series with
independent coefficients and exponential deviation bounds for parameter-averaged
tail-exponential processes:

1. **Random power series and unit convergence radius**
   (`ProbabilityTheory.randomPowerSeries`,
   `ProbabilityTheory.ae_hasConvergenceRadius_one_of_iIndepFun`):
   a random formal power series `∑ a_j(ω) X^j` with independent measurable coefficients
   having uniformly bounded first moments `∫ ‖a_j‖ ≤ γ` and nontrivial anti-concentration
   `liminf_j sup_t P(‖a_j - t‖ < ε) < 1` has convergence radius `1` almost surely.
2. **Almost-sure natural boundary**
   (`ProbabilityTheory.ae_hasNaturalBoundary_of_iIndepFun`,
   `ProbabilityTheory.exists_hasNaturalBoundary_and_not_hasNaturalBoundary`): combining the
   Ryll–Nardzewski dichotomy (`ProbabilityTheory.ryllNardzewski_naturalBoundary`) with unit
   convergence radius and Lévy anti-concentration, the unit circle is almost surely a natural
   boundary under standard Lean axioms, paired with positive and negative witnesses.
3. **Exponential integral deviation** (`ProbabilityTheory.integrable_exp_mul_integral_of_tail_le`,
   `ProbabilityTheory.measureReal_lt_integral_le_of_tail_le`): if a jointly measurable
   process `Y : Σ → Ω → ℝ` satisfies `sup_σ P(Y σ > t) ≤ A exp (-a t)` for `A ≥ 1`, `a > 0`,
   `t > 0`, then `Ȳ(ω) = ∫ σ, Y σ ω ∂ν` satisfies `E[exp (λ Ȳ)] ≤ 3 A` (`0 < λ ≤ a / 2`)
   and `P(Ȳ > t) ≤ 3 A exp (-a t / 2)` for all `t : ℝ`.

## Main declarations

* `ProbabilityTheory.randomPowerSeries`,
  `ProbabilityTheory.rademacherCoeff`,
  `ProbabilityTheory.rademacherMeasure`,
  `ProbabilityTheory.ae_hasConvergenceRadius_one_of_iIndepFun`,
  `ProbabilityTheory.exists_iIndepFun_ae_hasConvergenceRadius_one`
* `ProbabilityTheory.ae_hasNaturalBoundary_of_iIndepFun`,
  `ProbabilityTheory.exists_hasNaturalBoundary_and_not_hasNaturalBoundary`
* `ProbabilityTheory.integrable_exp_mul_integral_of_tail_le`,
  `ProbabilityTheory.measureReal_lt_integral_le_of_tail_le`

## References

* Stamatis Dostoglou, Petros Valettas, *On the clustering of Pad\'e zeros and poles of random
  power series*, arXiv:2401.11532 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal PowerSeries

namespace ProbabilityTheory

/-! ### 1. Random power series and convergence radius `1` -/

section RandomSeries

/-- A random formal power series `∑ j, a j ω * X ^ j` associated with a coefficient process
`a : ℕ → Ω → R`. -/
@[expose]
noncomputable def randomPowerSeries {R : Type*} {Ω : Type*}
    (a : ℕ → Ω → R) (ω : Ω) : R⟦X⟧ :=
  PowerSeries.mk fun j ↦ a j ω

/-- Definitional unfolding of `ProbabilityTheory.randomPowerSeries`. -/
theorem randomPowerSeries_def {R : Type*} {Ω : Type*}
    (a : ℕ → Ω → R) (ω : Ω) :
    randomPowerSeries a ω = PowerSeries.mk fun j ↦ a j ω :=
  rfl

/-- Coefficient extraction for `ProbabilityTheory.randomPowerSeries`. -/
@[simp]
theorem coeff_randomPowerSeries {R : Type*} [Semiring R] {Ω : Type*}
    (a : ℕ → Ω → R) (ω : Ω) (j : ℕ) :
    PowerSeries.coeff j (randomPowerSeries a ω) = a j ω :=
  PowerSeries.coeff_mk j _

/-- The random power series of zero coefficients is zero. -/
@[simp]
theorem randomPowerSeries_zero {R : Type*} [Semiring R] {Ω : Type*} (ω : Ω) :
    randomPowerSeries (fun (_ : ℕ) (_ : Ω) ↦ (0 : R)) ω = 0 := by
  ext j; simp

/-- Pointwise addition of coefficient processes commutes with `randomPowerSeries`. -/
@[simp]
theorem randomPowerSeries_add {R : Type*} [Semiring R] {Ω : Type*}
    (a b : ℕ → Ω → R) (ω : Ω) :
    randomPowerSeries (fun j ω' ↦ a j ω' + b j ω') ω =
      randomPowerSeries a ω + randomPowerSeries b ω := by
  ext j; simp

/-- Pointwise subtraction of coefficient processes commutes with `randomPowerSeries`. -/
@[simp]
theorem randomPowerSeries_sub {R : Type*} [Ring R] {Ω : Type*}
    (a b : ℕ → Ω → R) (ω : Ω) :
    randomPowerSeries (fun j ω' ↦ a j ω' - b j ω') ω =
      randomPowerSeries a ω - randomPowerSeries b ω := by
  ext j; simp

private lemma iIndepSet_preimage_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a : ℕ → Ω → ℂ} (hIndep : iIndepFun a μ)
    (hMeas : ∀ j, Measurable (a j)) {s : ℕ → Set ℂ} (hs : ∀ j, MeasurableSet (s j)) :
    iIndepSet (fun j ↦ a j ⁻¹' s j) μ :=
  (iIndepSet_iff_meas_biInter fun j ↦ (hMeas j) (hs j)).mpr fun S ↦
    hIndep.measure_inter_preimage_eq_mul S fun j _ ↦ hs j

private lemma frequently_lt_measureReal_of_liminf_levy_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℕ → Ω → ℂ} (hMeas : ∀ j, Measurable (a j))
    {ε : ℝ} (hAnti : liminf (fun j ↦ ⨆ t : ℂ, μ.real {ω | ‖a j ω - t‖ < ε}) atTop < 1)
    (b : ℕ → ℂ) :
    ∃ c < (1 : ℝ), ∃ᶠ j in atTop, 1 - c < μ.real {ω | ε ≤ ‖a j ω - b j‖} := by
  obtain ⟨c, hτc, hc1⟩ := exists_between hAnti
  have hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun j ↦ ⨆ t : ℂ, μ.real {ω | ‖a j ω - t‖ < ε}) :=
    isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) fun _ ↦ ciSup_le fun _ ↦ measureReal_le_one
  refine ⟨c, hc1, (frequently_lt_of_liminf_lt hcob hτc).mono fun j hj_freq ↦ ?_⟩
  have hmeas_lt : MeasurableSet {ω | ‖a j ω - b j‖ < ε} :=
    measurableSet_lt ((hMeas j).sub_const (b j)).norm measurable_const
  have hcompl : {ω | ε ≤ ‖a j ω - b j‖} = {ω | ‖a j ω - b j‖ < ε}ᶜ := by ext ω; simp [not_lt]
  have hprob : μ.real {ω | ε ≤ ‖a j ω - b j‖} = 1 - μ.real {ω | ‖a j ω - b j‖ < ε} := by
    rw [hcompl, probReal_compl_eq_one_sub hmeas_lt]
  have hle_sup : μ.real {ω | ‖a j ω - b j‖ < ε} ≤
      ⨆ t : ℂ, μ.real {ω | ‖a j ω - t‖ < ε} :=
    le_ciSup (f := fun t : ℂ ↦ μ.real {ω | ‖a j ω - t‖ < ε})
      ⟨1, by rintro _ ⟨t, rfl⟩; exact measureReal_le_one⟩ (b j)
  linarith

private lemma not_summable_tail_of_liminf_levy_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℕ → Ω → ℂ} (hMeas : ∀ j, Measurable (a j))
    {ε : ℝ} (hAnti : liminf (fun j ↦ ⨆ t : ℂ, μ.real {ω | ‖a j ω - t‖ < ε}) atTop < 1)
    (b : ℕ → ℂ) :
    ¬ Summable fun j ↦ μ.real {ω | ε ≤ ‖a j ω - b j‖} := by
  obtain ⟨c, hc1, hfreq⟩ := frequently_lt_measureReal_of_liminf_levy_lt_one hMeas hAnti b
  intro hsum
  obtain ⟨j, hj_lt, hj_gt⟩ :=
    ((hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (sub_pos.mpr hc1))).and_frequently
      hfreq).exists
  linarith

private lemma ae_summable_of_uniform_first_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℕ → Ω → ℂ} {γ : ℝ}
    (hInt : ∀ j, Integrable (fun ω ↦ ‖a j ω‖) μ ∧ ∫ ω, ‖a j ω‖ ∂μ ≤ γ) :
    ∀ᵐ ω ∂μ, ∀ z : ℂ, ‖z‖ < 1 → Summable fun j ↦ a j ω * z ^ j := by
  have hδ : ∀ δ : {q : ℚ // 0 < q}, ∀ᵐ ω ∂μ, ∀ᶠ j in atTop,
      ‖a j ω‖ ≤ (1 + (δ.val : ℝ)) ^ j := by
    intro ⟨δ, hδ_pos⟩
    set r : ℝ := 1 + (δ : ℝ)
    have hr1 : 1 < r := by have : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ_pos; linarith
    have hr0 : 0 < r := zero_lt_one.trans hr1
    set E : ℕ → Set Ω := fun j ↦ {ω | r ^ j < ‖a j ω‖}
    have hsumE : Summable fun j ↦ μ.real (E j) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun j ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr1)).mul_left γ)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all μ fun ω ↦ norm_nonneg (a j ω)) (hInt j).1 (r ^ j)
      have hdiv : μ.real {ω | r ^ j ≤ ‖a j ω‖} ≤ γ / r ^ j := by
        rw [le_div_iff₀ (pow_pos hr0 j), mul_comm]; exact hmarkov.trans (hInt j).2
      exact (measureReal_mono (show E j ⊆ {ω | r ^ j ≤ ‖a j ω‖} from
          fun ω hω ↦ le_of_lt (show r ^ j < ‖a j ω‖ from hω))
        (measure_ne_top μ _)).trans (hdiv.trans_eq (by rw [div_eq_mul_inv, inv_pow]))
    filter_upwards [compl_mem_ae_iff.mpr
      (measure_limsup_eq_zero_of_summable_measureReal hsumE)] with ω hω
    have hnf : ¬ ∃ᶠ j in atTop, ω ∈ E j := by
      rw [Set.mem_compl_iff, Filter.limsup_eq_iInf_iSup_of_nat] at hω
      simpa [mem_iInf, mem_iSup, Filter.frequently_atTop] using hω
    exact (not_frequently.mp hnf).mono fun j hj ↦ not_lt.mp hj
  filter_upwards [ae_all_iff.mpr hδ] with ω hω z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact (summable_nat_add_iff 1).mp (by simp [summable_zero])
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    obtain ⟨q, hq1, hqz⟩ := exists_rat_btwn ((one_lt_inv₀ hnorm_pos).mpr hz)
    have hq_nn : 0 ≤ (q : ℝ) * ‖z‖ :=
      mul_nonneg (by exact_mod_cast (zero_lt_one.trans hq1).le) hnorm_pos.le
    refine Summable.of_norm_bounded_eventually_nat (g := fun j ↦ ((q : ℝ) * ‖z‖) ^ j)
      (summable_geometric_of_lt_one hq_nn
        ((mul_lt_mul_of_pos_right hqz hnorm_pos).trans_eq (inv_mul_cancel₀ hnorm_pos.ne'))) ?_
    filter_upwards [hω ⟨q - 1, sub_pos.mpr (by exact_mod_cast hq1)⟩] with j hj
    rw [norm_mul, norm_pow, mul_pow, show (1 : ℝ) + ((q - 1 : ℚ) : ℝ) = (q : ℝ) by push_cast; ring]
      at *
    exact mul_le_mul_of_nonneg_right hj (by positivity)

/-- **Unit convergence radius of random power series**: if `a : ℕ → Ω → ℂ` is a sequence of
independent measurable random variables with uniformly bounded first moments
`∫ ‖a j‖ ∂μ ≤ γ` and nontrivial Lévy anti-concentration
`liminf_j sup_t μ.real {ω | ‖a j ω - t‖ < ε} < 1` for some `ε > 0`, then
`randomPowerSeries a ω` has convergence radius `1` almost surely. -/
theorem ae_hasConvergenceRadius_one_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℕ → Ω → ℂ} {γ : ℝ}
    (hIndep : iIndepFun a μ) (hMeas : ∀ j, Measurable (a j))
    (hInt : ∀ j, Integrable (fun ω ↦ ‖a j ω‖) μ ∧ ∫ ω, ‖a j ω‖ ∂μ ≤ γ)
    (hAnti : ∃ ε > 0,
      liminf (fun j ↦ ⨆ t : ℂ, μ.real {ω | ‖a j ω - t‖ < ε}) atTop < 1) :
    ∀ᵐ ω ∂μ, (randomPowerSeries a ω).HasConvergenceRadius 1 := by
  obtain ⟨ε, hε_pos, hlim_lt⟩ := hAnti
  have hlower := ae_summable_of_uniform_first_moment hInt
  set F : ℕ → Set Ω := fun j ↦ a j ⁻¹' {z : ℂ | ε ≤ ‖z‖}
  have hF_meas : ∀ j, MeasurableSet (F j) := fun j ↦
    (hMeas j) (measurableSet_le measurable_const measurable_norm)
  have hF_indep : iIndepSet F μ := iIndepSet_preimage_of_iIndepFun hIndep hMeas
    fun _ ↦ measurableSet_le measurable_const measurable_norm
  have hnot_sum : ¬ Summable fun j ↦ μ.real (F j) := by
    simpa [F, sub_zero] using not_summable_tail_of_liminf_levy_lt_one hMeas hlim_lt 0
  have hlimsup : μ (limsup F atTop) = 1 := measure_limsup_eq_one hF_meas hF_indep
    ((tsum_measure_eq_top_iff_not_summable_measureReal F).mpr hnot_sum)
  have hlim_meas : MeasurableSet (limsup F atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ hF_meas j
  have hupper : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, ε ≤ ‖a j ω‖ := by
    filter_upwards [compl_mem_ae_iff.mpr ((prob_compl_eq_zero_iff hlim_meas).mpr hlimsup)]
      with ω hω
    have hω' : ω ∈ limsup F atTop := Classical.byContradiction fun h ↦ hω h
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω'
    simpa [F, mem_iInf, mem_iSup, Filter.frequently_atTop] using hω'
  filter_upwards [hlower, hupper] with ω hω_low hω_up
  rw [PowerSeries.hasConvergenceRadius_def]
  refine ⟨zero_lt_one, fun z hz ↦ by simpa [coeff_randomPowerSeries] using hω_low z hz,
    fun z hz hsum ↦ ?_⟩
  have htend : Tendsto (fun j ↦ ‖a j ω * z ^ j‖) atTop (𝓝 0) := by
    have hs : Summable fun j ↦ a j ω * z ^ j := by simpa [coeff_randomPowerSeries] using hsum
    simpa using hs.tendsto_atTop_zero.norm
  obtain ⟨j, hj_lt, hj_ge⟩ :=
    ((htend.eventually (gt_mem_nhds hε_pos)).and_frequently hω_up).exists
  have hge : ε ≤ ‖a j ω * z ^ j‖ := by
    rw [norm_mul, norm_pow]
    exact hj_ge.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz.le))
  linarith

/-- Symmetric Rademacher coefficient sequence on `ℕ → Bool`. -/
noncomputable def rademacherCoeff (j : ℕ) (ω : ℕ → Bool) : ℂ :=
  if ω j then 1 else -1

/-- Infinite fair Bernoulli product probability measure on `ℕ → Bool`. -/
noncomputable def rademacherMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

instance instIsProbabilityMeasureRademacherMeasure : IsProbabilityMeasure rademacherMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

private lemma rademacherCoeff_iIndepFun : iIndepFun rademacherCoeff rademacherMeasure :=
  (iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)).comp
    (fun _ (b : Bool) ↦ if b then (1 : ℂ) else -1) fun _ ↦ measurable_of_countable _

private lemma rademacherCoeff_measurable (j : ℕ) : Measurable (rademacherCoeff j) :=
  (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℂ) else -1)).comp
    (measurable_pi_apply j)

private lemma rademacherCoeff_first_moment (j : ℕ) :
    Integrable (fun ω ↦ ‖rademacherCoeff j ω‖) rademacherMeasure ∧
      ∫ ω, ‖rademacherCoeff j ω‖ ∂rademacherMeasure ≤ 1 := by
  have hnorm : (fun ω ↦ ‖rademacherCoeff j ω‖) = fun _ ↦ (1 : ℝ) := by
    ext ω; simp [rademacherCoeff]; split_ifs <;> simp
  rw [hnorm]; exact ⟨integrable_const 1, by simp⟩

private lemma rademacherCoeff_antiConcentration :
    ∃ ε > 0, liminf (fun j ↦ ⨆ t : ℂ, rademacherMeasure.real
      {ω | ‖rademacherCoeff j ω - t‖ < ε}) atTop < 1 := by
  refine ⟨1, zero_lt_one, ?_⟩
  have hle : ∀ j : ℕ, ⨆ t : ℂ,
      rademacherMeasure.real {ω | ‖rademacherCoeff j ω - t‖ < 1} ≤ (1 / 2 : ℝ) := by
    intro j; refine ciSup_le fun t ↦ ?_
    have hdisj : ¬ (‖(1 : ℂ) - t‖ < 1 ∧ ‖(-1 : ℂ) - t‖ < 1) := fun ⟨h1, h2⟩ ↦ by
      have htri : ‖(1 : ℂ) - (-1 : ℂ)‖ ≤ ‖(1 : ℂ) - t‖ + ‖(-1 : ℂ) - t‖ := by
        simpa [sub_sub_sub_cancel_right] using norm_sub_le ((1 : ℂ) - t) ((-1 : ℂ) - t)
      have htwo : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by norm_num
      linarith
    have hmap : rademacherMeasure.map (fun ω : ℕ → Bool ↦ ω j) =
        bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := Measure.infinitePi_map_eval _ j
    have hval (b : Bool) : rademacherMeasure.real {ω : ℕ → Bool | ω j = b} = 1 / 2 := by
      have hpre : {ω : ℕ → Bool | ω j = b} = (fun ω : ℕ → Bool ↦ ω j) ⁻¹' {b} := rfl
      rw [measureReal_def, hpre, ← Measure.map_apply (measurable_pi_apply j)
        (measurableSet_singleton b), hmap]
      cases b
      · simp; norm_num
      · simp
    by_cases h1 : ‖(1 : ℂ) - t‖ < 1
    · refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans_eq (hval true)
      cases hωj : ω j
      · exact absurd (by simpa [rademacherCoeff, hωj] using hω) fun h2 ↦ hdisj ⟨h1, h2⟩
      · simp [hωj]
    · refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans_eq (hval false)
      cases hωj : ω j
      · simp [hωj]
      · exact absurd (by simpa [rademacherCoeff, hωj] using hω) h1
  have hbd : IsBoundedUnder (· ≥ ·) atTop (fun j : ℕ ↦
      ⨆ t : ℂ, rademacherMeasure.real {ω | ‖rademacherCoeff j ω - t‖ < 1}) :=
    ⟨0, by simp only [Filter.eventually_map]; exact Eventually.of_forall fun _ ↦
      Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
  linarith [liminf_le_of_frequently_le (Eventually.of_forall hle).frequently hbd]

/-- **Non-vacuity witness for unit convergence radius**: the Rademacher random power series on
`ℕ → Bool` under `rademacherMeasure` satisfies all hypotheses of
`ae_hasConvergenceRadius_one_of_iIndepFun` and has convergence radius `1` almost surely. -/
theorem exists_iIndepFun_ae_hasConvergenceRadius_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (a : ℕ → Ω → ℂ), iIndepFun a μ ∧ (∀ j, Measurable (a j)) ∧
      (∀ j, Integrable (fun ω ↦ ‖a j ω‖) μ ∧ ∫ ω, ‖a j ω‖ ∂μ ≤ 1) ∧
      (∃ ε > 0,
        liminf (fun j ↦ ⨆ t : ℂ, μ.real {ω | ‖a j ω - t‖ < ε}) atTop < 1) ∧
      ∀ᵐ ω ∂μ, (randomPowerSeries a ω).HasConvergenceRadius 1 :=
  ⟨ℕ → Bool, inferInstance, rademacherMeasure, inferInstance, rademacherCoeff,
    rademacherCoeff_iIndepFun, rademacherCoeff_measurable, rademacherCoeff_first_moment,
    rademacherCoeff_antiConcentration,
    ae_hasConvergenceRadius_one_of_iIndepFun rademacherCoeff_iIndepFun
      rademacherCoeff_measurable rademacherCoeff_first_moment rademacherCoeff_antiConcentration⟩

end RandomSeries

/-! ### 2. Almost-sure natural boundary -/

section RyllNardzewski

/-- **Almost-sure natural boundary**: any independent random power series satisfying the
hypotheses of `ae_hasConvergenceRadius_one_of_iIndepFun` has the unit circle as a natural
boundary almost surely. -/
theorem ae_hasNaturalBoundary_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℕ → Ω → ℂ} {γ : ℝ} (hIndep : iIndepFun a μ) (hMeas : ∀ j, Measurable (a j))
    (hInt : ∀ j, Integrable (fun ω ↦ ‖a j ω‖) μ ∧ ∫ ω, ‖a j ω‖ ∂μ ≤ γ)
    (hAnti : ∃ ε > 0,
      liminf (fun j ↦ ⨆ t : ℂ, μ.real {ω | ‖a j ω - t‖ < ε}) atTop < 1) :
    ∀ᵐ ω ∂μ, (randomPowerSeries a ω).HasNaturalBoundary := by
  have hRad := ae_hasConvergenceRadius_one_of_iIndepFun hIndep hMeas hInt hAnti
  by_contra hNotNB
  obtain ⟨g, hg⟩ := ryllNardzewski_naturalBoundary hIndep hMeas hRad hNotNB
  obtain ⟨ε, hε_pos, hlim_lt⟩ := hAnti
  obtain ⟨c, hc1, hfreq⟩ := frequently_lt_measureReal_of_liminf_levy_lt_one
    hMeas hlim_lt fun j ↦ PowerSeries.coeff j g
  set E : ℕ → Set Ω := fun j ↦ {ω | ε ≤ ‖a j ω - PowerSeries.coeff j g‖}
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦
    measurableSet_le measurable_const ((hMeas j).sub_const _).norm
  have hsub : limsup E atTop ⊆ {ω | ¬ (1 : ℝ≥0∞) < (randomPowerSeries a ω - g).radius} := by
    intro ω hω_lim hgt
    have hrestr := PowerSeries.isRestricted_of_lt_radius (r := (1 : ℝ)) (by simpa using hgt)
    rw [PowerSeries.isRestricted_iff'] at hrestr
    have htend : Tendsto (fun j ↦ ‖a j ω - PowerSeries.coeff j g‖) atTop (𝓝 0) := by
      simpa [coeff_randomPowerSeries] using hrestr
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω_lim
    have hfreq_ω : ∃ᶠ j in atTop, ε ≤ ‖a j ω - PowerSeries.coeff j g‖ := by
      simpa [E, mem_iInf, mem_iSup, Filter.frequently_atTop] using hω_lim
    obtain ⟨j, hj1, hj2⟩ := ((htend.eventually (gt_mem_nhds hε_pos)).and_frequently hfreq_ω).exists
    linarith
  have htend_limsup :
      Tendsto (fun N : ℕ ↦ μ (⋃ j ≥ N, E j)) atTop (𝓝 (μ (limsup E atTop))) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    refine tendsto_measure_iInter_atTop (fun N ↦ (MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas j).nullMeasurableSet)
      (fun _ _ h ↦ Set.iUnion_mono fun j ↦ Set.iUnion_mono' fun hj ↦ ⟨h.trans hj, Subset.rfl⟩)
      ⟨0, measure_ne_top μ _⟩
  rw [measure_mono_null hsub (ae_iff.mp hg)] at htend_limsup
  have htend_real : Tendsto (fun N : ℕ ↦ (μ (⋃ j ≥ N, E j)).toReal) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top |>.tendsto.comp htend_limsup).congr
      fun _ ↦ rfl
  have htend_E : Tendsto (fun j ↦ μ.real (E j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_real
      (fun _ ↦ measureReal_nonneg) fun j ↦ ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (Set.subset_iUnion₂_of_subset j (le_refl j) Subset.rfl))
  obtain ⟨j, hj1, hj2⟩ :=
    ((htend_E.eventually (gt_mem_nhds (sub_pos.mpr hc1))).and_frequently hfreq).exists
  linarith

/-- Positive and negative natural-boundary witnesses under standard Lean axioms: Mahler's
lacunary series has a natural boundary while the geometric series does not. -/
theorem exists_hasNaturalBoundary_and_not_hasNaturalBoundary :
    (∃ f : ℂ⟦X⟧, f.HasConvergenceRadius 1 ∧ f.HasNaturalBoundary) ∧
      (∃ g : ℂ⟦X⟧, g.HasConvergenceRadius 1 ∧ ¬ g.HasNaturalBoundary) :=
  ⟨⟨PowerSeries.mahlerSeries, PowerSeries.hasConvergenceRadius_mahlerSeries,
      PowerSeries.hasNaturalBoundary_mahlerSeries⟩,
    ⟨PowerSeries.geomSeries, PowerSeries.hasConvergenceRadius_geomSeries,
      PowerSeries.not_hasNaturalBoundary_geomSeries⟩⟩

end RyllNardzewski

/-! ### 3. Exponential integral deviation for averaged processes -/

section ExponentialDeviation

private lemma lintegral_ofReal_exp_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {A a lam : ℝ} (hA : 0 ≤ A) (hlam0 : 0 < lam) (hlama : lam ≤ a / 2)
    (htail : ∀ t > 0, μ.real {ω | t < X ω} ≤ A * Real.exp (-a * t)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂μ ≤ ENNReal.ofReal (1 + A) := by
  let u : Ω → ℝ := fun ω ↦ max (X ω) 0
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ (f := u)
    (ae_of_all μ fun ω ↦ le_max_right (X ω) 0) (hX.max measurable_const).aemeasurable
    (g := fun t ↦ lam * Real.exp (lam * t))
    (fun t _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 t)
    (ae_of_all _ fun t ↦ by positivity)
  have hint_eq : ∀ ω, ENNReal.ofReal (Real.exp (lam * u ω)) =
      1 + ENNReal.ofReal (∫ t in (0 : ℝ)..u ω, lam * Real.exp (lam * t)) := fun ω ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u ω)
      (fun t _ ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).exp)
      ((by fun_prop : Continuous fun s ↦ lam * Real.exp (lam * s)).intervalIntegrable 0 (u ω))
    simp only [mul_zero, Real.exp_zero] at hftc
    rw [hftc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam0.le (le_max_right _ _))))]
    congr 1; ring
  have hle_u : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * u ω)) ∂μ :=
    lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam0.le))
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * u ω)) ∂μ =
      1 + ∫⁻ t in Set.Ioi 0, μ {ω | t < X ω} * ENNReal.ofReal (lam * Real.exp (lam * t)) := by
    simp_rw [hint_eq]
    rw [lintegral_add_left measurable_const, lintegral_one, measure_univ, hlayer]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [show {ω | t < u ω} = {ω | t < X ω} from Set.ext fun ω ↦ by
      simp only [Set.mem_ofPred_eq, u, lt_max_iff]
      exact ⟨fun h ↦ h.resolve_right (not_lt_of_gt ht), Or.inl⟩]
  have hlam_sub : lam - a < 0 := by linarith
  have hbound_Ioi : ∫⁻ t in Set.Ioi 0,
      μ {ω | t < X ω} * ENNReal.ofReal (lam * Real.exp (lam * t)) ≤ ENNReal.ofReal A := by
    calc ∫⁻ t in Set.Ioi 0, μ {ω | t < X ω} * ENNReal.ofReal (lam * Real.exp (lam * t))
        ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (A * lam * Real.exp ((lam - a) * t)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
            ← ENNReal.ofReal_mul measureReal_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          calc μ.real {ω | t < X ω} * (lam * Real.exp (lam * t))
              ≤ (A * Real.exp (-a * t)) * (lam * Real.exp (lam * t)) :=
                mul_le_mul_of_nonneg_right (htail t ht) (by positivity)
            _ = A * lam * Real.exp ((lam - a) * t) := by
                rw [mul_assoc, mul_left_comm (Real.exp (-a * t)), ← Real.exp_add, ← mul_assoc]
                congr 2; ring
      _ = ENNReal.ofReal (∫ t in Set.Ioi 0, A * lam * Real.exp ((lam - a) * t)) :=
          (ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi hlam_sub 0).const_mul _)
            (ae_of_all _ fun t ↦ by positivity)).symm
      _ ≤ ENNReal.ofReal A := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_exp_mul_Ioi hlam_sub 0, mul_zero, Real.exp_zero]
          have hneg : 0 < a - lam := by linarith
          calc A * lam * (-1 / (lam - a))
              = A * (lam / (a - lam)) := by
                have hne1 : lam - a ≠ 0 := hlam_sub.ne; have hne2 : a - lam ≠ 0 := hneg.ne'
                field_simp [hne1, hne2]; ring
            _ ≤ A * 1 := mul_le_mul_of_nonneg_left ((div_le_one hneg).mpr (by linarith)) hA
            _ = A := mul_one A
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂μ
      ≤ 1 + ∫⁻ t in Set.Ioi 0,
          μ {ω | t < X ω} * ENNReal.ofReal (lam * Real.exp (lam * t)) := hle_u.trans_eq h1
    _ ≤ 1 + ENNReal.ofReal A := by gcongr
    _ = ENNReal.ofReal (1 + A) := by rw [← ENNReal.ofReal_one, ENNReal.ofReal_add zero_le_one hA]

/-- **Exponential integral deviation bound (moment form)**: if a jointly measurable process
`Y : S → Ω → ℝ` on probability spaces `(S, ν)` and `(Ω, μ)` has integrable fibres
`σ ↦ Y σ ω` and satisfies uniform exponential tails
`μ.real {ω | t < Y σ ω} ≤ A * exp (-a * t)` with `1 ≤ A` and `0 < a`, then for every
`0 < lam ≤ a / 2`, `exp (lam * ∫ σ, Y σ ω ∂ν)` is `μ`-integrable with integral at most `3 * A`.
-/
theorem integrable_exp_mul_integral_of_tail_le {S Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω]
    {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : S → Ω → ℝ} (hY : Measurable (Function.uncurry Y))
    (hInt : ∀ ω, Integrable (fun σ ↦ Y σ ω) ν)
    {A a : ℝ} (hA : 1 ≤ A)
    (htail : ∀ σ, ∀ t > 0, μ.real {ω | t < Y σ ω} ≤ A * Real.exp (-a * t))
    {lam : ℝ} (hlam0 : 0 < lam) (hlama : lam ≤ a / 2) :
    Integrable (fun ω ↦ Real.exp (lam * ∫ σ, Y σ ω ∂ν)) μ ∧
      ∫ ω, Real.exp (lam * ∫ σ, Y σ ω ∂ν) ∂μ ≤ 3 * A := by
  have hA0 : 0 ≤ A := by linarith
  have hY_meas : Measurable (fun p : S × Ω ↦ ENNReal.ofReal (Real.exp (lam * Y p.1 p.2))) :=
    ENNReal.measurable_ofReal.comp ((hY.const_mul lam).exp)
  have htonelli : ∫⁻ ω, ∫⁻ σ, ENNReal.ofReal (Real.exp (lam * Y σ ω)) ∂ν ∂μ ≤
      ENNReal.ofReal (1 + A) := by
    rw [← lintegral_prod_symm' _ hY_meas, lintegral_prod _ hY_meas.aemeasurable]
    calc ∫⁻ σ, ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Y σ ω)) ∂μ ∂ν
        ≤ ∫⁻ _ : S, ENNReal.ofReal (1 + A) ∂ν :=
          lintegral_mono fun σ ↦ lintegral_ofReal_exp_mul_le
            (hY.comp (measurable_const.prodMk measurable_id)) hA0 hlam0 hlama (htail σ)
      _ = ENNReal.ofReal (1 + A) := by simp
  have hae_fin : ∀ᵐ ω ∂μ, ∫⁻ σ, ENNReal.ofReal (Real.exp (lam * Y σ ω)) ∂ν < ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_left' hY_meas)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htonelli)
  have hexp_sm : StronglyMeasurable (fun ω ↦ Real.exp (lam * ∫ σ, Y σ ω ∂ν)) :=
    (Real.continuous_exp.comp (continuous_const_mul lam)).comp_stronglyMeasurable
      hY.stronglyMeasurable.integral_prod_left
  have hae_le : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp (lam * ∫ σ, Y σ ω ∂ν)) ≤
      ∫⁻ σ, ENNReal.ofReal (Real.exp (lam * Y σ ω)) ∂ν := by
    filter_upwards [hae_fin] with ω hω_fin
    have hσ_int : Integrable (fun σ ↦ Real.exp (lam * Y σ ω)) ν := by
      refine ⟨((hY.comp (measurable_id.prodMk
        measurable_const)).const_mul lam).exp.aestronglyMeasurable, ?_⟩
      change ∫⁻ σ, ‖Real.exp (lam * Y σ ω)‖ₑ ∂ν < ⊤
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using hω_fin
    have hjensen : Real.exp (lam * ∫ σ, Y σ ω ∂ν) ≤ ∫ σ, Real.exp (lam * Y σ ω) ∂ν := by
      rw [← integral_const_mul lam fun σ ↦ Y σ ω]
      exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all ν fun _ ↦ Set.mem_univ _) ((hInt ω).const_mul lam) hσ_int
    calc ENNReal.ofReal (Real.exp (lam * ∫ σ, Y σ ω ∂ν))
        ≤ ENNReal.ofReal (∫ σ, Real.exp (lam * Y σ ω) ∂ν) := ENNReal.ofReal_le_ofReal hjensen
      _ = ∫⁻ σ, ENNReal.ofReal (Real.exp (lam * Y σ ω)) ∂ν :=
          ofReal_integral_eq_lintegral_ofReal hσ_int (ae_of_all ν fun _ ↦ (Real.exp_pos _).le)
  have hlintegral_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ∫ σ, Y σ ω ∂ν)) ∂μ ≤
      ENNReal.ofReal (3 * A) :=
    (lintegral_mono_ae hae_le).trans (htonelli.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hint_exp : Integrable (fun ω ↦ Real.exp (lam * ∫ σ, Y σ ω ∂ν)) μ := by
    refine ⟨hexp_sm.aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖Real.exp (lam * ∫ σ, Y σ ω ∂ν)‖ₑ ∂μ < ⊤
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using
      lt_of_le_of_lt hlintegral_le ENNReal.ofReal_lt_top
  refine ⟨hint_exp, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ fun _ ↦ (Real.exp_pos _).le)
    hexp_sm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlintegral_le).trans_eq
    (ENNReal.toReal_ofReal (by linarith))

/-- **Exponential integral deviation bound (tail probability form)**: under the hypotheses of
`integrable_exp_mul_integral_of_tail_le`, for every `t : ℝ`,
`μ.real {ω | t < ∫ σ, Y σ ω ∂ν} ≤ 3 * A * Real.exp (-a * t / 2)`. -/
theorem measureReal_lt_integral_le_of_tail_le {S Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω]
    {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : S → Ω → ℝ} (hY : Measurable (Function.uncurry Y))
    (hInt : ∀ ω, Integrable (fun σ ↦ Y σ ω) ν)
    {A a : ℝ} (hA : 1 ≤ A) (ha : 0 < a)
    (htail : ∀ σ, ∀ t > 0, μ.real {ω | t < Y σ ω} ≤ A * Real.exp (-a * t))
    (t : ℝ) :
    μ.real {ω | t < ∫ σ, Y σ ω ∂ν} ≤ 3 * A * Real.exp (-a * t / 2) := by
  have ⟨hint, hbound⟩ :=
    integrable_exp_mul_integral_of_tail_le hY hInt hA htail (half_pos ha) le_rfl
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun ω ↦ (Real.exp_pos _).le) hint (Real.exp (a / 2 * t))
  have hsub : {ω | t < ∫ σ, Y σ ω ∂ν} ⊆
      {ω | Real.exp (a / 2 * t) ≤ Real.exp (a / 2 * ∫ σ, Y σ ω ∂ν)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le (half_pos ha).le)
  have hle_exp : Real.exp (a / 2 * t) * μ.real {ω | t < ∫ σ, Y σ ω ∂ν} ≤ 3 * A :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _))
      (Real.exp_pos _).le).trans (hmarkov.trans hbound)
  rw [← le_div_iff₀' (Real.exp_pos (a / 2 * t))] at hle_exp
  calc μ.real {ω | t < ∫ σ, Y σ ω ∂ν}
      ≤ 3 * A / Real.exp (a / 2 * t) := hle_exp
    _ = 3 * A * Real.exp (-a * t / 2) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring

end ExponentialDeviation

end ProbabilityTheory
