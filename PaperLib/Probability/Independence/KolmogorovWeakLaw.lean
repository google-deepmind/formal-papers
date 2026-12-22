module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance

public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Kolmogorov's Necessary and Sufficient Weak Law of Large Numbers

This module formalizes Kolmogorov's 1928 necessary-and-sufficient Weak Law of Large Numbers for
real-valued i.i.d. random variables via real-variable truncation, Chebyshev's inequality,
product-space symmetrization, and Ottaviani's maximal inequality (without characteristic
functions):

1. **Kolmogorov weak mean (`ProbabilityTheory.HasWeakMean`)**:
   `P.real {ω | (n : ℝ) < |X ω|} * n → 0` and `∫ ω in {ω | |X ω| ≤ M}, X ω ∂P → m`, with
   continuous-threshold tail equivalence, `Set.Icc (-M) M` equivalence, `IdentDistrib`/`HasLaw`
   invariance, and `Integrable.hasWeakMean`.
2. **Convergence-in-probability equivalences**: strict/non-strict deviation limits and
   `MeasureTheory.TendstoInMeasure`.
3. **Sufficiency (pairwise i.i.d.)** and **Necessity (mutually i.i.d.)**:
   `ProbabilityTheory.tendsto_average_in_prob_iff_kolmogorov` and specializations for `HasLaw`,
   `Measure.infinitePi`, and Khinchin's `L¹` WLLN.
4. **Active witnesses**: the Rademacher law on `Measure.infinitePi` satisfying `HasWeakMean id 0`
   and a dyadic tail-heavy probability law violating `HasWeakMean id m` for every `m : ℝ`.

## Main declarations

* `ProbabilityTheory.HasWeakMean`, `ProbabilityTheory.hasWeakMean_def`,
  `ProbabilityTheory.hasWeakMean_iff`, `ProbabilityTheory.hasWeakMean_iff_real_tail`,
  `ProbabilityTheory.hasWeakMean_iff_Icc`, `ProbabilityTheory.HasWeakMean.congr_identDistrib`,
  `ProbabilityTheory.hasWeakMean_iff_hasLaw`, `ProbabilityTheory.Integrable.hasWeakMean`.
* `ProbabilityTheory.tendsto_measureReal_abs_lt_iff_le`,
  `ProbabilityTheory.tendstoInMeasure_const_iff_measureReal_abs_lt`.
* `ProbabilityTheory.tendsto_average_in_prob_of_hasWeakMean`,
  `ProbabilityTheory.hasWeakMean_of_tendsto_average_in_prob`,
  `ProbabilityTheory.tendsto_average_in_prob_iff_hasWeakMean`,
  `ProbabilityTheory.tendsto_average_in_prob_iff_kolmogorov`,
  `ProbabilityTheory.tendstoInMeasure_average_iff_hasWeakMean`,
  `ProbabilityTheory.tendsto_average_in_prob_iff_kolmogorov_of_hasLaw`,
  `ProbabilityTheory.tendsto_average_in_prob_infinitePi_iff_kolmogorov`,
  `ProbabilityTheory.tendsto_average_in_prob_of_integrable`.
* `ProbabilityTheory.hasWeakMean_rademacherMeasure`,
  `ProbabilityTheory.kolmogorovTailFailureWitness`,
  `ProbabilityTheory.not_hasWeakMean_kolmogorovTailFailureWitness`.

## References

* John E. Gray, Andrew Vogt, *The Mean: Axiomatics, Generalizations, Applications*,
  arXiv:1210.3908 (2012) (source licensed under CC-PDDC).
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Kolmogorov's Weak Mean Predicate -/

section HasWeakMean

/-- A real random variable `X` under measure `P` has **Kolmogorov weak mean** `m : ℝ` if
`P.real {ω | (n : ℝ) < |X ω|} * n → 0` as `n → ∞` and
`∫ ω in {ω | |X ω| ≤ M}, X ω ∂P → m` as `M → ∞`. -/
def HasWeakMean {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (m : ℝ)
    (P : Measure Ω := by volume_tac) : Prop :=
  Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X ω|} * n) atTop (𝓝 0) ∧
    Tendsto (fun M : ℝ ↦ ∫ ω in {ω | |X ω| ≤ M}, X ω ∂P) atTop (𝓝 m)

/-- Definitional unfolding of `ProbabilityTheory.HasWeakMean`. -/
theorem hasWeakMean_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (m : ℝ) (P : Measure Ω) :
    HasWeakMean X m P =
      (Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X ω|} * n) atTop (𝓝 0) ∧
        Tendsto (fun M : ℝ ↦ ∫ ω in {ω | |X ω| ≤ M}, X ω ∂P) atTop (𝓝 m)) := by rfl

/-- Logical equivalence characterizing `ProbabilityTheory.HasWeakMean`. -/
@[simp, grind =]
theorem hasWeakMean_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {m : ℝ} {P : Measure Ω} :
    HasWeakMean X m P ↔
      Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X ω|} * n) atTop (𝓝 0) ∧
        Tendsto (fun M : ℝ ↦ ∫ ω in {ω | |X ω| ≤ M}, X ω ∂P) atTop (𝓝 m) := by rfl

/-- Tail-decay projection from `ProbabilityTheory.HasWeakMean`. -/
theorem HasWeakMean.tail_tendsto {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {m : ℝ}
    {P : Measure Ω} (h : HasWeakMean X m P) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X ω|} * n) atTop (𝓝 0) := h.1

/-- Truncated-expectation limit projection from `ProbabilityTheory.HasWeakMean`. -/
theorem HasWeakMean.truncated_mean_tendsto {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {m : ℝ}
    {P : Measure Ω} (h : HasWeakMean X m P) :
    Tendsto (fun M : ℝ ↦ ∫ ω in {ω | |X ω| ≤ M}, X ω ∂P) atTop (𝓝 m) := h.2

/-- Discrete vs. continuous-threshold equivalence for `n * P.real {ω | n < |X ω|} → 0`. -/
theorem tendsto_nat_mul_measureReal_gt_iff_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X ω|}) atTop (𝓝 0) ↔
      Tendsto (fun M : ℝ ↦ M * P.real {ω | M < |X ω|}) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp tendsto_natCast_atTop_atTop⟩
  have htail : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X ω|}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_mul_of_one_le_left measureReal_nonneg (by exact_mod_cast hn)
  have hsum : Tendsto (fun M : ℝ ↦ (⌊M⌋₊ : ℝ) * P.real {ω | (⌊M⌋₊ : ℝ) < |X ω|} +
      P.real {ω | (⌊M⌋₊ : ℝ) < |X ω|}) atTop (𝓝 0) := by
    simpa using (h.comp tendsto_nat_floor_atTop).add (htail.comp tendsto_nat_floor_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM; positivity) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  have hsub : {ω | M < |X ω|} ⊆ {ω | (⌊M⌋₊ : ℝ) < |X ω|} :=
    fun _ hω ↦ (Nat.floor_le hM).trans_lt hω
  calc M * P.real {ω | M < |X ω|}
      ≤ ((⌊M⌋₊ : ℝ) + 1) * P.real {ω | (⌊M⌋₊ : ℝ) < |X ω|} :=
        mul_le_mul (Nat.lt_floor_add_one M).le (measureReal_mono hsub) measureReal_nonneg
          (by positivity)
    _ = _ := by ring

/-- Characterization of `HasWeakMean` using the continuous tail limit `M * P.real {M < |X|} → 0`. -/
theorem hasWeakMean_iff_real_tail {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {m : ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] :
    HasWeakMean X m P ↔
      Tendsto (fun M : ℝ ↦ M * P.real {ω | M < |X ω|}) atTop (𝓝 0) ∧
        Tendsto (fun M : ℝ ↦ ∫ ω in {ω | |X ω| ≤ M}, X ω ∂P) atTop (𝓝 m) := by
  simp_rw [hasWeakMean_iff, ← tendsto_nat_mul_measureReal_gt_iff_real P X, mul_comm]

/-- Characterization of `HasWeakMean` rewriting `{ω | |X ω| ≤ M}` as `X ⁻¹' Set.Icc (-M) M`. -/
theorem hasWeakMean_iff_Icc {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {m : ℝ} {P : Measure Ω} :
    HasWeakMean X m P ↔
      Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X ω|} * n) atTop (𝓝 0) ∧
        Tendsto (fun M : ℝ ↦ ∫ ω in X ⁻¹' Set.Icc (-M) M, X ω ∂P) atTop (𝓝 m) := by
  have hset (M : ℝ) : {ω | |X ω| ≤ M} = X ⁻¹' Set.Icc (-M) M := by ext ω; simp [abs_le]
  simp_rw [hasWeakMean_iff, hset]

/-- Law invariance of `ProbabilityTheory.HasWeakMean` along `ProbabilityTheory.IdentDistrib`. -/
theorem HasWeakMean.congr_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} {m : ℝ}
    (hXY : IdentDistrib X Y P Q) (hX : HasWeakMean X m P) : HasWeakMean Y m Q := by
  have htail_eq (n : ℕ) : Q.real {ω' | (n : ℝ) < |Y ω'|} = P.real {ω | (n : ℝ) < |X ω|} := by
    simpa only [measureReal_def, Set.preimage_ofPred_eq] using congrArg ENNReal.toReal
      (hXY.symm.measure_mem_eq (isOpen_lt continuous_const continuous_abs).measurableSet)
  have hint_eq (M : ℝ) :
      ∫ ω' in {ω' | |Y ω'| ≤ M}, Y ω' ∂Q = ∫ ω in {ω | |X ω| ≤ M}, X ω ∂P := by
    rw [show {ω | |X ω| ≤ M} = X ⁻¹' Set.Icc (-M) M from by ext ω; simp [abs_le],
      show {ω' | |Y ω'| ≤ M} = Y ⁻¹' Set.Icc (-M) M from by ext ω'; simp [abs_le],
      ← integral_indicator₀ (hXY.aemeasurable_fst.nullMeasurable measurableSet_Icc),
      ← integral_indicator₀ (hXY.aemeasurable_snd.nullMeasurable measurableSet_Icc)]
    have hmeas_ind : Measurable ((Set.Icc (-M) M).indicator (fun x : ℝ ↦ x)) :=
      measurable_id.indicator measurableSet_Icc
    have heq := (hXY.symm.comp hmeas_ind).integral_eq
    simpa only [Set.indicator, Function.comp_apply, Set.mem_preimage] using heq
  exact ⟨hX.1.congr fun n ↦ by rw [htail_eq n], hX.2.congr fun M ↦ by rw [hint_eq M]⟩

/-- Symmetric equivalence of `ProbabilityTheory.HasWeakMean` under `IdentDistrib`. -/
theorem hasWeakMean_iff_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} {m : ℝ}
    (hXY : IdentDistrib X Y P Q) : HasWeakMean X m P ↔ HasWeakMean Y m Q :=
  ⟨fun h ↦ h.congr_identDistrib hXY, fun h ↦ h.congr_identDistrib hXY.symm⟩

/-- Transfer of `ProbabilityTheory.HasWeakMean` between a random variable `X` and `id` on `μ`. -/
theorem hasWeakMean_iff_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {X : Ω → ℝ} {m : ℝ} (hX : HasLaw X μ P) : HasWeakMean X m P ↔ HasWeakMean id m μ :=
  hasWeakMean_iff_identDistrib (hX.identDistrib (HasLaw.id (μ := μ)))

/-- Every integrable real random variable on a finite measure space has Kolmogorov weak mean equal
to its expectation `∫ ω, X ω ∂P`. -/
theorem _root_.MeasureTheory.Integrable.hasWeakMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) :
    HasWeakMean X (∫ ω, X ω ∂P) P := by
  have hmeas : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hs_gt (n : ℕ) : NullMeasurableSet {ω | (n : ℝ) < |X ω|} P :=
    hmeas.nullMeasurable (isOpen_lt continuous_const continuous_abs).measurableSet
  have hs_le (M : ℝ) : NullMeasurableSet {ω | |X ω| ≤ M} P := by
    rw [show {ω | |X ω| ≤ M} = X ⁻¹' Set.Icc (-M) M from by ext ω; simp [abs_le]]
    exact hmeas.nullMeasurable measurableSet_Icc
  refine ⟨?_, ?_⟩
  · have hle (n : ℕ) : P.real {ω | (n : ℝ) < |X ω|} * n ≤
        ∫ ω, {ω | (n : ℝ) < |X ω|}.indicator (fun ω ↦ |X ω|) ω ∂P := by
      rw [← smul_eq_mul, ← setIntegral_const (n : ℝ), ← integral_indicator₀ (hs_gt n)]
      exact integral_mono ((integrable_const (n : ℝ)).indicator₀ (hs_gt n))
        (hX.abs.indicator₀ (hs_gt n)) fun ω ↦ by
          by_cases hω : (n : ℝ) < |X ω| <;> simp [hω, le_of_lt]
    have hlim : Tendsto (fun n : ℕ ↦
        ∫ ω, {ω | (n : ℝ) < |X ω|}.indicator (fun ω ↦ |X ω|) ω ∂P) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ |X ω|)
        (fun n ↦ hX.abs.aestronglyMeasurable.indicator₀ (hs_gt n)) hX.abs
        (fun n ↦ Eventually.of_forall fun ω ↦ by by_cases hω : (n : ℝ) < |X ω| <;> simp [hω])
        (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt |X ω|
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnot : ¬ (n : ℝ) < |X ω| := not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hn))
      simp [hnot]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg n)) hle
  · have h_ind_eq : (fun M : ℝ ↦ ∫ ω in {ω | |X ω| ≤ M}, X ω ∂P) =
        fun M : ℝ ↦ ∫ ω, {ω | |X ω| ≤ M}.indicator X ω ∂P :=
      funext fun M ↦ (integral_indicator₀ (hs_le M)).symm
    rw [h_ind_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ |X ω|)
      (Eventually.of_forall fun M ↦ hX.aestronglyMeasurable.indicator₀ (hs_le M))
      (Eventually.of_forall fun M ↦ Eventually.of_forall fun ω ↦ by
        by_cases hω : |X ω| ≤ M <;> simp [hω]) hX.abs
      (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop |X ω|] with M hM; simp [Set.indicator, hM]

end HasWeakMean

/-! ### 2. Convergence-in-Probability Equivalences -/

section ConvergenceInProbability

/-- Equivalence between strict (`ε < |f n ω - m|`) and non-strict (`ε ≤ |f n ω - m|`)
convergence in probability to a constant `m : ℝ`. -/
theorem tendsto_measureReal_abs_lt_iff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (f : ℕ → Ω → ℝ) (m : ℝ) :
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε < |f n ω - m|}) atTop (𝓝 0)) ↔
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |f n ω - m|}) atTop (𝓝 0)) :=
  ⟨fun h ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ε / 2) (half_pos hε)) (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono
      fun _ hω ↦ (half_lt_self hε).trans_le hω,
    fun h ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono
      fun _ (hω : ε < |f n _ - m|) ↦ le_of_lt hω⟩

/-- Equivalence between Mathlib's `MeasureTheory.TendstoInMeasure` toward `m : ℝ` and
the strict real-measure deviation criterion `∀ ε > 0, P.real {ω | ε < |f n ω - m|} → 0`. -/
theorem tendstoInMeasure_const_iff_measureReal_abs_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (f : ℕ → Ω → ℝ) (m : ℝ) :
    TendstoInMeasure P f atTop (fun _ ↦ m) ↔
      ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε < |f n ω - m|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; simp only [Real.norm_eq_abs]
  exact (tendsto_measureReal_abs_lt_iff_le f m).symm

end ConvergenceInProbability

/-! ### 3. Sufficiency of Kolmogorov's Conditions -/

section Sufficiency

private lemma setIntegral_abs_le_eq_truncClosedBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) (M : ℝ) :
    ∫ ω in {ω | |X ω| ≤ M}, X ω ∂P = ∫ ω, truncClosedBall M (X ω) ∂P := by
  have hs : NullMeasurableSet {ω | |X ω| ≤ M} P := by
    rw [show {ω | |X ω| ≤ M} = X ⁻¹' Set.Icc (-M) M from by ext ω; simp [abs_le]]
    exact hX.nullMeasurable measurableSet_Icc
  rw [← integral_indicator₀ hs]
  congr 1; ext ω; by_cases hω : |X ω| ≤ M <;> simp [hω]

private lemma tendsto_div_nat_integral_truncClosedBall_sq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (htail : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X ω|} * n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∫ ω, (truncClosedBall (n : ℝ) (X ω)) ^ 2 ∂P) / n) atTop (𝓝 0) := by
  have hsq_le (n : ℕ) : ∫ ω, (truncClosedBall (n : ℝ) (X ω)) ^ 2 ∂P ≤
      2 * ∑ k ∈ Finset.range n, P.real {ω | (k : ℝ) < |X ω|} * ((k : ℝ) + 1) := by
    let g : Ω → ℝ := fun ω ↦ |truncClosedBall (n : ℝ) (X ω)|
    have hg_meas : AEMeasurable g P := continuous_abs.measurable.comp_aemeasurable
      ((measurable_truncClosedBall (n : ℝ)).comp_aemeasurable hX)
    have hg_sq_int : Integrable (fun ω ↦ g ω ^ 2) P := by
      simpa [g, sq_abs] using (memLp_truncClosedBall_comp hX (n : ℝ) 2).integrable_sq
    have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul P
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hg_meas zero_lt_two
    have hlhs : ∫⁻ ω, ENNReal.ofReal (g ω ^ (2 : ℝ)) ∂P =
        ENNReal.ofReal (∫ ω, (truncClosedBall (n : ℝ) (X ω)) ^ 2 ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (by simpa [Real.rpow_two] using hg_sq_int)
        (Eventually.of_forall fun ω ↦ by positivity)]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [g, sq_abs])
    have hrhs_set : ∫⁻ t in Ioi (0 : ℝ), P {ω | t < g ω} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
        ∫⁻ t in Ioc (0 : ℝ) n, P {ω | t < g ω} * ENNReal.ofReal t := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      congr 1; ext t; by_cases ht0 : 0 < t
      · by_cases htn : t ≤ n
        · simp [ht0, htn, show (2 : ℝ) - 1 = 1 by norm_num]
        · have hemp : {ω | t < g ω} = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
            have hle : g ω ≤ n := by
              simpa [g, Real.norm_eq_abs] using norm_truncClosedBall_le (Nat.cast_nonneg n) (X ω)
            exact hle.trans (not_le.mp htn).le
          simp [ht0, htn, hemp]
      · simp [ht0]
    have hcov : Ioc (0 : ℝ) (n : ℝ) ⊆ ⋃ k ∈ Finset.range n, Ioc (k : ℝ) ((k : ℝ) + 1) := by
      intro t ⟨ht0, htn⟩
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ioc, exists_prop]
      have hcp : 1 ≤ ⌈t⌉₊ := Nat.ceil_pos.mpr ht0
      have hcl : ⌈t⌉₊ ≤ n := Nat.ceil_le.mpr htn
      refine ⟨⌈t⌉₊ - 1, by omega, lt_of_not_ge fun hle ↦ by have := Nat.ceil_le.mpr hle; omega, ?_⟩
      have hc : (((⌈t⌉₊ - 1 : ℕ) : ℝ) + 1) = (⌈t⌉₊ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hcp
      exact hc ▸ Nat.le_ceil t
    have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) fun k ↦ Ioc (k : ℝ) ((k : ℝ) + 1) :=
      fun i _ j _ hij ↦ (lt_or_gt_of_ne hij).elim
        (fun h ↦ Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦
          not_lt_of_ge h1 (lt_of_le_of_lt (by exact_mod_cast h) h2))
        (fun h ↦ Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨_, h2⟩ ↦
          not_lt_of_ge h2 (lt_of_le_of_lt (by exact_mod_cast h) h1))
    have hpiece (k : ℕ) : ∫⁻ t in Ioc (k : ℝ) ((k : ℝ) + 1), P {ω | t < g ω} * ENNReal.ofReal t ≤
        P {ω | (k : ℝ) < |X ω|} * ENNReal.ofReal ((k : ℝ) + 1) := by
      have hsub_t (t : ℝ) (hkt : (k : ℝ) < t) : {ω | t < g ω} ⊆ {ω | (k : ℝ) < |X ω|} := by
        intro ω (hω : t < g ω)
        have hlt : (k : ℝ) < g ω := hkt.trans hω
        by_cases hx : |X ω| ≤ n
        · dsimp [g] at hlt; rwa [truncClosedBall_of_le (show ‖X ω‖ ≤ n from hx)] at hlt
        · dsimp [g] at hlt
          rw [truncClosedBall_of_lt (show (n : ℝ) < ‖X ω‖ from not_le.mp hx), abs_zero] at hlt
          exact absurd hlt (not_lt.mpr (Nat.cast_nonneg k))
      calc ∫⁻ t in Ioc (k : ℝ) ((k : ℝ) + 1), P {ω | t < g ω} * ENNReal.ofReal t
          ≤ ∫⁻ _ in Ioc (k : ℝ) ((k : ℝ) + 1),
              P {ω | (k : ℝ) < |X ω|} * ENNReal.ofReal ((k : ℝ) + 1) :=
            setLIntegral_mono' measurableSet_Ioc fun t ⟨hkt, htk1⟩ ↦
              mul_le_mul (measure_mono (hsub_t t hkt))
                (ENNReal.ofReal_le_ofReal htk1) bot_le bot_le
        _ = P {ω | (k : ℝ) < |X ω|} * ENNReal.ofReal ((k : ℝ) + 1) := by
            rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one,
              mul_one]
    have h_en : ENNReal.ofReal (∫ ω, (truncClosedBall (n : ℝ) (X ω)) ^ 2 ∂P) ≤
        ENNReal.ofReal
          (2 * ∑ k ∈ Finset.range n, P.real {ω | (k : ℝ) < |X ω|} * ((k : ℝ) + 1)) := by
      rw [← hlhs, hlayer, hrhs_set]
      calc ENNReal.ofReal 2 * ∫⁻ t in Ioc (0 : ℝ) n, P {ω | t < g ω} * ENNReal.ofReal t
          ≤ ENNReal.ofReal 2 * ∫⁻ t in ⋃ k ∈ Finset.range n, Ioc (k : ℝ) ((k : ℝ) + 1),
              P {ω | t < g ω} * ENNReal.ofReal t := by gcongr
        _ = ENNReal.ofReal 2 * ∑ k ∈ Finset.range n,
              ∫⁻ t in Ioc (k : ℝ) ((k : ℝ) + 1), P {ω | t < g ω} * ENNReal.ofReal t := by
            rw [lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc]
        _ ≤ ENNReal.ofReal 2 * ∑ k ∈ Finset.range n,
              P {ω | (k : ℝ) < |X ω|} * ENNReal.ofReal ((k : ℝ) + 1) := by
            gcongr with k _; exact hpiece k
        _ = ENNReal.ofReal
              (2 * ∑ k ∈ Finset.range n, P.real {ω | (k : ℝ) < |X ω|} * ((k : ℝ) + 1)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              mul_nonneg measureReal_nonneg (by positivity)]
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top P _)]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg measureReal_nonneg (by positivity)))).mp h_en
  have htail_0 : Tendsto (fun k : ℕ ↦ P.real {ω | (k : ℝ) < |X ω|}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact le_mul_of_one_le_right measureReal_nonneg (by exact_mod_cast hk)
  have hces : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, P.real {ω | (k : ℝ) < |X ω|} * ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have hterm : Tendsto (fun k : ℕ ↦ P.real {ω | (k : ℝ) < |X ω|} * ((k : ℝ) + 1))
        atTop (𝓝 0) := by simpa [mul_add, mul_one] using htail.add htail_0
    simpa using hterm.cesaro.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hces
    (fun n ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg n)) fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · calc (∫ ω, (truncClosedBall (n : ℝ) (X ω)) ^ 2 ∂P) / n
        ≤ (2 * ∑ k ∈ Finset.range n, P.real {ω | (k : ℝ) < |X ω|} * ((k : ℝ) + 1)) / n :=
          div_le_div_of_nonneg_right (hsq_le n) (Nat.cast_nonneg n)
      _ = _ := by ring

private lemma tendsto_truncated_average_sub_mean_in_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (htail : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X 0 ω|} * n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |(∑ i ∈ Finset.range n, truncClosedBall (n : ℝ) (X i ω)) / n -
        ∫ ω', truncClosedBall (n : ℝ) (X 0 ω') ∂P|}) atTop (𝓝 0) := by
  let Y : ℕ → ℕ → Ω → ℝ := fun n i ω ↦ truncClosedBall (n : ℝ) (X i ω)
  let Z : ℕ → Ω → ℝ := fun n ω ↦ (∑ i ∈ Finset.range n, Y n i ω) / n
  have hY_Lp (n i : ℕ) : MemLp (Y n i) 2 P :=
    memLp_truncClosedBall_comp (hident i).aemeasurable_fst (n : ℝ) 2
  have hY_ident (n i : ℕ) : IdentDistrib (Y n i) (Y n 0) P P :=
    (hident i).comp (measurable_truncClosedBall (n : ℝ))
  have hZ_Lp (n : ℕ) : MemLp (Z n) 2 P := by
    rw [show Z n = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y n i by
      ext ω; simp [Z, div_eq_inv_mul]]
    exact (memLp_finsetSum' (Finset.range n) fun i _ ↦ hY_Lp n i).const_smul (n : ℝ)⁻¹
  have hZ_mean {n : ℕ} (hn : n ≠ 0) : ∫ ω, Z n ω ∂P = ∫ ω', Y n 0 ω' ∂P := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [Z, integral_div]
    rw [integral_finsetSum _ fun i _ ↦ (hY_Lp n i).integrable one_le_two,
      Finset.sum_congr rfl fun i _ ↦ (hY_ident n i).integral_eq, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hn0]
  have hZ_var {n : ℕ} (hn : n ≠ 0) :
      variance (Z n) P ≤ (∫ ω, (truncClosedBall (n : ℝ) (X 0 ω)) ^ 2 ∂P) / n := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsum_var : variance (∑ i ∈ Finset.range n, Y n i) P =
        ∑ i ∈ Finset.range n, variance (Y n i) P :=
      IndepFun.variance_sum (fun i _ ↦ hY_Lp n i) fun _ _ _ _ hij ↦
        (hind hij).comp (measurable_truncClosedBall (n : ℝ)) (measurable_truncClosedBall (n : ℝ))
    have hvar_each (i : ℕ) :
        variance (Y n i) P ≤ ∫ ω, (truncClosedBall (n : ℝ) (X 0 ω)) ^ 2 ∂P := by
      rw [(hY_ident n i).variance_eq, variance_eq_sub (hY_Lp n 0)]
      exact sub_le_self _ (sq_nonneg _)
    calc variance (Z n) P
        = ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ Finset.range n, variance (Y n i) P := by
          rw [show Z n = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y n i by ext ω; simp [Z, div_eq_inv_mul],
            variance_smul, hsum_var]
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * (n * ∫ ω, (truncClosedBall (n : ℝ) (X 0 ω)) ^ 2 ∂P) := by
          gcongr; exact (Finset.sum_le_sum fun i _ ↦ hvar_each i).trans_eq (by simp [nsmul_eq_mul])
      _ = _ := by field_simp [hn0]
  have hbound : Tendsto (fun n : ℕ ↦
      ((∫ ω, (truncClosedBall (n : ℝ) (X 0 ω)) ^ 2 ∂P) / n) / ε ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_div_nat_integral_truncClosedBall_sq_zero (hident 0).aemeasurable_snd
      htail).div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : n ≠ 0 := by omega
  have hcheb := meas_ge_le_variance_div_sq (hZ_Lp n) hε
  rw [hZ_mean hne] at hcheb
  have hcheb_real : P.real {ω | ε ≤ |Z n ω - ∫ ω', Y n 0 ω' ∂P|} ≤ variance (Z n) P / ε ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg (Z n) P) (sq_nonneg ε)) hcheb
  exact hcheb_real.trans (div_le_div_of_nonneg_right (hZ_var hne) (sq_nonneg ε))

private lemma measureReal_avg_sub_ge_le_trunc_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (n : ℕ) (c ε : ℝ) :
    P.real {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / n - c|} ≤
      P.real {ω | ε ≤ |(∑ i ∈ Finset.range n, truncClosedBall (n : ℝ) (X i ω)) / n - c|} +
        (n : ℝ) * P.real {ω | (n : ℝ) < |X 0 ω|} := by
  have hsub : {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / n - c|} ⊆
      {ω | ε ≤ |(∑ i ∈ Finset.range n, truncClosedBall (n : ℝ) (X i ω)) / n - c|} ∪
      ⋃ i ∈ Finset.range n, {ω | (n : ℝ) < |X i ω|} := by
    intro ω hω; by_cases hall : ∀ i ∈ Finset.range n, |X i ω| ≤ n
    · left
      have hsum_eq : ∑ i ∈ Finset.range n, truncClosedBall (n : ℝ) (X i ω) =
          ∑ i ∈ Finset.range n, X i ω :=
        Finset.sum_congr rfl fun i hi ↦ truncClosedBall_of_le (show ‖X i ω‖ ≤ n from hall i hi)
      change ε ≤ |(∑ i ∈ Finset.range n, truncClosedBall (n : ℝ) (X i ω)) / n - c|
      rw [hsum_eq]; exact hω
    · right; push Not at hall; simpa using hall
  have hmeas_tail (i : ℕ) : P.real {ω | (n : ℝ) < |X i ω|} = P.real {ω | (n : ℝ) < |X 0 ω|} := by
    simpa only [measureReal_def, Set.preimage_ofPred_eq] using congrArg ENNReal.toReal
      ((hident i).measure_mem_eq (isOpen_lt continuous_const continuous_abs).measurableSet)
  calc P.real {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / n - c|}
      ≤ P.real ({ω | ε ≤ |(∑ i ∈ Finset.range n, truncClosedBall (n : ℝ) (X i ω)) / n - c|} ∪
          ⋃ i ∈ Finset.range n, {ω | (n : ℝ) < |X i ω|}) := measureReal_mono hsub
    _ ≤ P.real {ω | ε ≤ |(∑ i ∈ Finset.range n, truncClosedBall (n : ℝ) (X i ω)) / n - c|} +
          P.real (⋃ i ∈ Finset.range n, {ω | (n : ℝ) < |X i ω|}) := measureReal_union_le _ _
    _ ≤ P.real {ω | ε ≤ |(∑ i ∈ Finset.range n, truncClosedBall (n : ℝ) (X i ω)) / n - c|} +
          ∑ i ∈ Finset.range n, P.real {ω | (n : ℝ) < |X i ω|} := by
        gcongr; exact measureReal_biUnion_finset_le _ _
    _ = _ := by
        rw [Finset.sum_congr rfl fun i _ ↦ hmeas_tail i, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]

/-- **Sufficiency of Kolmogorov's Weak Law of Large Numbers (pairwise i.i.d.)**: if `X : ℕ → Ω → ℝ`
is pairwise independent and identically distributed and `X 0` has Kolmogorov weak mean `m`, then
`(∑ i ∈ Finset.range n, X i ω) / n` converges in probability to `m`. -/
theorem tendsto_average_in_prob_of_hasWeakMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) {m : ℝ} (hm : HasWeakMean (X 0) m P) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε < |(∑ i ∈ Finset.range n, X i ω) / n - m|})
      atTop (𝓝 0) := by
  intro ε hε
  have hmean_nat : Tendsto (fun n : ℕ ↦ ∫ ω', truncClosedBall (n : ℝ) (X 0 ω') ∂P) atTop (𝓝 m) :=
    (hm.truncated_mean_tendsto.comp tendsto_natCast_atTop_atTop).congr fun n ↦
      setIntegral_abs_le_eq_truncClosedBall (hident 0).aemeasurable_snd n
  have hcheb := tendsto_truncated_average_sub_mean_in_prob hind hident hm.tail_tendsto (half_pos hε)
  have hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < |X 0 ω|}) atTop (𝓝 0) := by
    simpa [mul_comm] using hm.tail_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hcheb.add hdiff)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hmean_nat.eventually (Metric.ball_mem_nhds m (half_pos hε))] with n hmn
  have hmn' : |∫ ω', truncClosedBall (n : ℝ) (X 0 ω') ∂P - m| < ε / 2 := by
    simpa [Real.dist_eq] using hmn
  have hsub : {ω | ε < |(∑ i ∈ Finset.range n, X i ω) / n - m|} ⊆
      {ω | ε / 2 ≤ |(∑ i ∈ Finset.range n, X i ω) / n -
        ∫ ω', truncClosedBall (n : ℝ) (X 0 ω') ∂P|} := by
    intro ω hω
    have htri := abs_sub_le ((∑ i ∈ Finset.range n, X i ω) / n)
      (∫ ω', truncClosedBall (n : ℝ) (X 0 ω') ∂P) m
    have hlt : ε < |(∑ i ∈ Finset.range n, X i ω) / n - m| := hω
    simp only [Set.mem_ofPred_eq]; linarith
  exact (measureReal_mono hsub).trans (measureReal_avg_sub_ge_le_trunc_add hident n _ (ε / 2))

end Sufficiency

/-! ### 4. Necessity via Symmetrization and Ottaviani's Maximal Inequality -/

section Necessity

private lemma iIndepFun_sub_prod {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Sub E]
    [MeasurableSub₂ E] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → E}
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ) :
    iIndepFun (fun k (p : Ω × Ω) ↦ Y k p.1 - Y k p.2) (μ.prod μ) := by
  have hpair : iIndepFun (fun k (p : Ω × Ω) ↦ (Y k p.1, Y k p.2)) (μ.prod μ) := by
    rw [iIndepFun_iff_finset]; intro s
    have hm_pair : ∀ i : s,
        AEMeasurable ((s.restrict fun k (p : Ω × Ω) ↦ (Y k p.1, Y k p.2)) i) (μ.prod μ) :=
      fun i ↦ (((hY i).comp measurable_fst).prodMk ((hY i).comp measurable_snd)).aemeasurable
    refine (iIndepFun_iff_map_fun_eq_pi_map hm_pair).mpr ?_
    let Φ : Ω → (s → E) := fun ω i ↦ Y i ω
    have hΦ_meas : Measurable Φ := Measurable.of_eval fun i ↦ hY i
    have hΦ_pi : μ.map Φ = Measure.pi (fun i : s ↦ μ.map (Y i)) :=
      (iIndepFun_iff_map_fun_eq_pi_map (f := fun i : s ↦ Y i) (fun i ↦ (hY i).aemeasurable)).mp
        (hind.precomp Subtype.val_injective)
    let e := (MeasurableEquiv.arrowProdEquivProdArrow E E s).symm
    have h_mp := (measurePreserving_arrowProdEquivProdArrow E E s
      (fun i : s ↦ μ.map (Y i)) (fun i : s ↦ μ.map (Y i))).symm
    rw [show (fun (p : Ω × Ω) (i : s) ↦ (s.restrict fun k (q : Ω × Ω) ↦ (Y k q.1, Y k q.2)) i p) =
        e ∘ Prod.map Φ Φ from rfl, ← Measure.map_map e.measurable (hΦ_meas.prodMap hΦ_meas),
      ← Measure.map_prod_map μ μ hΦ_meas hΦ_meas, hΦ_pi, h_mp.map_eq]
    congr 1; ext i : 1; exact Measure.map_prod_map μ μ (hY i) (hY i)
  exact hpair.comp _ fun _ ↦ measurable_sub

private lemma identDistrib_sum_Ico_range {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y Q)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) Q Q) (k n : ℕ) :
    IdentDistrib (fun p ↦ ∑ i ∈ Finset.Ico k n, Y i p)
      (fun p ↦ ∑ i ∈ Finset.range (n - k), Y i p) Q Q := by
  have hlaw : ∀ i, HasLaw (Y i) (Q.map (Y 0)) Q := fun i ↦
    ⟨(hident i).aemeasurable_fst, (hident i).map_eq⟩
  have h1 := hind.hasLaw_finset_sum_convolutionPower hlaw (Finset.Ico k n)
  have h2 := hind.hasLaw_finset_sum_convolutionPower hlaw (Finset.range (n - k))
  rw [Nat.card_Ico] at h1; rw [Finset.card_range] at h2
  rw [show (fun p ↦ ∑ i ∈ Finset.Ico k n, Y i p) = ∑ i ∈ Finset.Ico k n, Y i by ext p; simp,
    show (fun p ↦ ∑ i ∈ Finset.range (n - k), Y i p) =
      ∑ i ∈ Finset.range (n - k), Y i by ext p; simp]
  exact h1.identDistrib h2

private lemma tail_tendsto_of_tendsto_average_in_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P) {m : ℝ}
    (hprob : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε < |(∑ i ∈ Finset.range n, X i ω) / n - m|})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X 0 ω|} * n) atTop (𝓝 0) := by
  let X' : ℕ → Ω → ℝ := fun k ↦ (hident k).aemeasurable_fst.mk (X k)
  have hX'_meas (k : ℕ) : Measurable (X' k) := (hident k).aemeasurable_fst.measurable_mk
  have hX'_eq (k : ℕ) : X' k =ᵐ[P] X k := (hident k).aemeasurable_fst.ae_eq_mk.symm
  have hind' : iIndepFun X' P := hind.congr fun k ↦ (hident k).aemeasurable_fst.ae_eq_mk
  have hident' (n : ℕ) : IdentDistrib (X' n) (X' 0) P P :=
    (IdentDistrib.of_ae_eq (hX'_meas n).aemeasurable (hX'_eq n)).trans
      ((hident n).trans (IdentDistrib.of_ae_eq (hX'_meas 0).aemeasurable (hX'_eq 0)).symm)
  have hprob' : Tendsto
      (fun n : ℕ ↦ P.real {ω | (1 / 16 : ℝ) ≤ |(∑ i ∈ Finset.range n, X' i ω) / n - m|})
      atTop (𝓝 0) := by
    have hle := (tendsto_measureReal_abs_lt_iff_le
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) m).mp hprob (1 / 16) (by norm_num)
    refine hle.congr fun n ↦ measureReal_congr ?_
    filter_upwards [ae_all_iff.mpr hX'_eq] with ω hω
    simp [Finset.sum_congr rfl fun k _ ↦ hω k]
  let Q : Measure (Ω × Ω) := P.prod P
  let Y : ℕ → Ω × Ω → ℝ := fun n p ↦ X' n p.1 - X' n p.2
  have hY_meas (n : ℕ) : Measurable (Y n) :=
    ((hX'_meas n).comp measurable_fst).sub ((hX'_meas n).comp measurable_snd)
  have hY_ind : iIndepFun Y Q := iIndepFun_sub_prod hX'_meas hind'
  have hY_ident (n : ℕ) : IdentDistrib (Y n) (Y 0) Q Q := by
    have hpair : IdentDistrib (fun p : Ω × Ω ↦ (X' n p.1, X' n p.2))
        (fun p : Ω × Ω ↦ (X' 0 p.1, X' 0 p.2)) Q Q := by
      refine ⟨(((hX'_meas n).comp measurable_fst).prodMk
          ((hX'_meas n).comp measurable_snd)).aemeasurable,
        (((hX'_meas 0).comp measurable_fst).prodMk
          ((hX'_meas 0).comp measurable_snd)).aemeasurable, ?_⟩
      change (P.prod P).map (Prod.map (X' n) (X' n)) = (P.prod P).map (Prod.map (X' 0) (X' 0))
      rw [← Measure.map_prod_map P P (hX'_meas n) (hX'_meas n),
        ← Measure.map_prod_map P P (hX'_meas 0) (hX'_meas 0), (hident' n).map_eq]
    exact hpair.comp measurable_sub
  have hY_ott_base : Tendsto (fun n : ℕ ↦ Q.real {p | (n : ℝ) / 8 ≤ |∑ i ∈ Finset.range n, Y i p|})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hprob'.const_mul 2)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let A : Set Ω := {ω | (1 / 16 : ℝ) ≤ |(∑ i ∈ Finset.range n, X' i ω) / n - m|}
    have hA_meas : MeasurableSet A :=
      (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
        |>.measurableSet.preimage ((Finset.measurable_sum _ fun i _ ↦ hX'_meas i).div_const _)
    have hsub : {p : Ω × Ω | (n : ℝ) / 8 ≤ |∑ i ∈ Finset.range n, Y i p|} ⊆
        (Prod.fst ⁻¹' A) ∪ (Prod.snd ⁻¹' A) := by
      intro p hp
      change (n : ℝ) / 8 ≤ |∑ i ∈ Finset.range n, Y i p| at hp
      have h_id : (∑ i ∈ Finset.range n, Y i p) / n =
          ((∑ i ∈ Finset.range n, X' i p.1) / n - m) -
            ((∑ i ∈ Finset.range n, X' i p.2) / n - m) := by
        simp only [Y, Finset.sum_sub_distrib, sub_div]; ring
      have hp_div : (1 / 8 : ℝ) ≤ |(∑ i ∈ Finset.range n, Y i p) / n| := by
        rw [abs_div, Nat.abs_cast, le_div_iff₀ hn0]; linarith
      rw [h_id] at hp_div
      by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, not_or, A, Set.mem_ofPred_eq, not_le] at hnot
      have htri := abs_sub_le ((∑ i ∈ Finset.range n, X' i p.1) / n - m) 0
        ((∑ i ∈ Finset.range n, X' i p.2) / n - m)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      linarith
    have h1 : Q.real (Prod.fst ⁻¹' A) = P.real A :=
      (measurePreserving_fst (μ := P) (ν := P)).measureReal_preimage hA_meas.nullMeasurableSet
    have h2' : Q.real (Prod.snd ⁻¹' A) = P.real A :=
      (measurePreserving_snd (μ := P) (ν := P)).measureReal_preimage hA_meas.nullMeasurableSet
    calc Q.real {p | (n : ℝ) / 8 ≤ |∑ i ∈ Finset.range n, Y i p|}
        ≤ Q.real (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' A) := measureReal_mono hsub
      _ ≤ Q.real (Prod.fst ⁻¹' A) + Q.real (Prod.snd ⁻¹' A) := measureReal_union_le _ _
      _ = 2 * P.real {ω | (1 / 16 : ℝ) ≤ |(∑ i ∈ Finset.range n, X' i ω) / n - m|} := by
          rw [h1, h2', two_mul]
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hY_ott_base.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  have hsmall (k0 : ℕ) : Tendsto (fun n : ℕ ↦
      Q.real {p | (n : ℝ) / 8 ≤ |∑ i ∈ Finset.range k0, Y i p|}) atTop (𝓝 0) := by
    let E : ℕ → Set (Ω × Ω) := fun n ↦ {p | (n : ℝ) / 8 ≤ |∑ i ∈ Finset.range k0, Y i p|}
    have hE_meas (n : ℕ) : MeasurableSet (E n) :=
      (isClosed_le continuous_const continuous_abs).measurableSet.preimage
        (Finset.measurable_sum _ fun i _ ↦ hY_meas i)
    have hE_anti : Antitone E := fun a b hab p hp ↦ by
      change (b : ℝ) / 8 ≤ _ at hp; change (a : ℝ) / 8 ≤ _
      linarith [Nat.cast_le (α := ℝ).mpr hab]
    have hE_empty : (⋂ n : ℕ, E n) = ∅ := by
      ext p; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, E]
      obtain ⟨n, hn⟩ := exists_nat_gt (8 * |∑ i ∈ Finset.range k0, Y i p|)
      exact ⟨n, fun hle ↦ by
        change (n : ℝ) / 8 ≤ |∑ i ∈ Finset.range k0, Y i p| at hle
        linarith⟩
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top Q _⟩
    rw [hE_empty, measure_empty] at ht
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hex_N0 : ∀ s : Finset ℕ, ∃ N₀ : ℕ, ∀ k0 ∈ s, ∀ n ≥ N₀,
      Q.real {p | (n : ℝ) / 8 ≤ |∑ i ∈ Finset.range k0, Y i p|} ≤ 1 / 4 := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨N₁, hN₁⟩ := ih
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
        ((hsmall a).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
      refine ⟨max N₁ N₂, fun k0 hk0 n hn ↦ ?_⟩
      rcases Finset.mem_insert.mp hk0 with rfl | hk0s
      · exact (hN₂ n ((le_max_right _ _).trans hn)).le
      · exact hN₁ k0 hk0s n ((le_max_left _ _).trans hn)
  obtain ⟨N₀, hN₀⟩ := hex_N0 (Finset.range M₀)
  have hY_max_prob : Tendsto (fun n : ℕ ↦
      Q.real {p | ∃ j ∈ Finset.range n, (n : ℝ) / 2 ≤ |Y j p|}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hY_ott_base.const_mul (4 / 3 : ℝ))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have htail_unif : ∀ k ≤ n,
        Q.real {p | (n : ℝ) / 8 ≤ ‖∑ i ∈ Finset.Ico k n, Y i p‖} ≤ 1 / 4 := by
      intro k _
      have hid := identDistrib_sum_Ico_range hY_ind hY_ident k n
      have heq : Q.real {p | (n : ℝ) / 8 ≤ ‖∑ i ∈ Finset.Ico k n, Y i p‖} =
          Q.real {p | (n : ℝ) / 8 ≤ |∑ i ∈ Finset.range (n - k), Y i p|} := by
        simpa only [Real.norm_eq_abs, measureReal_def, Set.preimage_ofPred_eq] using
          congrArg ENNReal.toReal (hid.measure_mem_eq
            (isClosed_le continuous_const continuous_abs).measurableSet)
      rw [heq]
      by_cases hlt : n - k < M₀
      · exact hN₀ (n - k) (Finset.mem_range.mpr hlt) n hn
      · refine (measureReal_mono fun p hp ↦ le_trans (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le n k)) (by norm_num : (0 : ℝ) ≤ 8)) hp).trans
          (hM₀ (n - k) (not_lt.mp hlt)).le
    have hott := measureReal_exists_le_norm_sum_range_le_of_tail_le
      (fun k ↦ (hY_meas k).aemeasurable) hY_ind n htail_unif
    have hsub_max : {p : Ω × Ω | ∃ j ∈ Finset.range n, (n : ℝ) / 2 ≤ |Y j p|} ⊆
        {p : Ω × Ω | ∃ k ≤ n, 2 * ((n : ℝ) / 8) ≤ ‖∑ i ∈ Finset.range k, Y i p‖} := by
      intro p ⟨j, hj, hYj⟩
      have hj_lt : j < n := Finset.mem_range.mp hj
      have htri : |Y j p| ≤
          |∑ i ∈ Finset.range (j + 1), Y i p| + |∑ i ∈ Finset.range j, Y i p| := by
        rw [show Y j p = ∑ i ∈ Finset.range (j + 1), Y i p - ∑ i ∈ Finset.range j, Y i p by
          rw [Finset.sum_range_succ, add_sub_cancel_left]]
        exact abs_sub _ _
      by_cases hcase : (n : ℝ) / 4 ≤ |∑ i ∈ Finset.range (j + 1), Y i p|
      · refine ⟨j + 1, hj_lt, ?_⟩
        simpa [Real.norm_eq_abs] using (by linarith : 2 * ((n : ℝ) / 8) ≤ _)
      · refine ⟨j, hj_lt.le, ?_⟩
        simpa [Real.norm_eq_abs] using (by linarith : 2 * ((n : ℝ) / 8) ≤ _)
    have hmono := measureReal_mono (μ := Q) hsub_max
    simp only [Real.norm_eq_abs] at hott hmono
    linarith
  have hY_tail_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) * Q.real {p | (n : ℝ) / 2 ≤ |Y 0 p|})
      atTop (𝓝 0) := by
    let q : ℕ → ℝ := fun n ↦ Q.real {p | ∃ j ∈ Finset.range n, (n : ℝ) / 2 ≤ |Y j p|}
    let p_n : ℕ → ℝ := fun n ↦ Q.real {p | (n : ℝ) / 2 ≤ |Y 0 p|}
    have hcompl (n : ℕ) : 1 - q n = (1 - p_n n) ^ n := by
      let S : Set ℝ := {x : ℝ | |x| < (n : ℝ) / 2}
      have hEv_eq : {p : Ω × Ω | ∃ j ∈ Finset.range n, (n : ℝ) / 2 ≤ |Y j p|} =
          ⋃ j ∈ Finset.range n, {p | (n : ℝ) / 2 ≤ |Y j p|} := by ext p; simp
      have hEv_meas : MeasurableSet {p : Ω × Ω | ∃ j ∈ Finset.range n, (n : ℝ) / 2 ≤ |Y j p|} := by
        rw [hEv_eq]
        exact Finset.measurableSet_biUnion (Finset.range n) fun j _ ↦
          (isClosed_le continuous_const continuous_abs).measurableSet.preimage (hY_meas j)
      have h_eq_compl : {p : Ω × Ω | ∃ j ∈ Finset.range n, (n : ℝ) / 2 ≤ |Y j p|}ᶜ =
          ⋂ j ∈ Finset.range n, Y j ⁻¹' S := by ext p; simp [S]
      have hprob_compl := probReal_compl_eq_one_sub hEv_meas (μ := Q)
      rw [h_eq_compl] at hprob_compl
      have h_ind_prod := hY_ind.measure_inter_preimage_eq_mul (Finset.range n) (sets := fun _ ↦ S)
        (fun _ _ ↦ (isOpen_lt continuous_abs continuous_const).measurableSet)
      have h_real_prod : Q.real (⋂ j ∈ Finset.range n, Y j ⁻¹' S) =
          ∏ j ∈ Finset.range n, Q.real (Y j ⁻¹' S) := by
        simp only [measureReal_def, h_ind_prod, ENNReal.toReal_prod]
      have h_fac (j : ℕ) : Q.real (Y j ⁻¹' S) = 1 - p_n n := by
        have hS_pre : Y j ⁻¹' S = ({p : Ω × Ω | (n : ℝ) / 2 ≤ |Y j p|})ᶜ := by ext p; simp [S]
        have hm_j : MeasurableSet {p : Ω × Ω | (n : ℝ) / 2 ≤ |Y j p|} :=
          (isClosed_le continuous_const continuous_abs).measurableSet.preimage (hY_meas j)
        have heq_j : Q.real {p | (n : ℝ) / 2 ≤ |Y j p|} = p_n n := by
          simpa only [p_n, measureReal_def, Set.preimage_ofPred_eq] using congrArg ENNReal.toReal
            ((hY_ident j).measure_mem_eq
              (isClosed_le continuous_const continuous_abs).measurableSet)
        rw [hS_pre, probReal_compl_eq_one_sub hm_j, heq_j]
      rw [← hprob_compl, h_real_prod, Finset.prod_congr rfl fun j _ ↦ h_fac j, Finset.prod_const,
        Finset.card_range]
    have hlog_bound : Tendsto (fun n : ℕ ↦ -Real.log (1 - q n)) atTop (𝓝 0) := by
      have h1q : Tendsto (fun n : ℕ ↦ 1 - q n) atTop (𝓝 1) := by
        dsimp [q]; simpa using tendsto_const_nhds.sub hY_max_prob
      simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1q).neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_bound
      (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) ?_
    filter_upwards [hY_max_prob.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hqn
    have h1mp_exp : 1 - p_n n ≤ Real.exp (-p_n n) := by
      simpa [sub_eq_neg_add] using Real.add_one_le_exp (-p_n n)
    have hpow_exp : 1 - q n ≤ Real.exp (-((n : ℝ) * p_n n)) := by
      rw [hcompl n]
      calc (1 - p_n n) ^ n ≤ (Real.exp (-p_n n)) ^ n :=
            pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one) h1mp_exp n
        _ = Real.exp (-((n : ℝ) * p_n n)) := by rw [← Real.exp_natCast_mul]; ring_nf
    have hlog_le : Real.log (1 - q n) ≤ -((n : ℝ) * p_n n) :=
      (Real.log_le_log (by linarith) hpow_exp).trans_eq (Real.log_exp _)
    linarith
  have hR_exists : ∃ R : ℕ, 1 / 2 ≤ P.real {ω | |X' 0 ω| ≤ (R : ℝ)} := by
    let A : ℕ → Set Ω := fun R ↦ {ω | |X' 0 ω| ≤ (R : ℝ)}
    have hA_mono : Monotone A := fun a b hab ω hω ↦ by
      change |X' 0 ω| ≤ (a : ℝ) at hω; change |X' 0 ω| ≤ (b : ℝ)
      exact hω.trans (Nat.cast_le.mpr hab)
    have ht := tendsto_measure_iUnion_atTop (μ := P) hA_mono
    rw [show (⋃ R : ℕ, A R) = Set.univ from by ext ω; simpa [A] using exists_nat_ge |X' 0 ω|,
      measure_univ] at ht
    have ht_real : Tendsto (fun R : ℕ ↦ P.real (A R)) atTop (𝓝 1) := by
      simpa [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (ht_real.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    exact ⟨R, (hR R le_rfl).le⟩
  obtain ⟨R, hR⟩ := hR_exists
  have hX'_tail : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X' 0 ω|} * n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hY_tail_mul.const_mul 2)
      (Eventually.of_forall fun n ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg n)) ?_
    filter_upwards [eventually_ge_atTop (2 * R + 1)] with n hn
    have hnR : (R : ℝ) < (n : ℝ) / 2 := by
      have : (2 * R + 1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hsub : {ω₁ | (n : ℝ) < |X' 0 ω₁|} ×ˢ {ω₂ | |X' 0 ω₂| ≤ (R : ℝ)} ⊆
        {p : Ω × Ω | (n : ℝ) / 2 ≤ |Y 0 p|} := by
      rintro ⟨ω₁, ω₂⟩ ⟨h₁, h₂⟩
      simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
      linarith [abs_sub_abs_le_abs_sub (X' 0 ω₁) (X' 0 ω₂)]
    have hprod_le : (1 / 2 : ℝ) * P.real {ω | (n : ℝ) < |X' 0 ω|} ≤
        Q.real {p | (n : ℝ) / 2 ≤ |Y 0 p|} := by
      calc (1 / 2 : ℝ) * P.real {ω | (n : ℝ) < |X' 0 ω|}
          ≤ P.real {ω | |X' 0 ω| ≤ (R : ℝ)} * P.real {ω | (n : ℝ) < |X' 0 ω|} :=
            mul_le_mul_of_nonneg_right hR measureReal_nonneg
        _ = Q.real ({ω₁ | (n : ℝ) < |X' 0 ω₁|} ×ˢ {ω₂ | |X' 0 ω₂| ≤ (R : ℝ)}) := by
            rw [mul_comm, measureReal_prod_prod]
        _ ≤ Q.real {p | (n : ℝ) / 2 ≤ |Y 0 p|} := measureReal_mono hsub
    have hmul := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg n)
    linarith
  exact hX'_tail.congr fun n ↦ congrArg (· * (n : ℝ))
    (measureReal_congr ((hX'_eq 0).mono fun ω hω ↦ by simp [hω]))

private lemma truncated_mean_tendsto_of_tendsto_average_in_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P) {m : ℝ}
    (hprob : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε < |(∑ i ∈ Finset.range n, X i ω) / n - m|})
      atTop (𝓝 0))
    (htail : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X 0 ω|} * n) atTop (𝓝 0)) :
    Tendsto (fun M : ℝ ↦ ∫ ω in {ω | |X 0 ω| ≤ M}, X 0 ω ∂P) atTop (𝓝 m) := by
  let μ_n : ℕ → ℝ := fun n ↦ ∫ ω', truncClosedBall (n : ℝ) (X 0 ω') ∂P
  have hS_sub_μ : ∀ ε > 0, Tendsto (fun n : ℕ ↦
      P.real {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / n - μ_n n|}) atTop (𝓝 0) := fun ε hε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by
        have hlim0 := (tendsto_truncated_average_sub_mean_in_prob (fun _ _ hij ↦ hind.indepFun hij)
          hident htail hε).add (by simpa only [mul_comm] using htail)
        rw [add_zero] at hlim0
        exact hlim0)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ measureReal_avg_sub_ge_le_trunc_add hident n (μ_n n) ε)
  have hμ_lim : Tendsto μ_n atTop (𝓝 m) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have h1 := hS_sub_μ (ε / 2) (half_pos hε)
    have h2 := (tendsto_measureReal_abs_lt_iff_le
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) m).mp hprob (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (h2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩; by_contra hnot
    have hge : ε ≤ |μ_n n - m| := not_lt.mp (by simpa [Real.dist_eq] using hnot)
    have huniv : Set.univ ⊆
        {ω | ε / 2 ≤ |(∑ i ∈ Finset.range n, X i ω) / n - μ_n n|} ∪
        {ω | ε / 2 ≤ |(∑ i ∈ Finset.range n, X i ω) / n - m|} := by
      intro ω _; by_contra hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω
      have htri := abs_sub_le (μ_n n) ((∑ i ∈ Finset.range n, X i ω) / n) m
      rw [abs_sub_comm (μ_n n) ((∑ i ∈ Finset.range n, X i ω) / n)] at htri; linarith
    have h1_le : (1 : ℝ) ≤
        P.real {ω | ε / 2 ≤ |(∑ i ∈ Finset.range n, X i ω) / n - μ_n n|} +
        P.real {ω | ε / 2 ≤ |(∑ i ∈ Finset.range n, X i ω) / n - m|} :=
      probReal_univ.symm.trans_le ((measureReal_mono huniv).trans (measureReal_union_le _ _))
    linarith [hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)]
  have h_gap : Tendsto (fun M : ℝ ↦
      ∫ ω in {ω | |X 0 ω| ≤ M}, X 0 ω ∂P - μ_n ⌊M⌋₊) atTop (𝓝 0) := by
    have htail_real : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * P.real {ω | (n : ℝ) < |X 0 ω|})
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X 0 ω|}) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
          (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact le_mul_of_one_le_right measureReal_nonneg (by exact_mod_cast hn)
      simpa [add_mul, one_mul, mul_comm] using htail.add h0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (htail_real.comp tendsto_nat_floor_atTop)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    have hmeas0 := (hident 0).aemeasurable_snd
    rw [setIntegral_abs_le_eq_truncClosedBall hmeas0 M]
    have hdiff_int : ∫ ω, truncClosedBall M (X 0 ω) ∂P - μ_n ⌊M⌋₊ =
        ∫ ω, (truncClosedBall M (X 0 ω) - truncClosedBall (⌊M⌋₊ : ℝ) (X 0 ω)) ∂P :=
      (integral_sub (integrable_truncClosedBall_comp hmeas0 M)
        (integrable_truncClosedBall_comp hmeas0 ⌊M⌋₊)).symm
    rw [Real.norm_eq_abs, hdiff_int]
    have hpt (ω : Ω) : |truncClosedBall M (X 0 ω) - truncClosedBall (⌊M⌋₊ : ℝ) (X 0 ω)| ≤
        {ω | (⌊M⌋₊ : ℝ) < |X 0 ω|}.indicator (fun _ ↦ (⌊M⌋₊ : ℝ) + 1) ω := by
      by_cases h1 : |X 0 ω| ≤ (⌊M⌋₊ : ℝ)
      · have h2 : |X 0 ω| ≤ M := h1.trans (Nat.floor_le hM)
        rw [truncClosedBall_of_le (show ‖X 0 ω‖ ≤ M from h2),
          truncClosedBall_of_le (show ‖X 0 ω‖ ≤ (⌊M⌋₊ : ℝ) from h1), sub_self, abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
      · have hgt : (⌊M⌋₊ : ℝ) < |X 0 ω| := not_le.mp h1
        rw [Set.indicator_of_mem hgt,
          truncClosedBall_of_lt (show (⌊M⌋₊ : ℝ) < ‖X 0 ω‖ from hgt), sub_zero]
        by_cases h2 : |X 0 ω| ≤ M
        · rw [truncClosedBall_of_le (show ‖X 0 ω‖ ≤ M from h2)]
          exact h2.trans (Nat.lt_floor_add_one M).le
        · rw [truncClosedBall_of_lt (show M < ‖X 0 ω‖ from not_le.mp h2), abs_zero]; positivity
    have hs_null : NullMeasurableSet {ω | (⌊M⌋₊ : ℝ) < |X 0 ω|} P :=
      hmeas0.nullMeasurable (isOpen_lt continuous_const continuous_abs).measurableSet
    have hint_ind : Integrable
        ({ω | (⌊M⌋₊ : ℝ) < |X 0 ω|}.indicator (fun _ ↦ (⌊M⌋₊ : ℝ) + 1)) P :=
      (integrable_const ((⌊M⌋₊ : ℝ) + 1)).indicator₀ hs_null
    calc |∫ ω, (truncClosedBall M (X 0 ω) - truncClosedBall (⌊M⌋₊ : ℝ) (X 0 ω)) ∂P|
        ≤ ∫ ω, |truncClosedBall M (X 0 ω) - truncClosedBall (⌊M⌋₊ : ℝ) (X 0 ω)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, {ω | (⌊M⌋₊ : ℝ) < |X 0 ω|}.indicator (fun _ ↦ (⌊M⌋₊ : ℝ) + 1) ω ∂P :=
          integral_mono ((integrable_truncClosedBall_comp hmeas0 M).sub
            (integrable_truncClosedBall_comp hmeas0 ⌊M⌋₊)).abs hint_ind hpt
      _ = ((⌊M⌋₊ : ℝ) + 1) * P.real {ω | (⌊M⌋₊ : ℝ) < |X 0 ω|} := by
          rw [integral_indicator₀ hs_null, setIntegral_const, smul_eq_mul, mul_comm]
  simpa using h_gap.add (hμ_lim.comp tendsto_nat_floor_atTop)

/-- **Necessity of Kolmogorov's Weak Law of Large Numbers (mutually i.i.d.)**: if `X : ℕ → Ω → ℝ`
is mutually independent and identically distributed and `(∑ i ∈ Finset.range n, X i ω) / n`
converges in probability to `m`, then `X 0` has Kolmogorov weak mean `m`. -/
theorem hasWeakMean_of_tendsto_average_in_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P) {m : ℝ}
    (hprob : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε < |(∑ i ∈ Finset.range n, X i ω) / n - m|})
      atTop (𝓝 0)) :
    HasWeakMean (X 0) m P :=
  ⟨tail_tendsto_of_tendsto_average_in_prob hind hident hprob,
    truncated_mean_tendsto_of_tendsto_average_in_prob hind hident hprob
      (tail_tendsto_of_tendsto_average_in_prob hind hident hprob)⟩

/-- **Kolmogorov's Weak Law of Large Numbers (1928, predicate form)**: for mutually independent
identically distributed real random variables `X : ℕ → Ω → ℝ`, the sample averages converge in
probability to `m` if and only if `HasWeakMean (X 0) m P`. -/
theorem tendsto_average_in_prob_iff_hasWeakMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (m : ℝ) :
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε < |(∑ i ∈ Finset.range n, X i ω) / n - m|})
        atTop (𝓝 0)) ↔
      HasWeakMean (X 0) m P :=
  ⟨hasWeakMean_of_tendsto_average_in_prob hind hident,
    tendsto_average_in_prob_of_hasWeakMean (fun _ _ hij ↦ hind.indepFun hij) hident⟩

/-- **Kolmogorov's Weak Law of Large Numbers (1928, explicit iff form)**: for mutually
independent identically distributed real random variables `X : ℕ → Ω → ℝ`,
`(∀ ε > 0, P.real {ω | ε < |(∑ i ∈ range n, X i ω) / n - m|} → 0)` holds if and only if
`P.real {ω | n < |X 0 ω|} * n → 0` and `∫ ω in {ω | |X 0 ω| ≤ M}, X 0 ω ∂P → m`. -/
theorem tendsto_average_in_prob_iff_kolmogorov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (m : ℝ) :
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε < |(∑ i ∈ Finset.range n, X i ω) / n - m|})
        atTop (𝓝 0)) ↔
      (Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < |X 0 ω|} * n) atTop (𝓝 0) ∧
        Tendsto (fun M : ℝ ↦ ∫ ω in {ω | |X 0 ω| ≤ M}, X 0 ω ∂P) atTop (𝓝 m)) :=
  (tendsto_average_in_prob_iff_hasWeakMean hind hident m).trans hasWeakMean_iff

/-- **Kolmogorov's Weak Law of Large Numbers** expressed via Mathlib's
`MeasureTheory.TendstoInMeasure`. -/
theorem tendstoInMeasure_average_iff_hasWeakMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (m : ℝ) :
    TendstoInMeasure P (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (fun _ ↦ m) ↔
      HasWeakMean (X 0) m P :=
  (tendstoInMeasure_const_iff_measureReal_abs_lt _ m).trans
    (tendsto_average_in_prob_iff_hasWeakMean hind hident m)

/-- **Kolmogorov's Weak Law of Large Numbers (`HasLaw` form)**: specialization to i.i.d. random
variables with common distribution `μ : Measure ℝ`. -/
theorem tendsto_average_in_prob_iff_kolmogorov_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ n, HasLaw (X n) μ P) (m : ℝ) :
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε < |(∑ i ∈ Finset.range n, X i ω) / n - m|})
        atTop (𝓝 0)) ↔
      HasWeakMean id m μ :=
  (tendsto_average_in_prob_iff_hasWeakMean hind (fun n ↦ (hlaw n).identDistrib (hlaw 0)) m).trans
    (hasWeakMean_iff_hasLaw (hlaw 0))

/-- **Kolmogorov's Weak Law of Large Numbers on `Measure.infinitePi`**: canonical coordinate
process realization on `(ℕ → ℝ, Measure.infinitePi fun _ ↦ μ)`. -/
theorem tendsto_average_in_prob_infinitePi_iff_kolmogorov (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : ℝ) :
    (∀ ε > 0, Tendsto (fun n : ℕ ↦
        (Measure.infinitePi fun _ : ℕ ↦ μ).real
          {ω : ℕ → ℝ | ε < |(∑ i ∈ Finset.range n, ω i) / n - m|}) atTop (𝓝 0)) ↔
      HasWeakMean id m μ :=
  tendsto_average_in_prob_iff_kolmogorov_of_hasLaw
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ))
    (fun n ↦ ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩) m

/-- **Khinchin's Weak Law of Large Numbers (pairwise i.i.d. `L¹` corollary)**: if `X : ℕ → Ω → ℝ`
is pairwise independent, identically distributed, and `Integrable (X 0) P`, then the sample
averages converge in probability to `∫ ω, X 0 ω ∂P`. -/
theorem tendsto_average_in_prob_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hint : Integrable (X 0) P) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
        P.real {ω | ε < |(∑ i ∈ Finset.range n, X i ω) / n - ∫ ω', X 0 ω' ∂P|})
      atTop (𝓝 0) :=
  tendsto_average_in_prob_of_hasWeakMean hind hident hint.hasWeakMean

end Necessity

/-! ### 5. Active Positive and Negative Witnesses -/

section Witnesses

open TauCeti.Probability

/-- The unit Rademacher distribution satisfies `HasWeakMean id 0`, giving an active positive
Kolmogorov WLLN witness on `(ℕ → ℝ, Measure.infinitePi fun _ ↦ rademacherMeasure)`. -/
theorem hasWeakMean_rademacherMeasure : HasWeakMean id 0 rademacherMeasure := by
  simpa using (integrable_rademacherMeasure (id : ℝ → ℝ)).hasWeakMean

/-- Tail-heavy dyadic probability measure on `ℝ` assigning mass `2 ^ (-(k + 2))` to `2 ^ (k + 1)`
(`k : ℕ`) and `1 / 2` to `0`, failing `HasWeakMean id m` for every `m : ℝ`. -/
noncomputable def kolmogorovTailFailureWitness : Measure ℝ :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 +
    Measure.sum fun k : ℕ ↦
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) • Measure.dirac ((2 : ℝ) ^ (k + 1))

private lemma kolmogorovTailFailureWitness_univ : kolmogorovTailFailureWitness Set.univ = 1 := by
  have hs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (1 / 4 : ℝ)).congr fun k ↦ by rw [pow_add]; ring
  have hsum : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2))) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
    congr 1
    calc ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2)
        = (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
          rw [← tsum_mul_left]; congr 1; ext k; rw [pow_add]; ring
      _ = 1 / 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [kolmogorovTailFailureWitness, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, hsum]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- `kolmogorovTailFailureWitness` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_kolmogorovTailFailureWitness :
    IsProbabilityMeasure kolmogorovTailFailureWitness :=
  ⟨kolmogorovTailFailureWitness_univ⟩

/-- `kolmogorovTailFailureWitness` violates `HasWeakMean id m` for every `m : ℝ`. -/
theorem not_hasWeakMean_kolmogorovTailFailureWitness (m : ℝ) :
    ¬ HasWeakMean id m kolmogorovTailFailureWitness := by
  intro hm
  have hpow_atTop : Tendsto (fun k : ℕ ↦ 2 ^ (k + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ hk.trans
      ((Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))⟩
  have hsub : Tendsto (fun k : ℕ ↦
      kolmogorovTailFailureWitness.real {x : ℝ | ((2 ^ (k + 1) : ℕ) : ℝ) < |x|} *
        (2 ^ (k + 1) : ℕ)) atTop (𝓝 0) := hm.tail_tendsto.comp hpow_atTop
  have hlow (k : ℕ) : (1 / 4 : ℝ) ≤
      kolmogorovTailFailureWitness.real {x : ℝ | ((2 ^ (k + 1) : ℕ) : ℝ) < |x|} *
        (2 ^ (k + 1) : ℕ) := by
    have hpt_mem : (2 : ℝ) ^ (k + 2) ∈ {x : ℝ | ((2 ^ (k + 1) : ℕ) : ℝ) < |x|} := by
      simp only [Set.mem_ofPred_eq, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 2))]
      push_cast; exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)
    have hmeas_ge : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3)) ≤
        kolmogorovTailFailureWitness {x : ℝ | ((2 ^ (k + 1) : ℕ) : ℝ) < |x|} := by
      rw [kolmogorovTailFailureWitness, add_apply]
      refine le_add_of_nonneg_of_le bot_le ?_
      rw [Measure.sum_apply _ (isOpen_lt continuous_const continuous_abs).measurableSet]
      refine (le_tsum _ (k + 1)).trans_eq' ?_
      rw [smul_apply, Measure.dirac_apply_of_mem hpt_mem, smul_eq_mul, mul_one]
    have hreal_ge : (1 / 2 : ℝ) ^ (k + 3) ≤
        kolmogorovTailFailureWitness.real {x : ℝ | ((2 ^ (k + 1) : ℕ) : ℝ) < |x|} := by
      rw [measureReal_def]
      exact ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _) |>.mp hmeas_ge
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (k + 3) * ((2 ^ (k + 1) : ℕ) : ℝ) := by
          push_cast; rw [one_div_pow, pow_add, pow_add]
          have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h2]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hreal_ge (Nat.cast_nonneg _)
  have hlim_ge : (1 / 4 : ℝ) ≤ 0 := ge_of_tendsto hsub (Eventually.of_forall hlow)
  norm_num at hlim_ge

end Witnesses

end ProbabilityTheory
