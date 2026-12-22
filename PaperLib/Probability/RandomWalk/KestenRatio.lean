module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.BorelCantelli
import TauCeti.Probability.Independence.CondExp

/-!
# Kesten's Infinite-Expectation Ratio Theorem

This module proves Kesten's (1971) ratio theorem (*Sums of random variables with infinite
expectation*, Amer. Math. Monthly 78, pp. 305–308): for any i.i.d. sequence `X : ℕ → Ω → ℝ` of
nonnegative measurable random variables on a probability space `(Ω, P)` with infinite expectation
(`¬ Integrable (X 0) P`, equivalently `∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ⊤`), almost surely
`limsup_{n → ∞} X n / (∑ k ∈ Finset.range n, X k) = ∞`, and equivalently for every `c : ℝ`,
`c * ∑ k ∈ Finset.range n, X k < X n` holds for infinitely many `n`.

The proof follows Kesten's truncated-sum / conditional Borel–Cantelli method:

1. **Tail probabilities, truncated means, and integral divergence**:
   For `Y : Ω → ℝ` measurable, nonnegative, and non-integrable, `kestenTailProb P Y t` is
   strictly positive for every `t : ℝ`, `kestenTruncMean P Y s` is monotone and diverges to `+∞`,
   is bounded above by `kestenCapMean P Y s = ∫ t in 0..s, kestenTailProb P Y t` for `s ≥ 0`, and
   `∫ t in s₀..R, kestenTailProb P Y t / kestenTruncMean P Y t → +∞` as `R → +∞`.
2. **Adaptive truncated-sum recursion and potential bound**:
   Fixing `c > 0`, `m : ℕ`, and `B ≥ max 1 (s₀ / c)`, `kestenTruncSum m B c X` starts at `B` for
   `n ≤ m` and accumulates `X n` whenever `X n ≤ c * kestenTruncSum m B c X n`. Stopping when the
   cumulative conditional tail sum exceeds `M > 0`, independence and the integral potential
   `G x = ∫ t in B..x, (kestenTruncMean P (X 0) (c * max B t))⁻¹` give a stopped-sum expectation
   bound `≤ M + 1`, while Fatou's lemma forces non-summability of the tail probabilities along the
   truncated sums almost surely.
3. **Lévy's conditional Borel–Cantelli and main ratio theorems**:
   Applying `MeasureTheory.ae_mem_limsup_atTop_iff` to the natural
   filtration of `X` yields infinitely many exceedances over `c * kestenTruncSum`, which after
   letting `B → +∞` and taking a countable union over `c, m : ℕ` proves
   `kesten_frequently_mul_sum_lt`, `kesten_frequently_mul_sum_lt_of_lintegral_eq_top`,
   `kesten_ae_eventually_sum_pos`, `kesten_limsup_div_sum_eq_top_ennreal`, and
   `kesten_limsup_div_sum_eq_top_ereal`.
4. **Concrete witnesses**:
   A positive infinite-expectation witness via the St. Petersburg distribution `stPetersburgPMF` on
   `ℕ → ℕ` under `Measure.infinitePi`, and negative sharpness witnesses showing that finite
   expectation forces the ratio to converge to `0`.

## Main declarations

* `ProbabilityTheory.kestenTailProb`, `ProbabilityTheory.kestenTruncMean`,
  `ProbabilityTheory.kestenCapMean`, `ProbabilityTheory.kestenTruncSum`,
  `ProbabilityTheory.kestenPotential`: tail probability, truncated mean, capped mean, adaptive
  truncated partial sums, and integral potential.
* `ProbabilityTheory.not_integrable_iff_lintegral_ofReal_eq_top`,
  `ProbabilityTheory.kestenTailProb_pos_of_not_integrable`,
  `ProbabilityTheory.tendsto_kestenTruncMean_atTop`,
  `ProbabilityTheory.exists_pos_kestenTruncMean_pos`,
  `ProbabilityTheory.kestenCapMean_eq_kestenTruncMean_add`,
  `ProbabilityTheory.kestenTruncMean_le_kestenCapMean`,
  `ProbabilityTheory.tendsto_integral_kestenTailProb_div_kestenTruncMean_atTop`:
  infinite-expectation tail and truncated-mean divergence estimates.
* `ProbabilityTheory.kestenPotential_sub_le`,
  `ProbabilityTheory.ae_not_summable_kestenTailProb_kestenTruncSum`: potential increment bound and
  almost-sure divergence of truncated-sum tail probabilities.
* `ProbabilityTheory.kesten_frequently_mul_sum_lt`,
  `ProbabilityTheory.kesten_frequently_mul_sum_lt_of_lintegral_eq_top`,
  `ProbabilityTheory.kesten_ae_eventually_sum_pos`,
  `ProbabilityTheory.kesten_limsup_div_sum_eq_top_ennreal`,
  `ProbabilityTheory.kesten_limsup_div_sum_eq_top_ereal`: Kesten's ratio theorem in exceedance,
  positivity, `ℝ≥0∞`, and `EReal` forms.
* `ProbabilityTheory.stPetersburgPMF`, `ProbabilityTheory.exists_stPetersburg_kesten_witness`,
  `ProbabilityTheory.not_kesten_of_const_one`,
  `ProbabilityTheory.not_kesten_of_bernoulli_bounded`: positive St. Petersburg and negative
  integrable sharpness witnesses.

## References

* Noam Berger, Diana Conache, Anders Johansson, Anders Öberg, *Doeblin measures: uniqueness and
  mixing properties*, arXiv:2303.13891 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Tail probabilities, truncated means, and integral divergence -/

section TailAndTruncMean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The upper tail probability `P.real {ω | t < Y ω}` of a real random variable `Y`. -/
noncomputable def kestenTailProb (P : Measure Ω) (Y : Ω → ℝ) (t : ℝ) : ℝ :=
  P.real {ω | t < Y ω}

/-- Definitional unfolding of `kestenTailProb`. -/
theorem kestenTailProb_def (P : Measure Ω) (Y : Ω → ℝ) (t : ℝ) :
    kestenTailProb P Y t = P.real {ω | t < Y ω} := rfl

/-- `kestenTailProb` is nonnegative. -/
@[simp]
theorem kestenTailProb_nonneg (P : Measure Ω) (Y : Ω → ℝ) (t : ℝ) :
    0 ≤ kestenTailProb P Y t :=
  measureReal_nonneg

/-- `kestenTailProb` is at most `1` on any probability space. -/
theorem kestenTailProb_le_one (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (t : ℝ) :
    kestenTailProb P Y t ≤ 1 := by
  rw [kestenTailProb_def, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- `kestenTailProb` is antitone in the threshold `t`. -/
theorem kestenTailProb_antitone (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → ℝ) :
    Antitone (kestenTailProb P Y) := fun _ _ hst ↦
  measureReal_mono fun _ hω ↦ lt_of_le_of_lt hst hω

/-- The truncated expectation `∫ ω, Set.indicator {ω | Y ω ≤ s} Y ω ∂P` at threshold `s`. -/
noncomputable def kestenTruncMean (P : Measure Ω) (Y : Ω → ℝ) (s : ℝ) : ℝ :=
  ∫ ω, Set.indicator {ω | Y ω ≤ s} Y ω ∂P

/-- Definitional unfolding of `kestenTruncMean`. -/
theorem kestenTruncMean_def (P : Measure Ω) (Y : Ω → ℝ) (s : ℝ) :
    kestenTruncMean P Y s = ∫ ω, Set.indicator {ω | Y ω ≤ s} Y ω ∂P := rfl

private lemma integrable_indicator_le {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) (s : ℝ) :
    Integrable (Set.indicator {ω | Y ω ≤ s} Y) P := by
  refine Integrable.mono' (integrable_const (max s 0))
    (hmeas.indicator (hmeas measurableSet_Iic)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : Y ω ≤ s
  · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (hnn ω)]
    exact hω.trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hω, norm_zero]
    exact le_max_right _ _

/-- For a nonnegative random variable, `kestenTruncMean` is nonnegative. -/
theorem kestenTruncMean_nonneg (P : Measure Ω) {Y : Ω → ℝ} (hnn : ∀ ω, 0 ≤ Y ω) (s : ℝ) :
    0 ≤ kestenTruncMean P Y s :=
  integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hnn _) ω

/-- For a nonnegative measurable random variable on a finite measure space, `kestenTruncMean`
is monotone in the threshold `s`. -/
theorem kestenTruncMean_mono (P : Measure Ω) [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) :
    Monotone (kestenTruncMean P Y) := fun s₁ s₂ hs ↦ by
  refine integral_mono (integrable_indicator_le hmeas hnn s₁)
    (integrable_indicator_le hmeas hnn s₂) fun ω ↦ ?_
  by_cases h1 : Y ω ≤ s₁
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (h1.trans hs)]
  · rw [Set.indicator_of_notMem h1]
    exact Set.indicator_nonneg (fun _ _ ↦ hnn _) ω

/-- The capped expectation `∫ t in (0 : ℝ)..s, kestenTailProb P Y t` obtained by integrating the
tail probability from `0` to `s`. -/
noncomputable def kestenCapMean (P : Measure Ω) (Y : Ω → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, kestenTailProb P Y t

/-- Definitional unfolding of `kestenCapMean`. -/
theorem kestenCapMean_def (P : Measure Ω) (Y : Ω → ℝ) (s : ℝ) :
    kestenCapMean P Y s = ∫ t in (0 : ℝ)..s, kestenTailProb P Y t := rfl

private lemma intervalIntegrable_kestenTailProb (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → ℝ) (a b : ℝ) :
    IntervalIntegrable (kestenTailProb P Y) volume a b :=
  (kestenTailProb_antitone P Y).intervalIntegrable

/-- `kestenCapMean P Y` is continuous on `ℝ` for any finite measure `P`. -/
theorem kestenCapMean_continuous (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → ℝ) :
    Continuous (kestenCapMean P Y) := by
  change Continuous fun b ↦ ∫ t in (0 : ℝ)..b, kestenTailProb P Y t
  exact intervalIntegral.continuous_primitive (intervalIntegrable_kestenTailProb P Y) 0

/-- `kestenCapMean P Y` is monotone nondecreasing on `[0, ∞)`. -/
theorem kestenCapMean_monoOn (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → ℝ) :
    MonotoneOn (kestenCapMean P Y) (Set.Ici 0) := fun a _ b _ hab ↦ by
  rw [kestenCapMean_def, kestenCapMean_def, ← sub_nonneg,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_kestenTailProb P Y 0 b) (intervalIntegrable_kestenTailProb P Y 0 a)]
  exact intervalIntegral.integral_nonneg hab fun t _ ↦ kestenTailProb_nonneg P Y t

/-- For a nonnegative measurable random variable `Y` on a measure space `(Ω, P)`, failure of
Bochner integrability is equivalent to `∫⁻ ω, ENNReal.ofReal (Y ω) ∂P = ⊤`. -/
theorem not_integrable_iff_lintegral_ofReal_eq_top {P : Measure Ω} {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) :
    ¬ Integrable Y P ↔ ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P = ⊤ := by
  have h_eq : ∫⁻ ω, ‖Y ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P :=
    lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (hnn ω)
  rw [Integrable, and_iff_right hmeas.aestronglyMeasurable, HasFiniteIntegral, h_eq,
    lt_top_iff_ne_top, not_not]

/-- A nonnegative measurable non-integrable random variable on a finite measure space has
strictly positive tail probability `0 < kestenTailProb P Y t` at every threshold `t : ℝ`. -/
theorem kestenTailProb_pos_of_not_integrable {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) (hnint : ¬ Integrable Y P) (t : ℝ) :
    0 < kestenTailProb P Y t := by
  by_contra hle
  have h0 : kestenTailProb P Y t = 0 := le_antisymm (not_lt.mp hle) (kestenTailProb_nonneg P Y t)
  rw [kestenTailProb_def, measureReal_eq_zero_iff] at h0
  have hae : ∀ᵐ ω ∂P, Y ω ≤ t :=
    (measure_eq_zero_iff_ae_notMem.mp h0).mono fun ω hω ↦ not_lt.mp hω
  refine hnint (Integrable.mono' (integrable_const (max t 0)) hmeas.aestronglyMeasurable ?_)
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (hnn ω)]
  exact hω.trans (le_max_left _ _)

/-- For a nonnegative measurable non-integrable random variable on a finite measure space,
`kestenTruncMean P Y s → +∞` as `s → +∞`. -/
theorem tendsto_kestenTruncMean_atTop {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) (hnint : ¬ Integrable Y P) :
    Tendsto (kestenTruncMean P Y) atTop atTop := by
  have hlint : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P = ⊤ :=
    (not_integrable_iff_lintegral_ofReal_eq_top hmeas hnn).mp hnint
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Set.indicator {ω | Y ω ≤ (n : ℝ)} Y ω)
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    ENNReal.measurable_ofReal.comp (hmeas.indicator (hmeas measurableSet_Iic))
  have hf_mono : Monotone f := fun m n hmn ω ↦ by
    apply ENNReal.ofReal_le_ofReal
    by_cases hm : Y ω ≤ (m : ℝ)
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hm.trans (Nat.cast_le.mpr hmn))]
    · rw [Set.indicator_of_notMem hm]
      exact Set.indicator_nonneg (fun _ _ ↦ hnn _) ω
  have hf_sup : (fun ω ↦ ⨆ n : ℕ, f n ω) = fun ω ↦ ENNReal.ofReal (Y ω) := by
    ext ω
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (Set.indicator_le_self' (fun _ _ ↦ hnn _) ω)) ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (Y ω)
    refine le_iSup_of_le N ?_
    change ENNReal.ofReal (Y ω) ≤ ENNReal.ofReal (Set.indicator {ω | Y ω ≤ (N : ℝ)} Y ω)
    rw [Set.indicator_of_mem hN]
  have h_sup_eq : (⨆ n : ℕ, ∫⁻ ω, f n ω ∂P) = ⊤ := by
    rw [← lintegral_iSup hf_meas hf_mono]
    simpa only [hf_sup] using hlint
  have h_eq_nat : ∀ n : ℕ, ENNReal.ofReal (kestenTruncMean P Y n) = ∫⁻ ω, f n ω ∂P := fun n ↦
    ofReal_integral_eq_lintegral_ofReal (integrable_indicator_le hmeas hnn n)
      (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hnn _) ω)
  have h_sup_nat : (⨆ n : ℕ, ENNReal.ofReal (kestenTruncMean P Y n)) = ⊤ := by
    simpa only [h_eq_nat] using h_sup_eq
  rw [tendsto_atTop_atTop]
  intro M
  have hM_lt_top : ENNReal.ofReal (max M 1) < ⨆ n : ℕ, ENNReal.ofReal (kestenTruncMean P Y n) := by
    rw [h_sup_nat]; exact ENNReal.ofReal_lt_top
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hM_lt_top
  refine ⟨N, fun s hs ↦ ?_⟩
  have hlt : max M 1 < kestenTruncMean P Y N := by
    by_contra hnot
    exact (ENNReal.ofReal_le_ofReal (not_lt.mp hnot)).not_gt hN
  exact (le_max_left M 1).trans (hlt.le.trans (kestenTruncMean_mono P hmeas hnn hs))

/-- Existence of a strictly positive threshold `s₀ > 0` with `0 < kestenTruncMean P Y s₀`. -/
theorem exists_pos_kestenTruncMean_pos {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) (hnint : ¬ Integrable Y P) :
    ∃ s₀ > 0, 0 < kestenTruncMean P Y s₀ := by
  obtain ⟨R, hR⟩ := tendsto_atTop_atTop.mp (tendsto_kestenTruncMean_atTop hmeas hnn hnint) 1
  exact ⟨max R 1, by positivity, lt_of_lt_of_le zero_lt_one (hR (max R 1) (le_max_left _ _))⟩

/-- Exact capped-mean decomposition for `s ≥ 0`:
`kestenCapMean P Y s = kestenTruncMean P Y s + s * kestenTailProb P Y s`. -/
theorem kestenCapMean_eq_kestenTruncMean_add {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) {s : ℝ} (hs : 0 ≤ s) :
    kestenCapMean P Y s = kestenTruncMean P Y s + s * kestenTailProb P Y s := by
  let Z : Ω → ℝ := fun ω ↦ min (Y ω) s
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ le_min (hnn ω) hs
  have hZ_int : Integrable Z P :=
    Integrable.mono' (integrable_const s) (hmeas.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hZ_nn ω)]; exact min_le_right _ _)
  have hZ_split : (fun ω ↦ Z ω) = fun ω ↦
      Set.indicator {ω | Y ω ≤ s} Y ω + Set.indicator {ω | s < Y ω} (fun _ ↦ s) ω := by
    ext ω
    by_cases hω : Y ω ≤ s
    · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (not_lt.mpr hω), add_zero]
      exact min_eq_left hω
    · have hlt : s < Y ω := lt_of_not_ge hω
      rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hlt, zero_add]
      exact min_eq_right hlt.le
  have hmset : MeasurableSet {ω | s < Y ω} := hmeas measurableSet_Ioi
  have hint_tail : Integrable (Set.indicator {ω | s < Y ω} (fun _ ↦ s)) P :=
    (integrable_const s).indicator hmset
  have h_lhs : ∫ ω, Z ω ∂P = kestenTruncMean P Y s + s * kestenTailProb P Y s := by
    rw [hZ_split, integral_add (integrable_indicator_le hmeas hnn s) hint_tail]
    congr 1
    rw [integral_indicator_const _ hmset, smul_eq_mul, mul_comm, kestenTailProb_def]
  have h_eq_ioc : ∫ t in Set.Ioi 0, P.real {ω | t < Z ω} =
      ∫ t in Set.Ioc 0 s, P.real {ω | t < Z ω} := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
      Set.Ioc_subset_Ioi_self (ae_of_all _ fun t ht ↦ ?_)
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht
    have hem : {ω | t < Z ω} = ∅ := by
      ext ω; simp only [Z, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (min_le_right _ _).trans (ht.2 ht.1).le
    rw [hem, measureReal_empty]
  have h_eq_tail : ∫ t in Set.Ioc 0 s, P.real {ω | t < Z ω} =
      ∫ t in Set.Ioc 0 s, kestenTailProb P Y t := by
    refine setIntegral_congr_ae measurableSet_Ioc ((volume.ae_ne s).mono fun t hne ht ↦ ?_)
    have hts : t < s := lt_of_le_of_ne ht.2 hne
    congr 1; ext ω; simp only [Z, Set.mem_ofPred_eq, lt_min_iff, hts, and_true]
  rw [← h_lhs, hZ_int.integral_eq_integral_meas_lt (ae_of_all _ hZ_nn), h_eq_ioc, h_eq_tail,
    ← intervalIntegral.integral_of_le hs, kestenCapMean_def]

/-- Truncated-mean upper bound by `kestenCapMean` for `s ≥ 0`. -/
theorem kestenTruncMean_le_kestenCapMean {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) {s : ℝ} (hs : 0 ≤ s) :
    kestenTruncMean P Y s ≤ kestenCapMean P Y s := by
  rw [kestenCapMean_eq_kestenTruncMean_add hmeas hnn hs]
  exact le_add_of_nonneg_right (mul_nonneg hs (kestenTailProb_nonneg P Y s))

private lemma antitoneOn_tailProb_div_truncMean {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) {s₀ : ℝ} (hs₀ : 0 < kestenTruncMean P Y s₀) :
    AntitoneOn (fun t ↦ kestenTailProb P Y t / kestenTruncMean P Y t) (Set.Ici s₀) := by
  intro a ha b _ hab
  have ha_pos : 0 < kestenTruncMean P Y a := hs₀.trans_le (kestenTruncMean_mono P hmeas hnn ha)
  exact div_le_div₀ (kestenTailProb_nonneg P Y a) (kestenTailProb_antitone P Y hab) ha_pos
    (kestenTruncMean_mono P hmeas hnn hab)

private lemma intervalIntegrable_tailProb_div_truncMean {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) {s₀ a b : ℝ}
    (hs₀ : 0 < kestenTruncMean P Y s₀) (ha : s₀ ≤ a) (hb : s₀ ≤ b) :
    IntervalIntegrable (fun t ↦ kestenTailProb P Y t / kestenTruncMean P Y t) volume a b := by
  refine ((antitoneOn_tailProb_div_truncMean hmeas hnn hs₀).mono ?_).intervalIntegrable
  intro t ht
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at ht; exact ha.trans ht.1
  · rw [Set.uIcc_of_ge hba] at ht; exact hb.trans ht.1

/-- Divergence of the tail-to-truncated-mean integral:
`Tendsto (fun R ↦ ∫ t in s₀..R, kestenTailProb P Y t / kestenTruncMean P Y t) atTop atTop`. -/
theorem tendsto_integral_kestenTailProb_div_kestenTruncMean_atTop {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω)
    (hnint : ¬ Integrable Y P) {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_mean : 0 < kestenTruncMean P Y s₀) :
    Tendsto (fun R ↦ ∫ t in s₀..R, kestenTailProb P Y t / kestenTruncMean P Y t) atTop atTop := by
  have hcap_top : Tendsto (kestenCapMean P Y) atTop atTop :=
    tendsto_atTop_mono' atTop
      (eventually_ge_atTop 0 |>.mono fun s hs ↦ kestenTruncMean_le_kestenCapMean hmeas hnn hs)
      (tendsto_kestenTruncMean_atTop hmeas hnn hnint)
  have hstep : ∀ k : ℕ, ∃ R ≥ s₀, (k : ℝ) / 2 ≤
      ∫ t in s₀..R, kestenTailProb P Y t / kestenTruncMean P Y t := by
    intro k
    induction k with
    | zero => exact ⟨s₀, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨R, hRs₀, hkR⟩ := ih
      have hR_nn : 0 ≤ R := hs₀_pos.le.trans hRs₀
      have hcapR_pos : 0 < kestenCapMean P Y R :=
        (hs₀_mean.trans_le (kestenTruncMean_mono P hmeas hnn hRs₀)).trans_le
          (kestenTruncMean_le_kestenCapMean hmeas hnn hR_nn)
      obtain ⟨R', hRR', hcapR'⟩ := intermediate_value_Ici
        (kestenCapMean_continuous P Y).continuousOn hcap_top
        (show kestenCapMean P Y R ≤ 2 * kestenCapMean P Y R by linarith)
      have hR's₀ : s₀ ≤ R' := hRs₀.trans hRR'
      have hmono_int : (∫ t in R..R', kestenTailProb P Y t / kestenCapMean P Y R') ≤
          ∫ t in R..R', kestenTailProb P Y t / kestenTruncMean P Y t := by
        refine intervalIntegral.integral_mono_on hRR'
          ((intervalIntegrable_kestenTailProb P Y R R').div_const _)
          (intervalIntegrable_tailProb_div_truncMean hmeas hnn hs₀_mean hRs₀ hR's₀) fun t ht ↦ ?_
        have hts₀ : s₀ ≤ t := hRs₀.trans ht.1
        exact div_le_div_of_nonneg_left (kestenTailProb_nonneg P Y t)
          (hs₀_mean.trans_le (kestenTruncMean_mono P hmeas hnn hts₀))
          ((kestenTruncMean_le_kestenCapMean hmeas hnn (hs₀_pos.le.trans hts₀)).trans
            (kestenCapMean_monoOn P Y (hs₀_pos.le.trans hts₀) (hR_nn.trans hRR') ht.2))
      have hdiv_eq : (∫ t in R..R', kestenTailProb P Y t / kestenCapMean P Y R') = 1 / 2 := by
        rw [intervalIntegral.integral_div, ← intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_kestenTailProb P Y 0 R') (intervalIntegrable_kestenTailProb P Y 0 R),
          ← kestenCapMean_def, ← kestenCapMean_def, hcapR']
        field_simp [hcapR_pos.ne']; ring
      have h_add := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tailProb_div_truncMean hmeas hnn hs₀_mean le_rfl hRs₀)
        (intervalIntegrable_tailProb_div_truncMean hmeas hnn hs₀_mean hRs₀ hR's₀)
      refine ⟨R', hR's₀, ?_⟩
      rw [← h_add]; push_cast; linarith [hmono_int, hdiv_eq]
  rw [tendsto_atTop_atTop]
  intro A
  obtain ⟨k, _⟩ := exists_nat_gt (2 * A)
  obtain ⟨R₀, hR₀s₀, hkR₀⟩ := hstep k
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have hnn_int : 0 ≤ ∫ t in R₀..R, kestenTailProb P Y t / kestenTruncMean P Y t :=
    intervalIntegral.integral_nonneg hR fun t _ ↦ div_nonneg (kestenTailProb_nonneg P Y t)
      (kestenTruncMean_nonneg P hnn t)
  have h_add := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tailProb_div_truncMean hmeas hnn hs₀_mean le_rfl hR₀s₀)
    (intervalIntegrable_tailProb_div_truncMean hmeas hnn hs₀_mean hR₀s₀ (hR₀s₀.trans hR))
  rw [← h_add]; linarith

end TailAndTruncMean

/-! ### 2. Truncated partial sums, integral potential, and stopped-sum bound -/

section TruncSum

variable {Ω : Type*}

/-- Adaptive truncated partial sum starting at `B` for `n ≤ m` and accumulating `X n ω` for
`n ≥ m` whenever `X n ω ≤ c * kestenTruncSum m B c X n ω`. -/
noncomputable def kestenTruncSum (m : ℕ) (B c : ℝ) (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => B
  | n + 1, ω =>
    if n < m then B
    else kestenTruncSum m B c X n ω +
      if X n ω ≤ c * kestenTruncSum m B c X n ω then X n ω else 0

/-- At index `0`, `kestenTruncSum` equals `B`. -/
@[simp]
theorem kestenTruncSum_zero (m : ℕ) (B c : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    kestenTruncSum m B c X 0 ω = B := rfl

/-- For `n ≤ m`, `kestenTruncSum m B c X n ω = B`. -/
theorem kestenTruncSum_of_le {m n : ℕ} (hnm : n ≤ m) (B c : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    kestenTruncSum m B c X n ω = B := by
  cases n with
  | zero => rfl
  | succ k => simp [kestenTruncSum, show k < m by omega]

/-- One-step recurrence for `kestenTruncSum` when `m ≤ n`. -/
theorem kestenTruncSum_succ_of_le {m n : ℕ} (hmn : m ≤ n) (B c : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    kestenTruncSum m B c X (n + 1) ω = kestenTruncSum m B c X n ω +
      if X n ω ≤ c * kestenTruncSum m B c X n ω then X n ω else 0 := by
  simp [kestenTruncSum, not_lt.mpr hmn]

private lemma kestenTruncSum_mono_step (m : ℕ) (B c : ℝ) {X : ℕ → Ω → ℝ}
    (hnn : ∀ n ω, 0 ≤ X n ω) (n : ℕ) (ω : Ω) :
    kestenTruncSum m B c X n ω ≤ kestenTruncSum m B c X (n + 1) ω := by
  by_cases hnm : n < m
  · rw [kestenTruncSum_of_le hnm.le, kestenTruncSum_of_le hnm]
  · rw [kestenTruncSum_succ_of_le (not_lt.mp hnm)]
    exact le_add_of_nonneg_right (by split_ifs <;> [exact hnn n ω; exact le_rfl])

private lemma kestenTruncSum_mono_nat (m : ℕ) (B c : ℝ) {X : ℕ → Ω → ℝ}
    (hnn : ∀ n ω, 0 ≤ X n ω) (ω : Ω) :
    Monotone (fun n ↦ kestenTruncSum m B c X n ω) :=
  monotone_nat_of_le_succ fun n ↦ kestenTruncSum_mono_step m B c hnn n ω

private lemma le_kestenTruncSum (m : ℕ) (B c : ℝ) {X : ℕ → Ω → ℝ}
    (hnn : ∀ n ω, 0 ≤ X n ω) (n : ℕ) (ω : Ω) :
    B ≤ kestenTruncSum m B c X n ω :=
  (kestenTruncSum_zero m B c X ω).symm.trans_le
    (kestenTruncSum_mono_nat m B c hnn ω (Nat.zero_le n))

private lemma kestenTruncSum_le_pow (m : ℕ) {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    {X : ℕ → Ω → ℝ} (hnn : ∀ n ω, 0 ≤ X n ω) (n : ℕ) (ω : Ω) :
    kestenTruncSum m B c X n ω ≤ B * (1 + c) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hkm : k < m
    · rw [kestenTruncSum_of_le hkm]
      exact le_mul_of_one_le_right hB (one_le_pow₀ (by linarith))
    · rw [kestenTruncSum_succ_of_le (not_lt.mp hkm)]
      have hSk_nn : 0 ≤ kestenTruncSum m B c X k ω := hB.trans (le_kestenTruncSum m B c hnn k ω)
      have hstep : (if X k ω ≤ c * kestenTruncSum m B c X k ω then X k ω else 0) ≤
          c * kestenTruncSum m B c X k ω := by
        split_ifs with h
        · exact h
        · exact mul_nonneg hc hSk_nn
      calc
        kestenTruncSum m B c X k ω +
            (if X k ω ≤ c * kestenTruncSum m B c X k ω then X k ω else 0)
          ≤ (1 + c) * kestenTruncSum m B c X k ω := by linarith
        _ ≤ (1 + c) * (B * (1 + c) ^ k) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = B * (1 + c) ^ (k + 1) := by rw [pow_succ']; ring

private lemma measurable_add_ite_le_wrt {m : MeasurableSpace Ω} {f g : Ω → ℝ} (c : ℝ)
    (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ f ω + if g ω ≤ c * f ω then g ω else 0) := by
  have hset : MeasurableSet[m] {ω | g ω ≤ c * f ω} := by
    have heq : {ω | g ω ≤ c * f ω} = (fun ω ↦ g ω - c * f ω) ⁻¹' Set.Iic 0 := by
      ext ω; exact sub_nonpos.symm
    rw [heq]
    exact (hg.sub (hf.const_mul c)) measurableSet_Iic
  exact hf.add (hg.ite hset measurable_const)

private lemma measurable_sub_const_mul_wrt {m : MeasurableSpace Ω} {f g : Ω → ℝ} (c : ℝ)
    (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ f ω - c * g ω) :=
  hf.sub (hg.const_mul c)

end TruncSum

section TruncSumAndPotential

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integral potential `G(x) = ∫ t in B..x, (kestenTruncMean P Y (c * max B t))⁻¹`, which equals
`∫ t in B..x, (kestenTruncMean P Y (c * t))⁻¹` for `x ≥ B`. -/
noncomputable def kestenPotential (P : Measure Ω) (Y : Ω → ℝ) (B c x : ℝ) : ℝ :=
  ∫ t in B..x, (kestenTruncMean P Y (c * max B t))⁻¹

/-- Definitional unfolding of `kestenPotential`. -/
theorem kestenPotential_def (P : Measure Ω) (Y : Ω → ℝ) (B c x : ℝ) :
    kestenPotential P Y B c x = ∫ t in B..x, (kestenTruncMean P Y (c * max B t))⁻¹ := rfl

private lemma antitone_inv_kestenTruncMean {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) {B c s₀ : ℝ} (hc : 0 < c) (hs₀ : s₀ ≤ c * B)
    (hs₀_pos : 0 < kestenTruncMean P Y s₀) :
    Antitone (fun t ↦ (kestenTruncMean P Y (c * max B t))⁻¹) := fun t₁ t₂ ht ↦ by
  have hm1 : 0 < kestenTruncMean P Y (c * max B t₁) :=
    hs₀_pos.trans_le (kestenTruncMean_mono P hmeas hnn
      (hs₀.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le)))
  exact inv_anti₀ hm1 (kestenTruncMean_mono P hmeas hnn
    (mul_le_mul_of_nonneg_left (max_le_max_left B ht) hc.le))

private lemma intervalIntegrable_kestenPotential_integrand {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) {B c s₀ : ℝ} (hc : 0 < c)
    (hs₀ : s₀ ≤ c * B) (hs₀_pos : 0 < kestenTruncMean P Y s₀) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ (kestenTruncMean P Y (c * max B t))⁻¹) volume a b :=
  (antitone_inv_kestenTruncMean hmeas hnn hc hs₀ hs₀_pos).intervalIntegrable

private lemma continuous_kestenPotential {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) {B c s₀ : ℝ} (hc : 0 < c) (hs₀ : s₀ ≤ c * B)
    (hs₀_pos : 0 < kestenTruncMean P Y s₀) :
    Continuous (kestenPotential P Y B c) := by
  change Continuous fun x ↦ ∫ t in B..x, (kestenTruncMean P Y (c * max B t))⁻¹
  exact intervalIntegral.continuous_primitive
    (intervalIntegrable_kestenPotential_integrand hmeas hnn hc hs₀ hs₀_pos) B

/-- Potential increment upper bound: for `B ≤ y ≤ x`, `c > 0`, and `s₀ ≤ c * B` with
`0 < kestenTruncMean P Y s₀`,
`kestenPotential P Y B c x - kestenPotential P Y B c y ≤ (x - y) / kestenTruncMean P Y (c * y)`. -/
theorem kestenPotential_sub_le {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) {B c s₀ x y : ℝ} (hc : 0 < c)
    (hs₀ : s₀ ≤ c * B) (hs₀_pos : 0 < kestenTruncMean P Y s₀) (hyB : B ≤ y) (hyx : y ≤ x) :
    kestenPotential P Y B c x - kestenPotential P Y B c y ≤
      (x - y) / kestenTruncMean P Y (c * y) := by
  rw [kestenPotential_def, kestenPotential_def, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_kestenPotential_integrand hmeas hnn hc hs₀ hs₀_pos B x)
    (intervalIntegrable_kestenPotential_integrand hmeas hnn hc hs₀ hs₀_pos B y)]
  have hy_pos : 0 < kestenTruncMean P Y (c * y) :=
    hs₀_pos.trans_le (kestenTruncMean_mono P hmeas hnn
      (hs₀.trans (mul_le_mul_of_nonneg_left hyB hc.le)))
  have hmono := intervalIntegral.integral_mono_on hyx
    (intervalIntegrable_kestenPotential_integrand hmeas hnn hc hs₀ hs₀_pos y x)
    intervalIntegrable_const fun t ht ↦ by
      rw [max_eq_right (hyB.trans ht.1)]
      exact inv_anti₀ hy_pos (kestenTruncMean_mono P hmeas hnn
        (mul_le_mul_of_nonneg_left ht.1 hc.le))
  simpa [div_eq_mul_inv, smul_eq_mul] using hmono

private lemma sum_Ico_stopped_le {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (m N : ℕ) :
    ∑ k ∈ Finset.Ico m N, (if ∑ j ∈ Finset.Ico m k, a j ≤ M then a k else 0) ≤ M + 1 := by
  induction N with
  | zero => simp; linarith
  | succ N ih =>
    by_cases hNm : N < m
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]; linarith
    · have hmN : m ≤ N := not_lt.mp hNm
      rw [Finset.sum_Ico_succ_top hmN]
      by_cases hact : ∑ j ∈ Finset.Ico m N, a j ≤ M
      · have hprev : ∀ k ∈ Finset.Ico m N,
            (if ∑ j ∈ Finset.Ico m k, a j ≤ M then a k else 0) = a k := fun k hk ↦ by
          have hsub : ∑ j ∈ Finset.Ico m k, a j ≤ ∑ j ∈ Finset.Ico m N, a j :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (Finset.mem_Ico.mp hk).2.le) fun _ _ _ ↦ ha0 _
          simp only [hsub.trans hact, ↓reduceIte]
        rw [Finset.sum_congr rfl hprev]
        simp only [hact, ↓reduceIte]
        linarith [ha1 N]
      · simp only [hact, ↓reduceIte, add_zero]
        exact ih

@[instance_reducible]
private def kestenPastSigma (X : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (X n)) :
    ℕ → MeasurableSpace Ω
  | 0 => ⊥
  | r + 1 => Filtration.natural X (fun n ↦ (hmeas n).stronglyMeasurable) r

private lemma kestenPastSigma_le (X : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (X n)) (k : ℕ) :
    kestenPastSigma X hmeas k ≤ ‹MeasurableSpace Ω› := by
  cases k with
  | zero => exact bot_le
  | succ r => exact (Filtration.natural X (fun n ↦ (hmeas n).stronglyMeasurable)).le r

private lemma kestenPastSigma_le_natural (X : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (X n))
    (k : ℕ) :
    kestenPastSigma X hmeas k ≤
      Filtration.natural X (fun n ↦ (hmeas n).stronglyMeasurable) k := by
  cases k with
  | zero => exact bot_le
  | succ r =>
    exact (Filtration.natural X (fun n ↦ (hmeas n).stronglyMeasurable)).mono (Nat.le_succ r)

private lemma measurable_natural_coord (X : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (X n))
    (k : ℕ) :
    Measurable[Filtration.natural X (fun n ↦ (hmeas n).stronglyMeasurable) k] (X k) :=
  (comap_measurable (X k)).mono
    (le_iSup₂ (f := fun j _ ↦ MeasurableSpace.comap (X j) inferInstance) k le_rfl) le_rfl

private lemma measurable_kestenTruncSum_past (m : ℕ) (B c : ℝ) (X : ℕ → Ω → ℝ)
    (hmeas : ∀ n, Measurable (X n)) (k : ℕ) :
    Measurable[kestenPastSigma X hmeas k] (kestenTruncSum m B c X k) := by
  induction k with
  | zero => exact measurable_const
  | succ r ih =>
    by_cases hrm : r < m
    · have heq : kestenTruncSum m B c X (r + 1) = fun _ ↦ B := by
        ext ω; exact kestenTruncSum_of_le hrm B c X ω
      rw [heq]; exact measurable_const
    · have heq : kestenTruncSum m B c X (r + 1) = fun ω ↦ kestenTruncSum m B c X r ω +
          if X r ω ≤ c * kestenTruncSum m B c X r ω then X r ω else 0 := by
        ext ω; exact kestenTruncSum_succ_of_le (not_lt.mp hrm) B c X ω
      rw [heq]
      exact measurable_add_ite_le_wrt c (ih.mono (kestenPastSigma_le_natural X hmeas r) le_rfl)
        (measurable_natural_coord X hmeas r)

private lemma measurable_kestenTruncSum (m : ℕ) (B c : ℝ) (X : ℕ → Ω → ℝ)
    (hmeas : ∀ n, Measurable (X n)) (k : ℕ) :
    Measurable (kestenTruncSum m B c X k) :=
  (measurable_kestenTruncSum_past m B c X hmeas k).mono (kestenPastSigma_le X hmeas k) le_rfl

private lemma indep_comap_kestenPastSigma {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P) (k : ℕ) :
    Indep (MeasurableSpace.comap (X k) inferInstance) (kestenPastSigma X hmeas k) P := by
  cases k with
  | zero => exact indep_bot_right _
  | succ r =>
    exact hindep.indep_comap_natural_of_lt (fun n ↦ (hmeas n).stronglyMeasurable)
      (Nat.lt_succ_self r)

private lemma intervalIntegrable_tailProb_div_truncMean_mul {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) {B c s₀ a b : ℝ} (hc : 0 < c)
    (hs₀ : s₀ ≤ c * B) (hs₀_pos : 0 < kestenTruncMean P Y s₀) (ha : B ≤ a) (hb : B ≤ b) :
    IntervalIntegrable (fun t ↦ kestenTailProb P Y (c * t) / kestenTruncMean P Y (c * t))
      volume a b := by
  have hanti : AntitoneOn
      (fun t ↦ kestenTailProb P Y (c * t) / kestenTruncMean P Y (c * t)) (Set.Ici B) := by
    intro t₁ ht₁ t₂ _ ht
    have h12 : c * t₁ ≤ c * t₂ := mul_le_mul_of_nonneg_left ht hc.le
    have hs1 : s₀ ≤ c * t₁ := hs₀.trans (mul_le_mul_of_nonneg_left ht₁ hc.le)
    exact antitoneOn_tailProb_div_truncMean hmeas hnn hs₀_pos hs1 (hs1.trans h12) h12
  refine (hanti.mono ?_).intervalIntegrable
  intro t ht
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at ht; exact ha.trans ht.1
  · rw [Set.uIcc_of_ge hba] at ht; exact hb.trans ht.1

private lemma tendsto_integral_tailProb_div_truncMean_mul {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} (hmeas : Measurable Y) (hnn : ∀ ω, 0 ≤ Y ω) (hnint : ¬ Integrable Y P)
    {B c s₀ : ℝ} (hc : 0 < c) (hs₀_pos : 0 < s₀) (hs₀_mean : 0 < kestenTruncMean P Y s₀)
    (hBc : s₀ ≤ c * B) :
    Tendsto (fun R ↦ ∫ t in B..R, kestenTailProb P Y (c * t) / kestenTruncMean P Y (c * t))
      atTop atTop := by
  have h_eq : ∀ R ≥ B, (∫ t in B..R, kestenTailProb P Y (c * t) / kestenTruncMean P Y (c * t)) =
      c⁻¹ * (∫ u in s₀..(c * R), kestenTailProb P Y u / kestenTruncMean P Y u) -
        c⁻¹ * (∫ u in s₀..(c * B), kestenTailProb P Y u / kestenTruncMean P Y u) := fun R hR ↦ by
    rw [intervalIntegral.integral_comp_mul_left
        (fun u ↦ kestenTailProb P Y u / kestenTruncMean P Y u) hc.ne',
      smul_eq_mul, ← mul_sub, intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_tailProb_div_truncMean hmeas hnn hs₀_mean le_rfl
          (hBc.trans (mul_le_mul_of_nonneg_left hR hc.le)))
        (intervalIntegrable_tailProb_div_truncMean hmeas hnn hs₀_mean le_rfl hBc)]
  have h_lim : Tendsto (fun R ↦
      c⁻¹ * (∫ u in s₀..(c * R), kestenTailProb P Y u / kestenTruncMean P Y u) +
        -(c⁻¹ * (∫ u in s₀..(c * B), kestenTailProb P Y u / kestenTruncMean P Y u)))
      atTop atTop :=
    (((tendsto_integral_kestenTailProb_div_kestenTruncMean_atTop hmeas hnn hnint hs₀_pos
      hs₀_mean).comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop
      (inv_pos.mpr hc)).atTop_add tendsto_const_nhds
  exact h_lim.congr' ((eventually_ge_atTop B).mono fun R hR ↦ by simp [h_eq R hR, sub_eq_add_neg])

private lemma measurableSet_kestenActive {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (m : ℕ) (B c Mval : ℝ) (k : ℕ) :
    MeasurableSet[kestenPastSigma X hmeas k]
      {ω | ∑ j ∈ Finset.Ico m k,
        kestenTailProb P (X 0) (c * kestenTruncSum m B c X j ω) ≤ Mval} := by
  cases k with
  | zero =>
    simp only [Finset.Ico_eq_empty_of_le (Nat.zero_le m), Finset.sum_empty]
    exact MeasurableSet.const _
  | succ r =>
    let ℱ := Filtration.natural X (fun n ↦ (hmeas n).stronglyMeasurable)
    have hp_meas : Measurable (kestenTailProb P (X 0)) :=
      (kestenTailProb_antitone P (X 0)).measurable
    have hsum_meas : Measurable[ℱ r] (fun ω ↦ ∑ j ∈ Finset.Ico m (r + 1),
        kestenTailProb P (X 0) (c * kestenTruncSum m B c X j ω)) := by
      refine Finset.measurable_sum (m := ℱ r) _ fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hSj : Measurable[ℱ r] (kestenTruncSum m B c X j) :=
        (measurable_kestenTruncSum_past m B c X hmeas j).mono
          ((kestenPastSigma_le_natural X hmeas j).trans (ℱ.mono hjr)) le_rfl
      exact hp_meas.comp (hSj.const_mul c)
    exact hsum_meas measurableSet_Iic

private lemma kestenPotential_step_nonneg {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hnn : ∀ n ω, 0 ≤ X n ω) {B c s₀ : ℝ} (hc : 0 < c)
    (hBc : s₀ ≤ c * B) (hs₀_mean : 0 < kestenTruncMean P (X 0) s₀) (m k : ℕ) (ω : Ω) :
    0 ≤ kestenPotential P (X 0) B c (kestenTruncSum m B c X (k + 1) ω) -
      kestenPotential P (X 0) B c (kestenTruncSum m B c X k ω) := by
  have hsub := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_kestenPotential_integrand (hmeas 0) (hnn 0) hc hBc hs₀_mean B
      (kestenTruncSum m B c X (k + 1) ω))
    (intervalIntegrable_kestenPotential_integrand (hmeas 0) (hnn 0) hc hBc hs₀_mean B
      (kestenTruncSum m B c X k ω))
  rw [kestenPotential_def, kestenPotential_def, hsub]
  exact intervalIntegral.integral_nonneg (kestenTruncSum_mono_step m B c hnn k ω)
    fun _ _ ↦ inv_nonneg.mpr (kestenTruncMean_nonneg P (hnn 0) _)

private lemma integral_stoppedStep_le {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hnn : ∀ n ω, 0 ≤ X n ω) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) {c s₀ B : ℝ} (hc : 0 < c) (hB0 : 0 ≤ B)
    (hBc : s₀ ≤ c * B) (hs₀_mean : 0 < kestenTruncMean P (X 0) s₀) (m : ℕ) (Mval : ℝ)
    {k : ℕ} (hmk : m ≤ k) :
    let S := kestenTruncSum m B c X
    let active : Ω → Prop := fun ω ↦
      ∑ j ∈ Finset.Ico m k, kestenTailProb P (X 0) (c * S j ω) ≤ Mval
    Integrable (fun ω ↦ if active ω then kestenTailProb P (X 0) (c * S k ω) *
      (kestenPotential P (X 0) B c (S (k + 1) ω) - kestenPotential P (X 0) B c (S k ω)) else 0) P ∧
    ∫ ω, (if active ω then kestenTailProb P (X 0) (c * S k ω) *
      (kestenPotential P (X 0) B c (S (k + 1) ω) - kestenPotential P (X 0) B c (S k ω)) else 0) ∂P ≤
      ∫ ω, (if active ω then kestenTailProb P (X 0) (c * S k ω) else 0) ∂P := by
  intro S active
  let p := kestenTailProb P (X 0)
  let μ := kestenTruncMean P (X 0)
  let G := kestenPotential P (X 0) B c
  have hp_meas : Measurable p := (kestenTailProb_antitone P (X 0)).measurable
  have hμ_meas : Measurable μ := (kestenTruncMean_mono P (hmeas 0) (hnn 0)).measurable
  have hG_meas : Measurable G :=
    (continuous_kestenPotential (hmeas 0) (hnn 0) hc hBc hs₀_mean).measurable
  have hS_past : Measurable[kestenPastSigma X hmeas k] (S k) :=
    measurable_kestenTruncSum_past m B c X hmeas k
  have hS_meas : ∀ j, Measurable (S j) := fun j ↦ measurable_kestenTruncSum m B c X hmeas j
  have hact_past : MeasurableSet[kestenPastSigma X hmeas k] {ω | active ω} :=
    measurableSet_kestenActive hmeas m B c Mval k
  have hS_ge_B : ∀ ω, B ≤ S k ω := fun ω ↦ le_kestenTruncSum m B c hnn k ω
  have hS_le_pow : ∀ ω, S k ω ≤ B * (1 + c) ^ k := fun ω ↦ kestenTruncSum_le_pow m hB0 hc.le hnn k ω
  have hμ_pos : ∀ {x : ℝ}, B ≤ x → 0 < μ (c * x) := fun hx ↦
    hs₀_mean.trans_le (kestenTruncMean_mono P (hmeas 0) (hnn 0)
      (hBc.trans (mul_le_mul_of_nonneg_left hx hc.le)))
  let Z : Ω → ℝ × ℝ := fun ω ↦ (if active ω then (1 : ℝ) else 0, S k ω)
  have hZ_past : Measurable[kestenPastSigma X hmeas k] Z :=
    (measurable_const.indicator hact_past).prodMk hS_past
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    if q.1.1 = 1 ∧ q.1.2 ∈ Set.Icc B (B * (1 + c) ^ k) then
      (p (c * q.1.2) / μ (c * q.1.2)) * (if 0 ≤ q.2 ∧ q.2 ≤ c * q.1.2 then q.2 else 0)
    else 0
  have hF_meas : Measurable F := by
    have hsetA : MeasurableSet
        {q : (ℝ × ℝ) × ℝ | q.1.1 = 1 ∧ q.1.2 ∈ Set.Icc B (B * (1 + c) ^ k)} :=
      ((measurableSet_singleton (1 : ℝ)).preimage (measurable_fst.comp measurable_fst)).inter
        (measurableSet_Icc.preimage (measurable_snd.comp measurable_fst))
    have hsetB : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ c * q.1.2} :=
      (measurable_snd measurableSet_Ici).inter (measurableSet_le measurable_snd
        (measurable_const.mul (measurable_snd.comp measurable_fst)))
    refine Measurable.ite hsetA (((hp_meas.comp (measurable_const.mul
      (measurable_snd.comp measurable_fst))).div (hμ_meas.comp (measurable_const.mul
      (measurable_snd.comp measurable_fst)))).mul (measurable_snd.ite hsetB measurable_const))
      measurable_const
  have hF_bound : ∀ q : (ℝ × ℝ) × ℝ, ‖F q‖ ≤ (c * (B * (1 + c) ^ k)) / μ s₀ := fun q ↦ by
    dsimp only [F]
    split_ifs with h1 h2
    · have hp01 : 0 ≤ p (c * q.1.2) ∧ p (c * q.1.2) ≤ 1 :=
        ⟨kestenTailProb_nonneg P (X 0) _, kestenTailProb_le_one P (X 0) _⟩
      have hμ_ge : μ s₀ ≤ μ (c * q.1.2) := kestenTruncMean_mono P (hmeas 0) (hnn 0)
        (hBc.trans (mul_le_mul_of_nonneg_left h1.2.1 hc.le))
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hp01.1 (hs₀_mean.le.trans hμ_ge)) h2.1)]
      calc
        (p (c * q.1.2) / μ (c * q.1.2)) * q.2
          ≤ (1 / μ s₀) * (c * (B * (1 + c) ^ k)) :=
            mul_le_mul (div_le_div₀ zero_le_one hp01.2 hs₀_mean hμ_ge)
              (h2.2.trans (mul_le_mul_of_nonneg_left h1.2.2 hc.le)) h2.1 (by positivity)
        _ = (c * (B * (1 + c) ^ k)) / μ s₀ := by ring
    · simp only [mul_zero, norm_zero]; positivity
    · simp only [norm_zero]; positivity
  have hF_int : Integrable (fun ω ↦ F (Z ω, X k ω)) P :=
    Integrable.mono' (integrable_const ((c * (B * (1 + c) ^ k)) / μ s₀))
      (hF_meas.comp ((hZ_past.mono (kestenPastSigma_le X hmeas k) le_rfl).prodMk
        (hmeas k))).aestronglyMeasurable (ae_of_all _ fun ω ↦ hF_bound (Z ω, X k ω))
  have h_term_eq : (fun ω ↦ if active ω then
      p (c * S k ω) * (S (k + 1) ω - S k ω) / μ (c * S k ω) else 0) =
      fun ω ↦ F (Z ω, X k ω) := by
    ext ω
    have hmem : S k ω ∈ Set.Icc B (B * (1 + c) ^ k) := ⟨hS_ge_B ω, hS_le_pow ω⟩
    have hdiff : S (k + 1) ω - S k ω = if 0 ≤ X k ω ∧ X k ω ≤ c * S k ω then X k ω else 0 := by
      rw [show S (k + 1) ω = S k ω + if X k ω ≤ c * S k ω then X k ω else 0 from
        kestenTruncSum_succ_of_le hmk B c X ω]
      simp only [add_sub_cancel_left, hnn k ω, true_and]
    by_cases ha : active ω
    · simp only [Z, F, ha, ↓reduceIte, hmem, and_self, hdiff]; ring
    · simp only [Z, F, ha, ↓reduceIte, zero_ne_one, false_and]
  have h_ce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (kestenPastSigma_le X hmeas k) hZ_past (hmeas k)
    (indep_comap_kestenPastSigma hmeas hindep k) hF_meas.stronglyMeasurable hF_int
  have h_int_F : ∫ ω, F (Z ω, X k ω) ∂P = ∫ ω, (if active ω then p (c * S k ω) else 0) ∂P := by
    rw [← integral_condExp (kestenPastSigma_le X hmeas k), integral_congr_ae h_ce]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases ha : active ω
    · simp only [ha, ↓reduceIte]
      have hZ_eq : Z ω = (1, S k ω) := by simp [Z, ha]
      have hinner : (fun y : ℝ ↦ F (Z ω, y)) =
          fun y : ℝ ↦ (p (c * S k ω) / μ (c * S k ω)) *
            (if 0 ≤ y ∧ y ≤ c * S k ω then y else 0) := by
        ext y; dsimp only [F]; rw [hZ_eq]; simp [hS_ge_B ω, hS_le_pow ω]
      have h_map : ∫ y, (if 0 ≤ y ∧ y ≤ c * S k ω then y else 0) ∂(P.map (X 0)) =
          ∫ ω', (if 0 ≤ X 0 ω' ∧ X 0 ω' ≤ c * S k ω then X 0 ω' else 0) ∂P :=
        integral_map (hmeas 0).aemeasurable
          (Measurable.ite (measurableSet_Ici.inter measurableSet_Iic) measurable_id
            measurable_const).aestronglyMeasurable
      have h_ind_eq : (fun ω' ↦ if 0 ≤ X 0 ω' ∧ X 0 ω' ≤ c * S k ω then X 0 ω' else 0) =
          Set.indicator {ω' | X 0 ω' ≤ c * S k ω} (X 0) := by
        ext ω'
        simp only [hnn 0 ω', true_and]
        by_cases hle : X 0 ω' ≤ c * S k ω
        · rw [Set.indicator_of_mem (show ω' ∈ {ω' | X 0 ω' ≤ c * S k ω} from hle)]
          simp only [hle, ↓reduceIte]
        · rw [Set.indicator_of_notMem (show ω' ∉ {ω' | X 0 ω' ≤ c * S k ω} from hle)]
          simp only [hle, ↓reduceIte]
      rw [hinner, integral_const_mul, (hident k).map_eq, h_map, h_ind_eq]
      change (p (c * S k ω) / μ (c * S k ω)) * μ (c * S k ω) = p (c * S k ω)
      rw [div_mul_cancel₀ _ (hμ_pos (hS_ge_B ω)).ne']
    · simp only [ha, ↓reduceIte]
      have hzero : ∀ y : ℝ, F (Z ω, y) = 0 := fun y ↦ by simp [Z, F, ha]
      simp_rw [hzero]; simp
  have h_pt_le : ∀ ω, (if active ω then p (c * S k ω) * (G (S (k + 1) ω) - G (S k ω)) else 0) ≤
      F (Z ω, X k ω) := fun ω ↦ by
    rw [← congrFun h_term_eq ω]
    by_cases ha : active ω
    · simp only [ha, ↓reduceIte]
      rw [← mul_div_assoc']
      exact mul_le_mul_of_nonneg_left
        (kestenPotential_sub_le (hmeas 0) (hnn 0) hc hBc hs₀_mean (hS_ge_B ω)
          (kestenTruncSum_mono_step m B c hnn k ω))
        (kestenTailProb_nonneg P (X 0) (c * S k ω))
    · simp [ha]
  have hlhs_meas : Measurable (fun ω ↦
      if active ω then p (c * S k ω) * (G (S (k + 1) ω) - G (S k ω)) else 0) :=
    Measurable.ite (kestenPastSigma_le X hmeas k _ hact_past)
      ((hp_meas.comp (measurable_const.mul (hS_meas k))).mul
        ((hG_meas.comp (hS_meas (k + 1))).sub (hG_meas.comp (hS_meas k))))
      measurable_const
  have hlhs_int : Integrable (fun ω ↦
      if active ω then p (c * S k ω) * (G (S (k + 1) ω) - G (S k ω)) else 0) P :=
    Integrable.mono' hF_int hlhs_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      have hnn_step : 0 ≤ (if active ω then p (c * S k ω) *
          (G (S (k + 1) ω) - G (S k ω)) else 0) := by
        split_ifs
        · exact mul_nonneg (kestenTailProb_nonneg P (X 0) _)
            (kestenPotential_step_nonneg hmeas hnn hc hBc hs₀_mean m k ω)
        · exact le_rfl
      rw [Real.norm_of_nonneg hnn_step]; exact h_pt_le ω)
  exact ⟨hlhs_int, h_int_F ▸ integral_mono hlhs_int hF_int h_pt_le⟩

private lemma tendsto_stoppedPotential_on_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hnn : ∀ n ω, 0 ≤ X n ω)
    (hnint : ¬ Integrable (X 0) P) {c s₀ B : ℝ} (hc : 0 < c) (hs₀_pos : 0 < s₀)
    (hs₀_mean : 0 < kestenTruncMean P (X 0) s₀) (hBc : s₀ ≤ c * B) (m : ℕ) (Mval : ℝ) {ω : Ω}
    (hω : ∀ N : ℕ, ∑ k ∈ Finset.Ico m N,
      kestenTailProb P (X 0) (c * kestenTruncSum m B c X k ω) ≤ Mval) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.Ico m N,
      if ∑ j ∈ Finset.Ico m k, kestenTailProb P (X 0) (c * kestenTruncSum m B c X j ω) ≤ Mval then
        kestenTailProb P (X 0) (c * kestenTruncSum m B c X k ω) *
          (kestenPotential P (X 0) B c (kestenTruncSum m B c X (k + 1) ω) -
            kestenPotential P (X 0) B c (kestenTruncSum m B c X k ω))
      else 0) atTop atTop := by
  let p := kestenTailProb P (X 0)
  let μ := kestenTruncMean P (X 0)
  let S := kestenTruncSum m B c X
  have hS_top : Tendsto (fun N ↦ S N ω) atTop atTop := by
    by_contra hnot
    rw [tendsto_atTop_atTop] at hnot; push Not at hnot
    obtain ⟨R, hR⟩ := hnot
    have hbdd : ∀ N, S N ω ≤ R := fun N ↦ by
      obtain ⟨N', hNN', hlt⟩ := hR N
      exact (kestenTruncSum_mono_nat m B c hnn ω hNN').trans hlt.le
    have hpR : 0 < p (c * R) := kestenTailProb_pos_of_not_integrable (hmeas 0) (hnn 0) hnint (c * R)
    obtain ⟨K, hK⟩ := exists_nat_gt (Mval / p (c * R))
    have hsum_ge : (K : ℝ) * p (c * R) ≤ ∑ k ∈ Finset.Ico m (m + K), p (c * S k ω) := by
      have hterm : ∀ k ∈ Finset.Ico m (m + K), p (c * R) ≤ p (c * S k ω) := fun k _ ↦
        kestenTailProb_antitone P (X 0) (mul_le_mul_of_nonneg_left (hbdd k) hc.le)
      calc
        (K : ℝ) * p (c * R) = ∑ _k ∈ Finset.Ico m (m + K), p (c * R) := by simp [Nat.card_Ico]
        _ ≤ ∑ k ∈ Finset.Ico m (m + K), p (c * S k ω) := Finset.sum_le_sum hterm
    have hcontra : Mval < ∑ k ∈ Finset.Ico m (m + K), p (c * S k ω) := by
      have := (div_lt_iff₀ hpR).mp hK; linarith
    exact hcontra.not_ge (hω (m + K))
  have hW_ge_int : ∀ N ≥ m, ∫ t in B..(S N ω), p (c * t) / μ (c * t) ≤
      ∑ k ∈ Finset.Ico m N, if ∑ j ∈ Finset.Ico m k, p (c * S j ω) ≤ Mval then
        p (c * S k ω) * (kestenPotential P (X 0) B c (S (k + 1) ω) -
          kestenPotential P (X 0) B c (S k ω)) else 0 := by
    intro N hNm
    have hS_ge_B : ∀ k, B ≤ S k ω := fun k ↦ le_kestenTruncSum m B c hnn k ω
    have hterm_ge : ∀ k ∈ Finset.Ico m N, (∫ t in (S k ω)..(S (k + 1) ω), p (c * t) / μ (c * t)) ≤
        if ∑ j ∈ Finset.Ico m k, p (c * S j ω) ≤ Mval then
          p (c * S k ω) * (kestenPotential P (X 0) B c (S (k + 1) ω) -
            kestenPotential P (X 0) B c (S k ω)) else 0 := fun k _ ↦ by
      have hact : ∑ j ∈ Finset.Ico m k, p (c * S j ω) ≤ Mval := hω k
      simp only [hact, ↓reduceIte]
      rw [kestenPotential_def, kestenPotential_def,
        intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_kestenPotential_integrand (hmeas 0) (hnn 0) hc hBc hs₀_mean B _)
          (intervalIntegrable_kestenPotential_integrand (hmeas 0) (hnn 0) hc hBc hs₀_mean B _),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (kestenTruncSum_mono_step m B c hnn k ω)
        (intervalIntegrable_tailProb_div_truncMean_mul (hmeas 0) (hnn 0) hc hBc hs₀_mean
          (hS_ge_B k) (hS_ge_B (k + 1)))
        ((intervalIntegrable_kestenPotential_integrand (hmeas 0) (hnn 0) hc hBc hs₀_mean
          (S k ω) (S (k + 1) ω)).const_mul _) fun t ht ↦ ?_
      have htB : B ≤ t := (hS_ge_B k).trans ht.1
      have hμ_pos : 0 < μ (c * t) := hs₀_mean.trans_le (kestenTruncMean_mono P (hmeas 0) (hnn 0)
        (hBc.trans (mul_le_mul_of_nonneg_left htB hc.le)))
      rw [max_eq_right htB, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right
        (kestenTailProb_antitone P (X 0) (mul_le_mul_of_nonneg_left ht.1 hc.le)) hμ_pos.le
    have htel := intervalIntegral.sum_integral_adjacent_intervals_Ico hNm fun k _ ↦
      intervalIntegrable_tailProb_div_truncMean_mul (hmeas 0) (hnn 0) hc hBc hs₀_mean
        (hS_ge_B k) (hS_ge_B (k + 1))
    rw [show S m ω = B from kestenTruncSum_of_le le_rfl B c X ω] at htel
    exact htel.symm.trans_le (Finset.sum_le_sum hterm_ge)
  exact tendsto_atTop_mono' atTop ((eventually_ge_atTop m).mono hW_ge_int)
    ((tendsto_integral_tailProb_div_truncMean_mul (hmeas 0) (hnn 0) hnint hc hs₀_pos hs₀_mean
      hBc).comp hS_top)

/-- Non-summability of tail probabilities evaluated along the adaptive truncated partial sums
`kestenTruncSum m B c X`. -/
theorem ae_not_summable_kestenTailProb_kestenTruncSum {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hnn : ∀ n ω, 0 ≤ X n ω)
    (hindep : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hnint : ¬ Integrable (X 0) P) {c : ℝ} (hc : 0 < c) (m : ℕ) {s₀ B : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_mean : 0 < kestenTruncMean P (X 0) s₀) (_hB1 : 1 ≤ B) (hBc : s₀ ≤ c * B) :
    ∀ᵐ ω ∂P, ¬ Summable fun k ↦
      kestenTailProb P (X 0) (c * kestenTruncSum m B c X (k + m) ω) := by
  have hB0 : 0 ≤ B := by linarith
  let p := kestenTailProb P (X 0)
  let G := kestenPotential P (X 0) B c
  let S := kestenTruncSum m B c X
  have hp_meas : Measurable p := (kestenTailProb_antitone P (X 0)).measurable
  have hG_meas : Measurable G :=
    (continuous_kestenPotential (hmeas 0) (hnn 0) hc hBc hs₀_mean).measurable
  have hS_meas : ∀ k, Measurable (S k) := fun k ↦ measurable_kestenTruncSum m B c X hmeas k
  have hE_null : ∀ M : ℕ,
      P {ω | ∀ N : ℕ, ∑ k ∈ Finset.Ico m N, p (c * S k ω) ≤ (M : ℝ) + 1} = 0 := by
    intro M
    let Mval : ℝ := (M : ℝ) + 1
    let active : ℕ → Ω → Prop := fun k ω ↦ ∑ j ∈ Finset.Ico m k, p (c * S j ω) ≤ Mval
    let W : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.Ico m N,
      if active k ω then p (c * S k ω) * (G (S (k + 1) ω) - G (S k ω)) else 0
    have hW_meas : ∀ N, Measurable (W N) := fun N ↦ Finset.measurable_sum _ fun k _ ↦
      Measurable.ite (kestenPastSigma_le X hmeas k _
        (measurableSet_kestenActive hmeas m B c Mval k))
        ((hp_meas.comp (measurable_const.mul (hS_meas k))).mul
          ((hG_meas.comp (hS_meas (k + 1))).sub (hG_meas.comp (hS_meas k)))) measurable_const
    have hW_nn : ∀ N ω, 0 ≤ W N ω := fun N ω ↦ Finset.sum_nonneg fun k _ ↦ by
      split_ifs
      · exact mul_nonneg (kestenTailProb_nonneg P (X 0) _)
          (kestenPotential_step_nonneg hmeas hnn hc hBc hs₀_mean m k ω)
      · exact le_rfl
    have hW_int_and_le : ∀ N, Integrable (W N) P ∧ ∫ ω, W N ω ∂P ≤ Mval + 1 := fun N ↦ by
      have hterm : ∀ k ∈ Finset.Ico m N, Integrable (fun ω ↦ if active k ω then
          p (c * S k ω) * (G (S (k + 1) ω) - G (S k ω)) else 0) P ∧
          ∫ ω, (if active k ω then p (c * S k ω) * (G (S (k + 1) ω) - G (S k ω)) else 0) ∂P ≤
            ∫ ω, (if active k ω then p (c * S k ω) else 0) ∂P := fun k hk ↦
        integral_stoppedStep_le hmeas hnn hindep hident hc hB0 hBc hs₀_mean m Mval
          (Finset.mem_Ico.mp hk).1
      have hrhs_int : ∀ k ∈ Finset.Ico m N,
          Integrable (fun ω ↦ if active k ω then p (c * S k ω) else 0) P := fun k _ ↦
        Integrable.mono' (integrable_const (1 : ℝ))
          (Measurable.ite (kestenPastSigma_le X hmeas k _
            (measurableSet_kestenActive hmeas m B c Mval k))
            (hp_meas.comp (measurable_const.mul (hS_meas k))) measurable_const).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            split_ifs
            · rw [Real.norm_of_nonneg (kestenTailProb_nonneg P (X 0) _)]
              exact kestenTailProb_le_one P (X 0) _
            · simp)
      refine ⟨integrable_finsetSum _ fun k hk ↦ (hterm k hk).1, ?_⟩
      calc
        ∫ ω, W N ω ∂P = ∑ k ∈ Finset.Ico m N, ∫ ω, (if active k ω then
            p (c * S k ω) * (G (S (k + 1) ω) - G (S k ω)) else 0) ∂P :=
          integral_finsetSum _ fun k hk ↦ (hterm k hk).1
        _ ≤ ∑ k ∈ Finset.Ico m N, ∫ ω, (if active k ω then p (c * S k ω) else 0) ∂P :=
          Finset.sum_le_sum fun k hk ↦ (hterm k hk).2
        _ = ∫ ω, (∑ k ∈ Finset.Ico m N, if active k ω then p (c * S k ω) else 0) ∂P :=
          (integral_finsetSum _ hrhs_int).symm
        _ ≤ ∫ _ : Ω, Mval + 1 ∂P := integral_mono (integrable_finsetSum _ hrhs_int)
          (integrable_const _) fun ω ↦ sum_Ico_stopped_le (fun _ ↦ kestenTailProb_nonneg P _ _)
            (fun _ ↦ kestenTailProb_le_one P _ _) (by positivity) m N
        _ = Mval + 1 := by simp
    let E : Set Ω := {ω | ∀ N : ℕ, ∑ k ∈ Finset.Ico m N, p (c * S k ω) ≤ Mval}
    have hE_meas : MeasurableSet E := by
      have heq : E = ⋂ N : ℕ, {ω | ∑ k ∈ Finset.Ico m N, p (c * S k ω) ≤ Mval} := by
        ext ω; simp [E]
      rw [heq]
      exact MeasurableSet.iInter fun N ↦ (Finset.measurable_sum _ fun k _ ↦
        hp_meas.comp (measurable_const.mul (hS_meas k))) measurableSet_Iic
    let f : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ENNReal.ofReal (W N ω)
    have h_fatou := lintegral_liminf_le (μ := P) (u := atTop)
      fun N ↦ ENNReal.measurable_ofReal.comp (hW_meas N)
    have hlhs : ⊤ * P E ≤ ∫⁻ ω, liminf (fun N ↦ f N ω) atTop ∂P := by
      calc
        ⊤ * P E = ∫⁻ _ in E, (⊤ : ℝ≥0∞) ∂P := by rw [setLIntegral_const, mul_comm]
        _ = ∫⁻ ω, E.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) ω ∂P := (lintegral_indicator hE_meas _).symm
        _ ≤ ∫⁻ ω, liminf (fun N ↦ f N ω) atTop ∂P := lintegral_mono fun ω ↦ by
            by_cases hω : ω ∈ E
            · rw [Set.indicator_of_mem hω]
              have ht : Tendsto (fun N ↦ f N ω) atTop (𝓝 ⊤) :=
                ENNReal.tendsto_ofReal_atTop.comp
                  (tendsto_stoppedPotential_on_bdd hmeas hnn hnint hc hs₀_pos hs₀_mean hBc m Mval
                    hω)
              rw [ht.liminf_eq]
            · simp [hω]
    have hrhs : liminf (fun N ↦ ∫⁻ ω, f N ω ∂P) atTop ≤ ENNReal.ofReal (Mval + 1) := by
      have hle_N : ∀ N : ℕ, ∫⁻ ω, f N ω ∂P ≤ ENNReal.ofReal (Mval + 1) := fun N ↦ by
        have h_eq : ∫⁻ ω, f N ω ∂P = ENNReal.ofReal (∫ ω, W N ω ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal (hW_int_and_le N).1
            (ae_of_all _ (hW_nn N))).symm
        rw [h_eq]
        exact ENNReal.ofReal_le_ofReal (hW_int_and_le N).2
      have hconst : liminf (fun _ : ℕ ↦ ENNReal.ofReal (Mval + 1)) atTop =
          ENNReal.ofReal (Mval + 1) := liminf_const _
      exact (liminf_le_liminf (Eventually.of_forall hle_N)).trans_eq hconst
    by_contra hne0
    have h_ineq := hlhs.trans (h_fatou.trans hrhs)
    rw [ENNReal.top_mul hne0] at h_ineq
    exact h_ineq.not_gt ENNReal.ofReal_lt_top
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hE_null)] with ω hω hsum
  obtain ⟨M, hM⟩ := exists_nat_gt (∑' k : ℕ, p (c * S (k + m) ω))
  refine hω (Set.mem_iUnion.mpr ⟨M, fun N ↦ ?_⟩)
  by_cases hNm : N ≤ m
  · rw [Finset.Ico_eq_empty_of_le hNm, Finset.sum_empty]; positivity
  · have hmN : m ≤ N := le_of_not_ge hNm
    have hsum_eq : ∑ k ∈ Finset.Ico m N, p (c * S k ω) =
        ∑ k ∈ Finset.range (N - m), p (c * S (k + m) ω) := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
    rw [hsum_eq]
    have hle_tsum := hsum.sum_le_tsum (Finset.range (N - m))
      fun _ _ ↦ kestenTailProb_nonneg P (X 0) _
    linarith

end TruncSumAndPotential

/-! ### 3. Conditional Borel–Cantelli and Kesten's ratio theorem -/

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_frequently_mul_truncSum_lt {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hnn : ∀ n ω, 0 ≤ X n ω)
    (hindep : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hnint : ¬ Integrable (X 0) P) {c : ℝ} (hc : 0 < c) (m : ℕ) {s₀ B : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_mean : 0 < kestenTruncMean P (X 0) s₀) (hB1 : 1 ≤ B) (hBc : s₀ ≤ c * B) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, c * kestenTruncSum m B c X n ω < X n ω := by
  let ℱ := Filtration.natural X (fun n ↦ (hmeas n).stronglyMeasurable)
  let S : ℕ → Ω → ℝ := kestenTruncSum m B c X
  let s : ℕ → Set Ω := fun n ↦ {ω | m ≤ n ∧ c * S n ω < X n ω}
  have hs_meas : ∀ n, MeasurableSet[ℱ n] (s n) := fun n ↦ by
    have hSn : Measurable[ℱ n] (S n) :=
      (measurable_kestenTruncSum_past m B c X hmeas n).mono
        (kestenPastSigma_le_natural X hmeas n) le_rfl
    have hXn : Measurable[ℱ n] (X n) := measurable_natural_coord X hmeas n
    by_cases hmn : m ≤ n
    · have heq : s n = (fun ω ↦ X n ω - c * S n ω) ⁻¹' Set.Ioi 0 := by
        ext ω; simp [s, hmn, sub_pos]
      rw [heq]
      exact (measurable_sub_const_mul_wrt c hXn hSn) measurableSet_Ioi
    · rw [show s n = ∅ by ext ω; simp [s, hmn]]; exact @MeasurableSet.empty Ω (ℱ n)
  have hcond_eq : ∀ k : ℕ, P[(s (k + m + 1)).indicator (1 : Ω → ℝ) | ℱ (k + m)] =ᵐ[P]
      fun ω ↦ kestenTailProb P (X 0) (c * S (k + m + 1) ω) := fun k ↦ by
    let f : ℝ × ℝ → ℝ := fun q ↦ if c * q.1 < q.2 then (1 : ℝ) else 0
    have hf_meas : Measurable f :=
      measurable_const.ite (measurableSet_lt (measurable_const.mul measurable_fst) measurable_snd)
        measurable_const
    have h_ind_eq : (s (k + m + 1)).indicator (1 : Ω → ℝ) =
        fun ω ↦ f (S (k + m + 1) ω, X (k + m + 1) ω) := by
      ext ω
      have hmk : m ≤ k + m + 1 := by omega
      by_cases hlt : c * S (k + m + 1) ω < X (k + m + 1) ω <;> simp [s, f, hmk, hlt]
    have hf_int : Integrable (fun ω ↦ f (S (k + m + 1) ω, X (k + m + 1) ω)) P :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (hf_meas.comp ((measurable_kestenTruncSum m B c X hmeas (k + m + 1)).prodMk
          (hmeas (k + m + 1)))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by dsimp only [f]; split_ifs <;> simp)
    rw [h_ind_eq]
    refine (TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le (k + m))
      (measurable_kestenTruncSum_past m B c X hmeas (k + m + 1)) (hmeas (k + m + 1))
      (hindep.indep_comap_natural_of_lt (fun n ↦ (hmeas n).stronglyMeasurable)
        (Nat.lt_succ_self (k + m)))
      hf_meas.stronglyMeasurable hf_int).trans (ae_of_all _ fun ω ↦ ?_)
    change ∫ y, f (S (k + m + 1) ω, y) ∂(P.map (X (k + m + 1))) =
      kestenTailProb P (X 0) (c * S (k + m + 1) ω)
    have h_map : ∫ y, f (S (k + m + 1) ω, y) ∂(P.map (X 0)) =
        ∫ ω', f (S (k + m + 1) ω, X 0 ω') ∂P :=
      integral_map (hmeas 0).aemeasurable
        (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have heq_ind : (fun ω' ↦ f (S (k + m + 1) ω, X 0 ω')) =
        {ω' | c * S (k + m + 1) ω < X 0 ω'}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'; by_cases hlt : c * S (k + m + 1) ω < X 0 ω' <;> simp [f, hlt]
    have hpre : {ω' | c * S (k + m + 1) ω < X 0 ω'} =
        X 0 ⁻¹' Set.Ioi (c * S (k + m + 1) ω) := rfl
    rw [(hident (k + m + 1)).map_eq, h_map, heq_ind, hpre,
      integral_indicator_const _ (hmeas 0 measurableSet_Ioi), smul_eq_mul, mul_one,
      ← hpre, kestenTailProb_def]
  have hcond_nn : ∀ k : ℕ, ∀ᵐ ω ∂P, 0 ≤ P[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω :=
    fun k ↦ condExp_nonneg (ae_of_all _ fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
  have h_nsum_cond : ∀ᵐ ω ∂P,
      ¬ Summable fun k ↦ P[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω := by
    filter_upwards [ae_all_iff.mpr hcond_eq, ae_not_summable_kestenTailProb_kestenTruncSum
      hmeas hnn hindep hident hnint hc m hs₀_pos hs₀_mean hB1 hBc] with ω hω hns hsum
    have hsum_tail_shift : Summable fun k ↦ kestenTailProb P (X 0) (c * S (k + 1 + m) ω) :=
      ((summable_nat_add_iff m).mpr hsum).congr fun k ↦ by
        rw [hω k, show k + m + 1 = k + 1 + m by omega]
    exact hns ((summable_nat_add_iff 1).mp hsum_tail_shift)
  filter_upwards [ae_mem_limsup_atTop_iff P hs_meas, ae_all_iff.mpr hcond_nn, h_nsum_cond] with
    ω hiff hnn_ω hns
  have hlim : ω ∈ limsup s atTop :=
    hiff.mpr ((not_summable_iff_tendsto_nat_atTop_of_nonneg hnn_ω).mp hns)
  rw [mem_limsup_iff_frequently_mem] at hlim
  exact hlim.mono fun n hn ↦ hn.2

private lemma measure_forall_ge_le_mul_sum_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hnn : ∀ n ω, 0 ≤ X n ω)
    (hindep : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hnint : ¬ Integrable (X 0) P) {c : ℝ} (hc : 0 < c) (m : ℕ) :
    P {ω | ∀ n : ℕ, m ≤ n → X n ω ≤ c * ∑ k ∈ Finset.range n, X k ω} = 0 := by
  obtain ⟨s₀, hs₀_pos, hs₀_mean⟩ := exists_pos_kestenTruncMean_pos (hmeas 0) (hnn 0) hnint
  let F : Set Ω := {ω | ∀ n : ℕ, m ≤ n → X n ω ≤ c * ∑ k ∈ Finset.range n, X k ω}
  let Bseq : ℕ → ℝ := fun r ↦ max 1 (s₀ / c) + (r : ℝ)
  have hFr_null : ∀ r : ℕ, P (F ∩ {ω | ∑ k ∈ Finset.range m, X k ω ≤ Bseq r}) = 0 := fun r ↦ by
    have hB1 : 1 ≤ Bseq r :=
      (le_max_left 1 (s₀ / c)).trans (le_add_of_nonneg_right (Nat.cast_nonneg r))
    have hBc : s₀ ≤ c * Bseq r := (div_le_iff₀' hc).mp
      ((le_max_right 1 (s₀ / c)).trans (le_add_of_nonneg_right (Nat.cast_nonneg r)))
    have hfreq := ae_frequently_mul_truncSum_lt hmeas hnn hindep hident hnint hc m hs₀_pos
      hs₀_mean hB1 hBc
    refine measure_mono_null (fun ω ⟨hF, hB⟩ ↦ ?_) (ae_iff.mp hfreq)
    simp only [Set.mem_ofPred_eq, Filter.not_frequently]
    refine (eventually_ge_atTop m).mono fun n hmn ↦ ?_
    have hsum_le : ∀ n ≥ m, ∑ k ∈ Finset.range n, X k ω ≤ kestenTruncSum m (Bseq r) c X n ω := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rwa [kestenTruncSum_of_le le_rfl]
      | succ k hk ih =>
        have hXk : X k ω ≤ c * kestenTruncSum m (Bseq r) c X k ω :=
          (hF k hk).trans (mul_le_mul_of_nonneg_left ih hc.le)
        rw [Finset.sum_range_succ, kestenTruncSum_succ_of_le hk]
        simp only [hXk, ↓reduceIte]
        exact add_le_add ih le_rfl
    exact not_lt.mpr ((hF n hmn).trans (mul_le_mul_of_nonneg_left (hsum_le n hmn) hc.le))
  have hF_sub : F ⊆ ⋃ r : ℕ, F ∩ {ω | ∑ k ∈ Finset.range m, X k ω ≤ Bseq r} := fun ω hω ↦ by
    obtain ⟨r, hr⟩ := exists_nat_ge (∑ k ∈ Finset.range m, X k ω)
    refine Set.mem_iUnion.mpr ⟨r, hω, ?_⟩
    have h0 : 0 ≤ max 1 (s₀ / c) := by positivity
    change ∑ k ∈ Finset.range m, X k ω ≤ max 1 (s₀ / c) + (r : ℝ)
    linarith
  exact measure_mono_null hF_sub (measure_iUnion_null hFr_null)

/-- **Kesten's (1971) ratio theorem (exceedance form)**: for any i.i.d. sequence `X : ℕ → Ω → ℝ`
of nonnegative measurable random variables on a probability space with `¬ Integrable (X 0) P`,
almost surely for every `c : ℝ`, `c * ∑ k ∈ Finset.range n, X k ω < X n ω` holds for infinitely
many `n : ℕ`. -/
theorem kesten_frequently_mul_sum_lt {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hnn : ∀ n ω, 0 ≤ X n ω) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hnint : ¬ Integrable (X 0) P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, ∃ᶠ n in atTop, c * ∑ k ∈ Finset.range n, X k ω < X n ω := by
  have hall_nat : ∀ᵐ ω ∂P, ∀ N m : ℕ,
      ∃ n, m ≤ n ∧ ((N : ℝ) + 1) * ∑ k ∈ Finset.range n, X k ω < X n ω := by
    rw [ae_all_iff]; intro N; rw [ae_all_iff]; intro m
    have h0 := measure_forall_ge_le_mul_sum_eq_zero hmeas hnn hindep hident hnint
      (by positivity : (0 : ℝ) < (N : ℝ) + 1) m
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with ω hω
    by_contra hnot
    push Not at hnot
    exact hω hnot
  filter_upwards [hall_nat] with ω hω c
  rw [Filter.frequently_atTop]
  intro m
  obtain ⟨N, hN⟩ := exists_nat_ge c
  obtain ⟨n, hmn, hlt⟩ := hω N m
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, X k ω := Finset.sum_nonneg fun k _ ↦ hnn k ω
  exact ⟨n, hmn, (mul_le_mul_of_nonneg_right (hN.trans (by linarith)) hsum_nn).trans_lt hlt⟩

/-- **Kesten's (1971) ratio theorem (`lintegral = ⊤` form)**: same exceedance conclusion under
`∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ⊤`. -/
theorem kesten_frequently_mul_sum_lt_of_lintegral_eq_top {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hnn : ∀ n ω, 0 ≤ X n ω)
    (hindep : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hlint : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ⊤) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, ∃ᶠ n in atTop, c * ∑ k ∈ Finset.range n, X k ω < X n ω :=
  kesten_frequently_mul_sum_lt hmeas hnn hindep hident
    ((not_integrable_iff_lintegral_ofReal_eq_top (hmeas 0) (hnn 0)).mpr hlint)

/-- **Eventual strict positivity of partial sums**: under the hypotheses of Kesten's theorem,
almost surely `0 < ∑ k ∈ Finset.range n, X k ω` for all sufficiently large `n`. -/
theorem kesten_ae_eventually_sum_pos {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hnn : ∀ n ω, 0 ≤ X n ω) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hnint : ¬ Integrable (X 0) P) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, 0 < ∑ k ∈ Finset.range n, X k ω := by
  filter_upwards [kesten_frequently_mul_sum_lt hmeas hnn hindep hident hnint] with ω hω
  obtain ⟨n₀, _, hlt⟩ := (Filter.frequently_atTop.mp (hω 1)) 0
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n₀, X k ω := Finset.sum_nonneg fun k _ ↦ hnn k ω
  have hX_pos : 0 < X n₀ ω := by linarith
  rw [Filter.eventually_atTop]
  exact ⟨n₀ + 1, fun n hn ↦
    hX_pos.trans_le (Finset.single_le_sum (fun k _ ↦ hnn k ω) (Finset.mem_range.mpr (by omega)))⟩

/-- **Kesten's (1971) ratio theorem (`ℝ≥0∞` form)**: almost surely
`limsup (fun n ↦ ENNReal.ofReal (X n ω) / ENNReal.ofReal (∑ k ∈ Finset.range n, X k ω)) atTop`
equals `⊤`. -/
theorem kesten_limsup_div_sum_eq_top_ennreal {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hnn : ∀ n ω, 0 ≤ X n ω)
    (hindep : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hnint : ¬ Integrable (X 0) P) :
    ∀ᵐ ω ∂P, limsup
      (fun n : ℕ ↦ ENNReal.ofReal (X n ω) / ENNReal.ofReal (∑ k ∈ Finset.range n, X k ω))
      atTop = ⊤ := by
  filter_upwards [kesten_frequently_mul_sum_lt hmeas hnn hindep hident hnint,
    kesten_ae_eventually_sum_pos hmeas hnn hindep hident hnint] with ω hfreq hpos
  refine eq_top_iff.mpr ?_
  by_contra hlt
  set L := limsup
      (fun n : ℕ ↦ ENNReal.ofReal (X n ω) / ENNReal.ofReal (∑ k ∈ Finset.range n, X k ω)) atTop
  have hne : L ≠ ⊤ := fun heq ↦ hlt (heq ▸ le_rfl)
  let c : ℝ := L.toReal + 1
  have hc_pos : 0 < c := by positivity
  have hL_lt : L < ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (lt_add_one _)
  have hfreq_le : ∃ᶠ n in atTop, ENNReal.ofReal c ≤
      ENNReal.ofReal (X n ω) / ENNReal.ofReal (∑ k ∈ Finset.range n, X k ω) :=
    ((hfreq c).and_eventually hpos).mono fun n ⟨hlt_n, hpos_n⟩ ↦ by
      rw [← ENNReal.ofReal_div_of_pos hpos_n]
      exact ENNReal.ofReal_le_ofReal ((lt_div_iff₀ hpos_n).mpr hlt_n).le
  exact hL_lt.not_ge (le_limsup_of_frequently_le hfreq_le)

/-- **Kesten's (1971) ratio theorem (`EReal` form)**: almost surely
`limsup (fun n ↦ ((X n ω / ∑ k ∈ Finset.range n, X k ω : ℝ) : EReal)) atTop = ⊤`. -/
theorem kesten_limsup_div_sum_eq_top_ereal {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hnn : ∀ n ω, 0 ≤ X n ω)
    (hindep : iIndepFun X P) (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hnint : ¬ Integrable (X 0) P) :
    ∀ᵐ ω ∂P, limsup
      (fun n : ℕ ↦ ((X n ω / ∑ k ∈ Finset.range n, X k ω : ℝ) : EReal)) atTop = ⊤ := by
  filter_upwards [kesten_frequently_mul_sum_lt hmeas hnn hindep hident hnint,
    kesten_ae_eventually_sum_pos hmeas hnn hindep hident hnint] with ω hfreq hpos
  have h_bound : ∀ c : ℝ, (c : EReal) ≤
      limsup (fun n : ℕ ↦ ((X n ω / ∑ k ∈ Finset.range n, X k ω : ℝ) : EReal)) atTop := fun c ↦
    le_limsup_of_frequently_le (((hfreq c).and_eventually hpos).mono fun n ⟨hlt_n, hpos_n⟩ ↦
      EReal.coe_le_coe_iff.mpr ((lt_div_iff₀ hpos_n).mpr hlt_n).le)
  set L := limsup (fun n : ℕ ↦ ((X n ω / ∑ k ∈ Finset.range n, X k ω : ℝ) : EReal)) atTop
  cases hL : L using EReal.rec with
  | bot => have := h_bound 0; rw [hL] at this; exact absurd this (by simp)
  | top => rfl
  | coe r =>
    have hle := h_bound (r + 1)
    rw [hL, EReal.coe_le_coe_iff] at hle
    linarith

end MainTheorems

/-! ### 4. Positive St. Petersburg witness and negative integrable sharpness witnesses -/

section Witnesses

/-- The St. Petersburg probability mass function on `ℕ`, assigning mass `2 ^ (-(k + 1))` to
each outcome `k : ℕ`. -/
noncomputable def stPetersburgPMF : PMF ℕ :=
  ⟨fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (k + 1), by
    rw [CompleteLattice.summable.hasSum_iff]
    calc
      ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)
        = ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ k :=
            tsum_congr fun k ↦ by rw [pow_succ']
      _ = (2 : ℝ≥0∞)⁻¹ * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k := ENNReal.tsum_mul_left
      _ = (2 : ℝ≥0∞)⁻¹ * (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := by rw [ENNReal.tsum_geometric]
      _ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹)⁻¹ := by rw [ENNReal.one_sub_inv_two]
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

/-- Pointwise evaluation of `stPetersburgPMF`. -/
@[simp]
theorem stPetersburgPMF_apply (k : ℕ) :
    stPetersburgPMF k = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := rfl

/-- Positive intended-domain witness: on the infinite product space `(ℕ → ℕ)` equipped with
`Measure.infinitePi (fun _ ↦ stPetersburgPMF.toMeasure)`, the i.i.d. St. Petersburg payouts
`X n ω = (2 : ℝ) ^ (ω n + 1)` are nonnegative, measurable, and non-integrable, and satisfy all
conclusions of Kesten's ratio theorem. -/
theorem exists_stPetersburg_kesten_witness :
    let ν : Measure ℕ := stPetersburgPMF.toMeasure
    let P : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let X : ℕ → (ℕ → ℕ) → ℝ := fun n ω ↦ (2 : ℝ) ^ (ω n + 1)
    IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ n, IdentDistrib (X n) (X 0) P P) ∧
      (∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ⊤) ∧
      ¬ Integrable (X 0) P ∧
      (∀ᵐ ω ∂P, ∀ c : ℝ, ∃ᶠ n in atTop, c * ∑ k ∈ Finset.range n, X k ω < X n ω) ∧
      (∀ᵐ ω ∂P, limsup
        (fun n : ℕ ↦ ENNReal.ofReal (X n ω) / ENNReal.ofReal (∑ k ∈ Finset.range n, X k ω))
        atTop = ⊤) ∧
      (∀ᵐ ω ∂P, limsup
        (fun n : ℕ ↦ ((X n ω / ∑ k ∈ Finset.range n, X k ω : ℝ) : EReal)) atTop = ⊤) := by
  let ν : Measure ℕ := stPetersburgPMF.toMeasure
  let P : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let payout : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 1)
  let X : ℕ → (ℕ → ℕ) → ℝ := fun n ω ↦ payout (ω n)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hpayout_meas : Measurable payout := measurable_of_countable payout
  have hmeas : ∀ n, Measurable (X n) := fun n ↦ hpayout_meas.comp (measurable_pi_apply n)
  have hnn : ∀ n ω, 0 ≤ X n ω := fun n ω ↦ by dsimp [X, payout]; positivity
  have hindep : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ hpayout_meas
  have hmap_eval : ∀ n, P.map (fun ω : ℕ → ℕ ↦ ω n) = ν := fun n ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) n
  have hident : ∀ n, IdentDistrib (X n) (X 0) P P := fun n ↦ by
    refine ⟨(hmeas n).aemeasurable, (hmeas 0).aemeasurable, ?_⟩
    change P.map (payout ∘ (fun ω : ℕ → ℕ ↦ ω n)) = P.map (payout ∘ (fun ω : ℕ → ℕ ↦ ω 0))
    rw [← Measure.map_map hpayout_meas (measurable_pi_apply n),
      ← Measure.map_map hpayout_meas (measurable_pi_apply 0), hmap_eval n, hmap_eval 0]
  have hlint : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ⊤ := by
    have h_map : ∫⁻ ω, ENNReal.ofReal (payout (ω 0)) ∂P =
        ∫⁻ k, ENNReal.ofReal (payout k) ∂(P.map (fun ω : ℕ → ℕ ↦ ω 0)) :=
      (lintegral_map (ENNReal.measurable_ofReal.comp hpayout_meas) (measurable_pi_apply 0)).symm
    change ∫⁻ ω, ENNReal.ofReal (payout (ω 0)) ∂P = ⊤
    rw [h_map, hmap_eval 0, lintegral_countable']
    have hterm : ∀ k : ℕ, ENNReal.ofReal (payout k) * ν {k} = 1 := fun k ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), stPetersburgPMF_apply,
        show ENNReal.ofReal (payout k) = (2 : ℝ≥0∞) ^ (k + 1) by
          simp [payout, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)],
        ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    simp_rw [hterm]
    exact eq_top_iff.mpr (le_of_tendsto_of_tendsto'
      ((ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop).congr fun n ↦
        ENNReal.ofReal_natCast n)
      tendsto_const_nhds
      fun N ↦ by
        have hsum := CompleteLattice.summable.sum_le_tsum (Finset.range N)
          (f := fun _ : ℕ ↦ (1 : ℝ≥0∞)) (fun _ _ ↦ zero_le_one)
        simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hsum)
  have hnint : ¬ Integrable (X 0) P :=
    (not_integrable_iff_lintegral_ofReal_eq_top (hmeas 0) (hnn 0)).mpr hlint
  exact ⟨hP_prob, hindep, hident, hlint, hnint,
    kesten_frequently_mul_sum_lt hmeas hnn hindep hident hnint,
    kesten_limsup_div_sum_eq_top_ennreal hmeas hnn hindep hident hnint,
    kesten_limsup_div_sum_eq_top_ereal hmeas hnn hindep hident hnint⟩

/-- Negative sharpness witness (deterministic unit sequence): on any probability space `(Ω, P)`,
the constant i.i.d. sequence `X n ω = 1` is nonnegative, measurable, and integrable, and its
ratio `X n ω / ∑ k ∈ range n, X k ω = (n : ℝ)⁻¹` converges to `0` (`limsup = 0`). -/
theorem not_kesten_of_const_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    let X : ℕ → Ω → ℝ := fun _ _ ↦ 1
    iIndepFun X P ∧
      (∀ n, IdentDistrib (X n) (X 0) P P) ∧
      Integrable (X 0) P ∧
      (∀ ω (n : ℕ), X n ω / ∑ k ∈ Finset.range n, X k ω = (n : ℝ)⁻¹) ∧
      (∀ ω, limsup (fun n : ℕ ↦ ((X n ω / ∑ k ∈ Finset.range n, X k ω : ℝ) : EReal))
        atTop = 0) ∧
      ¬ (∀ᵐ ω ∂P, ∀ c : ℝ, ∃ᶠ n in atTop, c * ∑ k ∈ Finset.range n, X k ω < X n ω) := by
  let X : ℕ → Ω → ℝ := fun _ _ ↦ 1
  have hindep : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hall : ∀ i ∈ S, (1 : ℝ) ∈ sets i
    · have hl : (⋂ i ∈ S, X i ⁻¹' sets i) = Set.univ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hall
      have hr : ∀ i ∈ S, P (X i ⁻¹' sets i) = 1 := fun i hi ↦ by
        rw [show X i ⁻¹' sets i = Set.univ by ext ω; simp [X, hall i hi], measure_univ]
      rw [hl, measure_univ, Finset.prod_eq_one hr]
    · push Not at hall
      obtain ⟨j, hjS, hj⟩ := hall
      have hl : (⋂ i ∈ S, X i ⁻¹' sets i) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro h; exact hj (h j hjS)
      have hj0 : P (X j ⁻¹' sets j) = 0 := by
        rw [show X j ⁻¹' sets j = ∅ by ext ω; simp [X, hj], measure_empty]
      rw [hl, measure_empty, (Finset.prod_eq_zero (f := fun i ↦ P (X i ⁻¹' sets i)) hjS hj0).symm]
  have hratio : ∀ ω (n : ℕ), X n ω / ∑ k ∈ Finset.range n, X k ω = (n : ℝ)⁻¹ := fun ω n ↦ by
    simp only [X, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_div]
  have hlim : ∀ ω, limsup (fun n : ℕ ↦ ((X n ω / ∑ k ∈ Finset.range n, X k ω : ℝ) : EReal))
      atTop = 0 := fun ω ↦ by
    simp_rw [hratio]
    exact (EReal.tendsto_coe.mpr
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).limsup_eq
  refine ⟨hindep, fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable, integrable_const 1,
    hratio, hlim, fun hae ↦ ?_⟩
  have hnever : ∀ᵐ ω ∂P, ¬ ∃ᶠ n in atTop, 1 * ∑ k ∈ Finset.range n, X k ω < X n ω :=
    Eventually.of_forall fun ω ↦ by
      rw [Filter.not_frequently, Filter.eventually_atTop]
      refine ⟨1, fun n hn ↦ not_lt.mpr ?_⟩
      simp only [X, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul]
      exact_mod_cast hn
  have hfalse : ∀ᵐ _ω ∂P, False := by
    filter_upwards [hae, hnever] with _ h1 h2 using h2 (h1 1)
  simp [ae_iff] at hfalse

/-- Negative sharpness witness (non-constant bounded i.i.d. sequence): on fair coin flips
`ℕ → Bool` under `Measure.infinitePi`, `X n ω = if ω n then 2 else 1` is non-constant and i.i.d.
with `Integrable (X 0) P`, and its ratio `X n ω / ∑ k ∈ range n, X k ω` converges to `0`. -/
theorem not_kesten_of_bernoulli_bounded :
    let ν : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
    let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let X : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ if ω n then 2 else 1
    IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ n, IdentDistrib (X n) (X 0) P P) ∧
      Integrable (X 0) P ∧
      (∀ ω, Tendsto (fun n : ℕ ↦ X n ω / ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0)) ∧
      (∀ ω, limsup (fun n : ℕ ↦ ((X n ω / ∑ k ∈ Finset.range n, X k ω : ℝ) : EReal))
        atTop = 0) := by
  let ν : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let step : Bool → ℝ := fun b ↦ if b then 2 else 1
  let X : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ step (ω n)
  have hstep_meas : Measurable step := measurable_of_countable step
  have hmeas : ∀ n, Measurable (X n) := fun n ↦ hstep_meas.comp (measurable_pi_apply n)
  have hident : ∀ n, IdentDistrib (X n) (X 0) P P := fun n ↦ by
    refine ⟨(hmeas n).aemeasurable, (hmeas 0).aemeasurable, ?_⟩
    change P.map (step ∘ (fun ω : ℕ → Bool ↦ ω n)) = P.map (step ∘ (fun ω : ℕ → Bool ↦ ω 0))
    rw [← Measure.map_map hstep_meas (measurable_pi_apply n),
      ← Measure.map_map hstep_meas (measurable_pi_apply 0),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) n,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0]
  have hint : Integrable (X 0) P := Integrable.mono' (integrable_const (2 : ℝ))
    (hmeas 0).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      dsimp [X, step]; split_ifs <;> simp)
  have htend : ∀ ω, Tendsto (fun n : ℕ ↦ X n ω / ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) :=
    fun ω ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by
        simpa using ((tendsto_inv_atTop_zero :
          Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).comp
            tendsto_natCast_atTop_atTop).const_mul (2 : ℝ))
      (Eventually.of_forall fun n ↦ div_nonneg (by dsimp [X, step]; split_ifs <;> norm_num)
        (Finset.sum_nonneg fun k _ ↦ by dsimp [X, step]; split_ifs <;> norm_num))
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hnum : X n ω ≤ 2 := by dsimp [X, step]; split_ifs <;> norm_num
        have hden : (n : ℝ) ≤ ∑ k ∈ Finset.range n, X k ω := by
          have h1 : ∀ k, (1 : ℝ) ≤ X k ω := fun k ↦ by dsimp [X, step]; split_ifs <;> norm_num
          simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ h1 k
        calc
          X n ω / ∑ k ∈ Finset.range n, X k ω ≤ 2 / (n : ℝ) :=
            div_le_div₀ (by norm_num) hnum (Nat.cast_pos.mpr hn) hden
          _ = (2 : ℝ) * (n : ℝ)⁻¹ := div_eq_mul_inv (2 : ℝ) (n : ℝ))
  exact ⟨inferInstance, iIndepFun_infinitePi fun _ ↦ hstep_meas, hident, hint, htend,
    fun ω ↦ (EReal.tendsto_coe.mpr (htend ω)).limsup_eq⟩

end Witnesses

end ProbabilityTheory
