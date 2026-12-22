module

public import PaperLib.Probability.Renewal.WaldOvershoot.Basic
public import TauCeti.Probability.Renewal.Excess.Basic

/-!
# Wald's Renewal Overshoot Identity, Excess-Life Defect Equation, and Tail Bounds

Building on `PaperLib.Probability.Renewal.WaldOvershoot.Basic`, this module establishes
first-passage sub-probability bounds, subadditive linear growth, Abraham Wald's renewal overshoot
identity, the fundamental excess-life renewal remainder equation, the Erlang-2 renewal remainder,
and second-order polynomial and exponential tail integral bounds.

## Main declarations

- **First-passage & subadditivity**: `ProbabilityTheory.pairwise_disjoint_firstPassageLevelEvent`,
  `ProbabilityTheory.tsum_measure_firstPassageLevelEvent_le_one`,
  `ProbabilityTheory.tsum_measureReal_firstPassageLevelEvent_le_one`,
  `ProbabilityTheory.firstPassageLevelEvent_arrival_succ`,
  `ProbabilityTheory.le_two_mul_apply_one_mul_of_subadditive`.
- **Wald overshoot**: `ProbabilityTheory.lintegral_add_renewalExcess`,
  `ProbabilityTheory.integrable_renewalExcess`, `ProbabilityTheory.integral_add_renewalExcess`,
  `ProbabilityTheory.integral_add_renewalExcess_eq_one_add_renewalFunction`,
  `ProbabilityTheory.renewalMeasure_real_Iic_eq_slope_mul_add_integral_renewalExcess`,
  `ProbabilityTheory.renewalRemainder_eq_slope_mul_integral_renewalExcess_sub`.
- **Excess-life remainder equation**:
  `MeasureTheory.Measure.renewalRemainder_eq_setIntegral_sub_add`,
  `MeasureTheory.Measure.renewalRemainder_eq_renewalConv_sub_add`,
  `MeasureTheory.Measure.renewalRemainder_eq_setIntegral_renewalRemainderExt_sub_add`,
  `MeasureTheory.Measure.renewalRemainder_eq_integral_renewalRemainderExt_sub_add`.
- **Erlang-2 & tail bounds**: `ProbabilityTheory.erlangTwoRenewalFun_sub_linear`,
  `ProbabilityTheory.hasExpRenewalRemainder_erlangTwoRenewalFun`,
  `ProbabilityTheory.exists_hasPolyRenewalRemainder_erlangTwoRenewalFun`,
  `ProbabilityTheory.setIntegral_sub_sq_le_setIntegral_sq`,
  `ProbabilityTheory.setIntegral_sq_le_rpow_mul_integral_rpow`,
  `ProbabilityTheory.setIntegral_sub_sq_le_rpow_mul_integral_rpow`,
  `ProbabilityTheory.setIntegral_sub_sq_le_exp_mul_integral_exp`.

## References

* Kateryna Akbash, Ivan Matsak, Oleg Zakusylo, *Estimates of the probability of a regenerative
  process reaching a high level*, arXiv:2510.24600 (2025) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Part (a): First-passage sub-probability and subadditive linear growth -/

section FirstPassageAndSubadditivity

/-- First-passage events `firstPassageLevelEvent H x m` over any threshold `x` are pairwise
disjoint across steps `m : ℕ`. -/
theorem pairwise_disjoint_firstPassageLevelEvent {Ω : Type*} (H : ℕ → Ω → ℝ) (x : ℝ) :
    Pairwise (Disjoint on firstPassageLevelEvent H x) := by
  refine (pairwise_disjoint_on (firstPassageLevelEvent H x)).2 fun m n hmn ↦ ?_
  exact Set.disjoint_left.2 fun ω hm hn ↦
    lt_irrefl x (lt_of_lt_of_le (mem_firstPassageLevelEvent_iff.1 hm).2
      ((mem_firstPassageLevelEvent_iff.1 hn).1 m hmn))

/-- On a probability space, the probabilities `P (firstPassageLevelEvent H x m)` of first-passage
events for a measurable sequence `H` sum to at most `1` in `ℝ≥0∞`. -/
theorem tsum_measure_firstPassageLevelEvent_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {H : ℕ → Ω → ℝ}
    (hH : ∀ k, Measurable (H k)) (x : ℝ) :
    ∑' m : ℕ, P (firstPassageLevelEvent H x m) ≤ 1 := by
  rw [← measure_iUnion (pairwise_disjoint_firstPassageLevelEvent H x)
    (measurableSet_firstPassageLevelEvent hH x)]
  exact prob_le_one

/-- On a probability space, the real probabilities `P.real (firstPassageLevelEvent H x m)` form a
summable series. -/
theorem summable_measureReal_firstPassageLevelEvent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {H : ℕ → Ω → ℝ}
    (hH : ∀ k, Measurable (H k)) (x : ℝ) :
    Summable (fun m ↦ P.real (firstPassageLevelEvent H x m)) :=
  ENNReal.summable_toReal
    ((tsum_measure_firstPassageLevelEvent_le_one P hH x).trans_lt ENNReal.one_lt_top).ne

/-- On a probability space, the real probabilities `P.real (firstPassageLevelEvent H x m)` sum to
at most `1`. -/
theorem tsum_measureReal_firstPassageLevelEvent_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {H : ℕ → Ω → ℝ}
    (hH : ∀ k, Measurable (H k)) (x : ℝ) :
    ∑' m : ℕ, P.real (firstPassageLevelEvent H x m) ≤ 1 := by
  have hsum : ∑' m : ℕ, P.real (firstPassageLevelEvent H x m) =
      (∑' m : ℕ, P (firstPassageLevelEvent H x m)).toReal := by
    simp only [measureReal_def]
    exact (ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top P _).symm
  rw [hsum]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top
    (tsum_measure_firstPassageLevelEvent_le_one P hH x)

/-- For non-negative arrival epochs `TauCeti.Probability.arrival T`, the step-`0` first-passage
event over a non-negative threshold `t : ℝ≥0` is empty. -/
theorem firstPassageLevelEvent_arrival_zero {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) :
    firstPassageLevelEvent (fun k ω ↦ (TauCeti.Probability.arrival T k ω : ℝ)) (t : ℝ) 0 = ∅ := by
  ext ω; simp

/-- For non-negative arrival epochs `TauCeti.Probability.arrival T`, the first-passage event at
step `m + 1` over level `t : ℝ≥0` equals `{ω | arrival T m ω ≤ t ∧ t < arrival T (m + 1) ω}`. -/
@[simp]
theorem firstPassageLevelEvent_arrival_succ {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (m : ℕ) :
    firstPassageLevelEvent (fun k ω ↦ (TauCeti.Probability.arrival T k ω : ℝ)) (t : ℝ) (m + 1) =
      {ω | TauCeti.Probability.arrival T m ω ≤ t ∧
        t < TauCeti.Probability.arrival T (m + 1) ω} := by
  ext ω
  simp only [mem_firstPassageLevelEvent_iff, Set.mem_ofPred_eq, NNReal.coe_le_coe,
    NNReal.coe_lt_coe]
  refine ⟨fun ⟨hle, hgt⟩ ↦ ⟨hle m (Nat.lt_succ_self m), hgt⟩, fun ⟨hle, hgt⟩ ↦ ⟨?_, hgt⟩⟩
  exact fun i hi ↦ (TauCeti.Probability.monotone_arrival T ω (Nat.lt_succ_iff.1 hi)).trans hle

private lemma subadditive_apply_nat_succ_le {G : ℝ → ℝ}
    (hsub : ∀ x ≥ 0, ∀ y ≥ 0, G (x + y) ≤ G x + G y) :
    ∀ n : ℕ, G ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * G 1
  | 0 => by simp
  | n + 1 => by
    have hstep : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have ih := subadditive_apply_nat_succ_le hsub n
    have h1 := hsub ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) 1 zero_le_one
    rw [hstep]; linarith

/-- Any function `G : ℝ → ℝ` that is monotone non-decreasing and subadditive on `[0, ∞)` with
`0 ≤ G 1` satisfies the linear growth bound `G x ≤ 2 * G 1 * x` for every `1 ≤ x`. -/
theorem le_two_mul_apply_one_mul_of_subadditive {G : ℝ → ℝ}
    (hmono : MonotoneOn G (Set.Ici 0)) (hsub : ∀ x ≥ 0, ∀ y ≥ 0, G (x + y) ≤ G x + G y)
    (hG1 : 0 ≤ G 1) {x : ℝ} (hx : 1 ≤ x) : G x ≤ 2 * G 1 * x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  let k : ℕ := ⌊x⌋₊
  have hkx : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hxk1 : x ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_floor_add_one x).le
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * x := by push_cast; linarith
  calc G x ≤ G ((k + 1 : ℕ) : ℝ) := hmono hx0 (Nat.cast_nonneg _) hxk1
    _ ≤ ((k + 1 : ℕ) : ℝ) * G 1 := subadditive_apply_nat_succ_le hsub k
    _ ≤ (2 * x) * G 1 := mul_le_mul_of_nonneg_right hk1_le hG1
    _ = 2 * G 1 * x := by ring

end FirstPassageAndSubadditivity

/-! ### Part (b): Wald's renewal overshoot identity -/

section WaldOvershoot

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}

/-- On a probability space, if `T 0` is measurable with `P {ω | T 0 ω = 0} < 1` and integrable
first moment, then `(P.map (T 0)).renewalMean` is strictly positive. -/
theorem renewalMean_map_pos [IsProbabilityMeasure P] (hT0 : Measurable (T 0))
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (P.map (T 0))) :
    0 < (P.map (T 0)).renewalMean := by
  have hF0 : (P.map (T 0)) {0} < 1 := by rwa [Measure.map_apply hT0 (measurableSet_singleton 0)]
  exact (P.map (T 0)).renewalMean_pos hF0 hm1

/-- **Extended Wald renewal overshoot identity.** For independent, identically distributed
non-negative increments that are not almost surely zero, the extended expectation of
`t + renewalExcess T t` equals the product of the renewal measure of `[0, t]` and the extended
mean increment, with no finiteness assumption on the mean. -/
theorem lintegral_add_renewalExcess (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1) (t : ℝ≥0) :
    ∫⁻ ω, ((t : ℝ≥0∞) + (TauCeti.Probability.renewalExcess T t ω : ℝ≥0∞)) ∂P =
      (P.map (T 0)).renewalMeasure (Set.Iic t) * ∫⁻ u, (u : ℝ≥0∞) ∂(P.map (T 0)) := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  let g : ℕ → Ω → ℝ≥0∞ := fun k ↦
    {ω | TauCeti.Probability.arrival T k ω ≤ t}.indicator fun ω ↦ (T k ω : ℝ≥0∞)
  have hg_meas (k : ℕ) : Measurable (g k) :=
    (hT k).coe_nnreal_ennreal.indicator
      (measurableSet_le (TauCeti.Probability.measurable_arrival hT k) measurable_const)
  have hae : ∀ᵐ ω ∂P,
      (t : ℝ≥0∞) + (TauCeti.Probability.renewalExcess T t ω : ℝ≥0∞) = ∑' k : ℕ, g k ω := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop hindep hid hzero] with ω hω
    have hcoe : (t : ℝ≥0∞) + (TauCeti.Probability.renewalExcess T t ω : ℝ≥0∞) =
        (TauCeti.Probability.arrival T
          (TauCeti.Probability.renewalCountNat T t ω + 1) ω : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, TauCeti.Probability.add_renewalExcess hω t]
    rw [hcoe, TauCeti.Probability.arrival_def]; push_cast; symm
    rw [tsum_eq_sum (s := Finset.range (TauCeti.Probability.renewalCountNat T t ω + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem ?_ _
      exact (TauCeti.Probability.le_renewalCountNat_iff hω).1
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    · refine fun k hk ↦ Set.indicator_of_notMem (fun hle ↦ hk ?_) _
      exact Finset.mem_range.2 (Nat.lt_succ_iff.2
        ((TauCeti.Probability.le_renewalCountNat_iff hω).2 hle))
  have hterm (k : ℕ) :
      ∫⁻ ω, g k ω ∂P = (F.convolutionPower k) (Set.Iic t) * ∫⁻ u, (u : ℝ≥0∞) ∂F := by
    have hS : TauCeti.Probability.arrival T k = ∑ j ∈ Finset.range k, T j := by
      ext ω; simp [TauCeti.Probability.arrival_def]
    have hind : IndepFun (TauCeti.Probability.arrival T k) (T k) P :=
      hS ▸ hindep.indepFun_sum_range_succ hT k
    have hpair := (TauCeti.Probability.measurable_arrival hT k).prodMk (hT k)
    have hmap : P.map (fun ω ↦ (TauCeti.Probability.arrival T k ω, T k ω)) =
        (F.convolutionPower k).prod F := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map
          (TauCeti.Probability.measurable_arrival hT k).aemeasurable (hT k).aemeasurable).1 hind,
        (TauCeti.Probability.hasLaw_arrival hindep hid k).map_eq, (hid k).map_eq]
    let φ₁ : ℝ≥0 → ℝ≥0∞ := (Set.Iic t).indicator 1
    let φ₂ : ℝ≥0 → ℝ≥0∞ := fun u ↦ (u : ℝ≥0∞)
    have hφ₁ : Measurable φ₁ := measurable_const.indicator measurableSet_Iic
    have hφ₂ : Measurable φ₂ := measurable_coe_nnreal_ennreal
    have hg_eq (ω : Ω) : g k ω = φ₁ (TauCeti.Probability.arrival T k ω) * φ₂ (T k ω) := by
      by_cases hle : TauCeti.Probability.arrival T k ω ≤ t <;> simp [g, φ₁, φ₂, hle]
    have : IsProbabilityMeasure (F.convolutionPower k) :=
      (TauCeti.Probability.hasLaw_arrival hindep hid k).map_eq ▸ inferInstance
    simp_rw [hg_eq]
    calc ∫⁻ ω, φ₁ (TauCeti.Probability.arrival T k ω) * φ₂ (T k ω) ∂P
        = ∫⁻ p : ℝ≥0 × ℝ≥0, φ₁ p.1 * φ₂ p.2
            ∂P.map (fun ω ↦ (TauCeti.Probability.arrival T k ω, T k ω)) :=
          (lintegral_map ((hφ₁.comp measurable_fst).mul (hφ₂.comp measurable_snd)) hpair).symm
      _ = ∫⁻ p : ℝ≥0 × ℝ≥0, φ₁ p.1 * φ₂ p.2 ∂((F.convolutionPower k).prod F) := by rw [hmap]
      _ = (∫⁻ s, φ₁ s ∂F.convolutionPower k) * (∫⁻ u, φ₂ u ∂F) :=
          lintegral_prod_mul hφ₁.aemeasurable hφ₂.aemeasurable
      _ = (F.convolutionPower k) (Set.Iic t) * ∫⁻ u, (u : ℝ≥0∞) ∂F := by
          rw [lintegral_indicator_one measurableSet_Iic]
  rw [lintegral_congr_ae hae, lintegral_tsum fun k ↦ (hg_meas k).aemeasurable]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← F.renewalMeasure_apply]

/-- For independent, identically distributed non-negative increments with `P {ω | T 0 ω = 0} < 1`
and integrable first moment, the residual excess life `renewalExcess T t` is `P`-integrable at
every time `t : ℝ≥0`. -/
theorem integrable_renewalExcess (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (P.map (T 0))) (t : ℝ≥0) :
    Integrable (fun ω ↦ (TauCeti.Probability.renewalExcess T t ω : ℝ)) P := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  have hF0 : F {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  have hmeas := (TauCeti.Probability.measurable_renewalExcess hT t).coe_nnreal_real
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (TauCeti.Probability.renewalExcess T t ω).coe_nonneg)]
  refine ne_of_lt (lt_of_le_of_lt
    (b := ∫⁻ ω, ((t : ℝ≥0∞) + (TauCeti.Probability.renewalExcess T t ω : ℝ≥0∞)) ∂P) ?_ ?_)
  · exact lintegral_mono fun ω ↦ ENNReal.ofReal_coe_nnreal.trans_le le_add_self
  · rw [lintegral_add_renewalExcess hT hindep hid hzero t, ← F.ofReal_renewalMean hm1]
    exact ENNReal.mul_lt_top (F.renewalMeasure_Iic_lt_top hF0 t) ENNReal.ofReal_lt_top

/-- **Wald's renewal overshoot identity.** For independent, identically distributed non-negative
increments with common law `F = P.map (T 0)` satisfying `P {ω | T 0 ω = 0} < 1` and integrable
first moment, the expectation of `t + renewalExcess T t` equals
`F.renewalMeasure.real (Set.Iic t) * F.renewalMean`. -/
theorem integral_add_renewalExcess (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (P.map (T 0))) (t : ℝ≥0) :
    ∫ ω, ((t : ℝ) + (TauCeti.Probability.renewalExcess T t ω : ℝ)) ∂P =
      (P.map (T 0)).renewalMeasure.real (Set.Iic t) * (P.map (T 0)).renewalMean := by
  let F : Measure ℝ≥0 := P.map (T 0)
  have hmeas : Measurable fun ω ↦ (t : ℝ) + (TauCeti.Probability.renewalExcess T t ω : ℝ) :=
    measurable_const.add (TauCeti.Probability.measurable_renewalExcess hT t).coe_nnreal_real
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ (t : ℝ) + (TauCeti.Probability.renewalExcess T t ω : ℝ) :=
    Eventually.of_forall fun ω ↦ add_nonneg t.coe_nonneg
      (TauCeti.Probability.renewalExcess T t ω).coe_nonneg
  have hcongr : (∫⁻ ω, ENNReal.ofReal
      ((t : ℝ) + (TauCeti.Probability.renewalExcess T t ω : ℝ)) ∂P) =
      ∫⁻ ω, ((t : ℝ≥0∞) + (TauCeti.Probability.renewalExcess T t ω : ℝ≥0∞)) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [ENNReal.ofReal_add t.coe_nonneg (TauCeti.Probability.renewalExcess T t ω).coe_nonneg,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable, hcongr,
    lintegral_add_renewalExcess hT hindep hid hzero t, ← F.ofReal_renewalMean hm1,
    ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_ofReal F.renewalMean_nonneg]

/-- Equivalent renewal-function form of Wald's renewal overshoot identity:
`∫ ω, (t + renewalExcess T t ω) ∂P = (1 + (F.renewalFunction t).toReal) * F.renewalMean`. -/
theorem integral_add_renewalExcess_eq_one_add_renewalFunction
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (P.map (T 0))) (t : ℝ≥0) :
    ∫ ω, ((t : ℝ) + (TauCeti.Probability.renewalExcess T t ω : ℝ)) ∂P =
      (1 + ((P.map (T 0)).renewalFunction t).toReal) * (P.map (T 0)).renewalMean := by
  have := hindep.isProbabilityMeasure
  have hF0 : (P.map (T 0)) {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  rw [integral_add_renewalExcess hT hindep hid hzero hm1 t,
    (P.map (T 0)).renewalMeasure_real_Iic_mul_renewalMean hF0 t]

/-- Dividing Wald's renewal overshoot identity by `F.renewalMean > 0` expresses `U([0, t])` as
`c_R(F) t + c_R(F) ∫ ω, renewalExcess T t ω ∂P`. -/
theorem renewalMeasure_real_Iic_eq_slope_mul_add_integral_renewalExcess
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (P.map (T 0))) (t : ℝ≥0) :
    (P.map (T 0)).renewalMeasure.real (Set.Iic t) =
      (P.map (T 0)).renewalAsymptoticSlope * (t : ℝ) +
        (P.map (T 0)).renewalAsymptoticSlope *
          ∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  have hpos : 0 < F.renewalMean := renewalMean_map_pos (hT 0) hzero hm1
  have hwald := integral_add_renewalExcess hT hindep hid hzero hm1 t
  rw [integral_add (integrable_const (t : ℝ)) (integrable_renewalExcess hT hindep hid hzero hm1 t),
    integral_const, probReal_univ, one_smul] at hwald
  calc F.renewalMeasure.real (Set.Iic t)
      = (F.renewalMeasure.real (Set.Iic t) * F.renewalMean) * (F.renewalMean)⁻¹ := by
          rw [mul_inv_cancel_right₀ hpos.ne']
    _ = ((t : ℝ) + ∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P) *
          F.renewalAsymptoticSlope := by rw [← hwald, F.renewalAsymptoticSlope_apply]
    _ = F.renewalAsymptoticSlope * (t : ℝ) +
          F.renewalAsymptoticSlope * ∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P := by
          ring

/-- Under a finite second moment of `F = P.map (T 0)`, the renewal remainder `F.renewalRemainder t`
equals `c_R(F) ∫ ω, renewalExcess T t ω ∂P - c'_R(F)`. -/
theorem renewalRemainder_eq_slope_mul_integral_renewalExcess_sub
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) (P.map (T 0))) (t : ℝ≥0) :
    (P.map (T 0)).renewalRemainder t =
      (P.map (T 0)).renewalAsymptoticSlope *
        (∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P) -
        (P.map (T 0)).renewalAsymptoticIntercept := by
  have := hindep.isProbabilityMeasure
  have hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (P.map (T 0)) :=
    ((memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr
      hm2).integrable one_le_two
  rw [(P.map (T 0)).renewalRemainder_apply t,
    renewalMeasure_real_Iic_eq_slope_mul_add_integral_renewalExcess hT hindep hid hzero hm1 t]
  ring

end WaldOvershoot

end ProbabilityTheory

namespace MeasureTheory.Measure

/-! ### Part (c): Fundamental excess-life renewal remainder equation -/

section ExcessLifeRemainderEquation

/-- **Fundamental excess-life renewal remainder equation.** For any probability measure `F` on
`ℝ≥0` with `F {0} < 1` and finite second moment, for every `t : ℝ≥0`,
`Δ_F(t) = ∫_{[0, t]} Δ_F(t - u) dF(u) - c'_R(F) F((t, ∞)) + c_R(F) ∫_{(t, ∞)} (u - t) dF(u)`. -/
theorem renewalRemainder_eq_setIntegral_sub_add (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : F {0} < 1) (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F) (t : ℝ≥0) :
    F.renewalRemainder t =
      (∫ u in Set.Iic t, F.renewalRemainder (t - u) ∂F) -
        F.renewalAsymptoticIntercept * F.real (Set.Ioi t) +
        F.renewalAsymptoticSlope * ∫ u in Set.Ioi t, ((u : ℝ) - (t : ℝ)) ∂F := by
  have hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F :=
    ((memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr
      hm2).integrable one_le_two
  have hslope_mul := F.renewalAsymptoticSlope_mul_renewalMean hF hm1
  let := F.isLocallyFiniteMeasure_renewalMeasure hF
  have hU_eq : F.renewalMeasure.real (Set.Iic t) =
      1 + ∫ u in Set.Iic t, F.renewalMeasure.real (Set.Iic (t - u)) ∂F := by
    have h1 := TauCeti.Probability.renewalConv_renewalMeasure_eq_add (μ := F) (t := t)
      (h := fun _ ↦ (1 : ℝ)) measurable_const (C := 1) (fun _ _ ↦ by simp)
    rwa [F.renewalMeasure.renewalConv_const_one, TauCeti.Probability.renewalConv_def] at h1
  have hU_meas : Measurable fun s : ℝ≥0 ↦ F.renewalMeasure.real (Set.Iic s) :=
    Monotone.measurable fun a b hab ↦
      measureReal_mono (Set.Iic_subset_Iic.2 hab) measure_Iic_lt_top.ne
  have hU_bd : ∀ s ≤ t,
      |F.renewalMeasure.real (Set.Iic s)| ≤ F.renewalMeasure.real (Set.Iic t) := fun s hs ↦ by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (Set.Iic_subset_Iic.2 hs) measure_Iic_lt_top.ne
  have hint_U := TauCeti.Probability.integrableOn_Iic_sub hU_meas hU_bd (measure_ne_top F _)
  let L : ℝ≥0 → ℝ := fun s ↦ F.renewalAsymptoticSlope * (s : ℝ) + F.renewalAsymptoticIntercept
  have hL_meas : Measurable L :=
    (measurable_const.mul measurable_coe_nnreal_real).add measurable_const
  have hL_bd : ∀ s ≤ t, |L s| ≤ L t := fun s hs ↦ by
    have hLs : 0 ≤ L s := add_nonneg (mul_nonneg F.renewalAsymptoticSlope_nonneg s.coe_nonneg)
      F.renewalAsymptoticIntercept_nonneg
    have hmul := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) F.renewalAsymptoticSlope_nonneg
    rw [abs_of_nonneg hLs]; dsimp only [L]; linarith
  have hint_L := TauCeti.Probability.integrableOn_Iic_sub hL_meas hL_bd (measure_ne_top F _)
  have hrem_int : (∫ u in Set.Iic t, F.renewalRemainder (t - u) ∂F) =
      (∫ u in Set.Iic t, F.renewalMeasure.real (Set.Iic (t - u)) ∂F) -
        ∫ u in Set.Iic t, L (t - u) ∂F := by
    simp_rw [F.renewalRemainder_apply]; exact integral_sub hint_U hint_L
  have hL_int : (∫ u in Set.Iic t, L (t - u) ∂F) =
      L t * F.real (Set.Iic t) - F.renewalAsymptoticSlope * ∫ u in Set.Iic t, (u : ℝ) ∂F := by
    have hcongr : ∫ u in Set.Iic t, L (t - u) ∂F =
        ∫ u in Set.Iic t, (L t - F.renewalAsymptoticSlope * (u : ℝ)) ∂F :=
      setIntegral_congr_fun measurableSet_Iic fun u hu ↦ by
        simp only [L, NNReal.coe_sub (Set.mem_Iic.1 hu)]; ring
    rw [hcongr, integral_sub integrableOn_const (hm1.const_mul _).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm (F.real (Set.Iic t)) (L t), integral_const_mul]
  have hprob_split : F.real (Set.Iic t) = 1 - F.real (Set.Ioi t) := by
    have h := probReal_compl_eq_one_sub (μ := F) (s := Set.Iic t) measurableSet_Iic
    rw [Set.compl_Iic] at h; linarith
  have hmean_split :
      (∫ u in Set.Iic t, (u : ℝ) ∂F) = F.renewalMean - ∫ u in Set.Ioi t, (u : ℝ) ∂F := by
    have h := integral_add_compl (s := Set.Iic t) measurableSet_Iic hm1
    rw [Set.compl_Iic, ← F.renewalMean_apply] at h; linarith
  have htail_int : ∫ u in Set.Ioi t, ((u : ℝ) - (t : ℝ)) ∂F =
      (∫ u in Set.Ioi t, (u : ℝ) ∂F) - F.real (Set.Ioi t) * (t : ℝ) := by
    rw [integral_sub hm1.integrableOn integrableOn_const, setIntegral_const, smul_eq_mul]
  have hIU : (∫ u in Set.Iic t, F.renewalMeasure.real (Set.Iic (t - u)) ∂F) =
      (∫ u in Set.Iic t, F.renewalRemainder (t - u) ∂F) + ∫ u in Set.Iic t, L (t - u) ∂F := by
    linarith [hrem_int]
  rw [F.renewalRemainder_apply t, hU_eq, hIU, hL_int, hprob_split, hmean_split, htail_int]
  dsimp only [L]
  linear_combination -hslope_mul

/-- Equivalent `renewalConv` formulation of the excess-life renewal remainder equation. -/
theorem renewalRemainder_eq_renewalConv_sub_add (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : F {0} < 1) (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F) (t : ℝ≥0) :
    F.renewalRemainder t = TauCeti.Probability.renewalConv F.renewalRemainder F t -
      F.renewalAsymptoticIntercept * F.real (Set.Ioi t) +
      F.renewalAsymptoticSlope * ∫ u in Set.Ioi t, ((u : ℝ) - (t : ℝ)) ∂F := by
  rw [TauCeti.Probability.renewalConv_def]; exact F.renewalRemainder_eq_setIntegral_sub_add hF hm2 t

/-- Set-integral `F.renewalRemainderExt` form of the excess-life renewal remainder equation. -/
theorem renewalRemainder_eq_setIntegral_renewalRemainderExt_sub_add (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : F {0} < 1) (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F)
    (t : ℝ≥0) :
    F.renewalRemainder t = (∫ u in Set.Iic t, F.renewalRemainderExt ((t : ℝ) - (u : ℝ)) ∂F) -
      F.renewalAsymptoticIntercept * F.real (Set.Ioi t) +
      F.renewalAsymptoticSlope * ∫ u in Set.Ioi t, ((u : ℝ) - (t : ℝ)) ∂F := by
  have hcongr : (∫ u in Set.Iic t, F.renewalRemainderExt ((t : ℝ) - (u : ℝ)) ∂F) =
      ∫ u in Set.Iic t, F.renewalRemainder (t - u) ∂F :=
    setIntegral_congr_fun measurableSet_Iic fun u hu ↦ by
      rw [← NNReal.coe_sub (Set.mem_Iic.1 hu), F.renewalRemainderExt_coe]
  rw [hcongr]; exact F.renewalRemainder_eq_setIntegral_sub_add hF hm2 t

/-- Full-line `F.renewalRemainderExt` formulation of the fundamental excess-life renewal remainder
equation, integrating `u ↦ F.renewalRemainderExt ((t : ℝ) - (u : ℝ))` over all of `ℝ≥0`. -/
theorem renewalRemainder_eq_integral_renewalRemainderExt_sub_add (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : F {0} < 1) (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F)
    (t : ℝ≥0) :
    F.renewalRemainder t =
      (∫ u, F.renewalRemainderExt ((t : ℝ) - (u : ℝ)) ∂F) -
        F.renewalAsymptoticIntercept * F.real (Set.Ioi t) +
        F.renewalAsymptoticSlope * ∫ u in Set.Ioi t, ((u : ℝ) - (t : ℝ)) ∂F := by
  have hind : (fun u : ℝ≥0 ↦ F.renewalRemainderExt ((t : ℝ) - (u : ℝ))) =
      (Set.Iic t).indicator fun u ↦ F.renewalRemainder (t - u) := by
    ext u; by_cases hu : u ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 hu), ← NNReal.coe_sub hu, F.renewalRemainderExt_coe]
    · have hneg : (t : ℝ) - (u : ℝ) < 0 := sub_neg.2 (NNReal.coe_lt_coe.2 (not_le.1 hu))
      rw [Set.indicator_of_notMem (by simpa using hu), F.renewalRemainderExt_of_neg hneg]
  rw [hind, integral_indicator measurableSet_Iic]
  exact F.renewalRemainder_eq_setIntegral_sub_add hF hm2 t

end ExcessLifeRemainderEquation

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### Part (d): Erlang-2 remainder and second-order tail bounds -/

section ErlangTwoAndTailBounds

/-- The zero function fails the polynomial renewal remainder bound at `(1, 0, 3, 1)`. -/
theorem not_hasPolyRenewalRemainder_zero : ¬ HasPolyRenewalRemainder 0 1 0 3 1 := by
  intro h; have h1 := (hasPolyRenewalRemainder_iff.1 h).2 1 zero_lt_one
  have hrpow : ((1 + 1 : ℝ) ^ (-(3 - 2 : ℝ))) = (1 / 2 : ℝ) := by norm_num [Real.rpow_neg_one]
  rw [Pi.zero_apply, hrpow] at h1; norm_num at h1

/-- The zero function fails the exponential renewal remainder bound at `(1, 0, 1, 1)`. -/
theorem not_hasExpRenewalRemainder_zero : ¬ HasExpRenewalRemainder 0 1 0 1 1 := by
  intro h; have h1 := (hasExpRenewalRemainder_iff.1 h).2.2 1 zero_lt_one
  have hexp : Real.exp (-1 * (1 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  rw [Pi.zero_apply] at h1
  linarith [abs_nonneg ((0 : ℝ) - (1 * 1 + 0)), show |(0 : ℝ) - (1 * 1 + 0)| = 1 by norm_num]

/-- Exact algebraic remainder of `erlangTwoRenewalFun lam` relative to `(lam / 2) * x - 1 / 4`. -/
theorem erlangTwoRenewalFun_sub_linear (lam x : ℝ) :
    erlangTwoRenewalFun lam x - (lam / 2 * x - 1 / 4) = Real.exp (-2 * lam * x) / 4 := by
  rw [erlangTwoRenewalFun_apply]; ring

/-- The remainder `erlangTwoRenewalFun lam x - (lam / 2 * x - 1 / 4)` is strictly positive. -/
theorem erlangTwoRenewalFun_sub_linear_pos (lam x : ℝ) :
    0 < erlangTwoRenewalFun lam x - (lam / 2 * x - 1 / 4) := by
  rw [erlangTwoRenewalFun_sub_linear]; positivity

/-- For `0 < lam`, `erlangTwoRenewalFun lam` satisfies the exponential renewal remainder bound with
parameters `(lam / 2, -1 / 4, 1 / 4, 2 * lam)`. -/
theorem hasExpRenewalRemainder_erlangTwoRenewalFun {lam : ℝ} (hlam : 0 < lam) :
    HasExpRenewalRemainder (erlangTwoRenewalFun lam) (lam / 2) (-1 / 4) (1 / 4) (2 * lam) := by
  refine hasExpRenewalRemainder_iff.2 ⟨by norm_num, by positivity, fun x _ ↦ ?_⟩
  have heq : erlangTwoRenewalFun lam x - (lam / 2 * x + -1 / 4) =
      erlangTwoRenewalFun lam x - (lam / 2 * x - 1 / 4) := by ring
  rw [heq, erlangTwoRenewalFun_sub_linear, abs_of_pos (by positivity)]; ring_nf; rfl

/-- For `0 < lam`, `erlangTwoRenewalFun lam` satisfies the polynomial renewal remainder bound of
every real order `κ : ℝ`. -/
theorem exists_hasPolyRenewalRemainder_erlangTwoRenewalFun {lam : ℝ} (hlam : 0 < lam) (κ : ℝ) :
    ∃ Cφ > 0, HasPolyRenewalRemainder (erlangTwoRenewalFun lam) (lam / 2) (-1 / 4) κ Cφ :=
  (hasExpRenewalRemainder_erlangTwoRenewalFun hlam).exists_hasPolyRenewalRemainder κ

/-- Non-vacuity witness on `ℝ → ℝ` for `HasExpRenewalRemainder`. -/
theorem exists_hasExpRenewalRemainder :
    ∃ G : ℝ → ℝ, HasExpRenewalRemainder G (1 / 2) (-1 / 4) (1 / 4) 2 :=
  ⟨erlangTwoRenewalFun 1, by simpa using hasExpRenewalRemainder_erlangTwoRenewalFun zero_lt_one⟩

/-- Non-tautology witness on `ℝ → ℝ` for `HasExpRenewalRemainder`. -/
theorem exists_not_hasExpRenewalRemainder : ∃ G : ℝ → ℝ, ¬ HasExpRenewalRemainder G 1 0 1 1 :=
  ⟨0, not_hasExpRenewalRemainder_zero⟩

/-- Non-vacuity witness on `ℝ → ℝ` for `HasPolyRenewalRemainder`. -/
theorem exists_hasPolyRenewalRemainder (κ : ℝ) :
    ∃ (G : ℝ → ℝ) (Cφ : ℝ), HasPolyRenewalRemainder G (1 / 2) (-1 / 4) κ Cφ :=
  let ⟨Cφ, _, hCφ⟩ := exists_hasPolyRenewalRemainder_erlangTwoRenewalFun zero_lt_one κ
  ⟨erlangTwoRenewalFun 1, Cφ, hCφ⟩

/-- Non-tautology witness on `ℝ → ℝ` for `HasPolyRenewalRemainder`. -/
theorem exists_not_hasPolyRenewalRemainder : ∃ G : ℝ → ℝ, ¬ HasPolyRenewalRemainder G 1 0 3 1 :=
  ⟨0, not_hasPolyRenewalRemainder_zero⟩

/-- Separation witness on `ℝ → ℝ`: the inverse-linear function `x ↦ (1 + x)⁻¹` satisfies the
polynomial renewal remainder bound of order `3` with `(cR, cR', Cφ) = (0, 0, 1)`, yet fails every
exponential renewal remainder bound at `(cR, cR') = (0, 0)`. -/
theorem exists_hasPolyRenewalRemainder_not_hasExpRenewalRemainder :
    ∃ G : ℝ → ℝ, HasPolyRenewalRemainder G 0 0 3 1 ∧
      ∀ Cφ Cφ' : ℝ, ¬ HasExpRenewalRemainder G 0 0 Cφ Cφ' := by
  refine ⟨fun x ↦ (1 + x)⁻¹, ?_, ?_⟩
  · refine hasPolyRenewalRemainder_iff.2 ⟨zero_lt_one, fun x hx ↦ ?_⟩
    have hx1 : 0 < 1 + x := by linarith
    have hrpow : (1 + x) ^ (-(3 - 2 : ℝ)) = (1 + x)⁻¹ := by
      norm_num [Real.rpow_neg_one]
    rw [zero_mul, add_zero, sub_zero, abs_of_pos (inv_pos.2 hx1), hrpow, one_mul]
  · intro Cφ Cφ' hexp
    obtain ⟨hCφ, hCφ', hbd⟩ := hasExpRenewalRemainder_iff.1 hexp
    let x : ℝ := max 1 (8 * Cφ / Cφ' ^ 2 + 1)
    have hx1 : 1 ≤ x := le_max_left _ _
    have hx0 : 0 < x := by linarith
    have hx_gt : 8 * Cφ / Cφ' ^ 2 < x := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hbx := hbd x hx0
    have h1x : 0 < 1 + x := by linarith
    rw [zero_mul, add_zero, sub_zero, abs_of_pos (inv_pos.2 h1x), neg_mul, Real.exp_neg] at hbx
    have hquad : (1 + Cφ' * x / 2) ^ 2 ≤ Real.exp (Cφ' * x) := by
      have hhalf : 1 + Cφ' * x / 2 ≤ Real.exp (Cφ' * x / 2) := by
        linarith [Real.add_one_le_exp (Cφ' * x / 2)]
      have hsq := pow_le_pow_left₀ (by positivity) hhalf 2
      rwa [← Real.exp_natCast_mul, show (2 : ℕ) * (Cφ' * x / 2) = Cφ' * x by ring] at hsq
    have hmul_pos : 0 < Cφ' ^ 2 * x := by positivity
    have hcx : 8 * Cφ < Cφ' ^ 2 * x := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < Cφ' ^ 2)).1 hx_gt
      linarith
    have hgt : Cφ * (1 + x) < Real.exp (Cφ' * x) := by
      have hsq_exp : Cφ' ^ 2 * x ^ 2 / 4 < Real.exp (Cφ' * x) := by
        have : (1 + Cφ' * x / 2) ^ 2 = 1 + Cφ' * x + Cφ' ^ 2 * x ^ 2 / 4 := by ring
        nlinarith [mul_pos hCφ' hx0]
      have h2x : Cφ * (1 + x) ≤ 2 * Cφ * x := by nlinarith
      nlinarith
    have hle : Real.exp (Cφ' * x) ≤ Cφ * (1 + x) := by
      have h1 : (1 + x) * (1 + x)⁻¹ ≤ (1 + x) * (Cφ * (Real.exp (Cφ' * x))⁻¹) :=
        mul_le_mul_of_nonneg_left hbx h1x.le
      rw [mul_inv_cancel₀ h1x.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (Cφ' * x)).le
      rw [one_mul, show (1 + x) * (Cφ * (Real.exp (Cφ' * x))⁻¹) * Real.exp (Cφ' * x) =
        Cφ * (1 + x) * ((Real.exp (Cφ' * x))⁻¹ * Real.exp (Cφ' * x)) by ring,
        inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one] at h2
      exact h2
    linarith

private lemma sq_le_rpow_mul_rpow_on_tail {y x κ : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hκ : 2 ≤ κ) :
    y ^ 2 ≤ x ^ (2 - κ) * y ^ κ := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h2 : y ^ (2 : ℕ) = y ^ (2 : ℝ) := (Real.rpow_natCast y 2).symm
  have hsplit : y ^ (2 : ℝ) = y ^ (2 - κ) * y ^ κ := by rw [← Real.rpow_add hy (2 - κ) κ]; ring_nf
  rw [h2, hsplit]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith))
    (Real.rpow_nonneg hy.le κ)

private lemma integrableOn_sq_of_integrable_rpow {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {H₁ : Ω' → ℝ} (hH₁ : Measurable H₁) {x κ : ℝ}
    (hx : 0 < x) (hκ : 2 ≤ κ) (hint : Integrable (fun ω ↦ H₁ ω ^ κ) ν) :
    IntegrableOn (fun ω ↦ H₁ ω ^ 2) {ω | x ≤ H₁ ω} ν := by
  have hs : MeasurableSet {ω | x ≤ H₁ ω} := measurableSet_le measurable_const hH₁
  refine ((hint.const_mul (x ^ (2 - κ))).integrableOn).mono'
    (hH₁.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_rpow_mul_rpow_on_tail hx hω hκ

/-- On any measure space `(Ω', ν)`, if `H₁ : Ω' → ℝ` is measurable, `0 < x`, `2 ≤ κ`, and
`H₁ ^ κ` is `ν`-integrable, then
`∫ ω in {ω | x ≤ H₁ ω}, (H₁ ω - x) ^ 2 ∂ν ≤ ∫ ω in {ω | x ≤ H₁ ω}, H₁ ω ^ 2 ∂ν`. -/
theorem setIntegral_sub_sq_le_setIntegral_sq {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    {H₁ : Ω' → ℝ} (hH₁ : Measurable H₁) {x κ : ℝ} (hx : 0 < x) (hκ : 2 ≤ κ)
    (hint : Integrable (fun ω ↦ H₁ ω ^ κ) ν) :
    ∫ ω in {ω | x ≤ H₁ ω}, (H₁ ω - x) ^ 2 ∂ν ≤ ∫ ω in {ω | x ≤ H₁ ω}, H₁ ω ^ 2 ∂ν := by
  have hs : MeasurableSet {ω | x ≤ H₁ ω} := measurableSet_le measurable_const hH₁
  have hint_sq := integrableOn_sq_of_integrable_rpow hH₁ hx hκ hint
  have hint_sub : IntegrableOn (fun ω ↦ (H₁ ω - x) ^ 2) {ω | x ≤ H₁ ω} ν := by
    refine hint_sq.mono' ((hH₁.sub_const x).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with ω (hω : x ≤ H₁ ω)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith
  exact setIntegral_mono_on hint_sub hint_sq hs fun ω (hω : x ≤ H₁ ω) ↦ by nlinarith

/-- On any measure space `(Ω', ν)`, for measurable `H₁ ≥ 0`, `0 < x`, and `2 ≤ κ` with
`H₁ ^ κ` integrable, `∫ ω in {ω | x ≤ H₁ ω}, H₁ ω ^ 2 ∂ν ≤ x ^ (2 - κ) * ∫ ω, H₁ ω ^ κ ∂ν`. -/
theorem setIntegral_sq_le_rpow_mul_integral_rpow {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') {H₁ : Ω' → ℝ} (hH₁ : Measurable H₁) (hH₁_nonneg : ∀ ω, 0 ≤ H₁ ω)
    {x κ : ℝ} (hx : 0 < x) (hκ : 2 ≤ κ) (hint : Integrable (fun ω ↦ H₁ ω ^ κ) ν) :
    ∫ ω in {ω | x ≤ H₁ ω}, H₁ ω ^ 2 ∂ν ≤ x ^ (2 - κ) * ∫ ω, H₁ ω ^ κ ∂ν := by
  have hs : MeasurableSet {ω | x ≤ H₁ ω} := measurableSet_le measurable_const hH₁
  have hint_sq := integrableOn_sq_of_integrable_rpow hH₁ hx hκ hint
  calc ∫ ω in {ω | x ≤ H₁ ω}, H₁ ω ^ 2 ∂ν
      ≤ ∫ ω in {ω | x ≤ H₁ ω}, x ^ (2 - κ) * H₁ ω ^ κ ∂ν :=
        setIntegral_mono_on hint_sq (hint.const_mul (x ^ (2 - κ))).integrableOn hs
          fun ω hω ↦ sq_le_rpow_mul_rpow_on_tail hx hω hκ
    _ = x ^ (2 - κ) * ∫ ω in {ω | x ≤ H₁ ω}, H₁ ω ^ κ ∂ν := integral_const_mul _ _
    _ ≤ x ^ (2 - κ) * ∫ ω, H₁ ω ^ κ ∂ν :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint
            (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hH₁_nonneg ω) κ))
          (Real.rpow_nonneg hx.le _)

/-- Chained polynomial excess-tail bound: on any measure space `(Ω', ν)`, for measurable `H₁ ≥ 0`,
`0 < x`, and `2 ≤ κ` with `H₁ ^ κ` integrable,
`∫ ω in {ω | x ≤ H₁ ω}, (H₁ ω - x) ^ 2 ∂ν ≤ x ^ (2 - κ) * ∫ ω, H₁ ω ^ κ ∂ν`. -/
theorem setIntegral_sub_sq_le_rpow_mul_integral_rpow {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') {H₁ : Ω' → ℝ} (hH₁ : Measurable H₁) (hH₁_nonneg : ∀ ω, 0 ≤ H₁ ω)
    {x κ : ℝ} (hx : 0 < x) (hκ : 2 ≤ κ) (hint : Integrable (fun ω ↦ H₁ ω ^ κ) ν) :
    ∫ ω in {ω | x ≤ H₁ ω}, (H₁ ω - x) ^ 2 ∂ν ≤ x ^ (2 - κ) * ∫ ω, H₁ ω ^ κ ∂ν :=
  (setIntegral_sub_sq_le_setIntegral_sq ν hH₁ hx hκ hint).trans
    (setIntegral_sq_le_rpow_mul_integral_rpow ν hH₁ hH₁_nonneg hx hκ hint)

private lemma sub_sq_le_exp_mul_exp {y x c : ℝ} (hc : 0 < c) (hy0 : 0 ≤ y) (hxy : x ≤ y) :
    (y - x) ^ 2 ≤ (16 / c ^ 2) * Real.exp (-(c / 2) * x) * Real.exp (c * y) := by
  let z : ℝ := c * (y - x) / 4
  have hz_nonneg : 0 ≤ z := div_nonneg (mul_nonneg hc.le (sub_nonneg.2 hxy)) (by positivity)
  have hz_exp : z ≤ Real.exp z :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp z)
  have hsq : z ^ 2 ≤ Real.exp (2 * z) := by
    calc z ^ 2 ≤ (Real.exp z) ^ 2 := pow_le_pow_left₀ hz_nonneg hz_exp 2
      _ = Real.exp (2 * z) := by rw [sq, ← Real.exp_add, two_mul]
  have hexp_mono : Real.exp (2 * z) ≤ Real.exp (-(c / 2) * x) * Real.exp (c * y) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; dsimp only [z]; nlinarith
  have hz2 : z ^ 2 = (c ^ 2 / 16) * (y - x) ^ 2 := by dsimp only [z]; ring
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hcomb := hz2 ▸ hsq.trans hexp_mono
  calc (y - x) ^ 2 = (16 / c ^ 2) * ((c ^ 2 / 16) * (y - x) ^ 2) := by field_simp [hc2.ne']
    _ ≤ (16 / c ^ 2) * (Real.exp (-(c / 2) * x) * Real.exp (c * y)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (16 / c ^ 2) * Real.exp (-(c / 2) * x) * Real.exp (c * y) := by ring

private lemma setIntegral_sub_sq_le_exp_aux {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') {H₁ : Ω' → ℝ} (hH₁ : Measurable H₁) {x c : ℝ}
    (hH₁_tail : ∀ ω, x ≤ H₁ ω → 0 ≤ H₁ ω) (hc : 0 < c)
    (hint : Integrable (fun ω ↦ Real.exp (c * H₁ ω)) ν) :
    ∫ ω in {ω | x ≤ H₁ ω}, (H₁ ω - x) ^ 2 ∂ν ≤
      (16 / c ^ 2) * Real.exp (-(c / 2) * x) * ∫ ω, Real.exp (c * H₁ ω) ∂ν := by
  have hs : MeasurableSet {ω | x ≤ H₁ ω} := measurableSet_le measurable_const hH₁
  let K : ℝ := (16 / c ^ 2) * Real.exp (-(c / 2) * x)
  have hK : 0 ≤ K := by positivity
  have hint_dom : IntegrableOn (fun ω ↦ K * Real.exp (c * H₁ ω)) {ω | x ≤ H₁ ω} ν :=
    (hint.const_mul K).integrableOn
  have hint_sub : IntegrableOn (fun ω ↦ (H₁ ω - x) ^ 2) {ω | x ≤ H₁ ω} ν := by
    refine hint_dom.mono' ((hH₁.sub_const x).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sub_sq_le_exp_mul_exp hc (hH₁_tail ω hω) hω
  calc ∫ ω in {ω | x ≤ H₁ ω}, (H₁ ω - x) ^ 2 ∂ν
      ≤ ∫ ω in {ω | x ≤ H₁ ω}, K * Real.exp (c * H₁ ω) ∂ν :=
        setIntegral_mono_on hint_sub hint_dom hs fun ω hω ↦
          sub_sq_le_exp_mul_exp hc (hH₁_tail ω hω) hω
    _ = K * ∫ ω in {ω | x ≤ H₁ ω}, Real.exp (c * H₁ ω) ∂ν := integral_const_mul _ _
    _ ≤ K * ∫ ω, Real.exp (c * H₁ ω) ∂ν :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint (Eventually.of_forall fun ω ↦ Real.exp_nonneg _)) hK

/-- Exponential second-order excess-tail bound: on any measure space `(Ω', ν)`, for measurable
`H₁ ≥ 0`, any real `x`, and `0 < c` with `Real.exp (c * H₁)` integrable, the tail integral
`∫ ω in {ω | x ≤ H₁ ω}, (H₁ ω - x) ^ 2 ∂ν` is at most
`(16 / c ^ 2) * Real.exp (-(c / 2) * x) * ∫ ω, Real.exp (c * H₁ ω) ∂ν`. -/
theorem setIntegral_sub_sq_le_exp_mul_integral_exp {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') {H₁ : Ω' → ℝ} (hH₁ : Measurable H₁) (hH₁_nonneg : ∀ ω, 0 ≤ H₁ ω)
    (x : ℝ) {c : ℝ} (hc : 0 < c) (hint : Integrable (fun ω ↦ Real.exp (c * H₁ ω)) ν) :
    ∫ ω in {ω | x ≤ H₁ ω}, (H₁ ω - x) ^ 2 ∂ν ≤
      (16 / c ^ 2) * Real.exp (-(c / 2) * x) * ∫ ω, Real.exp (c * H₁ ω) ∂ν :=
  setIntegral_sub_sq_le_exp_aux ν hH₁ (fun ω _ ↦ hH₁_nonneg ω) hc hint

/-- Exponential second-order excess-tail bound for non-negative thresholds `0 ≤ x` without global
non-negativity of `H₁`. -/
theorem setIntegral_sub_sq_le_exp_mul_integral_exp_of_nonneg {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') {H₁ : Ω' → ℝ} (hH₁ : Measurable H₁) {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (hint : Integrable (fun ω ↦ Real.exp (c * H₁ ω)) ν) :
    ∫ ω in {ω | x ≤ H₁ ω}, (H₁ ω - x) ^ 2 ∂ν ≤
      (16 / c ^ 2) * Real.exp (-(c / 2) * x) * ∫ ω, Real.exp (c * H₁ ω) ∂ν :=
  setIntegral_sub_sq_le_exp_aux ν hH₁ (fun _ hω ↦ hx.trans hω) hc hint

end ErlangTwoAndTailBounds

end ProbabilityTheory
