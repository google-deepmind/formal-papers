module

public import PaperLib.Probability.Renewal.WaldOvershoot.Remainder
public import TauCeti.Probability.Renewal.Equilibrium

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.LocalBound

/-!
# Lorden's Renewal Excess Inequality and Integrated-Tail Series Bounds

This module establishes Gary Lorden's second-moment upper bound on the expected residual waiting
time (excess life) of an ordinary renewal process, together with the integrated-tail integral and
convolution-series bounds used in quantitative exponential approximations for geometric
convolutions.

Given non-negative i.i.d. increments `T : ℕ → Ω → ℝ≥0` with common law `F = P.map (T 0)` satisfying
`P {ω | T 0 ω = 0} < 1` and finite second moment `F.renewalSecondMoment`:

1. **First-passage index and pathwise excess integral**: `ProbabilityTheory.firstPassageIdx` gives
   the index `renewalCountNat T t ω + 1` of the first arrival strictly after `t` on nonexplosive
   paths, and `ProbabilityTheory.intervalIntegral_renewalExcess_eq` computes
   `∫ x in (0 : ℝ)..(t : ℝ), (renewalExcess T (Real.toNNReal x) ω : ℝ)` pathwise as
   `(1 / 2) * ∑ k < firstPassageIdx T t ω, (T k ω) ^ 2 - (1 / 2) * (renewalExcess T t ω) ^ 2`.
2. **Stopped second-moment identity**: `ProbabilityTheory.integral_sum_sq_firstPassageIdx` proves
   `∫ ω, (∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2) ∂P =`
   `F.renewalMeasure.real (Set.Iic t) * F.renewalSecondMoment`
   and establishes `P`-integrability of both the stopped sum of squares and
   `(renewalExcess T t) ^ 2`.
3. **Subadditivity and Lorden's inequality**: `MeasureTheory.Measure.renewalMeasure_real_Iic_add_le`
   proves subadditivity of `t ↦ F.renewalMeasure.real (Set.Iic t)`, yielding subadditivity of
   `t ↦ ∫ ω, (renewalExcess T t ω : ℝ) ∂P` and Lorden's uniform bound
   `ProbabilityTheory.integral_renewalExcess_le`:
   `∫ ω, (renewalExcess T t ω : ℝ) ∂P ≤ F.renewalSecondMoment / F.renewalMean`.
4. **Integrated-tail integral and convolution series bound**:
   `MeasureTheory.Measure.excessTailIntegral`
   defines `u ↦ ∫ x in Set.Ioi u, ((x : ℝ) - (u : ℝ)) ∂F`, proves
   `∫ u in Set.Ioi (0 : ℝ), F.excessTailIntegral (Real.toNNReal u) = F.renewalSecondMoment / 2`,
   identifies the renewal-convolution series
   `∑' k : ℕ, ∫ s in Set.Iic t, (F.excessTailIntegral (t - s) / F.renewalMean) ∂(F^{∗k})`
   with `(∫ ω, (renewalExcess T t ω : ℝ) ∂P) / F.renewalMean`, and bounds it uniformly by
   `F.renewalSecondMoment / F.renewalMean ^ 2`.

## Main declarations

- `ProbabilityTheory.firstPassageIdx`, `ProbabilityTheory.measurable_firstPassageIdx`,
  `ProbabilityTheory.intervalIntegrable_renewalExcess`,
  `ProbabilityTheory.intervalIntegral_renewalExcess_eq`.
- `ProbabilityTheory.lintegral_sum_sq_firstPassageIdx`,
  `ProbabilityTheory.integrable_sum_sq_firstPassageIdx`,
  `ProbabilityTheory.integral_sum_sq_firstPassageIdx`,
  `ProbabilityTheory.integrable_sq_renewalExcess`.
- `MeasureTheory.Measure.renewalMeasure_Iic_add_le`,
  `MeasureTheory.Measure.renewalMeasure_real_Iic_add_le`.
- `ProbabilityTheory.integral_renewalExcess_add_le`,
  `ProbabilityTheory.integral_renewalExcess_le`.
- `MeasureTheory.Measure.excessTailIntegral`,
  `MeasureTheory.Measure.setIntegral_Ioi_excessTailIntegral`,
  `MeasureTheory.Measure.tsum_setIntegral_excessTailIntegral_div_renewalMean_le`,
  `ProbabilityTheory.setIntegral_Iic_excessTailIntegral_renewalMeasure_eq`,
  `ProbabilityTheory.tsum_setIntegral_excessTailIntegral_div_eq`,
  `ProbabilityTheory.tsum_setIntegral_excessTailIntegral_div_le`.

## References

* Sichen Wang, Zhipeng Lu, *On Completion Times under Memoryless Catastrophe*, arXiv:2609.16566
  (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. First-passage index and pathwise interval integral of renewal excess -/

section FirstPassageAndPathIntegral

/-- The first-passage index `renewalCountNat T t ω + 1`: on a nonexplosive path this is the index
of the first arrival strictly after `t`, so
`arrival T (firstPassageIdx T t ω) ω = t + renewalExcess T t ω`. -/
noncomputable def firstPassageIdx {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℕ :=
  TauCeti.Probability.renewalCountNat T t ω + 1

/-- Definitional equation for `ProbabilityTheory.firstPassageIdx`. -/
theorem firstPassageIdx_def {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    firstPassageIdx T t ω = TauCeti.Probability.renewalCountNat T t ω + 1 := (rfl)

/-- The first-passage index is always strictly positive. -/
@[simp]
theorem firstPassageIdx_pos {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    0 < firstPassageIdx T t ω :=
  Nat.succ_pos _

/-- On a nonexplosive path, `k < firstPassageIdx T t ω` holds if and only if the `k`-th arrival has
occurred by time `t`. -/
theorem lt_firstPassageIdx_iff {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop)
    {t : ℝ≥0} {k : ℕ} :
    k < firstPassageIdx T t ω ↔ TauCeti.Probability.arrival T k ω ≤ t := by
  rw [firstPassageIdx_def, Nat.lt_succ_iff, TauCeti.Probability.le_renewalCountNat_iff hω]

/-- On a nonexplosive path, `firstPassageIdx T t ω = n + 1` holds if and only if
`arrival T n ω ≤ t < arrival T (n + 1) ω`. -/
theorem firstPassageIdx_eq_succ_iff {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop)
    {t : ℝ≥0} {n : ℕ} :
    firstPassageIdx T t ω = n + 1 ↔
      TauCeti.Probability.arrival T n ω ≤ t ∧ t < TauCeti.Probability.arrival T (n + 1) ω := by
  rw [firstPassageIdx_def, Nat.succ_inj, TauCeti.Probability.renewalCountNat_eq_iff hω]

/-- On a nonexplosive path, the arrival at `firstPassageIdx T t ω` equals
`t + renewalExcess T t ω`. -/
theorem arrival_firstPassageIdx {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) (t : ℝ≥0) :
    TauCeti.Probability.arrival T (firstPassageIdx T t ω) ω =
      t + TauCeti.Probability.renewalExcess T t ω :=
  (TauCeti.Probability.add_renewalExcess hω t).symm

/-- On a nonexplosive path, the excess at time `t` never exceeds the interarrival increment
covering `t`. -/
theorem renewalExcess_le_increment {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) (t : ℝ≥0) :
    TauCeti.Probability.renewalExcess T t ω ≤ T (TauCeti.Probability.renewalCountNat T t ω) ω := by
  have hle := TauCeti.Probability.arrival_renewalCountNat_le hω t
  have hadd := TauCeti.Probability.add_renewalExcess hω t
  rw [TauCeti.Probability.arrival_succ] at hadd
  refine le_of_add_le_add_left (a := t) ?_
  rw [hadd]
  gcongr

/-- Measurability of `ProbabilityTheory.firstPassageIdx` when each increment is measurable. -/
@[fun_prop]
theorem measurable_firstPassageIdx {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (t : ℝ≥0) : Measurable (firstPassageIdx T t) := by
  simpa only [funext (firstPassageIdx_def T t)] using
    (TauCeti.Probability.measurable_renewalCountNat hT t).add_const 1

/-- Almost-everywhere measurability of `ProbabilityTheory.firstPassageIdx`. -/
@[fun_prop]
theorem aemeasurable_firstPassageIdx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, AEMeasurable (T n) P) (t : ℝ≥0) :
    AEMeasurable (firstPassageIdx T t) P := by
  simpa only [funext (firstPassageIdx_def T t)] using
    (TauCeti.Probability.aemeasurable_renewalCountNat hT t).add_const 1

private lemma intervalIntegral_const_sub_id (a b c : ℝ) :
    ∫ x in a..b, (c - x) = (1 / 2 : ℝ) * (c - a) ^ 2 - (1 / 2 : ℝ) * (c - b) ^ 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ ↦ -(1 / 2 : ℝ) * (c - y) ^ 2) (c - x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ c - y) (-1) x := by
      have h0 : HasDerivAt (fun y : ℝ ↦ (fun _ : ℝ ↦ c) y - id y) (0 - 1) x :=
        (hasDerivAt_const x c).sub (hasDerivAt_id x)
      simpa only [id_eq, zero_sub] using h0
    have h2 : HasDerivAt (fun y : ℝ ↦ (c - y) ^ 2) (2 * (c - x) ^ 1 * (-1)) x :=
      h1.pow 2
    convert h2.const_mul (-(1 / 2 : ℝ)) using 1
    ring
  have hcont : ContinuousOn (fun x : ℝ ↦ c - x) (Set.uIcc a b) :=
    (continuous_const.sub continuous_id).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

private lemma renewalExcess_eq_sub_of_mem_interval {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) {k : ℕ} {x : ℝ}
    (hx1 : (TauCeti.Probability.arrival T k ω : ℝ) ≤ x)
    (hx2 : x < (TauCeti.Probability.arrival T (k + 1) ω : ℝ)) :
    (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ) =
      (TauCeti.Probability.arrival T (k + 1) ω : ℝ) - x := by
  have hx0 : 0 ≤ x := (TauCeti.Probability.arrival T k ω).coe_nonneg.trans hx1
  have hx1' : TauCeti.Probability.arrival T k ω ≤ Real.toNNReal x :=
    (Real.le_toNNReal_iff_coe_le hx0).2 hx1
  have hx2' : Real.toNNReal x < TauCeti.Probability.arrival T (k + 1) ω :=
    (Real.toNNReal_lt_iff_lt_coe hx0).2 hx2
  have hN : TauCeti.Probability.renewalCountNat T (Real.toNNReal x) ω = k :=
    (TauCeti.Probability.renewalCountNat_eq_iff hω).2 ⟨hx1', hx2'⟩
  rw [TauCeti.Probability.renewalExcess_def, hN, NNReal.coe_sub hx2'.le, Real.coe_toNNReal x hx0]

private lemma intervalIntegrable_and_integral_renewalExcess_step {Ω : Type*}
    {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) (k : ℕ) :
    IntervalIntegrable
        (fun x : ℝ ↦ (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ))
        volume (TauCeti.Probability.arrival T k ω : ℝ)
        (TauCeti.Probability.arrival T (k + 1) ω : ℝ) ∧
      ∫ x in (TauCeti.Probability.arrival T k ω : ℝ)..
          (TauCeti.Probability.arrival T (k + 1) ω : ℝ),
        (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ) =
        (1 / 2 : ℝ) * (T k ω : ℝ) ^ 2 := by
  let a : ℝ := TauCeti.Probability.arrival T k ω
  let b : ℝ := TauCeti.Probability.arrival T (k + 1) ω
  have hab : a ≤ b := NNReal.coe_le_coe.2 (TauCeti.Probability.monotone_arrival T ω (Nat.le_succ k))
  rcases eq_or_lt_of_le hab with heq | hlt
  · have heq' : TauCeti.Probability.arrival T k ω = TauCeti.Probability.arrival T (k + 1) ω :=
      NNReal.coe_injective heq
    have hT0 : T k ω = 0 := by
      have heq'' := heq'
      rw [TauCeti.Probability.arrival_succ] at heq''
      exact add_left_cancel (a := TauCeti.Probability.arrival T k ω)
        (by simpa [add_zero] using heq''.symm)
    refine ⟨?_, ?_⟩
    · exact heq' ▸ IntervalIntegrable.refl
    · rw [← heq', intervalIntegral.integral_same, hT0]; simp
  · have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b →
        (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ) = b - x := by
      have hne : ∀ᵐ x : ℝ ∂volume, x ≠ b := by simp [ae_iff]
      filter_upwards [hne] with x hxb hx
      rw [Set.uIoc_of_le hab] at hx
      exact renewalExcess_eq_sub_of_mem_interval hω hx.1.le (lt_of_le_of_ne hx.2 hxb)
    have hint_lin : IntervalIntegrable (fun x : ℝ ↦ b - x) volume a b :=
      (continuous_const.sub continuous_id).intervalIntegrable a b
    refine ⟨hint_lin.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
      (hae.mono fun _ hx hmem ↦ (hx hmem).symm)), ?_⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral_const_sub_id]
    have hdiff : b - a = (T k ω : ℝ) := by
      dsimp only [a, b]
      rw [TauCeti.Probability.arrival_succ, NNReal.coe_add]
      ring
    rw [hdiff, sub_self]
    ring

private lemma intervalIntegrable_and_integral_renewalExcess_tail {Ω : Type*}
    {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) (t : ℝ≥0) :
    let N := TauCeti.Probability.renewalCountNat T t ω
    IntervalIntegrable
        (fun x : ℝ ↦ (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ))
        volume (TauCeti.Probability.arrival T N ω : ℝ) (t : ℝ) ∧
      ∫ x in (TauCeti.Probability.arrival T N ω : ℝ)..(t : ℝ),
        (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ) =
        (1 / 2 : ℝ) * (T N ω : ℝ) ^ 2 -
          (1 / 2 : ℝ) * (TauCeti.Probability.renewalExcess T t ω : ℝ) ^ 2 := by
  intro N
  let a : ℝ := TauCeti.Probability.arrival T N ω
  let c : ℝ := TauCeti.Probability.arrival T (N + 1) ω
  have hat : a ≤ (t : ℝ) :=
    NNReal.coe_le_coe.2 (TauCeti.Probability.arrival_renewalCountNat_le hω t)
  have htc : (t : ℝ) < c :=
    NNReal.coe_lt_coe.2 (TauCeti.Probability.lt_arrival_renewalCountNat_succ hω t)
  have hcongr : ∀ x ∈ Set.uIoc a (t : ℝ),
      (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ) = c - x := by
    intro x hx
    rw [Set.uIoc_of_le hat] at hx
    exact renewalExcess_eq_sub_of_mem_interval hω hx.1.le (hx.2.trans_lt htc)
  have hint_lin : IntervalIntegrable (fun x : ℝ ↦ c - x) volume a (t : ℝ) :=
    (continuous_const.sub continuous_id).intervalIntegrable a (t : ℝ)
  refine ⟨hint_lin.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
    (ae_of_all _ fun x hx ↦ (hcongr x hx).symm)), ?_⟩
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr), intervalIntegral_const_sub_id]
  have hca : c - a = (T N ω : ℝ) := by
    dsimp only [a, c]
    rw [TauCeti.Probability.arrival_succ, NNReal.coe_add]
    ring
  have hct : c - (t : ℝ) = (TauCeti.Probability.renewalExcess T t ω : ℝ) := by
    dsimp only [c, N]
    rw [← TauCeti.Probability.add_renewalExcess hω t, NNReal.coe_add]
    ring
  rw [hca, hct]

/-- On any nonexplosive path, `x ↦ (renewalExcess T (Real.toNNReal x) ω : ℝ)` is interval
integrable on `[0, t]`. -/
theorem intervalIntegrable_renewalExcess {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) (t : ℝ≥0) :
    IntervalIntegrable
      (fun x : ℝ ↦ (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ))
      volume 0 (t : ℝ) := by
  let N := TauCeti.Probability.renewalCountNat T t ω
  let a : ℕ → ℝ := fun k ↦
    if k ≤ N then (TauCeti.Probability.arrival T k ω : ℝ) else (t : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haN1 : a (N + 1) = (t : ℝ) := by simp [a]
  have hadj : ∀ m ≤ N + 1, IntervalIntegrable
      (fun x : ℝ ↦ (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ))
      volume (a 0) (a m) := by
    intro m hm
    induction m with
    | zero => exact IntervalIntegrable.refl
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      have hstep : IntervalIntegrable
          (fun x : ℝ ↦ (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ))
          volume (a m) (a (m + 1)) := by
        have hmN : m ≤ N := Nat.lt_succ_iff.1 hm
        rcases lt_or_eq_of_le hmN with hlt | rfl
        · have hm1N : m + 1 ≤ N := hlt
          simpa [a, hmN, hm1N] using
            (intervalIntegrable_and_integral_renewalExcess_step hω m).1
        · have hnot : ¬ (N + 1 ≤ N) := Nat.not_succ_le_self N
          simpa [a, hmN, hnot] using
            (intervalIntegrable_and_integral_renewalExcess_tail hω t).1
      exact hprev.trans hstep
  simpa [ha0, haN1] using hadj (N + 1) le_rfl

/-- **Pathwise integral identity for renewal excess.** On any nonexplosive path, integrating the
excess `renewalExcess T x ω` over `x ∈ [0, t]` gives half the sum of squares of the increments up
to `firstPassageIdx T t ω` minus half the square of the excess at `t`. -/
theorem intervalIntegral_renewalExcess_eq {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) (t : ℝ≥0) :
    ∫ x in (0 : ℝ)..(t : ℝ),
        (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2 -
        (1 / 2 : ℝ) * (TauCeti.Probability.renewalExcess T t ω : ℝ) ^ 2 := by
  let N := TauCeti.Probability.renewalCountNat T t ω
  let a : ℕ → ℝ := fun k ↦
    if k ≤ N then (TauCeti.Probability.arrival T k ω : ℝ) else (t : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haN1 : a (N + 1) = (t : ℝ) := by simp [a]
  have hadj : ∀ k < N + 1, IntervalIntegrable
      (fun x : ℝ ↦ (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ))
      volume (a k) (a (k + 1)) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.1 hk
    rcases lt_or_eq_of_le hkN with hlt | rfl
    · have hk1N : k + 1 ≤ N := hlt
      simpa [a, hkN, hk1N] using (intervalIntegrable_and_integral_renewalExcess_step hω k).1
    · have hnot : ¬ (N + 1 ≤ N) := Nat.not_succ_le_self N
      simpa [a, hkN, hnot] using (intervalIntegrable_and_integral_renewalExcess_tail hω t).1
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hadj
  rw [ha0, haN1] at hsum
  rw [← hsum, Finset.sum_range_succ]
  have hhead : (∑ k ∈ Finset.range N, ∫ x in a k..a (k + 1),
      (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ)) =
      ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * (T k ω : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < N := Finset.mem_range.1 hk
    have hkN : k ≤ N := hklt.le
    have hk1N : k + 1 ≤ N := hklt
    simpa [a, hkN, hk1N] using (intervalIntegrable_and_integral_renewalExcess_step hω k).2
  have htail : ∫ x in a N..a (N + 1),
      (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ) =
      (1 / 2 : ℝ) * (T N ω : ℝ) ^ 2 -
        (1 / 2 : ℝ) * (TauCeti.Probability.renewalExcess T t ω : ℝ) ^ 2 := by
    have hnot : ¬ (N + 1 ≤ N) := Nat.not_succ_le_self N
    simpa [a, le_rfl, hnot] using (intervalIntegrable_and_integral_renewalExcess_tail hω t).2
  rw [hhead, htail, firstPassageIdx_def, Finset.sum_range_succ, mul_add, ← Finset.mul_sum]
  ring

end FirstPassageAndPathIntegral

/-! ### 2. Stopped second-moment identity and integrability -/

section StoppedSecondMoment

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}

/-- Measurability of the stopped sum of squared increments up to `firstPassageIdx T t`. -/
@[fun_prop]
theorem measurable_sum_sq_firstPassageIdx (hT : ∀ n, Measurable (T n)) (t : ℝ≥0) :
    Measurable fun ω ↦ ∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2 := by
  have hfam : Measurable fun (ω : Ω) (n : ℕ) ↦ ∑ k ∈ Finset.range n, (T k ω : ℝ) ^ 2 :=
    measurable_pi_iff.2 fun n ↦
      Finset.measurable_sum _ fun k _ ↦ ((hT k).coe_nnreal_real).pow_const 2
  exact hfam.eval_index (measurable_firstPassageIdx hT t)

/-- **Extended stopped second-moment identity.** For i.i.d. increments not almost surely zero,
the extended expectation of `∑ k < firstPassageIdx T t, (T k) ^ 2` equals
`F.renewalMeasure (Set.Iic t) * ∫⁻ u, (u : ℝ≥0∞) ^ 2 ∂F`, with no finiteness assumption on the
second moment. -/
theorem lintegral_sum_sq_firstPassageIdx (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2) ∂P =
      (P.map (T 0)).renewalMeasure (Set.Iic t) * ∫⁻ u, (u : ℝ≥0∞) ^ 2 ∂(P.map (T 0)) := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  let g : ℕ → Ω → ℝ≥0∞ := fun k ↦
    {ω | TauCeti.Probability.arrival T k ω ≤ t}.indicator fun ω ↦ (T k ω : ℝ≥0∞) ^ 2
  have hg_meas (k : ℕ) : Measurable (g k) :=
    (((hT k).coe_nnreal_ennreal).pow_const 2).indicator
      (measurableSet_le (TauCeti.Probability.measurable_arrival hT k) measurable_const)
  have hae : ∀ᵐ ω ∂P,
      ENNReal.ofReal (∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2) =
        ∑' k : ℕ, g k ω := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop hindep hid hzero] with ω hω
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sq_nonneg _)]
    symm
    rw [tsum_eq_sum (s := Finset.range (firstPassageIdx T t ω))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [g]
      rw [Set.indicator_of_mem (show ω ∈ {ω | TauCeti.Probability.arrival T k ω ≤ t} from
          (lt_firstPassageIdx_iff hω).1 (Finset.mem_range.1 hk)),
        ENNReal.ofReal_pow (T k ω).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    · refine fun k hk ↦ Set.indicator_of_notMem (fun hle ↦ hk ?_) _
      exact Finset.mem_range.2 ((lt_firstPassageIdx_iff hω).2 hle)
  have hterm (k : ℕ) :
      ∫⁻ ω, g k ω ∂P = (F.convolutionPower k) (Set.Iic t) * ∫⁻ u, (u : ℝ≥0∞) ^ 2 ∂F := by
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
    let φ₂ : ℝ≥0 → ℝ≥0∞ := fun u ↦ (u : ℝ≥0∞) ^ 2
    have hφ₁ : Measurable φ₁ := measurable_const.indicator measurableSet_Iic
    have hφ₂ : Measurable φ₂ := measurable_coe_nnreal_ennreal.pow_const 2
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
      _ = (F.convolutionPower k) (Set.Iic t) * ∫⁻ u, (u : ℝ≥0∞) ^ 2 ∂F := by
          rw [lintegral_indicator_one measurableSet_Iic]
  rw [lintegral_congr_ae hae, lintegral_tsum fun k ↦ (hg_meas k).aemeasurable]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← F.renewalMeasure_apply]

private lemma ofReal_renewalSecondMoment {F : Measure ℝ≥0}
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F) :
    ENNReal.ofReal F.renewalSecondMoment = ∫⁻ u, (u : ℝ≥0∞) ^ 2 ∂F := by
  rw [F.renewalSecondMoment_apply,
    ofReal_integral_eq_lintegral_ofReal hm2 (Eventually.of_forall fun u ↦ sq_nonneg (u : ℝ))]
  exact lintegral_congr fun u ↦ by rw [ENNReal.ofReal_pow u.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Under a finite second moment of `P.map (T 0)`, the stopped sum of squared increments up to
`firstPassageIdx T t` is `P`-integrable. -/
theorem integrable_sum_sq_firstPassageIdx (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) (P.map (T 0))) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2) P := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  have hF0 : F {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  rw [← lintegral_ofReal_ne_top_iff_integrable
    (measurable_sum_sq_firstPassageIdx hT t).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
  rw [lintegral_sum_sq_firstPassageIdx hT hindep hid hzero t, ← ofReal_renewalSecondMoment hm2]
  exact (ENNReal.mul_lt_top (F.renewalMeasure_Iic_lt_top hF0 t) ENNReal.ofReal_lt_top).ne

/-- **Wald's second-moment identity at the first-passage index.** Under a finite second moment of
`F = P.map (T 0)`,
`∫ ω, (∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2) ∂P` equals
`F.renewalMeasure.real (Set.Iic t) * F.renewalSecondMoment`. -/
theorem integral_sum_sq_firstPassageIdx (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) (P.map (T 0))) (t : ℝ≥0) :
    ∫ ω, (∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2) ∂P =
      (P.map (T 0)).renewalMeasure.real (Set.Iic t) * (P.map (T 0)).renewalSecondMoment := by
  let F : Measure ℝ≥0 := P.map (T 0)
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      (measurable_sum_sq_firstPassageIdx hT t).aestronglyMeasurable,
    lintegral_sum_sq_firstPassageIdx hT hindep hid hzero t, ← ofReal_renewalSecondMoment hm2,
    ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_ofReal F.renewalSecondMoment_nonneg]

/-- Under a finite second moment of `P.map (T 0)`, the squared excess `(renewalExcess T t) ^ 2`
is `P`-integrable at every time `t : ℝ≥0`. -/
theorem integrable_sq_renewalExcess (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) (P.map (T 0))) (t : ℝ≥0) :
    Integrable (fun ω ↦ (TauCeti.Probability.renewalExcess T t ω : ℝ) ^ 2) P := by
  have hmeas : Measurable fun ω ↦ (TauCeti.Probability.renewalExcess T t ω : ℝ) ^ 2 :=
    ((TauCeti.Probability.measurable_renewalExcess hT t).coe_nnreal_real).pow_const 2
  refine (integrable_sum_sq_firstPassageIdx hT hindep hid hzero hm2 t).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop hindep hid hzero] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : (TauCeti.Probability.renewalExcess T t ω : ℝ) ^ 2 ≤
      (T (TauCeti.Probability.renewalCountNat T t ω) ω : ℝ) ^ 2 := by
    have h1 := NNReal.coe_le_coe.2 (renewalExcess_le_increment hω t)
    exact sq_le_sq' (by linarith [(TauCeti.Probability.renewalExcess T t ω).coe_nonneg]) h1
  refine hle.trans (Finset.single_le_sum (fun k _ ↦ sq_nonneg (T k ω : ℝ)) ?_)
  rw [Finset.mem_range, firstPassageIdx_def]
  exact Nat.lt_succ_self _

end StoppedSecondMoment

end ProbabilityTheory

namespace MeasureTheory.Measure

/-! ### 3. Subadditivity of the renewal measure -/

section Subadditivity

/-- Subadditivity of the extended renewal measure on initial intervals `[0, t]`. -/
theorem renewalMeasure_Iic_add_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (s t : ℝ≥0) :
    F.renewalMeasure (Set.Iic (s + t)) ≤
      F.renewalMeasure (Set.Iic s) + F.renewalMeasure (Set.Iic t) := by
  have hsub : Set.Iic (s + t) ⊆ Set.Iic s ∪ Set.Icc s (s + t) := fun x hx ↦
    (le_total x s).imp id fun hxs ↦ ⟨hxs, hx⟩
  calc F.renewalMeasure (Set.Iic (s + t))
      ≤ F.renewalMeasure (Set.Iic s ∪ Set.Icc s (s + t)) := measure_mono hsub
    _ ≤ F.renewalMeasure (Set.Iic s) + F.renewalMeasure (Set.Icc s (s + t)) :=
        measure_union_le _ _
    _ ≤ F.renewalMeasure (Set.Iic s) + F.renewalMeasure (Set.Iic t) :=
        add_le_add le_rfl (F.renewalMeasure_Icc_add_le s t)

/-- Subadditivity of the real-valued renewal measure on initial intervals `[0, t]` when
`F {0} < 1`. -/
theorem renewalMeasure_real_Iic_add_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : F {0} < 1) (s t : ℝ≥0) :
    F.renewalMeasure.real (Set.Iic (s + t)) ≤
      F.renewalMeasure.real (Set.Iic s) + F.renewalMeasure.real (Set.Iic t) := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_add (F.renewalMeasure_Iic_lt_top hF s).ne
    (F.renewalMeasure_Iic_lt_top hF t).ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨(F.renewalMeasure_Iic_lt_top hF s).ne, (F.renewalMeasure_Iic_lt_top hF t).ne⟩)
    (F.renewalMeasure_Iic_add_le s t)

end Subadditivity

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 4. Subadditivity of expected excess and Lorden's inequality -/

section LordenInequality

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}

/-- Subadditivity of the expected renewal excess `t ↦ ∫ ω, (renewalExcess T t ω : ℝ) ∂P`. -/
theorem integral_renewalExcess_add_le (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (P.map (T 0))) (s t : ℝ≥0) :
    ∫ ω, (TauCeti.Probability.renewalExcess T (s + t) ω : ℝ) ∂P ≤
      (∫ ω, (TauCeti.Probability.renewalExcess T s ω : ℝ) ∂P) +
        ∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  have hF0 : F {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  have hint (u : ℝ≥0) : Integrable (fun ω ↦ (TauCeti.Probability.renewalExcess T u ω : ℝ)) P :=
    integrable_renewalExcess hT hindep hid hzero hm1 u
  have hwald (u : ℝ≥0) :
      (u : ℝ) + ∫ ω, (TauCeti.Probability.renewalExcess T u ω : ℝ) ∂P =
        F.renewalMeasure.real (Set.Iic u) * F.renewalMean := by
    have h := integral_add_renewalExcess hT hindep hid hzero hm1 u
    rwa [integral_add (integrable_const (u : ℝ)) (hint u), integral_const, probReal_univ,
      one_smul] at h
  have hmul : F.renewalMeasure.real (Set.Iic (s + t)) * F.renewalMean ≤
      (F.renewalMeasure.real (Set.Iic s) + F.renewalMeasure.real (Set.Iic t)) * F.renewalMean :=
    mul_le_mul_of_nonneg_right (F.renewalMeasure_real_Iic_add_le hF0 s t) F.renewalMean_nonneg
  have hsum : ((s + t : ℝ≥0) : ℝ) +
        ∫ ω, (TauCeti.Probability.renewalExcess T (s + t) ω : ℝ) ∂P ≤
      ((s : ℝ) + ∫ ω, (TauCeti.Probability.renewalExcess T s ω : ℝ) ∂P) +
        ((t : ℝ) + ∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P) := by
    rw [hwald (s + t), hwald s, hwald t, ← add_mul]
    exact hmul
  rw [NNReal.coe_add] at hsum
  linarith

private lemma measurable_uncurry_renewalCount (hT : ∀ n, Measurable (T n)) :
    Measurable fun p : ℝ≥0 × Ω ↦ TauCeti.Probability.renewalCount T p.1 p.2 := by
  have hdef : (fun p : ℝ≥0 × Ω ↦ TauCeti.Probability.renewalCount T p.1 p.2) =
      fun p ↦ ∑' n : ℕ, if TauCeti.Probability.arrival T (n + 1) p.2 ≤ p.1 then 1 else 0 := by
    funext p; exact TauCeti.Probability.renewalCount_def T p.1 p.2
  rw [hdef]
  refine Measurable.tsum fun n ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le ((TauCeti.Probability.measurable_arrival hT (n + 1)).comp measurable_snd)
    measurable_fst

private lemma measurable_uncurry_renewalCountNat (hT : ∀ n, Measurable (T n)) :
    Measurable fun p : ℝ≥0 × Ω ↦ TauCeti.Probability.renewalCountNat T p.1 p.2 := by
  classical
  have hdef : (fun p : ℝ≥0 × Ω ↦ TauCeti.Probability.renewalCountNat T p.1 p.2) =
      fun p ↦ if Tendsto (fun n ↦ TauCeti.Probability.arrival T n p.2) atTop atTop then
        ⌊(TauCeti.Probability.renewalCount T p.1 p.2).toReal⌋₊ else 0 := by
    funext p; exact TauCeti.Probability.renewalCountNat_def T p.1 p.2
  rw [hdef]
  exact Measurable.ite
    ((measurableSet_tendsto atTop (TauCeti.Probability.measurable_arrival hT)).preimage
      measurable_snd)
    ((measurable_uncurry_renewalCount hT).ennreal_toReal.nat_floor) measurable_const

private lemma measurable_uncurry_renewalExcess (hT : ∀ n, Measurable (T n)) :
    Measurable fun p : ℝ × Ω ↦
      (TauCeti.Probability.renewalExcess T (Real.toNNReal p.1) p.2 : ℝ) := by
  have harr : Measurable fun (p : ℝ≥0 × Ω) (n : ℕ) ↦ TauCeti.Probability.arrival T n p.2 :=
    measurable_pi_iff.2 fun n ↦ (TauCeti.Probability.measurable_arrival hT n).comp measurable_snd
  have hex : Measurable fun p : ℝ≥0 × Ω ↦ TauCeti.Probability.renewalExcess T p.1 p.2 := by
    have hdef : (fun p : ℝ≥0 × Ω ↦ TauCeti.Probability.renewalExcess T p.1 p.2) =
        fun p ↦ TauCeti.Probability.arrival T
          (TauCeti.Probability.renewalCountNat T p.1 p.2 + 1) p.2 - p.1 := by
      funext p; exact TauCeti.Probability.renewalExcess_def T p.1 p.2
    rw [hdef]
    exact (harr.eval_index ((measurable_uncurry_renewalCountNat hT).add_const 1)).sub measurable_fst
  exact (hex.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
    measurable_snd)).coe_nnreal_real

private lemma sq_integral_le_integral_sq [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) :
    (∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P := by
  let m : ℝ := ∫ ω, X ω ∂P
  have hvar_nonneg : 0 ≤ ∫ ω, (X ω - m) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hsplit : (fun ω ↦ (X ω - m) ^ 2) =
      (fun ω ↦ X ω ^ 2 - 2 * m * X ω + m ^ 2) := by
    ext ω; ring
  have hint_sub : Integrable (fun ω ↦ X ω ^ 2 - 2 * m * X ω) P :=
    hX2.sub (hX.const_mul (2 * m))
  rw [hsplit, integral_add hint_sub (integrable_const _),
    integral_sub hX2 (hX.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hvar_nonneg
  dsimp only [m] at hvar_nonneg
  linarith

private lemma intervalIntegrable_expected_renewalExcess (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (P.map (T 0)))
    (t : ℝ≥0) :
    IntervalIntegrable
      (fun x : ℝ ↦ ∫ ω, (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ) ∂P)
      volume 0 (t : ℝ) := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  have hint (u : ℝ≥0) : Integrable (fun ω ↦ (TauCeti.Probability.renewalExcess T u ω : ℝ)) P :=
    integrable_renewalExcess hT hindep hid hzero hm1 u
  have hrew : (fun x : ℝ ↦
        ∫ ω, (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω : ℝ) ∂P) =
      fun x : ℝ ↦ F.renewalMeasure.real (Set.Iic (Real.toNNReal x)) * F.renewalMean -
        ((Real.toNNReal x : ℝ≥0) : ℝ) := by
    ext x
    have h := integral_add_renewalExcess hT hindep hid hzero hm1 (Real.toNNReal x)
    rw [integral_add (integrable_const _) (hint _), integral_const, probReal_univ,
      one_smul] at h
    linarith
  rw [hrew]
  have hF0 : F {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  have hmono1 : Monotone fun x : ℝ ↦ F.renewalMeasure.real (Set.Iic (Real.toNNReal x)) *
      F.renewalMean := by
    intro a b hab
    refine mul_le_mul_of_nonneg_right ?_ F.renewalMean_nonneg
    exact measureReal_mono (Set.Iic_subset_Iic.2 (Real.toNNReal_le_toNNReal hab))
      (F.renewalMeasure_Iic_lt_top hF0 _).ne
  have hmono2 : Monotone fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ) :=
    fun a b hab ↦ NNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hab)
  exact (hmono1.monotoneOn _).intervalIntegrable.sub (hmono2.monotoneOn _).intervalIntegrable

/-- **Lorden's renewal excess inequality.** For i.i.d. non-negative increments `T` with common law
`F = P.map (T 0)` satisfying `P {ω | T 0 ω = 0} < 1` and finite second moment
`Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F`, the expected excess at every time `t : ℝ≥0` satisfies
`∫ ω, (renewalExcess T t ω : ℝ) ∂P ≤ F.renewalSecondMoment / F.renewalMean`. -/
theorem integral_renewalExcess_le (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) (P.map (T 0))) (t : ℝ≥0) :
    ∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P ≤
      (P.map (T 0)).renewalSecondMoment / (P.map (T 0)).renewalMean := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  have hF0 : F {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  have hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F :=
    ((memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr
      hm2).integrable one_le_two
  have hmean_pos : 0 < F.renewalMean := renewalMean_map_pos (hT 0) hzero hm1
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω, (TauCeti.Probability.renewalExcess T s ω : ℝ) ∂P
  let C : ℝ := F.renewalSecondMoment / F.renewalMean
  have hg_int : IntervalIntegrable (fun x : ℝ ↦ g (Real.toNNReal x)) volume 0 (t : ℝ) :=
    intervalIntegrable_expected_renewalExcess hT hindep hid hzero hm1 t
  have hg_sub_int : IntervalIntegrable (fun x : ℝ ↦ g (Real.toNNReal ((t : ℝ) - x)))
      volume 0 (t : ℝ) := by
    simpa only [sub_self, sub_zero] using (hg_int.comp_sub_left (t : ℝ)).symm
  have hsub_on : ∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ),
      g t ≤ g (Real.toNNReal x) + g (Real.toNNReal ((t : ℝ) - x)) := by
    intro x hx
    have hx_le : Real.toNNReal x ≤ t := (Real.toNNReal_le_iff_le_coe).2 hx.2
    have hsplit : Real.toNNReal x + Real.toNNReal ((t : ℝ) - x) = t := by
      have hsub_eq : Real.toNNReal ((t : ℝ) - x) = t - Real.toNNReal x := by
        rw [← NNReal.coe_inj, Real.coe_toNNReal _ (sub_nonneg.2 hx.2), NNReal.coe_sub hx_le,
          Real.coe_toNNReal _ hx.1]
      rw [hsub_eq, add_tsub_cancel_of_le hx_le]
    conv_lhs => rw [← hsplit]
    exact integral_renewalExcess_add_le hT hindep hid hzero hm1 _ _
  have h_time_mul : (t : ℝ) * g t ≤ 2 * ∫ x in (0 : ℝ)..(t : ℝ), g (Real.toNNReal x) := by
    have hmono := intervalIntegral.integral_mono_on t.coe_nonneg intervalIntegrable_const
      (hg_int.add hg_sub_int) hsub_on
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_add hg_int hg_sub_int,
      intervalIntegral.integral_comp_sub_left (f := fun y : ℝ ↦ g (Real.toNNReal y)),
      sub_self, sub_zero] at hmono
    linarith
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))
  let f : ℝ × Ω → ℝ := fun p ↦ (TauCeti.Probability.renewalExcess T (Real.toNNReal p.1) p.2 : ℝ)
  have hf_meas : Measurable f := measurable_uncurry_renewalExcess hT
  have hsum_int := integrable_sum_sq_firstPassageIdx hT hindep hid hzero hm2 t
  have hex_sq_int := integrable_sq_renewalExcess hT hindep hid hzero hm2 t
  have hlin_path : ∀ᵐ ω ∂P,
      (∫⁻ x, ENNReal.ofReal (f (x, ω)) ∂μ₀) =
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2 -
          (1 / 2 : ℝ) * (TauCeti.Probability.renewalExcess T t ω : ℝ) ^ 2) := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop hindep hid hzero] with ω hω
    have hint_ω := intervalIntegrable_renewalExcess hω t
    have hIoc : IntegrableOn (fun x : ℝ ↦ f (x, ω)) (Set.Ioc (0 : ℝ) (t : ℝ)) volume :=
      hint_ω.1
    rw [← ofReal_integral_eq_lintegral_ofReal hIoc
        (ae_of_all _ fun x ↦ (TauCeti.Probability.renewalExcess T (Real.toNNReal x) ω).coe_nonneg),
      ← intervalIntegral.integral_of_le t.coe_nonneg]
    exact congrArg ENNReal.ofReal (intervalIntegral_renewalExcess_eq hω t)
  have hf_int_prod : Integrable f (μ₀.prod P) := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦
        (TauCeti.Probability.renewalExcess T (Real.toNNReal p.1) p.2).coe_nonneg)]
    rw [lintegral_prod_symm _ hf_meas.ennreal_ofReal.aemeasurable]
    rw [lintegral_congr_ae hlin_path]
    refine ne_of_lt (lt_of_le_of_lt (b := ∫⁻ ω, ENNReal.ofReal
        ((1 / 2 : ℝ) * ∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2) ∂P) ?_ ?_)
    · refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
      linarith [sq_nonneg (TauCeti.Probability.renewalExcess T t ω : ℝ)]
    · have hhalf : Integrable (fun ω ↦
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2) P :=
        hsum_int.const_mul (1 / 2 : ℝ)
      rw [← ofReal_integral_eq_lintegral_ofReal hhalf
        (Eventually.of_forall fun ω ↦ by positivity)]
      exact ENNReal.ofReal_lt_top
  have hswap : ∫ x in (0 : ℝ)..(t : ℝ), g (Real.toNNReal x) =
      ∫ ω, (∫ x in (0 : ℝ)..(t : ℝ), f (x, ω)) ∂P := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    have heq_fubini := integral_prod_symm f hf_int_prod
    rw [integral_prod f hf_int_prod] at heq_fubini
    have heq_rhs : (∫ ω, ∫ x, f (x, ω) ∂μ₀ ∂P) =
        ∫ ω, (∫ x in (0 : ℝ)..(t : ℝ), f (x, ω)) ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [μ₀]
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
    simpa [g, f, μ₀, heq_rhs] using heq_fubini
  have h_int_eval :
      (∫ ω, (∫ x in (0 : ℝ)..(t : ℝ), f (x, ω)) ∂P) =
        (1 / 2 : ℝ) * (F.renewalMeasure.real (Set.Iic t) * F.renewalSecondMoment) -
          (1 / 2 : ℝ) * ∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ^ 2 ∂P := by
    have hae : (fun ω ↦ ∫ x in (0 : ℝ)..(t : ℝ), f (x, ω)) =ᵐ[P]
        fun ω ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (firstPassageIdx T t ω), (T k ω : ℝ) ^ 2 -
          (1 / 2 : ℝ) * (TauCeti.Probability.renewalExcess T t ω : ℝ) ^ 2 := by
      filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop hindep hid hzero] with ω hω
      exact intervalIntegral_renewalExcess_eq hω t
    rw [integral_congr_ae hae,
      integral_sub (hsum_int.const_mul (1 / 2 : ℝ)) (hex_sq_int.const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul,
      integral_sum_sq_firstPassageIdx hT hindep hid hzero hm2 t]
  have hvar : (g t) ^ 2 ≤ ∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ^ 2 ∂P :=
    sq_integral_le_integral_sq (integrable_renewalExcess hT hindep hid hzero hm1 t) hex_sq_int
  have hwald : F.renewalMeasure.real (Set.Iic t) * F.renewalMean = (t : ℝ) + g t := by
    have h := integral_add_renewalExcess hT hindep hid hzero hm1 t
    rw [integral_add (integrable_const (t : ℝ))
      (integrable_renewalExcess hT hindep hid hzero hm1 t),
      integral_const, probReal_univ, one_smul] at h
    exact h.symm
  have hU_mul : F.renewalMeasure.real (Set.Iic t) * F.renewalSecondMoment =
      C * ((t : ℝ) + g t) := by
    dsimp only [C]
    rw [← hwald]
    field_simp [hmean_pos.ne']
  have hquad : (g t - C) * ((t : ℝ) + g t) ≤ 0 := by
    have hcomb : (t : ℝ) * g t ≤ C * ((t : ℝ) + g t) - (g t) ^ 2 := by
      linarith [h_time_mul, hswap, h_int_eval, hvar, hU_mul]
    linarith
  have hpos_sum : 0 < (t : ℝ) + g t := by
    rw [← hwald]
    have hU1 : 1 ≤ F.renewalMeasure.real (Set.Iic t) := by
      rw [F.renewalMeasure_real_Iic_eq_one_add hF0 t]
      linarith [ENNReal.toReal_nonneg (a := F.renewalFunction t)]
    exact mul_pos (lt_of_lt_of_le zero_lt_one hU1) hmean_pos
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_left hquad hpos_sum)

end LordenInequality

end ProbabilityTheory

namespace MeasureTheory.Measure

/-! ### 5. Integrated-tail integral and convolution-series bounds -/

section ExcessTailIntegral

/-- The integrated tail `excessTailIntegral F u = ∫ x in Set.Ioi u, ((x : ℝ) - (u : ℝ)) ∂F`
of a Borel measure `F` on `ℝ≥0` at threshold `u : ℝ≥0`. -/
noncomputable def excessTailIntegral (F : Measure ℝ≥0) (u : ℝ≥0) : ℝ :=
  ∫ x in Set.Ioi u, ((x : ℝ) - (u : ℝ)) ∂F

/-- Definitional equation for `MeasureTheory.Measure.excessTailIntegral`. -/
theorem excessTailIntegral_def (F : Measure ℝ≥0) (u : ℝ≥0) :
    F.excessTailIntegral u = ∫ x in Set.Ioi u, ((x : ℝ) - (u : ℝ)) ∂F := (rfl)

/-- Unconditionally, `F.excessTailIntegral u` equals the full-space integral
`∫ x, ((x - u : ℝ≥0) : ℝ) ∂F`. -/
theorem excessTailIntegral_eq_integral_sub (F : Measure ℝ≥0) (u : ℝ≥0) :
    F.excessTailIntegral u = ∫ x, ((x - u : ℝ≥0) : ℝ) ∂F := by
  rw [excessTailIntegral_def, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext x
  by_cases hx : u < x
  · rw [Set.indicator_of_mem hx, NNReal.coe_sub hx.le]
  · rw [Set.indicator_of_notMem hx, tsub_eq_zero_of_le (not_lt.1 hx), NNReal.coe_zero]

/-- At threshold `0`, `F.excessTailIntegral 0` equals `F.renewalMean`. -/
@[simp, grind =]
theorem excessTailIntegral_zero (F : Measure ℝ≥0) :
    F.excessTailIntegral 0 = F.renewalMean := by
  rw [excessTailIntegral_eq_integral_sub, F.renewalMean_apply]
  simp

/-- `F.excessTailIntegral u` is always non-negative. -/
theorem excessTailIntegral_nonneg (F : Measure ℝ≥0) (u : ℝ≥0) :
    0 ≤ F.excessTailIntegral u := by
  rw [excessTailIntegral_eq_integral_sub]
  exact integral_nonneg fun x ↦ (x - u).coe_nonneg

/-- For a measure `F` on `ℝ≥0` with integrable first moment, `F.excessTailIntegral` is
antitone on `ℝ≥0`. -/
theorem excessTailIntegral_antitone {F : Measure ℝ≥0}
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) :
    Antitone F.excessTailIntegral := by
  intro u v huv
  simp_rw [excessTailIntegral_eq_integral_sub]
  have hint (w : ℝ≥0) : Integrable (fun x : ℝ≥0 ↦ ((x - w : ℝ≥0) : ℝ)) F :=
    hm1.mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (x - w).coe_nonneg]
      exact NNReal.coe_le_coe.2 tsub_le_self)
  refine integral_mono (hint v) (hint u) fun x ↦ ?_
  exact NNReal.coe_le_coe.2 (tsub_le_tsub_left huv x)

/-- For a measure `F` on `ℝ≥0` with integrable first moment, `F.excessTailIntegral u` is at
most `F.renewalMean`. -/
theorem excessTailIntegral_le_renewalMean {F : Measure ℝ≥0}
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) (u : ℝ≥0) :
    F.excessTailIntegral u ≤ F.renewalMean :=
  (excessTailIntegral_antitone hm1 (bot_le : (0 : ℝ≥0) ≤ u)).trans_eq F.excessTailIntegral_zero

/-- Measurability of `F.excessTailIntegral` when `F` has integrable first moment. -/
@[fun_prop]
theorem measurable_excessTailIntegral {F : Measure ℝ≥0}
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) :
    Measurable F.excessTailIntegral :=
  (excessTailIntegral_antitone hm1).measurable

/-- Extended-nonnegative representation of `F.excessTailIntegral u`. -/
theorem ofReal_excessTailIntegral {F : Measure ℝ≥0}
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) (u : ℝ≥0) :
    ENNReal.ofReal (F.excessTailIntegral u) = ∫⁻ x, ((x - u : ℝ≥0) : ℝ≥0∞) ∂F := by
  have hint : Integrable (fun x : ℝ≥0 ↦ ((x - u : ℝ≥0) : ℝ)) F :=
    hm1.mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (x - u).coe_nonneg]
      exact NNReal.coe_le_coe.2 tsub_le_self)
  rw [excessTailIntegral_eq_integral_sub,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ (x - u).coe_nonneg)]
  exact lintegral_congr fun x ↦ ENNReal.ofReal_coe_nnreal

/-- For a probability measure `F` on `ℝ≥0` with `F {0} < 1` and integrable first moment, the
equilibrium excess survival function `F.equilibriumExcessLaw.real (Set.Ioi (u : ℝ))` equals
`F.excessTailIntegral u / F.renewalMean`. -/
theorem equilibriumExcessLaw_real_Ioi_eq_excessTailIntegral_div {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hF : F {0} < 1)
    (hm1 : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) F) (u : ℝ≥0) :
    F.equilibriumExcessLaw.real (Set.Ioi (u : ℝ)) = F.excessTailIntegral u / F.renewalMean := by
  have hpos : 0 < F.renewalMean := F.renewalMean_pos hF hm1
  rw [measureReal_def, F.equilibriumExcessLaw_Ioi u, ← F.ofReal_renewalMean hm1,
    ← ofReal_excessTailIntegral hm1 u, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal F.renewalMean_nonneg,
    ENNReal.toReal_ofReal (F.excessTailIntegral_nonneg u), inv_mul_eq_div]

/-- Extended Tonelli identity: integrating `ENNReal.ofReal (F.excessTailIntegral u.toNNReal)` over
`u ∈ (0, ∞)` yields `∫⁻ x, ENNReal.ofReal ((x : ℝ) ^ 2 / 2) ∂F`. -/
theorem lintegral_Ioi_excessTailIntegral {F : Measure ℝ≥0} [IsFiniteMeasure F]
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (F.excessTailIntegral (Real.toNNReal u)) =
      ∫⁻ x, ENNReal.ofReal ((x : ℝ) ^ 2 / 2) ∂F := by
  have hrew : (∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (F.excessTailIntegral (Real.toNNReal u))) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ x, ((x - Real.toNNReal u : ℝ≥0) : ℝ≥0∞) ∂F :=
    setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ofReal_excessTailIntegral hm1 _
  let k : ℝ → ℝ≥0 → ℝ≥0∞ := fun u x ↦ ((x - Real.toNNReal u : ℝ≥0) : ℝ≥0∞)
  have hmeas : Measurable (Function.uncurry k) :=
    measurable_coe_nnreal_ennreal.comp
      (measurable_snd.sub (continuous_real_toNNReal.measurable.comp measurable_fst))
  rw [hrew, lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := F)
    (f := k) hmeas.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hx_eq : Set.EqOn (fun u : ℝ ↦ k u x)
      ((Set.Iic (x : ℝ)).indicator fun u : ℝ ↦ ENNReal.ofReal ((x : ℝ) - u)) (Set.Ioi 0) := by
    intro u (hu0 : 0 < u)
    dsimp only [k]
    by_cases hux : u ≤ (x : ℝ)
    · rw [Set.indicator_of_mem hux]
      have hle : Real.toNNReal u ≤ x := (Real.toNNReal_le_iff_le_coe).2 hux
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hle, Real.coe_toNNReal u hu0.le]
    · rw [Set.indicator_of_notMem hux]
      have hgt : x < Real.toNNReal u :=
        (Real.lt_toNNReal_iff_coe_lt).2 (lt_of_not_ge hux)
      rw [tsub_eq_zero_of_le hgt.le, ENNReal.coe_zero]
  have hset : Set.Iic (x : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (x : ℝ) := by
    ext u; simp [and_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi hx_eq, setLIntegral_indicator measurableSet_Iic,
    hset]
  have hint_x : IntegrableOn (fun u : ℝ ↦ (x : ℝ) - u) (Set.Ioc (0 : ℝ) (x : ℝ)) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ sub_nonneg.2 hu.2)]
  rw [← intervalIntegral.integral_of_le x.coe_nonneg]
  have heval : ∫ u in (0 : ℝ)..(x : ℝ), ((x : ℝ) - u) = (x : ℝ) ^ 2 / 2 := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (x : ℝ),
        HasDerivAt (fun y : ℝ ↦ -(1 / 2 : ℝ) * ((x : ℝ) - y) ^ 2) ((x : ℝ) - u) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (x : ℝ) - y) (-1) u := by
        have h0 : HasDerivAt (fun y : ℝ ↦ (fun _ : ℝ ↦ (x : ℝ)) y - id y) (0 - 1) u :=
          (hasDerivAt_const u (x : ℝ)).sub (hasDerivAt_id u)
        simpa only [id_eq, zero_sub] using h0
      convert (h1.pow 2).const_mul (-(1 / 2 : ℝ)) using 1
      ring
    have hcont : ContinuousOn (fun u : ℝ ↦ (x : ℝ) - u) (Set.uIcc (0 : ℝ) (x : ℝ)) :=
      (continuous_const.sub continuous_id).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    ring
  rw [heval]

/-- For a finite measure `F` on `ℝ≥0` with finite second moment,
`u ↦ F.excessTailIntegral u.toNNReal` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_excessTailIntegral {F : Measure ℝ≥0} [IsFiniteMeasure F]
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F) :
    IntegrableOn (fun u : ℝ ↦ F.excessTailIntegral (Real.toNNReal u)) (Set.Ioi 0) volume := by
  have hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F :=
    ((memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr
      hm2).integrable one_le_two
  have hmeas : Measurable fun u : ℝ ↦ F.excessTailIntegral (Real.toNNReal u) :=
    (measurable_excessTailIntegral hm1).comp continuous_real_toNNReal.measurable
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ F.excessTailIntegral_nonneg _),
    lintegral_Ioi_excessTailIntegral hm1]
  have hhalf : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2 / 2) F := hm2.div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal hhalf (Eventually.of_forall fun x ↦ by positivity)]
  exact ENNReal.ofReal_ne_top

/-- **Second-moment identity for the integrated tail.** For any finite measure `F` on `ℝ≥0` with
finite second moment,
`∫ u in Set.Ioi (0 : ℝ), F.excessTailIntegral (Real.toNNReal u) = F.renewalSecondMoment / 2`. -/
theorem setIntegral_Ioi_excessTailIntegral {F : Measure ℝ≥0} [IsFiniteMeasure F]
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F) :
    ∫ u in Set.Ioi (0 : ℝ), F.excessTailIntegral (Real.toNNReal u) = F.renewalSecondMoment / 2 := by
  have hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F :=
    ((memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr
      hm2).integrable one_le_two
  have hint := integrableOn_Ioi_excessTailIntegral hm2
  have hhalf : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2 / 2) F := hm2.div_const 2
  have heq : ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), F.excessTailIntegral (Real.toNNReal u)) =
      ENNReal.ofReal (F.renewalSecondMoment / 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun u ↦ F.excessTailIntegral_nonneg _),
      lintegral_Ioi_excessTailIntegral hm1,
      ← ofReal_integral_eq_lintegral_ofReal hhalf (Eventually.of_forall fun x ↦ by positivity),
      F.renewalSecondMoment_apply, integral_div]
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun u _ ↦
    F.excessTailIntegral_nonneg _) (div_nonneg F.renewalSecondMoment_nonneg zero_le_two)).1 heq

end ExcessTailIntegral

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 6. Integrated-tail convolution-series identities and Lorden bounds -/

section IntegratedTailSeries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}

/-- **Renewal-measure representation of expected excess.** For i.i.d. non-negative increments not
almost surely zero with finite first moment, integrating the shifted excess tail against the renewal
measure on `[0, t]` gives the expected excess at time `t`. -/
theorem setIntegral_Iic_excessTailIntegral_renewalMeasure_eq
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (P.map (T 0))) (t : ℝ≥0) :
    ∫ s in Set.Iic t, (P.map (T 0)).excessTailIntegral (t - s) ∂(P.map (T 0)).renewalMeasure =
      ∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  have hF0 : F {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  have hmeas_ex : Measurable fun ω ↦ (TauCeti.Probability.renewalExcess T t ω : ℝ) :=
    (TauCeti.Probability.measurable_renewalExcess hT t).coe_nnreal_real
  have hint_ex : Integrable (fun ω ↦ (TauCeti.Probability.renewalExcess T t ω : ℝ)) P :=
    integrable_renewalExcess hT hindep hid hzero hm1 t
  have hint_tail : IntegrableOn (fun s ↦ F.excessTailIntegral (t - s)) (Set.Iic t)
      F.renewalMeasure := by
    refine TauCeti.Probability.integrableOn_Iic_sub (Measure.measurable_excessTailIntegral hm1)
      (C := F.renewalMean) (fun s _ ↦ ?_) (F.renewalMeasure_Iic_lt_top hF0 t).ne
    rw [abs_of_nonneg (F.excessTailIntegral_nonneg s)]
    exact F.excessTailIntegral_le_renewalMean hm1 s
  have hIic_fin : IsFiniteMeasure (F.renewalMeasure.restrict (Set.Iic t)) :=
    ⟨by simpa using F.renewalMeasure_Iic_lt_top hF0 t⟩
  let g : ℝ → ℝ≥0 → ℝ≥0∞ := fun x s ↦ F (Set.Ioi (t - s + Real.toNNReal x))
  have hmeas_prod : Measurable (Function.uncurry g) := by
    have hanti : Antitone fun u : ℝ≥0 ↦ F (Set.Ioi u) :=
      fun _ _ h ↦ measure_mono (Set.Ioi_subset_Ioi h)
    exact hanti.measurable.comp
      ((measurable_const.sub measurable_snd).add
        (continuous_real_toNNReal.measurable.comp measurable_fst))
  have hlin : (∫⁻ s in Set.Iic t, ENNReal.ofReal (F.excessTailIntegral (t - s)) ∂F.renewalMeasure) =
      ∫⁻ ω, ENNReal.ofReal (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P := by
    calc (∫⁻ s in Set.Iic t, ENNReal.ofReal (F.excessTailIntegral (t - s)) ∂F.renewalMeasure)
        = ∫⁻ s in Set.Iic t, ∫⁻ u, ((u - (t - s) : ℝ≥0) : ℝ≥0∞) ∂F ∂F.renewalMeasure :=
          setLIntegral_congr_fun measurableSet_Iic fun s _ ↦
            Measure.ofReal_excessTailIntegral hm1 (t - s)
      _ = ∫⁻ s in Set.Iic t,
            (∫⁻ x in Set.Ioi (0 : ℝ), F (Set.Ioi (Real.toNNReal x + (t - s))))
              ∂F.renewalMeasure :=
          setLIntegral_congr_fun measurableSet_Iic fun s _ ↦
            (F.lintegral_Ioi_tail_add (t - s)).symm
      _ = ∫⁻ s in Set.Iic t,
            (∫⁻ x in Set.Ioi (0 : ℝ), g x s) ∂F.renewalMeasure :=
          setLIntegral_congr_fun measurableSet_Iic fun s _ ↦
            setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp only [g]; rw [add_comm]
      _ = ∫⁻ x in Set.Ioi (0 : ℝ),
            ∫⁻ s in Set.Iic t, g x s ∂F.renewalMeasure :=
          (lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
            (ν := F.renewalMeasure.restrict (Set.Iic t)) (f := g)
            hmeas_prod.aemeasurable).symm
      _ = ∫⁻ x in Set.Ioi (0 : ℝ),
            P {ω | Real.toNNReal x < TauCeti.Probability.renewalExcess T t ω} :=
          setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦
            (TauCeti.Probability.measure_lt_renewalExcess hindep hid t
              (Real.toNNReal x)).symm
      _ = ∫⁻ x in Set.Ioi (0 : ℝ), P {ω | x < (TauCeti.Probability.renewalExcess T t ω : ℝ)} :=
          setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
            congr 1; ext ω; simp [Real.toNNReal_lt_iff_lt_coe hx.le]
      _ = ∫⁻ ω, ENNReal.ofReal (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P :=
          (lintegral_eq_lintegral_meas_lt P
            (Eventually.of_forall fun ω ↦ (TauCeti.Probability.renewalExcess T t ω).coe_nonneg)
            hmeas_ex.aemeasurable).symm
  have hofReal :
      ENNReal.ofReal (∫ s in Set.Iic t, F.excessTailIntegral (t - s) ∂F.renewalMeasure) =
        ENNReal.ofReal (∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_tail
        (Eventually.of_forall fun s ↦ F.excessTailIntegral_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_ex
        (Eventually.of_forall fun ω ↦ (TauCeti.Probability.renewalExcess T t ω).coe_nonneg)]
    exact hlin
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Iic fun s _ ↦ F.excessTailIntegral_nonneg _)
    (integral_nonneg fun ω ↦ (TauCeti.Probability.renewalExcess T t ω).coe_nonneg)).1 hofReal

/-- **Integrated-tail convolution series identity.** Under the hypotheses of
`setIntegral_Iic_excessTailIntegral_renewalMeasure_eq`, the sum over all convolution powers
`k : ℕ` of
`∫ s in Set.Iic t, (F.excessTailIntegral (t - s) / F.renewalMean) ∂(F.convolutionPower k)`
equals `(∫ ω, (renewalExcess T t ω : ℝ) ∂P) / F.renewalMean`. -/
theorem tsum_setIntegral_excessTailIntegral_div_eq
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (P.map (T 0))) (t : ℝ≥0) :
    ∑' k : ℕ, ∫ s in Set.Iic t,
        ((P.map (T 0)).excessTailIntegral (t - s) / (P.map (T 0)).renewalMean)
          ∂((P.map (T 0)).convolutionPower k) =
      (∫ ω, (TauCeti.Probability.renewalExcess T t ω : ℝ) ∂P) / (P.map (T 0)).renewalMean := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  have hF0 : F {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  have hconv :
      TauCeti.Probability.renewalConv F.excessTailIntegral F.renewalMeasure t =
        ∑' k : ℕ, TauCeti.Probability.renewalConv F.excessTailIntegral (F.convolutionPower k) t :=
    TauCeti.Probability.renewalConv_renewalMeasure (Measure.measurable_excessTailIntegral hm1)
      (C := F.renewalMean) (fun s _ ↦ by
        rw [abs_of_nonneg (F.excessTailIntegral_nonneg s)]
        exact F.excessTailIntegral_le_renewalMean hm1 s)
      (F.renewalMeasure_Iic_lt_top hF0 t).ne
  simp_rw [integral_div]
  rw [tsum_div_const]
  simp_rw [← TauCeti.Probability.renewalConv_def]
  rw [← hconv, TauCeti.Probability.renewalConv_def]
  exact congrArg (· / F.renewalMean)
    (setIntegral_Iic_excessTailIntegral_renewalMeasure_eq hT hindep hid hzero hm1 t)

/-- **Integrated-tail convolution series Lorden bound.** Under a finite second moment of
`F = P.map (T 0)`,
`∑' k : ℕ, ∫ s in Set.Iic t, (F.excessTailIntegral (t - s) / F.renewalMean) ∂(F^{∗k})`
is at most `F.renewalSecondMoment / F.renewalMean ^ 2`. -/
theorem tsum_setIntegral_excessTailIntegral_div_le
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) (P.map (T 0))) (t : ℝ≥0) :
    ∑' k : ℕ, ∫ s in Set.Iic t,
        ((P.map (T 0)).excessTailIntegral (t - s) / (P.map (T 0)).renewalMean)
          ∂((P.map (T 0)).convolutionPower k) ≤
      (P.map (T 0)).renewalSecondMoment / (P.map (T 0)).renewalMean ^ 2 := by
  have := hindep.isProbabilityMeasure
  let F : Measure ℝ≥0 := P.map (T 0)
  have hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F :=
    ((memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr
      hm2).integrable one_le_two
  have hpos : 0 < F.renewalMean := renewalMean_map_pos (hT 0) hzero hm1
  rw [tsum_setIntegral_excessTailIntegral_div_eq hT hindep hid hzero hm1 t]
  have hbound := div_le_div_of_nonneg_right
    (integral_renewalExcess_le hT hindep hid hzero hm2 t) hpos.le
  rwa [div_div, ← sq] at hbound

end IntegratedTailSeries

end ProbabilityTheory

namespace MeasureTheory.Measure

/-! ### 7. Measure-level integrated-tail series bounds -/

section MeasureLevelLorden

/-- Summability of the integrated-tail convolution series on `[0, t]` for any probability measure
`F` on `ℝ≥0` with `F {0} < 1` and integrable first moment. -/
theorem summable_setIntegral_Iic_excessTailIntegral_div (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : F {0} < 1)
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) (t : ℝ≥0) :
    Summable fun k : ℕ ↦
      ∫ s in Set.Iic t, (F.excessTailIntegral (t - s) / F.renewalMean) ∂(F.convolutionPower k) := by
  have hsum := TauCeti.Probability.summable_abs_renewalConv_convolutionPower
    (h := F.excessTailIntegral) (μ := F) (T := t) (t := t) (C := F.renewalMean)
    (fun s _ ↦ by
      rw [abs_of_nonneg (F.excessTailIntegral_nonneg s)]
      exact F.excessTailIntegral_le_renewalMean hm1 s)
    (F.renewalMeasure_Iic_lt_top hF t).ne le_rfl
  have hsum_norm : Summable fun n : ℕ ↦
      ‖TauCeti.Probability.renewalConv F.excessTailIntegral (F.convolutionPower n) t‖ := by
    simpa only [Real.norm_eq_abs] using hsum
  refine (hsum_norm.of_norm.div_const F.renewalMean).congr fun k ↦ ?_
  rw [TauCeti.Probability.renewalConv_def, integral_div]

/-- Measure-level Lorden bound: for a probability measure `F` on `ℝ≥0` with `F {0} < 1` and finite
second moment, `∫ s in Set.Iic t, F.excessTailIntegral (t - s) ∂F.renewalMeasure` is at most
`F.renewalSecondMoment / F.renewalMean`. -/
theorem setIntegral_Iic_excessTailIntegral_renewalMeasure_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : F {0} < 1)
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F) (t : ℝ≥0) :
    ∫ s in Set.Iic t, F.excessTailIntegral (t - s) ∂F.renewalMeasure ≤
      F.renewalSecondMoment / F.renewalMean := by
  set P := Measure.infinitePi fun _ : ℕ ↦ F
  have hT : ∀ n, Measurable fun w : ℕ → ℝ≥0 ↦ w n := measurable_pi_apply
  have hindep : iIndepFun _ P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hid (n : ℕ) : IdentDistrib _ _ P P := F.identDistrib_eval_infinitePi n 0
  have hmap : P.map (fun w : ℕ → ℝ≥0 ↦ w 0) = F := infinitePi_map_eval _ 0
  have hzero : P {w : ℕ → ℝ≥0 | w 0 = 0} < 1 := by
    rwa [← hmap, map_apply (hT 0) (measurableSet_singleton 0)] at hF
  have hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F :=
    ((memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr
      hm2).integrable one_le_two
  have hm1' : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) (P.map fun w : ℕ → ℝ≥0 ↦ w 0) := by
    rwa [hmap]
  have hm2' : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) (P.map fun w : ℕ → ℝ≥0 ↦ w 0) := by
    rwa [hmap]
  have heq := ProbabilityTheory.setIntegral_Iic_excessTailIntegral_renewalMeasure_eq
    hT hindep hid hzero hm1' t
  have hle := ProbabilityTheory.integral_renewalExcess_le hT hindep hid hzero hm2' t
  simpa only [hmap] using heq.trans_le hle

/-- Measure-level integrated-tail convolution series bound: for any probability measure `F` on `ℝ≥0`
with `F {0} < 1` and finite second moment,
`∑' k : ℕ, ∫ s in Set.Iic t, (F.excessTailIntegral (t - s) / F.renewalMean) ∂(F^{∗k})`
is at most `F.renewalSecondMoment / F.renewalMean ^ 2`. -/
theorem tsum_setIntegral_excessTailIntegral_div_renewalMean_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : F {0} < 1)
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F) (t : ℝ≥0) :
    ∑' k : ℕ, ∫ s in Set.Iic t, (F.excessTailIntegral (t - s) / F.renewalMean)
        ∂(F.convolutionPower k) ≤
      F.renewalSecondMoment / F.renewalMean ^ 2 := by
  set P := Measure.infinitePi fun _ : ℕ ↦ F
  have hT : ∀ n, Measurable fun w : ℕ → ℝ≥0 ↦ w n := measurable_pi_apply
  have hindep : iIndepFun _ P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hid (n : ℕ) : IdentDistrib _ _ P P := F.identDistrib_eval_infinitePi n 0
  have hmap : P.map (fun w : ℕ → ℝ≥0 ↦ w 0) = F := infinitePi_map_eval _ 0
  have hzero : P {w : ℕ → ℝ≥0 | w 0 = 0} < 1 := by
    rwa [← hmap, map_apply (hT 0) (measurableSet_singleton 0)] at hF
  have hm2' : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) (P.map fun w : ℕ → ℝ≥0 ↦ w 0) := by
    rwa [hmap]
  simpa only [hmap] using
    ProbabilityTheory.tsum_setIntegral_excessTailIntegral_div_le hT hindep hid hzero hm2' t

/-- Equilibrium-excess form of the integrated-tail convolution series bound: for any probability
measure `F` on `ℝ≥0` with `F {0} < 1` and finite second moment,
`∑' k : ℕ, ∫ s in Set.Iic t, F.equilibriumExcessLaw.real (Set.Ioi ((t - s : ℝ≥0) : ℝ)) ∂(F^{∗k})`
is at most `F.renewalSecondMoment / F.renewalMean ^ 2`. -/
theorem tsum_setIntegral_Iic_equilibriumExcessLaw_real_Ioi_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : F {0} < 1)
    (hm2 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ 2) F) (t : ℝ≥0) :
    ∑' k : ℕ, ∫ s in Set.Iic t, F.equilibriumExcessLaw.real (Set.Ioi ((t - s : ℝ≥0) : ℝ))
        ∂(F.convolutionPower k) ≤
      F.renewalSecondMoment / F.renewalMean ^ 2 := by
  have hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F :=
    ((memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr
      hm2).integrable one_le_two
  simp_rw [F.equilibriumExcessLaw_real_Ioi_eq_excessTailIntegral_div hF hm1]
  exact F.tsum_setIntegral_excessTailIntegral_div_renewalMean_le hF hm2 t

end MeasureLevelLorden

end MeasureTheory.Measure
