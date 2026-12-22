module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.MarkovChain.PotentialTheory

import PaperLib.Probability.MarkovChain.LyapunovRecurrence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication

/-!
# Foster–Lyapunov Positive Recurrence and Invariant Moment Bounds

Classical Foster–Lyapunov drift theory for discrete-time Markov chains (Foster 1953; Meyn–Tweedie):
invariant moment bounds (`f`-regularity), Foster hitting-time and set return-time bounds, induced
first-return kernels and set excursion measures with exact telescoping, Foster's positive recurrence
theorem (1953) in `ℝ≥0∞` and `ℝ` forms, invariant expectation identity and drift obstruction, and
`[Nontrivial]` infinite-state witnesses.

## Main declarations

* Invariant moment bounds: `lintegral_le_of_foster_invariant`,
  `lintegral_ofReal_le_of_foster_invariant`, `tsum_apply_singleton_mul_le_of_foster_invariant`,
  `tsum_mul_le_of_foster_invariant`.
* Hitting & return-time bounds: `meanSetReturnTime`, `meanSetReturnTime_eq_one_add_lintegral`,
  `ae_hittingAfter_one_ne_top_of_meanSetReturnTime_ne_top`, `meanSetHittingTime_le_of_foster`,
  `mul_meanSetHittingTime_le_of_foster`, `meanSetReturnTime_le_of_foster`,
  `meanSetReturnTime_lt_top_of_foster`.
* First-return kernel & excursion measure: `firstReturnMeasure`, `firstReturnKernel`,
  `isMarkovKernel_firstReturnKernel`, `isIrreducible_firstReturnKernel`, `excursionSetMeasure`,
  `dirac_add_comp_excursionSetMeasure_eq`.
* Foster's theorem: `isPositiveRecurrent_of_foster`,
  `existsUnique_invariant_probabilityMeasure_of_foster`, `isPositiveRecurrent_of_foster_real`,
  `existsUnique_invariant_probabilityMeasure_of_foster_real`,
  `isPositiveRecurrent_of_foster_bddBelow`.
* Invariant expectation & obstruction: `integral_sub_eq_zero_of_invariant`,
  `integral_sub_eq_zero_of_invariant_of_bdd`, `tsum_sub_eq_zero_of_invariant`,
  `ae_integral_eq_of_le_of_invariant`, `not_invariant_of_pos_drift`.
* Witnesses: `reflectedNatWalk`, `isPositiveRecurrent_reflectedNatWalk_of_foster`,
  `exists_infinite_isPositiveRecurrent_of_foster`,
  `exists_zero_drift_recurrent_not_isPositiveRecurrent_integerWalk`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory.Kernel

/-! ### 1. Foster–Lyapunov invariant moment bound (`f`-regularity) -/

section InvariantMoment

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

private lemma mul_ofReal_eq_ofReal_real_mul (μ : Measure S)
    [IsFiniteMeasure μ] (g : S → ℝ) (y : S) :
    μ {y} * ENNReal.ofReal (g y) = ENNReal.ofReal (μ.real {y} * g y) := by
  rw [Measure.real_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top μ {y})]

private lemma tsum_mul_ofReal_eq (μ : Measure S)
    [IsFiniteMeasure μ] {g : S → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hs : Summable fun y ↦ μ.real {y} * g y) :
    ∑' y, μ {y} * ENNReal.ofReal (g y) = ENNReal.ofReal (∑' y, μ.real {y} * g y) := by
  simp_rw [mul_ofReal_eq_ofReal_real_mul μ g]
  exact (ENNReal.ofReal_tsum_of_nonneg (f := fun y ↦ μ.real {y} * g y)
    (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 y)) hs).symm

/-- **Foster–Lyapunov invariant moment bound (`f`-regularity).** For a Markov kernel `κ`, finite
invariant measure `π`, and measurable `f, V : S → ℝ≥0∞` (`V < ∞` everywhere) with
`f x + κ.transitionOp V x ≤ V x + c x`, we have `∫⁻ x, f x ∂π ≤ ∫⁻ x, c x ∂π`. -/
theorem lintegral_le_of_foster_invariant {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π)
    {f c V : S → ℝ≥0∞} (hf : Measurable f) (hV : Measurable V) (hV_fin : ∀ x, V x ≠ ∞)
    (hdrift : ∀ x, f x + κ.transitionOp V x ≤ V x + c x) :
    ∫⁻ x, f x ∂π ≤ ∫⁻ x, c x ∂π := by
  let Vn : ℕ → S → ℝ≥0∞ := fun n x ↦ min (V x) (n : ℝ≥0∞)
  let fn : ℕ → S → ℝ≥0∞ := fun n ↦ {x : S | V x ≤ (n : ℝ≥0∞)}.indicator f
  have hVn_m (n : ℕ) : Measurable (Vn n) := hV.min measurable_const
  have hfn_m (n : ℕ) : Measurable (fn n) := hf.indicator (measurableSet_Iic.preimage hV)
  have hstep (n : ℕ) (x : S) : fn n x + κ.transitionOp (Vn n) x ≤ Vn n x + c x := by
    by_cases hx : V x ≤ (n : ℝ≥0∞)
    · dsimp only [fn, Vn]
      rw [Set.indicator_of_mem (show x ∈ {y | V y ≤ (n : ℝ≥0∞)} from hx) f, min_eq_left hx]
      exact (add_le_add_right (κ.transitionOp_mono (fun _ ↦ min_le_left _ _) x) _).trans (hdrift x)
    · dsimp only [fn, Vn]
      rw [Set.indicator_of_notMem (show x ∉ {y | V y ≤ (n : ℝ≥0∞)} from hx) f, zero_add,
        min_eq_right (le_of_not_ge hx)]
      exact ((κ.transitionOp_mono (fun _ ↦ min_le_right _ _) x).trans_eq (by simp)).trans
        le_self_add
  have hle_n (n : ℕ) : ∫⁻ x, fn n x ∂π ≤ ∫⁻ x, c x ∂π := by
    have hinv : ∫⁻ x, κ.transitionOp (Vn n) x ∂π = ∫⁻ x, Vn n x ∂π :=
      (Measure.lintegral_bind κ.measurable.aemeasurable (hVn_m n).aemeasurable).symm.trans
        (by rw [hπ.def])
    have hfin : ∫⁻ x, Vn n x ∂π ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_ne_top π univ))
      ((lintegral_mono fun _ ↦ min_le_right _ _).trans_eq (MeasureTheory.lintegral_const _))
    have hint : ∫⁻ x, fn n x ∂π + ∫⁻ x, Vn n x ∂π ≤ ∫⁻ x, Vn n x ∂π + ∫⁻ x, c x ∂π := by
      calc _ = ∫⁻ x, (fn n x + κ.transitionOp (Vn n) x) ∂π := by
              rw [← hinv, lintegral_add_left (hfn_m n)]
        _ ≤ ∫⁻ x, (Vn n x + c x) ∂π := lintegral_mono (hstep n)
        _ = _ := lintegral_add_left (hVn_m n) _
    rw [add_comm (∫⁻ x, Vn n x ∂π)] at hint
    exact (ENNReal.add_le_add_iff_right hfin).mp hint
  have hmono : Monotone fn := fun i j hij x ↦ Set.indicator_le_indicator_of_subset
    (s := {y | V y ≤ (i : ℝ≥0∞)}) (t := {y | V y ≤ (j : ℝ≥0∞)})
    (fun _ (hy : V _ ≤ ↑i) ↦ hy.trans (Nat.cast_le.mpr hij)) (fun _ ↦ zero_le) x
  have hsup (x : S) : (⨆ n : ℕ, fn n x) = f x := le_antisymm
    (iSup_le fun _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) x)
    (let ⟨n, hn⟩ := ENNReal.exists_nat_gt (hV_fin x)
     le_iSup_of_le n (by simp [fn, hn.le]))
  calc ∫⁻ x, f x ∂π = ∫⁻ x, (⨆ n : ℕ, fn n x) ∂π := lintegral_congr fun x ↦ (hsup x).symm
    _ = ⨆ n : ℕ, ∫⁻ x, fn n x ∂π := lintegral_iSup hfn_m hmono
    _ ≤ ∫⁻ x, c x ∂π := iSup_le hle_n

/-- **Real-valued `ENNReal.ofReal` form of the Foster–Lyapunov invariant moment bound.** -/
theorem lintegral_ofReal_le_of_foster_invariant {π : Measure S} [IsFiniteMeasure π]
    (hπ : κ.Invariant π) {f c V : S → ℝ} (hf : Measurable f) (hV : Measurable V)
    (hdrift : ∀ x, ENNReal.ofReal (f x) + κ.transitionOp (fun y ↦ ENNReal.ofReal (V y)) x ≤
      ENNReal.ofReal (V x) + ENNReal.ofReal (c x)) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂π ≤ ∫⁻ x, ENNReal.ofReal (c x) ∂π :=
  lintegral_le_of_foster_invariant κ hπ (ENNReal.measurable_ofReal.comp hf)
    (ENNReal.measurable_ofReal.comp hV) (fun _ ↦ ENNReal.ofReal_ne_top) hdrift

/-- **Countable `ℝ≥0∞` series form of the Foster–Lyapunov invariant moment bound.** -/
theorem tsum_apply_singleton_mul_le_of_foster_invariant [Countable S] [MeasurableSingletonClass S]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) {f c V : S → ℝ≥0∞}
    (hV_fin : ∀ x, V x ≠ ∞) (hdrift : ∀ x, f x + ∑' y, κ x {y} * V y ≤ V x + c x) :
    ∑' x, π {x} * f x ≤ ∑' x, π {x} * c x := by
  have hts (μ : Measure S) (g : S → ℝ≥0∞) : ∫⁻ x, g x ∂μ = ∑' x, μ {x} * g x := by
    rw [lintegral_countable']; exact tsum_congr fun _ ↦ mul_comm _ _
  rw [← hts π f, ← hts π c]
  refine lintegral_le_of_foster_invariant κ hπ Measurable.of_discrete Measurable.of_discrete
    hV_fin fun x ↦ by rw [transitionOp_apply, hts (κ x) V]; exact hdrift x

/-- **Countable real `tsum` form of the Foster–Lyapunov invariant moment bound.** -/
theorem tsum_mul_le_of_foster_invariant [Countable S] [MeasurableSingletonClass S]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) {f c V : S → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hc0 : ∀ x, 0 ≤ c x) (hV0 : ∀ x, 0 ≤ V x)
    (hVsumm : ∀ x, Summable fun y ↦ (κ x).real {y} * V y)
    (hdrift : ∀ x, f x + ∑' y, (κ x).real {y} * V y ≤ V x + c x)
    (hcsumm : Summable fun x ↦ π.real {x} * c x) :
    Summable (fun x ↦ π.real {x} * f x) ∧ ∑' x, π.real {x} * f x ≤ ∑' x, π.real {x} * c x := by
  have hineq : ∑' x, π {x} * ENNReal.ofReal (f x) ≤ ∑' x, π {x} * ENNReal.ofReal (c x) := by
    refine tsum_apply_singleton_mul_le_of_foster_invariant κ hπ (V := fun y ↦ ENNReal.ofReal (V y))
      (fun _ ↦ ENNReal.ofReal_ne_top) fun x ↦ ?_
    have hnn : 0 ≤ ∑' y, (κ x).real {y} * V y :=
      tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hV0 y)
    rw [tsum_mul_ofReal_eq (κ x) hV0 (hVsumm x), ← ENNReal.ofReal_add (hf0 x) hnn,
      ← ENNReal.ofReal_add (hV0 x) (hc0 x)]
    exact ENNReal.ofReal_le_ofReal (hdrift x)
  have hcsum := tsum_mul_ofReal_eq π hc0 hcsumm
  have hf_ne : (∑' x, ENNReal.ofReal (π.real {x} * f x)) ≠ ∞ := by
    simp_rw [← mul_ofReal_eq_ofReal_real_mul π f]
    exact ne_top_of_le_ne_top (hcsum ▸ ENNReal.ofReal_ne_top) hineq
  have hfsumm : Summable fun x ↦ π.real {x} * f x := (ENNReal.summable_toReal hf_ne).congr fun x ↦
    ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hf0 x))
  refine ⟨hfsumm, ?_⟩
  rw [tsum_mul_ofReal_eq π hf0 hfsumm, hcsum] at hineq
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun x ↦
    mul_nonneg ENNReal.toReal_nonneg (hc0 x))).mp hineq

end InvariantMoment

/-! ### 2. Mean set return time and Foster hitting-time bounds -/

section FosterHitting

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- The **mean first positive set return time** `𝔼_x[T_A^+]` of `κ` to `A` in `ℝ≥0∞`. -/
noncomputable def meanSetReturnTime (A : Set S) (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 1) ∂markovChainLaw (Measure.dirac x) κ

/-- Definitional expansion of `ProbabilityTheory.Kernel.meanSetReturnTime`. -/
theorem meanSetReturnTime_def (A : Set S) (x : S) :
    κ.meanSetReturnTime A x = ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 1)
      ∂markovChainLaw (Measure.dirac x) κ := rfl

/-- For a singleton `{x}`, `meanSetReturnTime` coincides with `meanReturnTime`. -/
@[simp, grind =]
theorem meanSetReturnTime_singleton (x : S) : κ.meanSetReturnTime {x} x = κ.meanReturnTime x := by
  rw [meanSetReturnTime_def, meanReturnTime_def]

/-- Every positive set return time has mean at least `1`. -/
theorem one_le_meanSetReturnTime (A : Set S) (x : S) : 1 ≤ κ.meanSetReturnTime A x := by
  rw [meanSetReturnTime_def]
  exact (show (1 : ℝ≥0∞) = ∫⁻ _ω, 1 ∂markovChainLaw (Measure.dirac x) κ by simp).trans_le <|
    lintegral_mono fun ω ↦ ENat.toENNReal_one.symm.trans_le
      (ENat.toENNReal_mono (Function.start_le_hittingAfter ω A 1))

private lemma measurable_hittingAfter_coord {A : Set S} (hA : MeasurableSet A) (m : ℕ) :
    Measurable (fun ω : ℕ → S ↦ Function.hittingAfter ω A m) :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := m) hA).measurable'

private lemma measurable_toENNReal_hittingAfter_aux {A : Set S} (hA : MeasurableSet A) (m : ℕ) :
    Measurable fun ω : ℕ → S ↦ ENat.toENNReal (Function.hittingAfter ω A m) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
    (measurable_hittingAfter_coord hA m)

/-- **First-step decomposition:**
`κ.meanSetReturnTime A x = 1 + ∫⁻ y, κ.meanSetHittingTime A y ∂(κ x)`. -/
theorem meanSetReturnTime_eq_one_add_lintegral {A : Set S} (hA : MeasurableSet A) (x : S) :
    κ.meanSetReturnTime A x = 1 + ∫⁻ y, κ.meanSetHittingTime A y ∂(κ x) := by
  rw [meanSetReturnTime_def]
  have hshift : ∀ ω : ℕ → S, ENat.toENNReal (Function.hittingAfter ω A 1) =
      1 + ENat.toENNReal (Function.hittingAfter ((shift S)^[1] ω) A 0) := fun ω ↦ by
    rw [Function.iterate_one, hittingAfter_one_eq_one_add_shift]
    exact (ENat.toENNReal_add 1 _).trans (by rw [ENat.toENNReal_one])
  simp_rw [hshift]
  rw [lintegral_add_left measurable_const, MeasureTheory.lintegral_const, measure_univ, mul_one,
    ← MeasureTheory.lintegral_map (measurable_toENNReal_hittingAfter_aux hA 0)
      (measurable_shift_iterate 1),
    Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
    κ.lintegral_hittingAfter_markovChainLaw_eq (κ x) hA]

/-- Finite `meanSetReturnTime` implies almost-sure finiteness of the first positive return time. -/
theorem ae_hittingAfter_one_ne_top_of_meanSetReturnTime_ne_top {A : Set S} (hA : MeasurableSet A)
    {x : S} (hfin : κ.meanSetReturnTime A x ≠ ∞) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, Function.hittingAfter ω A 1 ≠ ⊤ := by
  filter_upwards [ae_lt_top (measurable_toENNReal_hittingAfter_aux hA 1) hfin] with ω hω htop
  rw [htop] at hω; exact lt_irrefl ∞ hω

/-- **Foster hitting-time bound (division form):** `κ.meanSetHittingTime A x ≤ V x / ε`. -/
theorem meanSetHittingTime_le_of_foster {A : Set S} (hA : MeasurableSet A) {ε : ℝ≥0∞}
    (hε0 : 0 < ε) (hε_top : ε ≠ ∞) {V : S → ℝ≥0∞} (hV : Measurable V)
    (hdrift : ∀ x ∉ A, ε + κ.transitionOp V x ≤ V x) (x : S) :
    κ.meanSetHittingTime A x ≤ V x / ε := by
  refine κ.meanSetHittingTime_le_of_superharmonic hA (hV.div_const ε) (fun z hz ↦ ?_) x
  have hmul : ∫⁻ y, (V y / ε) ∂(κ z) = ε⁻¹ * κ.transitionOp V z := by
    simp_rw [div_eq_mul_inv, mul_comm _ ε⁻¹]; rw [lintegral_const_mul ε⁻¹ hV, transitionOp_apply]
  rw [hmul, div_eq_mul_inv, mul_comm (V z) ε⁻¹, ← ENNReal.inv_mul_cancel hε0.ne' hε_top, ← mul_add]
  exact mul_le_mul_right (hdrift z hz) ε⁻¹

/-- **Foster hitting-time bound (multiplicative form):** `ε * κ.meanSetHittingTime A x ≤ V x`. -/
theorem mul_meanSetHittingTime_le_of_foster {A : Set S} (hA : MeasurableSet A) {ε : ℝ≥0∞}
    (hε0 : 0 < ε) (hε_top : ε ≠ ∞) {V : S → ℝ≥0∞} (hV : Measurable V)
    (hdrift : ∀ x ∉ A, ε + κ.transitionOp V x ≤ V x) (x : S) :
    ε * κ.meanSetHittingTime A x ≤ V x :=
  (mul_le_mul_right (meanSetHittingTime_le_of_foster κ hA hε0 hε_top hV hdrift x) ε).trans_eq
    (ENNReal.mul_div_cancel hε0.ne' hε_top)

/-- **Foster set return-time bound:** `κ.meanSetReturnTime A x ≤ 1 + κ.transitionOp V x / ε`. -/
theorem meanSetReturnTime_le_of_foster {A : Set S} (hA : MeasurableSet A) {ε : ℝ≥0∞}
    (hε0 : 0 < ε) (hε_top : ε ≠ ∞) {V : S → ℝ≥0∞} (hV : Measurable V)
    (hdrift : ∀ x ∉ A, ε + κ.transitionOp V x ≤ V x) (x : S) :
    κ.meanSetReturnTime A x ≤ 1 + κ.transitionOp V x / ε := by
  rw [meanSetReturnTime_eq_one_add_lintegral κ hA x]
  refine add_le_add_right ((lintegral_mono fun y ↦
    meanSetHittingTime_le_of_foster κ hA hε0 hε_top hV hdrift y).trans_eq ?_) 1
  simp_rw [div_eq_mul_inv, mul_comm _ ε⁻¹]
  rw [lintegral_const_mul ε⁻¹ hV, transitionOp_apply, mul_comm]

/-- If `κ.transitionOp V x ≠ ∞` alongside Foster drift outside `A`, then
`κ.meanSetReturnTime A x < ∞`. -/
theorem meanSetReturnTime_lt_top_of_foster {A : Set S} (hA : MeasurableSet A) {ε : ℝ≥0∞}
    (hε0 : 0 < ε) (hε_top : ε ≠ ∞) {V : S → ℝ≥0∞} (hV : Measurable V)
    (hdrift : ∀ x ∉ A, ε + κ.transitionOp V x ≤ V x) {x : S} (hx : κ.transitionOp V x ≠ ∞) :
    κ.meanSetReturnTime A x < ∞ :=
  lt_of_le_of_lt (meanSetReturnTime_le_of_foster κ hA hε0 hε_top hV hdrift x)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.div_lt_top hx hε0.ne'⟩)

end FosterHitting

/-! ### 3. First-return kernel, set excursion measure, and Foster's theorem (1953) -/

section FirstReturnAndFoster

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

private lemma sum_restrict_map_apply {μ : Measure (ℕ → S)} {E : ℕ → Set (ℕ → S)}
    (idx : ℕ → ℕ) {C : Set S} (hC : MeasurableSet C) :
    (Measure.sum fun n : ℕ ↦ (μ.restrict (E n)).map (fun ω ↦ ω (idx n))) C =
      ∑' n : ℕ, μ {ω | ω ∈ E n ∧ ω (idx n) ∈ C} := by
  rw [Measure.sum_apply _ hC]
  exact tsum_congr fun n ↦ by
    rw [Measure.map_apply (measurable_pi_apply (idx n)) hC,
      Measure.restrict_apply (hC.preimage (measurable_pi_apply (idx n)))]
    exact congrArg _ (Set.ext fun _ ↦ and_comm)

/-- The **first-return law** `κ.firstReturnMeasure A x` on `S`: sub-probability distribution of
`ω (T_A^+)` on `{T_A^+ < ∞}` under `markovChainLaw (Measure.dirac x) κ`. -/
noncomputable def firstReturnMeasure (A : Set S) (x : S) : Measure S :=
  Measure.sum fun n : ℕ ↦ ((markovChainLaw (Measure.dirac x) κ).restrict
    {ω | Function.hittingAfter ω A 1 = ((n + 1 : ℕ) : WithTop ℕ)}).map (fun ω ↦ ω (n + 1))

/-- Definitional expansion of `ProbabilityTheory.Kernel.firstReturnMeasure`. -/
theorem firstReturnMeasure_def (A : Set S) (x : S) :
    κ.firstReturnMeasure A x = Measure.sum fun n : ℕ ↦
      ((markovChainLaw (Measure.dirac x) κ).restrict
        {ω | Function.hittingAfter ω A 1 = ((n + 1 : ℕ) : WithTop ℕ)}).map
        (fun ω ↦ ω (n + 1)) := rfl

/-- Evaluates `firstReturnMeasure` on a measurable set by decomposing over return time `n + 1`. -/
@[simp, grind =]
theorem firstReturnMeasure_apply (A : Set S) (x : S) {C : Set S} (hC : MeasurableSet C) :
    κ.firstReturnMeasure A x C = ∑' n : ℕ, markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω A 1 = ((n + 1 : ℕ) : WithTop ℕ) ∧ ω (n + 1) ∈ C} :=
  sum_restrict_map_apply (· + 1) hC

/-- `firstReturnMeasure A x` is supported on `A` (assigns measure `0` to `Aᶜ`). -/
@[grind =]
theorem firstReturnMeasure_compl {A : Set S} (hA : MeasurableSet A) (x : S) :
    κ.firstReturnMeasure A x Aᶜ = 0 := by
  rw [firstReturnMeasure_apply κ A x hA.compl]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  have hempty : {ω : ℕ → S | Function.hittingAfter ω A 1 = ((n + 1 : ℕ) : WithTop ℕ) ∧
      ω (n + 1) ∈ Aᶜ} = ∅ := Set.eq_empty_of_forall_notMem fun ω ⟨hEq, hmem'⟩ ↦ hmem' <| by
    have hmem := Function.hittingAfter_mem_of_ne_top (by rw [hEq]; exact WithTop.coe_ne_top)
    rwa [show (Function.hittingAfter ω A 1).untopA = n + 1 by rw [hEq]; rfl] at hmem
  rw [hempty, measure_empty]

/-- Total mass of `firstReturnMeasure`: equals `ℙ_x(T_A^+ < ∞)`. -/
theorem firstReturnMeasure_univ {A : Set S} (hA : MeasurableSet A) (x : S) :
    κ.firstReturnMeasure A x Set.univ =
      markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω A 1 ≠ ⊤} := by
  rw [firstReturnMeasure_apply κ A x MeasurableSet.univ]
  set E : ℕ → Set (ℕ → S) := fun n ↦
    {ω | Function.hittingAfter ω A 1 = ((n + 1 : ℕ) : WithTop ℕ)}
  have hdisj : Pairwise (Disjoint on E) := fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦
    hij (Nat.succ_injective (WithTop.coe_injective (hi.symm.trans hj)))
  have hunion : (⋃ n : ℕ, E n) = {ω | Function.hittingAfter ω A 1 ≠ ⊤} :=
    Set.ext fun ω ↦ by
      simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, hn⟩ ↦ hn.symm ▸ WithTop.coe_ne_top, fun hne ↦ ?_⟩
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have : 1 ≤ m := WithTop.coe_le_coe.mp (hm ▸ Function.start_le_hittingAfter ω A 1)
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact ⟨n, hm.symm⟩
  rw [← hunion, measure_iUnion hdisj fun _ ↦
    (measurableSet_singleton _).preimage (measurable_hittingAfter_coord hA 1)]
  exact tsum_congr fun n ↦ congrArg _ (Set.ext fun _ ↦ by simp [E])

/-- `firstReturnMeasure` gives mass `1` to `A` whenever `T_A^+ < ∞` almost surely. -/
theorem firstReturnMeasure_self_eq_one {A : Set S} (hA : MeasurableSet A) {x : S}
    (hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, Function.hittingAfter ω A 1 ≠ ⊤) :
    κ.firstReturnMeasure A x A = 1 := by
  have hcompl := measure_add_measure_compl (μ := κ.firstReturnMeasure A x) hA
  rw [firstReturnMeasure_compl κ hA x, add_zero, firstReturnMeasure_univ κ hA x] at hcompl
  exact hcompl.trans ((prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top hA 1)).mp
    (ae_iff.mp hae))

/-- The **set excursion occupation measure** `κ.excursionSetMeasure A x` on `S`: expected visit
count strictly before the first positive return `T_A^+` to `A`. -/
noncomputable def excursionSetMeasure (A : Set S) (x : S) : Measure S :=
  Measure.sum fun n : ℕ ↦ ((markovChainLaw (Measure.dirac x) κ).restrict
    {ω | (n : WithTop ℕ) < Function.hittingAfter ω A 1}).map (fun ω ↦ ω n)

/-- Definitional expansion of `ProbabilityTheory.Kernel.excursionSetMeasure`. -/
theorem excursionSetMeasure_def (A : Set S) (x : S) :
    κ.excursionSetMeasure A x = Measure.sum fun n : ℕ ↦
      ((markovChainLaw (Measure.dirac x) κ).restrict
        {ω | (n : WithTop ℕ) < Function.hittingAfter ω A 1}).map (fun ω ↦ ω n) := rfl

/-- Evaluates `excursionSetMeasure` on a measurable set as a series over step indices `n`. -/
@[simp, grind =]
theorem excursionSetMeasure_apply (A : Set S) (x : S) {C : Set S} (hC : MeasurableSet C) :
    κ.excursionSetMeasure A x C = ∑' n : ℕ, markovChainLaw (Measure.dirac x) κ
      {ω | (n : WithTop ℕ) < Function.hittingAfter ω A 1 ∧ ω n ∈ C} :=
  sum_restrict_map_apply id hC

private lemma measurableSet_lt_returnSet_piLE {A : Set S} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet[Filtration.piLE n]
      {ω : ℕ → S | (n : WithTop ℕ) < Function.hittingAfter ω A 1} :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter hA).measurableSet_gt n

private lemma measurableSet_lt_returnSet {A : Set S} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet {ω : ℕ → S | (n : WithTop ℕ) < Function.hittingAfter ω A 1} :=
  Filtration.le _ n _ (measurableSet_lt_returnSet_piLE hA n)

/-- **Lebesgue integral against the set excursion occupation measure.** -/
theorem lintegral_excursionSetMeasure {A : Set S} (hA : MeasurableSet A) (x : S)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂κ.excursionSetMeasure A x = ∫⁻ ω, ∑' n : ℕ,
      {ω | (n : WithTop ℕ) < Function.hittingAfter ω A 1}.indicator (fun ω ↦ f (ω n)) ω
      ∂markovChainLaw (Measure.dirac x) κ := by
  have hm (n : ℕ) : Measurable fun ω : ℕ → S ↦
      {ω | (n : WithTop ℕ) < Function.hittingAfter ω A 1}.indicator (fun ω ↦ f (ω n)) ω :=
    (hf.comp (measurable_pi_apply n)).indicator (measurableSet_lt_returnSet hA n)
  rw [excursionSetMeasure_def, lintegral_sum_measure, lintegral_tsum fun n ↦ (hm n).aemeasurable]
  exact tsum_congr fun n ↦ by
    rw [MeasureTheory.lintegral_map hf (measurable_pi_apply n),
      lintegral_indicator (measurableSet_lt_returnSet hA n)]

/-- Starting from `a ∈ A`, the set excursion measure assigns mass `1` to `A`. -/
@[grind =]
theorem excursionSetMeasure_apply_self {A : Set S} (hA : MeasurableSet A) {a : S} (ha : a ∈ A) :
    κ.excursionSetMeasure A a A = 1 := by
  rw [excursionSetMeasure_apply κ A a hA, tsum_eq_single 0]
  · have hset : {ω : ℕ → S | ((0 : ℕ) : WithTop ℕ) < Function.hittingAfter ω A 1 ∧
        ω 0 ∈ A} = (fun ω : ℕ → S ↦ ω 0) ⁻¹' A := Set.ext fun ω ↦ by
      simpa using fun _ ↦ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr Nat.zero_lt_one)
        (Function.start_le_hittingAfter ω A 1)
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) hA, markovChainLaw_map_eval_zero,
      Measure.dirac_apply' _ hA, Set.indicator_of_mem ha, Pi.one_apply]
  · intro n hn
    have h0 : {ω : ℕ → S |
        (n : WithTop ℕ) < Function.hittingAfter ω A 1 ∧ ω n ∈ A} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨hlt, hm⟩ ↦
        Function.notMem_of_lt_hittingAfter (Nat.one_le_iff_ne_zero.mpr hn) hlt hm
    rw [h0, measure_empty]

/-- Total mass of `excursionSetMeasure A x` equals `meanSetReturnTime A x`. -/
@[grind =]
theorem excursionSetMeasure_univ {A : Set S} (hA : MeasurableSet A) (x : S) :
    κ.excursionSetMeasure A x Set.univ = κ.meanSetReturnTime A x := by
  rw [excursionSetMeasure_apply κ A x MeasurableSet.univ, meanSetReturnTime_def]
  simp_rw [MeasureTheory.enat_toENNReal_eq_encard_Iio, Set.mem_univ, and_true]
  exact (lintegral_encard_setOf_eq_tsum _ (measurableSet_lt_returnSet hA)).symm

/-- **Exact excursion telescoping identity.** Whenever `T_A^+ < ∞` almost surely starting from `a`,
`Measure.dirac a + (κ ∘ₘ κ.excursionSetMeasure A a) =`
`κ.firstReturnMeasure A a + κ.excursionSetMeasure A a`. -/
theorem dirac_add_comp_excursionSetMeasure_eq {A : Set S} (hA : MeasurableSet A) {a : S}
    (hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) κ, Function.hittingAfter ω A 1 ≠ ⊤) :
    Measure.dirac a + (κ ∘ₘ κ.excursionSetMeasure A a) =
      κ.firstReturnMeasure A a + κ.excursionSetMeasure A a := by
  ext C hC; simp only [add_apply]
  rw [Measure.bind_apply hC κ.aemeasurable,
    lintegral_excursionSetMeasure κ hA a (κ.measurable_coe hC)]
  set P := markovChainLaw (Measure.dirac a) κ
  set T : (ℕ → S) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω A 1
  let indC : S → ℝ≥0∞ := C.indicator 1
  have hindC : Measurable indC := measurable_const.indicator hC
  let E (n : ℕ) : Set (ℕ → S) := {ω | T ω = ((n + 1 : ℕ) : WithTop ℕ)}
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_singleton _).preimage (measurable_hittingAfter_coord hA 1)
  have hD (n : ℕ) : MeasurableSet ((fun w : ℕ → S ↦ w (n + 1)) ⁻¹' C) :=
    hC.preimage (measurable_pi_apply (n + 1))
  have hm₁ (n : ℕ) : Measurable fun ω : ℕ → S ↦
      {ω | (n : WithTop ℕ) < T ω}.indicator (fun ω ↦ κ (ω n) C) ω :=
    ((κ.measurable_coe hC).comp (measurable_pi_apply n)).indicator (measurableSet_lt_returnSet hA n)
  have hm₂ (n : ℕ) : Measurable fun ω : ℕ → S ↦
      {ω | (n : WithTop ℕ) < T ω}.indicator (fun ω ↦ indC (ω (n + 1))) ω :=
    (hindC.comp (measurable_pi_apply (n + 1))).indicator (measurableSet_lt_returnSet hA n)
  have hmR (n : ℕ) : Measurable fun ω : ℕ → S ↦ (E n).indicator (fun w ↦ indC (w (n + 1))) ω :=
    (hindC.comp (measurable_pi_apply (n + 1))).indicator (hEm n)
  have hstep : ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < T ω}.indicator (fun ω ↦ κ (ω n) C) ω ∂P =
      ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < T ω}.indicator (fun ω ↦ indC (ω (n + 1))) ω ∂P := by
    rw [lintegral_tsum fun n ↦ (hm₁ n).aemeasurable, lintegral_tsum fun n ↦ (hm₂ n).aemeasurable]
    refine tsum_congr fun n ↦ by
      have hmarkov := Measure.markovChainLaw_inter_preimage_eval_add (Measure.dirac a) κ n 1
        (measurableSet_lt_returnSet_piLE hA n) hC
      rw [pow_one] at hmarkov
      rw [lintegral_indicator (measurableSet_lt_returnSet hA n), ← hmarkov,
        Set.inter_comm, ← Measure.restrict_apply (hD n), ← lintegral_indicator_one (hD n),
        ← lintegral_indicator (measurableSet_lt_returnSet hA n)]; rfl
  have hdirac : Measure.dirac a C = ∫⁻ ω, indC (ω 0) ∂P := by
    rw [← lintegral_indicator_one hC,
      ← markovChainLaw_map_eval_zero (ν := Measure.dirac a) (κ := κ),
      MeasureTheory.lintegral_map hindC (measurable_pi_apply 0)]
  have hexc : κ.excursionSetMeasure A a C =
      ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < T ω}.indicator (fun ω ↦ indC (ω n)) ω ∂P := by
    rw [← lintegral_indicator_one hC]; exact lintegral_excursionSetMeasure κ hA a hindC
  have hret : κ.firstReturnMeasure A a C =
      ∫⁻ ω, ∑' n : ℕ, (E n).indicator (fun ω ↦ indC (ω (n + 1))) ω ∂P := by
    rw [firstReturnMeasure_apply κ A a hC, lintegral_tsum fun n ↦ (hmR n).aemeasurable]
    refine tsum_congr fun n ↦ by
      rw [lintegral_indicator (hEm n)]
      change P (E n ∩ (fun w : ℕ → S ↦ w (n + 1)) ⁻¹' C) =
        ∫⁻ ω in E n, ((fun w : ℕ → S ↦ w (n + 1)) ⁻¹' C).indicator 1 ω ∂P
      rw [lintegral_indicator_one (hD n), Measure.restrict_apply (hD n), Set.inter_comm]
  have hm0 : Measurable (fun ω : ℕ → S ↦ indC (ω 0)) := hindC.comp (measurable_pi_apply 0)
  have hmR_sum : Measurable fun ω : ℕ → S ↦
      ∑' n : ℕ, (E n).indicator (fun w ↦ indC (w (n + 1))) ω := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun n _ ↦ hmR n
  rw [hstep, hdirac, hexc, hret, ← lintegral_add_left hm0, ← lintegral_add_left hmR_sum]
  refine lintegral_congr_ae ?_; filter_upwards [hae] with ω hωT
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hωT
  have : 1 ≤ M := WithTop.coe_le_coe.mp (hM.symm ▸ Function.start_le_hittingAfter ω A 1)
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  have hsum_eq (g : ℕ → (ℕ → S) → ℝ≥0∞) :
      (∑' n : ℕ, {w : ℕ → S | (n : WithTop ℕ) < T w}.indicator (g n) ω) =
        ∑ n ∈ Finset.range (m₀ + 1), g n ω := by
    rw [tsum_eq_sum (s := Finset.range (m₀ + 1)) fun n hn ↦ Set.indicator_of_notMem
      (fun hlt ↦ hn (Finset.mem_range.mpr (WithTop.coe_lt_coe.mp (hM ▸ hlt)))) _]
    exact Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem
      (by rw [Set.mem_ofPred_eq]; dsimp only [T]; rw [← hM]
          exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hn)) _
  have hret_pt : (∑' n : ℕ, (E n).indicator (fun w ↦ indC (w (n + 1))) ω) = indC (ω (m₀ + 1)) := by
    rw [tsum_eq_single m₀ fun n hn ↦ Set.indicator_of_notMem (fun (heq : T ω = ((n + 1 : ℕ) : _)) ↦
      hn (Nat.succ_injective (WithTop.coe_injective (heq.symm.trans hM.symm)))) _]
    exact Set.indicator_of_mem (show ω ∈ E m₀ from hM.symm) _
  rw [hsum_eq (fun n w ↦ indC (w (n + 1))), hsum_eq (fun n w ↦ indC (w n)), hret_pt,
    Finset.sum_range_succ, Finset.sum_range_succ']; ac_rfl

section FirstReturnKernel

variable [MeasurableSingletonClass S]

/-- The **induced first-return kernel** `κ.firstReturnKernel hA : Kernel A A` on a countable
subset `A : Set S`. -/
noncomputable def firstReturnKernel {A : Set S} (hA : A.Countable) : Kernel A A where
  toFun a := Measure.comap Subtype.val (κ.firstReturnMeasure A a.val)
  measurable' := by have : Countable A := hA.to_subtype; exact measurable_of_countable _

/-- Definitional expansion of `ProbabilityTheory.Kernel.firstReturnKernel`. -/
theorem firstReturnKernel_def {A : Set S} (hA : A.Countable) (a : A) :
    κ.firstReturnKernel hA a = Measure.comap Subtype.val (κ.firstReturnMeasure A a.val) := rfl

/-- Evaluates `firstReturnKernel` on any subset `s ⊆ A` via `firstReturnMeasure`. -/
@[simp, grind =]
theorem firstReturnKernel_apply {A : Set S} (hA : A.Countable) (a : A) (s : Set A) :
    κ.firstReturnKernel hA a s = κ.firstReturnMeasure A a.val (Subtype.val '' s) := by
  have : Countable A := hA.to_subtype
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t _ ↦ (hA.mono (Subtype.coe_image_subset A t)).measurableSet)
    (κ.firstReturnMeasure A a.val) s.to_countable.measurableSet

/-- Evaluates `firstReturnKernel` on a singleton `{b}` in `A`. -/
@[grind =]
theorem firstReturnKernel_apply_singleton {A : Set S} (hA : A.Countable) (a b : A) :
    κ.firstReturnKernel hA a {b} = κ.firstReturnMeasure A a.val {b.val} := by
  rw [firstReturnKernel_apply, Set.image_singleton]

/-- When `T_A^+ < ∞` a.s. from every `a ∈ A`, `κ.firstReturnKernel hA` is a Markov kernel. -/
theorem isMarkovKernel_firstReturnKernel {A : Set S} (hA : A.Countable)
    (hret : ∀ a ∈ A, ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) κ,
      Function.hittingAfter ω A 1 ≠ ⊤) : IsMarkovKernel (κ.firstReturnKernel hA) :=
  ⟨fun a ↦ ⟨by rw [firstReturnKernel_apply, Subtype.coe_image_univ]
               exact firstReturnMeasure_self_eq_one κ hA.measurableSet (hret a.val a.property)⟩⟩

private lemma markovChainLaw_inter_eq_zero_of_pow_eq_zero {a c b : S} {k n : ℕ} (hkn : k ≤ n)
    (hz : (κ ^ (n - k)) c {b} = 0) :
    markovChainLaw (Measure.dirac a) κ {ω | ω k = c ∧ ω n = b} = 0 := by
  have hAk : MeasurableSet ({w : Fin (k + 1) → S | w (Fin.last k) = c}) :=
    (measurableSet_singleton c).preimage (measurable_pi_apply (Fin.last k))
  have hEk : MeasurableSet ((fun ω : ℕ → S ↦ ω k) ⁻¹' {c}) :=
    (measurableSet_singleton c).preimage (measurable_pi_apply k)
  have hB : MeasurableSet ((fun z : ℕ → S ↦ z (n - k)) ⁻¹' {b}) :=
    (measurableSet_singleton b).preimage (measurable_pi_apply (n - k))
  have hset : {ω : ℕ → S | ω k = c ∧ ω n = b} =
      (shift S)^[k] ⁻¹' ((fun z : ℕ → S ↦ z (n - k)) ⁻¹' {b}) ∩
        (fun ω : ℕ → S ↦ ω k) ⁻¹' {c} :=
    Set.ext fun ω ↦ by simp [shift_iterate_apply, Nat.sub_add_cancel hkn, and_comm]
  rw [hset, ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate k)),
    ← Measure.map_apply (measurable_shift_iterate k) hB]
  change (Measure.map (shift S)^[k] ((markovChainLaw (Measure.dirac a) κ).restrict
    ((fun (ω : ℕ → S) (i : Fin (k + 1)) ↦ ω i.val) ⁻¹' {w | w (Fin.last k) = c})))
      {z : ℕ → S | z (n - k) = b} = 0
  rw [Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac a) κ k hAk,
    show (fun (ω : ℕ → S) (i : Fin (k + 1)) ↦ ω i.val) ⁻¹' {w | w (Fin.last k) = c} =
      (fun ω : ℕ → S ↦ ω k) ⁻¹' {c} from rfl,
    Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.bind_apply (measurableSet_singleton b) (κ ^ (n - k)).aemeasurable,
    MeasureTheory.lintegral_map ((κ ^ (n - k)).measurable_coe (measurableSet_singleton b))
      (measurable_pi_apply k),
    setLIntegral_congr_fun hEk fun ω (hω : ω k = c) ↦ by rw [hω, hz], lintegral_zero]

/-- If `κ` is irreducible with respect to `Measure.count`, then the induced first-return kernel
`κ.firstReturnKernel hA` on any countable subset `A : Set S` is also irreducible. -/
theorem isIrreducible_firstReturnKernel [κ.IsIrreducible Measure.count] {A : Set S}
    (hA : A.Countable) : (κ.firstReturnKernel hA).IsIrreducible Measure.count := by
  have : Countable A := hA.to_subtype
  set K : Kernel A A := κ.firstReturnKernel hA
  rw [isIrreducible_count_iff_forall_reaches]
  suffices hstep : ∀ n : ℕ, ∀ a b : A, 0 < (κ ^ n) a.val {b.val} → K.Reaches a b from
    fun a b ↦ let ⟨n, hn⟩ := exists_pos_pow_apply_singleton (κ := κ) a.val b.val; hstep n a b hn
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hn
    rcases eq_or_ne n 0 with rfl | hn0
    · have hab : a = b := Subtype.ext <| by_contra fun hne ↦ by
        simp [pow_zero, Kernel.one_def, Kernel.id_apply,
          Measure.dirac_apply' _ (measurableSet_singleton b.val), hne] at hn
      rw [hab]; exact Reaches.refl b
    · set P := markovChainLaw (Measure.dirac a.val) κ
      set T : (ℕ → S) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω A 1
      have hPpos : 0 < P {ω | ω n = b.val} := by
        simpa only [P, Measure.markovChainLaw_setOf_apply_eq_comp,
          Measure.dirac_bind (κ ^ n).measurable] using hn
      have hcov : {ω : ℕ → S | ω n = b.val} ⊆ ⋃ k ∈ Finset.Icc 1 n, ⋃ c : A,
            {ω | T ω = (k : WithTop ℕ) ∧ ω k = c.val ∧ ω n = b.val} := fun ω hω ↦ by
        have hle : T ω ≤ (n : WithTop ℕ) :=
          Function.hittingAfter_le_of_mem (Nat.one_le_iff_ne_zero.mpr hn0) (hω.symm ▸ b.property)
        have hfin : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hmem := Function.hittingAfter_mem_of_ne_top hfin
        rw [show (T ω).untopA = k by rw [← hk]; rfl] at hmem
        exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨WithTop.coe_le_coe.mp
          (hk.symm ▸ Function.start_le_hittingAfter ω A 1),
          WithTop.coe_le_coe.mp (hk.symm ▸ hle)⟩)
          (Set.mem_iUnion.mpr ⟨⟨ω k, hmem⟩, ⟨hk.symm, rfl, hω⟩⟩)
      have ⟨k, hk, c, hkc⟩ : ∃ k ∈ Finset.Icc 1 n, ∃ c : A,
          0 < P {ω | T ω = (k : WithTop ℕ) ∧ ω k = c.val ∧ ω n = b.val} := by
        by_contra hall; push Not at hall
        exact hPpos.ne' (measure_mono_null hcov ((measure_biUnion_null_iff
          (Finset.countable_toSet _)).mpr fun k hk ↦
            measure_iUnion_null fun c ↦ nonpos_iff_eq_zero.mp (hall k hk c)))
      obtain ⟨h1k, hkn⟩ := Finset.mem_Icc.mp hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      let S₁ : Set (ℕ → S) :=
          {ω | T ω = ((k' + 1 : ℕ) : WithTop ℕ) ∧ ω (k' + 1) = c.val ∧ ω n = b.val}
      have hKac : K.Reaches a c := reaches_of_pos <| by
        rw [firstReturnKernel_apply_singleton,
          firstReturnMeasure_apply κ A a.val (measurableSet_singleton c.val)]
        have hsub : S₁ ⊆ {ω | T ω = ((k' + 1 : ℕ) : WithTop ℕ) ∧ ω (k' + 1) ∈ ({c.val} : Set S)} :=
          fun _ hω ↦ ⟨hω.1, hω.2.1⟩
        exact lt_of_lt_of_le hkc ((measure_mono hsub).trans (le_tsum (f := fun m : ℕ ↦
          P {ω | T ω = ((m + 1 : ℕ) : WithTop ℕ) ∧ ω (m + 1) ∈ ({c.val} : Set S)}) k'))
      have hstep_pos : 0 < (κ ^ (n - (k' + 1))) c.val {b.val} := by_contra fun h0 ↦ hkc.not_ge <|
        (measure_mono (show S₁ ⊆ {ω | ω (k' + 1) = c.val ∧
            ω n = b.val} from fun _ hω ↦ hω.2)).trans_eq
          (markovChainLaw_inter_eq_zero_of_pow_eq_zero κ (a := a.val) hkn
            (nonpos_iff_eq_zero.mp (not_lt.mp h0)))
      exact hKac.trans (ih (n - (k' + 1)) (by omega) c b hstep_pos)

/-- **Foster's positive recurrence theorem (1953, extended nonnegative form).** For an irreducible
Markov kernel `κ`, finite nonempty `A ⊆ S`, `0 < ε < ∞`, and `V : S → ℝ≥0∞` satisfying
`ε + κ.transitionOp V x ≤ V x` outside `A` and `κ.transitionOp V a ≠ ∞` for all `a ∈ A`, every
state of `κ` is positive recurrent. (Note: `∀ x, V x ≠ ∞` is not needed here.) -/
theorem isPositiveRecurrent_of_foster [κ.IsIrreducible Measure.count] (A : Set S) (hA : A.Finite)
    (hAne : A.Nonempty) (ε : ℝ≥0∞) (hε0 : 0 < ε) (hε_top : ε ≠ ∞) (V : S → ℝ≥0∞)
    (hdrift : ∀ x ∉ A, ε + κ.transitionOp V x ≤ V x)
    (hbound : ∀ a ∈ A, κ.transitionOp V a ≠ ∞) (x₀ : S) :
    κ.IsPositiveRecurrent x₀ := by
  classical
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hA_meas : MeasurableSet A := hA.countable.measurableSet
  have hret_lt (a : S) (ha : a ∈ A) : κ.meanSetReturnTime A a < ∞ :=
    meanSetReturnTime_lt_top_of_foster κ hA_meas hε0 hε_top Measurable.of_discrete hdrift
      (hbound a ha)
  have hret_ae (a : S) (ha : a ∈ A) : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) κ,
      Function.hittingAfter ω A 1 ≠ ⊤ :=
    ae_hittingAfter_one_ne_top_of_meanSetReturnTime_ne_top κ hA_meas (hret_lt a ha).ne
  have : Finite A := hA.to_subtype; have : Nonempty A := hAne.to_subtype
  have : Fintype A := Fintype.ofFinite A
  let K : Kernel A A := κ.firstReturnKernel hA.countable
  have : IsMarkovKernel K := isMarkovKernel_firstReturnKernel κ hA.countable hret_ae
  have : K.IsIrreducible Measure.count := isIrreducible_firstReturnKernel κ hA.countable
  obtain ⟨ν, ⟨hν_prob, hν_inv⟩, -⟩ := existsUnique_invariant_probability K
  have : IsProbabilityMeasure ν := hν_prob
  let μ : Measure S := Measure.sum fun a : A ↦ ν {a} • κ.excursionSetMeasure A a.val
  have hμ_apply {C : Set S} (hC : MeasurableSet C) :
      μ C = ∑ a : A, ν {a} * κ.excursionSetMeasure A a.val C := by
    rw [Measure.sum_apply _ hC, tsum_fintype]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [hμ_apply MeasurableSet.univ]
    refine ENNReal.sum_lt_top.mpr fun a _ ↦ ?_
    rw [excursionSetMeasure_univ κ hA_meas a.val]
    exact ENNReal.mul_lt_top (measure_lt_top ν {a}) (hret_lt a.val a.property)⟩
  have hμ_A : μ A = 1 := by
    rw [hμ_apply hA_meas]
    simp_rw [excursionSetMeasure_apply_self κ hA_meas (Subtype.coe_prop _), mul_one]
    rw [show (∑ a : A, ν {a}) = ν Set.univ by rw [← Finset.coe_univ, ← sum_measure_singleton],
      measure_univ]
  have hμ_inv : κ.Invariant μ := by
    rw [Invariant]; refine Measure.ext_of_singleton fun y ↦ ?_
    have hy := measurableSet_singleton y
    have hbind : (κ ∘ₘ μ) {y} = ∑ a : A, ν {a} * (κ ∘ₘ κ.excursionSetMeasure A a.val) {y} := by
      rw [Measure.bind_apply hy κ.aemeasurable, lintegral_sum_measure, tsum_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [lintegral_smul_measure, smul_eq_mul, Measure.bind_apply hy κ.aemeasurable]
    let νS : ℝ≥0∞ := ∑ a : A, ν {a} * Measure.dirac a.val {y}
    have hνS_eq : νS = ∑ a : A, ν {a} * κ.firstReturnMeasure A a.val {y} := by
      by_cases hyA : y ∈ A
      · have hi := (invariant_iff_singleton.mp hν_inv) ⟨y, hyA⟩; rw [tsum_fintype] at hi
        simp only [K, firstReturnKernel_apply_singleton] at hi
        rw [hi]; refine (Finset.sum_eq_single ⟨y, hyA⟩ (fun a _ hne ↦ ?_) (by simp)).trans (by simp)
        have hne' : a.val ≠ y := mt (fun h ↦ Subtype.ext h) hne
        simp [Measure.dirac_apply' _ hy, hne']
      · have h0 (a : A) : κ.firstReturnMeasure A a.val {y} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hyA)
            (firstReturnMeasure_compl κ hA_meas a.val)
        have h1 (a : A) : a.val ≠ y := fun h ↦ hyA (h ▸ a.property)
        simp [νS, h0, Measure.dirac_apply' _ hy, h1]
    have htele : νS + (κ ∘ₘ μ) {y} = νS + μ {y} := by
      rw [hbind, hμ_apply hy]; conv_rhs => rw [hνS_eq]
      simp only [νS, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_congr rfl fun a _ ↦ congrArg (ν {a} * ·) <| by
        simpa only [add_apply] using congrArg (fun m : Measure S ↦ m {y})
          (dirac_add_comp_excursionSetMeasure_eq κ hA_meas (hret_ae a.val a.property))
    exact (ENNReal.add_right_inj (ENNReal.sum_lt_top.mpr fun a _ ↦
      ENNReal.mul_lt_top (measure_lt_top ν {a}) (measure_lt_top _ _)).ne).mp htele
  have hμ_ne : μ Set.univ ≠ 0 := fun h0 ↦ by
    have : μ A ≤ 0 := h0 ▸ measure_mono (Set.subset_univ A); simp [hμ_A] at this
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_ne (measure_ne_top μ Set.univ)]⟩
  exact (show κ.Invariant ((μ Set.univ)⁻¹ • μ) by
    rw [Invariant, Measure.comp_smul, hμ_inv.def]).isPositiveRecurrent x₀

/-- **Existence and uniqueness of the invariant probability measure via Foster's criterion.** -/
theorem existsUnique_invariant_probabilityMeasure_of_foster [κ.IsIrreducible Measure.count]
    (A : Set S) (hA : A.Finite) (hAne : A.Nonempty) (ε : ℝ≥0∞) (hε0 : 0 < ε) (hε_top : ε ≠ ∞)
    (V : S → ℝ≥0∞) (hdrift : ∀ x ∉ A, ε + κ.transitionOp V x ≤ V x)
    (hbound : ∀ a ∈ A, κ.transitionOp V a ≠ ∞) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π :=
  let ⟨a, haA⟩ := hAne
  (isPositiveRecurrent_of_foster κ A hA ⟨a, haA⟩ ε hε0 hε_top V hdrift hbound a)
    |>.existsUnique_invariant_probability

/-- **Foster's positive recurrence theorem (real-valued nonnegative Lyapunov function).** -/
theorem isPositiveRecurrent_of_foster_real [κ.IsIrreducible Measure.count] (A : Set S)
    (hA : A.Finite) (hAne : A.Nonempty) (ε : ℝ) (hε : 0 < ε) (V : S → ℝ) (hnonneg : ∀ x, 0 ≤ V x)
    (hdrift : ∀ x ∉ A,
      Summable (fun y ↦ (κ x).real {y} * V y) ∧ ε + ∑' y, (κ x).real {y} * V y ≤ V x)
    (hbound : ∀ a ∈ A, Summable (fun y ↦ (κ a).real {y} * V y)) (x₀ : S) :
    κ.IsPositiveRecurrent x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hP_eq (x : S) (hs : Summable fun y ↦ (κ x).real {y} * V y) :
      κ.transitionOp (fun y ↦ ENNReal.ofReal (V y)) x =
        ENNReal.ofReal (∑' y, (κ x).real {y} * V y) := by
    rw [transitionOp_apply, lintegral_countable', ← tsum_mul_ofReal_eq (κ x) hnonneg hs]
    exact tsum_congr fun _ ↦ mul_comm _ _
  refine isPositiveRecurrent_of_foster κ A hA hAne (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top (fun x ↦ ENNReal.ofReal (V x))
    (fun x hx ↦ ?_) (fun a ha ↦ by rw [hP_eq a (hbound a ha)]; exact ENNReal.ofReal_ne_top) x₀
  obtain ⟨hsumm, hle⟩ := hdrift x hx
  have hnn : 0 ≤ ∑' y, (κ x).real {y} * V y :=
    tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hnonneg y)
  rw [hP_eq x hsumm, ← ENNReal.ofReal_add hε.le hnn]; exact ENNReal.ofReal_le_ofReal hle

/-- **Existence and uniqueness of the invariant probability measure (real-valued Foster).** -/
theorem existsUnique_invariant_probabilityMeasure_of_foster_real [κ.IsIrreducible Measure.count]
    (A : Set S) (hA : A.Finite) (hAne : A.Nonempty) (ε : ℝ) (hε : 0 < ε) (V : S → ℝ)
    (hnonneg : ∀ x, 0 ≤ V x) (hdrift : ∀ x ∉ A,
      Summable (fun y ↦ (κ x).real {y} * V y) ∧ ε + ∑' y, (κ x).real {y} * V y ≤ V x)
    (hbound : ∀ a ∈ A, Summable (fun y ↦ (κ a).real {y} * V y)) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π :=
  let ⟨a, haA⟩ := hAne
  (isPositiveRecurrent_of_foster_real κ A hA ⟨a, haA⟩ ε hε V hnonneg hdrift hbound a)
    |>.existsUnique_invariant_probability

/-- **Foster's positive recurrence theorem (bounded-below real Lyapunov function).** -/
theorem isPositiveRecurrent_of_foster_bddBelow [κ.IsIrreducible Measure.count] (A : Set S)
    (hA : A.Finite) (hAne : A.Nonempty) (ε : ℝ) (hε : 0 < ε) (V : S → ℝ) (c : ℝ)
    (hbdd : ∀ x, c ≤ V x) (hdrift : ∀ x ∉ A,
      Summable (fun y ↦ (κ x).real {y} * V y) ∧ ε + ∑' y, (κ x).real {y} * V y ≤ V x)
    (hbound : ∀ a ∈ A, Summable (fun y ↦ (κ a).real {y} * V y)) (x₀ : S) :
    κ.IsPositiveRecurrent x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hprob (x : S) : Summable (fun y : S ↦ (κ x).real {y}) ∧ ∑' y : S, (κ x).real {y} = 1 := by
    have h1 : ∑' y : S, κ x {y} = 1 := by
      simpa only [Set.indicator_univ, measure_univ] using
        Measure.tsum_indicator_apply_singleton (κ x) Set.univ MeasurableSet.univ
    have hs := ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
    refine ⟨hs, ENNReal.ofReal_eq_one.mp <| by
      rw [ENNReal.ofReal_tsum_of_nonneg (f := fun y ↦ (κ x).real {y})
        (fun _ ↦ ENNReal.toReal_nonneg) hs]
      exact (tsum_congr fun y ↦ by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (κ x) {y})]).trans h1⟩
  refine isPositiveRecurrent_of_foster_real κ A hA hAne ε hε (fun x ↦ V x - c)
    (fun x ↦ sub_nonneg.mpr (hbdd x)) (fun x hx ↦ ?_)
    (fun a ha ↦ by simp_rw [mul_sub]; exact (hbound a ha).sub ((hprob a).1.mul_right c)) x₀
  obtain ⟨hsumm, hle⟩ := hdrift x hx; obtain ⟨hsp, hp1⟩ := hprob x; simp_rw [mul_sub]
  refine ⟨hsumm.sub (hsp.mul_right c), ?_⟩
  rw [hsumm.tsum_sub (hsp.mul_right c), tsum_mul_right, hp1, one_mul]; linarith

end FirstReturnKernel

end FirstReturnAndFoster

/-! ### 4. Invariant-measure expectation identity and drift obstruction -/

section InvariantExpectation

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S)

private lemma integrable_comp_const {E : Type*} [NormedAddCommGroup E]
    {π : Measure S} (hπ : κ.Invariant π) {g : S → E}
    (hg : Integrable g π) : Integrable g ((κ ∘ₖ Kernel.const Unit π) ()) := by
  rwa [← Measure.comp_eq_comp_const_apply, hπ.def]

private lemma integrable_integral_of_invariant {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {π : Measure S}
    (hπ : κ.Invariant π) {g : S → E} (hg : Integrable g π) :
    Integrable (fun x ↦ ∫ y, g y ∂κ x) π := by
  simpa only [Kernel.const_apply] using (integrable_comp_const κ hπ hg).integral_comp

/-- **Zero mean drift under an invariant measure:** `∫ x, ((∫ y, g y ∂κ x) - g x) ∂π = 0`. -/
theorem integral_sub_eq_zero_of_invariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {π : Measure S} (hπ : κ.Invariant π) {g : S → E}
    (hg : Integrable g π) : ∫ x, ((∫ y, g y ∂κ x) - g x) ∂π = 0 := by
  rw [integral_sub (integrable_integral_of_invariant κ hπ hg) hg,
    hπ.integral_integral hg, sub_self]

/-- **Zero mean drift for measurable bounded real test functions.** -/
theorem integral_sub_eq_zero_of_invariant_of_bdd {π : Measure S}
    [IsFiniteMeasure π] (hπ : κ.Invariant π) {g : S → ℝ} (hg : Measurable g) {C : ℝ}
    (hbdd : ∀ x, |g x| ≤ C) : ∫ x, ((∫ y, g y ∂κ x) - g x) ∂π = 0 :=
  integral_sub_eq_zero_of_invariant κ hπ
    (Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall hbdd))

/-- **Countable `tsum` form of zero mean drift under a finite invariant measure.** -/
theorem tsum_sub_eq_zero_of_invariant [Countable S] [MeasurableSingletonClass S] [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) {g : S → ℝ} {C : ℝ}
    (hbdd : ∀ x, |g x| ≤ C) :
    Summable (fun x ↦ (π {x}).toReal * ((∑' y, (κ x {y}).toReal * g y) - g x)) ∧
      ∑' x, (π {x}).toReal * ((∑' y, (κ x {y}).toReal * g y) - g x) = 0 := by
  have hint_eq (μ : Measure S) [IsFiniteMeasure μ] (f : S → ℝ) :
      (∫ y, f y ∂μ) = ∑' y, (μ {y}).toReal * f y := by
    have hμ_eq : μ = Measure.sum fun y : S ↦ μ {y} • Measure.dirac y := by
      ext s hs; rw [Measure.sum_apply _ hs, ← Measure.tsum_indicator_apply_singleton μ s hs]
      exact tsum_congr fun y ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]; by_cases hy : y ∈ s <;> simp [hy]
    conv_lhs => rw [hμ_eq]
    exact integral_sum_dirac (E := ℝ) (x := id) (fun y ↦ measure_ne_top μ {y})
  have hinner (x : S) : (∫ y, g y ∂κ x) = ∑' y, (κ x {y}).toReal * g y := hint_eq (κ x) g
  have hdrift_bdd (x : S) : |(∫ y, g y ∂κ x) - g x| ≤ 2 * C := by
    have h1 : |∫ y, g y ∂κ x| ≤ C := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_one] using norm_integral_le_of_norm_le_const
        (μ := κ x) (f := g) (C := C) (Filter.Eventually.of_forall hbdd)
    linarith [abs_sub (∫ y, g y ∂κ x) (g x), hbdd x]
  have htot_π : ∑' x : S, π {x} ≠ ∞ := by
    have h := Measure.tsum_indicator_apply_singleton π Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at h; rw [h]; exact measure_ne_top π Set.univ
  refine ⟨Summable.of_norm_bounded (g := fun x ↦ (π {x}).toReal * (2 * C))
    ((ENNReal.summable_toReal htot_π).mul_right (2 * C)) fun x ↦ ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← hinner x]
    exact mul_le_mul_of_nonneg_left (hdrift_bdd x) ENNReal.toReal_nonneg
  · have h0 := integral_sub_eq_zero_of_invariant_of_bdd κ hπ Measurable.of_discrete hbdd
    rw [hint_eq π (fun x ↦ (∫ y, g y ∂κ x) - g x)] at h0; simpa only [hinner] using h0

/-- **Drift equality a.e. under an invariant measure.** -/
theorem ae_integral_eq_of_le_of_invariant {π : Measure S}
    (hπ : κ.Invariant π) {g : S → ℝ} (hg : Integrable g π) (hdrift : ∀ x, g x ≤ ∫ y, g y ∂κ x) :
    ∀ᵐ x ∂π, (∫ y, g y ∂κ x) = g x := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hdrift x))
    ((integrable_integral_of_invariant κ hπ hg).sub hg)).mp
    (integral_sub_eq_zero_of_invariant κ hπ hg)
  filter_upwards [hae] with x hx; exact sub_eq_zero.mp hx

/-- **Drift obstruction to stationarity.** If a `π`-integrable `g : S → ℝ` has strictly positive
drift everywhere for a probability measure `π`, then `¬ κ.Invariant π`. -/
theorem not_invariant_of_pos_drift {π : Measure S} [IsProbabilityMeasure π]
    {g : S → ℝ} (hg : Integrable g π) (hpos : ∀ x, g x < ∫ y, g y ∂κ x) : ¬ κ.Invariant π :=
  fun hπ ↦ by
    have hbot : ∀ᵐ x ∂π, False := by
      filter_upwards [ae_integral_eq_of_le_of_invariant κ hπ hg (fun x ↦ (hpos x).le)] with x hx
      exact (hpos x).ne' hx
    simp [ae_iff] at hbot

end InvariantExpectation

/-! ### 5. `[Nontrivial]` infinite-state positive witness and sharpness witness -/

section Witnesses

/-- The **reflected nearest-neighbor walk on `ℕ`** with upward step probability `p : unitInterval`:
`0 ↦ δ₁`, `n + 1 ↦ p δ_{n+2} + (1 - p) δ_n`. -/
noncomputable def reflectedNatWalk (p : unitInterval) : Kernel ℕ ℕ where
  toFun
    | 0 => Measure.dirac 1
    | n + 1 => ENNReal.ofReal (p : ℝ) • Measure.dirac (n + 2) +
        ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac n
  measurable' := measurable_of_countable _

/-- From `0`, `reflectedNatWalk p` reflects deterministically to `1`. -/
@[simp, grind =]
theorem reflectedNatWalk_zero (p : unitInterval) : reflectedNatWalk p 0 = Measure.dirac 1 := rfl

/-- From `n + 1`, `reflectedNatWalk p` jumps up to `n + 2` with prob. `p` and down to `n`. -/
@[simp, grind =]
theorem reflectedNatWalk_succ (p : unitInterval) (n : ℕ) :
    reflectedNatWalk p (n + 1) = ENNReal.ofReal (p : ℝ) • Measure.dirac (n + 2) +
      ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac n := rfl

/-- `reflectedNatWalk p` is a Markov kernel for every `p : unitInterval`. -/
instance instIsMarkovKernelReflectedNatWalk (p : unitInterval) :
    IsMarkovKernel (reflectedNatWalk p) :=
  ⟨fun n ↦ ⟨by cases n with
    | zero => simp
    | succ n =>
      simp only [reflectedNatWalk_succ, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add p.property.1
          (sub_nonneg.mpr p.property.2), add_sub_cancel, ENNReal.ofReal_one]⟩⟩

/-- For `0 < (p : ℝ) < 1`, `reflectedNatWalk p` is irreducible on `ℕ`. -/
theorem isIrreducible_reflectedNatWalk (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (reflectedNatWalk p).IsIrreducible Measure.count := by
  rw [isIrreducible_count_iff_forall_reaches]
  have hup (n : ℕ) : (reflectedNatWalk p).Reaches n (n + 1) := reaches_of_pos <| by
    cases n with
    | zero => simp
    | succ n =>
      rw [reflectedNatWalk_succ, add_apply]
      exact lt_of_lt_of_le (by simp [ENNReal.ofReal_pos.mpr hp0]) le_self_add
  have hdown (n : ℕ) : (reflectedNatWalk p).Reaches (n + 1) n := reaches_of_pos <| by
    rw [reflectedNatWalk_succ, add_apply]
    exact lt_of_lt_of_le (by simp [ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)]) le_add_self
  intro a b; rcases le_total a b with hab | hba
  · induction b, hab using Nat.le_induction with
    | base => exact Reaches.refl a | succ k _ ih => exact ih.trans (hup k)
  · induction a, hba using Nat.le_induction with
    | base => exact Reaches.refl b | succ k _ ih => exact (hdown k).trans ih

/-- **Positive `[Nontrivial]` infinite-state application of Foster's theorem:** for `0 < p < 1/2`,
every state of `reflectedNatWalk p` is positive recurrent, there exists a unique invariant
probability measure, and `meanSetHittingTime {0} n ≤ n / (1 - 2p)`. -/
theorem isPositiveRecurrent_reflectedNatWalk_of_foster (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp_half : (p : ℝ) < 1 / 2) :
    (∀ n : ℕ, (reflectedNatWalk p).IsPositiveRecurrent n) ∧
      (∃! π : Measure ℕ, IsProbabilityMeasure π ∧ (reflectedNatWalk p).Invariant π) ∧
      ∀ n : ℕ, (reflectedNatWalk p).meanSetHittingTime {0} n ≤
        (n : ℝ≥0∞) / ENNReal.ofReal (1 - 2 * (p : ℝ)) := by
  have := isIrreducible_reflectedNatWalk p hp0 (by linarith)
  set ε : ℝ≥0∞ := ENNReal.ofReal (1 - 2 * (p : ℝ))
  have hε0 : 0 < ε := ENNReal.ofReal_pos.mpr (by linarith)
  have hdrift (n : ℕ) (hn : n ∉ ({0} : Set ℕ)) :
      ε + (reflectedNatWalk p).transitionOp (fun k : ℕ ↦ (k : ℝ≥0∞)) n ≤ (n : ℝ≥0∞) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn : n ≠ 0)
    rw [transitionOp_apply, reflectedNatWalk_succ, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]
    simp_rw [← ENNReal.ofReal_natCast]
    have hq : 0 ≤ (1 - (p : ℝ)) * (m : ℝ) :=
        mul_nonneg (sub_nonneg.mpr p.property.2) (Nat.cast_nonneg _)
    rw [← ENNReal.ofReal_mul p.property.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.property.2),
      ← ENNReal.ofReal_add (by positivity) hq,
      ← ENNReal.ofReal_add (by linarith) (add_nonneg (by positivity) hq)]
    exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  have hbound (a : ℕ) (ha : a ∈ ({0} : Set ℕ)) :
      (reflectedNatWalk p).transitionOp (fun k : ℕ ↦ (k : ℝ≥0∞)) a ≠ ∞ := by
    rw [Set.mem_singleton_iff.mp ha, transitionOp_apply, reflectedNatWalk_zero, lintegral_dirac]
    exact ENNReal.natCast_ne_top 1
  have hpos := isPositiveRecurrent_of_foster (reflectedNatWalk p) {0} (Set.finite_singleton 0)
    (Set.singleton_nonempty 0) ε hε0 ENNReal.ofReal_ne_top (fun k ↦ (k : ℝ≥0∞)) hdrift hbound
  exact ⟨hpos, (hpos 0).existsUnique_invariant_probability,
    meanSetHittingTime_le_of_foster (reflectedNatWalk p) (measurableSet_singleton 0)
      hε0 ENNReal.ofReal_ne_top Measurable.of_discrete hdrift⟩

/-- **Concrete `[Nontrivial]` infinite-state positive witness (`p = 1/3`).** -/
theorem exists_infinite_isPositiveRecurrent_of_foster :
    Infinite ℕ ∧ Nontrivial ℕ ∧
      (∀ n : ℕ, (reflectedNatWalk ⟨1 / 3, by constructor <;> norm_num⟩).IsPositiveRecurrent n) ∧
      ∀ n : ℕ, (reflectedNatWalk ⟨1 / 3, by constructor <;> norm_num⟩).meanSetHittingTime {0} n ≤
        3 * (n : ℝ≥0∞) := by
  let p : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
  have h := isPositiveRecurrent_reflectedNatWalk_of_foster p (by norm_num [p]) (by norm_num [p])
  refine ⟨inferInstance, inferInstance, h.1, fun n ↦ (h.2.2 n).trans_eq ?_⟩
  rw [show ENNReal.ofReal (1 - 2 * (p : ℝ)) = (3 : ℝ≥0∞)⁻¹ by
    rw [show (1 : ℝ) - 2 * (p : ℝ) = (3 : ℝ)⁻¹ by norm_num [p],
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
    div_eq_mul_inv, inv_inv, mul_comm]

/-- **Sharpness witness (`ε = 0` cannot be dropped):** `integerWalk (1/2)` on `ℤ` is irreducible
and recurrent with coercive `V k = |k|` and zero drift outside `{0}`, yet not positive recurrent. -/
theorem exists_zero_drift_recurrent_not_isPositiveRecurrent_integerWalk :
    ∃ (κ : Kernel ℤ ℤ) (_ : IsMarkovKernel κ) (_ : κ.IsIrreducible Measure.count) (V : ℤ → ℝ≥0∞),
      (∀ k, V k ≠ ∞) ∧ (∀ k ∉ ({0} : Set ℤ), κ.transitionOp V k ≤ V k) ∧
      (κ.transitionOp V 0 ≠ ∞) ∧ (∀ k, κ.IsRecurrent k) ∧ (∀ k, ¬ κ.IsPositiveRecurrent k) := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hirr := (integerWalk_isIrreducible_iff p).2 ⟨by norm_num [p], by norm_num [p]⟩
  let V : ℤ → ℝ≥0∞ := fun k ↦ (k.natAbs : ℝ≥0∞)
  have hstep (k : ℤ) : (integerWalk p).transitionOp V k =
      (1 / 2 : ℝ≥0∞) * ((k + 1).natAbs : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * ((k - 1).natAbs : ℝ≥0∞) := by
    rw [transitionOp_apply, integerWalk_apply, bernoulliMeasure_def, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    have hq (q : unitInterval) (hq : (q : ℝ) = 1 / 2) : (unitInterval.toNNReal q : ℝ≥0∞) = 1 / 2 :=
      (congrArg ENNReal.ofNNReal (show unitInterval.toNNReal q = (1 / 2 : NNReal) from
        NNReal.eq (by simpa using hq))).trans (by simp)
    simp only [V, hq p rfl, hq (unitInterval.symm p) (by norm_num [p])]
  refine ⟨integerWalk p, inferInstance, hirr, V, fun _ ↦ ENNReal.natCast_ne_top _, ?_, ?_,
    isRecurrent_symmetric_integerWalk_of_lyapunov, integerWalk_not_isPositiveRecurrent p⟩
  · intro k hk; have : k ≠ 0 := by simpa using hk
    rw [hstep k, ← mul_add, show ((k + 1).natAbs : ℝ≥0∞) + ((k - 1).natAbs : ℝ≥0∞) =
        2 * (k.natAbs : ℝ≥0∞) by exact_mod_cast (by omega : (k + 1).natAbs + (k - 1).natAbs =
          2 * k.natAbs),
      ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
  · rw [hstep 0]; exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num)
      (ENNReal.natCast_ne_top _), ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)⟩

end Witnesses

end ProbabilityTheory.Kernel
