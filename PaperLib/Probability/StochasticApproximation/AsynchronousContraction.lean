module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalExpectation

/-!
# Tsitsiklis–Singh Asynchronous Contractive Stochastic Approximation

This module develops adapted random Robbins–Monro step-size schedules, conditional and
independent Bernoulli thinning, scalar linear martingale-noise accumulators, and the
Tsitsiklis–Singh almost-sure convergence theorem for asynchronous sup-norm contractive
stochastic approximation under standard Lean axioms (Tsitsiklis, *Machine Learning* 16,
1994, pp. 185–202; Bertsekas and Tsitsiklis, *Neuro-Dynamic Programming*, Athena Scientific,
1996, Section 4.3; Singh, Jaakkola, Littman, and Szepesvári, *Machine Learning* 38, 2000,
pp. 287–308).

## Main declarations

* `ProbabilityTheory.natShiftFiltration`, `ProbabilityTheory.IsAdaptedRobbinsMonro`:
  discrete filtration shift and adapted `[0, 1]`-valued random Robbins–Monro step-size
  schedules, with deterministic embedding `IsRobbinsMonroStepSize.isAdaptedRobbinsMonro`.
* `ProbabilityTheory.IsAdaptedRobbinsMonro.two_mul_sub_sq`,
  `ProbabilityTheory.IsAdaptedRobbinsMonro.mul_condExp_ge`,
  `ProbabilityTheory.ae_not_summable_and_summable_sq_mul_of_indep`,
  `ProbabilityTheory.ae_not_summable_and_summable_sq_mul_bernoulli_half`:
  closure under `α ↦ 2 α - α²`, conditional martingale thinning, and independent `[0, 1]` /
  fair-Bernoulli thinning.
* `ProbabilityTheory.ae_tendsto_zero_noise_accumulator_on_event`,
  `ProbabilityTheory.IsAdaptedRobbinsMonro.ae_tendsto_zero_noise_accumulator`,
  `ProbabilityTheory.IsAdaptedRobbinsMonro.ae_tendsto_zero_noise_accumulator_of_zero`:
  almost-sure convergence to zero of `W_{n+1} = (1 - α_n) W_n + α_n ξ_n`.
* `ProbabilityTheory.tendsto_zero_asynchronous_contraction`,
  `ProbabilityTheory.tendsto_zero_asynchronous_contraction_apply`,
  `ProbabilityTheory.IsAsyncContraction`, `ProbabilityTheory.isAsyncContraction_def`,
  `ProbabilityTheory.isAsyncContraction_iff`,
  `ProbabilityTheory.tendsto_zero_ae_of_async_contraction`,
  `ProbabilityTheory.tendsto_norm_zero_ae_of_async_contraction`,
  `ProbabilityTheory.IsAsyncContraction.ae_tendsto_zero`,
  `ProbabilityTheory.IsAsyncContraction.ae_tendsto_norm_zero`:
  Tsitsiklis–Singh asynchronous sup-norm contractive stochastic approximation theorem and
  predicate bundle forms.
* `ProbabilityTheory.exists_noncontractive_kappa_one_not_tendsto_zero`,
  `ProbabilityTheory.exists_summable_stepSize_contraction_not_tendsto_zero`:
  hypothesis-sharpness witnesses.

## References

* Leif Döring, Benedikt Wille, Maximilian Birr, Mihail Bîrsan, Martin Slowik, *ADDQ: Adaptive
  Distributional Double Q-Learning*, arXiv:2506.19478 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Adapted random Robbins–Monro step-size schedules and closure properties -/

/-- Discrete forward shift of a `ℕ`-indexed filtration by `d` steps:
`(natShiftFiltration ℱ d) n = ℱ (n + d)`. -/
@[expose] def natShiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (d : ℕ) : Filtration ℕ mΩ where
  seq n := ℱ (n + d)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_right hij d)
  le' n := ℱ.le (n + d)

lemma natShiftFiltration_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (d : ℕ) :
    natShiftFiltration ℱ d =
      ⟨fun n ↦ ℱ (n + d), fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_right hij d),
        fun n ↦ ℱ.le (n + d)⟩ := rfl

@[simp, grind =]
lemma natShiftFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (d n : ℕ) : natShiftFiltration ℱ d n = ℱ (n + d) := rfl

/-- An adapted random Robbins–Monro step-size schedule `α : ℕ → Ω → ℝ` with respect to
`ℱ` and `μ` is strongly adapted to `ℱ`, takes values in `[0, 1]` everywhere, has
almost-surely divergent sum, and has almost-surely summable squares. -/
@[expose] def IsAdaptedRobbinsMonro {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (α : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop :=
  StronglyAdapted ℱ α ∧ (∀ n ω, 0 ≤ α n ω ∧ α n ω ≤ 1) ∧
    (∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω)) ∧
    (∀ᵐ ω ∂μ, Summable (fun n ↦ (α n ω) ^ 2))

lemma isAdaptedRobbinsMonro_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (α : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) :
    IsAdaptedRobbinsMonro α ℱ μ =
      (StronglyAdapted ℱ α ∧ (∀ n ω, 0 ≤ α n ω ∧ α n ω ≤ 1) ∧
        (∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω)) ∧
        (∀ᵐ ω ∂μ, Summable (fun n ↦ (α n ω) ^ 2))) := rfl

lemma isAdaptedRobbinsMonro_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {α : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} :
    IsAdaptedRobbinsMonro α ℱ μ ↔
      StronglyAdapted ℱ α ∧ (∀ n ω, 0 ≤ α n ω ∧ α n ω ≤ 1) ∧
        (∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω)) ∧
        (∀ᵐ ω ∂μ, Summable (fun n ↦ (α n ω) ^ 2)) := Iff.rfl

section AdaptedRobbinsMonroAPI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {α : ℕ → Ω → ℝ}
  {ℱ 𝒢 : Filtration ℕ mΩ} {μ : Measure Ω}

/-- An adapted Robbins–Monro schedule is strongly adapted to `ℱ`. -/
lemma IsAdaptedRobbinsMonro.stronglyAdapted (hα : IsAdaptedRobbinsMonro α ℱ μ) :
    StronglyAdapted ℱ α := hα.1

/-- Every step size in an adapted Robbins–Monro schedule is nonnegative. -/
lemma IsAdaptedRobbinsMonro.nonneg (hα : IsAdaptedRobbinsMonro α ℱ μ) (n : ℕ) (ω : Ω) :
    0 ≤ α n ω := (hα.2.1 n ω).1

/-- Every step size in an adapted Robbins–Monro schedule is at most `1`. -/
lemma IsAdaptedRobbinsMonro.le_one (hα : IsAdaptedRobbinsMonro α ℱ μ) (n : ℕ) (ω : Ω) :
    α n ω ≤ 1 := (hα.2.1 n ω).2

/-- Almost every sample path of an adapted Robbins–Monro schedule has divergent sum. -/
lemma IsAdaptedRobbinsMonro.ae_not_summable (hα : IsAdaptedRobbinsMonro α ℱ μ) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω) := hα.2.2.1

/-- Almost every sample path of an adapted Robbins–Monro schedule is square-summable. -/
lemma IsAdaptedRobbinsMonro.ae_summable_sq (hα : IsAdaptedRobbinsMonro α ℱ μ) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ (α n ω) ^ 2) := hα.2.2.2

/-- Almost every sample path of an adapted Robbins–Monro schedule converges to `0`. -/
theorem IsAdaptedRobbinsMonro.ae_tendsto_zero (hα : IsAdaptedRobbinsMonro α ℱ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ α n ω) atTop (𝓝 0) := by
  filter_upwards [hα.ae_summable_sq] with ω hsq
  have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq.tendsto_atTop_zero
  rw [Real.sqrt_zero] at h0; exact h0.congr fun n ↦ Real.sqrt_sq (hα.nonneg n ω)

/-- Enlarging the filtration preserves `ProbabilityTheory.IsAdaptedRobbinsMonro`. -/
theorem IsAdaptedRobbinsMonro.mono_filtration (hα : IsAdaptedRobbinsMonro α ℱ μ)
    (hℱ : ℱ ≤ 𝒢) : IsAdaptedRobbinsMonro α 𝒢 μ :=
  ⟨fun n ↦ (hα.stronglyAdapted n).mono (hℱ n), hα.2.1, hα.ae_not_summable,
    hα.ae_summable_sq⟩

/-- Any deterministic Robbins–Monro step-size sequence bounded above by `1` embeds as an
adapted random Robbins–Monro schedule for every filtration and measure. -/
theorem IsRobbinsMonroStepSize.isAdaptedRobbinsMonro {a : ℕ → ℝ}
    (ha : IsRobbinsMonroStepSize a) (ha1 : ∀ n, a n ≤ 1)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) :
    IsAdaptedRobbinsMonro (fun n _ ↦ a n) ℱ μ :=
  ⟨fun _ ↦ stronglyMeasurable_const, fun n _ ↦ ⟨ha.nonneg n, ha1 n⟩,
    ae_of_all μ fun _ ↦ ha.not_summable, ae_of_all μ fun _ ↦ ha.summable_sq⟩

/-- **Quadratic step-size transform**: if `α` is an adapted Robbins–Monro schedule, then
`n, ω ↦ 2 * α n ω - (α n ω) ^ 2` is also an adapted Robbins–Monro schedule. -/
theorem IsAdaptedRobbinsMonro.two_mul_sub_sq (hα : IsAdaptedRobbinsMonro α ℱ μ) :
    IsAdaptedRobbinsMonro (fun n ω ↦ 2 * α n ω - (α n ω) ^ 2) ℱ μ := by
  refine ⟨fun n ↦ ((hα.stronglyAdapted n).const_mul 2).sub ((hα.stronglyAdapted n).pow 2),
    fun n ω ↦ ⟨by nlinarith [hα.nonneg n ω, hα.le_one n ω],
      by nlinarith [sq_nonneg (1 - α n ω)]⟩, ?_, ?_⟩
  · filter_upwards [hα.ae_not_summable] with ω hns hsum
    exact hns (Summable.of_nonneg_of_le (fun n ↦ hα.nonneg n ω)
      (fun n ↦ by nlinarith [hα.nonneg n ω, hα.le_one n ω]) hsum)
  · filter_upwards [hα.ae_summable_sq] with ω hsq
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hsq.mul_left 4)
    have hnn : 0 ≤ α n ω := hα.nonneg n ω
    calc (2 * α n ω - α n ω ^ 2) ^ 2
        = 4 * α n ω ^ 2 - α n ω ^ 2 * (α n ω * (4 - α n ω)) := by ring
      _ ≤ 4 * α n ω ^ 2 := sub_le_self _
          (mul_nonneg (sq_nonneg _) (mul_nonneg hnn (by linarith [hα.le_one n ω])))

/-- **Conditional martingale thinning**: on a finite measure space, if `α` is an adapted
Robbins–Monro schedule and `Y : ℕ → Ω → ℝ` is `[0, 1]`-valued, `ℱ (n + 1)`-measurable,
and `p ≤ᵐ[μ] μ[Y n | ℱ n]` uniformly (`p > 0`), then `n, ω ↦ α n ω * Y n ω` is an
adapted Robbins–Monro schedule with respect to `natShiftFiltration ℱ 1`. -/
theorem IsAdaptedRobbinsMonro.mul_condExp_ge [IsFiniteMeasure μ]
    (hα : IsAdaptedRobbinsMonro α ℱ μ) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y n))
    (hY_bdd : ∀ n ω, 0 ≤ Y n ω ∧ Y n ω ≤ 1)
    (hY_cond : ∃ p > 0, ∀ n, (fun _ ↦ p) ≤ᵐ[μ] μ[Y n | ℱ n]) :
    IsAdaptedRobbinsMonro (fun n ω ↦ α n ω * Y n ω) (natShiftFiltration ℱ 1) μ := by
  obtain ⟨p, hp, hY_ge⟩ := hY_cond
  refine ⟨fun n ↦ ((hα.stronglyAdapted n).mono (ℱ.mono (Nat.le_succ n))).mul (hY_meas n),
    fun n ω ↦ ⟨mul_nonneg (hα.nonneg n ω) (hY_bdd n ω).1,
      by nlinarith [hα.nonneg n ω, hα.le_one n ω, hY_bdd n ω]⟩, ?_, ?_⟩
  · let m : ℕ → Ω → ℝ := fun n ↦ μ[Y n | ℱ n]
    let d : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - m n ω
    have hY_L2 : ∀ n, MemLp (Y n) 2 μ := fun n ↦
      MemLp.of_bound ((hY_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable 1
        (ae_of_all μ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hY_bdd n ω).1]; exact (hY_bdd n ω).2)
    have hd_L2 : ∀ n, MemLp (d n) 2 μ := fun n ↦ (hY_L2 n).sub ((hY_L2 n).condExp one_le_two)
    have hd_md : IsMartingaleDifference d ℱ μ := isMartingaleDifference_iff.mpr
      ⟨fun n ↦ (hY_meas n).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ n))),
        fun n ↦ (hd_L2 n).integrable one_le_two, fun n ↦ by
          have hm_ce := condExp_of_stronglyMeasurable (ℱ.le n)
            stronglyMeasurable_condExp (integrable_condExp (μ := μ) (m := ℱ n) (f := Y n))
          filter_upwards [condExp_sub (f := Y n) (g := m n)
            ((hY_L2 n).integrable one_le_two) integrable_condExp (ℱ n)] with ω hsub
          change (μ[Y n - m n | ℱ n]) ω = 0
          rw [hsub]
          simp only [Pi.sub_apply, m, hm_ce, sub_self]⟩
    have hd_var_le : ∀ n,
        μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := fun n ↦ by
        rw [show (fun ω' ↦ ‖d n ω'‖ ^ 2) = ((Y n - μ[Y n | ℱ n]) ^ 2 : Ω → ℝ) by
          ext ω'; simp [d, m, Real.norm_eq_abs, sq_abs]]
        filter_upwards [condVar_ae_le_condExp_sq (ℱ.le n) (hY_L2 n),
          condExp_mono (m := ℱ n) (hY_L2 n).integrable_sq (integrable_const 1)
            (ae_of_all μ fun ω' ↦ by change Y n ω' ^ 2 ≤ 1; nlinarith [hY_bdd n ω'])]
          with ω h1 h2
        simpa only [condVar, condExp_const (ℱ.le n) (1 : ℝ)] using h1.trans h2
    have hd_var_nn : ∀ n, (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] :=
      fun n ↦ condExp_nonneg (ae_of_all μ fun ω' ↦ sq_nonneg ‖d n ω'‖)
    filter_upwards [hα.ae_not_summable, hα.ae_summable_sq,
      hd_md.ae_exists_tendsto_weightedNoiseSum_on_event hd_L2 hα.stronglyAdapted,
      ae_all_iff.mpr hd_var_le, ae_all_iff.mpr hd_var_nn, ae_all_iff.mpr hY_ge]
      with ω hns hsq hconv hvar1 hvar0 hm_ge hsum_αY
    obtain ⟨s, hs⟩ := hconv (Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (sq_nonneg _) (hvar0 n))
      (fun n ↦ by nlinarith [sq_nonneg (α n ω), hvar1 n]) hsq)
    have hlim_m : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k ω * m k ω) atTop
        (𝓝 ((∑' n, α n ω * Y n ω) - s)) :=
      (hsum_αY.hasSum.tendsto_sum_nat.sub hs).congr fun N ↦ by
        simp only [weightedNoiseSum_def, smul_eq_mul, d, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_m : Summable (fun n ↦ α n ω * m n ω) :=
      ((hasSum_iff_tendsto_nat_of_nonneg
        (fun n ↦ mul_nonneg (hα.nonneg n ω) (hp.le.trans (hm_ge n))) _).mpr hlim_m).summable
    exact hns ((summable_mul_left_iff hp.ne').mp (Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg hp.le (hα.nonneg n ω))
      (fun n ↦ by nlinarith [hα.nonneg n ω, hm_ge n]) hsum_m))
  · filter_upwards [hα.ae_summable_sq] with ω hsq
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsq
    rw [mul_pow]
    have hYsq : Y n ω ^ 2 ≤ 1 := by nlinarith [hY_bdd n ω]
    nlinarith [sq_nonneg (α n ω)]

end AdaptedRobbinsMonroAPI

private def clampUnit (x : ℝ) : ℝ := min (max x 0) 1

private lemma continuous_clampUnit : Continuous clampUnit :=
  (continuous_id.max continuous_const).min continuous_const

private lemma measurable_clampUnit : Measurable clampUnit :=
  (measurable_id.max measurable_const).min measurable_const

private lemma clampUnit_bounds (x : ℝ) : 0 ≤ clampUnit x ∧ clampUnit x ≤ 1 :=
  ⟨le_min (le_max_right x 0) zero_le_one, min_le_right _ 1⟩

private lemma clampUnit_eq_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clampUnit x = x := by
  simp [clampUnit, max_eq_left h0, min_eq_left h1]

section IndepThinning

private lemma indepFun_prodMk_comp_of_indepFun {Ω α β γ δ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} {g₁ : β → γ} {g₂ : β → δ}
    (hX : Measurable X) (hY : Measurable Y) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hXY : IndepFun X Y μ) (hg : IndepFun (g₁ ∘ Y) (g₂ ∘ Y) μ) :
    IndepFun (fun ω ↦ (X ω, g₁ (Y ω))) (g₂ ∘ Y) μ := by
  have hXg₁_meas : Measurable (fun ω ↦ (X ω, g₁ (Y ω))) := hX.prodMk (hg₁.comp hY)
  have hg₂Y_meas : Measurable (g₂ ∘ Y) := hg₂.comp hY
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map (g₁ ∘ Y)) :=
    (Measure.isProbabilityMeasure_map_iff (hg₁.comp hY).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map (g₂ ∘ Y)) :=
    (Measure.isProbabilityMeasure_map_iff hg₂Y_meas.aemeasurable).mpr inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map hXg₁_meas.aemeasurable hg₂Y_meas.aemeasurable]
  have hXY_map : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
  have hg_map : (μ.map Y).map (fun y ↦ (g₁ y, g₂ y)) =
      (μ.map (g₁ ∘ Y)).prod (μ.map (g₂ ∘ Y)) := by
    rw [Measure.map_map (hg₁.prodMk hg₂) hY]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (hg₁.comp hY).aemeasurable hg₂Y_meas.aemeasurable).mp hg
  have hXg₁_map :
      μ.map (fun ω ↦ (X ω, g₁ (Y ω))) = (μ.map X).prod (μ.map (g₁ ∘ Y)) := by
    change μ.map (Prod.map id g₁ ∘ fun ω ↦ (X ω, Y ω)) = _
    rw [← Measure.map_map (measurable_id.prodMap hg₁) (hX.prodMk hY), hXY_map,
      ← Measure.map_prod_map _ _ measurable_id hg₁, Measure.map_id, Measure.map_map hg₁ hY]
  let Φ : α × β → (α × γ) × δ :=
    (MeasurableEquiv.prodAssoc (α := α) (β := γ) (γ := δ)).symm ∘
      Prod.map id fun y ↦ (g₁ y, g₂ y)
  have hΦ : Measurable Φ :=
    MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_id.prodMap (hg₁.prodMk hg₂))
  calc μ.map (Φ ∘ fun ω ↦ (X ω, Y ω))
      = ((μ.map X).prod (μ.map Y)).map Φ := by
          rw [← Measure.map_map hΦ (hX.prodMk hY), hXY_map]
    _ = (((μ.map X).prod (μ.map Y)).map (Prod.map id fun y ↦ (g₁ y, g₂ y))).map
          MeasurableEquiv.prodAssoc.symm := by
          dsimp only [Φ]
          rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
            (measurable_id.prodMap (hg₁.prodMk hg₂))]
    _ = ((μ.map X).prod ((μ.map (g₁ ∘ Y)).prod (μ.map (g₂ ∘ Y)))).map
          MeasurableEquiv.prodAssoc.symm := by
          rw [← Measure.map_prod_map _ _ measurable_id (hg₁.prodMk hg₂),
            Measure.map_id, hg_map]
    _ = ((μ.map X).prod (μ.map (g₁ ∘ Y))).prod (μ.map (g₂ ∘ Y)) := by
          rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
            MeasurableEquiv.prodAssoc.measurable, MeasurableEquiv.symm_comp_self, Measure.map_id]
    _ = (μ.map (fun ω ↦ (X ω, g₁ (Y ω)))).prod (μ.map (g₂ ∘ Y)) := by rw [hXg₁_map]

/-- **Independent `[0, 1]`-thinning of random Robbins–Monro step-size sequences**: on a
probability space, if `α : ℕ → Ω → ℝ` is measurable, a.s. nonnegative, a.s. non-summable,
and a.s. square-summable (without requiring `α n ω ≤ 1`), and `Y : ℕ → Ω → ℝ` is an
independent sequence of measurable `[0, 1]`-valued random variables independent of `α` with
`p ≤ ∫ ω, Y n ω ∂μ` uniformly (`p > 0`), then `α * Y` is a.s. non-summable and
square-summable. -/
theorem ae_not_summable_and_summable_sq_mul_of_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α Y : ℕ → Ω → ℝ}
    (hα_meas : ∀ n, Measurable (α n)) (hα_nn : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ α n ω)
    (hα_ns : ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω))
    (hα_sq : ∀ᵐ ω ∂μ, Summable (fun n ↦ (α n ω) ^ 2))
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_bdd : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ Y n ω ∧ Y n ω ≤ 1)
    (hY_indep : iIndepFun Y μ)
    (hαY_indep : IndepFun (fun ω n ↦ α n ω) (fun ω n ↦ Y n ω) μ)
    (hY_mean : ∃ p > 0, ∀ n, p ≤ ∫ ω, Y n ω ∂μ) :
    (∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω * Y n ω)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ (α n ω * Y n ω) ^ 2)) := by
  obtain ⟨p, hp, hmean⟩ := hY_mean
  let αT : ℕ → Ω → ℝ := fun n ω ↦ clampUnit (α n ω)
  let YT : ℕ → Ω → ℝ := fun n ω ↦ clampUnit (Y n ω)
  have hαT_meas : ∀ n, Measurable (αT n) := fun n ↦ measurable_clampUnit.comp (hα_meas n)
  have hYT_meas : ∀ n, Measurable (YT n) := fun n ↦ measurable_clampUnit.comp (hY_meas n)
  have hYT_indep : iIndepFun YT μ :=
    hY_indep.comp (fun _ ↦ clampUnit) (fun _ ↦ measurable_clampUnit)
  have hαTYT_indep : IndepFun (fun ω n ↦ αT n ω) (fun ω n ↦ YT n ω) μ := by
    have hm : Measurable (fun (f : ℕ → ℝ) n ↦ clampUnit (f n)) :=
      measurable_pi_iff.mpr fun n ↦ measurable_clampUnit.comp (measurable_pi_apply n)
    exact hαY_indep.comp hm hm
  let Z : ∀ n : ℕ, Ω → (ℕ → ℝ) × (Finset.range n → ℝ) :=
    fun n ω ↦ (fun k ↦ αT k ω, fun j ↦ YT j.val ω)
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦
    (measurable_pi_iff.mpr hαT_meas).prodMk (measurable_pi_iff.mpr fun j ↦ hYT_meas j.val)
  let ℱ : Filtration ℕ mΩ :=
    { seq n := MeasurableSpace.comap (Z n) inferInstance
      mono' m n hmn := by
        let π : (ℕ → ℝ) × (Finset.range n → ℝ) →
            (ℕ → ℝ) × (Finset.range m → ℝ) :=
          fun q ↦ (q.1, fun j ↦ q.2 ⟨j.val, Finset.mem_range.mpr
            ((Finset.mem_range.mp j.property).trans_le hmn)⟩)
        have hπ : Measurable π := measurable_fst.prodMk
          (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).comp measurable_snd)
        change MeasurableSpace.comap (π ∘ Z n) inferInstance ≤
          MeasurableSpace.comap (Z n) inferInstance
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hπ.comap_le
      le' n := (hZ_meas n).comap_le }
  have hαT_ev : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, αT n ω = α n ω := by
    filter_upwards [hα_nn, hα_sq] with ω hnn hsq
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq.tendsto_atTop_zero
    rw [Real.sqrt_zero] at h0
    have hlim : Tendsto (fun n ↦ α n ω) atTop (𝓝 0) :=
      h0.congr fun n ↦ Real.sqrt_sq (hnn n)
    filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with n hn
    exact clampUnit_eq_of_mem (hnn n) hn.le
  have hαT_rm : IsAdaptedRobbinsMonro αT ℱ μ := by
    refine ⟨fun n ↦ ?_, fun n ω ↦ clampUnit_bounds (α n ω), ?_, ?_⟩
    · have hm : Measurable[ℱ n] (αT n) :=
        ((measurable_pi_apply n).comp measurable_fst).comp (comap_measurable (Z n))
      let : MeasurableSpace Ω := ℱ n; exact hm.stronglyMeasurable
    · filter_upwards [hα_ns, hαT_ev] with ω hns hev hsumT
      obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
      exact hns ((summable_nat_add_iff N).mp
        (((summable_nat_add_iff N).mpr hsumT).congr fun k ↦ hN (k + N) (Nat.le_add_left N k)))
    · filter_upwards [hα_nn, hα_sq] with ω hnn hsq
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsq
      have hb := clampUnit_bounds (α n ω)
      have hle : αT n ω ≤ α n ω := (min_le_left _ 1).trans (max_le le_rfl (hnn n))
      nlinarith
  have hYT_adp : ∀ n, StronglyMeasurable[ℱ (n + 1)] (YT n) := fun n ↦ by
    let idx : Finset.range (n + 1) := ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
    have hm : Measurable[ℱ (n + 1)] (YT n) :=
      ((measurable_pi_apply idx).comp measurable_snd).comp (comap_measurable (Z (n + 1)))
    let : MeasurableSpace Ω := ℱ (n + 1); exact hm.stronglyMeasurable
  have hYT_cond : ∀ n, (fun _ : Ω ↦ p) ≤ᵐ[μ] μ[YT n | ℱ n] := fun n ↦ by
    let res : (ℕ → ℝ) → (Finset.range n → ℝ) := fun y j ↦ y j.val
    let ev : (ℕ → ℝ) → ℝ := fun y ↦ y n
    have hind_Y : IndepFun (res ∘ fun ω k ↦ YT k ω) (ev ∘ fun ω k ↦ YT k ω) μ := by
      have hind := (hYT_indep.indepFun_finset (Finset.range n) {n} (by simp) hYT_meas).comp
        measurable_id (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ :
          ({n} : Finset ℕ)))
      exact hind
    have hind_Z : IndepFun (Z n) (YT n) μ :=
      indepFun_prodMk_comp_of_indepFun (measurable_pi_iff.mpr hαT_meas)
        (measurable_pi_iff.mpr hYT_meas)
        (measurable_pi_iff.mpr fun (j : Finset.range n) ↦ measurable_pi_apply j.val)
        (measurable_pi_apply n) hαTYT_indep hind_Y
    have hYT_sm : StronglyMeasurable[MeasurableSpace.comap (YT n) inferInstance] (YT n) := by
      have hm := @comap_measurable Ω ℝ inferInstance (YT n)
      let : MeasurableSpace Ω := MeasurableSpace.comap (YT n) inferInstance
      exact hm.stronglyMeasurable
    have hce := MeasureTheory.condExp_indep_eq (hYT_meas n).comap_le (ℱ.le n) hYT_sm hind_Z.symm
    have hint_eq : ∫ ω, YT n ω ∂μ = ∫ ω, Y n ω ∂μ :=
      integral_congr_ae (hY_bdd.mono fun ω hω ↦ clampUnit_eq_of_mem (hω n).1 (hω n).2)
    filter_upwards [hce] with ω hω
    rw [hω, hint_eq]; exact hmean n
  have hthin := hαT_rm.mul_condExp_ge hYT_adp (fun n ω ↦ clampUnit_bounds (Y n ω))
    ⟨p, hp, hYT_cond⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hthin.ae_not_summable, hαT_ev, hY_bdd] with ω hnsT hev hYb hsum
    obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
    refine hnsT ((summable_nat_add_iff N).mp
      (((summable_nat_add_iff N).mpr hsum).congr fun k ↦ ?_))
    rw [← hN (k + N) (Nat.le_add_left N k),
      ← clampUnit_eq_of_mem (hYb (k + N)).1 (hYb (k + N)).2]
  · filter_upwards [hα_sq, hY_bdd] with ω hsq hYb
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsq
    rw [mul_pow]; have hYsq : Y n ω ^ 2 ≤ 1 := by nlinarith [(hYb n).1, (hYb n).2]
    nlinarith [sq_nonneg (α n ω)]

/-- **Independent fair-Bernoulli thinning of random Robbins–Monro step-size sequences**: on a
probability space, if `α : ℕ → Ω → ℝ` is measurable, a.s. nonnegative, a.s. non-summable,
and a.s. square-summable, and `Y : ℕ → Ω → ℝ` is a mutually independent sequence of
measurable fair-Bernoulli random variables (`μ {Y_n = 1} = 1 / 2` and `μ {Y_n = 0} = 1 / 2`)
independent of `α`, then `n ↦ α n ω * Y n ω` is a.s. non-summable and a.s. square-summable. -/
theorem ae_not_summable_and_summable_sq_mul_bernoulli_half {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α Y : ℕ → Ω → ℝ}
    (hα_meas : ∀ n, Measurable (α n)) (hα_nn : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ α n ω)
    (hα_ns : ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω))
    (hα_sq : ∀ᵐ ω ∂μ, Summable (fun n ↦ (α n ω) ^ 2))
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y μ)
    (hαY_indep : IndepFun (fun ω n ↦ α n ω) (fun ω n ↦ Y n ω) μ)
    (hY_bern : ∀ n, μ {ω | Y n ω = 1} = 1 / 2 ∧ μ {ω | Y n ω = 0} = 1 / 2) :
    (∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω * Y n ω)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ (α n ω * Y n ω) ^ 2)) := by
  have hY01 : ∀ n, ∀ᵐ ω ∂μ, Y n ω = 0 ∨ Y n ω = 1 := fun n ↦ by
    let A0 : Set Ω := {ω | Y n ω = 0}
    let A1 : Set Ω := {ω | Y n ω = 1}
    have hA0 : MeasurableSet A0 := (hY_meas n) (measurableSet_singleton 0)
    have hA1 : MeasurableSet A1 := (hY_meas n) (measurableSet_singleton 1)
    have hdisj : Disjoint A0 A1 := Set.disjoint_left.mpr fun ω h0 h1 ↦ by
      change Y n ω = 0 at h0; change Y n ω = 1 at h1; linarith
    have hunion : μ (A0 ∪ A1) = 1 := by
      rw [measure_union hdisj hA1, (hY_bern n).2, (hY_bern n).1, one_div]
      exact ENNReal.inv_two_add_inv_two
    exact ae_iff.mpr (by
      change μ (A0 ∪ A1)ᶜ = 0
      rw [measure_compl (hA0.union hA1) (measure_ne_top μ _), measure_univ, hunion, tsub_self])
  have hY_bdd : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ Y n ω ∧ Y n ω ≤ 1 := by
    filter_upwards [ae_all_iff.mpr hY01] with ω hω n
    rcases hω n with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  refine ae_not_summable_and_summable_sq_mul_of_indep hα_meas hα_nn hα_ns hα_sq hY_meas
    hY_bdd hY_indep hαY_indep ⟨1 / 2, by norm_num, fun n ↦ ?_⟩
  let A1 : Set Ω := {ω | Y n ω = 1}
  have hA1 : MeasurableSet A1 := (hY_meas n) (measurableSet_singleton 1)
  have hind_eq : Y n =ᵐ[μ] A1.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hY01 n] with ω hω
    rcases hω with h0 | h1
    · rw [h0, Set.indicator_of_notMem (by simp [A1, h0])]
    · rw [h1, Set.indicator_of_mem (h1 : ω ∈ A1)]
  rw [integral_congr_ae hind_eq, integral_indicator_const _ hA1, smul_eq_mul, mul_one,
    measureReal_def, (hY_bern n).1]
  norm_num [ENNReal.toReal_inv]

end IndepThinning

/-! ### Scalar linear martingale-noise accumulator -/

private lemma memLp_two_bdd_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {φ f : Ω → ℝ} {c : ℝ} (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_bdd : ∀ ω, |φ ω| ≤ c) (hf : MemLp f 2 μ) :
    MemLp (fun ω ↦ φ ω * f ω) 2 μ :=
  hf.of_le_mul (c := c) (hφ_meas.mul hf.aestronglyMeasurable) (ae_of_all μ fun ω ↦ by
    rw [norm_mul, Real.norm_eq_abs (φ ω)]
    exact mul_le_mul_of_nonneg_right (hφ_bdd ω) (norm_nonneg _))

section NoiseAccumulator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- **Eventwise scalar linear martingale-noise accumulator lemma**: on a finite measure space,
if `α` is strongly adapted to `ℱ` with `α n ω ∈ [0, 1]` a.e., `ξ n ∈ L²(μ)` is
`ℱ (n + 1)`-strongly measurable with `μ[ξ n | ℱ n] = 0` a.e. and
`μ[(ξ n)² | ℱ n] ≤ C` a.e. (`0 ≤ C`), and `W` starts from `W 0 ∈ L²(ℱ 0)` and satisfies
`W (n + 1) = (1 - α n) * W n + α n * ξ n` a.e., then `W n ω → 0` almost everywhere on
the Robbins–Monro event `{¬ Summable (α · ω)} ∩ {Summable ((α · ω)²)}`. -/
theorem ae_tendsto_zero_noise_accumulator_on_event [IsFiniteMeasure μ]
    {α ξ W : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hα_adp : StronglyAdapted ℱ α)
    (hα_mem : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ α n ω ∧ α n ω ≤ 1)
    (hξ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_zero : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ (ξ n ω) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ C)
    (hW0_meas : StronglyMeasurable[ℱ 0] (W 0))
    (hW0_L2 : MemLp (W 0) 2 μ)
    (hrec : ∀ n, W (n + 1) =ᵐ[μ] fun ω ↦ (1 - α n ω) * W n ω + α n ω * ξ n ω) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω) → Summable (fun n ↦ (α n ω) ^ 2) →
      Tendsto (fun n ↦ W n ω) atTop (𝓝 0) := by
  let α' : ℕ → Ω → ℝ := fun n ω ↦ clampUnit (α n ω)
  have hα'_adp : StronglyAdapted ℱ α' :=
    fun n ↦ continuous_clampUnit.comp_stronglyMeasurable (hα_adp n)
  have hα'_mem : ∀ n ω, 0 ≤ α' n ω ∧ α' n ω ≤ 1 :=
    fun n ω ↦ clampUnit_bounds (α n ω)
  have hα'_eq : ∀ n, α' n =ᵐ[μ] α n :=
    fun n ↦ (hα_mem n).mono fun _ h ↦ clampUnit_eq_of_mem h.1 h.2
  let M : ℕ → Ω → ℝ :=
    Nat.rec (W 0) fun n Mn ω ↦ (1 - α' n ω) * Mn ω + α' n ω * ξ n ω
  have hMW_eq : ∀ n, M n =ᵐ[μ] W n := fun n ↦ by
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      filter_upwards [ih, hα'_eq n, hrec n] with ω hM hα' hW; rw [hW, ← hα', ← hM]
  have hM_adp_L2 : ∀ n, StronglyMeasurable[ℱ n] (M n) ∧ MemLp (M n) 2 μ := fun n ↦ by
    induction n with
    | zero => exact ⟨hW0_meas, hW0_L2⟩
    | succ n ih =>
      have hα_sm1 := (hα'_adp n).mono (ℱ.mono (Nat.le_succ n))
      have h1α_sm : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ 1 - α' n ω) :=
        stronglyMeasurable_const.sub hα_sm1
      have h1_L2 := memLp_two_bdd_mul (c := 1) (h1α_sm.mono (ℱ.le (n + 1))).aestronglyMeasurable
        (fun ω ↦ by
          rw [abs_of_nonneg (sub_nonneg.mpr (hα'_mem n ω).2)]; linarith [(hα'_mem n ω).1]) ih.2
      have h2_L2 := memLp_two_bdd_mul (c := 1) (hα_sm1.mono (ℱ.le (n + 1))).aestronglyMeasurable
        (fun ω ↦ by rw [abs_of_nonneg (hα'_mem n ω).1]; exact (hα'_mem n ω).2) (hξ_L2 n)
      exact ⟨(h1α_sm.mul (ih.1.mono (ℱ.mono (Nat.le_succ n)))).add (hα_sm1.mul (hξ_meas n)),
        h1_L2.add h2_L2⟩
  let V : ℕ → Ω → ℝ := fun n ω ↦ (M n ω) ^ 2
  let D : ℕ → Ω → ℝ := fun n ω ↦ α' n ω * V n ω
  let ξ' : ℕ → Ω → ℝ := fun n ω ↦ C * (α' n ω) ^ 2
  have hV_adp : StronglyAdapted ℱ V := fun n ↦ ((hM_adp_L2 n).1).pow 2
  have hASM : IsAlmostSupermartingale V 0 D ξ' ℱ μ := by
    refine isAlmostSupermartingale_iff.mpr ⟨hV_adp, fun _ ↦ stronglyMeasurable_const,
      fun n ↦ (hα'_adp n).mul (hV_adp n), fun n ↦ ((hα'_adp n).pow 2).const_mul C,
      fun n ↦ ((hM_adp_L2 n).2).integrable_sq, fun _ ↦ ae_of_all μ fun _ ↦ sq_nonneg _,
      fun _ ↦ ae_of_all μ fun _ ↦ le_rfl,
      fun n ↦ ae_of_all μ fun ω ↦ mul_nonneg (hα'_mem n ω).1 (sq_nonneg _),
      fun n ↦ ae_of_all μ fun ω ↦ mul_nonneg hC (sq_nonneg _),
      fun n ↦ ?_⟩
    let A : Ω → ℝ := fun ω ↦ (1 - α' n ω) ^ 2 * V n ω
    let Z : Ω → ℝ := fun ω ↦ (2 * (1 - α' n ω) * α' n ω) * M n ω
    let B : Ω → ℝ := Z * ξ n; let Q : Ω → ℝ := fun ω ↦ (α' n ω) ^ 2 * (ξ n ω) ^ 2
    have hV_expand : V (n + 1) = (A + B) + Q := by
      ext ω; simp only [V, A, B, Z, Q, Pi.add_apply, Pi.mul_apply]; ring
    have hA_sm : StronglyMeasurable[ℱ n] A :=
      ((stronglyMeasurable_const.sub (hα'_adp n)).pow 2).mul (hV_adp n)
    have hA_int : Integrable A μ :=
      ((hM_adp_L2 n).2).integrable_sq.mono' (hA_sm.mono (ℱ.le n)).aestronglyMeasurable
        (ae_of_all μ fun ω ↦ by
          dsimp only [A, V]; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
            (sq_nonneg _))]
          have h1α : (1 - α' n ω) ^ 2 ≤ 1 := by
            nlinarith [(hα'_mem n ω).1, (hα'_mem n ω).2]
          nlinarith [h1α, sq_nonneg (M n ω)])
    have hZ_sm : StronglyMeasurable[ℱ n] Z :=
      (((stronglyMeasurable_const.sub (hα'_adp n)).const_mul 2).mul (hα'_adp n)).mul
        (hM_adp_L2 n).1
    have hZ_L2 : MemLp Z 2 μ := memLp_two_bdd_mul (c := 2)
      ((((stronglyMeasurable_const.sub (hα'_adp n)).const_mul 2).mul
        (hα'_adp n)).mono (ℱ.le n)).aestronglyMeasurable
      (fun ω ↦ by
        have hnn : 0 ≤ 2 * (1 - α' n ω) * α' n ω := by
          nlinarith [(hα'_mem n ω).1, (hα'_mem n ω).2]
        exact (abs_of_nonneg hnn).symm ▸ by nlinarith [(hα'_mem n ω).1, (hα'_mem n ω).2])
      (hM_adp_L2 n).2
    have hB_int : Integrable B μ := hZ_L2.integrable_mul (hξ_L2 n)
    have hQ_int : Integrable Q μ := ((hξ_L2 n).integrable_sq).bdd_mul (c := 1)
      (((hα'_adp n).pow 2).mono (ℱ.le n)).aestronglyMeasurable (ae_of_all μ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [(hα'_mem n ω).1, (hα'_mem n ω).2])
    have hB_ce : μ[B | ℱ n] =ᵐ[μ] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hZ_sm hB_int
        ((hξ_L2 n).integrable one_le_two), hξ_zero n] with ω hpull hzero
      simp only [Pi.mul_apply, Pi.zero_apply] at hpull hzero ⊢; rw [hpull, hzero, mul_zero]
    have hQ_ce : μ[Q | ℱ n] ≤ᵐ[μ] ξ' n := by
      change μ[α' n ^ 2 * fun ω ↦ (ξ n ω) ^ 2 | ℱ n] ≤ᵐ[μ] ξ' n
      filter_upwards [condExp_mul_of_stronglyMeasurable_left
        ((hα'_adp n).pow 2) hQ_int ((hξ_L2 n).integrable_sq), hξ_var n] with ω hpull hvar_le
      simp only [Pi.mul_apply, Pi.pow_apply, ξ'] at hpull ⊢; rw [hpull]
      nlinarith [sq_nonneg (α' n ω), hvar_le]
    rw [hV_expand]
    filter_upwards [condExp_add (hA_int.add hB_int) hQ_int (ℱ n),
      condExp_add hA_int hB_int (ℱ n), hB_ce, hQ_ce] with ω hadd1 hadd2 hb0 hq_le
    simp only [Pi.add_apply, Pi.zero_apply] at hadd1 hadd2 hb0 ⊢
    rw [hadd1, hadd2, condExp_of_stronglyMeasurable (ℱ.le n) hA_sm hA_int, hb0, add_zero]
    have h1α : (1 - α' n ω) ^ 2 ≤ 1 - α' n ω := by
      nlinarith [(hα'_mem n ω).1, (hα'_mem n ω).2]
    dsimp only [A, D]; nlinarith [sq_nonneg (M n ω)]
  filter_upwards [hASM.ae_summable_and_exists_tendsto_on_event,
    ae_all_iff.mpr hα'_eq, ae_all_iff.mpr hMW_eq] with ω hRS hαω hMWω hα_ns hα_sq
  have hα'_ns : ¬ Summable (fun n ↦ α' n ω) := by simpa only [hαω] using hα_ns
  have hα'_sq : Summable (fun n ↦ (α' n ω) ^ 2) := by simpa only [hαω] using hα_sq
  obtain ⟨hD_sum, v, hv_nn, hv_lim⟩ := hRS summable_zero (hα'_sq.mul_left C)
  have hv0 : v = 0 := by
    by_contra hv_ne
    have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv_ne)
    obtain ⟨N, hN⟩ :=
      (hv_lim.eventually (lt_mem_nhds (half_lt_self hv_pos))).exists_forall_of_atTop
    have hhalf_pos : 0 < v / 2 := half_pos hv_pos
    have htail : Summable (fun k ↦ (v / 2) * α' (k + N) ω) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hhalf_pos.le (hα'_mem (k + N) ω).1)
        (fun k ↦ by
          have hVk : v / 2 ≤ V (k + N) ω := (hN (k + N) (Nat.le_add_left N k)).le
          dsimp only [D]; nlinarith [(hα'_mem (k + N) ω).1]) ((summable_nat_add_iff N).mpr hD_sum)
    exact hα'_ns ((summable_nat_add_iff N).mp ((summable_mul_left_iff hhalf_pos.ne').mp htail))
  rw [hv0] at hv_lim
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hv_lim
  rw [Real.sqrt_zero] at hsqrt
  exact (tendsto_zero_iff_norm_tendsto_zero.mpr
    (hsqrt.congr fun n ↦ Real.sqrt_sq_eq_abs (M n ω))).congr (fun n ↦ hMWω n)

/-- **Scalar linear martingale-noise accumulator lemma**: on a finite measure space, if `α` is
an adapted Robbins–Monro schedule, `ξ` is an `L²` martingale-difference sequence with
uniformly bounded conditional second moments `μ[(ξ n)² | ℱ n] ≤ᵐ[μ] C`, and `W` satisfies
`W (n + 1) ω = (1 - α n ω) * W n ω + α n ω * ξ n ω` from `W 0 ∈ L²(ℱ 0)`, then
`W n ω → 0` almost everywhere. -/
theorem IsAdaptedRobbinsMonro.ae_tendsto_zero_noise_accumulator [IsFiniteMeasure μ]
    {α ξ W : ℕ → Ω → ℝ} (hα : IsAdaptedRobbinsMonro α ℱ μ)
    (hd : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_var : ∃ C : ℝ, ∀ n, μ[fun ω ↦ (ξ n ω) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ C)
    (hW0_meas : StronglyMeasurable[ℱ 0] (W 0)) (hW0_L2 : MemLp (W 0) 2 μ)
    (hrec : ∀ n ω, W (n + 1) ω = (1 - α n ω) * W n ω + α n ω * ξ n ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ W n ω) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀⟩ := hξ_var
  have hacc := ae_tendsto_zero_noise_accumulator_on_event (W := W) (C := max C₀ 0)
    (le_max_right C₀ 0) hα.stronglyAdapted (fun n ↦ ae_of_all μ (hα.2.1 n))
    hd.stronglyMeasurable_succ hξ_L2 hd.condExp_ae_eq_zero
    (fun n ↦ (hC₀ n).mono fun _ h ↦ h.trans (le_max_left C₀ 0))
    hW0_meas hW0_L2 (fun n ↦ ae_of_all μ (hrec n))
  filter_upwards [hacc, hα.ae_not_summable, hα.ae_summable_sq] with ω hW hns hsq
  exact hW hns hsq

/-- Zero-initialized specialization of
`ProbabilityTheory.IsAdaptedRobbinsMonro.ae_tendsto_zero_noise_accumulator` (`W 0 = 0`). -/
theorem IsAdaptedRobbinsMonro.ae_tendsto_zero_noise_accumulator_of_zero [IsFiniteMeasure μ]
    {α ξ W : ℕ → Ω → ℝ} (hα : IsAdaptedRobbinsMonro α ℱ μ)
    (hd : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_var : ∃ C : ℝ, ∀ n, μ[fun ω ↦ (ξ n ω) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ C)
    (hW0 : W 0 = 0)
    (hrec : ∀ n ω, W (n + 1) ω = (1 - α n ω) * W n ω + α n ω * ξ n ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ W n ω) atTop (𝓝 0) :=
  hα.ae_tendsto_zero_noise_accumulator hd hξ_L2 hξ_var
    (hW0 ▸ stronglyMeasurable_zero) (hW0 ▸ MemLp.zero) hrec

end NoiseAccumulator

/-! ### Tsitsiklis–Singh asynchronous sup-norm contractive stochastic approximation -/

section AsynchronousContraction

private def tsitsiklisCeiling {I : Type*} [Fintype I]
    (X : ℕ → I → ℝ) (ε : ℝ) : ℕ → ℝ
  | 0 => max 1 ‖X 0‖
  | n + 1 =>
      if ‖X (n + 1)‖ ≤ (1 + ε) * tsitsiklisCeiling X ε n then
        tsitsiklisCeiling X ε n
      else ‖X (n + 1)‖

private lemma one_le_tsitsiklisCeiling {I : Type*} [Fintype I] (X : ℕ → I → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : 1 ≤ tsitsiklisCeiling X ε n := by
  induction n with
  | zero => exact le_max_left 1 _
  | succ n ih =>
    simp only [tsitsiklisCeiling]; split_ifs with h
    · exact ih
    · nlinarith [not_le.mp h]

private lemma tsitsiklisCeiling_mono_step {I : Type*} [Fintype I] (X : ℕ → I → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    tsitsiklisCeiling X ε n ≤ tsitsiklisCeiling X ε (n + 1) := by
  have h1 := one_le_tsitsiklisCeiling X hε n
  simp only [tsitsiklisCeiling]; split_ifs with h
  · exact le_rfl
  · nlinarith [not_le.mp h]

private lemma norm_le_one_add_mul_tsitsiklisCeiling {I : Type*} [Fintype I]
    (X : ℕ → I → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    ‖X n‖ ≤ (1 + ε) * tsitsiklisCeiling X ε n := by
  induction n with
  | zero =>
    dsimp only [tsitsiklisCeiling]
    nlinarith [le_max_right 1 ‖X 0‖, le_max_left 1 ‖X 0‖]
  | succ k _ =>
    simp only [tsitsiklisCeiling]; split_ifs with h
    · exact h
    · nlinarith [norm_nonneg (X (k + 1))]

private lemma stronglyAdapted_tsitsiklisCeiling {Ω I : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype I] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → I → ℝ} {ε : ℝ}
    (hX_adp : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ X n ω i)) :
    StronglyAdapted ℱ (fun n ω ↦ tsitsiklisCeiling (X · ω) ε n) := by
  have hX_norm : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ ‖X n ω‖) := fun n ↦ by
    let : MeasurableSpace Ω := ℱ n
    exact (measurable_pi_iff.mpr fun i ↦ (hX_adp n i).measurable).stronglyMeasurable.norm
  intro n
  induction n with
  | zero =>
    let : MeasurableSpace Ω := ℱ 0
    exact stronglyMeasurable_const.sup (hX_norm 0)
  | succ n ih =>
    have ih1 := ih.mono (ℱ.mono (Nat.le_succ n))
    let : MeasurableSpace Ω := ℱ (n + 1)
    have hset : MeasurableSet
        {ω | ‖X (n + 1) ω‖ ≤ (1 + ε) * tsitsiklisCeiling (X · ω) ε n} :=
      (hX_norm (n + 1)).measurableSet_le (ih1.const_mul (1 + ε))
    exact StronglyMeasurable.piecewise hset ih1 (hX_norm (n + 1))

private def restartedAccum (α ξ : ℕ → ℝ) (n₀ : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - α (n₀ + k)) * restartedAccum α ξ n₀ k + α (n₀ + k) * ξ (n₀ + k)

private lemma restartedAccum_bound {α ξ W : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1)
    (hW : ∀ n, W (n + 1) = (1 - α n) * W n + α n * ξ n) (n₀ k : ℕ) :
    |restartedAccum α ξ n₀ k| ≤ |W (n₀ + k)| + |W n₀| := by
  have hdiff : W (n₀ + k) - restartedAccum α ξ n₀ k =
      (∏ j ∈ Finset.range k, (1 - α (n₀ + j))) * W n₀ := by
    induction k with
    | zero => simp [restartedAccum]
    | succ k ih =>
      rw [Nat.add_succ, hW (n₀ + k), restartedAccum, Finset.prod_range_succ]
      linear_combination (1 - α (n₀ + k)) * ih
  have hprod_bdd : |∏ j ∈ Finset.range k, (1 - α (n₀ + j))| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hα (n₀ + j)).2)]
    exact Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hα (n₀ + j)).2)
      fun j _ ↦ by linarith [(hα (n₀ + j)).1]
  have heq : restartedAccum α ξ n₀ k =
      W (n₀ + k) - (∏ j ∈ Finset.range k, (1 - α (n₀ + j))) * W n₀ := by linarith
  rw [heq]
  have hsub := abs_sub (W (n₀ + k)) ((∏ j ∈ Finset.range k, (1 - α (n₀ + j))) * W n₀)
  rw [abs_mul] at hsub
  nlinarith [abs_nonneg (W n₀)]

private lemma unroll_drift_noise_bound {x α m ξ : ℕ → ℝ} {G M B : ℝ} {n₀ k : ℕ}
    (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1)
    (hx_rec : ∀ j < k, x (n₀ + j + 1) =
      (1 - α (n₀ + j)) * x (n₀ + j) + α (n₀ + j) * m (n₀ + j) +
        α (n₀ + j) * (G * ξ (n₀ + j)))
    (hx0 : |x n₀| ≤ M) (hBM : B ≤ M) (hm_bdd : ∀ j < k, |m (n₀ + j)| ≤ B) :
    |x (n₀ + k) - G * restartedAccum α ξ n₀ k| ≤
      B + (∏ j ∈ Finset.Ico n₀ (n₀ + k), (1 - α j)) * (M - B) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, restartedAccum, mul_zero, sub_zero, Finset.Ico_self,
      Finset.prod_empty, one_mul, add_sub_cancel]
    exact hx0
  | succ k ih =>
    have hy_step : x (n₀ + (k + 1)) - G * restartedAccum α ξ n₀ (k + 1) =
        (1 - α (n₀ + k)) * (x (n₀ + k) - G * restartedAccum α ξ n₀ k) +
          α (n₀ + k) * m (n₀ + k) := by
      rw [← Nat.add_assoc, hx_rec k (Nat.lt_succ_self k), restartedAccum]; ring
    have h1α : 0 ≤ 1 - α (n₀ + k) := sub_nonneg.mpr (hα (n₀ + k)).2
    have hα0 : 0 ≤ α (n₀ + k) := (hα (n₀ + k)).1
    have ih' := ih (fun j hj ↦ hx_rec j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hm_bdd j (Nat.lt_succ_of_lt hj))
    have hm_k := hm_bdd k (Nat.lt_succ_self k)
    have hMB : 0 ≤ M - B := sub_nonneg.mpr hBM
    rw [hy_step, ← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right n₀ k)]
    have htri := abs_add_le
      ((1 - α (n₀ + k)) * (x (n₀ + k) - G * restartedAccum α ξ n₀ k))
      (α (n₀ + k) * m (n₀ + k))
    rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg hα0] at htri
    nlinarith [mul_le_mul_of_nonneg_left ih' h1α, mul_le_mul_of_nonneg_left hm_k hα0]

private lemma tsitsiklisCeiling_eventually_const {I : Type*} [Fintype I]
    {X α m ξ W : ℕ → I → ℝ} {c : ℕ → ℝ} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hα : ∀ n i, 0 ≤ α n i ∧ α n i ≤ 1)
    (hc_lim : Tendsto c atTop (𝓝 0)) (hW_lim : ∀ i, Tendsto (fun n ↦ W n i) atTop (𝓝 0))
    (hW_rec : ∀ n i, W (n + 1) i = (1 - α n i) * W n i + α n i * ξ n i)
    (hX_rec : ∀ n i, X (n + 1) i = (1 - α n i) * X n i + α n i * m n i +
      α n i * (tsitsiklisCeiling X ((1 - κ) / 2) n * ξ n i))
    (hm_bdd : ∀ n i, |m n i| ≤ κ * ‖X n‖ + c n) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      tsitsiklisCeiling X ((1 - κ) / 2) n = tsitsiklisCeiling X ((1 - κ) / 2) N₀ := by
  let ε : ℝ := (1 - κ) / 2; have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let G : ℕ → ℝ := tsitsiklisCeiling X ε
  have hG_one : ∀ n, 1 ≤ G n := one_le_tsitsiklisCeiling X hε_pos.le
  have hG_mono : ∀ n, G n ≤ G (n + 1) := tsitsiklisCeiling_mono_step X hε_pos.le
  have hX_le_G : ∀ n, ‖X n‖ ≤ (1 + ε) * G n :=
    norm_le_one_add_mul_tsitsiklisCeiling X hε_pos.le
  by_contra hnot_const; push Not at hnot_const
  have hjumps : ∀ N : ℕ, ∃ m ≥ N, G m < G (m + 1) := fun N ↦ by
    obtain ⟨n, hnN, hne⟩ := hnot_const N
    induction n with
    | zero => cases Nat.eq_zero_of_le_zero hnN; exact (hne rfl).elim
    | succ n ih =>
      rcases eq_or_lt_of_le hnN with rfl | hlt
      · exact (hne rfl).elim
      · by_cases hstep : G n = G (n + 1)
        · exact ih (Nat.le_of_lt_succ hlt) (fun h ↦ hne (hstep.symm.trans h))
        · exact ⟨n, Nat.le_of_lt_succ hlt, lt_of_le_of_ne (hG_mono n) hstep⟩
  have hc_ev : ∀ᶠ n in atTop, c n ≤ (1 - κ) / 4 :=
    (hc_lim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (1 - κ) / 4))).mono
      fun _ h ↦ h.le
  have hW_ev : ∀ᶠ n in atTop, ∀ i : I, |W n i| ≤ ε / 6 := by
    rw [eventually_all]; intro i
    exact ((hW_lim i).eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 6))).mono
      fun _ hn ↦ by simpa [Real.dist_eq] using hn.le
  obtain ⟨N_good, hN_good⟩ := (hc_ev.and hW_ev).exists_forall_of_atTop
  obtain ⟨m₀, hm₀N, hm₀_lt⟩ := hjumps N_good
  let n₀ : ℕ := m₀ + 1
  have hXn₀_eq : ‖X n₀‖ = G n₀ := by
    dsimp only [G, n₀, tsitsiklisCeiling] at hm₀_lt ⊢
    split_ifs at hm₀_lt ⊢ with hle <;> [exact (lt_irrefl _ hm₀_lt).elim; rfl]
  classical
  have hex_m₁ : ∃ m, n₀ ≤ m ∧ G m < G (m + 1) := hjumps n₀
  let m₁ : ℕ := Nat.find hex_m₁
  have hm₁_spec : n₀ ≤ m₁ ∧ G m₁ < G (m₁ + 1) := Nat.find_spec hex_m₁
  have hG_flat : ∀ j ≤ m₁ - n₀, G (n₀ + j) = G n₀ := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ j ihj =>
      have hnot := Nat.find_min hex_m₁ (by omega : n₀ + j < m₁)
      have heq_step : G (n₀ + j + 1) = G (n₀ + j) :=
        le_antisymm (not_lt.mp fun h ↦ hnot ⟨Nat.le_add_right n₀ j, h⟩) (hG_mono (n₀ + j))
      rw [← Nat.add_assoc, heq_step, ihj (Nat.le_of_succ_le hj)]
  let k₁ : ℕ := m₁ - n₀ + 1; have hn₁_eq : n₀ + k₁ = m₁ + 1 := by omega
  have hG_m₁ : G m₁ = G n₀ := by
    simpa only [Nat.add_sub_cancel' hm₁_spec.1] using hG_flat (m₁ - n₀) le_rfl
  have hgt_n₁ : (1 + ε) * G n₀ < ‖X (n₀ + k₁)‖ := by
    have hlt := hm₁_spec.2; dsimp only [G, tsitsiklisCeiling] at hlt
    split_ifs at hlt with hle
    · exact (lt_irrefl _ hlt).elim
    · exact hn₁_eq ▸ hG_m₁ ▸ not_le.mp hle
  have h1G : 1 ≤ G n₀ := hG_one n₀
  have hle_n₁ : ‖X (n₀ + k₁)‖ ≤ (1 + ε / 3) * G n₀ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_; rw [Real.norm_eq_abs]
    have hy_le : |X (n₀ + k₁) i -
        G n₀ * restartedAccum (fun n ↦ α n i) (fun n ↦ ξ n i) n₀ k₁| ≤ G n₀ := by
      simpa only [sub_self, mul_zero, add_zero] using
        unroll_drift_noise_bound (x := fun r ↦ X r i) (α := fun r ↦ α r i)
          (m := fun r ↦ m r i) (ξ := fun r ↦ ξ r i) (G := G n₀) (M := G n₀) (B := G n₀)
          (n₀ := n₀) (k := k₁) (fun n ↦ hα n i)
          (fun j hj ↦ by
            have hGj : G (n₀ + j) = G n₀ := hG_flat j (Nat.lt_succ_iff.mp hj)
            simpa only [G, ε, hGj] using hX_rec (n₀ + j) i)
          ((Real.norm_eq_abs (X n₀ i) ▸ norm_le_pi_norm (X n₀) i).trans hXn₀_eq.le)
          le_rfl (fun j hj ↦ by
            have hGj : G (n₀ + j) = G n₀ := hG_flat j (Nat.lt_succ_iff.mp hj)
            have hcj : c (n₀ + j) ≤ (1 - κ) / 4 := (hN_good (n₀ + j) (by omega)).1
            have hκ_eps : κ * (1 + ε) ≤ (1 + κ) / 2 := by dsimp [ε]; nlinarith
            have hm_j := hm_bdd (n₀ + j) i; have hXG := hX_le_G (n₀ + j); rw [hGj] at hXG
            nlinarith [mul_le_mul_of_nonneg_left hXG hκ0])
    have hw_le : |restartedAccum (fun n ↦ α n i) (fun n ↦ ξ n i) n₀ k₁| ≤ ε / 3 := by
      have hrb := restartedAccum_bound (α := fun n ↦ α n i) (ξ := fun n ↦ ξ n i)
        (W := fun n ↦ W n i) (fun n ↦ hα n i) (fun n ↦ hW_rec n i) n₀ k₁
      linarith [(hN_good (n₀ + k₁) (by omega)).2 i, (hN_good n₀ (by omega)).2 i]
    have htri := abs_add_le
      (X (n₀ + k₁) i - G n₀ * restartedAccum (fun n ↦ α n i) (fun n ↦ ξ n i) n₀ k₁)
      (G n₀ * restartedAccum (fun n ↦ α n i) (fun n ↦ ξ n i) n₀ k₁)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (by linarith : 0 ≤ G n₀)] at htri; nlinarith
  nlinarith

private lemma pathwise_tsitsiklis_converge {I : Type*} [Fintype I]
    {X α m ξ W : ℕ → I → ℝ} {c : ℕ → ℝ} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hα : ∀ n i, 0 ≤ α n i ∧ α n i ≤ 1) (hα_ns : ∀ i, ¬ Summable (fun n ↦ α n i))
    (hc_lim : Tendsto c atTop (𝓝 0)) (hW_lim : ∀ i, Tendsto (fun n ↦ W n i) atTop (𝓝 0))
    (hW_rec : ∀ n i, W (n + 1) i = (1 - α n i) * W n i + α n i * ξ n i)
    (hX_rec : ∀ n i, X (n + 1) i = (1 - α n i) * X n i + α n i * m n i +
      α n i * (tsitsiklisCeiling X ((1 - κ) / 2) n * ξ n i))
    (hm_bdd : ∀ n i, |m n i| ≤ κ * ‖X n‖ + c n) :
    Tendsto X atTop (𝓝 0) := by
  let ε : ℝ := (1 - κ) / 2; have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let G : ℕ → ℝ := tsitsiklisCeiling X ε
  obtain ⟨N₀, hN₀⟩ :=
    tsitsiklisCeiling_eventually_const hκ0 hκ1 hα hc_lim hW_lim hW_rec hX_rec hm_bdd
  let Gstar : ℝ := G N₀
  have hGstar1 : 1 ≤ Gstar := one_le_tsitsiklisCeiling X hε_pos.le N₀
  let θ : ℝ := (1 + κ) / 2; have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hshrink : ∀ {M : ℝ} {N₁ : ℕ},
      0 < M → N₀ ≤ N₁ → (∀ n ≥ N₁, ‖X n‖ ≤ M) →
      ∃ N₂ ≥ N₁, ∀ n ≥ N₂, ‖X n‖ ≤ θ * M := by
    intro M N₁ hM hN₁ hXM
    let η : ℝ := ((1 - κ) / 6) * M; have hη : 0 < η := by dsimp [η]; nlinarith
    let B : ℝ := κ * M + η; have hBM : B ≤ M := by dsimp [B, η]; nlinarith
    have hc_ev : ∀ᶠ n in atTop, c n ≤ η :=
      (hc_lim.eventually (gt_mem_nhds hη)).mono fun _ h ↦ h.le
    have hW_ev : ∀ᶠ n in atTop, ∀ i : I, |W n i| ≤ η / (2 * Gstar) := by
      rw [eventually_all]; intro i
      exact ((hW_lim i).eventually (Metric.ball_mem_nhds 0
        (by positivity : 0 < η / (2 * Gstar)))).mono
        fun _ hn ↦ by simpa [Real.dist_eq] using hn.le
    obtain ⟨n₀, hn₀⟩ :=
      ((eventually_ge_atTop N₁).and (hc_ev.and hW_ev)).exists_forall_of_atTop
    have hn₀_N₁ : N₁ ≤ n₀ := (hn₀ n₀ le_rfl).1
    have hprod_ev : ∀ᶠ n in atTop, ∀ i : I,
        (∏ j ∈ Finset.Ico n₀ n, (1 - α j i)) * (M - B) ≤ η := by
      rw [eventually_all]; intro i
      have hp0 := tendsto_prod_one_sub_mul_zero (fun n ↦ (hα n i).1) (hα_ns i) one_pos
        (m := n₀) (fun k _ ↦ by simpa only [one_mul] using (hα k i).2)
      have hp_mul : Tendsto (fun n ↦ (∏ j ∈ Finset.Ico n₀ n, (1 - α j i)) * (M - B))
          atTop (𝓝 0) := by simpa only [one_mul, zero_mul] using hp0.mul_const (M - B)
      exact (hp_mul.eventually (gt_mem_nhds hη)).mono fun _ h ↦ h.le
    obtain ⟨N₂, hN₂⟩ := ((eventually_ge_atTop n₀).and hprod_ev).exists_forall_of_atTop
    refine ⟨N₂, hn₀_N₁.trans (hN₂ N₂ le_rfl).1, fun n hn ↦ ?_⟩
    have hn_n₀ : n₀ ≤ n := (hN₂ n hn).1; let k : ℕ := n - n₀
    have hnk : n₀ + k = n := Nat.add_sub_cancel' hn_n₀; rw [← hnk]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hθ0.le hM.le)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    have hy_le := unroll_drift_noise_bound (x := fun r ↦ X r i) (α := fun r ↦ α r i)
      (m := fun r ↦ m r i) (ξ := fun r ↦ ξ r i) (G := Gstar) (M := M) (B := B)
      (n₀ := n₀) (k := k) (fun r ↦ hα r i)
      (fun j _ ↦ by
        have hGj : G (n₀ + j) = Gstar :=
          hN₀ (n₀ + j) (hN₁.trans (hn₀_N₁.trans (by omega)))
        simpa only [G, ε, hGj] using hX_rec (n₀ + j) i)
      ((Real.norm_eq_abs (X n₀ i) ▸ norm_le_pi_norm (X n₀) i).trans (hXM n₀ hn₀_N₁)) hBM
      (fun j _ ↦ by
        have hcj : c (n₀ + j) ≤ η := (hn₀ (n₀ + j) (Nat.le_add_right n₀ j)).2.1
        have hXj : ‖X (n₀ + j)‖ ≤ M :=
          hXM (n₀ + j) (hn₀_N₁.trans (Nat.le_add_right n₀ j))
        nlinarith [hm_bdd (n₀ + j) i, mul_le_mul_of_nonneg_left hXj hκ0])
    have hprod_k : (∏ j ∈ Finset.Ico n₀ (n₀ + k), (1 - α j i)) * (M - B) ≤ η := by
      simpa only [hnk] using (hN₂ n hn).2 i
    have hw_le : Gstar * |restartedAccum (fun r ↦ α r i) (fun r ↦ ξ r i) n₀ k| ≤ η := by
      have hrb := restartedAccum_bound (α := fun r ↦ α r i) (ξ := fun r ↦ ξ r i)
        (W := fun r ↦ W r i) (fun r ↦ hα r i) (fun r ↦ hW_rec r i) n₀ k
      have hsum : |restartedAccum (fun r ↦ α r i) (fun r ↦ ξ r i) n₀ k| ≤ η / Gstar := by
        have h2 : η / (2 * Gstar) + η / (2 * Gstar) = η / Gstar := by ring
        linarith [(hn₀ (n₀ + k) (Nat.le_add_right n₀ k)).2.2 i, (hn₀ n₀ le_rfl).2.2 i]
      calc Gstar * |restartedAccum (fun r ↦ α r i) (fun r ↦ ξ r i) n₀ k|
          ≤ Gstar * (η / Gstar) := mul_le_mul_of_nonneg_left hsum (by linarith)
        _ = η := mul_div_cancel₀ η (by linarith)
    have htri := abs_add_le
      (X (n₀ + k) i - Gstar * restartedAccum (fun r ↦ α r i) (fun r ↦ ξ r i) n₀ k)
      (Gstar * restartedAccum (fun r ↦ α r i) (fun r ↦ ξ r i) n₀ k)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Gstar)] at htri
    have hθ_eq : B + η + η = θ * M := by dsimp [B, η, θ]; ring
    linarith
  let M₀ : ℝ := (1 + ε) * Gstar; have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  have hiter : ∀ r : ℕ,
      ∃ N_r ≥ N₀, ∀ n ≥ N_r, ‖X n‖ ≤ θ ^ r * M₀ := fun r ↦ by
    induction r with
    | zero => exact ⟨N₀, le_rfl, fun n hn ↦ by
        simpa only [pow_zero, one_mul, M₀, Gstar, G, ε, ← hN₀ n hn] using
          norm_le_one_add_mul_tsitsiklisCeiling X hε_pos.le n⟩
    | succ r ihr =>
      obtain ⟨N_r, hNr0, hNr⟩ := ihr
      obtain ⟨N_next, hNnext, hstep⟩ := hshrink (mul_pos (pow_pos hθ0 r) hM₀) hNr0 hNr
      exact ⟨N_next, hNr0.trans hNnext, fun n hn ↦ by
        simpa only [pow_succ', mul_assoc] using hstep n hn⟩
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hpow0 : Tendsto (fun r : ℕ ↦ θ ^ r * M₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const M₀
  obtain ⟨r, hr⟩ := (hpow0.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨N_r, _, hNr⟩ := hiter r
  exact ⟨N_r, fun n hn ↦ by rw [dist_zero_right]; exact (hNr n hn).trans_lt hr⟩

private theorem tendsto_zero_asynchronous_contraction_core
    {Ω I : Type*} {mΩ : MeasurableSpace Ω} [Fintype I]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X F α : ℕ → Ω → I → ℝ} {c : ℕ → Ω → ℝ} {κ K : ℝ}
    (hX_adp : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ X n ω i))
    (hrec : ∀ n, ∀ᵐ ω ∂μ, ∀ i,
      X (n + 1) ω i = (1 - α n ω i) * X n ω i + α n ω i * F n ω i)
    (hα_adp : ∀ i, StronglyAdapted ℱ (fun n ω ↦ α n ω i))
    (hα_mem : ∀ n, ∀ᵐ ω ∂μ, ∀ i, 0 ≤ α n ω i ∧ α n ω i ≤ 1)
    (hα_ns : ∀ᵐ ω ∂μ, ∀ i, ¬ Summable (fun n ↦ α n ω i))
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i, Summable (fun n ↦ (α n ω i) ^ 2))
    (hF_meas : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ F n ω i))
    (hF_L2 : ∀ n i, MemLp (fun ω ↦ F n ω i) 2 μ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hK : 0 ≤ K)
    (hc_zero : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ c n ω) atTop (𝓝 0))
    (hmean : ∀ n, ∀ᵐ ω ∂μ, ∀ i,
      |μ[fun ω' ↦ F n ω' i | ℱ n] ω| ≤ κ * ‖X n ω‖ + c n ω)
    (hvar : ∀ n i,
      Var[fun ω' ↦ F n ω' i; μ | ℱ n] ≤ᵐ[μ] fun ω ↦ K * (1 + ‖X n ω‖) ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := by
  let ε : ℝ := (1 - κ) / 2; have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let G : ℕ → Ω → ℝ := fun n ω ↦ tsitsiklisCeiling (X · ω) ε n
  have hG_adp : StronglyAdapted ℱ G := stronglyAdapted_tsitsiklisCeiling hX_adp
  have hG_one : ∀ n ω, 1 ≤ G n ω :=
    fun n ω ↦ one_le_tsitsiklisCeiling (X · ω) hε_pos.le n
  have hX_le_G : ∀ n ω, ‖X n ω‖ ≤ (1 + ε) * G n ω := fun n ω ↦
    norm_le_one_add_mul_tsitsiklisCeiling (X · ω) hε_pos.le n
  let m : ℕ → I → Ω → ℝ := fun n i ↦ μ[fun ω' ↦ F n ω' i | ℱ n]
  let w : ℕ → I → Ω → ℝ := fun n i ω ↦ F n ω i - m n i ω
  let ξ : ℕ → I → Ω → ℝ := fun n i ω ↦ (G n ω)⁻¹ * w n i ω
  let W : ℕ → Ω → I → ℝ :=
    Nat.rec (fun _ _ ↦ 0) fun n Wn ω i ↦ (1 - α n ω i) * Wn ω i + α n ω i * ξ n i ω
  have hW_zero : ∀ i, ∀ᵐ ω ∂μ, Tendsto (fun n ↦ W n ω i) atTop (𝓝 0) := fun i ↦ by
    have hw_L2 : ∀ n, MemLp (w n i) 2 μ := fun n ↦
      (hF_L2 n i).sub ((hF_L2 n i).condExp one_le_two)
    have hGinv_adp : StronglyAdapted ℱ (fun n ω ↦ (G n ω)⁻¹) := fun n ↦ by
      let : MeasurableSpace Ω := ℱ n; exact (hG_adp n).measurable.inv.stronglyMeasurable
    have hGinv_bdd : ∀ n ω, |(G n ω)⁻¹| ≤ 1 := fun n ω ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hG_one n ω)))]
      exact inv_le_one_of_one_le₀ (hG_one n ω)
    have hξ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n i) := fun n ↦
      ((hGinv_adp n).mono (ℱ.mono (Nat.le_succ n))).mul
        ((hF_meas n i).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ n))))
    have hξ_L2 : ∀ n, MemLp (ξ n i) 2 μ := fun n ↦
      memLp_two_bdd_mul ((hGinv_adp n).mono (ℱ.le n)).aestronglyMeasurable (hGinv_bdd n) (hw_L2 n)
    have hw_zero : ∀ n, μ[w n i | ℱ n] =ᵐ[μ] 0 := fun n ↦ by
      have hm_ce := condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_condExp
        (integrable_condExp (μ := μ) (m := ℱ n) (f := fun ω' ↦ F n ω' i))
      filter_upwards [condExp_sub (f := fun ω' ↦ F n ω' i) (g := m n i)
        ((hF_L2 n i).integrable one_le_two) integrable_condExp (ℱ n)] with ω hsub
      change (μ[(fun ω' ↦ F n ω' i) - m n i | ℱ n]) ω = 0
      rw [hsub]; simp only [Pi.sub_apply, m, hm_ce, sub_self]
    have hξ_zero : ∀ n, μ[ξ n i | ℱ n] =ᵐ[μ] 0 := fun n ↦ by
      change μ[(fun ω ↦ (G n ω)⁻¹) * w n i | ℱ n] =ᵐ[μ] 0
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hGinv_adp n)
        ((hξ_L2 n).integrable one_le_two) ((hw_L2 n).integrable one_le_two), hw_zero n]
        with ω hp hz
      simp only [Pi.mul_apply, Pi.zero_apply] at hp hz ⊢; rw [hp, hz, mul_zero]
    have hξ_var : ∀ n,
        μ[fun ω ↦ (ξ n i ω) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ 9 * K := fun n ↦ by
      have hfun_eq : (fun ω' ↦ (ξ n i ω') ^ 2) =
          ((fun ω' ↦ (G n ω')⁻¹) ^ 2) * (fun ω' ↦ (w n i ω') ^ 2) := by
        ext ω'; simp [ξ, mul_pow]
      have hsq_int :
          Integrable (((fun ω' ↦ (G n ω')⁻¹) ^ 2) * (fun ω' ↦ (w n i ω') ^ 2)) μ :=
        hfun_eq ▸ (hξ_L2 n).integrable_sq
      have hpull := condExp_mul_of_stronglyMeasurable_left ((hGinv_adp n).pow 2) hsq_int
        (hw_L2 n).integrable_sq
      filter_upwards [hpull, hvar n i] with ω hp hv
      rw [hfun_eq]
      change (μ[((fun ω' ↦ (G n ω')⁻¹) ^ 2) *
          (fun ω' ↦ (w n i ω') ^ 2) | ℱ n]) ω ≤ 9 * K
      rw [hp]; simp only [Pi.mul_apply, Pi.pow_apply]
      have hG_ne : G n ω ≠ 0 := by linarith [hG_one n ω]
      have hlin : 1 + ‖X n ω‖ ≤ 3 * G n ω := by
        have := hX_le_G n ω; dsimp only [ε] at this; nlinarith [hG_one n ω, hκ0]
      have hsq_le : (1 + ‖X n ω‖) ^ 2 ≤ 9 * (G n ω) ^ 2 := by
        nlinarith [show 0 ≤ 1 + ‖X n ω‖ by positivity]
      calc (G n ω)⁻¹ ^ 2 * Var[fun ω' ↦ F n ω' i; μ | ℱ n] ω
          ≤ (G n ω)⁻¹ ^ 2 * (K * (1 + ‖X n ω‖) ^ 2) := by gcongr
        _ ≤ (G n ω)⁻¹ ^ 2 * (K * (9 * (G n ω) ^ 2)) := by gcongr
        _ = 9 * K := by
            rw [show (G n ω)⁻¹ ^ 2 * (K * (9 * (G n ω) ^ 2)) =
                9 * K * ((G n ω)⁻¹ * G n ω) ^ 2 by ring,
              inv_mul_cancel₀ hG_ne, one_pow, mul_one]
    have hacc := ae_tendsto_zero_noise_accumulator_on_event (W := fun n ω ↦ W n ω i)
      (C := 9 * K) (by positivity) (hα_adp i) (fun n ↦ (hα_mem n).mono fun _ h ↦ h i)
      hξ_meas hξ_L2 hξ_zero hξ_var stronglyMeasurable_zero MemLp.zero (fun _ ↦ EventuallyEq.rfl)
    filter_upwards [hacc, hα_ns, hα_sq] with ω hω hns hsq using hω (hns i) (hsq i)
  filter_upwards [ae_all_iff.mpr hW_zero, hα_ns, hc_zero,
    ae_all_iff.mpr fun n ↦ (hα_mem n).and ((hrec n).and (hmean n))]
    with ω hWω hα_nsω hcω hall
  exact pathwise_tsitsiklis_converge hκ0 hκ1 (fun n i ↦ (hall n).1 i) hα_nsω hcω hWω
    (fun _ _ ↦ rfl)
    (fun n i ↦ by
      have hG_ne : G n ω ≠ 0 := by linarith [hG_one n ω]
      rw [(hall n).2.1 i]; dsimp only [G, ε, ξ, w]
      calc (1 - α n ω i) * X n ω i + α n ω i * F n ω i
          = (1 - α n ω i) * X n ω i + α n ω i * m n i ω +
              α n ω i * ((G n ω * (G n ω)⁻¹) * (F n ω i - m n i ω)) := by
              rw [mul_inv_cancel₀ hG_ne, one_mul]; ring
        _ = _ := by dsimp only [G, ε]; ring)
    (fun n i ↦ (hall n).2.2 i)

/-- **Tsitsiklis–Singh asynchronous sup-norm contractive stochastic approximation theorem**:
on a finite measure space with finite coordinate set `I`, suppose `X` evolves via
`X (n + 1) ω i = (1 - α n ω i) * X n ω i + α n ω i * F n ω i`, where each coordinate
step-size schedule `α · · i` satisfies `IsAdaptedRobbinsMonro`, `X 0` is `ℱ 0`-strongly
measurable, `F n · i ∈ L²(ℱ (n + 1))`, `|𝔼[F n · i | ℱ n]| ≤ κ ‖X n‖ + c n` a.e.
with `0 ≤ κ < 1` and `c n → 0` a.s., and `Var[F n · i; μ | ℱ n] ≤ K (1 + κ ‖X n‖)²`
a.e. (`0 ≤ K`). Then `X n ω → 0` in `I → ℝ` almost everywhere. -/
theorem tendsto_zero_asynchronous_contraction {Ω I : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype I] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X F α : ℕ → Ω → I → ℝ} {c : ℕ → Ω → ℝ} {κ K : ℝ}
    (hX0 : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ X 0 ω i))
    (hrec : ∀ n ω i, X (n + 1) ω i = (1 - α n ω i) * X n ω i + α n ω i * F n ω i)
    (hα : ∀ i, IsAdaptedRobbinsMonro (fun n ω ↦ α n ω i) ℱ μ)
    (hF_meas : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ F n ω i))
    (hF_L2 : ∀ n i, MemLp (fun ω ↦ F n ω i) 2 μ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hK : 0 ≤ K)
    (hc_zero : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ c n ω) atTop (𝓝 0))
    (hmean : ∀ n i,
      (fun ω ↦ |μ[fun ω' ↦ F n ω' i | ℱ n] ω|) ≤ᵐ[μ]
        fun ω ↦ κ * ‖X n ω‖ + c n ω)
    (hvar : ∀ n i,
      Var[fun ω' ↦ F n ω' i; μ | ℱ n] ≤ᵐ[μ]
        fun ω ↦ K * (1 + κ * ‖X n ω‖) ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := by
  have hX_adp : ∀ n i, StronglyMeasurable[ℱ n] (fun ω ↦ X n ω i) := fun n ↦ by
    induction n with
    | zero => exact hX0
    | succ n ih =>
      intro i
      have hα1 := ((hα i).stronglyAdapted n).mono (ℱ.mono (Nat.le_succ n))
      have hX1 := (ih i).mono (ℱ.mono (Nat.le_succ n))
      rw [show (fun ω ↦ X (n + 1) ω i) =
          fun ω ↦ (1 - α n ω i) * X n ω i + α n ω i * F n ω i from
        funext fun ω ↦ hrec n ω i]
      exact ((stronglyMeasurable_const.sub hα1).mul hX1).add (hα1.mul (hF_meas n i))
  refine tendsto_zero_asynchronous_contraction_core hX_adp
    (fun n ↦ ae_of_all μ fun ω i ↦ hrec n ω i) (fun i ↦ (hα i).stronglyAdapted)
    (fun n ↦ ae_of_all μ fun ω i ↦ (hα i).2.1 n ω)
    (ae_all_iff.mpr fun i ↦ (hα i).ae_not_summable)
    (ae_all_iff.mpr fun i ↦ (hα i).ae_summable_sq)
    hF_meas hF_L2 hκ0 hκ1 hK hc_zero (fun n ↦ ae_all_iff.mpr (hmean n)) fun n i ↦
    (hvar n i).mono fun ω hω ↦ hω.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg (X n ω)]) 2) hK)

/-- Coordinatewise form of `ProbabilityTheory.tendsto_zero_asynchronous_contraction`: under the
same hypotheses, for every coordinate `i : I`, `X n ω i → 0` almost everywhere. -/
theorem tendsto_zero_asynchronous_contraction_apply {Ω I : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype I] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X F α : ℕ → Ω → I → ℝ} {c : ℕ → Ω → ℝ} {κ K : ℝ}
    (hX0 : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ X 0 ω i))
    (hrec : ∀ n ω i, X (n + 1) ω i = (1 - α n ω i) * X n ω i + α n ω i * F n ω i)
    (hα : ∀ i, IsAdaptedRobbinsMonro (fun n ω ↦ α n ω i) ℱ μ)
    (hF_meas : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ F n ω i))
    (hF_L2 : ∀ n i, MemLp (fun ω ↦ F n ω i) 2 μ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hK : 0 ≤ K)
    (hc_zero : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ c n ω) atTop (𝓝 0))
    (hmean : ∀ n i,
      (fun ω ↦ |μ[fun ω' ↦ F n ω' i | ℱ n] ω|) ≤ᵐ[μ]
        fun ω ↦ κ * ‖X n ω‖ + c n ω)
    (hvar : ∀ n i,
      Var[fun ω' ↦ F n ω' i; μ | ℱ n] ≤ᵐ[μ] fun ω ↦ K * (1 + κ * ‖X n ω‖) ^ 2)
    (i : I) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω i) atTop (𝓝 0) :=
  (tendsto_zero_asynchronous_contraction hX0 hrec hα hF_meas hF_L2 hκ0 hκ1 hK
    hc_zero hmean hvar).mono fun _ hω ↦ (tendsto_pi_nhds.mp hω) i

end AsynchronousContraction

section AsyncContractionBundle

/-- Predicate bundling the Bertsekas–Tsitsiklis / Singh–Jaakkola–Littman–Szepesvári
asynchronous stochastic contraction assumptions for step sizes `α`, iterates `Δ`, operator
samples `F`, vanishing slack `c`, contraction factor `β ∈ [0, 1)`, and variance growth
constant `K ≥ 0` on a filtered measure space `(ℱ, P)`. -/
@[expose] def IsAsyncContraction {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    (α Δ F : ℕ → Ω → S → ℝ) (c : ℕ → Ω → ℝ) (β K : ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop :=
  (∀ t, Measurable[ℱ t] (α t)) ∧ (∀ t, Measurable[ℱ t] (Δ t)) ∧
  (∀ t, Measurable[ℱ (t + 1)] (F t)) ∧ (∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) ∧
  (∀ t, ∀ᵐ ω ∂P, ∀ s,
    Δ (t + 1) ω s = (1 - α t ω s) * Δ t ω s + α t ω s * F t ω s) ∧
  (∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s) ∧
  (∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1) ∧
  (∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s)) ∧
  (∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2)) ∧ 0 ≤ β ∧ β < 1 ∧
  (∀ t, ∀ᵐ ω ∂P, ∀ s,
    |P[fun ω' ↦ F t ω' s | ℱ t] ω| ≤ β * ‖Δ t ω‖ + c t ω) ∧
  (∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0)) ∧ 0 ≤ K ∧
  (∀ t, ∀ᵐ ω ∂P, ∀ s,
    P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
      K * (1 + ‖Δ t ω‖) ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.IsAsyncContraction`. -/
theorem isAsyncContraction_def {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    (α Δ F : ℕ → Ω → S → ℝ) (c : ℕ → Ω → ℝ) (β K : ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsAsyncContraction α Δ F c β K ℱ P =
      ((∀ t, Measurable[ℱ t] (α t)) ∧ (∀ t, Measurable[ℱ t] (Δ t)) ∧
      (∀ t, Measurable[ℱ (t + 1)] (F t)) ∧ (∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s,
        Δ (t + 1) ω s = (1 - α t ω s) * Δ t ω s + α t ω s * F t ω s) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1) ∧
      (∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s)) ∧
      (∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2)) ∧ 0 ≤ β ∧ β < 1 ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s,
        |P[fun ω' ↦ F t ω' s | ℱ t] ω| ≤ β * ‖Δ t ω‖ + c t ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0)) ∧ 0 ≤ K ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s,
        P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
          K * (1 + ‖Δ t ω‖) ^ 2)) := rfl

/-- Characterization of `ProbabilityTheory.IsAsyncContraction` by unfolding its adaptedness,
`L²`, recursion, Robbins–Monro step-size, contraction, and conditional variance conditions. -/
@[grind =]
theorem isAsyncContraction_iff {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    {α Δ F : ℕ → Ω → S → ℝ} {c : ℕ → Ω → ℝ} {β K : ℝ}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} :
    IsAsyncContraction α Δ F c β K ℱ P ↔
      (∀ t, Measurable[ℱ t] (α t)) ∧ (∀ t, Measurable[ℱ t] (Δ t)) ∧
      (∀ t, Measurable[ℱ (t + 1)] (F t)) ∧ (∀ t s, MemLp (fun ω ↦ F t ω s) 2 P) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s,
        Δ (t + 1) ω s = (1 - α t ω s) * Δ t ω s + α t ω s * F t ω s) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s) ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1) ∧
      (∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s)) ∧
      (∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2)) ∧ 0 ≤ β ∧ β < 1 ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s,
        |P[fun ω' ↦ F t ω' s | ℱ t] ω| ≤ β * ‖Δ t ω‖ + c t ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0)) ∧ 0 ≤ K ∧
      (∀ t, ∀ᵐ ω ∂P, ∀ s,
        P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
          K * (1 + ‖Δ t ω‖) ^ 2) := Iff.rfl

/-- **Asynchronous stochastic contraction convergence theorem** (Bertsekas–Tsitsiklis Prop. 4.5
/ Singh–Jaakkola–Littman–Szepesvári Lemma 1): predicate-unfolded form under a.e. recursion,
a.e. step-size bounds, and quadratic conditional variance
`Var(F_t(s) | ℱ_t) ≤ K (1 + ‖Δ_t‖)^2`. -/
theorem tendsto_zero_ae_of_async_contraction
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {α Δ F : ℕ → Ω → S → ℝ} {c : ℕ → Ω → ℝ} {β K : ℝ}
    (hℱ_α : ∀ t, Measurable[ℱ t] (α t))
    (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t))
    (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t))
    (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P)
    (hrec : ∀ t, ∀ᵐ ω ∂P, ∀ s,
      Δ (t + 1) ω s = (1 - α t ω s) * Δ t ω s + α t ω s * F t ω s)
    (hα_nonneg : ∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s)
    (hα_le_one : ∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1)
    (hα_div : ∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s))
    (hα_sq : ∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2))
    (hβ_nn : 0 ≤ β) (hβ_lt : β < 1)
    (hcond_mean : ∀ t, ∀ᵐ ω ∂P, ∀ s,
      |P[fun ω' ↦ F t ω' s | ℱ t] ω| ≤ β * ‖Δ t ω‖ + c t ω)
    (hc_lim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0))
    (hK_nn : 0 ≤ K)
    (hcond_var : ∀ t, ∀ᵐ ω ∂P, ∀ s,
      P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
        K * (1 + ‖Δ t ω‖) ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ Δ t ω) atTop (𝓝 0) :=
  tendsto_zero_asynchronous_contraction_core
    (fun t s ↦ ((measurable_pi_apply s).comp (hℱ_Δ t)).stronglyMeasurable) hrec
    (fun s t ↦ ((measurable_pi_apply s).comp (hℱ_α t)).stronglyMeasurable)
    (fun t ↦ (hα_nonneg t).and (hα_le_one t) |>.mono fun _ ⟨h0, h1⟩ s ↦ ⟨h0 s, h1 s⟩)
    hα_div hα_sq (fun t s ↦ ((measurable_pi_apply s).comp (hℱ_F t)).stronglyMeasurable) hF_L2
    hβ_nn hβ_lt hK_nn hc_lim hcond_mean fun t s ↦ (hcond_var t).mono fun _ hω ↦ hω s

/-- Sup-norm form of `ProbabilityTheory.tendsto_zero_ae_of_async_contraction`: under the same
hypotheses, `‖Δ t ω‖ → 0` almost surely. -/
theorem tendsto_norm_zero_ae_of_async_contraction
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {α Δ F : ℕ → Ω → S → ℝ} {c : ℕ → Ω → ℝ} {β K : ℝ}
    (hℱ_α : ∀ t, Measurable[ℱ t] (α t))
    (hℱ_Δ : ∀ t, Measurable[ℱ t] (Δ t))
    (hℱ_F : ∀ t, Measurable[ℱ (t + 1)] (F t))
    (hF_L2 : ∀ t s, MemLp (fun ω ↦ F t ω s) 2 P)
    (hrec : ∀ t, ∀ᵐ ω ∂P, ∀ s,
      Δ (t + 1) ω s = (1 - α t ω s) * Δ t ω s + α t ω s * F t ω s)
    (hα_nonneg : ∀ t, ∀ᵐ ω ∂P, ∀ s, 0 ≤ α t ω s)
    (hα_le_one : ∀ t, ∀ᵐ ω ∂P, ∀ s, α t ω s ≤ 1)
    (hα_div : ∀ᵐ ω ∂P, ∀ s, ¬ Summable (fun t ↦ α t ω s))
    (hα_sq : ∀ᵐ ω ∂P, ∀ s, Summable (fun t ↦ α t ω s ^ 2))
    (hβ_nn : 0 ≤ β) (hβ_lt : β < 1)
    (hcond_mean : ∀ t, ∀ᵐ ω ∂P, ∀ s,
      |P[fun ω' ↦ F t ω' s | ℱ t] ω| ≤ β * ‖Δ t ω‖ + c t ω)
    (hc_lim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0))
    (hK_nn : 0 ≤ K)
    (hcond_var : ∀ t, ∀ᵐ ω ∂P, ∀ s,
      P[fun ω' ↦ (F t ω' s - P[fun ω'' ↦ F t ω'' s | ℱ t] ω') ^ 2 | ℱ t] ω ≤
        K * (1 + ‖Δ t ω‖) ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖Δ t ω‖) atTop (𝓝 0) :=
  (tendsto_zero_ae_of_async_contraction hℱ_α hℱ_Δ hℱ_F hF_L2 hrec hα_nonneg hα_le_one
    hα_div hα_sq hβ_nn hβ_lt hcond_mean hc_lim hK_nn hcond_var).mono fun _ hω ↦
    tendsto_zero_iff_norm_tendsto_zero.mp hω

/-- Almost-sure convergence of `Δ t` to `0` from `ProbabilityTheory.IsAsyncContraction`. -/
theorem IsAsyncContraction.ae_tendsto_zero
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {α Δ F : ℕ → Ω → S → ℝ} {c : ℕ → Ω → ℝ} {β K : ℝ}
    (h : IsAsyncContraction α Δ F c β K ℱ P) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ Δ t ω) atTop (𝓝 0) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact tendsto_zero_ae_of_async_contraction h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15

/-- Almost-sure sup-norm convergence `‖Δ t‖ → 0` from
`ProbabilityTheory.IsAsyncContraction`. -/
theorem IsAsyncContraction.ae_tendsto_norm_zero
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {α Δ F : ℕ → Ω → S → ℝ} {c : ℕ → Ω → ℝ} {β K : ℝ}
    (h : IsAsyncContraction α Δ F c β K ℱ P) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖Δ t ω‖) atTop (𝓝 0) :=
  h.ae_tendsto_zero.mono fun _ hω ↦ tendsto_zero_iff_norm_tendsto_zero.mp hω

end AsyncContractionBundle

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma measurable_bool_real (f : Bool → ℝ) : Measurable f := measurable_of_countable f

private def asyncFairCoinMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

private lemma isProbabilityMeasure_asyncFairCoinMeasure :
    IsProbabilityMeasure asyncFairCoinMeasure where
  measure_univ := by
    simp only [asyncFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_asyncFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂asyncFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [asyncFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
      (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]; ring

private def asyncFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => inferInstance
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' | 0 => bot_le | _ + 1 => le_rfl

example :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X F α : ℕ → Bool → Fin 2 → ℝ), IsProbabilityMeasure μ ∧
      (∀ i, IsAdaptedRobbinsMonro (fun n b ↦ α n b i) ℱ μ) ∧
      IsAsyncContraction α X F 0 (1 / 2) 1 ℱ μ ∧
      α 0 true 0 ≠ α 0 true 1 ∧ ‖X 0 true‖ = 2 ∧
      Var[fun b ↦ F 0 b 0; μ | ℱ 0] true = 1 ∧
      (∀ n b i, X (n + 1) b i = (1 - α n b i) * X n b i + α n b i * F n b i) ∧
      (∀ᵐ b ∂μ, Tendsto (fun n ↦ X n b) atTop (𝓝 0)) := by
  let : IsProbabilityMeasure asyncFairCoinMeasure := isProbabilityMeasure_asyncFairCoinMeasure
  let α : ℕ → Bool → Fin 2 → ℝ := fun n _ i ↦
    if i = 0 then 1 / (((n + 1 : ℕ) : ℝ) + 1) else 1 / (((n + 2 : ℕ) : ℝ) + 1)
  let F : ℕ → Bool → Fin 2 → ℝ | 0, b, _ => if b then 1 else -1 | _ + 1, _, _ => 0
  let X : ℕ → Bool → Fin 2 → ℝ :=
    Nat.rec (fun _ _ ↦ 2) fun n Xn b i ↦ (1 - α n b i) * Xn b i + α n b i * F n b i
  have hα_rm : ∀ i : Fin 2, IsAdaptedRobbinsMonro (fun n b ↦ α n b i)
      asyncFairCoinFiltration asyncFairCoinMeasure := fun i ↦ by
    fin_cases i
    · exact (isRobbinsMonroStepSize_one_div_succ.shift 1).isAdaptedRobbinsMonro
        (fun n ↦ div_le_one_of_le₀ (by linarith) (by positivity)) _ _
    · exact (isRobbinsMonroStepSize_one_div_succ.shift 2).isAdaptedRobbinsMonro
        (fun n ↦ div_le_one_of_le₀ (by linarith) (by positivity)) _ _
  have hX0_norm : ‖X 0 true‖ = 2 := le_antisymm
    ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by norm_num [X])
    (by
      have h0 := norm_le_pi_norm (X 0 true) 0
      change |(2 : ℝ)| ≤ ‖X 0 true‖ at h0; simpa using h0)
  have hvar0 : ∀ i : Fin 2,
      Var[fun b ↦ F 0 b i; asyncFairCoinMeasure | asyncFairCoinFiltration 0] = fun _ ↦ 1 :=
    fun i ↦ by
      change Var[fun b ↦ F 0 b i; asyncFairCoinMeasure | ⊥] = fun _ ↦ 1
      rw [condVar_bot (measurable_bool_real _).aemeasurable]; ext _
      rw [variance_eq_integral (measurable_bool_real _).aemeasurable,
        integral_asyncFairCoinMeasure, integral_asyncFairCoinMeasure]; norm_num [F]
  have hmean : ∀ n (i : Fin 2),
      (fun b ↦ |asyncFairCoinMeasure[fun b' ↦ F n b' i | asyncFairCoinFiltration n] b|) ≤ᵐ[
        asyncFairCoinMeasure] fun b ↦ (1 / 2 : ℝ) * ‖X n b‖ + 0 := fun n i ↦ by
    cases n with
    | zero =>
      change (fun b ↦ |asyncFairCoinMeasure[fun b' ↦ F 0 b' i | ⊥] b|) ≤ᵐ[
        asyncFairCoinMeasure] _
      rw [condExp_bot, integral_asyncFairCoinMeasure]; norm_num [F]
      exact ae_of_all _ fun b ↦ by positivity
    | succ k =>
      change (fun b ↦ |asyncFairCoinMeasure[(0 : Bool → ℝ) | _] b|) ≤ᵐ[
        asyncFairCoinMeasure] _
      rw [condExp_zero]
      exact ae_of_all _ fun b ↦ by simp only [Pi.zero_apply, abs_zero, add_zero]; positivity
  have hvar : ∀ n (i : Fin 2),
      Var[fun b' ↦ F n b' i; asyncFairCoinMeasure | asyncFairCoinFiltration n] ≤ᵐ[
        asyncFairCoinMeasure] fun b ↦ 1 * (1 + (1 / 2 : ℝ) * ‖X n b‖) ^ 2 := fun n i ↦ by
    cases n with
    | zero =>
      rw [hvar0 i]; exact ae_of_all _ fun b ↦ by nlinarith [norm_nonneg (X 0 b)]
    | succ k =>
      change Var[fun _ ↦ (0 : ℝ); asyncFairCoinMeasure | _] ≤ᵐ[asyncFairCoinMeasure] _
      rw [condVar_const (asyncFairCoinFiltration.le (k + 1)) 0]
      exact ae_of_all _ fun b ↦ by positivity
  have hF_L2 : ∀ n (i : Fin 2), MemLp (fun b ↦ F n b i) 2 asyncFairCoinMeasure := fun n i ↦
    MemLp.of_bound (measurable_bool_real _).stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun b ↦ by cases n <;> cases b <;> norm_num [F])
  have hasync : IsAsyncContraction α X F 0 (1 / 2) 1 asyncFairCoinFiltration
      asyncFairCoinMeasure := isAsyncContraction_iff.mpr
    ⟨fun _ ↦ measurable_const,
      fun t ↦ by
        cases t with
        | zero => exact measurable_const
        | succ _ => exact measurable_pi_iff.mpr fun _ ↦ measurable_bool_real _,
      fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_bool_real _, hF_L2,
      fun _ ↦ ae_of_all _ fun _ _ ↦ rfl,
      fun t ↦ ae_of_all _ fun b i ↦ (hα_rm i).nonneg t b,
      fun t ↦ ae_of_all _ fun b i ↦ (hα_rm i).le_one t b,
      ae_all_iff.mpr fun i ↦ (hα_rm i).ae_not_summable,
      ae_all_iff.mpr fun i ↦ (hα_rm i).ae_summable_sq, by norm_num, by norm_num,
      fun t ↦ ae_all_iff.mpr (hmean t), ae_of_all _ fun _ ↦ tendsto_const_nhds, zero_le_one,
      fun t ↦ ae_all_iff.mpr fun i ↦ (hvar t i).mono fun b hb ↦
        hb.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg (X t b)]) 2) zero_le_one)⟩
  exact ⟨asyncFairCoinMeasure, asyncFairCoinFiltration, X, F, α,
    isProbabilityMeasure_asyncFairCoinMeasure, hα_rm, hasync, by norm_num [α], hX0_norm,
    congr_fun (hvar0 0) true, fun _ _ _ ↦ rfl,
    tendsto_zero_asynchronous_contraction (ℱ := asyncFairCoinFiltration)
      (μ := asyncFairCoinMeasure) (X := X) (F := F) (α := α) (c := fun _ _ ↦ 0)
      (κ := 1 / 2) (K := 1) (fun _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ rfl) hα_rm
      (fun _ _ ↦ (measurable_bool_real _).stronglyMeasurable) hF_L2 (by norm_num) (by norm_num)
      zero_le_one (ae_of_all _ fun _ ↦ tendsto_const_nhds) hmean hvar⟩

/-- **Sharpness of strict contraction (`κ < 1`)**: at the boundary `κ = 1`, even with noiseless
updates (`K = 0`, `c = 0`) and harmonic Robbins–Monro step sizes on `Bool`, `X n ω ≡ 1`
satisfies all remaining hypotheses of `tendsto_zero_asynchronous_contraction` yet fails to
converge to `0`. -/
theorem exists_noncontractive_kappa_one_not_tendsto_zero :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X α : ℕ → Bool → Fin 1 → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ i, IsAdaptedRobbinsMonro (fun n b ↦ α n b i) ℱ μ) ∧
      (∀ n b i, X (n + 1) b i = (1 - α n b i) * X n b i + α n b i * X n b i) ∧
      (∀ n i,
        (fun b ↦ |μ[fun b' ↦ X n b' i | ℱ n] b|) ≤ᵐ[μ] fun b ↦ 1 * ‖X n b‖) ∧
      (∀ n i, Var[fun b' ↦ X n b' i; μ | ℱ n] ≤ᵐ[μ] 0) ∧
      ∀ b, ¬ Tendsto (fun n ↦ X n b) atTop (𝓝 0) := by
  let : IsProbabilityMeasure asyncFairCoinMeasure := isProbabilityMeasure_asyncFairCoinMeasure
  let X : ℕ → Bool → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let α : ℕ → Bool → Fin 1 → ℝ := fun n _ _ ↦ 1 / ((n : ℝ) + 1)
  have hα_rm : ∀ i : Fin 1, IsAdaptedRobbinsMonro (fun n b ↦ α n b i)
      asyncFairCoinFiltration asyncFairCoinMeasure := fun _ ↦
    isRobbinsMonroStepSize_one_div_succ.isAdaptedRobbinsMonro
      (fun n ↦ (div_le_one (by positivity)).mpr (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)) _ _
  refine ⟨asyncFairCoinMeasure, asyncFairCoinFiltration, X, α,
    isProbabilityMeasure_asyncFairCoinMeasure, hα_rm, fun _ _ _ ↦ by simp [X],
    fun n i ↦ ?_, fun n i ↦ ?_, fun b hlim ↦ ?_⟩
  · rw [condExp_const (asyncFairCoinFiltration.le n) (1 : ℝ)]
    exact ae_of_all _ fun b ↦ by
      have h0 := norm_le_pi_norm (X n b) i
      change |(1 : ℝ)| ≤ ‖X n b‖ at h0; norm_num at h0 ⊢; exact h0
  · rw [show (fun b' : Bool ↦ X n b' i) = fun _ ↦ (1 : ℝ) from rfl,
      condVar_const (asyncFairCoinFiltration.le n) 1]
  · have h1 : (1 : ℝ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds ((tendsto_pi_nhds.mp hlim) 0)
    norm_num at h1

/-- **Sharpness of step-size non-summability (`¬ Summable α`)**: for the summable step-size
sequence `α_n = 1 / ((n + 2)(n + 3)) ∈ (0, 1]` (`∑ α_n = 1 / 2 < ∞`, `∑ α_n² < ∞`),
even under exact zero-drift zero-noise contraction `X_{n+1} = (1 - α_n) X_n` (`κ = 0`,
`F = 0`), starting at `X_0 = 1` gives `X_n ≥ 1 / 2` for all `n` and hence `X_n ↛ 0`. -/
theorem exists_summable_stepSize_contraction_not_tendsto_zero :
    ∃ (α X : ℕ → ℝ),
      (∀ n, 0 < α n ∧ α n ≤ 1) ∧ Summable α ∧ Summable (fun n ↦ α n ^ 2) ∧
      X 0 = 1 ∧ (∀ n, X (n + 1) = (1 - α n) * X n) ∧
      (∀ n, 1 / 2 ≤ X n) ∧ ¬ Tendsto X atTop (𝓝 0) := by
  let α : ℕ → ℝ := fun n ↦ 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3))
  let X : ℕ → ℝ := Nat.rec 1 fun n xn ↦ (1 - α n) * xn
  have hα_pos : ∀ n, 0 < α n := fun _ ↦ by dsimp [α]; positivity
  have hα_le1 : ∀ n, α n ≤ 1 := fun n ↦
    (div_le_one (by positivity)).mpr (by nlinarith : (1 : ℝ) ≤ _)
  have hsum_range : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, α k = 1 / 2 - 1 / ((N : ℝ) + 2) := fun N ↦ by
    have htele : ∀ k : ℕ,
        α k = 1 / ((k : ℝ) + 2) - 1 / (((k + 1 : ℕ) : ℝ) + 2) := fun k ↦ by
      dsimp [α]; push_cast; field_simp; ring
    rw [Finset.sum_congr rfl fun k _ ↦ htele k,
      Finset.sum_range_sub' fun k ↦ 1 / ((k : ℝ) + 2)]
    norm_num
  have hα_hasSum : HasSum α (1 / 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ (hα_pos n).le]
    have h0 : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun N ↦ by dsimp; push_cast; ring
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0).congr fun N ↦ (hsum_range N).symm
  have hα_sq : Summable (fun n ↦ α n ^ 2) := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ by nlinarith [hα_pos n, hα_le1 n]) hα_hasSum.summable
  have hX_ge : ∀ n : ℕ, 1 - ∑ k ∈ Finset.range n, α k ≤ X n := fun n ↦ by
    induction n with
    | zero => simp [X]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      change 1 - (∑ k ∈ Finset.range n, α k + α n) ≤ (1 - α n) * X n
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, α k :=
        Finset.sum_nonneg fun k _ ↦ (hα_pos k).le
      exact (by nlinarith [hα_pos n] : 1 - (∑ k ∈ Finset.range n, α k + α n) ≤
        (1 - α n) * (1 - ∑ k ∈ Finset.range n, α k)).trans
        (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hα_le1 n)))
  have hhalf : ∀ n, 1 / 2 ≤ X n := fun n ↦ by
    have h1 := hX_ge n; rw [hsum_range n] at h1
    linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) by positivity]
  refine ⟨α, X, fun n ↦ ⟨hα_pos n, hα_le1 n⟩, hα_hasSum.summable, hα_sq, rfl,
    fun _ ↦ rfl, hhalf, fun hlim ↦ by have := ge_of_tendsto' hlim hhalf; norm_num at this⟩

end Witnesses

end ProbabilityTheory

end
