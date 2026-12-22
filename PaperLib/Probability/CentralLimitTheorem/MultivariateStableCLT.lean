module

public import PaperLib.Probability.Distributions.MultivariateStable

import PaperLib.Probability.CentralLimitTheorem.TriangularArrayCLT

/-!
# Multivariate Stable Polar Tail Characterization and Forward Asymptotics

Develops the polar regular-variation tail characterization of multivariate $\alpha$-stable laws
($\alpha \in (0, 2)$) on a finite-dimensional real inner product space $E$, connecting
`ProbabilityTheory.multivariateStableMeasure` with the infinitely divisible triangular array CLT
(`PaperLib.Probability.CentralLimitTheorem.TriangularArrayCLT`); domain-of-attraction theorems
and the strict stability characterization live in
`PaperLib.Probability.CentralLimitTheorem.MultivariateStableAttraction`:

1. **Polar tail condition** (`ProbabilityTheory.HasMultivariateStableTail`): for every $x > 0$ and
   Borel set $B \subseteq E$ whose trace on the unit sphere $S_E$ has $\Gamma$-null relative
   boundary, $n\,\mu(\{y : \|y\| > n^{1/\alpha} x,\; y/\|y\| \in B\}) \to
   \widetilde{C}_\alpha x^{-\alpha} \Gamma(B)$, together with `HasLaw` and continuous-$r$
   equivalences.
2. **Forward polar tail asymptotic**
   (`ProbabilityTheory.hasMultivariateStableTail_multivariateStableMeasure`): every strict (or
   centered at $\alpha = 1$) multivariate $\alpha$-stable law satisfies
   `HasMultivariateStableTail` with its spectral measure $\Gamma$, via vague convergence away from
   zero of the rescaled Lévy triplet, together with random-variable, symmetric, and continuous-$r$
   corollaries.

## Main declarations

* `ProbabilityTheory.HasMultivariateStableTail`,
  `ProbabilityTheory.hasMultivariateStableTail_def`,
  `ProbabilityTheory.hasMultivariateStableTail_iff`,
  `ProbabilityTheory.HasLaw.tendsto_nat_mul_norm_gt_inter`,
  `ProbabilityTheory.hasMultivariateStableTail_iff_hasLaw`,
  `ProbabilityTheory.tendsto_rpow_mul_norm_gt_inter_of_discrete`.
* `ProbabilityTheory.hasMultivariateStableTail_multivariateStableMeasure`,
  `ProbabilityTheory.tendsto_nat_mul_norm_gt_inter_multivariateStableMeasure`,
  `ProbabilityTheory.tendsto_nat_mul_norm_gt_inter_of_isSymmetric`,
  `ProbabilityTheory.tendsto_rpow_mul_norm_gt_inter_multivariateStableMeasure`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Polar tail characterization -/

section PolarTailPredicate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Polar regular-variation tail condition for a measure `μ` with index `α` and spectral measure
`Γ` on a normed space `E`: for every `x > 0` and Borel set `B` whose trace on the unit sphere has
`Γ`-null spherical frontier, `(n : ℝ) * μ.real {y | n^(1/α) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B}`
converges to `twoSidedStableTailConst α * x ^ (-α) * Γ.real B`. -/
def HasMultivariateStableTail (μ : Measure E) (α : ℝ) (Γ : Measure E) : Prop :=
  ∀ {x : ℝ}, 0 < x → ∀ {B : Set E}, MeasurableSet B →
    Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0 →
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * μ.real {y : E | (n : ℝ) ^ (1 / α) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B})
      atTop (𝓝 (twoSidedStableTailConst α * x ^ (-α) * Γ.real B))

/-- Defining equivalence for `ProbabilityTheory.HasMultivariateStableTail`. -/
theorem hasMultivariateStableTail_def (μ : Measure E) (α : ℝ) (Γ : Measure E) :
    HasMultivariateStableTail μ α Γ ↔
      ∀ {x : ℝ}, 0 < x → ∀ {B : Set E}, MeasurableSet B →
        Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0 →
        Tendsto
          (fun n : ℕ ↦
            (n : ℝ) * μ.real {y : E | (n : ℝ) ^ (1 / α) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B})
          atTop (𝓝 (twoSidedStableTailConst α * x ^ (-α) * Γ.real B)) := by
  rfl

/-- Characterization of `ProbabilityTheory.HasMultivariateStableTail`. -/
@[simp]
theorem hasMultivariateStableTail_iff (μ : Measure E) (α : ℝ) (Γ : Measure E) :
    HasMultivariateStableTail μ α Γ ↔
      ∀ {x : ℝ}, 0 < x → ∀ {B : Set E}, MeasurableSet B →
        Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0 →
        Tendsto
          (fun n : ℕ ↦
            (n : ℝ) * μ.real {y : E | (n : ℝ) ^ (1 / α) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B})
          atTop (𝓝 (twoSidedStableTailConst α * x ^ (-α) * Γ.real B)) := by
  rfl

private lemma measurableSet_polarSector [OpensMeasurableSpace E] [MeasurableSMul₂ ℝ E]
    (r : ℝ) {B : Set E} (hBm : MeasurableSet B) :
    MeasurableSet {y : E | r < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} := by
  have h1 : MeasurableSet {y : E | r < ‖y‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have h2 : MeasurableSet {y : E | (‖y‖⁻¹ • y) ∈ B} :=
    hBm.preimage (continuous_norm.measurable.inv.smul measurable_id)
  exact h1.inter h2

/-- Transfer of `HasMultivariateStableTail` to a random variable `X` having law `μ`. -/
theorem HasLaw.tendsto_nat_mul_norm_gt_inter [OpensMeasurableSpace E] [MeasurableSMul₂ ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → E} {μ : Measure E}
    (hX : HasLaw X μ P) {α : ℝ} {Γ : Measure E} (hμ : HasMultivariateStableTail μ α Γ)
    {x : ℝ} (hx : 0 < x) {B : Set E} (hBm : MeasurableSet B)
    (hB : Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * P.real {ω : Ω | (n : ℝ) ^ (1 / α) * x < ‖X ω‖ ∧
        (‖X ω‖⁻¹ • X ω) ∈ B})
      atTop (𝓝 (twoSidedStableTailConst α * x ^ (-α) * Γ.real B)) := by
  refine (hμ hx hBm hB).congr fun n ↦ ?_
  have hm := measurableSet_polarSector ((n : ℝ) ^ (1 / α) * x) hBm
  have hpre : X ⁻¹' {y : E | (n : ℝ) ^ (1 / α) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} =
      {ω : Ω | (n : ℝ) ^ (1 / α) * x < ‖X ω‖ ∧ (‖X ω‖⁻¹ • X ω) ∈ B} := rfl
  rw [← hX.map_eq, measureReal_def, Measure.map_apply_of_aemeasurable hX.aemeasurable hm,
    hpre, ← measureReal_def]

/-- Equivalence between `HasMultivariateStableTail μ α Γ` and the random-variable polar tail
asymptotic for any `X` with law `μ`. -/
theorem hasMultivariateStableTail_iff_hasLaw [OpensMeasurableSpace E] [MeasurableSMul₂ ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → E} {μ : Measure E}
    (hX : HasLaw X μ P) (α : ℝ) (Γ : Measure E) :
    HasMultivariateStableTail μ α Γ ↔
      ∀ {x : ℝ}, 0 < x → ∀ {B : Set E}, MeasurableSet B →
        Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0 →
        Tendsto
          (fun n : ℕ ↦ (n : ℝ) * P.real {ω : Ω | (n : ℝ) ^ (1 / α) * x < ‖X ω‖ ∧
            (‖X ω‖⁻¹ • X ω) ∈ B})
          atTop (𝓝 (twoSidedStableTailConst α * x ^ (-α) * Γ.real B)) := by
  refine ⟨fun hμ _ hx _ hBm hB ↦ hX.tendsto_nat_mul_norm_gt_inter hμ hx hBm hB,
    fun h x hx B hBm hB ↦ ?_⟩
  refine (h hx hBm hB).congr fun n ↦ ?_
  have hm := measurableSet_polarSector ((n : ℝ) ^ (1 / α) * x) hBm
  have hpre : X ⁻¹' {y : E | (n : ℝ) ^ (1 / α) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} =
      {ω : Ω | (n : ℝ) ^ (1 / α) * x < ‖X ω‖ ∧ (‖X ω‖⁻¹ • X ω) ∈ B} := rfl
  rw [← hX.map_eq]
  simp only [measureReal_def]
  rw [Measure.map_apply_of_aemeasurable hX.aemeasurable hm, hpre]

/-- Continuous-radius polar tail asymptotic derived from the discrete `n ^ (1 / α)` sequence in
`HasMultivariateStableTail`. -/
theorem tendsto_rpow_mul_norm_gt_inter_of_discrete {μ : Measure E} [IsFiniteMeasure μ]
    {α : ℝ} (hα : 0 < α) {Γ : Measure E} (hμ : HasMultivariateStableTail μ α Γ)
    {B : Set E} (hBm : MeasurableSet B)
    (hB : Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0) :
    Tendsto
      (fun r : ℝ ↦ r ^ α * μ.real {y : E | r < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B})
      atTop (𝓝 (twoSidedStableTailConst α * Γ.real B)) := by
  let L : ℝ := twoSidedStableTailConst α * Γ.real B
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real {y : E | (n : ℝ) ^ (1 / α) < ‖y‖ ∧
      (‖y‖⁻¹ • y) ∈ B}) atTop (𝓝 L) := by
    simpa [L, mul_one, Real.one_rpow] using hμ (x := 1) zero_lt_one hBm hB
  have hshift : Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * μ.real {y : E | ((n + 1 : ℕ) : ℝ) ^ (1 / α) < ‖y‖ ∧
        (‖y‖⁻¹ • y) ∈ B}) atTop (𝓝 L) :=
    h1.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hsum : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simp only [Function.comp_def, add_zero] at h
      exact h
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn0]
  have hinv_ratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using (hratio.inv₀ one_ne_zero)
  have hfloor : Tendsto (fun r : ℝ ↦ Nat.floor (r ^ α)) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hα)
  have hupper : Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * μ.real {y : E | (n : ℝ) ^ (1 / α) < ‖y‖ ∧
        (‖y‖⁻¹ • y) ∈ B}) atTop (𝓝 L) := by
    have hm := hratio.mul h1
    rw [one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hlower : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * μ.real {y : E | ((n + 1 : ℕ) : ℝ) ^ (1 / α) < ‖y‖ ∧
        (‖y‖⁻¹ • y) ∈ B}) atTop (𝓝 L) := by
    have hm := hinv_ratio.mul hshift
    rw [one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hn1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlower.comp hfloor) (hupper.comp hfloor) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    have hfl : (Nat.floor (r ^ α) : ℝ) ≤ r ^ α := Nat.floor_le (Real.rpow_nonneg hr0 α)
    have hlt : r ^ α < ((Nat.floor (r ^ α) + 1 : ℕ) : ℝ) := by
      simpa using Nat.lt_floor_add_one (r ^ α)
    have hr_lt : r < ((Nat.floor (r ^ α) + 1 : ℕ) : ℝ) ^ (1 / α) := by
      calc r = (r ^ α) ^ (1 / α) := by rw [one_div, Real.rpow_rpow_inv hr0 hα.ne']
        _ < (((Nat.floor (r ^ α) + 1 : ℕ) : ℝ)) ^ (1 / α) :=
            Real.rpow_lt_rpow (Real.rpow_nonneg hr0 α) hlt (one_div_pos.mpr hα)
    have hmono : μ.real {y : E | ((Nat.floor (r ^ α) + 1 : ℕ) : ℝ) ^ (1 / α) < ‖y‖ ∧
        (‖y‖⁻¹ • y) ∈ B} ≤ μ.real {y : E | r < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} :=
      measureReal_mono (fun y hy ↦ ⟨hr_lt.trans hy.1, hy.2⟩) (measure_ne_top μ _)
    exact mul_le_mul hfl hmono measureReal_nonneg (Real.rpow_nonneg hr0 α)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    have hlt : r ^ α < ((Nat.floor (r ^ α) + 1 : ℕ) : ℝ) := by
      simpa using Nat.lt_floor_add_one (r ^ α)
    have hfl : (Nat.floor (r ^ α) : ℝ) ≤ r ^ α := Nat.floor_le (Real.rpow_nonneg hr0 α)
    have hfl_nn : (0 : ℝ) ≤ Nat.floor (r ^ α) := Nat.cast_nonneg _
    have hle_r : (Nat.floor (r ^ α) : ℝ) ^ (1 / α) ≤ r := by
      calc (Nat.floor (r ^ α) : ℝ) ^ (1 / α) ≤ (r ^ α) ^ (1 / α) :=
            Real.rpow_le_rpow hfl_nn hfl (one_div_pos.mpr hα).le
        _ = r := by rw [one_div, Real.rpow_rpow_inv hr0 hα.ne']
    have hmono : μ.real {y : E | r < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} ≤
        μ.real {y : E | (Nat.floor (r ^ α) : ℝ) ^ (1 / α) < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} :=
      measureReal_mono (fun y hy ↦ ⟨hle_r.trans_lt hy.1, hy.2⟩) (measure_ne_top μ _)
    exact mul_le_mul hlt.le hmono measureReal_nonneg (Nat.cast_nonneg _)

end PolarTailPredicate

/-! ### Forward polar tail asymptotic for `multivariateStableMeasure` -/

section ForwardPolarTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isFiniteMeasure_stableLevyMeasure_compl_ball (α : ℝ) :
    IsFiniteMeasure
      ((TauCeti.Probability.stableLevyMeasure α 1).restrict (Metric.ball (0 : ℝ) 1)ᶜ) := by
  have hsub : (Metric.ball (0 : ℝ) 1)ᶜ ⊆ {x : ℝ | (1 / 2 : ℝ) < |x|} := fun x hx ↦ by
    have hge : 1 ≤ |x| := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    change (1 / 2 : ℝ) < |x|; linarith
  have hfin := TauCeti.Probability.isFiniteMeasure_stableLevyMeasure_restrict_abs_gt
    (α := α) (β := 1) (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨lt_of_le_of_lt (by simpa [Measure.restrict_apply_univ] using measure_mono hsub)
    hfin.measure_univ_lt_top⟩

private lemma integrable_min_sq_one_stableLevyMeasure (α : ℝ) :
    Integrable (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) (TauCeti.Probability.stableLevyMeasure α 1) := by
  let ν := TauCeti.Probability.stableLevyMeasure α 1
  have hmeas : Measurable (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) :=
    (measurable_id.pow_const 2).min measurable_const
  have hball : IntegrableOn (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) (Metric.ball (0 : ℝ) 1) ν :=
    (TauCeti.Probability.integrableOn_sq_stableLevyMeasure α 1 1).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg r) zero_le_one)]
        exact min_le_left (r ^ 2) 1)
  have := isFiniteMeasure_stableLevyMeasure_compl_ball α
  have hcompl : IntegrableOn (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) (Metric.ball (0 : ℝ) 1)ᶜ ν :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg r) zero_le_one)]
      exact min_le_right (r ^ 2) 1)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]
  exact hball.union hcompl

private def stableIndDriftDiff (r : ℝ) : ℝ :=
  (if |r| ≤ 1 then r else 0) - Real.sin r

private lemma integrable_stableIndDriftDiff (α : ℝ) :
    Integrable stableIndDriftDiff (TauCeti.Probability.stableLevyMeasure α 1) := by
  let ν := TauCeti.Probability.stableLevyMeasure α 1
  have hmeas : Measurable stableIndDriftDiff :=
    (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const).sub Real.continuous_sin.measurable
  have hball : IntegrableOn stableIndDriftDiff (Metric.ball (0 : ℝ) 1) ν := by
    refine (TauCeti.Probability.integrableOn_sq_stableLevyMeasure α 1 1).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with r hr
    have hr1 : |r| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hr
    rw [Real.norm_eq_abs, stableIndDriftDiff, ite_eq_left_iff.mpr (fun h ↦ (h hr1.le).elim)]
    calc |r - Real.sin r| ≤ |r| ^ 3 / 6 := Real.abs_sub_sin_le r
      _ ≤ |r| ^ 2 := by nlinarith [sq_nonneg |r|, hr1]
      _ = r ^ 2 := sq_abs r
  have := isFiniteMeasure_stableLevyMeasure_compl_ball α
  have hcompl : IntegrableOn stableIndDriftDiff (Metric.ball (0 : ℝ) 1)ᶜ ν := by
    refine (integrable_const (2 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, stableIndDriftDiff]
    by_cases hr : |r| ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hr).elim]
      linarith [abs_sub r (Real.sin r), Real.abs_sin_le_one r]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hr h).elim, zero_sub, abs_neg]
      linarith [Real.abs_sin_le_one r]
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]
  exact hball.union hcompl

private def stableIndDriftCoeff (α : ℝ) : ℝ :=
  (if α = 1 then 0 else Real.tan (Real.pi * α / 2)) +
    ∫ r : ℝ, stableIndDriftDiff r ∂(TauCeti.Probability.stableLevyMeasure α 1)

private def radialLevyMeasure (α : ℝ) (Γ : Measure E) : Measure (Euc (Module.finrank ℝ E)) :=
  ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ).map
    (fun p : ℝ × E ↦ (stdOrthonormalBasis ℝ E).repr (p.1 • p.2))

private lemma radialLevyMeasure_isLevyMeasure {α : ℝ} {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) : IsLevyMeasure (radialLevyMeasure α Γ) := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let f : ℝ × E → Euc (Module.finrank ℝ E) := fun p ↦ iso (p.1 • p.2)
  have hf_cont : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
  have h0 : radialLevyMeasure α Γ {0} = 0 := by
    rw [radialLevyMeasure, Measure.map_apply hf_cont.measurable (measurableSet_singleton 0)]
    have hsub : f ⁻¹' {0} ⊆
        ({0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ) := fun p hp ↦ by
      have hp0 : p.1 = 0 ∨ p.2 = 0 := by simpa [f] using hp
      rcases hp0 with h1 | h2
      · exact Or.inl ⟨h1, Set.mem_univ _⟩
      · exact Or.inr ⟨Set.mem_univ _, by simp [h2]⟩
    have hnull1 : ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ) ({0} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, measure_singleton, zero_mul]
    have hnull2 : ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ)
        (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ) = 0 := by
      rw [Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]
    exact measure_mono_null hsub (measure_union_null hnull1 hnull2)
  have hint_prod : Integrable (fun p : ℝ × E ↦ min (‖f p‖ ^ 2) (1 : ℝ))
      ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ) := by
    have hbase : Integrable (fun p : ℝ × E ↦ min (p.1 ^ 2) (1 : ℝ) * (1 : ℝ))
        ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ) :=
      (integrable_min_sq_one_stableLevyMeasure α).mul_prod (integrable_const (1 : ℝ))
    have hae : ∀ᵐ p ∂((TauCeti.Probability.stableLevyMeasure α 1).prod Γ),
        p.2 ∈ Metric.sphere (0 : E) 1 := by
      rw [ae_iff]
      have hset : {p : ℝ × E | ¬ p.2 ∈ Metric.sphere (0 : E) 1} =
          Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ := by ext p; simp
      rw [hset, Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]
    refine hbase.congr ?_
    filter_upwards [hae] with p hp
    have hp1 : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
    have hnorm : ‖f p‖ = |p.1| := by simp [f, iso.norm_map, norm_smul, hp1]
    simp [hnorm, sq_abs]
  have hint : Integrable (fun z ↦ min (‖z‖ ^ 2) (1 : ℝ)) (radialLevyMeasure α Γ) :=
    (integrable_map_measure ((continuous_norm.pow 2).min continuous_const).aestronglyMeasurable
      hf_cont.aemeasurable).mpr hint_prod
  exact ⟨h0, hint.lintegral_lt_top⟩

private def stableInfDivChar (α : ℝ) (Γ : Measure E) (hΓ : IsAmbientSpectralMeasure Γ) :
    InfDivCharacteristics (Module.finrank ℝ E) where
  cov := 0
  cov_posSemidef := Matrix.PosSemidef.zero
  drift := (stdOrthonormalBasis ℝ E).repr (stableIndDriftCoeff α • ∫ s, s ∂Γ)
  levyMeasure := radialLevyMeasure α Γ
  isLevyMeasure := radialLevyMeasure_isLevyMeasure hΓ

private lemma infDivExponent_stableInfDivChar {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (u : E) :
    infDivExponent (stableInfDivChar α Γ hΓ) ((stdOrthonormalBasis ℝ E).repr u) =
      multivariateStableExponent α Γ u := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let c := stableInfDivChar α Γ hΓ
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  let f : ℝ × E → Euc (Module.finrank ℝ E) := fun p ↦ iso (p.1 • p.2)
  have hf_cont : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
  have hker_int : Integrable (fun z : Euc (Module.finrank ℝ E) ↦
      Complex.exp (Complex.I * (⟪iso u, z⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, z⟫ : ℂ) * (if ‖z‖ ≤ 1 then (1 : ℂ) else 0)) c.levyMeasure := by
    have h1 := integrable_levyKhintchineKernel c.isLevyMeasure (iso u)
    have htrunc : Integrable (fun z : Euc (Module.finrank ℝ E) ↦
        ((if ‖z‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖z‖ ^ 2)) • z) c.levyMeasure := by
      have hm1 : Measurable fun z : Euc (Module.finrank ℝ E) ↦ if ‖z‖ ≤ 1 then (1 : ℝ) else 0 :=
        Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
          measurable_const measurable_const
      have hm2 : Measurable fun z : Euc (Module.finrank ℝ E) ↦ 1 / (1 + ‖z‖ ^ 2) :=
        (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
          fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne').measurable
      refine c.isLevyMeasure.integrable_min_one_norm_sq.mono'
        ((hm1.sub hm2).smul measurable_id).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hz : ‖z‖ ≤ 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hz).elim), min_eq_right (by nlinarith [norm_nonneg z]),
          show 1 - 1 / (1 + ‖z‖ ^ 2) = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) by field_simp [hden.ne']; ring,
          abs_of_nonneg (by positivity)]
        exact (mul_le_mul (div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖z‖]))
          hz (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
      · have hlt : 1 < ‖z‖ := not_le.mp hz
        rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), zero_sub, abs_neg,
          abs_of_pos (by positivity), min_eq_left (by nlinarith), one_div, inv_mul_eq_div,
          div_le_one hden]
        nlinarith [sq_nonneg (‖z‖ - 1)]
    have h2 : Integrable (fun z : Euc (Module.finrank ℝ E) ↦
        Complex.I * (((((if ‖z‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖z‖ ^ 2)) *
          ⟪iso u, z⟫ : ℝ) : ℂ))) c.levyMeasure := by
      have hinner : Integrable (fun z : Euc (Module.finrank ℝ E) ↦
          ((if ‖z‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖z‖ ^ 2)) * ⟪iso u, z⟫) c.levyMeasure := by
        simpa [innerSL_apply_apply, real_inner_smul_right] using
          (innerSL ℝ (E := Euc (Module.finrank ℝ E)) (iso u)).integrable_comp htrunc
      exact hinner.ofReal.const_mul Complex.I
    convert h1.sub h2 using 1
    ext z; dsimp only [Pi.sub_apply]
    rw [levyKhintchineKernel_def, real_inner_comm z (iso u), mul_comm Complex.I (⟪z, iso u⟫ : ℂ)]
    by_cases hz1 : ‖z‖ ≤ 1
    · simp only [hz1, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul]
      ring
    · simp only [hz1, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_zero]
      ring
  have hprod_int : Integrable (fun p : ℝ × E ↦
      Complex.exp (Complex.I * (⟪iso u, f p⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, f p⟫ : ℂ) * (if ‖f p‖ ≤ 1 then (1 : ℂ) else 0))
      (ν₁.prod Γ) :=
    (integrable_map_measure hker_int.aestronglyMeasurable hf_cont.aemeasurable).mp hker_int
  have hker_eq : ∫ z, (Complex.exp (Complex.I * (⟪iso u, z⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, z⟫ : ℂ) * (if ‖z‖ ≤ 1 then (1 : ℂ) else 0)) ∂c.levyMeasure =
      ∫ s, (∫ r, (Complex.exp (Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ) * (if ‖iso (r • s)‖ ≤ 1 then (1 : ℂ) else 0))
        ∂ν₁) ∂Γ := by
    change ∫ z, _ ∂(radialLevyMeasure α Γ) = _
    rw [radialLevyMeasure, integral_map hf_cont.aemeasurable hker_int.aestronglyMeasurable,
      integral_prod_symm _ hprod_int]
  have hint_id : Integrable (fun s : E ↦ s) Γ :=
    (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id
      (by filter_upwards [hΓ.ae_norm_eq_one] with s hs; exact hs.le)
  have hint_in : Integrable (fun s : E ↦ ⟪u, s⟫_ℝ) Γ :=
    (integrable_const ‖u‖).mono' (continuous_const.inner continuous_id).aestronglyMeasurable
      (by filter_upwards [hΓ.ae_norm_eq_one] with s hs
          simpa [hs] using abs_real_inner_le_norm u s)
  have hdrift : Complex.I * (⟪iso u, c.drift⟫_ℝ : ℂ) =
      ∫ s, ((stableIndDriftCoeff α * ⟪u, s⟫_ℝ : ℝ) : ℂ) * Complex.I ∂Γ := by
    have hinner : ⟪iso u, c.drift⟫_ℝ = stableIndDriftCoeff α * ∫ s, ⟪u, s⟫_ℝ ∂Γ := by
      change ⟪iso u, iso (stableIndDriftCoeff α • ∫ s, s ∂Γ)⟫_ℝ = _
      rw [iso.inner_map_map, real_inner_smul_right, integral_inner hint_id u]
    rw [hinner]
    have hcomp : ((∫ s, ⟪u, s⟫_ℝ ∂Γ : ℝ) : ℂ) = ∫ s, (⟪u, s⟫_ℝ : ℂ) ∂Γ :=
      (Complex.ofRealCLM.integral_comp_comm hint_in).symm
    have hmul : Complex.I * (((stableIndDriftCoeff α : ℝ) : ℂ) * ∫ s, (⟪u, s⟫_ℝ : ℂ) ∂Γ) =
        ∫ s, ((stableIndDriftCoeff α * ⟪u, s⟫_ℝ : ℝ) : ℂ) * Complex.I ∂Γ := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all Γ fun s ↦ ?_)
      simp only [Complex.ofReal_mul]; ring
    rw [Complex.ofReal_mul, hcomp, hmul]
  have hsphere : ∀ᵐ s ∂Γ,
      ((stableIndDriftCoeff α * ⟪u, s⟫_ℝ : ℝ) : ℂ) * Complex.I +
        ∫ r, (Complex.exp (Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ)) - 1 -
          Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ) *
            (if ‖iso (r • s)‖ ≤ 1 then (1 : ℂ) else 0)) ∂ν₁ =
        -(if α = 1 then
            ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) * (1 + Complex.I * (2 / Real.pi : ℂ) *
              (Real.sign ⟪u, s⟫_ℝ : ℂ) * (Real.log |⟪u, s⟫_ℝ| : ℂ))
          else
            ((|⟪u, s⟫_ℝ| ^ α : ℝ) : ℂ) * (1 - Complex.I * (Real.sign ⟪u, s⟫_ℝ : ℂ) *
              (Real.tan (Real.pi * α / 2) : ℂ))) := by
    filter_upwards [hΓ.ae_norm_eq_one] with s hs
    have hdiff_int : Integrable
        (fun r : ℝ ↦ ((⟪u, s⟫_ℝ * stableIndDriftDiff r : ℝ) : ℂ) * Complex.I) ν₁ :=
      (Complex.ofRealCLM.integrable_comp
        ((integrable_stableIndDriftDiff α).const_mul ⟪u, s⟫_ℝ)).mul_const Complex.I
    have hsplit : (fun r : ℝ ↦ Complex.exp (Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ) * (if ‖iso (r • s)‖ ≤ 1 then (1 : ℂ) else 0)) =
        fun r : ℝ ↦ (Complex.exp ((⟪u, s⟫_ℝ * r : ℝ) * Complex.I) - 1 -
          ((⟪u, s⟫_ℝ * Real.sin r : ℝ) : ℂ) * Complex.I) -
        ((⟪u, s⟫_ℝ * stableIndDriftDiff r : ℝ) : ℂ) * Complex.I := by
      ext r
      rw [iso.inner_map_map, real_inner_smul_right, iso.norm_map, norm_smul, hs, mul_one,
        Real.norm_eq_abs]
      simp only [stableIndDriftDiff, mul_sub]
      rw [mul_comm r ⟪u, s⟫_ℝ, mul_comm Complex.I ((⟪u, s⟫_ℝ * r : ℝ) : ℂ)]
      by_cases hr : |r| ≤ 1
      · simp only [hr, ↓reduceIte, mul_one, Complex.ofReal_sub, Complex.ofReal_mul]; ring
      · simp only [hr, ↓reduceIte, mul_zero, sub_zero, Complex.ofReal_sub, Complex.ofReal_mul,
          Complex.ofReal_zero]; ring
    have hsin_int : Integrable (fun r : ℝ ↦ Complex.exp ((⟪u, s⟫_ℝ * r : ℝ) * Complex.I) - 1 -
        ((⟪u, s⟫_ℝ * Real.sin r : ℝ) : ℂ) * Complex.I) ν₁ :=
      TauCeti.Probability.integrable_exp_sub_one_sub_sin_stableLevyMeasure α 1 ⟪u, s⟫_ℝ
    have hrad : ∫ r, (Complex.exp (Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ)) - 1 -
          Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ) *
            (if ‖iso (r • s)‖ ≤ 1 then (1 : ℂ) else 0)) ∂ν₁ =
        TauCeti.Probability.stableCharacteristicExponent α 1 ⟪u, s⟫_ℝ -
          ((⟪u, s⟫_ℝ * ∫ r, stableIndDriftDiff r ∂ν₁ : ℝ) : ℂ) * Complex.I := by
      rw [hsplit, integral_sub hsin_int hdiff_int,
        TauCeti.Probability.integral_exp_sub_one_sub_sin_stableLevyMeasure
          hα (by norm_num) ⟪u, s⟫_ℝ]
      congr 1
      have hc : ((∫ r, ⟪u, s⟫_ℝ * stableIndDriftDiff r ∂ν₁ : ℝ) : ℂ) =
          ∫ r, ((⟪u, s⟫_ℝ * stableIndDriftDiff r : ℝ) : ℂ) ∂ν₁ :=
        (Complex.ofRealCLM.integrable_comp
          ((integrable_stableIndDriftDiff α).const_mul ⟪u, s⟫_ℝ) |> fun hi ↦
          (Complex.ofRealCLM.integral_comp_comm
            ((integrable_stableIndDriftDiff α).const_mul ⟪u, s⟫_ℝ)).symm)
      rw [integral_mul_const, ← hc, integral_const_mul]
    rw [hrad, stableIndDriftCoeff]
    by_cases hα1 : α = 1
    · subst hα1
      simp only [↓reduceIte, zero_add, TauCeti.Probability.stableCharacteristicExponent_one]
      have hms : |⟪u, s⟫_ℝ| * Real.sign ⟪u, s⟫_ℝ = ⟪u, s⟫_ℝ := by
        rcases lt_trichotomy ⟪u, s⟫_ℝ 0 with h | h0 | h
        · rw [abs_of_neg h, Real.sign_of_neg h]; ring
        · simp [h0]
        · rw [abs_of_pos h, Real.sign_of_pos h, mul_one]
      have hcast : ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) * (Real.sign ⟪u, s⟫_ℝ : ℂ) = (⟪u, s⟫_ℝ : ℂ) := by
        rw [← Complex.ofReal_mul, hms]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, mul_one]
      rw [← hcast]; ring
    · simp only [hα1, ↓reduceIte]
      by_cases hus : ⟪u, s⟫_ℝ = 0
      · simp [hus, Real.zero_rpow hα.1.ne', TauCeti.Probability.stableCharacteristicExponent_zero]
      · rw [TauCeti.Probability.stableCharacteristicExponent_of_ne_one_of_ne_zero hα1 1 hus]
        simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
          one_mul]
        ring
  have hint_dr : Integrable (fun s : E ↦
      ((stableIndDriftCoeff α * ⟪u, s⟫_ℝ : ℝ) : ℂ) * Complex.I) Γ :=
    (Complex.ofRealCLM.integrable_comp (hint_in.const_mul (stableIndDriftCoeff α))).mul_const _
  have hint_ker_s : Integrable (fun s : E ↦
      ∫ r, (Complex.exp (Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, iso (r • s)⟫ : ℂ) *
          (if ‖iso (r • s)‖ ≤ 1 then (1 : ℂ) else 0)) ∂ν₁) Γ :=
    hprod_int.integral_prod_right
  rw [infDivExponent_def]
  change Complex.I * (⟪iso u, c.drift⟫_ℝ : ℂ) -
      (1 / 2 : ℂ) * (((iso u).ofLp ⬝ᵥ (0 : Matrix _ _ ℝ).mulVec (iso u).ofLp : ℝ) : ℂ) +
      ∫ z, (Complex.exp (Complex.I * (⟪iso u, z⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso u, z⟫ : ℂ) * (if ‖z‖ ≤ 1 then (1 : ℂ) else 0)) ∂c.levyMeasure = _
  rw [Matrix.zero_mulVec, dotProduct_zero, Complex.ofReal_zero, mul_zero, sub_zero,
    hker_eq, hdrift, ← integral_add hint_dr hint_ker_s, integral_congr_ae hsphere, integral_neg,
    multivariateStableExponent_def]
  by_cases hα1 : α = 1 <;> simp [hα1]

private lemma infDivMeasure_stableInfDivChar {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    infDivMeasure (stableInfDivChar α Γ hΓ) =
      (multivariateStableMeasure α Γ).map (stdOrthonormalBasis ℝ E).repr := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  have : IsProbabilityMeasure ((multivariateStableMeasure α Γ).map iso) :=
    (Measure.isProbabilityMeasure_map_iff iso.continuous.aemeasurable).mpr inferInstance
  refine (infDivMeasure_eq_of_charFun fun v ↦ ?_).symm
  rw [charFun_apply]
  have haesm : AEStronglyMeasurable
      (fun z : Euc (Module.finrank ℝ E) ↦ Complex.exp ((⟪z, v⟫_ℝ : ℂ) * Complex.I))
      ((multivariateStableMeasure α Γ).map iso) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  rw [integral_map iso.continuous.aemeasurable haesm]
  have hinner : (fun x : E ↦ Complex.exp ((⟪iso x, v⟫_ℝ : ℂ) * Complex.I)) =
      fun x ↦ Complex.exp ((⟪x, iso.symm v⟫_ℝ : ℂ) * Complex.I) := by
    ext x
    have h1 : ⟪iso x, v⟫_ℝ = ⟪x, iso.symm v⟫_ℝ := by simpa using iso.inner_map_map x (iso.symm v)
    rw [h1]
  rw [hinner, ← charFun_apply, charFun_multivariateStableMeasure hα hΓ (iso.symm v),
    ← infDivExponent_stableInfDivChar hα hΓ (iso.symm v)]
  simp [iso]

private lemma ae_pos_stableLevyMeasure_one (α : ℝ) :
    ∀ᵐ r : ℝ ∂(TauCeti.Probability.stableLevyMeasure α 1), 0 < r := by
  have hnonneg : ∀ᵐ r : ℝ ∂(TauCeti.Probability.stableLevyMeasure α 1), 0 ≤ r := by
    filter_upwards [TauCeti.Probability.ae_mul_nonpos_stableLevyMeasure
      (α := α) (β := 1) (t := -1) (by norm_num) (by norm_num)] with r hr
    linarith
  have hne : ∀ᵐ r : ℝ ∂(TauCeti.Probability.stableLevyMeasure α 1), r ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hnonneg, hne] with r h1 h2
  exact lt_of_le_of_ne h1 h2.symm

private lemma stableLevyMeasure_one_Iic_zero (α : ℝ) :
    TauCeti.Probability.stableLevyMeasure α 1 (Set.Iic 0) = 0 := by
  have hset : (Set.Iic (0 : ℝ)) = {r | ¬ (0 < r)} := by ext r; simp
  rw [hset, ← ae_iff]
  exact ae_pos_stableLevyMeasure_one α

private lemma radialLevyMeasure_sphere_eq_zero {α : ℝ} {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) (r : ℝ) :
    radialLevyMeasure α Γ {z | ‖z‖ = r} = 0 := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let f : ℝ × E → Euc (Module.finrank ℝ E) := fun p ↦ iso (p.1 • p.2)
  have hf_cont : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
  rw [radialLevyMeasure, Measure.map_apply hf_cont.measurable
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  have hsub : f ⁻¹' {z | ‖z‖ = r} ⊆
      ({r, -r} ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ) := by
    intro p hp
    by_cases hp2 : p.2 ∈ Metric.sphere (0 : E) 1
    · refine Or.inl ⟨?_, Set.mem_univ _⟩
      have hnorm : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp2
      have habs : |p.1| = r := by
        simpa [f, iso.norm_map, norm_smul, hnorm, Real.norm_eq_abs] using hp
      exact abs_eq (by linarith [abs_nonneg p.1]) |>.mp habs
    · exact Or.inr ⟨Set.mem_univ _, hp2⟩
  have hnull1 : ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ) ({r, -r} ×ˢ Set.univ) = 0 := by
    have hset : TauCeti.Probability.stableLevyMeasure α 1 {r, -r} = 0 := by
      have : ({r, -r} : Set ℝ) = {r} ∪ {-r} := rfl
      rw [this]; exact measure_union_null (measure_singleton r) (measure_singleton (-r))
    rw [Measure.prod_prod, hset, zero_mul]
  have hnull2 : ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ)
      (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ) = 0 := by
    rw [Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]
  exact measure_mono_null hsub (measure_union_null hnull1 hnull2)

private lemma measurableSet_iso_image {B : Set E} (hBm : MeasurableSet B) :
    MeasurableSet ((stdOrthonormalBasis ℝ E).repr '' B) := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  have heq : iso '' B = iso.symm ⁻¹' B := by
    ext z; simp [iso.image_eq_preimage_symm]
  rw [heq]
  exact hBm.preimage iso.symm.continuous.measurable

private lemma radialLevyMeasure_real_polar_gt {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) {x : ℝ} (hx : 0 < x)
    {B : Set E} (hBm : MeasurableSet B) :
    (radialLevyMeasure α Γ).real
        {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ (stdOrthonormalBasis ℝ E).repr '' B} =
      twoSidedStableTailConst α * x ^ (-α) * Γ.real B := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  let f : ℝ × E → Euc (Module.finrank ℝ E) := fun p ↦ iso (p.1 • p.2)
  have hf_cont : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
  have hAm := measurableSet_polarSector x (measurableSet_iso_image (E := E) hBm)
  have hae_prod : ∀ᵐ p ∂(ν₁.prod Γ), 0 < p.1 ∧ ‖p.2‖ = 1 := by
    rw [ae_iff]
    have hsub : {p : ℝ × E | ¬ (0 < p.1 ∧ ‖p.2‖ = 1)} ⊆
        (Set.Iic 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ) := by
      intro p hp
      by_cases hp1 : 0 < p.1
      · refine Or.inr ⟨Set.mem_univ _, ?_⟩
        simp only [Metric.mem_sphere, dist_zero_right, Set.mem_compl_iff]
        exact fun h ↦ hp ⟨hp1, h⟩
      · exact Or.inl ⟨not_lt.mp hp1, Set.mem_univ _⟩
    exact measure_mono_null hsub (measure_union_null
      (by rw [Measure.prod_prod, stableLevyMeasure_one_Iic_zero α, zero_mul])
      (by rw [Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]))
  have hpre_ae : f ⁻¹' {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' B} =ᵐ[ν₁.prod Γ]
      (Set.Ioi x ×ˢ B) := by
    filter_upwards [hae_prod] with p ⟨hp1, hp2⟩
    have hnorm : ‖f p‖ = p.1 := by
      simp [f, iso.norm_map, norm_smul, hp2, abs_of_pos hp1]
    have hunit : ‖f p‖⁻¹ • f p = iso p.2 := by
      rw [hnorm]
      change p.1⁻¹ • iso (p.1 • p.2) = iso p.2
      rw [← iso.map_smul, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
    rw [Set.mem_preimage, Set.mem_ofPred_eq, hunit, hnorm, iso.injective.mem_set_image]
    rfl
  rw [radialLevyMeasure, measureReal_def, Measure.map_apply hf_cont.measurable hAm,
    measure_congr hpre_ae, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]
  have htail : ν₁.real (Set.Ioi x) = twoSidedStableTailConst α * x ^ (-α) := by
    have h := TauCeti.Probability.rpow_mul_toReal_stableLevyMeasure_Ioi (β := 1) hα (by norm_num) hx
    rw [← measureReal_def] at h
    calc ν₁.real (Set.Ioi x)
        = x ^ (-α) * (x ^ α * ν₁.real (Set.Ioi x)) := by
          rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = x ^ (-α) * (TauCeti.Probability.stableTailConstant α * (1 + 1)) := by rw [h]
      _ = twoSidedStableTailConst α * x ^ (-α) := by
          rw [twoSidedStableTailConst_def]; ring
  rw [htail]

private lemma radialLevyMeasure_frontier_polar_gt_eq_zero {α : ℝ} {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) {x : ℝ} (hx : 0 < x) {B : Set E}
    (hB : Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0) :
    radialLevyMeasure α Γ
      (frontier {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ (stdOrthonormalBasis ℝ E).repr '' B}) = 0 := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let A : Set (Euc (Module.finrank ℝ E)) := {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' B}
  let F : Set E := Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)
  have hsub_front : frontier A ⊆ {z | ‖z‖ = x} ∪ {z | x < ‖z‖ ∧ iso.symm (‖z‖⁻¹ • z) ∈ F} := by
    intro z hz
    have hcl_ge : x ≤ ‖z‖ := by
      have hsub : A ⊆ {w | x ≤ ‖w‖} := fun w hw ↦ hw.1.le
      exact (isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr hsub hz.1
    rcases eq_or_lt_of_le hcl_ge with hxz | hxz
    · exact Or.inl hxz.symm
    · refine Or.inr ⟨hxz, ?_⟩
      have hz0 : z ≠ 0 := norm_pos_iff.mp (hx.trans hxz)
      have hs_mem : iso.symm (‖z‖⁻¹ • z) ∈ Metric.sphere (0 : E) 1 := by
        simp only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map, norm_smul,
          norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
      let s₀ : Metric.sphere (0 : E) 1 := ⟨iso.symm (‖z‖⁻¹ • z), hs_mem⟩
      refine ⟨s₀, ?_, rfl⟩
      let π : {w : Euc (Module.finrank ℝ E) | x < ‖w‖} → Metric.sphere (0 : E) 1 := fun w ↦
        ⟨iso.symm (‖w.val‖⁻¹ • w.val), by
          have hw0 : w.val ≠ 0 := norm_pos_iff.mp (hx.trans (Set.mem_ofPred_eq.mp w.property))
          simp only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map, norm_smul,
            norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]⟩
      have hπ_cont : Continuous π := Continuous.subtype_mk
        (iso.symm.continuous.comp
          (((continuous_norm.comp continuous_subtypeVal).inv₀
            fun (w : {w : Euc (Module.finrank ℝ E) | x < ‖w‖}) ↦
              (hx.trans (Set.mem_ofPred_eq.mp w.property)).ne').smul
            continuous_subtypeVal)) _
      have hU_open : IsOpen {w : Euc (Module.finrank ℝ E) | x < ‖w‖} :=
        isOpen_lt continuous_const continuous_norm
      have hzU : z ∈ {w : Euc (Module.finrank ℝ E) | x < ‖w‖} := hxz
      by_contra hs_not
      rw [frontier_eq_closure_inter_closure, Set.mem_inter_iff, not_and_or] at hs_not
      rcases hs_not with h_not_cl | h_not_cl_c
      · rw [mem_closure_iff_nhds, not_forall] at h_not_cl
        obtain ⟨U₀, hU₀⟩ := h_not_cl
        rw [not_imp] at hU₀
        obtain ⟨V, hVU, hVo, hsV⟩ := mem_nhds_iff.mp hU₀.1
        have hW_open : IsOpen ((Subtype.val : {w | x < ‖w‖} → _) '' (π ⁻¹' V)) :=
          hU_open.isOpenMap_subtypeVal _ (hπ_cont.isOpen_preimage V hVo)
        have hzW : z ∈ (Subtype.val : {w | x < ‖w‖} → _) '' (π ⁻¹' V) :=
          ⟨⟨z, hzU⟩, hsV, rfl⟩
        have hdisj : Disjoint ((Subtype.val : {w | x < ‖w‖} → _) '' (π ⁻¹' V)) A := by
          rw [Set.disjoint_left]
          rintro w ⟨⟨w', hw'⟩, hwV, rfl⟩ hwA
          apply hU₀.2
          refine ⟨π ⟨w', hw'⟩, Set.mem_inter (hVU hwV) ?_⟩
          change iso.symm (‖w'‖⁻¹ • w') ∈ B
          obtain ⟨b, hbB, hbeq⟩ := hwA.2
          rw [← hbeq, iso.symm_apply_apply]
          exact hbB
        exact (hdisj.closure_right hW_open).notMem_of_mem_left hzW hz.1
      · have hs_int : s₀ ∈ interior ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B) := by
          simpa [closure_compl] using h_not_cl_c
        obtain ⟨V, hVB, hVo, hsV⟩ := mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs_int)
        have hW_open : IsOpen ((Subtype.val : {w | x < ‖w‖} → _) '' (π ⁻¹' V)) :=
          hU_open.isOpenMap_subtypeVal _ (hπ_cont.isOpen_preimage V hVo)
        have hzW : z ∈ (Subtype.val : {w | x < ‖w‖} → _) '' (π ⁻¹' V) :=
          ⟨⟨z, hzU⟩, hsV, rfl⟩
        have hWA : (Subtype.val : {w | x < ‖w‖} → _) '' (π ⁻¹' V) ⊆ A := by
          rintro w ⟨⟨w', hw'⟩, hwV, rfl⟩
          refine ⟨hw', ?_⟩
          have hwB : iso.symm (‖w'‖⁻¹ • w') ∈ B := hVB hwV
          exact ⟨iso.symm (‖w'‖⁻¹ • w'), hwB, iso.apply_symm_apply _⟩
        exact hz.2 (interior_maximal hWA hW_open hzW)
  have hnull2 : radialLevyMeasure α Γ {z | x < ‖z‖ ∧ iso.symm (‖z‖⁻¹ • z) ∈ F} = 0 := by
    let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
    let f : ℝ × E → Euc (Module.finrank ℝ E) := fun p ↦ iso (p.1 • p.2)
    have hf_cont : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
    have hF_meas : MeasurableSet F :=
      (Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.isClosedMap _
        isClosed_frontier).measurableSet
    have hmF : MeasurableSet {z : Euc (Module.finrank ℝ E) |
        x < ‖z‖ ∧ iso.symm (‖z‖⁻¹ • z) ∈ F} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (hF_meas.preimage (iso.symm.continuous.measurable.comp
          (continuous_norm.measurable.inv.smul measurable_id)))
    have hsub_pre : f ⁻¹' {z | x < ‖z‖ ∧ iso.symm (‖z‖⁻¹ • z) ∈ F} ⊆
        (Set.Iic 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ) ∪ (Set.univ ×ˢ F) := by
      intro p hp
      by_cases hp1 : 0 < p.1
      · by_cases hp2 : p.2 ∈ Metric.sphere (0 : E) 1
        · refine Or.inr ⟨Set.mem_univ _, ?_⟩
          have hnorm : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp2
          have hfp : ‖f p‖ = p.1 := by simp [f, iso.norm_map, norm_smul, hnorm, abs_of_pos hp1]
          have hunit : iso.symm (‖f p‖⁻¹ • f p) = p.2 := by
            rw [hfp]
            change iso.symm (p.1⁻¹ • iso (p.1 • p.2)) = p.2
            rw [← iso.map_smul, iso.symm_apply_apply, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
          simpa [hunit] using hp.2
        · exact Or.inl (Or.inr ⟨Set.mem_univ _, hp2⟩)
      · exact Or.inl (Or.inl ⟨not_lt.mp hp1, Set.mem_univ _⟩)
    rw [radialLevyMeasure, Measure.map_apply hf_cont.measurable hmF]
    refine measure_mono_null hsub_pre (measure_union_null (measure_union_null ?_ ?_) ?_)
    · rw [Measure.prod_prod, stableLevyMeasure_one_Iic_zero α, zero_mul]
    · rw [Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]
    · rw [Measure.prod_prod, hB, mul_zero]
  exact measure_mono_null hsub_front
    (measure_union_null (radialLevyMeasure_sphere_eq_zero hΓ x) hnull2)

private lemma hasMultivariateStableTail_of_tendstoVagueAwayFromZero {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ)
    (hvague : TendstoVagueAwayFromZero
      (fun n : ℕ ↦ (n : ℝ≥0∞) • (μ.map ((stdOrthonormalBasis ℝ E).repr ∘
        ((n : ℝ) ^ (-(1 / α)) • ·))))
      (radialLevyMeasure α Γ)) :
    HasMultivariateStableTail μ α Γ := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  let μs : ℕ → Measure (Euc (Module.finrank ℝ E)) := fun n ↦
    μ.map (iso ∘ ((n : ℝ) ^ (-(1 / α)) • ·))
  have hμs_prob : ∀ n, IsProbabilityMeasure (μs n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff
      (iso.continuous.comp (continuous_const.smul continuous_id)).aemeasurable).mpr inferInstance
  have _ : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • μs n) := fun n ↦
    ⟨by simp⟩
  have hν_levy : IsLevyMeasure (radialLevyMeasure α Γ) := radialLevyMeasure_isLevyMeasure hΓ
  rw [hasMultivariateStableTail_def]
  intro x hx B hBm hB
  let A : Set (Euc (Module.finrank ℝ E)) := {z | x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ iso '' B}
  have hAm := measurableSet_polarSector x (measurableSet_iso_image (E := E) hBm)
  have hAfront := radialLevyMeasure_frontier_polar_gt_eq_zero (α := α) hΓ hx hB
  have hmeas_tend := hvague.tendsto_measureReal hν_levy hx hAm (fun z hz ↦ hz.1.le) hAfront
  rw [radialLevyMeasure_real_polar_gt hα hΓ hx hBm] at hmeas_tend
  refine hmeas_tend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < (n : ℝ) ^ (-(1 / α)) := Real.rpow_pos_of_pos hn_pos _
  have hpre : (iso ∘ ((n : ℝ) ^ (-(1 / α)) • ·)) ⁻¹' A =
      {y : E | (n : ℝ) ^ (1 / α) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} := by
    ext y
    have hnorm_iff : x < (n : ℝ) ^ (-(1 / α)) * ‖y‖ ↔ (n : ℝ) ^ (1 / α) * x < ‖y‖ := by
      rw [Real.rpow_neg hn_pos.le, inv_mul_eq_div, lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      ring_nf
    have hunit : ((n : ℝ) ^ (-(1 / α)) * ‖y‖)⁻¹ • iso ((n : ℝ) ^ (-(1 / α)) • y) =
        iso (‖y‖⁻¹ • y) := by
      rw [← iso.map_smul, smul_smul, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ hc_pos.ne', mul_one]
    simp only [Set.mem_preimage, Function.comp_apply, A, Set.mem_ofPred_eq, iso.norm_map,
      norm_smul, Real.norm_of_nonneg hc_pos.le]
    rw [hunit, hnorm_iff, iso.injective.mem_set_image]
  have hmeas_smul : Measurable (iso ∘ ((n : ℝ) ^ (-(1 / α)) • ·) :
      E → Euc (Module.finrank ℝ E)) :=
    iso.continuous.measurable.comp (continuous_const.smul continuous_id).measurable
  change ((n : ℝ≥0∞) • μs n).real A = _
  rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ← measureReal_def]
  dsimp only [μs]
  rw [map_measureReal_apply hmeas_smul hAm, hpre]

/-- **Forward polar tail asymptotic**: under `α ∈ (0, 2)`, `IsAmbientSpectralMeasure Γ`, and the
strict stability / zero-barycenter condition `α ≠ 1 ∨ ∫ s, s ∂Γ = 0`,
`multivariateStableMeasure α Γ` satisfies
`HasMultivariateStableTail (multivariateStableMeasure α Γ) α Γ`. -/
theorem hasMultivariateStableTail_multivariateStableMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (hstrict : α ≠ 1 ∨ ∫ s, s ∂Γ = 0) :
    HasMultivariateStableTail (multivariateStableMeasure α Γ) α Γ := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  let c := stableInfDivChar α Γ hΓ
  let μs : ℕ → Measure (Euc (Module.finrank ℝ E)) := fun n ↦
    (multivariateStableMeasure α Γ).map (iso ∘ ((n : ℝ) ^ (-(1 / α)) • ·))
  have hμs_prob : ∀ n, IsProbabilityMeasure (μs n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff
      (iso.continuous.comp (continuous_const.smul continuous_id)).aemeasurable).mpr inferInstance
  have hpow : ∀ n ≥ 1, (μs n).convolutionPower n = infDivMeasure c := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hc_nn : 0 ≤ (n : ℝ) ^ (-(1 / α)) := by positivity
    rw [infDivMeasure_stableInfDivChar hα hΓ]
    refine Measure.ext_of_charFun (funext fun v ↦ ?_)
    rw [Measure.charFun_convolutionPower]
    have hmap : μs n =
        ((multivariateStableMeasure α Γ).map ((n : ℝ) ^ (-(1 / α)) • ·)).map iso := by
      dsimp only [μs]
      exact (Measure.map_map iso.continuous.measurable
        (continuous_const.smul continuous_id).measurable).symm
    have hcf_single : charFun (μs n) v =
        Complex.exp ((n : ℂ)⁻¹ * multivariateStableExponent α Γ (iso.symm v)) := by
      rw [hmap, charFun_apply]
      have haesm : AEStronglyMeasurable
          (fun z : Euc (Module.finrank ℝ E) ↦ Complex.exp ((⟪z, v⟫_ℝ : ℂ) * Complex.I))
          (((multivariateStableMeasure α Γ).map ((n : ℝ) ^ (-(1 / α)) • ·)).map iso) :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable
      rw [integral_map iso.continuous.aemeasurable haesm]
      have hinner : (fun x : E ↦ Complex.exp ((⟪iso x, v⟫_ℝ : ℂ) * Complex.I)) =
          fun x ↦ Complex.exp ((⟪x, iso.symm v⟫_ℝ : ℂ) * Complex.I) := by
        ext x
        have h1 : ⟪iso x, v⟫_ℝ = ⟪x, iso.symm v⟫_ℝ := by
          simpa using iso.inner_map_map x (iso.symm v)
        rw [h1]
      rw [hinner, ← charFun_apply, charFun_map_smul,
        charFun_multivariateStableMeasure hα hΓ ((n : ℝ) ^ (-(1 / α)) • iso.symm v),
        multivariateStableExponent_smul_arg hα.1 hΓ hstrict hc_nn (iso.symm v)]
      have hrpow : ((n : ℝ) ^ (-(1 / α))) ^ α = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_mul hn_pos.le, neg_mul, one_div_mul_cancel hα.1.ne', Real.rpow_neg_one]
      rw [hrpow, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hcf_single, ← Complex.exp_natCast_mul]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, mul_inv_cancel₀ hnC, one_mul, charFun_apply]
    have haesm2 : AEStronglyMeasurable
        (fun z : Euc (Module.finrank ℝ E) ↦ Complex.exp ((⟪z, v⟫_ℝ : ℂ) * Complex.I))
        ((multivariateStableMeasure α Γ).map iso) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    rw [integral_map iso.continuous.aemeasurable haesm2]
    have hinner2 : (fun x : E ↦ Complex.exp ((⟪iso x, v⟫_ℝ : ℂ) * Complex.I)) =
        fun x ↦ Complex.exp ((⟪x, iso.symm v⟫_ℝ : ℂ) * Complex.I) := by
      ext x
      have h1 : ⟪iso x, v⟫_ℝ = ⟪x, iso.symm v⟫_ℝ := by
        simpa using iso.inner_map_map x (iso.symm v)
      rw [h1]
    rw [hinner2, ← charFun_apply, charFun_multivariateStableMeasure hα hΓ (iso.symm v)]
  have hconv : Tendsto (fun n ↦ ((μs n).convolutionPower n).toProbabilityMeasure)
      atTop (𝓝 (infDivMeasure c).toProbabilityMeasure) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [hpow n hn]
  have hclt := (tendsto_convolutionPower_infDivMeasure_iff μs tendsto_id c zero_lt_one
    (radialLevyMeasure_sphere_eq_zero hΓ 1)).mp hconv
  rw [hasMultivariateStableTail_def]
  exact hasMultivariateStableTail_of_tendstoVagueAwayFromZero
    (μ := multivariateStableMeasure α Γ) hα hΓ hclt.1

/-- Random-variable form of the forward polar tail asymptotic for `multivariateStableMeasure`. -/
theorem tendsto_nat_mul_norm_gt_inter_multivariateStableMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → E}
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (hstrict : α ≠ 1 ∨ ∫ s, s ∂Γ = 0) (hX : HasLaw X (multivariateStableMeasure α Γ) P)
    {x : ℝ} (hx : 0 < x) {B : Set E} (hBm : MeasurableSet B)
    (hB : Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * P.real {ω : Ω | (n : ℝ) ^ (1 / α) * x < ‖X ω‖ ∧
        (‖X ω‖⁻¹ • X ω) ∈ B})
      atTop (𝓝 (twoSidedStableTailConst α * x ^ (-α) * Γ.real B)) :=
  hX.tendsto_nat_mul_norm_gt_inter
    (hasMultivariateStableTail_multivariateStableMeasure hα hΓ hstrict) hx hBm hB

/-- Symmetric specialization of `tendsto_nat_mul_norm_gt_inter_multivariateStableMeasure`. -/
theorem tendsto_nat_mul_norm_gt_inter_of_isSymmetric
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → E}
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsSymmetricAmbientSpectralMeasure Γ)
    (hX : HasLaw X (multivariateStableMeasure α Γ) P)
    {x : ℝ} (hx : 0 < x) {B : Set E} (hBm : MeasurableSet B)
    (hB : Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * P.real {ω : Ω | (n : ℝ) ^ (1 / α) * x < ‖X ω‖ ∧
        (‖X ω‖⁻¹ • X ω) ∈ B})
      atTop (𝓝 (twoSidedStableTailConst α * x ^ (-α) * Γ.real B)) :=
  tendsto_nat_mul_norm_gt_inter_multivariateStableMeasure hα hΓ.isAmbientSpectralMeasure
    (Or.inr hΓ.integral_id_eq_zero) hX hx hBm hB

/-- Continuous-radius polar tail asymptotic for `multivariateStableMeasure α Γ`. -/
theorem tendsto_rpow_mul_norm_gt_inter_multivariateStableMeasure
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (hstrict : α ≠ 1 ∨ ∫ s, s ∂Γ = 0) {B : Set E} (hBm : MeasurableSet B)
    (hB : Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) = 0) :
    Tendsto
      (fun r : ℝ ↦ r ^ α * (multivariateStableMeasure α Γ).real
        {y : E | r < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B})
      atTop (𝓝 (twoSidedStableTailConst α * Γ.real B)) :=
  tendsto_rpow_mul_norm_gt_inter_of_discrete hα.1
    (hasMultivariateStableTail_multivariateStableMeasure hα hΓ hstrict) hBm hB

end ForwardPolarTail

end ProbabilityTheory
