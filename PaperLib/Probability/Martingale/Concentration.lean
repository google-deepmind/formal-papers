module

public import PaperLib.Probability.Martingale.Transform.Basic

import PaperLib.Probability.Martingale.Transform.Isometry
import PaperLib.Statistics.Sequential.Ville
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Ville's Maximal Supermartingale Inequality and Freedman's Concentration Bound

This module develops finite- and infinite-horizon maximal inequalities for nonnegative
supermartingales (Ville, 1939), exponential supermartingales from conditionally bounded increments,
and Freedman's (1975) predictable-quadratic-variation concentration inequalities:

1. **Ville's maximal inequality** (`MeasureTheory.Supermartingale.mul_measure_partialSups_ge_le`,
   `MeasureTheory.Supermartingale.mul_measureReal_partialSups_ge_le`,
   `MeasureTheory.Supermartingale.measureReal_partialSups_ge_le`,
   `MeasureTheory.Supermartingale.mul_measureReal_exists_ge_le`,
   `MeasureTheory.Supermartingale.measureReal_exists_ge_le`,
   `MeasureTheory.Supermartingale.mul_measureReal_iSup_ofReal_gt_le`,
   `MeasureTheory.Supermartingale.mul_measureReal_iSup_gt_le`,
   `MeasureTheory.Supermartingale.measureReal_exists_ge_le_inv`): finite-horizon and anytime-valid
   infinite-horizon tail bounds for real-valued supermartingales satisfying `∀ n, 0 ≤ᵐ[μ] X n` on
   finite measure spaces and test supermartingales on probability spaces (the infinite-horizon
   `ℝ≥0∞` bound `MeasureTheory.Supermartingale.mul_measure_exists_ge_le` lives in
   `PaperLib.Statistics.Sequential.Ville` and is imported privately here).
2. **Freedman cumulant and exponential supermartingale** (`MeasureTheory.freedmanCumulant`,
   `MeasureTheory.freedmanProcess`, `MeasureTheory.Supermartingale.freedmanProcess`): for a
   square-integrable supermartingale `M` with `M 0 =ᵐ[μ] 0` and one-step increments bounded above
   by `b ≥ 0` almost surely, `Z_n^(θ) = exp(θ M_n - ψ_b(θ) ⟨M⟩_n)` with
   `ψ_b(θ) = θ^2 / (2 (1 - θ b / 3))` is a nonnegative supermartingale with expectation at most `1`
   whenever `0 ≤ θ` and `θ * b < 3`.
3. **Freedman's concentration inequalities**
   (`MeasureTheory.Supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le`,
   `MeasureTheory.Martingale.measureReal_exists_abs_ge_and_predictableQuadVariation_le`): one-sided
   supermartingale and two-sided martingale time-uniform sub-gamma tail bounds controlled by
   `MeasureTheory.predictableQuadVariation`.
4. **Sharpness and non-vacuity witnesses**
   (`MeasureTheory.exists_nontrivial_supermartingale_ville_tight`,
   `MeasureTheory.exists_nontrivial_martingale_freedman`) on the fair-coin probability space over
   `Bool`.

## Main declarations

* `MeasureTheory.Supermartingale.mul_measure_partialSups_ge_le`,
  `MeasureTheory.Supermartingale.mul_measureReal_partialSups_ge_le`,
  `MeasureTheory.Supermartingale.measureReal_partialSups_ge_le`: finite-horizon Ville maximal
  inequalities on `[IsFiniteMeasure μ]`.
* `MeasureTheory.Supermartingale.mul_measureReal_exists_ge_le`,
  `MeasureTheory.Supermartingale.measureReal_exists_ge_le`,
  `MeasureTheory.Supermartingale.mul_measureReal_iSup_ofReal_gt_le`,
  `MeasureTheory.Supermartingale.mul_measureReal_iSup_gt_le`,
  `MeasureTheory.Supermartingale.measureReal_exists_ge_le_inv`: infinite-horizon (anytime-valid)
  real-measure Ville maximal inequalities and test-supermartingale `1 / l` specialization (building
  on `MeasureTheory.Supermartingale.mul_measure_exists_ge_le` from
  `PaperLib.Statistics.Sequential.Ville`).
* `MeasureTheory.freedmanCumulant`: Bernstein–Freedman cumulant function
  `ψ_b(θ) = θ^2 / (2 * (1 - θ * b / 3))`.
* `MeasureTheory.freedmanProcess`: exponential process
  `exp(θ * M n ω - freedmanCumulant b θ * predictableQuadVariation M ℱ μ n ω)`.
* `MeasureTheory.Supermartingale.freedmanProcess`: supermartingale property and unit expectation
  bound for `MeasureTheory.freedmanProcess`.
* `MeasureTheory.Supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le`,
  `MeasureTheory.Martingale.measureReal_exists_abs_ge_and_predictableQuadVariation_le`: one-sided
  and two-sided Freedman martingale concentration inequalities.
* `MeasureTheory.exists_nontrivial_supermartingale_ville_tight`,
  `MeasureTheory.exists_nontrivial_martingale_freedman`: sharpness and non-vacuity witnesses on
  `Bool`.

## References

* Gen Li, Changxiao Cai, Yuxin Chen, Yuting Wei, Yuejie Chi, *Is Q-Learning Minimax Optimal? A
  Tight Sample Complexity Analysis*, arXiv:2102.06548 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Ville's maximal inequality on finite and infinite horizons -/

section Ville

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma stronglyMeasurable_partialSups {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (N : ℕ) :
    StronglyMeasurable (partialSups X N) := by
  induction N with
  | zero =>
    rw [partialSups_zero]
    exact (hX 0).mono (ℱ.le 0)
  | succ k ih =>
    have hsucc : partialSups X (k + 1) = partialSups X k ⊔ X (k + 1) := by
      simpa only [Order.succ_eq_add_one] using partialSups_succ X k
    rw [hsucc]
    exact ih.sup ((hX (k + 1)).mono (ℱ.le (k + 1)))

private lemma exists_le_of_le_partialSups {f : ℕ → ℝ} {N : ℕ} {l : ℝ}
    (hl : l ≤ partialSups f N) : ∃ k ≤ N, l ≤ f k := by
  by_contra! hlt
  have hsup : partialSups f N < l := by
    rw [partialSups_apply, Finset.sup'_lt_iff]
    intro k hk
    exact hlt k (Finset.mem_Iic.mp hk)
  exact not_lt_of_ge hl hsup

private lemma mul_measureReal_partialSups_ge_le_of_nonneg [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ) (hY0 : ∀ n ω, 0 ≤ Y n ω)
    (N : ℕ) (l : ℝ) :
    l * μ.real {ω | l ≤ partialSups Y N ω} ≤ ∫ ω, Y 0 ω ∂μ := by
  let E : Set Ω := {ω | l ≤ partialSups Y N ω}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (stronglyMeasurable_partialSups hY.stronglyAdapted N).measurable
  let τ : Ω → WithTop ℕ := fun ω ↦ (Function.hittingBtwn (Y · ω) (Set.Ici l) 0 N : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hY.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbdd : ∀ ω, τ ω ≤ N := fun ω ↦
    WithTop.coe_le_coe.mpr (Function.hittingBtwn_le (Y · ω) (Set.Ici l) 0 N)
  have host_neg :=
    hY.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ (0 : ℕ)) hτ (fun _ ↦ bot_le) hbdd
  have hneg_τ : stoppedValue (-Y) τ = -stoppedValue Y τ := by
    ext ω
    simp only [stoppedValue, Pi.neg_apply]
  simp only [stoppedValue_const, hneg_τ, Pi.neg_apply] at host_neg
  rw [integral_neg, integral_neg, neg_le_neg_iff] at host_neg
  have hint_τ : Integrable (stoppedValue Y τ) μ := by
    have h := hY.neg.integrable_stoppedValue hτ hbdd
    rw [hneg_τ] at h
    exact integrable_neg_iff.mp h
  have hpt : ∀ ω, E.indicator (fun _ ↦ l) ω ≤ stoppedValue Y τ ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hex : ∃ j ∈ Set.Icc 0 N, Y j ω ∈ Set.Ici l := by
        have h1 : l ≤ partialSups (Y · ω) N := by
          simpa only [E, Set.mem_ofPred_eq, Pi.partialSups_apply] using hω
        obtain ⟨j, hjN, hlj⟩ := exists_le_of_le_partialSups h1
        exact ⟨j, ⟨Nat.zero_le j, hjN⟩, hlj⟩
      exact stoppedValue_hittingBtwn_mem hex
    · rw [Set.indicator_of_notMem hω]
      exact hY0 (Function.hittingBtwn (Y · ω) (Set.Ici l) 0 N) ω
  have hint_ind : Integrable (E.indicator (fun _ ↦ l)) μ :=
    (integrable_const l).indicator hE_meas
  have hle_int := integral_mono hint_ind hint_τ hpt
  rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm] at hle_int
  exact hle_int.trans host_neg

/-- Finite-horizon Ville maximal inequality in real measure: for a real-valued supermartingale `X`
on a finite measure space satisfying `∀ n, 0 ≤ᵐ[μ] X n`, every horizon `N : ℕ`, and every real
threshold `l`, `l * μ.real {ω | l ≤ partialSups X N ω} ≤ ∫ ω, X 0 ω ∂μ`. -/
theorem Supermartingale.mul_measureReal_partialSups_ge_le [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) (hX0 : ∀ n, 0 ≤ᵐ[μ] X n)
    (N : ℕ) (l : ℝ) :
    l * μ.real {ω | l ≤ partialSups X N ω} ≤ ∫ ω, X 0 ω ∂μ := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ max (X n ω) 0
  have hadp : StronglyAdapted ℱ Y := fun n ↦ by
    let : MeasurableSpace Ω := ℱ n
    exact (hX.stronglyMeasurable n).sup stronglyMeasurable_const
  have hae : ∀ n, X n =ᵐ[μ] Y n := fun n ↦ by
    filter_upwards [hX0 n] with ω hω
    have hω' : 0 ≤ X n ω := hω
    exact (max_eq_left hω').symm
  have hY : Supermartingale Y ℱ μ := hX.congr hadp hae
  have hset : ({ω | l ≤ partialSups X N ω} : Set Ω) =ᵐ[μ] {ω | l ≤ partialSups Y N ω} := by
    filter_upwards [ae_all_iff.mpr hae] with ω hω
    have hfn : (fun n ↦ X n ω) = fun n ↦ Y n ω := funext hω
    have heq : partialSups X N ω = partialSups Y N ω := by
      rw [Pi.partialSups_apply, Pi.partialSups_apply, hfn]
    simp [heq]
  rw [measureReal_congr hset, integral_congr_ae (hae 0)]
  exact mul_measureReal_partialSups_ge_le_of_nonneg hY (fun _ _ ↦ le_max_right _ _) N l

/-- Finite-horizon Ville maximal inequality in ratio form: for a real-valued supermartingale `X`
on a finite measure space satisfying `∀ n, 0 ≤ᵐ[μ] X n`, every `N : ℕ`, and every `0 < l`,
`μ.real {ω | l ≤ partialSups X N ω} ≤ (∫ ω, X 0 ω ∂μ) / l`. -/
theorem Supermartingale.measureReal_partialSups_ge_le [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) (hX0 : ∀ n, 0 ≤ᵐ[μ] X n)
    (N : ℕ) {l : ℝ} (hl : 0 < l) :
    μ.real {ω | l ≤ partialSups X N ω} ≤ (∫ ω, X 0 ω ∂μ) / l := by
  rw [le_div_iff₀ hl, mul_comm]
  exact hX.mul_measureReal_partialSups_ge_le hX0 N l

/-- Finite-horizon Ville maximal inequality in `ℝ≥0∞`: for a real-valued supermartingale `X` on a
finite measure space satisfying `∀ n, 0 ≤ᵐ[μ] X n`, every `N : ℕ`, and every `ε : ℝ≥0`,
`(ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ partialSups X N ω} ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂μ)`. -/
theorem Supermartingale.mul_measure_partialSups_ge_le [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) (hX0 : ∀ n, 0 ≤ᵐ[μ] X n)
    (N : ℕ) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ partialSups X N ω} ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂μ) := by
  have hreal := hX.mul_measureReal_partialSups_ge_le hX0 N ε
  have hof := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_measureReal] at hof

/-- Infinite-horizon (anytime-valid) Ville maximal inequality in real measure: for a real-valued
supermartingale `X` on a finite measure space satisfying `∀ n, 0 ≤ᵐ[μ] X n` and every threshold
`0 ≤ l`, `l * μ.real {ω | ∃ n : ℕ, l ≤ X n ω} ≤ ∫ ω, X 0 ω ∂μ`. -/
theorem Supermartingale.mul_measureReal_exists_ge_le [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) (hX0 : ∀ n, 0 ≤ᵐ[μ] X n)
    {l : ℝ} (hl : 0 ≤ l) :
    l * μ.real {ω | ∃ n : ℕ, l ≤ X n ω} ≤ ∫ ω, X 0 ω ∂μ := by
  let ε : ℝ≥0 := ⟨l, hl⟩
  have henn := hX.mul_measure_exists_ge_le hX0 ε
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  have hint0 : 0 ≤ ∫ ω, X 0 ω ∂μ := integral_nonneg_of_ae (hX0 0)
  rw [ENNReal.toReal_ofReal hint0, ENNReal.toReal_mul, ENNReal.coe_toReal] at htoReal
  exact htoReal

/-- Infinite-horizon Ville maximal inequality in ratio form: for a real-valued supermartingale `X`
on a finite measure space satisfying `∀ n, 0 ≤ᵐ[μ] X n` and every `0 < l`,
`μ.real {ω | ∃ n : ℕ, l ≤ X n ω} ≤ (∫ ω, X 0 ω ∂μ) / l`. -/
theorem Supermartingale.measureReal_exists_ge_le [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) (hX0 : ∀ n, 0 ≤ᵐ[μ] X n)
    {l : ℝ} (hl : 0 < l) :
    μ.real {ω | ∃ n : ℕ, l ≤ X n ω} ≤ (∫ ω, X 0 ω ∂μ) / l := by
  rw [le_div_iff₀ hl, mul_comm]
  exact hX.mul_measureReal_exists_ge_le hX0 hl.le

/-- Extended-supremum infinite-horizon Ville inequality: for a real-valued supermartingale `X` on a
finite measure space satisfying `∀ n, 0 ≤ᵐ[μ] X n` and every `0 < l`,
`l * μ.real {ω | ENNReal.ofReal l < ⨆ n : ℕ, ENNReal.ofReal (X n ω)} ≤ ∫ ω, X 0 ω ∂μ`. -/
theorem Supermartingale.mul_measureReal_iSup_ofReal_gt_le [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) (hX0 : ∀ n, 0 ≤ᵐ[μ] X n)
    {l : ℝ} (hl : 0 < l) :
    l * μ.real {ω | ENNReal.ofReal l < ⨆ n : ℕ, ENNReal.ofReal (X n ω)} ≤
      ∫ ω, X 0 ω ∂μ := by
  have hsub : {ω | ENNReal.ofReal l < ⨆ n : ℕ, ENNReal.ofReal (X n ω)} ⊆
      {ω | ∃ n : ℕ, l ≤ X n ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, lt_iSup_iff] at hω
    obtain ⟨n, hn⟩ := hω
    have hpos : 0 < ENNReal.ofReal (X n ω) := (ENNReal.ofReal_pos.mpr hl).trans hn
    exact ⟨n, ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp hpos)).mp hn).le⟩
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hl.le).trans
    (hX.mul_measureReal_exists_ge_le hX0 hl.le)

/-- Strict real-supremum infinite-horizon Ville inequality: for a real-valued supermartingale `X`
on a finite measure space satisfying `∀ n, 0 ≤ᵐ[μ] X n` and every `0 < l`,
`l * μ.real {ω | l < ⨆ n : ℕ, X n ω} ≤ ∫ ω, X 0 ω ∂μ`.

Note on conditionally complete supremum conventions: in `ℝ`, `⨆ n : ℕ, X n ω` defaults to `0` on
trajectories unbounded above; because `0 < l`, `l < ⨆ n : ℕ, X n ω` forces `Set.range (X · ω)` to
be bounded above and hence genuinely witnesses `∃ n, l < X n ω`. For trajectories that may diverge
to `+∞`, see `MeasureTheory.Supermartingale.mul_measureReal_iSup_ofReal_gt_le` or
`MeasureTheory.Supermartingale.mul_measureReal_exists_ge_le`. -/
theorem Supermartingale.mul_measureReal_iSup_gt_le [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) (hX0 : ∀ n, 0 ≤ᵐ[μ] X n)
    {l : ℝ} (hl : 0 < l) :
    l * μ.real {ω | l < ⨆ n : ℕ, X n ω} ≤ ∫ ω, X 0 ω ∂μ := by
  have hsub : {ω | l < ⨆ n : ℕ, X n ω} ⊆ {ω | ∃ n : ℕ, l ≤ X n ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ X n ω) := by
      by_contra hnb
      rw [iSup, Real.sSup_of_not_bddAbove hnb] at hω
      exact not_lt_of_ge hl.le hω
    obtain ⟨n, hn⟩ := (lt_ciSup_iff hbdd).mp hω
    exact ⟨n, hn.le⟩
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hl.le).trans
    (hX.mul_measureReal_exists_ge_le hX0 hl.le)

/-- Anytime-valid Ville bound for nonnegative test supermartingales: if `X` is a real-valued
supermartingale on a probability space satisfying `∀ n, 0 ≤ᵐ[μ] X n` and `∫ ω, X 0 ω ∂μ ≤ 1`, then
for every `0 < l`, `μ.real {ω | ∃ n : ℕ, l ≤ X n ω} ≤ 1 / l`. -/
theorem Supermartingale.measureReal_exists_ge_le_inv [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ) (hX0 : ∀ n, 0 ≤ᵐ[μ] X n)
    (hinit : ∫ ω, X 0 ω ∂μ ≤ 1) {l : ℝ} (hl : 0 < l) :
    μ.real {ω | ∃ n : ℕ, l ≤ X n ω} ≤ 1 / l :=
  (hX.measureReal_exists_ge_le hX0 hl).trans (div_le_div_of_nonneg_right hinit hl.le)

end Ville

/-! ### Freedman cumulant and exponential supermartingale -/

section FreedmanSupermartingale

/-- The Bernstein–Freedman cumulant function `ψ_b(θ) = θ^2 / (2 * (1 - θ * b / 3))`, governing the
predictable quadratic variation compensator of a supermartingale with increments bounded above by
`b` on the domain `θ * b < 3`. -/
def freedmanCumulant (b θ : ℝ) : ℝ :=
  θ ^ 2 / (2 * (1 - θ * b / 3))

/-- Definitional equation for the Bernstein–Freedman cumulant `freedmanCumulant`. -/
theorem freedmanCumulant_def (b θ : ℝ) :
    freedmanCumulant b θ = θ ^ 2 / (2 * (1 - θ * b / 3)) :=
  (rfl)

/-- At tilt `θ = 0`, the Bernstein–Freedman cumulant vanishes for every increment bound `b`. -/
@[simp, grind =]
theorem freedmanCumulant_zero_right (b : ℝ) :
    freedmanCumulant b 0 = 0 := by
  simp [freedmanCumulant_def]

/-- At increment bound `b = 0`, the Bernstein–Freedman cumulant reduces to the Gaussian cumulant
`θ ^ 2 / 2`. -/
@[simp, grind =]
theorem freedmanCumulant_zero_left (θ : ℝ) :
    freedmanCumulant 0 θ = θ ^ 2 / 2 := by
  simp [freedmanCumulant_def]

/-- Nonnegativity of `MeasureTheory.freedmanCumulant b θ` on the domain `θ * b < 3`. -/
theorem freedmanCumulant_nonneg {b θ : ℝ} (hθb : θ * b < 3) :
    0 ≤ freedmanCumulant b θ := by
  rw [freedmanCumulant_def]
  have hden : 0 < 2 * (1 - θ * b / 3) := by linarith
  exact div_nonneg (sq_nonneg θ) hden.le

/-- The exponential Freedman supermartingale process
`Z_n^(θ)(ω) = exp(θ * M_n(ω) - ψ_b(θ) * ⟨M⟩_n(ω))` associated with a discrete-time real-valued
process `M`, filtration `ℱ`, measure `μ`, increment upper bound `b`, and tilt `θ`. -/
def freedmanProcess {Ω : Type*} {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b θ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (θ * M n ω - freedmanCumulant b θ * predictableQuadVariation M ℱ μ n ω)

/-- Definitional equation for the exponential Freedman process `freedmanProcess`. -/
theorem freedmanProcess_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b θ : ℝ) (n : ℕ) (ω : Ω) :
    freedmanProcess M ℱ μ b θ n ω =
      Real.exp (θ * M n ω - freedmanCumulant b θ * predictableQuadVariation M ℱ μ n ω) :=
  (rfl)

/-- At tilt `θ = 0`, the exponential Freedman process is identically `1`. -/
@[simp, grind =]
theorem freedmanProcess_zero_theta {Ω : Type*} {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b : ℝ) (n : ℕ) (ω : Ω) :
    freedmanProcess M ℱ μ b 0 n ω = 1 := by
  simp [freedmanProcess_def]

/-- Pointwise strict positivity of the exponential Freedman process `Z_n^(θ)(ω)`. -/
theorem freedmanProcess_pos {Ω : Type*} {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b θ : ℝ) (n : ℕ) (ω : Ω) :
    0 < freedmanProcess M ℱ μ b θ n ω :=
  Real.exp_pos _

/-- Pointwise nonnegativity of the exponential Freedman process `Z_n^(θ)(ω)`. -/
theorem freedmanProcess_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b θ : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ freedmanProcess M ℱ μ b θ n ω :=
  (freedmanProcess_pos M ℱ μ b θ n ω).le

/-- At time `0`, whenever `M 0 ω = 0`, the exponential Freedman process evaluates to `1`. -/
@[simp]
theorem freedmanProcess_zero_of_eq_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {M : ℕ → Ω → ℝ} (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b θ : ℝ) {ω : Ω}
    (hM0 : M 0 ω = 0) :
    freedmanProcess M ℱ μ b θ 0 ω = 1 := by
  simp [freedmanProcess_def, hM0]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma ae_le_nat_mul_of_increment_le {M : ℕ → Ω → ℝ} {b : ℝ}
    (hM0 : M 0 =ᵐ[μ] 0) (hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b) (n : ℕ) :
    ∀ᵐ ω ∂μ, M n ω ≤ n * b := by
  induction n with
  | zero =>
    filter_upwards [hM0] with ω hω
    simp only [Pi.zero_apply, Nat.cast_zero, zero_mul] at hω ⊢
    exact hω.le
  | succ k ih =>
    filter_upwards [ih, hb k] with ω h1 h2
    push_cast
    linarith

private lemma stronglyAdapted_freedmanProcess {M : ℕ → Ω → ℝ}
    (hM : StronglyAdapted ℱ M) (b θ : ℝ) :
    StronglyAdapted ℱ (freedmanProcess M ℱ μ b θ) := fun n ↦ by
  have hexp : StronglyMeasurable[ℱ n]
      (fun ω ↦ θ * M n ω - freedmanCumulant b θ * predictableQuadVariation M ℱ μ n ω) :=
    ((hM n).const_mul θ).sub
      ((stronglyAdapted_predictableQuadVariation M ℱ μ n).const_mul (freedmanCumulant b θ))
  exact Real.continuous_exp.comp_stronglyMeasurable hexp

private lemma ae_freedmanProcess_le_exp {M : ℕ → Ω → ℝ}
    {b θ : ℝ} (hM0 : M 0 =ᵐ[μ] 0) (hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b)
    (hθ : 0 ≤ θ) (hθb : θ * b < 3) (n : ℕ) :
    ∀ᵐ ω ∂μ, freedmanProcess M ℱ μ b θ n ω ≤ Real.exp (n * (θ * b)) := by
  have hψ : 0 ≤ freedmanCumulant b θ := freedmanCumulant_nonneg hθb
  filter_upwards [ae_le_nat_mul_of_increment_le hM0 hb n,
    ae_nonneg_predictableQuadVariation M ℱ μ] with ω hMn hVn
  rw [freedmanProcess_def, Real.exp_le_exp]
  have h1 : θ * M n ω ≤ θ * (n * b) := mul_le_mul_of_nonneg_left hMn hθ
  have h2 : 0 ≤ freedmanCumulant b θ * predictableQuadVariation M ℱ μ n ω :=
    mul_nonneg hψ (hVn n)
  linarith

/-- Exponential supermartingale from conditionally bounded increments: on a probability space, if
`M` is a real-valued square-integrable supermartingale with `M 0 =ᵐ[μ] 0` and one-step increments
`M (k + 1) - M k ≤ b` almost surely (`0 ≤ b`), then for every `0 ≤ θ` with `θ * b < 3`,
`MeasureTheory.freedmanProcess M ℱ μ b θ` is a supermartingale with respect to `(ℱ, μ)`. -/
theorem Supermartingale.freedmanProcess [IsProbabilityMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {b θ : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    Supermartingale (MeasureTheory.freedmanProcess M ℱ μ b θ) ℱ μ := by
  let Z := MeasureTheory.freedmanProcess M ℱ μ b θ
  have hadp : StronglyAdapted ℱ Z := stronglyAdapted_freedmanProcess hM.stronglyAdapted b θ
  have hintZ : ∀ n, Integrable (Z n) μ := fun n ↦ by
    refine Integrable.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable
      (Real.exp (n * (θ * b))) ?_
    filter_upwards [ae_freedmanProcess_le_exp hM0 hb hθ hθb n] with ω hω
    rw [Real.norm_of_nonneg (freedmanProcess_nonneg M ℱ μ b θ n ω)]
    exact hω
  refine supermartingale_nat hadp hintZ fun k ↦ ?_
  let v : Ω → ℝ := μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k]
  let W : Ω → ℝ := fun ω ↦ Z k ω * Real.exp (-freedmanCumulant b θ * v ω)
  let G : Ω → ℝ := fun ω ↦ Real.exp (θ * (M (k + 1) ω - M k ω))
  have hv_meas : StronglyMeasurable[ℱ k] v := stronglyMeasurable_condExp
  have hW_meas : StronglyMeasurable[ℱ k] W :=
    (hadp k).mul (Real.continuous_exp.comp_stronglyMeasurable (hv_meas.const_mul _))
  have hfact : Z (k + 1) = W * G := by
    ext ω
    simp only [Z, W, G, v, Pi.mul_apply, freedmanProcess_def, predictableQuadVariation_succ]
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hG_meas : StronglyMeasurable G :=
    Real.continuous_exp.comp_stronglyMeasurable
      ((((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
        ((hM.stronglyMeasurable k).mono (ℱ.le k))).const_mul θ)
  have hG_bdd : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ Real.exp (θ * b) := by
    filter_upwards [hb k] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hω hθ
  have hG_int : Integrable G μ := Integrable.of_bound hG_meas.aestronglyMeasurable _ hG_bdd
  have hWG_int : Integrable (W * G) μ := by
    rw [← hfact]
    exact hintZ (k + 1)
  have hpull : μ[Z (k + 1) | ℱ k] =ᵐ[μ] W * μ[G | ℱ k] := by
    rw [hfact]
    exact condExp_mul_of_stronglyMeasurable_left hW_meas hWG_int hG_int
  let Δ : Ω → ℝ := fun ω ↦ M (k + 1) ω - M k ω
  have hΔ_int : Integrable Δ μ := (hM.integrable (k + 1)).sub (hM.integrable k)
  have hΔ2_int : Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ :=
    ((hL2 (k + 1)).sub (hL2 k)).integrable_norm_pow (by norm_num)
  let Q : Ω → ℝ := fun ω ↦ 1 + θ * Δ ω + freedmanCumulant b θ * ‖M (k + 1) ω - M k ω‖ ^ 2
  have hQ_int : Integrable Q μ :=
    ((integrable_const 1).add (hΔ_int.const_mul θ)).add (hΔ2_int.const_mul (freedmanCumulant b θ))
  have hbern : G ≤ᵐ[μ] Q := by
    filter_upwards [hb k] with ω hω
    have hxc : θ * Δ ω ≤ θ * b := mul_le_mul_of_nonneg_left hω hθ
    have hexp := Real.exp_le_one_add_add_sq_div_of_le hxc (mul_nonneg hθ hb0) hθb
    have hsq : (θ * Δ ω) ^ 2 / (2 * (1 - θ * b / 3)) =
        freedmanCumulant b θ * ‖M (k + 1) ω - M k ω‖ ^ 2 := by
      rw [freedmanCumulant_def, Real.norm_eq_abs, sq_abs]
      ring
    simpa only [G, Q, Δ, hsq] using hexp
  have hcond_le : μ[G | ℱ k] ≤ᵐ[μ] μ[Q | ℱ k] := condExp_mono hG_int hQ_int hbern
  have hcond_Q : μ[Q | ℱ k] =ᵐ[μ] fun ω ↦ 1 + θ * μ[Δ | ℱ k] ω + freedmanCumulant b θ * v ω := by
    have h12 : Integrable (fun ω ↦ 1 + θ * Δ ω) μ :=
      (integrable_const 1).add (hΔ_int.const_mul θ)
    have h3 : Integrable (fun ω ↦ freedmanCumulant b θ * ‖M (k + 1) ω - M k ω‖ ^ 2) μ :=
      hΔ2_int.const_mul (freedmanCumulant b θ)
    have ha1 := condExp_add h12 h3 (ℱ k)
    have ha2 := condExp_add (integrable_const (1 : ℝ)) (hΔ_int.const_mul θ) (ℱ k)
    have hc1 : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ k] = fun _ ↦ 1 := condExp_const (ℱ.le k) 1
    have hsΔ : μ[fun ω ↦ θ * Δ ω | ℱ k] =ᵐ[μ] θ • μ[Δ | ℱ k] := condExp_smul θ Δ (ℱ k)
    have hsv : μ[fun ω ↦ freedmanCumulant b θ * ‖M (k + 1) ω - M k ω‖ ^ 2 | ℱ k] =ᵐ[μ]
        freedmanCumulant b θ • v :=
      condExp_smul (freedmanCumulant b θ) (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) (ℱ k)
    filter_upwards [ha1, ha2, hsΔ, hsv] with ω h_a1 h_a2 h_sΔ h_sv
    have h_a1' : μ[Q | ℱ k] ω = μ[(fun _ ↦ (1 : ℝ)) + fun ω ↦ θ * Δ ω | ℱ k] ω +
        μ[fun ω ↦ freedmanCumulant b θ * ‖M (k + 1) ω - M k ω‖ ^ 2 | ℱ k] ω := h_a1
    have h_a2' : μ[(fun _ ↦ (1 : ℝ)) + fun ω ↦ θ * Δ ω | ℱ k] ω =
        1 + μ[fun ω ↦ θ * Δ ω | ℱ k] ω := by
      rw [h_a2, Pi.add_apply, hc1]
    simp only [Pi.smul_apply, smul_eq_mul] at h_sΔ h_sv
    rw [h_a1', h_a2', h_sΔ, h_sv]
  have hcond_Δ : μ[Δ | ℱ k] ≤ᵐ[μ] 0 := by
    have hsub := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
    have hMk : μ[M k | ℱ k] = M k :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k) (hM.integrable k)
    filter_upwards [hsub, hM.condExp_ae_le (Nat.le_succ k)] with ω hs hle
    change μ[M (k + 1) - M k | ℱ k] ω ≤ 0
    rw [hs, Pi.sub_apply, hMk]
    linarith
  filter_upwards [hpull, hcond_le, hcond_Q, hcond_Δ] with ω hp hle hq hδ
  rw [hp, Pi.mul_apply]
  have hG_bound : μ[G | ℱ k] ω ≤ Real.exp (freedmanCumulant b θ * v ω) := by
    have hθδ : θ * μ[Δ | ℱ k] ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ hδ
    have hlin : μ[G | ℱ k] ω ≤ freedmanCumulant b θ * v ω + 1 := by linarith
    exact hlin.trans (Real.add_one_le_exp _)
  have hW_nonneg : 0 ≤ W ω :=
    mul_nonneg (freedmanProcess_nonneg M ℱ μ b θ k ω) (Real.exp_pos _).le
  calc W ω * μ[G | ℱ k] ω
      ≤ W ω * Real.exp (freedmanCumulant b θ * v ω) :=
        mul_le_mul_of_nonneg_left hG_bound hW_nonneg
    _ = Z k ω * (Real.exp (-freedmanCumulant b θ * v ω) *
          Real.exp (freedmanCumulant b θ * v ω)) := by
        simp only [W, mul_assoc]
    _ = Z k ω := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- Under the hypotheses of `MeasureTheory.Supermartingale.freedmanProcess`, the expectation of
`MeasureTheory.freedmanProcess M ℱ μ b θ n` is at most `1` at every time `n : ℕ`. -/
theorem Supermartingale.integral_freedmanProcess_le_one [IsProbabilityMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {b θ : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) (n : ℕ) :
    ∫ ω, MeasureTheory.freedmanProcess M ℱ μ b θ n ω ∂μ ≤ 1 := by
  have hZ := hM.freedmanProcess hM0 hL2 hb0 hb hθ hθb
  have hle := hZ.setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hle
  have h0 : MeasureTheory.freedmanProcess M ℱ μ b θ 0 =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hM0] with ω hω
    exact freedmanProcess_zero_of_eq_zero ℱ μ b θ hω
  rw [integral_congr_ae h0, integral_const, probReal_univ, smul_eq_mul, mul_one] at hle
  exact hle

end FreedmanSupermartingale

/-! ### Freedman's martingale concentration inequality -/

section FreedmanConcentration

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- **Freedman's one-sided supermartingale concentration inequality**: on a probability space, if
`M` is a real-valued square-integrable supermartingale with `M 0 =ᵐ[μ] 0` and one-step increments
`M (k + 1) - M k ≤ b` almost surely (`0 ≤ b`), then for every `0 ≤ ε` and `0 < v`,
`μ.real {ω | ∃ n : ℕ, ε ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ≤
Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem Supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le
    [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ μ)
    (hM0 : M 0 =ᵐ[μ] 0) (hL2 : ∀ n, MemLp (M n) 2 μ) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b) {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 < v) :
    μ.real {ω | ∃ n : ℕ, ε ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ≤
      Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  let D : ℝ := v + b * ε / 3
  have hD : 0 < D := by positivity
  let θ : ℝ := ε / D
  have hθ : 0 ≤ θ := div_nonneg hε_pos.le hD.le
  have hθb : θ * b < 3 := by
    rw [show θ * b = ε * b / D from div_mul_eq_mul_div ε D b, div_lt_iff₀ hD]
    dsimp only [D]
    linarith
  have hZ := hM.freedmanProcess hM0 hL2 hb0 hb hθ hθb
  have hZ0 : ∫ ω, MeasureTheory.freedmanProcess M ℱ μ b θ 0 ω ∂μ ≤ 1 :=
    hM.integral_freedmanProcess_le_one hM0 hL2 hb0 hb hθ hθb 0
  have hψ_nonneg : 0 ≤ freedmanCumulant b θ := freedmanCumulant_nonneg hθb
  have hexp_ident : θ * ε - freedmanCumulant b θ * v = ε ^ 2 / (2 * D) := by
    have h1 : 1 - θ * b / 3 = v / D := by
      dsimp only [θ, D]
      field_simp
      ring
    rw [freedmanCumulant_def, h1]
    dsimp only [θ]
    field_simp
    ring
  let l : ℝ := Real.exp (ε ^ 2 / (2 * D))
  have hl : 0 < l := Real.exp_pos _
  have hsub : {ω | ∃ n : ℕ, ε ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ⊆
      {ω | ∃ n : ℕ, l ≤ MeasureTheory.freedmanProcess M ℱ μ b θ n ω} := by
    rintro ω ⟨n, hMn, hVn⟩
    refine ⟨n, ?_⟩
    rw [freedmanProcess_def]
    refine Real.exp_le_exp.mpr ?_
    rw [← hexp_ident]
    have h1 : θ * ε ≤ θ * M n ω := mul_le_mul_of_nonneg_left hMn hθ
    have h2 : freedmanCumulant b θ * predictableQuadVariation M ℱ μ n ω ≤
        freedmanCumulant b θ * v := mul_le_mul_of_nonneg_left hVn hψ_nonneg
    linarith
  calc μ.real {ω | ∃ n : ℕ, ε ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v}
      ≤ μ.real {ω | ∃ n : ℕ, l ≤ MeasureTheory.freedmanProcess M ℱ μ b θ n ω} :=
        measureReal_mono hsub
    _ ≤ 1 / l :=
        hZ.measureReal_exists_ge_le_inv
          (fun n ↦ ae_of_all _ (freedmanProcess_nonneg M ℱ μ b θ n)) hZ0 hl
    _ = Real.exp (-ε ^ 2 / (2 * D)) := by
        dsimp only [l]
        rw [one_div, ← Real.exp_neg, neg_div']

private lemma memLp_two_of_ae_abs_increment_le [IsProbabilityMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (hM0 : M 0 =ᵐ[μ] 0) {b : ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ b) (n : ℕ) :
    MemLp (M n) 2 μ := by
  have hbdd : ∀ m, ∀ᵐ ω ∂μ, |M m ω| ≤ m * b := fun m ↦ by
    induction m with
    | zero =>
      filter_upwards [hM0] with ω hω
      simp only [Pi.zero_apply, hω, abs_zero, Nat.cast_zero, zero_mul, le_rfl]
    | succ k ih =>
      filter_upwards [ih, hb k] with ω h1 h2
      have htri : |M (k + 1) ω| ≤ |M k ω| + |M (k + 1) ω - M k ω| := by
        simpa only [add_sub_cancel] using abs_add_le (M k ω) (M (k + 1) ω - M k ω)
      push_cast
      linarith
  refine MemLp.of_bound ((hM n).mono (ℱ.le n)).aestronglyMeasurable (n * b) ?_
  filter_upwards [hbdd n] with ω hω
  simpa only [Real.norm_eq_abs] using hω

/-- **Freedman's two-sided martingale concentration inequality**: on a probability space, if `M` is
a real-valued martingale with `M 0 =ᵐ[μ] 0` and two-sided bounded increments
`|M (k + 1) - M k| ≤ b` almost surely (`0 ≤ b`), then for every `0 ≤ ε` and `0 < v`,
`μ.real {ω | ∃ n : ℕ, ε ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ≤
2 * Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem Martingale.measureReal_exists_abs_ge_and_predictableQuadVariation_le
    [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hM0 : M 0 =ᵐ[μ] 0) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ b) {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 < v) :
    μ.real {ω | ∃ n : ℕ, ε ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  have hL2 : ∀ n, MemLp (M n) 2 μ :=
    memLp_two_of_ae_abs_increment_le hM.stronglyAdapted hM0 hb
  have hb_pos : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b := fun k ↦ by
    filter_upwards [hb k] with ω hω using (le_abs_self _).trans hω
  have hb_neg : ∀ k, ∀ᵐ ω ∂μ, (-M) (k + 1) ω - (-M) k ω ≤ b := fun k ↦ by
    filter_upwards [hb k] with ω hω
    have h1 : -(M (k + 1) ω - M k ω) ≤ b := (neg_le_abs _).trans hω
    simp only [Pi.neg_apply]
    linarith
  have hM0_neg : (-M) 0 =ᵐ[μ] 0 := by
    filter_upwards [hM0] with ω hω
    simp only [Pi.neg_apply, Pi.zero_apply, hω, neg_zero]
  have hupper := hM.supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le
    hM0 hL2 hb0 hb_pos hε hv
  have hlower := hM.neg.supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le
    hM0_neg (fun n ↦ (hL2 n).neg) hb0 hb_neg hε hv
  have hsub : {ω | ∃ n : ℕ, ε ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ⊆
      {ω | ∃ n : ℕ, ε ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ∪
        {ω | ∃ n : ℕ, ε ≤ (-M) n ω ∧ predictableQuadVariation (-M) ℱ μ n ω ≤ v} := by
    rintro ω ⟨n, habs, hVn⟩
    rcases le_abs.mp habs with hpos | hneg
    · exact Or.inl ⟨n, hpos, hVn⟩
    · exact Or.inr ⟨n, hneg, by simpa only [predictableQuadVariation_neg] using hVn⟩
  calc μ.real {ω | ∃ n : ℕ, ε ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ v}
      ≤ μ.real ({ω | ∃ n : ℕ, ε ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ∪
          {ω | ∃ n : ℕ, ε ≤ (-M) n ω ∧ predictableQuadVariation (-M) ℱ μ n ω ≤ v}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ n : ℕ, ε ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} +
          μ.real {ω | ∃ n : ℕ, ε ≤ (-M) n ω ∧ predictableQuadVariation (-M) ℱ μ n ω ≤ v} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by linarith

end FreedmanConcentration

/-! ### Sharpness and non-vacuity witnesses on a nontrivial probability space -/

section Witnesses

/-- Sharpness and non-vacuity witness for Ville's maximal inequality on the nontrivial probability
space `Bool`: there exists a non-constant nonnegative supermartingale `X` with `∫ X 0 ∂μ = 1` for
which Ville's infinite-horizon bound at threshold `l = 2` holds with exact equality
`μ.real {ω | ∃ n, 2 ≤ X n ω} = 1 / 2 = (∫ ω, X 0 ω ∂μ) / 2`. -/
theorem exists_nontrivial_supermartingale_ville_tight :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Supermartingale X ℱ μ ∧
      (∀ n ω, 0 ≤ X n ω) ∧
      X 1 true ≠ X 1 false ∧
      ∫ ω, X 0 ω ∂μ = 1 ∧
      μ.real {ω | ∃ n : ℕ, 2 ≤ X n ω} = (∫ ω, X 0 ω ∂μ) / 2 := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let X : ℕ → Bool → ℝ := (fun _ _ ↦ (1 : ℝ)) + fairCoinWalk
  have hmg : Martingale X fairCoinFiltration μ :=
    (martingale_const fairCoinFiltration μ 1).add martingale_fairCoinWalk
  have hintX0 : ∫ ω, X 0 ω ∂μ = 1 := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [X, Pi.add_apply, fairCoinWalk_zero]
    norm_num
  refine ⟨μ, fairCoinFiltration, X, inferInstance, hmg.supermartingale, ?_, ?_, hintX0, ?_⟩
  · rintro (_ | n) (_ | _) <;> simp [X]
  · simp [X]
  · have hset : {ω : Bool | ∃ n : ℕ, 2 ≤ X n ω} = {true} := by
      ext b
      cases b with
      | false =>
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false,
          not_exists]
        rintro (_ | n) <;> simp [X]
      | true =>
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
        exact ⟨1, by simp only [X, Pi.add_apply, fairCoinWalk_succ]; norm_num⟩
    have hμ_true : μ.real {true} = 1 / 2 := by
      rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton true) (by simp) (by simp)]
    rw [hset, hμ_true, hintX0]

/-- Non-vacuity witness for Freedman's martingale concentration inequality on the nontrivial
probability space `Bool`: the stopped fair-coin walk satisfies all hypotheses of Freedman's
two-sided inequality with `b = 1`, `ε = 1`, `v = 1`, and has strictly positive crossing probability
`0 < μ.real {ω | ∃ n, 1 ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ 1}`. -/
theorem exists_nontrivial_martingale_freedman :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      M 0 = 0 ∧
      M 1 true ≠ M 1 false ∧
      (∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ 1) ∧
      0 < μ.real {ω | ∃ n : ℕ, 1 ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ 1} ∧
      μ.real {ω | ∃ n : ℕ, 1 ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ 1} ≤
        2 * Real.exp (-1 ^ 2 / (2 * (1 + 1 * 1 / 3))) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hM0 : fairCoinWalk 0 = 0 := by ext b; exact fairCoinWalk_zero b
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, martingale_fairCoinWalk, hM0,
    by simp only [fairCoinWalk_succ]; norm_num, ?_, ?_, ?_⟩
  · intro k
    refine ae_of_all _ fun b ↦ ?_
    cases k <;> cases b <;> simp
  · have hV1 : ∀ b, predictableQuadVariation fairCoinWalk fairCoinFiltration μ 1 b = 1 :=
      fun b ↦ by
        rw [predictableQuadVariation_succ, predictableQuadVariation_zero, zero_add]
        have hsq : (fun ω' : Bool ↦ ‖fairCoinWalk 1 ω' - fairCoinWalk 0 ω'‖ ^ 2) =
            fun _ ↦ (1 : ℝ) := by
          ext ω'
          cases ω' <;> simp
        rw [hsq, condExp_const (fairCoinFiltration.le 0) (1 : ℝ)]
    have huniv : {ω : Bool | ∃ n : ℕ, 1 ≤ |fairCoinWalk n ω| ∧
        predictableQuadVariation fairCoinWalk fairCoinFiltration μ n ω ≤ 1} =
        Set.univ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨1, ?_, (hV1 b).le⟩
      cases b <;> simp
    rw [huniv, probReal_univ]
    exact zero_lt_one
  · refine martingale_fairCoinWalk.measureReal_exists_abs_ge_and_predictableQuadVariation_le
      (EventuallyEq.of_eq hM0) zero_le_one (fun k ↦ ae_of_all _ fun b ↦ ?_) zero_le_one zero_lt_one
    cases k <;> cases b <;> simp

end Witnesses

end MeasureTheory

end
