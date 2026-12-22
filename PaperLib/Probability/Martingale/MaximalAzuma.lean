module

public import PaperLib.Probability.Martingale.Concentration

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Probability.Moments.Azuma

/-!
# Maximal Azuma–Hoeffding Inequalities with Predictable Intervals and Bad Events

This module develops maximal (running-maximum) Azuma–Hoeffding concentration inequalities for
discrete-time real-valued martingales whose one-step increments lie in predictable
(`ℱ k`-measurable) bounded intervals `[a k ω, b k ω]` controlled by `ℱ 0`-measurable width bounds
`2 * c k ω`, together with predictable bad-event relaxations, natural-filtration bridges, and
nontrivial witnesses on `Bool`:

1. **Conditional Hoeffding for `m`-measurable (predictable) intervals**:
   - `ProbabilityTheory.ae_abs_le_of_mem_Icc_condExp_eq_zero`: if `D` is integrable with
     `P[D | m] =ᵐ[P] 0` and `D ω ∈ [a ω, b ω]` a.s. where `a, b` are `m`-strongly measurable and
     `b ω - a ω ≤ C ω` a.s., then `a ≤ᵐ[P] 0`, `0 ≤ᵐ[P] b`, and `∀ᵐ ω ∂P, |D ω| ≤ C ω`.
   - `ProbabilityTheory.condExp_exp_mul_le_of_mem_Icc_measurable`: under the same hypotheses with
     `exp (t * D)` integrable,
     `P[fun ω ↦ Real.exp (t * D ω) | m] ≤ᵐ[P] fun ω ↦ Real.exp (C ω ^ 2 * t ^ 2 / 8)`.
2. **Maximal Azuma–Hoeffding with predictable intervals and `ℱ 0`-measurable variance bound**:
   - One-sided running-maximum tail bounds `exp (-ε ^ 2 / (2 * V))`:
     `MeasureTheory.Martingale.measureReal_exists_le_sub_gt_le_of_predictable_Icc_of_measurable`,
     `MeasureTheory.Martingale.measureReal_exists_le_sub_ge_le_of_predictable_Icc_of_measurable`.
   - Two-sided maximal bounds `2 * exp (-ε ^ 2 / (2 * V))` and failure-probability `δ ∈ (0, 1)`
     quantile form (`predictable_Icc_of_measurable` variants).
   - Constant-`c` (`c : ℕ → ℝ`) specializations and terminal (`|Z N ω - Z 0 ω|`) corollaries.
3. **Predictable bad-event / failure-probability generalization**:
   - If the predictable width bound `b k - a k ≤ 2 * c k` fails with probability at most `η`,
     the maximal deviation bound holds up to additive `η`, proved via the masked martingale
     `M (k + 1) = M k + 1_{∀ j ≤ k, b j - a j ≤ 2 * c j} * (Z (k + 1) - Z k)`.
4. **Natural-filtration sequence bridges**:
   - Specializations of the measurable and bad-event maximal Azuma–Hoeffding bounds to
     `ℱ = Filtration.natural X hX`.
5. **Non-vacuity and sharpness witnesses on `Bool`**:
   - Positive witness realizing `measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc` with
     non-constant predictable interval bounds `[a k, b k]` and strictly positive crossing
     probability.
   - Sharpness witnesses showing failure when martingale conditional centering fails or when the
     interval width bound fails.

## Main declarations

* `ProbabilityTheory.ae_abs_le_of_mem_Icc_condExp_eq_zero`,
  `ProbabilityTheory.condExp_exp_mul_le_of_mem_Icc_measurable`
* In namespace `MeasureTheory.Martingale`:
  - `measureReal_exists_le_sub_gt_le_of_predictable_Icc_of_measurable`,
    `measureReal_exists_le_sub_ge_le_of_predictable_Icc_of_measurable`,
    `measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc_of_measurable`,
    `measureReal_exists_le_abs_sub_ge_le_of_predictable_Icc_of_measurable`,
    `measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc_of_measurable`
  - `measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc`,
    `measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc`,
    `measureReal_abs_sub_gt_le_of_predictable_Icc`,
    `measureReal_abs_sub_gt_lambda_le_of_predictable_Icc`
  - `measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc_with_bad`,
    `measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc_with_bad`
  - `measureReal_exists_le_abs_sub_gt_le_of_natural_predictable_Icc`,
    `measureReal_exists_le_abs_sub_gt_lambda_le_of_natural_predictable_Icc_with_bad`
* `MeasureTheory.exists_nontrivial_maximal_azuma_predictable_Icc_witness`,
  `MeasureTheory.exists_nonmartingale_violating_maximal_azuma`,
  `MeasureTheory.exists_wide_interval_violating_maximal_azuma`

## References

* Eric Hallman, *A Refined Probabilistic Error Bound for Sums*, arXiv:2104.06531 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Conditional Hoeffding for `m`-measurable (predictable) intervals -/

section ConditionalHoeffdingPredictable

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma ae_nonpos_of_mem_Ici_condExp_eq_zero [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {a D : Ω → ℝ} (ha : StronglyMeasurable[m] a) (hD_int : Integrable D P)
    (hlo : ∀ᵐ ω ∂P, a ω ≤ D ω) (hmean : P[D | m] =ᵐ[P] 0) :
    a ≤ᵐ[P] 0 := by
  by_contra hnot
  have hpos_set : 0 < P {ω | 0 < a ω} := by
    by_contra hle0
    have h0 : P {ω | 0 < a ω} = 0 := le_antisymm (not_lt.mp hle0) bot_le
    exact hnot (Filter.eventually_iff.mpr <| mem_ae_iff.mpr <| by
      simpa [Set.compl_def, not_le] using h0)
  have hunion : {ω | 0 < a ω} = ⋃ K : ℕ, {ω | 0 < a ω ∧ a ω ≤ (K : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hlt ↦ let ⟨K, hK⟩ := exists_nat_ge (a ω); ⟨K, hlt, hK⟩, fun ⟨_, hlt, _⟩ ↦ hlt⟩
  rw [hunion] at hpos_set
  have hpos_K : ∃ K : ℕ, 0 < P {ω | 0 < a ω ∧ a ω ≤ (K : ℝ)} := by
    by_contra hno
    push Not at hno
    exact hpos_set.ne' (measure_iUnion_null fun K ↦ le_antisymm (hno K) bot_le)
  obtain ⟨K, hPK⟩ := hpos_K
  let S : Set Ω := {ω | 0 < a ω ∧ a ω ≤ (K : ℝ)}
  have hS_m : MeasurableSet[m] S :=
    (measurableSet_lt measurable_const ha.measurable).inter
      (measurableSet_le ha.measurable measurable_const)
  have hint_S : IntegrableOn a S P := by
    refine IntegrableOn.of_bound (measure_lt_top P S)
      ((ha.mono hm).aestronglyMeasurable.restrict) (K : ℝ) ?_
    filter_upwards [ae_restrict_mem (hm S hS_m)] with ω ⟨hpos, hle⟩
    rwa [Real.norm_of_nonneg hpos.le]
  have hS_pos_int : 0 < ∫ ω in S, a ω ∂P := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_S).mpr ?_
    · filter_upwards [ae_restrict_mem (hm S hS_m)] with ω ⟨hpos, _⟩ using hpos.le
    · exact lt_of_lt_of_le hPK (measure_mono fun ω hω ↦ ⟨hω.1.ne', hω⟩)
  have hint_le : ∫ ω in S, a ω ∂P ≤ ∫ ω in S, D ω ∂P :=
    setIntegral_mono_ae_restrict hint_S hD_int.integrableOn (ae_restrict_of_ae hlo)
  have hD_zero : ∫ ω in S, D ω ∂P = 0 := by
    rw [← setIntegral_condExp hm hD_int hS_m]
    exact setIntegral_eq_zero_of_ae_eq_zero (hmean.mono fun _ h _ ↦ h)
  linarith

/-- If `D` is integrable with conditional mean zero given `m ≤ mΩ` and `D ω ∈ [a ω, b ω]` a.s.,
where `a, b` are `m`-strongly measurable and `b ω - a ω ≤ C ω` a.s., then `a ≤ᵐ[P] 0`,
`0 ≤ᵐ[P] b`, and `∀ᵐ ω ∂P, |D ω| ≤ C ω`. -/
theorem ae_abs_le_of_mem_Icc_condExp_eq_zero [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {a b C D : Ω → ℝ} (ha : StronglyMeasurable[m] a) (hb : StronglyMeasurable[m] b)
    (hD_int : Integrable D P) (hbound : ∀ᵐ ω ∂P, D ω ∈ Set.Icc (a ω) (b ω))
    (hwidth : ∀ᵐ ω ∂P, b ω - a ω ≤ C ω) (hmean : P[D | m] =ᵐ[P] 0) :
    a ≤ᵐ[P] 0 ∧ 0 ≤ᵐ[P] b ∧ ∀ᵐ ω ∂P, |D ω| ≤ C ω := by
  have ha_le := ae_nonpos_of_mem_Ici_condExp_eq_zero hm ha hD_int
    (hbound.mono fun _ h ↦ h.1) hmean
  have hneg_mean : P[-D | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_neg D m, hmean] with ω h1 h2
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith
  have hneg_le := ae_nonpos_of_mem_Ici_condExp_eq_zero hm hb.neg hD_int.neg
    (hbound.mono fun _ h ↦ neg_le_neg h.2) hneg_mean
  have hb_ge : 0 ≤ᵐ[P] b := hneg_le.mono fun _ h ↦ neg_nonpos.mp h
  refine ⟨ha_le, hb_ge, ?_⟩
  filter_upwards [ha_le, hb_ge, hbound, hwidth] with ω ha0 hb0 hmem hw
  have ha0' : a ω ≤ 0 := ha0
  have hb0' : 0 ≤ b ω := hb0
  exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma chord_coeffs_bound {a b t N : ℝ} (ha_le : |a| ≤ N) (hb_le : |b| ≤ N)
    (hab : a < b) :
    |(b * Real.exp (t * a) - a * Real.exp (t * b)) / (b - a)| ≤
        (1 + N * |t|) * Real.exp (|t| * N) ∧
      |(Real.exp (t * b) - Real.exp (t * a)) / (b - a)| ≤ |t| * Real.exp (|t| * N) := by
  have haN : -N ≤ a ∧ a ≤ N := abs_le.mp ha_le
  have hbN : -N ≤ b ∧ b ≤ N := abs_le.mp hb_le
  have hexp_pt : ∀ s ∈ Set.Icc a b, Real.exp (t * s) ≤ Real.exp (|t| * N) := fun s hs ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hs_abs : |s| ≤ N := abs_le.mpr ⟨by linarith [hs.1, haN.1], by linarith [hs.2, hbN.2]⟩
    calc
      t * s ≤ |t * s| := le_abs_self _
      _ = |t| * |s| := abs_mul t s
      _ ≤ |t| * N := mul_le_mul_of_nonneg_left hs_abs (abs_nonneg t)
  have hf_cont : ContinuousOn (fun s ↦ Real.exp (t * s)) (Set.Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hf_deriv : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ Real.exp (t * s)) (t * Real.exp (t * s)) s := fun s _ ↦ by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul t).exp
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
    (fun s ↦ Real.exp (t * s)) (fun s ↦ t * Real.exp (t * s)) hab hf_cont hf_deriv
  have hc1_bound : |(Real.exp (t * b) - Real.exp (t * a)) / (b - a)| ≤
      |t| * Real.exp (|t| * N) := by
    rw [← hξ_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hexp_pt ξ (Set.Ioo_subset_Icc_self hξ_mem)) (abs_nonneg t)
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hsplit : (b * Real.exp (t * a) - a * Real.exp (t * b)) / (b - a) =
      Real.exp (t * a) - a * ((Real.exp (t * b) - Real.exp (t * a)) / (b - a)) := by
    field_simp [hba_ne]
    ring
  have hexp_a : Real.exp (t * a) ≤ Real.exp (|t| * N) :=
    hexp_pt a ⟨le_rfl, hab.le⟩
  refine ⟨?_, hc1_bound⟩
  rw [hsplit]
  calc
    |Real.exp (t * a) - a * ((Real.exp (t * b) - Real.exp (t * a)) / (b - a))|
        ≤ |Real.exp (t * a)| + |a * ((Real.exp (t * b) - Real.exp (t * a)) / (b - a))| :=
          abs_sub _ _
    _ = Real.exp (t * a) + |a| * |(Real.exp (t * b) - Real.exp (t * a)) / (b - a)| := by
          rw [abs_of_pos (Real.exp_pos _), abs_mul]
    _ ≤ Real.exp (|t| * N) + N * (|t| * Real.exp (|t| * N)) :=
          add_le_add hexp_a
            (mul_le_mul ha_le hc1_bound (abs_nonneg _) ((abs_nonneg a).trans ha_le))
    _ = (1 + N * |t|) * Real.exp (|t| * N) := by ring

/-- **Conditional Hoeffding's lemma for `m`-measurable (predictable) intervals**: if `hm : m ≤ mΩ`,
`[IsProbabilityMeasure P]`, `a, b` are `m`-strongly measurable, `D` is integrable with
`P[D | m] =ᵐ[P] 0`, `D ω ∈ Set.Icc (a ω) (b ω)` a.s., `b ω - a ω ≤ C ω` a.s., and
`exp (t * D)` is integrable, then `P[exp (t * D) | m] ≤ᵐ[P] fun ω ↦ exp (C ω ^ 2 * t ^ 2 / 8)`. -/
theorem condExp_exp_mul_le_of_mem_Icc_measurable [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {a b C D : Ω → ℝ}
    (ha : StronglyMeasurable[m] a) (hb : StronglyMeasurable[m] b)
    (hD_int : Integrable D P)
    (hbound : ∀ᵐ ω ∂P, D ω ∈ Set.Icc (a ω) (b ω))
    (hwidth : ∀ᵐ ω ∂P, b ω - a ω ≤ C ω) (hmean : P[D | m] =ᵐ[P] 0)
    (t : ℝ) (hint_exp : Integrable (fun ω ↦ Real.exp (t * D ω)) P) :
    P[fun ω ↦ Real.exp (t * D ω) | m] ≤ᵐ[P]
      fun ω ↦ Real.exp (C ω ^ 2 * t ^ 2 / 8) := by
  obtain ⟨ha0, hb0, _⟩ := ae_abs_le_of_mem_Icc_condExp_eq_zero hm ha hb hD_int hbound hwidth hmean
  let E : ℕ → Set Ω := fun N ↦ {ω | |a ω| ≤ (N : ℝ) ∧ |b ω| ≤ (N : ℝ)}
  have hE_m : ∀ N : ℕ, MeasurableSet[m] (E N) := fun N ↦ by
    have ha_abs : Measurable[m] fun ω ↦ |a ω| := ha.norm.measurable
    have hb_abs : Measurable[m] fun ω ↦ |b ω| := hb.norm.measurable
    exact (measurableSet_le ha_abs measurable_const).inter
      (measurableSet_le hb_abs measurable_const)
  have hE_union : (⋃ N : ℕ, E N) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, E, Set.mem_ofPred_eq]
    obtain ⟨N, hN⟩ := exists_nat_ge (max |a ω| |b ω|)
    exact ⟨N, (le_max_left _ _).trans hN, (le_max_right _ _).trans hN⟩
  have hstep : ∀ N : ℕ, ∀ᵐ ω ∂P, ω ∈ E N →
      P[fun ω' ↦ Real.exp (t * D ω') | m] ω ≤ Real.exp (C ω ^ 2 * t ^ 2 / 8) := by
    intro N
    let c₀ : Ω → ℝ := fun ω ↦
      if ω ∈ E N ∧ a ω < b ω then
        (b ω * Real.exp (t * a ω) - a ω * Real.exp (t * b ω)) / (b ω - a ω)
      else 1
    let c₁ : Ω → ℝ := fun ω ↦
      if ω ∈ E N ∧ a ω < b ω then
        (Real.exp (t * b ω) - Real.exp (t * a ω)) / (b ω - a ω)
      else 0
    have hE_lt_m : MeasurableSet[m] (E N ∩ {ω | a ω < b ω}) :=
      (hE_m N).inter (measurableSet_lt ha.measurable hb.measurable)
    have hc0_meas : StronglyMeasurable[m] c₀ := by
      have hnum : StronglyMeasurable[m] fun ω ↦
          (b ω * Real.exp (t * a ω) - a ω * Real.exp (t * b ω)) / (b ω - a ω) :=
        ((hb.mul (Real.continuous_exp.comp_stronglyMeasurable (ha.const_mul t))).sub
          (ha.mul (Real.continuous_exp.comp_stronglyMeasurable (hb.const_mul t)))).div
          (hb.sub ha)
      exact hnum.piecewise hE_lt_m stronglyMeasurable_const
    have hc1_meas : StronglyMeasurable[m] c₁ := by
      have hnum : StronglyMeasurable[m] fun ω ↦
          (Real.exp (t * b ω) - Real.exp (t * a ω)) / (b ω - a ω) :=
        ((Real.continuous_exp.comp_stronglyMeasurable (hb.const_mul t)).sub
          (Real.continuous_exp.comp_stronglyMeasurable (ha.const_mul t))).div (hb.sub ha)
      exact hnum.piecewise hE_lt_m stronglyMeasurable_const
    have hc0_bdd : ∀ ω, |c₀ ω| ≤ max 1 ((1 + (N : ℝ) * |t|) * Real.exp (|t| * (N : ℝ))) := by
      intro ω
      dsimp only [c₀]
      split_ifs with hω
      · exact ((chord_coeffs_bound hω.1.1 hω.1.2 hω.2).1).trans (le_max_right _ _)
      · simpa only [abs_one] using le_max_left (1 : ℝ) _
    have hc1_bdd : ∀ ω, |c₁ ω| ≤ |t| * Real.exp (|t| * (N : ℝ)) := by
      intro ω
      dsimp only [c₁]
      split_ifs with hω
      · exact (chord_coeffs_bound hω.1.1 hω.1.2 hω.2).2
      · rw [abs_zero]
        exact mul_nonneg (abs_nonneg t) (Real.exp_pos _).le
    have hc0_int : Integrable c₀ P :=
      Integrable.of_bound (hc0_meas.mono hm).aestronglyMeasurable _
        (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hc0_bdd ω)
    have hc1D_int : Integrable (fun ω ↦ c₁ ω * D ω) P :=
      hD_int.bdd_mul ((hc1_meas.mono hm).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hc1_bdd ω)
    let rhs : Ω → ℝ := fun ω ↦ c₀ ω + c₁ ω * D ω
    have hrhs_int : Integrable rhs P := hc0_int.add hc1D_int
    let ind : Ω → ℝ := (E N).indicator fun _ ↦ (1 : ℝ)
    have hind_m : StronglyMeasurable[m] ind := stronglyMeasurable_const.indicator (hE_m N)
    have hind_exp_int : Integrable (fun ω ↦ ind ω * Real.exp (t * D ω)) P :=
      hint_exp.indicator (hm (E N) (hE_m N)) |>.congr (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ E N <;> simp [ind, hω])
    have hind_rhs_int : Integrable (fun ω ↦ ind ω * rhs ω) P :=
      hrhs_int.indicator (hm (E N) (hE_m N)) |>.congr (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ E N <;> simp [ind, hω])
    have hpt : (fun ω ↦ ind ω * Real.exp (t * D ω)) ≤ᵐ[P] fun ω ↦ ind ω * rhs ω := by
      filter_upwards [ha0, hb0, hbound] with ω haω hbω hDω
      have haω' : a ω ≤ 0 := haω
      have hbω' : 0 ≤ b ω := hbω
      by_cases hωE : ω ∈ E N
      · simp only [ind, Set.indicator_of_mem hωE, one_mul, rhs]
        have hab_le : a ω ≤ b ω := haω'.trans hbω'
        rcases hab_le.eq_or_lt with hab_eq | hab_lt
        · have hD_eq : D ω = 0 := by linarith [hDω.1, hDω.2]
          have hnot : ¬ (ω ∈ E N ∧ a ω < b ω) := fun h ↦ hab_eq.not_lt h.2
          have hc0_eq : c₀ ω = 1 := by simp [c₀, hnot]
          have hc1_eq : c₁ ω = 0 := by simp [c₁, hnot]
          rw [hD_eq, mul_zero, Real.exp_zero, hc0_eq, hc1_eq, mul_zero, add_zero]
        · have hcond : ω ∈ E N ∧ a ω < b ω := ⟨hωE, hab_lt⟩
          have hc0_eq : c₀ ω =
              (b ω * Real.exp (t * a ω) - a ω * Real.exp (t * b ω)) / (b ω - a ω) := by
            simp [c₀, hcond]
          have hc1_eq : c₁ ω =
              (Real.exp (t * b ω) - Real.exp (t * a ω)) / (b ω - a ω) := by
            simp [c₁, hcond]
          rw [hc0_eq, hc1_eq]
          exact Real.exp_mul_le_add_mul hab_lt hDω t
      · simp only [ind, Set.indicator_of_notMem hωE, zero_mul, le_rfl]
    have hmono := condExp_mono (m := m) hind_exp_int hind_rhs_int hpt
    have hpull_exp : P[fun ω ↦ ind ω * Real.exp (t * D ω) | m] =ᵐ[P]
        fun ω ↦ ind ω * P[fun ω' ↦ Real.exp (t * D ω') | m] ω :=
      condExp_mul_of_stronglyMeasurable_left hind_m hind_exp_int hint_exp
    have hpull_rhs : P[fun ω ↦ ind ω * rhs ω | m] =ᵐ[P]
        fun ω ↦ ind ω * P[rhs | m] ω :=
      condExp_mul_of_stronglyMeasurable_left hind_m hind_rhs_int hrhs_int
    have hrhs_ce : P[rhs | m] =ᵐ[P] fun ω ↦ c₀ ω + c₁ ω * P[D | m] ω := by
      have hadd := condExp_add hc0_int hc1D_int m
      have hc0_self : P[c₀ | m] = c₀ := condExp_of_stronglyMeasurable hm hc0_meas hc0_int
      have hc1_pull : P[fun ω ↦ c₁ ω * D ω | m] =ᵐ[P] fun ω ↦ c₁ ω * P[D | m] ω :=
        condExp_mul_of_stronglyMeasurable_left hc1_meas hc1D_int hD_int
      filter_upwards [hadd, hc1_pull] with ω ha_eq hp_eq
      change P[c₀ + fun ω ↦ c₁ ω * D ω | m] ω = c₀ ω + c₁ ω * P[D | m] ω
      rw [ha_eq, Pi.add_apply, hc0_self, hp_eq]
    filter_upwards [hmono, hpull_exp, hpull_rhs, hrhs_ce, hmean, ha0, hb0, hwidth]
      with ω h1 h2 h3 h4 hmω haω hbω hwω hωE
    have hce_le : P[fun ω' ↦ Real.exp (t * D ω') | m] ω ≤ c₀ ω + c₁ ω * P[D | m] ω := by
      have h123 : ind ω * P[fun ω' ↦ Real.exp (t * D ω') | m] ω ≤ ind ω * P[rhs | m] ω := by
        rw [← h2, ← h3]; exact h1
      simp only [ind, Set.indicator_of_mem hωE, one_mul] at h123
      exact h123.trans_eq h4
    have hmω' : P[D | m] ω = 0 := hmω
    rw [hmω', mul_zero, add_zero] at hce_le
    have haω' : a ω ≤ 0 := haω
    have hbω' : 0 ≤ b ω := hbω
    have hab_le : a ω ≤ b ω := haω'.trans hbω'
    rcases hab_le.eq_or_lt with hab_eq | hab_lt
    · have hnot : ¬ (ω ∈ E N ∧ a ω < b ω) := fun h ↦ hab_eq.not_lt h.2
      have hc0_eq : c₀ ω = 1 := by simp [c₀, hnot]
      rw [hc0_eq] at hce_le
      refine hce_le.trans ?_
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    · have hcond : ω ∈ E N ∧ a ω < b ω := ⟨hωE, hab_lt⟩
      have hc0_eq : c₀ ω =
          (b ω * Real.exp (t * a ω) - a ω * Real.exp (t * b ω)) / (b ω - a ω) := by
        simp [c₀, hcond]
      rw [hc0_eq] at hce_le
      have hchord := TauCeti.Probability.chord_le_exp haω' hbω' hab_lt t
      have hba_pos : 0 < b ω - a ω := sub_pos.mpr hab_lt
      have hsq_le : ((‖b ω - a ω‖₊ / 2 : ℝ≥0) : ℝ) ^ 2 * t ^ 2 / 2 ≤ C ω ^ 2 * t ^ 2 / 8 := by
        have hba_sq : (b ω - a ω) ^ 2 ≤ C ω ^ 2 :=
          pow_le_pow_left₀ hba_pos.le hwω 2
        calc
          ((‖b ω - a ω‖₊ / 2 : ℝ≥0) : ℝ) ^ 2 * t ^ 2 / 2
              = (b ω - a ω) ^ 2 * t ^ 2 / 8 := by
                  push_cast
                  rw [Real.norm_eq_abs, abs_of_pos hba_pos]
                  ring
          _ ≤ C ω ^ 2 * t ^ 2 / 8 := by gcongr
      exact hce_le.trans (hchord.trans (Real.exp_le_exp.mpr hsq_le))
  rw [← ae_all_iff] at hstep
  filter_upwards [hstep] with ω hω
  have hmem : ω ∈ ⋃ N : ℕ, E N := hE_union ▸ Set.mem_univ ω
  obtain ⟨N, hEN⟩ := Set.mem_iUnion.mp hmem
  exact hω N hEN

end ConditionalHoeffdingPredictable

end ProbabilityTheory

namespace MeasureTheory

/-! ### 2. Maximal Azuma–Hoeffding with predictable intervals and `ℱ 0`-measurable variance bound -/

section MaximalAzumaPredictable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private def clippedBound {Ω : Type*} (N : ℕ) (V : ℝ) (c : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  if j < N then min |c j ω| (Real.sqrt (max V 0)) else 0

private lemma clippedBound_le_sqrt {N : ℕ} {V : ℝ} {c : ℕ → Ω → ℝ} {j : ℕ} {ω : Ω} :
    clippedBound N V c j ω ≤ Real.sqrt (max V 0) := by
  dsimp only [clippedBound]; split_ifs
  · exact min_le_right _ _
  · exact Real.sqrt_nonneg _

private lemma clippedBound_stronglyMeasurable {ℱ : Filtration ℕ mΩ} {N : ℕ} {V : ℝ}
    {c : ℕ → Ω → ℝ} (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k)) (j : ℕ) :
    StronglyMeasurable[ℱ 0] (clippedBound N V c j) := by
  by_cases hj : j < N
  · rw [show clippedBound N V c j = fun ω ↦ min |c j ω| (Real.sqrt (max V 0)) from
      funext fun ω ↦ by simp [clippedBound, hj]]
    let _ : MeasurableSpace Ω := ℱ 0
    exact (hc j hj).norm.inf stronglyMeasurable_const
  · rw [show clippedBound N V c j = fun _ ↦ (0 : ℝ) from
      funext fun ω ↦ by simp [clippedBound, hj]]
    exact stronglyMeasurable_const

private noncomputable def expAzumaProcess {Ω : Type*} (Z : ℕ → Ω → ℝ) (c' : ℕ → Ω → ℝ)
    (N : ℕ) (t : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  Real.exp (t * (Z (min k N) ω - Z 0 ω) -
    (t ^ 2 / 2) * ∑ j ∈ Finset.range (min k N), c' j ω ^ 2)

private lemma expAzumaProcess_pos (Z : ℕ → Ω → ℝ) (c' : ℕ → Ω → ℝ)
    (N : ℕ) (t : ℝ) (k : ℕ) (ω : Ω) :
    0 < expAzumaProcess Z c' N t k ω :=
  Real.exp_pos _

private lemma expAzumaProcess_zero (Z : ℕ → Ω → ℝ) (c' : ℕ → Ω → ℝ)
    (N : ℕ) (t : ℝ) (ω : Ω) :
    expAzumaProcess Z c' N t 0 ω = 1 := by
  simp [expAzumaProcess]

private lemma stronglyAdapted_expAzumaProcess {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    {c' : ℕ → Ω → ℝ} (hZ : StronglyAdapted ℱ Z)
    (hc' : ∀ j, StronglyMeasurable[ℱ 0] (c' j)) (N : ℕ) (t : ℝ) :
    StronglyAdapted ℱ (expAzumaProcess Z c' N t) := fun k ↦ by
  have hmZ : StronglyMeasurable[ℱ k] (fun ω ↦ Z (min k N) ω - Z 0 ω) :=
    ((hZ (min k N)).mono (ℱ.mono (min_le_left k N))).sub ((hZ 0).mono (ℱ.mono (Nat.zero_le k)))
  have hmS : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ j ∈ Finset.range (min k N), c' j ω ^ 2) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    exact ((hc' j).pow 2).mono (ℱ.mono (Nat.zero_le k))
  exact Real.continuous_exp.comp_stronglyMeasurable
    ((hmZ.const_mul t).sub (hmS.const_mul (t ^ 2 / 2)))

private lemma martingale_condExp_sub_eq_zero [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) (k : ℕ) :
    P[fun ω ↦ Z (k + 1) ω - Z k ω | ℱ k] =ᵐ[P] 0 := by
  have hsub := condExp_sub (hZ.integrable (k + 1)) (hZ.integrable k) (ℱ k)
  have hZk : P[Z k | ℱ k] = Z k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hZ.stronglyMeasurable k) (hZ.integrable k)
  filter_upwards [hsub, hZ.condExp_ae_eq (Nat.le_succ k)] with ω hs hmg
  change P[Z (k + 1) - Z k | ℱ k] ω = 0
  rw [hs, Pi.sub_apply, hmg, hZk, sub_self]

private lemma supermartingale_expAzumaProcess [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P)
    (N : ℕ) {a b c : ℕ → Ω → ℝ} {V : ℝ}
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k ω)
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V)
    (t : ℝ) :
    Supermartingale (expAzumaProcess Z (clippedBound N V c) N t) ℱ P := by
  let c' : ℕ → Ω → ℝ := clippedBound N V c
  have hc'_sm : ∀ j, StronglyMeasurable[ℱ 0] (c' j) :=
    fun j ↦ clippedBound_stronglyMeasurable hc j
  have hadp : StronglyAdapted ℱ (expAzumaProcess Z c' N t) :=
    stronglyAdapted_expAzumaProcess hZ.stronglyAdapted hc'_sm N t
  have hc_bdd : ∀ j < N, ∀ᵐ ω ∂P, |c j ω| ≤ Real.sqrt (max V 0) := fun j hj ↦ by
    filter_upwards [hV] with ω hVω
    have hj_sq : c j ω ^ 2 ≤ ∑ k ∈ Finset.range N, c k ω ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k ω)) (Finset.mem_range.mpr hj)
    have hsq_le : c j ω ^ 2 ≤ max V 0 := (hj_sq.trans hVω).trans (le_max_left V 0)
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq_le
  have hc'_ae : ∀ j < N, ∀ᵐ ω ∂P, c' j ω = |c j ω| := fun j hj ↦
    (hc_bdd j hj).mono fun ω hω ↦ by simp [c', clippedBound, hj, min_eq_left hω]
  have hD_bdd : ∀ k < N, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ 2 * c' k ω := fun k hk ↦ by
    have hwidth' : ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c' k ω := by
      filter_upwards [hwidth k hk, hc'_ae k hk] with ω hw hceq
      rw [hceq]
      exact hw.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    exact (ProbabilityTheory.ae_abs_le_of_mem_Icc_condExp_eq_zero (ℱ.le k) (ha k hk) (hb k hk)
      ((hZ.integrable (k + 1)).sub (hZ.integrable k)) (hbound k hk) hwidth'
      (martingale_condExp_sub_eq_zero hZ k)).2.2
  have hincr_bdd : ∀ k < N, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ 2 * Real.sqrt (max V 0) :=
    fun k hk ↦ (hD_bdd k hk).mono fun ω hω ↦
      hω.trans (mul_le_mul_of_nonneg_left clippedBound_le_sqrt (by norm_num))
  have hZ_diff_bdd : ∀ m, ∀ᵐ ω ∂P, |Z (min m N) ω - Z 0 ω| ≤ m * (2 * Real.sqrt (max V 0)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_min, sub_self, abs_zero, Nat.cast_zero, zero_mul]
      exact ae_of_all _ fun _ ↦ le_rfl
    | succ k ih =>
      by_cases hkN : k < N
      · rw [Nat.min_eq_left (Nat.succ_le_of_lt hkN)]
        rw [Nat.min_eq_left hkN.le] at ih
        filter_upwards [ih, hincr_bdd k hkN] with ω h1 h2
        have htri : |Z (k + 1) ω - Z 0 ω| ≤ |Z (k + 1) ω - Z k ω| + |Z k ω - Z 0 ω| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (Z (k + 1) ω - Z k ω) (Z k ω - Z 0 ω)
        push_cast; linarith
      · have hle : N ≤ k := not_lt.mp hkN
        rw [Nat.min_eq_right (hle.trans (Nat.le_succ k))]
        rw [Nat.min_eq_right hle] at ih
        filter_upwards [ih] with ω h1
        have hsqrt_nn : 0 ≤ 2 * Real.sqrt (max V 0) := by positivity
        push_cast; linarith
  have hint : ∀ k, Integrable (expAzumaProcess Z c' N t k) P := fun k ↦ by
    refine Integrable.of_bound ((hadp k).mono (ℱ.le k)).aestronglyMeasurable
      (Real.exp (|t| * (k * (2 * Real.sqrt (max V 0))))) ?_
    filter_upwards [hZ_diff_bdd k] with ω hω
    dsimp only [expAzumaProcess]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hsum_nn : 0 ≤ (t ^ 2 / 2) * ∑ j ∈ Finset.range (min k N), c' j ω ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmul_le : t * (Z (min k N) ω - Z 0 ω) ≤ |t| * (k * (2 * Real.sqrt (max V 0))) := by
      calc
        t * (Z (min k N) ω - Z 0 ω) ≤ |t * (Z (min k N) ω - Z 0 ω)| := le_abs_self _
        _ = |t| * |Z (min k N) ω - Z 0 ω| := abs_mul _ _
        _ ≤ |t| * (k * (2 * Real.sqrt (max V 0))) := mul_le_mul_of_nonneg_left hω (abs_nonneg t)
    linarith
  refine supermartingale_nat hadp hint fun k ↦ ?_
  by_cases hkN : k < N
  · have hmin1 : min (k + 1) N = k + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hkN)
    have hmin0 : min k N = k := Nat.min_eq_left hkN.le
    let W : Ω → ℝ := fun ω ↦ expAzumaProcess Z c' N t k ω *
      Real.exp (-(t ^ 2 / 2) * c' k ω ^ 2)
    let D : Ω → ℝ := fun ω ↦ Z (k + 1) ω - Z k ω
    let G : Ω → ℝ := fun ω ↦ Real.exp (t * D ω)
    have hfact : expAzumaProcess Z c' N t (k + 1) = W * G := by
      ext ω
      simp only [expAzumaProcess, hmin1, hmin0, W, G, D, Pi.mul_apply, Finset.sum_range_succ]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hW_meas : StronglyMeasurable[ℱ k] W :=
      (hadp k).mul (Real.continuous_exp.comp_stronglyMeasurable
        ((((hc'_sm k).mono (ℱ.mono (Nat.zero_le k))).pow 2).const_mul _))
    have hG_meas : StronglyMeasurable G :=
      Real.continuous_exp.comp_stronglyMeasurable
        ((((hZ.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
          ((hZ.stronglyMeasurable k).mono (ℱ.le k))).const_mul t)
    have hG_int : Integrable G P := by
      refine Integrable.of_bound hG_meas.aestronglyMeasurable
        (Real.exp (|t| * (2 * Real.sqrt (max V 0)))) ?_
      filter_upwards [hincr_bdd k hkN] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      calc
        t * D ω ≤ |t * D ω| := le_abs_self _
        _ = |t| * |D ω| := abs_mul _ _
        _ ≤ |t| * (2 * Real.sqrt (max V 0)) := mul_le_mul_of_nonneg_left hω (abs_nonneg t)
    have hpull : P[expAzumaProcess Z c' N t (k + 1) | ℱ k] =ᵐ[P] W * P[G | ℱ k] := by
      rw [hfact]
      exact condExp_mul_of_stronglyMeasurable_left hW_meas (hfact ▸ hint (k + 1)) hG_int
    have hwidth' : ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c' k ω := by
      filter_upwards [hwidth k hkN, hc'_ae k hkN] with ω hw hceq
      rw [hceq]
      exact hw.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    have hce := ProbabilityTheory.condExp_exp_mul_le_of_mem_Icc_measurable
      (ℱ.le k) (ha k hkN) (hb k hkN) ((hZ.integrable (k + 1)).sub (hZ.integrable k))
      (hbound k hkN) hwidth' (martingale_condExp_sub_eq_zero hZ k) t hG_int
    filter_upwards [hpull, hce] with ω hp hce_ω
    rw [hp, Pi.mul_apply]
    have hW_nn : 0 ≤ W ω := mul_nonneg (expAzumaProcess_pos Z c' N t k ω).le (Real.exp_pos _).le
    have hsq_eq : (2 * c' k ω) ^ 2 * t ^ 2 / 8 = (t ^ 2 / 2) * c' k ω ^ 2 := by ring
    calc
      W ω * P[G | ℱ k] ω
          ≤ W ω * Real.exp ((2 * c' k ω) ^ 2 * t ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left hce_ω hW_nn
      _ = expAzumaProcess Z c' N t k ω *
            (Real.exp (-(t ^ 2 / 2) * c' k ω ^ 2) * Real.exp ((t ^ 2 / 2) * c' k ω ^ 2)) := by
            simp only [W, hsq_eq, mul_assoc]
      _ = expAzumaProcess Z c' N t k ω := by
            rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  · have hle : N ≤ k := not_lt.mp hkN
    have heq : expAzumaProcess Z c' N t (k + 1) = expAzumaProcess Z c' N t k := by
      ext ω
      simp only [expAzumaProcess, Nat.min_eq_right (hle.trans (Nat.le_succ k)),
        Nat.min_eq_right hle]
    rw [heq, condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hint k)]

private lemma ae_eq_zero_sub_of_predictable_Icc_of_nonpos [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P)
    (N : ℕ) {a b c : ℕ → Ω → ℝ} {V : ℝ} (hV0 : V ≤ 0)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k ω)
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V) :
    ∀ k ≤ N, ∀ᵐ ω ∂P, Z k ω - Z 0 ω = 0 := by
  have hincr_zero : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω = 0 := fun k hk ↦ by
    have hck_zero : ∀ᵐ ω ∂P, c k ω = 0 := by
      filter_upwards [hV] with ω hVω
      have hsq : c k ω ^ 2 ≤ ∑ j ∈ Finset.range N, c j ω ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j ω)) (Finset.mem_range.mpr hk)
      exact sq_eq_zero_iff.mp (le_antisymm ((hsq.trans hVω).trans hV0) (sq_nonneg _))
    have habs := (ProbabilityTheory.ae_abs_le_of_mem_Icc_condExp_eq_zero (ℱ.le k) (ha k hk)
      (hb k hk) ((hZ.integrable (k + 1)).sub (hZ.integrable k)) (hbound k hk) (hwidth k hk)
      (martingale_condExp_sub_eq_zero hZ k)).2.2
    filter_upwards [habs, hck_zero] with ω h1 h2
    exact abs_eq_zero.mp (le_antisymm (by simpa [h2] using h1) (abs_nonneg _))
  intro k hk
  induction k with
  | zero => exact ae_of_all _ fun ω ↦ sub_self (Z 0 ω)
  | succ j ih =>
    have hjN : j < N := hk
    filter_upwards [ih hjN.le, hincr_zero j hjN] with ω h1 h2
    linarith

private lemma measureReal_exists_sub_eq_zero {P : Measure Ω} {Z : ℕ → Ω → ℝ} {N : ℕ}
    (hzero : ∀ k ≤ N, ∀ᵐ ω ∂P, Z k ω - Z 0 ω = 0) (p : ℝ → Prop) (hp : ¬ p 0) :
    P.real {ω | ∃ k ≤ N, p (Z k ω - Z 0 ω)} = 0 := by
  have hfin : (↑(Finset.range (N + 1)) : Set ℕ).Countable := Finset.countable_toSet _
  have hall : ∀ᵐ ω ∂P, ∀ k ≤ N, Z k ω - Z 0 ω = 0 := by
    have hb := (ae_ball_iff hfin).mpr fun k hk ↦
      hzero k (Nat.lt_succ_iff.mp (Finset.mem_coe.mp hk |> Finset.mem_range.mp))
    filter_upwards [hb] with ω hω k hk
    exact hω k (by simp [hk])
  have hnull : P {ω | ∃ k ≤ N, p (Z k ω - Z 0 ω)} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hall)
    simp only [Set.mem_ofPred_eq, not_forall]
    rcases hω with ⟨k, hk, hpk⟩
    exact ⟨k, hk, fun h0 ↦ hp (h0 ▸ hpk)⟩
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

private lemma exists_le_sub_ge_le_of_predictable_Icc_of_pos [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P)
    (N : ℕ) {a b c : ℕ → Ω → ℝ} {V : ℝ} (hV_pos : 0 < V)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k ω)
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∃ k ≤ N, ε ≤ Z k ω - Z 0 ω} ≤ Real.exp (-ε ^ 2 / (2 * V)) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact measureReal_le_one
  let t : ℝ := ε / V
  have ht : 0 ≤ t := div_nonneg hε_pos.le hV_pos.le
  let c' : ℕ → Ω → ℝ := clippedBound N V c
  have hsuper := supermartingale_expAzumaProcess hZ N ha hb hc hbound hwidth hV t
  have hU_nn : ∀ k, 0 ≤ᵐ[P] expAzumaProcess Z c' N t k :=
    fun k ↦ ae_of_all _ fun ω ↦ (expAzumaProcess_pos Z c' N t k ω).le
  let l : ℝ := Real.exp (t * ε - (t ^ 2 / 2) * V)
  have hl_pos : 0 < l := Real.exp_pos _
  have hville := hsuper.measureReal_partialSups_ge_le hU_nn N hl_pos
  have hint0 : ∫ ω, expAzumaProcess Z c' N t 0 ω ∂P = 1 := by
    have h0 : expAzumaProcess Z c' N t 0 = fun _ ↦ (1 : ℝ) := by
      ext ω; exact expAzumaProcess_zero Z c' N t ω
    rw [h0, integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [hint0] at hville
  have hc_bdd : ∀ j < N, ∀ᵐ ω ∂P, |c j ω| ≤ Real.sqrt (max V 0) := fun j hj ↦ by
    filter_upwards [hV] with ω hVω
    have hj_sq : c j ω ^ 2 ≤ ∑ k ∈ Finset.range N, c k ω ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k ω)) (Finset.mem_range.mpr hj)
    have hsq_le : c j ω ^ 2 ≤ max V 0 := (hj_sq.trans hVω).trans (le_max_left V 0)
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq_le
  have hc'_ae : ∀ j < N, ∀ᵐ ω ∂P, c' j ω ^ 2 = c j ω ^ 2 := fun j hj ↦ by
    filter_upwards [hc_bdd j hj] with ω hω
    simp [c', clippedBound, hj, min_eq_left hω]
  have hall_sq : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range N, c' j ω ^ 2 = c j ω ^ 2 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦ hc'_ae j (Finset.mem_range.mp hj)
  have hbad_null : P {ω | ¬ (∑ j ∈ Finset.range N, c' j ω ^ 2 ≤ V)} = 0 := by
    rw [← ae_iff]
    filter_upwards [hV, hall_sq] with ω hVω hsq
    calc
      ∑ j ∈ Finset.range N, c' j ω ^ 2 = ∑ j ∈ Finset.range N, c j ω ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ hsq j hj
      _ ≤ V := hVω
  have hsub : {ω | ∃ k ≤ N, ε ≤ Z k ω - Z 0 ω} ⊆
      {ω | l ≤ partialSups (expAzumaProcess Z c' N t) N ω} ∪
        {ω | ¬ (∑ j ∈ Finset.range N, c' j ω ^ 2 ≤ V)} := by
    rintro ω ⟨k, hkN, hZk⟩
    by_cases hsum : ∑ j ∈ Finset.range N, c' j ω ^ 2 ≤ V
    · left
      rw [Set.mem_ofPred_eq]
      have hUk : l ≤ expAzumaProcess Z c' N t k ω := by
        dsimp only [l, expAzumaProcess]
        refine Real.exp_le_exp.mpr ?_
        rw [min_eq_left hkN]
        have h1 : t * ε ≤ t * (Z k ω - Z 0 ω) := mul_le_mul_of_nonneg_left hZk ht
        have hsum_k : ∑ j ∈ Finset.range k, c' j ω ^ 2 ≤ V :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
            fun j _ _ ↦ sq_nonneg (c' j ω)).trans hsum
        have h2 : (t ^ 2 / 2) * ∑ j ∈ Finset.range k, c' j ω ^ 2 ≤ (t ^ 2 / 2) * V :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
        linarith
      exact hUk.trans (by
        simpa only [Pi.partialSups_apply] using
          le_partialSups_of_le (fun j ↦ expAzumaProcess Z c' N t j ω) hkN)
    · exact Or.inr hsum
  have hmeas_union :
      P.real {ω | ∃ k ≤ N, ε ≤ Z k ω - Z 0 ω} ≤
        P.real {ω | l ≤ partialSups (expAzumaProcess Z c' N t) N ω} +
          P.real {ω | ¬ (∑ j ∈ Finset.range N, c' j ω ^ 2 ≤ V)} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hnull_real : P.real {ω | ¬ (∑ j ∈ Finset.range N, c' j ω ^ 2 ≤ V)} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact hbad_null
  rw [hnull_real, add_zero] at hmeas_union
  refine hmeas_union.trans (hville.trans_eq ?_)
  dsimp only [l]
  rw [one_div, ← Real.exp_neg]
  congr 1
  dsimp only [t]
  field_simp [hV_pos.ne']
  ring

/-- **Maximal Azuma–Hoeffding inequality (one-sided, non-strict threshold) with predictable
intervals and `ℱ 0`-measurable variance bound**: if `Z` is a martingale, increments
`Z (k + 1) - Z k` lie a.s. in predictable `[a k, b k]` with `b k - a k ≤ 2 * c k` a.s. for
`ℱ 0`-measurable `c k`, and `∑ k < N, c k ^ 2 ≤ V` a.s., then for every `0 < ε`,
`P.real {ω | ∃ k ≤ N, ε ≤ Z k ω - Z 0 ω} ≤ Real.exp (-ε ^ 2 / (2 * V))`. -/
theorem Martingale.measureReal_exists_le_sub_ge_le_of_predictable_Icc_of_measurable
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ) {a b c : ℕ → Ω → ℝ} {V : ℝ}
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k ω)
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k ≤ N, ε ≤ Z k ω - Z 0 ω} ≤ Real.exp (-ε ^ 2 / (2 * V)) := by
  rcases le_or_gt V 0 with hV0 | hV_pos
  · have hzero := ae_eq_zero_sub_of_predictable_Icc_of_nonpos hZ N hV0 ha hb hbound hwidth hV
    rw [measureReal_exists_sub_eq_zero hzero (fun x ↦ ε ≤ x) (by linarith)]
    exact (Real.exp_pos _).le
  · exact exists_le_sub_ge_le_of_predictable_Icc_of_pos hZ N hV_pos ha hb hc hbound hwidth hV hε.le

/-- **Maximal Azuma–Hoeffding inequality (one-sided, strict threshold) with predictable intervals
and `ℱ 0`-measurable variance bound**: for every `0 ≤ ε`,
`P.real {ω | ∃ k ≤ N, ε < Z k ω - Z 0 ω} ≤ Real.exp (-ε ^ 2 / (2 * V))`. -/
theorem Martingale.measureReal_exists_le_sub_gt_le_of_predictable_Icc_of_measurable
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ) {a b c : ℕ → Ω → ℝ} {V : ℝ}
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k ω)
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∃ k ≤ N, ε < Z k ω - Z 0 ω} ≤ Real.exp (-ε ^ 2 / (2 * V)) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact measureReal_le_one
  refine (measureReal_mono ?_).trans
    (hZ.measureReal_exists_le_sub_ge_le_of_predictable_Icc_of_measurable N ha hb hc hbound hwidth hV
      hε_pos)
  rintro ω ⟨k, hk, hlt⟩
  exact ⟨k, hk, hlt.le⟩

/-- **Maximal Azuma–Hoeffding inequality (two-sided, non-strict threshold) with predictable
intervals and `ℱ 0`-measurable variance bound**: for every `0 < ε`,
`P.real {ω | ∃ k ≤ N, ε ≤ |Z k ω - Z 0 ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * V))`. -/
theorem Martingale.measureReal_exists_le_abs_sub_ge_le_of_predictable_Icc_of_measurable
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ) {a b c : ℕ → Ω → ℝ} {V : ℝ}
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k ω)
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k ≤ N, ε ≤ |Z k ω - Z 0 ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * V)) := by
  have hpos := hZ.measureReal_exists_le_sub_ge_le_of_predictable_Icc_of_measurable
    N ha hb hc hbound hwidth hV hε
  have hneg := hZ.neg.measureReal_exists_le_sub_ge_le_of_predictable_Icc_of_measurable N
    (fun k hk ↦ (hb k hk).neg) (fun k hk ↦ (ha k hk).neg) hc
    (fun k hk ↦ (hbound k hk).mono fun ω hω ↦ by
      simp only [Pi.neg_apply, Set.mem_Icc]
      exact ⟨by linarith [hω.2], by linarith [hω.1]⟩)
    (fun k hk ↦ (hwidth k hk).mono fun ω hω ↦ by simp only [Pi.neg_apply]; linarith)
    hV hε
  have hsub : {ω | ∃ k ≤ N, ε ≤ |Z k ω - Z 0 ω|} ⊆
      {ω | ∃ k ≤ N, ε ≤ Z k ω - Z 0 ω} ∪
        {ω | ∃ k ≤ N, ε ≤ (-Z) k ω - (-Z) 0 ω} := by
    rintro ω ⟨k, hk, habs⟩
    rcases le_abs.mp habs with h1 | h2
    · exact Or.inl ⟨k, hk, h1⟩
    · exact Or.inr ⟨k, hk, by simp only [Pi.neg_apply]; linarith⟩
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **Maximal Azuma–Hoeffding inequality (two-sided, strict threshold) with predictable intervals
and `ℱ 0`-measurable variance bound**: for every `0 ≤ ε`,
`P.real {ω | ∃ k ≤ N, ε < |Z k ω - Z 0 ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * V))`. -/
theorem Martingale.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc_of_measurable
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ) {a b c : ℕ → Ω → ℝ} {V : ℝ}
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k ω)
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∃ k ≤ N, ε < |Z k ω - Z 0 ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * V)) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  refine (measureReal_mono ?_).trans
    (hZ.measureReal_exists_le_abs_sub_ge_le_of_predictable_Icc_of_measurable
      N ha hb hc hbound hwidth hV hε_pos)
  rintro ω ⟨k, hk, hlt⟩
  exact ⟨k, hk, hlt.le⟩

/-- **Maximal Azuma–Hoeffding inequality in failure-probability `δ ∈ (0, 1)` form** with
predictable intervals and `ℱ 0`-measurable variance bound:
`P.real {ω | ∃ k ≤ N, Real.sqrt (2 * Real.log (2 / δ)) * Real.sqrt V < |Z k ω - Z 0 ω|} ≤ δ`. -/
theorem Martingale.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc_of_measurable
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ) {a b c : ℕ → Ω → ℝ} {V δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k ω)
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V) :
    P.real {ω | ∃ k ≤ N,
        Real.sqrt (2 * Real.log (2 / δ)) * Real.sqrt V < |Z k ω - Z 0 ω|} ≤ δ := by
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  rcases le_or_gt V 0 with hV0 | hV_pos
  · have hzero := ae_eq_zero_sub_of_predictable_Icc_of_nonpos hZ N hV0 ha hb hbound hwidth hV
    have hnn : ¬ (Real.sqrt (2 * Real.log (2 / δ)) * Real.sqrt V < |0|) := by
      rw [abs_zero, not_lt]; positivity
    rw [measureReal_exists_sub_eq_zero hzero
      (fun x ↦ Real.sqrt (2 * Real.log (2 / δ)) * Real.sqrt V < |x|) hnn]
    exact hδ0.le
  · let ε : ℝ := Real.sqrt (2 * Real.log (2 / δ)) * Real.sqrt V
    have hε : 0 ≤ ε := by positivity
    have hbound_ε :=
      hZ.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc_of_measurable
        N ha hb hc hbound hwidth hV hε
    refine hbound_ε.trans_eq ?_
    have hε_sq : ε ^ 2 = 2 * Real.log (2 / δ) * V := by
      dsimp only [ε]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg two_pos.le hlog_pos.le), Real.sq_sqrt hV_pos.le]
    have hexp_eq : -ε ^ 2 / (2 * V) = -Real.log (2 / δ) := by
      rw [hε_sq]
      field_simp [hV_pos.ne']
    rw [hexp_eq, Real.exp_neg, Real.exp_log (div_pos two_pos hδ0)]
    field_simp [hδ0.ne']

/-- **Maximal Azuma–Hoeffding inequality (two-sided, deterministic width bounds `c : ℕ → ℝ`)**
for martingales with predictable intervals `[a k, b k]` satisfying `b k - a k ≤ 2 * c k` a.s. -/
theorem Martingale.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ) {a b : ℕ → Ω → ℝ} (c : ℕ → ℝ)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∃ k ≤ N, ε < |Z k ω - Z 0 ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range N, c k ^ 2)) :=
  hZ.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc_of_measurable N ha hb
    (fun _ _ ↦ stronglyMeasurable_const) hbound hwidth (ae_of_all _ fun _ ↦ le_rfl) hε

/-- **Maximal Azuma–Hoeffding inequality in failure-probability `δ ∈ (0, 1)` form** with
deterministic width bounds `c : ℕ → ℝ`. -/
theorem Martingale.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ) {a b : ℕ → Ω → ℝ} (c : ℕ → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k) :
    P.real {ω | ∃ k ≤ N,
        Real.sqrt (2 * Real.log (2 / δ)) *
            Real.sqrt (∑ k ∈ Finset.range N, c k ^ 2) < |Z k ω - Z 0 ω|} ≤ δ :=
  hZ.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc_of_measurable N hδ0 hδ1
    ha hb (fun _ _ ↦ stronglyMeasurable_const) hbound hwidth (ae_of_all _ fun _ ↦ le_rfl)

/-- **Terminal Azuma–Hoeffding inequality (two-sided, deterministic width bounds `c : ℕ → ℝ`)**
with predictable intervals `[a k, b k]`. -/
theorem Martingale.measureReal_abs_sub_gt_le_of_predictable_Icc
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ) {a b : ℕ → Ω → ℝ} (c : ℕ → ℝ)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < |Z N ω - Z 0 ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range N, c k ^ 2)) :=
  (measureReal_mono (by rintro ω hω; exact ⟨N, le_rfl, hω⟩)).trans
    (hZ.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc N c ha hb hbound hwidth hε)

/-- **Terminal Azuma–Hoeffding inequality in failure-probability `δ ∈ (0, 1)` form** with
predictable intervals `[a k, b k]` and deterministic width bounds `c : ℕ → ℝ`. -/
theorem Martingale.measureReal_abs_sub_gt_lambda_le_of_predictable_Icc
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ) {a b : ℕ → Ω → ℝ} (c : ℕ → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k) :
    P.real {ω |
        Real.sqrt (2 * Real.log (2 / δ)) *
            Real.sqrt (∑ k ∈ Finset.range N, c k ^ 2) < |Z N ω - Z 0 ω|} ≤ δ :=
  (measureReal_mono (by rintro ω hω; exact ⟨N, le_rfl, hω⟩)).trans
    (hZ.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc
      N c hδ0 hδ1 ha hb hbound hwidth)

end MaximalAzumaPredictable

/-! ### 3. Predictable bad-event / failure-probability generalization -/

section BadEventGeneralization

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private noncomputable def maskedIndicator (N : ℕ) (a b c : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if ∃ j ≤ k, j < N ∧ ¬ (b j ω - a j ω ≤ 2 * c j ω) then 0 else 1

private lemma maskedIndicator_stronglyMeasurable {ℱ : Filtration ℕ mΩ} {N : ℕ}
    {a b c : ℕ → Ω → ℝ}
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (maskedIndicator N a b c k) := by
  classical
  let G : Set Ω :=
    ⋂ j ∈ (Finset.range (min (k + 1) N) : Set ℕ), {ω | b j ω - a j ω ≤ 2 * c j ω}
  have hG_m : MeasurableSet[ℱ k] G := by
    refine MeasurableSet.biInter (Finset.countable_toSet (Finset.range (min (k + 1) N)))
      fun j hj ↦ ?_
    have hj_lt : j < min (k + 1) N := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (lt_of_lt_of_le hj_lt (min_le_left _ _))
    have hjN : j < N := lt_of_lt_of_le hj_lt (min_le_right _ _)
    have hbj : Measurable[ℱ k] (b j) := ((hb j hjN).mono (ℱ.mono hjk)).measurable
    have haj : Measurable[ℱ k] (a j) := ((ha j hjN).mono (ℱ.mono hjk)).measurable
    have hcj : Measurable[ℱ k] (c j) := ((hc j hjN).mono (ℱ.mono (Nat.zero_le k))).measurable
    exact measurableSet_le (hbj.sub haj) (measurable_const.mul hcj)
  have heq : maskedIndicator N a b c k = G.indicator fun _ ↦ (1 : ℝ) := by
    ext ω
    by_cases hω : ω ∈ G
    · have hno : ¬ ∃ j ≤ k, j < N ∧ ¬ (b j ω - a j ω ≤ 2 * c j ω) := by
        rintro ⟨j, hjk, hjN, hnot⟩
        have hj_mem : j ∈ (Finset.range (min (k + 1) N) : Set ℕ) :=
          Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_min (Nat.lt_succ_of_le hjk) hjN))
        exact hnot (Set.mem_iInter₂.mp hω j hj_mem)
      dsimp only [maskedIndicator]
      split_ifs with h
      · exact absurd h hno
      · rw [Set.indicator_of_mem hω]
    · have hex : ∃ j ≤ k, j < N ∧ ¬ (b j ω - a j ω ≤ 2 * c j ω) := by
        by_contra hno
        apply hω
        refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
        have hj_lt : j < min (k + 1) N := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        by_contra hnot
        exact hno ⟨j, Nat.lt_succ_iff.mp (lt_of_lt_of_le hj_lt (min_le_left _ _)),
          lt_of_lt_of_le hj_lt (min_le_right _ _), hnot⟩
      dsimp only [maskedIndicator]
      split_ifs with h
      · rw [Set.indicator_of_notMem hω]
      · exact absurd hex h
  rw [heq]
  exact stronglyMeasurable_const.indicator hG_m

private lemma maskedIndicator_bdd (N : ℕ) (a b c : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    |maskedIndicator N a b c k ω| ≤ 1 := by
  dsimp only [maskedIndicator]
  split_ifs <;> norm_num

private noncomputable def maskedProcess (Z : ℕ → Ω → ℝ) (N : ℕ) (a b c : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  Z 0 ω + martingaleTransform (fun j ω' ↦
    match j with
    | 0 => 0
    | k + 1 => maskedIndicator N a b c k ω') Z k ω

private lemma maskedProcess_zero (Z : ℕ → Ω → ℝ) (N : ℕ) (a b c : ℕ → Ω → ℝ) (ω : Ω) :
    maskedProcess Z N a b c 0 ω = Z 0 ω := by
  simp [maskedProcess]

private lemma maskedProcess_sub_succ (Z : ℕ → Ω → ℝ) (N : ℕ) (a b c : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) :
    maskedProcess Z N a b c (k + 1) ω - maskedProcess Z N a b c k ω =
      maskedIndicator N a b c k ω * (Z (k + 1) ω - Z k ω) := by
  simp [maskedProcess, martingaleTransform_succ, smul_eq_mul]

private lemma martingale_maskedProcess [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) (N : ℕ) {a b c : ℕ → Ω → ℝ}
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k)) :
    Martingale (maskedProcess Z N a b c) ℱ P := by
  let H : ℕ → Ω → ℝ := fun j ω ↦ match j with
    | 0 => 0
    | k + 1 => maskedIndicator N a b c k ω
  have hH_meas : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)) :=
    fun k ↦ maskedIndicator_stronglyMeasurable ha hb hc k
  have hH_bdd : ∀ k, ∀ᵐ ω ∂P, |H (k + 1) ω| ≤ (1 : ℝ) :=
    fun k ↦ ae_of_all _ fun ω ↦ maskedIndicator_bdd N a b c k ω
  have htf := hZ.martingaleTransform_of_bdd (R := fun _ ↦ 1) hH_meas hH_bdd
  have h0 : Martingale (fun _ ω ↦ Z 0 ω) ℱ P :=
    martingale_const_fun ℱ P (hZ.stronglyMeasurable 0) (hZ.integrable 0)
  have heq : maskedProcess Z N a b c = (fun _ ω ↦ Z 0 ω) + martingaleTransform H Z := rfl
  rw [heq]
  exact h0.add htf

private lemma masked_good_bound_and_subset {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} (Z : ℕ → Ω → ℝ) (N : ℕ)
    {a b c : ℕ → Ω → ℝ}
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k))
    (hc_nn : ∀ k < N, ∀ᵐ ω ∂P, 0 ≤ c k ω)
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω)) :
    (∀ k < N, StronglyMeasurable[ℱ k] (fun ω ↦ maskedIndicator N a b c k ω * a k ω)) ∧
    (∀ k < N, StronglyMeasurable[ℱ k] (fun ω ↦ maskedIndicator N a b c k ω * b k ω)) ∧
    (∀ k < N, ∀ᵐ ω ∂P, maskedProcess Z N a b c (k + 1) ω - maskedProcess Z N a b c k ω ∈
      Set.Icc (maskedIndicator N a b c k ω * a k ω) (maskedIndicator N a b c k ω * b k ω)) ∧
    (∀ k < N, ∀ᵐ ω ∂P, maskedIndicator N a b c k ω * b k ω -
      maskedIndicator N a b c k ω * a k ω ≤ 2 * c k ω) ∧
    (∀ ε : ℝ, {ω | ∃ k ≤ N, ε < |Z k ω - Z 0 ω|} ⊆
      {ω | ∃ k ≤ N, ε < |maskedProcess Z N a b c k ω - maskedProcess Z N a b c 0 ω|} ∪
        {ω | ∃ k < N, ¬ (b k ω - a k ω ≤ 2 * c k ω)}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun k hk ↦ (maskedIndicator_stronglyMeasurable ha hb hc k).mul (ha k hk)
  · exact fun k hk ↦ (maskedIndicator_stronglyMeasurable ha hb hc k).mul (hb k hk)
  · intro k hk
    filter_upwards [hbound k hk] with ω hω
    rw [maskedProcess_sub_succ]
    dsimp only [maskedIndicator]
    split_ifs
    · simp
    · simpa using hω
  · intro k hk
    filter_upwards [hc_nn k hk] with ω hck
    dsimp only [maskedIndicator]
    split_ifs with hbad_k
    · simp; linarith
    · have hgood : b k ω - a k ω ≤ 2 * c k ω := by
        by_contra hnot
        exact hbad_k ⟨k, le_rfl, hk, hnot⟩
      simpa using hgood
  · intro ε ω ⟨k, hkN, hgt⟩
    by_cases hbad_ω : ∃ j < N, ¬ (b j ω - a j ω ≤ 2 * c j ω)
    · exact Or.inr hbad_ω
    · left
      refine ⟨k, hkN, ?_⟩
      have hMZ : ∀ m ≤ N, maskedProcess Z N a b c m ω = Z m ω := fun m hmN ↦ by
        induction m with
        | zero => exact maskedProcess_zero Z N a b c ω
        | succ j ih =>
          have hsub_eq := maskedProcess_sub_succ Z N a b c j ω
          have hno : ¬ ∃ r ≤ j, r < N ∧ ¬ (b r ω - a r ω ≤ 2 * c r ω) :=
            fun ⟨r, _, hrN, hnot⟩ ↦ hbad_ω ⟨r, hrN, hnot⟩
          have hind1 : maskedIndicator N a b c j ω = 1 := by
            dsimp only [maskedIndicator]; split_ifs with h
            · exact absurd h hno
            · rfl
          rw [hind1, one_mul, ih (Nat.le_of_succ_le hmN)] at hsub_eq
          linarith
      rw [hMZ k hkN, maskedProcess_zero]
      exact hgt

/-- **Maximal Azuma–Hoeffding inequality with predictable bad-event relaxation**:
if `Z` is a martingale whose increments satisfy `Z (k + 1) - Z k ∈ [a k, b k]` a.s.
(`a k, b k` `ℱ k`-measurable), `c k` are `ℱ 0`-measurable with `0 ≤ c k` a.s. and
`∑ k < N, c k ^ 2 ≤ V` a.s., and the width bound fails with probability
`P.real {ω | ∃ k < N, ¬ (b k ω - a k ω ≤ 2 * c k ω)} ≤ η`, then for every `0 ≤ ε`,
`P.real {ω | ∃ k ≤ N, ε < |Z k ω - Z 0 ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * V)) + η`. -/
theorem Martingale.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc_with_bad
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ) {a b c : ℕ → Ω → ℝ} {V η ε : ℝ}
    (hε : 0 ≤ ε)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k))
    (hc_nn : ∀ k < N, ∀ᵐ ω ∂P, 0 ≤ c k ω)
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V)
    (hbad : P.real {ω | ∃ k < N, ¬ (b k ω - a k ω ≤ 2 * c k ω)} ≤ η) :
    P.real {ω | ∃ k ≤ N, ε < |Z k ω - Z 0 ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * V)) + η := by
  have hM := martingale_maskedProcess hZ N ha hb hc
  obtain ⟨ha', hb', hM_bound, hM_width, hsub⟩ :=
    masked_good_bound_and_subset Z N ha hb hc hc_nn hbound
  have hM_tail :=
    hM.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc_of_measurable
      N ha' hb' hc hM_bound hM_width hV hε
  have hle : P.real {ω | ∃ k ≤ N, ε < |Z k ω - Z 0 ω|} ≤
      P.real {ω | ∃ k ≤ N, ε < |maskedProcess Z N a b c k ω - maskedProcess Z N a b c 0 ω|} +
        P.real {ω | ∃ k < N, ¬ (b k ω - a k ω ≤ 2 * c k ω)} :=
    (measureReal_mono (hsub ε)).trans (measureReal_union_le _ _)
  exact hle.trans (add_le_add hM_tail hbad)

/-- **Maximal Azuma–Hoeffding inequality with predictable bad-event relaxation in
failure-probability `δ ∈ (0, 1)` form**. -/
theorem Martingale.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc_with_bad
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ) {a b c : ℕ → Ω → ℝ} {V δ η : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[ℱ 0] (c k))
    (hc_nn : ∀ k < N, ∀ᵐ ω ∂P, 0 ≤ c k ω)
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V)
    (hbad : P.real {ω | ∃ k < N, ¬ (b k ω - a k ω ≤ 2 * c k ω)} ≤ η) :
    P.real {ω | ∃ k ≤ N,
        Real.sqrt (2 * Real.log (2 / δ)) * Real.sqrt V < |Z k ω - Z 0 ω|} ≤ δ + η := by
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  rcases le_or_gt V 0 with hV0 | hV_pos
  · have heps :
        {ω | ∃ k ≤ N,
          Real.sqrt (2 * Real.log (2 / δ)) * Real.sqrt V < |Z k ω - Z 0 ω|} =
        {ω | ∃ k ≤ N, (0 : ℝ) < |Z k ω - Z 0 ω|} := by
      have hsqrt0 : Real.sqrt V = 0 := Real.sqrt_eq_zero_of_nonpos hV0
      simp [hsqrt0]
    rw [heps]
    have hM := martingale_maskedProcess hZ N ha hb hc
    obtain ⟨ha', hb', hM_bound, hM_width, hsub⟩ :=
      masked_good_bound_and_subset Z N ha hb hc hc_nn hbound
    have hzero := ae_eq_zero_sub_of_predictable_Icc_of_nonpos hM N hV0 ha' hb' hM_bound hM_width hV
    have hM_real0 : P.real {ω | ∃ k ≤ N,
        (0 : ℝ) < |maskedProcess Z N a b c k ω - maskedProcess Z N a b c 0 ω|} = 0 :=
      measureReal_exists_sub_eq_zero hzero (fun x ↦ (0 : ℝ) < |x|) (by simp)
    have hle : P.real {ω | ∃ k ≤ N, (0 : ℝ) < |Z k ω - Z 0 ω|} ≤
        P.real {ω | ∃ k ≤ N,
          (0 : ℝ) < |maskedProcess Z N a b c k ω - maskedProcess Z N a b c 0 ω|} +
          P.real {ω | ∃ k < N, ¬ (b k ω - a k ω ≤ 2 * c k ω)} :=
      (measureReal_mono (hsub 0)).trans (measureReal_union_le _ _)
    rw [hM_real0, zero_add] at hle
    exact hle.trans (hbad.trans (by linarith))
  · let ε : ℝ := Real.sqrt (2 * Real.log (2 / δ)) * Real.sqrt V
    have hε : 0 ≤ ε := by positivity
    have hbound_ε :=
      hZ.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc_with_bad
        N hε ha hb hc hc_nn hbound hV hbad
    refine hbound_ε.trans_eq ?_
    have hε_sq : ε ^ 2 = 2 * Real.log (2 / δ) * V := by
      dsimp only [ε]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg two_pos.le hlog_pos.le), Real.sq_sqrt hV_pos.le]
    have hexp_eq : -ε ^ 2 / (2 * V) = -Real.log (2 / δ) := by
      rw [hε_sq]
      field_simp [hV_pos.ne']
    rw [hexp_eq, Real.exp_neg, Real.exp_log (div_pos two_pos hδ0)]
    field_simp [hδ0.ne']

end BadEventGeneralization

/-! ### 4. Natural-filtration sequence bridges -/

section NaturalFiltration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Natural-filtration specialization of
`MeasureTheory.Martingale.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc_of_measurable`
for a sequence `X : ℕ → Ω → ℝ` generating `ℱ = Filtration.natural X hX`. -/
theorem Martingale.measureReal_exists_le_abs_sub_gt_le_of_natural_predictable_Icc
    [IsProbabilityMeasure P] {X Z : ℕ → Ω → ℝ}
    (hX : ∀ n, StronglyMeasurable (X n))
    (hZ : Martingale Z (Filtration.natural X hX) P)
    (N : ℕ) {a b c : ℕ → Ω → ℝ} {V ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ k < N, StronglyMeasurable[Filtration.natural X hX k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[Filtration.natural X hX k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[Filtration.natural X hX 0] (c k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k ω)
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V) :
    P.real {ω | ∃ k ≤ N, ε < |Z k ω - Z 0 ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * V)) :=
  hZ.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc_of_measurable
    N ha hb hc hbound hwidth hV hε

/-- Natural-filtration specialization of
`MeasureTheory.Martingale.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc_with_bad`
for a sequence `X : ℕ → Ω → ℝ` generating `ℱ = Filtration.natural X hX`. -/
theorem Martingale.measureReal_exists_le_abs_sub_gt_lambda_le_of_natural_predictable_Icc_with_bad
    [IsProbabilityMeasure P] {X Z : ℕ → Ω → ℝ}
    (hX : ∀ n, StronglyMeasurable (X n))
    (hZ : Martingale Z (Filtration.natural X hX) P)
    (N : ℕ) {a b c : ℕ → Ω → ℝ} {V δ η : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha : ∀ k < N, StronglyMeasurable[Filtration.natural X hX k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[Filtration.natural X hX k] (b k))
    (hc : ∀ k < N, StronglyMeasurable[Filtration.natural X hX 0] (c k))
    (hc_nn : ∀ k < N, ∀ᵐ ω ∂P, 0 ≤ c k ω)
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range N, c k ω ^ 2 ≤ V)
    (hbad : P.real {ω | ∃ k < N, ¬ (b k ω - a k ω ≤ 2 * c k ω)} ≤ η) :
    P.real {ω | ∃ k ≤ N,
        Real.sqrt (2 * Real.log (2 / δ)) * Real.sqrt V < |Z k ω - Z 0 ω|} ≤ δ + η :=
  hZ.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc_with_bad
    N hδ0 hδ1 ha hb hc hc_nn hbound hV hbad

end NaturalFiltration

/-! ### 5. Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private def maxAzumaCoinMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure maxAzumaCoinMeasure := by
  dsimp only [maxAzumaCoinMeasure]
  infer_instance

private lemma stronglyMeasurable_bool_top (f : Bool → ℝ) :
    StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f := by
  let : MeasurableSpace Bool := ⊤
  exact Measurable.stronglyMeasurable fun _ _ ↦ trivial

private lemma two_mul_exp_neg_lt_one {x : ℝ} (hx : 1 ≤ x) :
    2 * Real.exp (-x) < 1 := by
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hinv : Real.exp (-x) ≤ (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have h1 : 2 * Real.exp (-x) ≤ 2 * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
  have h2 : 2 * (Real.exp 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    exact he1
  linarith

/-- **Positive `[Nontrivial]` witness on `Bool`**: there exist a probability measure, filtration,
martingale `Z` with `Z 2 true ≠ Z 2 false`, and non-constant predictable interval bounds
`[a k, b k]` satisfying the hypotheses of
`MeasureTheory.Martingale.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc` with strictly
positive maximal exceedance probability. -/
theorem exists_nontrivial_maximal_azuma_predictable_Icc_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z a b : ℕ → Bool → ℝ) (c : ℕ → ℝ),
      IsProbabilityMeasure P ∧
      Martingale Z ℱ P ∧
      Z 2 true ≠ Z 2 false ∧
      a 1 true ≠ a 1 false ∧
      (∀ k < 2, StronglyMeasurable[ℱ k] (a k)) ∧
      (∀ k < 2, StronglyMeasurable[ℱ k] (b k)) ∧
      (∀ k < 2, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω)) ∧
      (∀ k < 2, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k) ∧
      0 < P.real {ω | ∃ k ≤ 2, (1 / 2 : ℝ) < |Z k ω - Z 0 ω|} ∧
      P.real {ω | ∃ k ≤ 2, (1 / 2 : ℝ) < |Z k ω - Z 0 ω|} ≤
        2 * Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * ∑ k ∈ Finset.range 2, c k ^ 2)) := by
  let a : ℕ → Bool → ℝ := fun k ω ↦ if k = 1 then (if ω then -1 else -(1 / 2)) else -1
  let b : ℕ → Bool → ℝ := fun k ω ↦ if k = 1 then (if ω then 1 else 3 / 2) else 1
  let c : ℕ → ℝ := fun _ ↦ 1
  have ha_sm : ∀ k < 2, StronglyMeasurable[fairCoinFiltration k] (a k) := fun k hk ↦ by
    interval_cases k
    · rw [fairCoinFiltration_zero, show a 0 = fun _ ↦ (-1 : ℝ) from funext fun _ ↦ by simp [a]]
      exact stronglyMeasurable_const
    · rw [fairCoinFiltration_succ]
      exact stronglyMeasurable_bool_top _
  have hb_sm : ∀ k < 2, StronglyMeasurable[fairCoinFiltration k] (b k) := fun k hk ↦ by
    interval_cases k
    · rw [fairCoinFiltration_zero, show b 0 = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp [b]]
      exact stronglyMeasurable_const
    · rw [fairCoinFiltration_succ]
      exact stronglyMeasurable_bool_top _
  have hbound : ∀ k < 2, ∀ᵐ ω ∂maxAzumaCoinMeasure,
      fairCoinWalk (k + 1) ω - fairCoinWalk k ω ∈ Set.Icc (a k ω) (b k ω) := by
    intro k hk
    refine ae_of_all _ fun ω ↦ ?_
    interval_cases k <;> cases ω <;>
      norm_num [a, b, fairCoinWalk_zero, fairCoinWalk_succ]
  have hwidth : ∀ k < 2, ∀ᵐ ω ∂maxAzumaCoinMeasure, b k ω - a k ω ≤ 2 * c k := by
    intro k hk
    refine ae_of_all _ fun ω ↦ ?_
    interval_cases k <;> cases ω <;> norm_num [a, b, c]
  have huniv : {ω : Bool | ∃ k ≤ 2, (1 / 2 : ℝ) < |fairCoinWalk k ω - fairCoinWalk 0 ω|} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨1, by omega, ?_⟩
    cases ω <;> norm_num [fairCoinWalk_zero, fairCoinWalk_succ]
  refine ⟨maxAzumaCoinMeasure, fairCoinFiltration, fairCoinWalk, a, b, c, inferInstance,
    martingale_fairCoinWalk, by simp [fairCoinWalk_succ]; norm_num,
    by simp [a], ha_sm, hb_sm, hbound, hwidth, ?_, ?_⟩
  · rw [huniv, probReal_univ]
    exact zero_lt_one
  · exact martingale_fairCoinWalk.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc
      2 c ha_sm hb_sm hbound hwidth (by norm_num)

/-- **Sharpness witness 1 on `Bool` (martingale centering hypothesis required)**:
a non-martingale adapted process whose increments lie in symmetric intervals `[-1, 1]`
(with `c = fun _ ↦ 1`) can violate the maximal Azuma–Hoeffding bound over horizon `N = 3`. -/
theorem exists_nonmartingale_violating_maximal_azuma :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z a b : ℕ → Bool → ℝ) (c : ℕ → ℝ),
      IsProbabilityMeasure P ∧
      StronglyAdapted ℱ Z ∧
      ¬ Martingale Z ℱ P ∧
      Z 1 true ≠ Z 1 false ∧
      (∀ k < 3, StronglyMeasurable[ℱ k] (a k)) ∧
      (∀ k < 3, StronglyMeasurable[ℱ k] (b k)) ∧
      (∀ k < 3, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω)) ∧
      (∀ k < 3, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k) ∧
      2 * Real.exp (-(5 / 2 : ℝ) ^ 2 / (2 * ∑ k ∈ Finset.range 3, c k ^ 2)) <
        P.real {ω | ∃ k ≤ 3, (5 / 2 : ℝ) < |Z k ω - Z 0 ω|} := by
  let Z : ℕ → Bool → ℝ := fun k ω ↦
    if k = 0 then 0
    else if k = 1 then (if ω then 1 else 3 / 4)
    else if k = 2 then (if ω then 2 else 7 / 4)
    else if ω then 3 else 11 / 4
  let a : ℕ → Bool → ℝ := fun _ _ ↦ -1
  let b : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let c : ℕ → ℝ := fun _ ↦ 1
  have hadp : StronglyAdapted fairCoinFiltration Z := fun n ↦ by
    cases n with
    | zero =>
      rw [fairCoinFiltration_zero, show Z 0 = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [Z]]
      exact stronglyMeasurable_const
    | succ k =>
      rw [fairCoinFiltration_succ]
      exact stronglyMeasurable_bool_top _
  have hnot_mg : ¬ Martingale Z fairCoinFiltration maxAzumaCoinMeasure := by
    intro hmg
    have h01 := hmg.setIntegral_eq (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h01
    have hi0 : ∫ ω, Z 0 ω ∂maxAzumaCoinMeasure = 0 := by simp [Z]
    have hi1 : ∫ ω, Z 1 ω ∂maxAzumaCoinMeasure = 7 / 8 := by
      dsimp only [maxAzumaCoinMeasure]
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      simp [Z]; norm_num
    linarith
  have hbound : ∀ k < 3, ∀ᵐ ω ∂maxAzumaCoinMeasure,
      Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω) := fun k hk ↦ by
    refine ae_of_all _ fun ω ↦ ?_
    interval_cases k <;> cases ω <;> norm_num [Z, a, b]
  have huniv : {ω : Bool | ∃ k ≤ 3, (5 / 2 : ℝ) < |Z k ω - Z 0 ω|} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨3, le_rfl, ?_⟩
    cases ω <;> norm_num [Z]
  refine ⟨maxAzumaCoinMeasure, fairCoinFiltration, Z, a, b, c, inferInstance, hadp, hnot_mg,
    by simp [Z]; norm_num, fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ stronglyMeasurable_const,
    hbound, fun _ _ ↦ ae_of_all _ fun _ ↦ by norm_num [a, b, c], ?_⟩
  rw [huniv, probReal_univ]
  have hexp_eq : 2 * Real.exp (-(5 / 2 : ℝ) ^ 2 / (2 * ∑ k ∈ Finset.range 3, c k ^ 2)) =
      2 * Real.exp (-(25 / 24 : ℝ)) := by
    congr 2
    simp [c]
    norm_num
  rw [hexp_eq]
  exact two_mul_exp_neg_lt_one (by norm_num)

/-- **Sharpness witness 2 on `Bool` (interval width bound required)**:
a genuine martingale (`fairCoinWalk`, with `Z 1 true ≠ Z 1 false`) whose increments fail the width
bound `b k - a k ≤ 2 * c k` can violate the maximal Azuma–Hoeffding bound when `c` underestimates
the true increment width. -/
theorem exists_wide_interval_violating_maximal_azuma :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z a b : ℕ → Bool → ℝ) (c : ℕ → ℝ),
      IsProbabilityMeasure P ∧
      Martingale Z ℱ P ∧
      Z 1 true ≠ Z 1 false ∧
      (∀ k < 1, StronglyMeasurable[ℱ k] (a k)) ∧
      (∀ k < 1, StronglyMeasurable[ℱ k] (b k)) ∧
      (∀ k < 1, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω)) ∧
      ¬ (∀ k < 1, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k) ∧
      2 * Real.exp (-(3 / 4 : ℝ) ^ 2 / (2 * ∑ k ∈ Finset.range 1, c k ^ 2)) <
        P.real {ω | ∃ k ≤ 1, (3 / 4 : ℝ) < |Z k ω - Z 0 ω|} := by
  let a : ℕ → Bool → ℝ := fun _ _ ↦ -1
  let b : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let c : ℕ → ℝ := fun _ ↦ 1 / 2
  have hbound : ∀ k < 1, ∀ᵐ ω ∂maxAzumaCoinMeasure,
      fairCoinWalk (k + 1) ω - fairCoinWalk k ω ∈ Set.Icc (a k ω) (b k ω) := fun k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    refine ae_of_all _ fun ω ↦ ?_
    cases ω <;> norm_num [a, b, fairCoinWalk_zero, fairCoinWalk_succ]
  have hnot_width : ¬ (∀ k < 1, ∀ᵐ ω ∂maxAzumaCoinMeasure, b k ω - a k ω ≤ 2 * c k) := by
    intro hw
    have hw0 := hw 0 Nat.zero_lt_one
    have hex : ∃ ω : Bool, b 0 ω - a 0 ω ≤ 2 * c 0 := hw0.exists
    obtain ⟨ω, hω⟩ := hex
    norm_num [a, b, c] at hω
  have huniv : {ω : Bool | ∃ k ≤ 1, (3 / 4 : ℝ) < |fairCoinWalk k ω - fairCoinWalk 0 ω|} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨1, le_rfl, ?_⟩
    cases ω <;> norm_num [fairCoinWalk_zero, fairCoinWalk_succ]
  refine ⟨maxAzumaCoinMeasure, fairCoinFiltration, fairCoinWalk, a, b, c, inferInstance,
    martingale_fairCoinWalk, by simp [fairCoinWalk_succ]; norm_num,
    fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ stronglyMeasurable_const,
    hbound, hnot_width, ?_⟩
  rw [huniv, probReal_univ]
  have hexp_eq : 2 * Real.exp (-(3 / 4 : ℝ) ^ 2 / (2 * ∑ k ∈ Finset.range 1, c k ^ 2)) =
      2 * Real.exp (-(9 / 8 : ℝ)) := by
    congr 2
    simp [c]
    norm_num
  rw [hexp_eq]
  exact two_mul_exp_neg_lt_one (by norm_num)

end Witnesses

end MeasureTheory

end


