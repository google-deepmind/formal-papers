module

public import PaperLib.Optimization.Stochastic.ScenarioOptimization.BinomialTail
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Nested Markov-Kernel Chance Constraints, Risk Splitting, and Scenario Sharpness Witnesses

Measure-theoretic Markov-kernel reductions from joint epistemic--aleatoric chance constraints on
`P_θ ⊗ₘ κ` to nested chance constraints on `P_θ` and `κ`, simultaneous risk-splitting trade-offs
lifted to outer scenario multisample spaces, and canonical sharpness and counterexample witnesses
for convex scenario optimization:
- exactness of `PaperLib.ChanceConstrained.scenarioBinomialTail` in dimension `d = 1` under the
  uniform probability law `PaperLib.ChanceConstrained.unitIntervalProb` on `[0, 1]` and sample
  maximum `PaperLib.ChanceConstrained.maxSample`;
- failure of the `d = 1` bound at `N = 1` without `(d + 1)`-sample feasibility on the fair
  Bernoulli space `PaperLib.ChanceConstrained.fairBoolProb`;
- failure of the `d`-dimensional scenario bound under sample-average strictly convex objectives
  (while the `(d + 1)`-dimensional epigraph bound holds) using
  `PaperLib.ChanceConstrained.boolSign`;
- strict conservatism of the Markov-kernel joint-to-nested chance constraint reduction.

## Main definitions

- `PaperLib.ChanceConstrained.unitIntervalProb`
- `PaperLib.ChanceConstrained.maxSample`
- `PaperLib.ChanceConstrained.boolSign`
- `PaperLib.ChanceConstrained.fairBoolProb`

## Main results

- `PaperLib.ChanceConstrained.measurableSet_nested_chance`
- `PaperLib.ChanceConstrained.measureReal_nested_of_compProd_ge`
- `PaperLib.ChanceConstrained.forall_measureReal_nested_of_compProd_ge`
- `PaperLib.ChanceConstrained.measureReal_forall_nested_of_compProd_ge`
- `PaperLib.ChanceConstrained.measureReal_violation_gt_eq_scenarioBinomialTail_dim_one`
- `PaperLib.ChanceConstrained.counterexample_without_succ_dim_feasibility`
- `PaperLib.ChanceConstrained.counterexample_sample_average_objective`
- `PaperLib.ChanceConstrained.strict_conservatism_markov_nested`

## References

- M. C. Campi and S. Garatti, *Introduction to the Scenario Approach*, SIAM (2018),
  DOI: 10.1137/1.9781611975444.
* Francesco Micheli, John Lygeros, *Scenario-based Stochastic MPC for systems with uncertain
  dynamics*, arXiv:2207.12517 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset Topology

namespace PaperLib.ChanceConstrained

/-! ### Markov-kernel joint-to-nested chance constraint reduction and risk splitting -/

section NestedMarkov

/-- For any Markov kernel `κ : Kernel Θ H`, measurable joint satisfaction event `S ⊆ Θ × H`, and
inner violation budget `ε₁ : ℝ`, the epistemic parameter set
`{θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S)}` is measurable. -/
theorem measurableSet_nested_chance
    {Θ H : Type*} [MeasurableSpace Θ] [MeasurableSpace H]
    (κ : ProbabilityTheory.Kernel Θ H) [ProbabilityTheory.IsMarkovKernel κ]
    {S : Set (Θ × H)} (hS : MeasurableSet S) (ε₁ : ℝ) :
    MeasurableSet {θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S)} :=
  measurableSet_le measurable_const (Kernel.measurable_kernel_prodMk_left hS).ennreal_toReal

/-- Markov-kernel reduction from a joint chance constraint on `P_θ ⊗ₘ κ` at violation budget
`ε₁ * ε₂` (`ε₁, ε₂ ∈ [0, 1]`) to the nested chance constraint requiring conditional satisfaction
probability at least `1 - ε₁` with `P_θ`-probability at least `1 - ε₂`. -/
theorem measureReal_nested_of_compProd_ge
    {Θ H : Type*} [MeasurableSpace Θ] [MeasurableSpace H]
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : ProbabilityTheory.Kernel Θ H) [ProbabilityTheory.IsMarkovKernel κ]
    {S : Set (Θ × H)} (hS : MeasurableSet S)
    {ε₁ ε₂ : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hjoint : 1 - ε₁ * ε₂ ≤ (P_θ ⊗ₘ κ).real S) :
    1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S)} := by
  let Y : Θ → ℝ≥0∞ := fun θ ↦ κ θ (Prod.mk θ ⁻¹' Sᶜ)
  have hY_meas : Measurable Y := Kernel.measurable_kernel_prodMk_left hS.compl
  have hcompl_real : (P_θ ⊗ₘ κ).real Sᶜ ≤ ε₁ * ε₂ := by
    rw [measureReal_compl hS, probReal_univ]
    linarith
  have hlint : ∫⁻ θ, Y θ ∂P_θ ≤ ENNReal.ofReal ε₁ * ENNReal.ofReal ε₂ := by
    rw [← Measure.compProd_apply hS.compl, ← ofReal_measureReal, ← ENNReal.ofReal_mul hε₁0]
    exact ENNReal.ofReal_le_ofReal hcompl_real
  have hgood_eq :
      {θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S)} = {θ : Θ | Y θ ≤ ENNReal.ofReal ε₁} := by
    ext θ
    simp only [mem_ofPred_eq, Y]
    have hmeas_sec : MeasurableSet (Prod.mk θ ⁻¹' S) := measurable_prodMk_left hS
    have hprob_sec : (κ θ).real (Prod.mk θ ⁻¹' S) = 1 - (κ θ).real (Prod.mk θ ⁻¹' S)ᶜ := by
      linarith [measureReal_add_measureReal_compl (μ := κ θ) hmeas_sec,
        probReal_univ (μ := κ θ)]
    have h1_sub_nonneg : 0 ≤ 1 - ε₁ := sub_nonneg.mpr hε₁1
    constructor
    · intro hle
      have hreal_compl : (κ θ).real (Prod.mk θ ⁻¹' Sᶜ) ≤ ε₁ := by
        change (κ θ).real (Prod.mk θ ⁻¹' S)ᶜ ≤ ε₁
        linarith
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hreal_compl
    · intro hle
      have hsub_ennreal : ENNReal.ofReal (1 - ε₁) ≤ κ θ (Prod.mk θ ⁻¹' S) := by
        have hofReal : ENNReal.ofReal (1 - ε₁) = 1 - ENNReal.ofReal ε₁ := by
          simpa using ENNReal.ofReal_sub 1 hε₁0
        have hprob : κ θ (Prod.mk θ ⁻¹' S) = 1 - κ θ (Prod.mk θ ⁻¹' Sᶜ) := by
          simpa only [preimage_compl, compl_compl] using prob_compl_eq_one_sub hmeas_sec.compl
        rw [hofReal, hprob]
        exact tsub_le_tsub_left hle 1
      have htoReal := ENNReal.toReal_mono (measure_ne_top (κ θ) _) hsub_ennreal
      rwa [ENNReal.toReal_ofReal h1_sub_nonneg, ← measureReal_def] at htoReal
  have hgood_meas : MeasurableSet {θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S)} :=
    measurableSet_nested_chance κ hS ε₁
  rcases eq_or_lt_of_le hε₁0 with rfl | hε₁_pos
  · simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at hlint
    have hae : Y =ᵐ[P_θ] 0 := (lintegral_eq_zero_iff hY_meas).mp hlint
    have hcompl_zero : P_θ {θ : Θ | 1 - (0 : ℝ) ≤ (κ θ).real (Prod.mk θ ⁻¹' S)}ᶜ = 0 := by
      rw [hgood_eq]
      simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero]
      exact hae
    have hprob_one : P_θ.real {θ : Θ | 1 - (0 : ℝ) ≤ (κ θ).real (Prod.mk θ ⁻¹' S)} = 1 := by
      have h1 := measureReal_compl (μ := P_θ) hgood_meas
      have h0 : P_θ.real {θ : Θ | 1 - (0 : ℝ) ≤ (κ θ).real (Prod.mk θ ⁻¹' S)}ᶜ = 0 := by
        rw [measureReal_def, hcompl_zero, ENNReal.toReal_zero]
      rw [probReal_univ] at h1
      linarith
    linarith [hprob_one]
  · have hbad_sub :
        {θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S)}ᶜ ⊆ {θ : Θ | ENNReal.ofReal ε₁ ≤ Y θ} := by
      intro θ hθ
      rw [hgood_eq, mem_compl_iff, mem_ofPred_eq, not_le] at hθ
      exact hθ.le
    have hmarkov :
        ENNReal.ofReal ε₁ * P_θ {θ : Θ | ENNReal.ofReal ε₁ ≤ Y θ} ≤
          ENNReal.ofReal ε₁ * ENNReal.ofReal ε₂ :=
      (mul_meas_ge_le_lintegral hY_meas (ENNReal.ofReal ε₁)).trans hlint
    have hε₁_ne_zero : ENNReal.ofReal ε₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hε₁_pos).ne'
    have hε₁_ne_top : ENNReal.ofReal ε₁ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmeas_le : P_θ {θ : Θ | ENNReal.ofReal ε₁ ≤ Y θ} ≤ ENNReal.ofReal ε₂ := by
      calc
        P_θ {θ | ENNReal.ofReal ε₁ ≤ Y θ}
          = (ENNReal.ofReal ε₁)⁻¹ *
              (ENNReal.ofReal ε₁ * P_θ {θ | ENNReal.ofReal ε₁ ≤ Y θ}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hε₁_ne_zero hε₁_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal ε₁)⁻¹ * (ENNReal.ofReal ε₁ * ENNReal.ofReal ε₂) := by
            gcongr
        _ = ENNReal.ofReal ε₂ := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hε₁_ne_zero hε₁_ne_top, one_mul]
    have hcompl_le :
        P_θ {θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S)}ᶜ ≤ ENNReal.ofReal ε₂ :=
      (measure_mono hbad_sub).trans hmeas_le
    have h1_sub_ε₂ : 0 ≤ 1 - ε₂ := sub_nonneg.mpr hε₂1
    have hsub_ennreal :
        ENNReal.ofReal (1 - ε₂) ≤ P_θ {θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S)} := by
      have hofReal : ENNReal.ofReal (1 - ε₂) = 1 - ENNReal.ofReal ε₂ := by
        simpa using ENNReal.ofReal_sub 1 hε₂0
      have hprob :
          P_θ {θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S)} =
            1 - P_θ {θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S)}ᶜ := by
        simpa only [compl_compl] using prob_compl_eq_one_sub hgood_meas.compl
      rw [hofReal, hprob]
      exact tsub_le_tsub_left hcompl_le 1
    have htoReal := ENNReal.toReal_mono (measure_ne_top P_θ _) hsub_ennreal
    rwa [ENNReal.toReal_ofReal h1_sub_ε₂, ← measureReal_def] at htoReal

/-- Simultaneous epistemic--aleatoric risk splitting: a single joint satisfaction bound
`1 - εbar ≤ (P_θ ⊗ₘ κ).real S` implies the nested chance constraint for every pair
`(ε₁, ε₂) ∈ [0, 1] × [0, 1]` satisfying `εbar ≤ ε₁ * ε₂`. -/
theorem forall_measureReal_nested_of_compProd_ge
    {Θ H : Type*} [MeasurableSpace Θ] [MeasurableSpace H]
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : ProbabilityTheory.Kernel Θ H) [ProbabilityTheory.IsMarkovKernel κ]
    {S : Set (Θ × H)} (hS : MeasurableSet S)
    {εbar : ℝ} (hjoint : 1 - εbar ≤ (P_θ ⊗ₘ κ).real S) :
    ∀ ε₁ ∈ Icc (0 : ℝ) 1, ∀ ε₂ ∈ Icc (0 : ℝ) 1, εbar ≤ ε₁ * ε₂ →
      1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S)} := by
  intro ε₁ hε₁ ε₂ hε₂ hsplit
  exact measureReal_nested_of_compProd_ge P_θ κ hS hε₁.1 hε₁.2 hε₂.1 hε₂.2 (by linarith)

/-- Outer sample-space lift of simultaneous risk splitting: if a random measurable satisfaction set
`S ω ⊆ Θ × H` satisfies `1 - εbar ≤ (P_θ ⊗ₘ κ).real (S ω)` with `P_sample`-probability at least
`1 - β`, then with `P_sample`-probability at least `1 - β` it simultaneously satisfies all nested
chance constraints with `ε₁, ε₂ ∈ [0, 1]` and `εbar ≤ ε₁ * ε₂`. -/
theorem measureReal_forall_nested_of_compProd_ge
    {Ω Θ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace H]
    (P_sample : Measure Ω) [IsProbabilityMeasure P_sample]
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : ProbabilityTheory.Kernel Θ H) [ProbabilityTheory.IsMarkovKernel κ]
    {S : Ω → Set (Θ × H)} (hS : ∀ ω, MeasurableSet (S ω))
    {εbar β : ℝ}
    (hsample : 1 - β ≤ P_sample.real {ω : Ω | 1 - εbar ≤ (P_θ ⊗ₘ κ).real (S ω)}) :
    1 - β ≤ P_sample.real
      {ω : Ω | ∀ ε₁ ∈ Icc (0 : ℝ) 1, ∀ ε₂ ∈ Icc (0 : ℝ) 1, εbar ≤ ε₁ * ε₂ →
        1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real (Prod.mk θ ⁻¹' S ω)}} := by
  refine hsample.trans (measureReal_mono fun ω hω ↦ ?_)
  exact forall_measureReal_nested_of_compProd_ge P_θ κ (hS ω) hω

end NestedMarkov

/-! ### Exactness of `scenarioBinomialTail N 1 ε` on the unit interval -/

section UnitIntervalSharpness

/-- Uniform Lebesgue probability measure on `[0, 1] ⊆ ℝ`, defined as
`volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
noncomputable def unitIntervalProb : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

theorem unitIntervalProb_def : unitIntervalProb = volume.restrict (Icc (0 : ℝ) 1) := by rfl

/-- `unitIntervalProb` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIntervalProb : IsProbabilityMeasure unitIntervalProb := by
  constructor
  rw [unitIntervalProb_def, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Restriction formula for `unitIntervalProb` on measurable sets in `ℝ`. -/
theorem unitIntervalProb_apply {s : Set ℝ} (hs : MeasurableSet s) :
    unitIntervalProb s = volume (s ∩ Icc (0 : ℝ) 1) := by
  rw [unitIntervalProb_def, Measure.restrict_apply hs]

/-- Cumulative probability `unitIntervalProb.real (Iio t) = t` for `t ∈ [0, 1]`. -/
theorem unitIntervalProb_real_Iio_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    unitIntervalProb.real (Iio t) = t := by
  rw [measureReal_def, unitIntervalProb_apply measurableSet_Iio]
  have hinter : Iio t ∩ Icc (0 : ℝ) 1 = Ico 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun ⟨hxt, hx0, _⟩ ↦ ⟨hx0, hxt⟩, fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, hxt.le.trans ht1⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht0]

/-- Upper-tail probability `unitIntervalProb.real (Ioi z)` for all `z : ℝ`, clamped to `[0, 1]`. -/
private lemma unitIntervalProb_real_Ioi (z : ℝ) :
    unitIntervalProb.real (Ioi z) = min 1 (max 0 (1 - z)) := by
  rw [measureReal_def, unitIntervalProb_apply measurableSet_Ioi]
  rcases lt_or_ge z 0 with hz0 | hz0
  · have hinter : Ioi z ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
      inter_eq_right.mpr fun x hx ↦ lt_of_lt_of_le hz0 hx.1
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
    have hmax : max 0 (1 - z) = 1 - z := max_eq_right (by linarith)
    have hmin : min 1 (1 - z) = 1 := min_eq_left (by linarith)
    rw [hmax, hmin]
  · rcases le_or_gt z 1 with hz1 | hz1
    · have hinter : Ioi z ∩ Icc (0 : ℝ) 1 = Ioc z 1 := by
        ext x
        simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
        exact ⟨fun ⟨hxz, _, hx1⟩ ↦ ⟨hxz, hx1⟩, fun ⟨hxz, hx1⟩ ↦ ⟨hxz, hz0.trans hxz.le, hx1⟩⟩
      rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hz1)]
      have hmax : max 0 (1 - z) = 1 - z := max_eq_right (sub_nonneg.mpr hz1)
      have hmin : min 1 (1 - z) = 1 - z := min_eq_right (by linarith)
      rw [hmax, hmin]
    · have hinter : Ioi z ∩ Icc (0 : ℝ) 1 = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        intro hxz _ hx1
        linarith
      rw [hinter, measure_empty, ENNReal.toReal_zero]
      have hmax : max 0 (1 - z) = 0 := max_eq_left (by linarith)
      rw [hmax, min_eq_right zero_le_one]

/-- Upper-tail probability `unitIntervalProb.real (Ioi z) = 1 - z` for `z ∈ [0, 1]`. -/
theorem unitIntervalProb_real_Ioi_of_mem_Icc {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    unitIntervalProb.real (Ioi z) = 1 - z := by
  rw [unitIntervalProb_real_Ioi, max_eq_right (sub_nonneg.mpr hz1), min_eq_right (by linarith)]

/-- Sample maximum `max_{i : Fin N} ω i` of a real `N`-sample `ω : Fin N → ℝ` (defaulting to `0`
when `N = 0`). -/
def maxSample {N : ℕ} (ω : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.sup' h ω
  else 0

theorem maxSample_def {N : ℕ} (ω : Fin N → ℝ) :
    maxSample ω =
      if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.sup' h ω else 0 := by rfl

@[simp, grind =]
theorem maxSample_zero (ω : Fin 0 → ℝ) : maxSample ω = 0 := by
  simp [maxSample_def]

/-- Every sample coordinate `ω i` is bounded above by `maxSample ω`. -/
theorem le_maxSample {N : ℕ} (ω : Fin N → ℝ) (i : Fin N) : ω i ≤ maxSample ω := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [maxSample_def, hne, ↓reduceDIte]
  exact Finset.le_sup' ω (Finset.mem_univ i)

@[grind =]
theorem maxSample_le_iff {N : ℕ} (hN : 1 ≤ N) {ω : Fin N → ℝ} {z : ℝ} :
    maxSample ω ≤ z ↔ ∀ i : Fin N, ω i ≤ z := by
  have hfin : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  simp only [maxSample_def, hne, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

@[grind =]
theorem maxSample_lt_iff {N : ℕ} (hN : 1 ≤ N) {ω : Fin N → ℝ} {z : ℝ} :
    maxSample ω < z ↔ ∀ i : Fin N, ω i < z := by
  have hfin : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  simp only [maxSample_def, hne, ↓reduceDIte, Finset.sup'_lt_iff, Finset.mem_univ, forall_const]

/-- Measurability of the sample-maximum map `maxSample : (Fin N → ℝ) → ℝ`. -/
theorem measurable_maxSample (N : ℕ) : Measurable (maxSample (N := N)) := by
  by_cases hne : (Finset.univ : Finset (Fin N)).Nonempty
  · have heq : maxSample (N := N) = fun ω ↦ Finset.univ.sup' hne ω := by
      ext ω
      simp only [maxSample_def, hne, ↓reduceDIte]
    rw [heq]
    have hall : ∀ (s : Finset (Fin N)) (hs : s.Nonempty),
        Measurable (fun ω : Fin N → ℝ ↦ s.sup' hs ω) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        simpa using measurable_pi_apply a
      | cons a t hat hst ih =>
        have hsup :
            (fun ω : Fin N → ℝ ↦
                (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) ω) =
              fun ω ↦ ω a ⊔ t.sup' hst ω := by
          ext ω
          exact Finset.sup'_cons hst ω
        rw [hsup]
        exact (measurable_pi_apply a).sup ih
    exact hall Finset.univ hne
  · have heq : maxSample (N := N) = fun _ ↦ 0 := by
      ext ω
      simp only [maxSample_def, hne, ↓reduceDIte]
    rw [heq]
    exact measurable_const

/-- For `1 ≤ N` and any `N`-sample `ω : Fin N → ℝ`, `maxSample ω` is the unique least element
(minimizer of `J₀ = id`) of the scenario feasible region `{z : ℝ | ∀ i : Fin N, ω i - z ≤ 0}`. -/
theorem isLeast_feasible_maxSample {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → ℝ) :
    IsLeast {z : ℝ | ∀ i : Fin N, ω i - z ≤ 0} (maxSample ω) := by
  refine ⟨fun i ↦ sub_nonpos.mpr (le_maxSample ω i), fun z hz ↦ ?_⟩
  exact (maxSample_le_iff hN).mpr fun i ↦ sub_nonpos.mp (hz i)

/-- Exactness of `scenarioBinomialTail N 1 ε` in dimension `d = 1`: for `1 ≤ N` and `ε ∈ [0, 1]`,
under `unitIntervalProb` with constraint `g z ξ = ξ - z` and unique optimizer `maxSample ω`, the
out-of-sample violation tail probability equals `(1 - ε) ^ N = scenarioBinomialTail N 1 ε`. -/
theorem measureReal_violation_gt_eq_scenarioBinomialTail_dim_one
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (Measure.pi (fun _ : Fin N ↦ unitIntervalProb)).real
        {ω : Fin N → ℝ | ε < unitIntervalProb.real {ξ : ℝ | 0 < ξ - maxSample ω}} =
      scenarioBinomialTail N 1 ε := by
  have htail_eq : scenarioBinomialTail N 1 ε = (1 - ε) ^ N := by
    simp [scenarioBinomialTail_def]
  rw [htail_eq]
  rcases eq_or_lt_of_le hε1 with rfl | hε_lt
  · have hempty :
        {ω : Fin N → ℝ | (1 : ℝ) < unitIntervalProb.real {ξ : ℝ | 0 < ξ - maxSample ω}} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact measureReal_le_one
    have hN_ne : N ≠ 0 := by omega
    rw [hempty, measureReal_empty, sub_self, zero_pow hN_ne]
  · have hevent :
        {ω : Fin N → ℝ | ε < unitIntervalProb.real {ξ : ℝ | 0 < ξ - maxSample ω}} =
          Set.univ.pi (fun _ : Fin N ↦ Iio (1 - ε)) := by
      ext ω
      have hset : {ξ : ℝ | 0 < ξ - maxSample ω} = Ioi (maxSample ω) := by
        ext ξ
        simp [sub_pos]
      simp only [mem_ofPred_eq, hset, unitIntervalProb_real_Ioi, mem_univ_pi, mem_Iio]
      have hiff : ε < min 1 (max 0 (1 - maxSample ω)) ↔ maxSample ω < 1 - ε := by
        rw [lt_min_iff]
        refine ⟨fun ⟨_, hmax⟩ ↦ ?_, fun hlt ↦ ⟨hε_lt, ?_⟩⟩
        · rcases le_or_gt 0 (1 - maxSample ω) with h0 | h0
          · rw [max_eq_right h0] at hmax
            linarith
          · rw [max_eq_left h0.le] at hmax
            linarith
        · have hpos : 0 < 1 - maxSample ω := by linarith
          rw [max_eq_right hpos.le]
          linarith
      rw [hiff, maxSample_lt_iff hN]
    rw [hevent, measureReal_def, Measure.pi_pi]
    have hterm : unitIntervalProb (Iio (1 - ε)) = ENNReal.ofReal (1 - ε) := by
      have ht1 : 1 - ε ≤ 1 := by linarith
      rw [unitIntervalProb_apply measurableSet_Iio]
      have hinter : Iio (1 - ε) ∩ Icc (0 : ℝ) 1 = Ico 0 (1 - ε) := by
        ext x
        simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        exact ⟨fun ⟨hxt, hx0, _⟩ ↦ ⟨hx0, hxt⟩, fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, hxt.le.trans ht1⟩⟩
      rw [hinter, Real.volume_Ico, sub_zero]
    simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hε_lt.le),
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hε_lt.le) N)]

end UnitIntervalSharpness

/-! ### Boolean sign, fair Bernoulli measure, and finite-sample counterexamples -/

section BoolCounterexamples

/-- Canonical sign map `Bool → ℝ` sending `true ↦ 1` and `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem boolSign_def (b : Bool) : boolSign b = if b then 1 else -1 := by rfl

@[simp, grind =]
theorem boolSign_true : boolSign true = 1 := by rfl

@[simp, grind =]
theorem boolSign_false : boolSign false = -1 := by rfl

/-- For every `b : Bool`, `boolSign b` lies in `[-1, 1]`. -/
theorem boolSign_mem_Icc (b : Bool) : boolSign b ∈ Icc (-1 : ℝ) 1 := by
  cases b <;> simp

/-- Fair Bernoulli probability measure `(1 / 2) • dirac false + (1 / 2) • dirac true` on `Bool`. -/
noncomputable def fairBoolProb : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

theorem fairBoolProb_def :
    fairBoolProb = (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true := by
  rfl

/-- `fairBoolProb` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairBoolProb : IsProbabilityMeasure fairBoolProb := by
  constructor
  simp only [fairBoolProb_def, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- Explicit `ℝ≥0∞`-valued evaluation of `fairBoolProb` on any subset `s ⊆ Bool`. -/
theorem fairBoolProb_apply (s : Set Bool) :
    fairBoolProb s =
      (2⁻¹ : ℝ≥0∞) * s.indicator 1 false + (2⁻¹ : ℝ≥0∞) * s.indicator 1 true := by
  simp only [fairBoolProb_def, add_apply, smul_apply,
    Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet s), smul_eq_mul]

/-- Explicit real-valued evaluation of `fairBoolProb.real` on any subset `s ⊆ Bool`. -/
theorem fairBoolProb_real_apply (s : Set Bool) :
    fairBoolProb.real s = (s.indicator 1 false + s.indicator 1 true) / 2 := by
  have hf_ne : (2⁻¹ : ℝ≥0∞) * s.indicator 1 false ≠ ⊤ := by
    by_cases hf : false ∈ s <;> simp [hf]
  have ht_ne : (2⁻¹ : ℝ≥0∞) * s.indicator 1 true ≠ ⊤ := by
    by_cases ht : true ∈ s <;> simp [ht]
  rw [measureReal_def, fairBoolProb_apply, ENNReal.toReal_add hf_ne ht_ne]
  have hhalf : (2⁻¹ : ℝ≥0∞).toReal = (1 : ℝ) / 2 := by
    rw [ENNReal.toReal_inv]
    norm_num
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
  · simp only [indicator_of_mem hf, indicator_of_mem ht, Pi.one_apply, mul_one, hhalf]
    ring
  · simp only [indicator_of_mem hf, indicator_of_notMem ht, Pi.one_apply, mul_one, mul_zero,
      ENNReal.toReal_zero, add_zero, hhalf]
  · simp only [indicator_of_notMem hf, indicator_of_mem ht, Pi.one_apply, mul_zero, mul_one,
      ENNReal.toReal_zero, zero_add, hhalf]
  · simp only [indicator_of_notMem hf, indicator_of_notMem ht, mul_zero, ENNReal.toReal_zero,
      add_zero]
    ring

@[simp, grind =]
theorem fairBoolProb_real_singleton_false : fairBoolProb.real ({false} : Set Bool) = 1 / 2 := by
  rw [fairBoolProb_real_apply]
  simp

@[simp, grind =]
theorem fairBoolProb_real_singleton_true : fairBoolProb.real ({true} : Set Bool) = 1 / 2 := by
  rw [fairBoolProb_real_apply]
  simp

/-- Singleton probability `(2⁻¹) ^ N` under the `N`-fold product of `fairBoolProb`. -/
private lemma measure_pi_fairBoolProb_singleton {N : ℕ} (ω : Fin N → Bool) :
    Measure.pi (fun _ : Fin N ↦ fairBoolProb) ({ω} : Set (Fin N → Bool)) = (2⁻¹ : ℝ≥0∞) ^ N := by
  have hsing : ({ω} : Set (Fin N → Bool)) = Set.univ.pi (fun i : Fin N ↦ {ω i}) := by
    ext x
    simp [funext_iff]
  have hcoord : ∀ b : Bool, fairBoolProb ({b} : Set Bool) = 2⁻¹ := by
    intro b
    cases b <;> simp [fairBoolProb_apply]
  rw [hsing, Measure.pi_pi]
  simp [hcoord]

/-- Counting formula for `(Measure.pi (fun _ : Fin N ↦ fairBoolProb)).real S` on `Fin N → Bool`. -/
private lemma measureReal_pi_fairBoolProb {N : ℕ} (S : Set (Fin N → Bool)) :
    (Measure.pi (fun _ : Fin N ↦ fairBoolProb)).real S =
      (∑ ω : Fin N → Bool, (S.indicator (1 : (Fin N → Bool) → ℝ) ω)) / (2 : ℝ) ^ N := by
  classical
  let T : Finset (Fin N → Bool) := Finset.univ.filter (· ∈ S)
  have hS_eq : S = ⋃ ω ∈ T, ({ω} : Set (Fin N → Bool)) := by
    ext ω
    simp [T]
  have hdisj : (T : Set (Fin N → Bool)).PairwiseDisjoint
      (fun ω : Fin N → Bool ↦ ({ω} : Set (Fin N → Bool))) := by
    intro x _ y _ hxy
    exact disjoint_singleton.mpr hxy
  rw [measureReal_def]
  nth_rw 1 [hS_eq]
  rw [measure_biUnion_finset hdisj (fun ω _ ↦ measurableSet_singleton ω)]
  simp only [measure_pi_fairBoolProb_singleton, Finset.sum_const, ENNReal.toReal_nsmul]
  have hpow : ((2⁻¹ : ℝ≥0∞) ^ N).toReal = ((2 : ℝ) ^ N)⁻¹ := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow]
    norm_num
  have hcard : (#T : ℝ) = ∑ ω : Fin N → Bool, S.indicator (1 : (Fin N → Bool) → ℝ) ω := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ S <;> simp [hω]
  rw [hpow, nsmul_eq_mul, hcard, div_eq_mul_inv]

/-- Strict convexity of shifted quadratic `z ↦ (z - c) ^ 2` on any convex `s ⊆ ℝ`. -/
private lemma strictConvexOn_sub_sq {s : Set ℝ} (hs : Convex ℝ s) (c : ℝ) :
    StrictConvexOn ℝ s (fun z : ℝ ↦ (z - c) ^ 2) := by
  refine ⟨hs, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hdiff :
      a * (x - c) ^ 2 + b * (y - c) ^ 2 - (a * x + b * y - c) ^ 2 = a * b * (x - y) ^ 2 := by
    rw [hb_eq]
    ring
  have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos : 0 < a * b * (x - y) ^ 2 := by positivity
  linarith

/-- Counterexample showing that `(d + 1)`-sample feasibility cannot be omitted at `N = d = 1`:
on `E = ℝ` (`d = 1`) with strictly convex deterministic objective `J₀ z = z ^ 2`, probability law
`fairBoolProb`, and convex constraint `g z ξ = if ξ then 1 - z else z + 1`, every `1`-sample is
feasible with unique minimizer `zStar ω = boolSign (ω 0)`, whereas the `2`-sample `(true, false)`
is infeasible, every `zStar ω` has violation probability `1 / 2`, and at `ε = 1 / 4` the violation
tail probability is `1 > 3 / 4 = scenarioBinomialTail 1 1 (1 / 4)`. -/
theorem counterexample_without_succ_dim_feasibility :
    StrictConvexOn ℝ univ (fun z : ℝ ↦ z ^ 2) ∧
    (∀ ω : Fin 1 → Bool,
      (if ω 0 then 1 - boolSign (ω 0) else boolSign (ω 0) + 1) ≤ 0 ∧
      ∀ z : ℝ, (if ω 0 then 1 - z else z + 1) ≤ 0 → z ≠ boolSign (ω 0) →
        (boolSign (ω 0)) ^ 2 < z ^ 2) ∧
    (∃ ω₂ : Fin 2 → Bool,
      {z : ℝ | ∀ i : Fin 2, (if ω₂ i then 1 - z else z + 1) ≤ 0} = ∅) ∧
    (∀ ω : Fin 1 → Bool,
      fairBoolProb.real
        {ξ : Bool | 0 < (if ξ then 1 - boolSign (ω 0) else boolSign (ω 0) + 1)} = 1 / 2) ∧
    (Measure.pi (fun _ : Fin 1 ↦ fairBoolProb)).real
      {ω : Fin 1 → Bool | (1 / 4 : ℝ) < fairBoolProb.real
        {ξ : Bool | 0 < (if ξ then 1 - boolSign (ω 0) else boolSign (ω 0) + 1)}} = 1 ∧
    scenarioBinomialTail 1 1 (1 / 4) = 3 / 4 ∧
    scenarioBinomialTail 1 1 (1 / 4) <
      (Measure.pi (fun _ : Fin 1 ↦ fairBoolProb)).real
        {ω : Fin 1 → Bool | (1 / 4 : ℝ) < fairBoolProb.real
          {ξ : Bool | 0 < (if ξ then 1 - boolSign (ω 0) else boolSign (ω 0) + 1)}} := by
  have hviol : ∀ ω : Fin 1 → Bool,
      fairBoolProb.real
        {ξ : Bool | 0 < (if ξ then 1 - boolSign (ω 0) else boolSign (ω 0) + 1)} = 1 / 2 := by
    intro ω
    rw [fairBoolProb_real_apply]
    cases hω : ω 0 <;> simp
  have htail :
      (Measure.pi (fun _ : Fin 1 ↦ fairBoolProb)).real
        {ω : Fin 1 → Bool | (1 / 4 : ℝ) < fairBoolProb.real
          {ξ : Bool | 0 < (if ξ then 1 - boolSign (ω 0) else boolSign (ω 0) + 1)}} = 1 := by
    have huniv :
        {ω : Fin 1 → Bool | (1 / 4 : ℝ) < fairBoolProb.real
          {ξ : Bool | 0 < (if ξ then 1 - boolSign (ω 0) else boolSign (ω 0) + 1)}} = univ := by
      ext ω
      simp only [mem_ofPred_eq, hviol ω, mem_univ, iff_true]
      norm_num
    rw [huniv, probReal_univ]
  have hbinom : scenarioBinomialTail 1 1 (1 / 4) = 3 / 4 := by
    simp only [scenarioBinomialTail_def, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, pow_one]
    norm_num
  refine ⟨?_, ?_, ?_, hviol, htail, hbinom, by linarith⟩
  · simpa only [sub_zero] using strictConvexOn_sub_sq convex_univ 0
  · intro ω
    cases hω : ω 0
    · simp only [Bool.false_eq_true, ↓reduceIte, boolSign_false]
      refine ⟨by norm_num, fun z hz hne ↦ ?_⟩
      have hlt : z < -1 := lt_of_le_of_ne (by linarith) hne
      nlinarith
    · simp only [↓reduceIte, boolSign_true]
      refine ⟨by norm_num, fun z hz hne ↦ ?_⟩
      have hgt : 1 < z := lt_of_le_of_ne (by linarith) hne.symm
      nlinarith
  · refine ⟨fun i : Fin 2 ↦ decide (i = 0), ?_⟩
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
    by_cases hz : 1 - z ≤ 0
    · refine ⟨1, ?_⟩
      have h10 : decide ((1 : Fin 2) = 0) = false := by decide
      simp only [h10, Bool.false_eq_true, ↓reduceIte]
      linarith
    · refine ⟨0, ?_⟩
      simpa using hz

/-- Counterexample showing that sample-dependent strictly convex objectives can violate the
`d`-dimensional scenario bound while obeying the `(d + 1)`-dimensional epigraph bound: on `E = ℝ`
(`d = 1`) with compact convex domain `Z = [-1, 1]`, `fairBoolProb`, affine constraint
`g z ξ = -(boolSign ξ) * z - 1 / 2`, and sample-dependent cost `Jtilde z ξ = (z - boolSign ξ) ^ 2`,
every `m`-sample (`1 ≤ m`) is feasible (`0 ∈ F ω`) with strictly convex sample-average objective and
unique minimizer, yet for `N = 2` and `ε = 2 / 5` the unique minimizer
`zStar₂ ω = (boolSign (ω 0) + boolSign (ω 1)) / 2` has violation tail probability
`1 / 2 > 9 / 25 = scenarioBinomialTail 2 1 (2 / 5)` while satisfying
`1 / 2 ≤ 21 / 25 = scenarioBinomialTail 2 2 (2 / 5)`. -/
theorem counterexample_sample_average_objective :
    (∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Bool,
      (0 : ℝ) ∈ {z : ℝ | z ∈ Icc (-1 : ℝ) 1 ∧ ∀ i : Fin m, -(boolSign (ω i)) * z - 1 / 2 ≤ 0} ∧
      StrictConvexOn ℝ (Icc (-1 : ℝ) 1)
        (fun z : ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (z - boolSign (ω i)) ^ 2) ∧
      ∃! z₀ : ℝ,
        z₀ ∈ {z : ℝ | z ∈ Icc (-1 : ℝ) 1 ∧ ∀ i : Fin m, -(boolSign (ω i)) * z - 1 / 2 ≤ 0} ∧
        ∀ z ∈ {z : ℝ | z ∈ Icc (-1 : ℝ) 1 ∧ ∀ i : Fin m, -(boolSign (ω i)) * z - 1 / 2 ≤ 0},
          (m : ℝ)⁻¹ * ∑ i : Fin m, (z₀ - boolSign (ω i)) ^ 2 ≤
            (m : ℝ)⁻¹ * ∑ i : Fin m, (z - boolSign (ω i)) ^ 2) ∧
    (∀ ω : Fin 2 → Bool,
      (boolSign (ω 0) + boolSign (ω 1)) / 2 ∈
        {z : ℝ | z ∈ Icc (-1 : ℝ) 1 ∧ ∀ i : Fin 2, -(boolSign (ω i)) * z - 1 / 2 ≤ 0} ∧
      ∀ z ∈ {z : ℝ | z ∈ Icc (-1 : ℝ) 1 ∧ ∀ i : Fin 2, -(boolSign (ω i)) * z - 1 / 2 ≤ 0},
        z ≠ (boolSign (ω 0) + boolSign (ω 1)) / 2 →
          (2 : ℝ)⁻¹ * ∑ i : Fin 2, ((boolSign (ω 0) + boolSign (ω 1)) / 2 - boolSign (ω i)) ^ 2 <
            (2 : ℝ)⁻¹ * ∑ i : Fin 2, (z - boolSign (ω i)) ^ 2) ∧
    (Measure.pi (fun _ : Fin 2 ↦ fairBoolProb)).real
      {ω : Fin 2 → Bool | (2 / 5 : ℝ) < fairBoolProb.real
        {ξ : Bool | 0 < -(boolSign ξ) * ((boolSign (ω 0) + boolSign (ω 1)) / 2) - 1 / 2}} =
        1 / 2 ∧
    scenarioBinomialTail 2 1 (2 / 5) = 9 / 25 ∧
    scenarioBinomialTail 2 1 (2 / 5) <
      (Measure.pi (fun _ : Fin 2 ↦ fairBoolProb)).real
        {ω : Fin 2 → Bool | (2 / 5 : ℝ) < fairBoolProb.real
          {ξ : Bool | 0 < -(boolSign ξ) * ((boolSign (ω 0) + boolSign (ω 1)) / 2) - 1 / 2}} ∧
    scenarioBinomialTail 2 2 (2 / 5) = 21 / 25 ∧
    (Measure.pi (fun _ : Fin 2 ↦ fairBoolProb)).real
      {ω : Fin 2 → Bool | (2 / 5 : ℝ) < fairBoolProb.real
        {ξ : Bool | 0 < -(boolSign ξ) * ((boolSign (ω 0) + boolSign (ω 1)) / 2) - 1 / 2}} ≤
        scenarioBinomialTail 2 2 (2 / 5) := by
  have hall_m :
      ∀ m : ℕ, 1 ≤ m → ∀ ω : Fin m → Bool,
        (0 : ℝ) ∈ {z ∈ Icc (-1 : ℝ) 1 | ∀ i : Fin m, -(boolSign (ω i)) * z - 1 / 2 ≤ 0} ∧
        StrictConvexOn ℝ (Icc (-1 : ℝ) 1)
          (fun z : ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (z - boolSign (ω i)) ^ 2) ∧
        ∃! z₀ : ℝ,
          z₀ ∈ {z ∈ Icc (-1 : ℝ) 1 | ∀ i : Fin m, -(boolSign (ω i)) * z - 1 / 2 ≤ 0} ∧
          ∀ z ∈ {z ∈ Icc (-1 : ℝ) 1 | ∀ i : Fin m, -(boolSign (ω i)) * z - 1 / 2 ≤ 0},
            (m : ℝ)⁻¹ * ∑ i : Fin m, (z₀ - boolSign (ω i)) ^ 2 ≤
              (m : ℝ)⁻¹ * ∑ i : Fin m, (z - boolSign (ω i)) ^ 2 := by
    intro m hm ω
    let F : Set ℝ := {z ∈ Icc (-1 : ℝ) 1 | ∀ i : Fin m, -(boolSign (ω i)) * z - 1 / 2 ≤ 0}
    let J : ℝ → ℝ := fun z ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (z - boolSign (ω i)) ^ 2
    have h0_mem : (0 : ℝ) ∈ F := ⟨by norm_num, fun _ ↦ by norm_num⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hstrict : StrictConvexOn ℝ (Icc (-1 : ℝ) 1) J := by
      refine ⟨convex_Icc (-1) 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
      have hfin : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      have hsum_lt :
          ∑ i : Fin m, (a • x + b • y - boolSign (ω i)) ^ 2 <
            ∑ i : Fin m, (a * (x - boolSign (ω i)) ^ 2 + b * (y - boolSign (ω i)) ^ 2) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
        exact (strictConvexOn_sub_sq (convex_Icc (-1) 1) (boolSign (ω i))).2 hx hy hxy ha hb hab
      have hmul := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hm_pos)
      simpa only [J, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add,
        mul_left_comm] using hmul
    have hF_conv : Convex ℝ F := by
      intro x hx y hy a b ha hb hab
      refine ⟨convex_Icc (-1) 1 hx.1 hy.1 ha hb hab, fun i ↦ ?_⟩
      simp only [smul_eq_mul]
      have hxi := hx.2 i
      have hyi := hy.2 i
      nlinarith
    have hF_compact : IsCompact F := by
      have hF_eq :
          F = Icc (-1 : ℝ) 1 ∩ ⋂ i : Fin m, {z : ℝ | -(boolSign (ω i)) * z - 1 / 2 ≤ 0} := by
        ext z
        simp [F]
      rw [hF_eq]
      refine isCompact_Icc.inter_right (isClosed_iInter fun i ↦ ?_)
      exact isClosed_le (by fun_prop) continuous_const
    have hJ_cont : ContinuousOn J F := by
      dsimp only [J]
      fun_prop
    obtain ⟨z₀, hz₀F, hz₀min⟩ := hF_compact.exists_isMinOn ⟨0, h0_mem⟩ hJ_cont
    refine ⟨h0_mem, hstrict, z₀, ⟨hz₀F, fun z hz ↦ hz₀min hz⟩, ?_⟩
    rintro z₁ ⟨hz₁F, hz₁min⟩
    by_contra hne
    have hmid_mem : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₀ ∈ F :=
      hF_conv hz₁F hz₀F (by norm_num) (by norm_num) (by norm_num)
    have hlt := @hstrict.2 z₁ hz₁F.1 z₀ hz₀F.1 hne (1 / 2 : ℝ) (1 / 2 : ℝ)
      (by norm_num) (by norm_num) (by norm_num)
    have hle1 : J z₀ ≤ J ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₀) := hz₀min hmid_mem
    have hle2 : J z₁ ≤ J z₀ := hz₁min z₀ hz₀F
    simp only [smul_eq_mul] at hlt hle1
    linarith
  have hopt2 :
      ∀ ω : Fin 2 → Bool,
        (boolSign (ω 0) + boolSign (ω 1)) / 2 ∈
          {z ∈ Icc (-1 : ℝ) 1 | ∀ i : Fin 2, -(boolSign (ω i)) * z - 1 / 2 ≤ 0} ∧
        ∀ z ∈ {z ∈ Icc (-1 : ℝ) 1 | ∀ i : Fin 2, -(boolSign (ω i)) * z - 1 / 2 ≤ 0},
          z ≠ (boolSign (ω 0) + boolSign (ω 1)) / 2 →
            (2 : ℝ)⁻¹ * ∑ i : Fin 2, ((boolSign (ω 0) + boolSign (ω 1)) / 2 - boolSign (ω i)) ^ 2 <
              (2 : ℝ)⁻¹ * ∑ i : Fin 2, (z - boolSign (ω i)) ^ 2 := by
    intro ω
    refine ⟨?_, fun z _ hne ↦ ?_⟩
    · refine ⟨?_, fun i ↦ ?_⟩
      · cases h0 : ω 0 <;> cases h1 : ω 1 <;> simp
      · fin_cases i <;> cases h0 : ω 0 <;> cases h1 : ω 1 <;> simp [h0, h1] <;> norm_num
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have hdiff :
          (2 : ℝ)⁻¹ * ((z - boolSign (ω 0)) ^ 2 + (z - boolSign (ω 1)) ^ 2) -
            (2 : ℝ)⁻¹ * (((boolSign (ω 0) + boolSign (ω 1)) / 2 - boolSign (ω 0)) ^ 2 +
              ((boolSign (ω 0) + boolSign (ω 1)) / 2 - boolSign (ω 1)) ^ 2) =
            (z - (boolSign (ω 0) + boolSign (ω 1)) / 2) ^ 2 := by ring
      have hsub_ne : z - (boolSign (ω 0) + boolSign (ω 1)) / 2 ≠ 0 := sub_ne_zero.mpr hne
      have hpos : 0 < (z - (boolSign (ω 0) + boolSign (ω 1)) / 2) ^ 2 := sq_pos_of_ne_zero hsub_ne
      linarith
  have htail2 :
      (Measure.pi (fun _ : Fin 2 ↦ fairBoolProb)).real
        {ω : Fin 2 → Bool | (2 / 5 : ℝ) < fairBoolProb.real
          {ξ : Bool | 0 < -(boolSign ξ) * ((boolSign (ω 0) + boolSign (ω 1)) / 2) - 1 / 2}} =
          1 / 2 := by
    let E : Set (Fin 2 → Bool) :=
      {ω : Fin 2 → Bool | (2 / 5 : ℝ) < fairBoolProb.real
        {ξ : Bool | 0 < -(boolSign ξ) * ((boolSign (ω 0) + boolSign (ω 1)) / 2) - 1 / 2}}
    change (Measure.pi (fun _ : Fin 2 ↦ fairBoolProb)).real E = 1 / 2
    rw [measureReal_pi_fairBoolProb]
    have hmem : ∀ ω : Fin 2 → Bool, ω ∈ E ↔ ω 0 = ω 1 := by
      intro ω
      simp only [E, mem_ofPred_eq, fairBoolProb_real_apply, indicator_apply, Pi.one_apply]
      cases h0 : ω 0 <;> cases h1 : ω 1 <;> simp <;> norm_num
    let e : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun ω ↦ (ω 0, ω 1)
        left_inv := fun ⟨a, b⟩ ↦ by simp
        right_inv := fun ω ↦ funext fun i ↦ by fin_cases i <;> simp }
    have hsum :
        ∑ ω : Fin 2 → Bool, E.indicator (1 : (Fin 2 → Bool) → ℝ) ω = 2 := by
      rw [← e.sum_comp]
      simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool, indicator_apply,
        hmem, ↓reduceIte, Fin.one_eq_zero_iff, Pi.one_apply]
      norm_num
    rw [hsum]
    norm_num
  have hB21 : scenarioBinomialTail 2 1 (2 / 5) = 9 / 25 := by
    simp only [scenarioBinomialTail_def, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    norm_num
  have hB22 : scenarioBinomialTail 2 2 (2 / 5) = 21 / 25 := by
    rw [scenarioBinomialTail_succ_right, hB21]
    norm_num
  exact ⟨hall_m, hopt2, htail2, hB21, by linarith, hB22, by linarith⟩

/-- Strict conservatism of the Markov-kernel joint-to-nested chance constraint reduction: on
`Θ = H = Bool` with epistemic law `fairBoolProb`, constant kernel
`κ = Kernel.const Bool fairBoolProb`, satisfaction set `S = univ ×ˢ {false}`, and risk levels
`ε₁ = ε₂ = 1 / 2`, every `θ : Bool` satisfies `1 - 1 / 2 ≤ (κ θ).real (Prod.mk θ ⁻¹' S)`, giving
nested chance probability `1 ≥ 1 - 1 / 2`, whereas the joint satisfaction probability is
`(fairBoolProb ⊗ₘ κ).real S = 1 / 2 < 3 / 4 = 1 - (1 / 2) * (1 / 2)`. -/
theorem strict_conservatism_markov_nested :
    (∀ θ : Bool, 1 - (1 / 2 : ℝ) ≤ (Kernel.const Bool fairBoolProb θ).real
      (Prod.mk θ ⁻¹' ((univ : Set Bool) ×ˢ ({false} : Set Bool)))) ∧
    fairBoolProb.real {θ : Bool | 1 - (1 / 2 : ℝ) ≤ (Kernel.const Bool fairBoolProb θ).real
      (Prod.mk θ ⁻¹' ((univ : Set Bool) ×ˢ ({false} : Set Bool)))} = 1 ∧
    1 - (1 / 2 : ℝ) ≤ fairBoolProb.real {θ : Bool |
      1 - (1 / 2 : ℝ) ≤ (Kernel.const Bool fairBoolProb θ).real
        (Prod.mk θ ⁻¹' ((univ : Set Bool) ×ˢ ({false} : Set Bool)))} ∧
    (fairBoolProb ⊗ₘ Kernel.const Bool fairBoolProb).real
      ((univ : Set Bool) ×ˢ ({false} : Set Bool)) = 1 / 2 ∧
    (fairBoolProb ⊗ₘ Kernel.const Bool fairBoolProb).real
      ((univ : Set Bool) ×ˢ ({false} : Set Bool)) < 1 - (1 / 2 : ℝ) * (1 / 2) := by
  have hsec : ∀ θ : Bool,
      Prod.mk θ ⁻¹' ((univ : Set Bool) ×ˢ ({false} : Set Bool)) = ({false} : Set Bool) :=
    fun θ ↦ by ext η; simp
  have hinner : ∀ θ : Bool, 1 - (1 / 2 : ℝ) ≤ (Kernel.const Bool fairBoolProb θ).real
      (Prod.mk θ ⁻¹' ((univ : Set Bool) ×ˢ ({false} : Set Bool))) := fun θ ↦ by
    rw [hsec θ, Kernel.const_apply, fairBoolProb_real_singleton_false]
    norm_num
  have hnested : fairBoolProb.real {θ : Bool |
      1 - (1 / 2 : ℝ) ≤ (Kernel.const Bool fairBoolProb θ).real
        (Prod.mk θ ⁻¹' ((univ : Set Bool) ×ˢ ({false} : Set Bool)))} = 1 := by
    have huniv : {θ : Bool | 1 - (1 / 2 : ℝ) ≤ (Kernel.const Bool fairBoolProb θ).real
        (Prod.mk θ ⁻¹' ((univ : Set Bool) ×ˢ ({false} : Set Bool)))} = univ :=
      eq_univ_of_forall hinner
    rw [huniv, probReal_univ]
  have hjoint : (fairBoolProb ⊗ₘ Kernel.const Bool fairBoolProb).real
      ((univ : Set Bool) ×ˢ ({false} : Set Bool)) = 1 / 2 := by
    rw [Measure.compProd_const, measureReal_def, Measure.prod_prod, measure_univ, one_mul,
      ← measureReal_def, fairBoolProb_real_singleton_false]
  exact ⟨hinner, hnested, by linarith, hjoint, by linarith⟩

end BoolCounterexamples

end PaperLib.ChanceConstrained
