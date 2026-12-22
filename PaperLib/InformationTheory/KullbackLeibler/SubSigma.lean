module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.InformationTheory.KullbackLeibler.Projection

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Sub-σ-Algebra Relative Entropy, Variational Representations, Conditioning, and Projections

Sub-σ-algebra monotonicity and variational characterizations of `InformationTheory.klDiv`, event
conditioning bounds, fiber projections via `MeasureTheory.Measure.fitLaw`, finite partition KL
formulas, Donsker–Varadhan event bounds, and averaged product-marginal inequalities.

## Main declarations

* Sub-σ-algebra: `InformationTheory.klDiv_trim_mono`,
  `InformationTheory.klDiv_trim_eq_iSup_bounded_measurable`,
  `InformationTheory.klDiv_trim_eq_iSup_integral_sub_log_integral_exp`.
* Full variational classes:
  `InformationTheory.klDiv_eq_iSup_simpleFunc_integral_sub_integral_exp_sub_one`,
  `InformationTheory.klDiv_eq_iSup_simpleFunc_integral_sub_log_integral_exp`,
  `InformationTheory.klDiv_eq_iSup_finiteRange_integral_sub_log_integral_exp`,
  `InformationTheory.klDiv_eq_iSup_integrable_integral_sub_integral_exp_sub_one`,
  `InformationTheory.klDiv_eq_iSup_integrable_integral_sub_log_integral_exp`,
  `InformationTheory.klDiv_eq_iSup_hasCompactSupport_integral_sub_integral_exp_sub_one`,
  `InformationTheory.klDiv_eq_iSup_hasCompactSupport_integral_sub_log_integral_exp`.
* Conditioning: `InformationTheory.klDiv_cond_ne_top`, `InformationTheory.toReal_klDiv_cond`,
  `InformationTheory.toReal_klDiv_cond_le`.
* Fiber projection & witnesses: `InformationTheory.klDiv_map_eq_klDiv_trim_comap`,
  `InformationTheory.klDiv_map_eq_iInf_fitLaw`,
  `InformationTheory.klDiv_map_eq_iInf_probabilityMeasure_fitLaw`,
  `InformationTheory.fitLaw_eq_withDensity_condLExp_of_ac`,
  `InformationTheory.fitLaw_eq_withDensity_condExp_of_ac`,
  `InformationTheory.exists_bool_map_not_attained_of_not_ac`,
  `InformationTheory.exists_bool_condExp_left_ne_fitLaw`.
* Partitions & event bound: `InformationTheory.klDiv_trim_generateFrom_partition_eq_sum_klFun`,
  `InformationTheory.klDiv_trim_generateFrom_partition_eq_ofReal_sum_log`,
  `InformationTheory.klDiv_trim_generateFrom_partition`,
  `InformationTheory.measureReal_le_log_two_add_klDiv_div_log`.
* Averaged marginal: `InformationTheory.avgMarginal`, `InformationTheory.avgMarginal_def`,
  `InformationTheory.avgMarginal_apply`, `InformationTheory.isFiniteMeasure_avgMarginal`,
  `InformationTheory.isProbabilityMeasure_avgMarginal`,
  `InformationTheory.card_mul_klDiv_avgMarginal_le_klDiv_pi`.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal NNReal BoundedContinuousFunction

namespace InformationTheory

private lemma isProbabilityMeasure_trim {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (μ : @Measure α m₀) [IsProbabilityMeasure μ] :
    @IsProbabilityMeasure α m (μ.trim hm) :=
  ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ m), measure_univ]⟩

private lemma integrable_and_integrable_exp_of_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ ∧ Integrable (fun x ↦ exp (f x)) μ :=
  ⟨.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC),
    .of_bound hf.exp.aestronglyMeasurable (exp C) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (le_of_abs_le (hC x)))⟩

/-! ### Sub-σ-algebra monotonicity and variational characterizations -/

section SubSigmaVariational

variable {α : Type*} {m₀ : MeasurableSpace α}

/-- **Sub-σ-algebra monotonicity** of relative entropy for `m₁ ≤ m₂ ≤ m₀` and finite `ν, μ`. -/
theorem klDiv_trim_mono {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    (ν μ : @Measure α m₀) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    klDiv (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂)) ≤
      klDiv (ν.trim hm₂) (μ.trim hm₂) := by
  rw [← trim_trim (μ := ν) (hm₁₂ := hm₁₂) (hm₂ := hm₂),
    ← trim_trim (μ := μ) (hm₁₂ := hm₁₂) (hm₂ := hm₂)]
  exact @klDiv_trim_le α m₁ m₂ (ν.trim hm₂) (μ.trim hm₂) (isFiniteMeasure_trim hm₂)
    (isFiniteMeasure_trim hm₂) hm₁₂

/-- **Mass-corrected sub-σ-algebra variational formula** for finite measures `ν, μ` on `m₀`. -/
theorem klDiv_trim_eq_iSup_bounded_measurable {m : MeasurableSpace α} (hm : m ≤ m₀)
    (ν μ : @Measure α m₀) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    klDiv (ν.trim hm) (μ.trim hm) =
      ⨆ (f : α → ℝ) (_ : @Measurable α ℝ m _ f) (_ : ∃ C, ∀ x, |f x| ≤ C),
        ENNReal.ofReal (∫ x, f x ∂ν - ∫ x, (exp (f x) - 1) ∂μ) := by
  have hν := isFiniteMeasure_trim (μ := ν) hm; have hμ := isFiniteMeasure_trim (μ := μ) hm
  rw [@TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one α m (ν.trim hm) (μ.trim hm) hν hμ]
  refine iSup_congr fun f ↦ iSup_congr fun hf ↦ iSup_congr fun _ ↦ ?_
  have he : @StronglyMeasurable α ℝ _ m (fun x ↦ exp (f x) - 1) :=
    ((measurable_exp.comp hf).sub measurable_const).stronglyMeasurable
  rw [integral_trim (μ := ν) hm hf.stronglyMeasurable, integral_trim (μ := μ) hm he]

/-- **Donsker–Varadhan sub-σ-algebra variational formula** for probability measures on `m₀`. -/
theorem klDiv_trim_eq_iSup_integral_sub_log_integral_exp {m : MeasurableSpace α} (hm : m ≤ m₀)
    (ν μ : @Measure α m₀) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    klDiv (ν.trim hm) (μ.trim hm) =
      ⨆ (f : α → ℝ) (_ : @Measurable α ℝ m _ f) (_ : ∃ C, ∀ x, |f x| ≤ C),
        ENNReal.ofReal (∫ x, f x ∂ν - log (∫ x, exp (f x) ∂μ)) := by
  have hν := isProbabilityMeasure_trim hm ν; have hμ := isProbabilityMeasure_trim hm μ
  rw [@TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp α m (ν.trim hm) (μ.trim hm) hν hμ]
  refine iSup_congr fun f ↦ iSup_congr fun hf ↦ iSup_congr fun _ ↦ ?_
  have he : @StronglyMeasurable α ℝ _ m (fun x ↦ exp (f x)) :=
    (measurable_exp.comp hf).stronglyMeasurable
  rw [integral_trim (μ := ν) hm hf.stronglyMeasurable, integral_trim (μ := μ) hm he]

end SubSigmaVariational

section FullVariational

private lemma finiteRange_bound {α : Type*} {f : α → ℝ} (hfin : (Set.range f).Finite) :
    ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  by_cases hne : hfin.toFinset.Nonempty
  · exact ⟨hfin.toFinset.sup' hne (fun y ↦ |y|), fun x ↦
      Finset.le_sup' (fun y ↦ |y|) (hfin.mem_toFinset.mpr ⟨x, rfl⟩)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, fun x ↦ by simpa [hne] using hfin.mem_toFinset.mpr ⟨x, rfl⟩⟩

private lemma hasCompactSupport_bound {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) (hcomp : HasCompactSupport f) : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _

variable {α : Type*} [MeasurableSpace α]

private lemma simpleFunc_bound (s : SimpleFunc α ℝ) : ∃ C : ℝ, ∀ x, |s x| ≤ C :=
  finiteRange_bound s.finite_range

private lemma variational_obj_sub_le_of_l1 {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ} (hgB : ∀ x, g x ≤ B)
    (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    (∫ x, f x ∂ν - ∫ x, (exp (f x) - 1) ∂μ) - (∫ x, g x ∂ν - ∫ x, (exp (g x) - 1) ∂μ) ≤
      (1 + exp B) * ∫ x, |f x - g x| ∂(ν + μ) := by
  obtain ⟨Cf, hCf⟩ := hf_bdd; obtain ⟨Cg, hCg⟩ := hg_bdd
  obtain ⟨hf_int, -⟩ := integrable_and_integrable_exp_of_bound ν hf hCf
  obtain ⟨hg_int, -⟩ := integrable_and_integrable_exp_of_bound ν hg hCg
  obtain ⟨-, hef_int⟩ := integrable_and_integrable_exp_of_bound μ hf hCf
  obtain ⟨-, heg_int⟩ := integrable_and_integrable_exp_of_bound μ hg hCg
  have hD : Integrable (fun x ↦ |f x - g x|) (ν + μ) :=
    ((integrable_and_integrable_exp_of_bound (ν + μ) hf hCf).1.sub
      (integrable_and_integrable_exp_of_bound (ν + μ) hg hCg).1).abs
  obtain ⟨hDν, hDμ⟩ := integrable_add_measure.mp hD
  rw [integral_add_measure hDν hDμ]
  have h1 : ∫ x, f x ∂ν - ∫ x, g x ∂ν ≤ ∫ x, |f x - g x| ∂ν := by
    rw [← integral_sub hf_int hg_int]
    exact integral_mono (hf_int.sub hg_int) hDν fun x ↦ le_abs_self _
  have h2 : ∫ x, (exp (g x) - 1) ∂μ - ∫ x, (exp (f x) - 1) ∂μ ≤
      exp B * ∫ x, |f x - g x| ∂μ := by
    have hg1 : Integrable (fun x ↦ exp (g x) - 1) μ := heg_int.sub (integrable_const 1)
    have hf1 : Integrable (fun x ↦ exp (f x) - 1) μ := hef_int.sub (integrable_const 1)
    rw [← integral_sub hg1 hf1, ← integral_const_mul]
    refine integral_mono (hg1.sub hf1) (hDμ.const_mul (exp B)) fun x ↦ ?_
    have hstep := mul_le_mul_of_nonneg_left (add_one_le_exp (f x - g x)) (exp_pos (g x)).le
    rw [exp_sub, mul_div_cancel₀ _ (exp_pos (g x)).ne'] at hstep
    have heB : exp (g x) ≤ exp B := exp_le_exp.mpr (hgB x)
    have hle_abs : g x - f x ≤ |f x - g x| := by
      simpa [abs_sub_comm] using le_abs_self (g x - f x)
    simp only [sub_sub_sub_cancel_right]
    nlinarith [exp_pos (g x), abs_nonneg (f x - g x)]
  nlinarith [exp_pos B, integral_nonneg (μ := ν) fun x ↦ abs_nonneg (f x - g x),
    integral_nonneg (μ := μ) fun x ↦ abs_nonneg (f x - g x)]

private lemma klDiv_le_iSup_of_approx {ι : Type*} (ν μ : Measure α) (φ : ι → α → ℝ)
    (hφm : ∀ i, Measurable (φ i)) (hφb : ∀ i, ∃ C, ∀ x, |φ i x| ≤ C)
    (happrox : ∀ (f : α → ℝ), Measurable f → ∀ C : ℝ, (∀ x, |f x| ≤ C) → ∀ ε : ℝ, 0 < ε →
      ∃ i, (∫ x, f x ∂ν - ∫ x, (exp (f x) - 1) ∂μ) - ε ≤
        ∫ x, φ i x ∂ν - ∫ x, (exp (φ i x) - 1) ∂μ)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    klDiv ν μ = ⨆ i, ENNReal.ofReal (∫ x, φ i x ∂ν - ∫ x, (exp (φ i x) - 1) ∂μ) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
    refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦
      ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨i, hi⟩ := happrox f hf C hC (ε : ℝ) (NNReal.coe_pos.mpr hε)
    calc ENNReal.ofReal (∫ x, f x ∂ν - ∫ x, (exp (f x) - 1) ∂μ)
        ≤ ENNReal.ofReal ((∫ x, φ i x ∂ν - ∫ x, (exp (φ i x) - 1) ∂μ) + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (∫ x, φ i x ∂ν - ∫ x, (exp (φ i x) - 1) ∂μ) + ε := by
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_add_le
      _ ≤ _ := by
          gcongr
          exact le_iSup
            (fun j ↦ ENNReal.ofReal (∫ x, φ j x ∂ν - ∫ x, (exp (φ j x) - 1) ∂μ)) i
  · obtain ⟨C, hC⟩ := hφb i
    exact TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv
      (integrable_and_integrable_exp_of_bound ν (hφm i) hC).1
      (integrable_and_integrable_exp_of_bound μ (hφm i) hC).2

/-- **Mass-corrected simple-function variational formula** for finite measures. -/
theorem klDiv_eq_iSup_simpleFunc_integral_sub_integral_exp_sub_one (ν μ : Measure α)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    klDiv ν μ =
      ⨆ s : SimpleFunc α ℝ, ENNReal.ofReal (∫ x, s x ∂ν - ∫ x, (exp (s x) - 1) ∂μ) := by
  refine klDiv_le_iSup_of_approx ν μ (fun s : SimpleFunc α ℝ ↦ (s : α → ℝ))
    (fun s ↦ s.measurable) simpleFunc_bound fun f hf C hC ε hε ↦ ?_
  let B : ℝ := 2 * |C|
  have hden : 0 < 1 + exp B := by positivity
  have hf_int := (integrable_and_integrable_exp_of_bound (ν + μ) hf hC).1
  let s := SimpleFunc.approxOn f hf (range f ∪ {0}) 0 (by simp)
  obtain ⟨n, hn⟩ := ((tendsto_integral_norm_approxOn_sub (μ := ν + μ) hf hf_int).eventually
    (gt_mem_nhds (div_pos hε hden))).exists
  refine ⟨s n, ?_⟩
  have hs_bdd : ∀ x, |s n x| ≤ B := fun x ↦ by
    have hle := SimpleFunc.norm_approxOn_zero_le hf (s := range f ∪ {0}) (by simp) x n
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hle
    linarith [(hC x).trans (le_abs_self C)]
  have hvar := variational_obj_sub_le_of_l1 (ν := ν) (μ := μ) hf (s n).measurable (B := B)
    (fun x ↦ le_of_abs_le (hs_bdd x)) ⟨C, hC⟩ ⟨B, hs_bdd⟩
  have hint_eq : ∫ x, |f x - s n x| ∂(ν + μ) = ∫ x, ‖s n x - f x‖ ∂(ν + μ) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Real.norm_eq_abs, abs_sub_comm])
  have hε_bound : (1 + exp B) * ∫ x, |f x - s n x| ∂(ν + μ) ≤ ε :=
    hint_eq ▸ (mul_le_mul_of_nonneg_left hn.le hden.le).trans_eq (mul_div_cancel₀ _ hden.ne')
  linarith

private lemma integral_sub_integral_exp_sub_one_le_dv {ν μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hef : Integrable (fun x ↦ exp (f x)) μ) :
    ∫ x, f x ∂ν - ∫ x, (exp (f x) - 1) ∂μ ≤ ∫ x, f x ∂ν - log (∫ x, exp (f x) ∂μ) := by
  rw [integral_sub hef (integrable_const 1)]
  have hlog := log_le_sub_one_of_pos (integral_exp_pos hef)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith

/-- **Donsker–Varadhan simple-function variational formula** for probability measures. -/
theorem klDiv_eq_iSup_simpleFunc_integral_sub_log_integral_exp (ν μ : Measure α)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    klDiv ν μ =
      ⨆ s : SimpleFunc α ℝ, ENNReal.ofReal (∫ x, s x ∂ν - log (∫ x, exp (s x) ∂μ)) := by
  refine le_antisymm ?_ (iSup_le fun s ↦ ?_)
  · rw [klDiv_eq_iSup_simpleFunc_integral_sub_integral_exp_sub_one]
    exact iSup_mono fun s ↦ ENNReal.ofReal_le_ofReal <| integral_sub_integral_exp_sub_one_le_dv
      (integrable_and_integrable_exp_of_bound μ s.measurable (simpleFunc_bound s).choose_spec).2
  · obtain ⟨C, hC⟩ := simpleFunc_bound s
    exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (integrable_and_integrable_exp_of_bound ν s.measurable hC).1
      (integrable_and_integrable_exp_of_bound μ s.measurable hC).2

/-- **Finite-range measurable variational formula** for probability measures. -/
theorem klDiv_eq_iSup_finiteRange_integral_sub_log_integral_exp (ν μ : Measure α)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    klDiv ν μ =
      ⨆ (f : α → ℝ) (_ : Measurable f) (_ : (Set.range f).Finite),
        ENNReal.ofReal (∫ x, f x ∂ν - log (∫ x, exp (f x) ∂μ)) := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ iSup_le fun hfin ↦ ?_)
  · rw [klDiv_eq_iSup_simpleFunc_integral_sub_log_integral_exp]
    exact iSup_le fun s ↦
      le_iSup₂_of_le (s : α → ℝ) s.measurable (le_iSup_of_le s.finite_range le_rfl)
  · obtain ⟨C, hC⟩ := finiteRange_bound hfin
    exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (integrable_and_integrable_exp_of_bound ν hf hC).1
      (integrable_and_integrable_exp_of_bound μ hf hC).2

/-- **Mass-corrected `L¹` variational formula** over `f ∈ L¹(ν)` with `exp ∘ f ∈ L¹(μ)`. -/
theorem klDiv_eq_iSup_integrable_integral_sub_integral_exp_sub_one (ν μ : Measure α)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    klDiv ν μ =
      ⨆ (f : α → ℝ) (_ : Integrable f ν) (_ : Integrable (fun x ↦ exp (f x)) μ),
        ENNReal.ofReal (∫ x, f x ∂ν - ∫ x, (exp (f x) - 1) ∂μ) := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ iSup_le fun hef ↦
    TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv hf hef)
  rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  exact iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦
    le_iSup₂_of_le f (integrable_and_integrable_exp_of_bound ν hf hC).1
      (le_iSup_of_le (integrable_and_integrable_exp_of_bound μ hf hC).2 le_rfl)

/-- **Donsker–Varadhan `L¹` variational formula** over `f ∈ L¹(ν)` with `exp ∘ f ∈ L¹(μ)`. -/
theorem klDiv_eq_iSup_integrable_integral_sub_log_integral_exp (ν μ : Measure α)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    klDiv ν μ =
      ⨆ (f : α → ℝ) (_ : Integrable f ν) (_ : Integrable (fun x ↦ exp (f x)) μ),
        ENNReal.ofReal (∫ x, f x ∂ν - log (∫ x, exp (f x) ∂μ)) := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ iSup_le fun hef ↦
    TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hef)
  rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
  exact iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦
    le_iSup₂_of_le f (integrable_and_integrable_exp_of_bound ν hf hC).1
      (le_iSup_of_le (integrable_and_integrable_exp_of_bound μ hf hC).2 le_rfl)

section CompactSupport

variable [TopologicalSpace α] [R1Space α] [WeaklyLocallyCompactSpace α]
  [BorelSpace α]

/-- **Mass-corrected `C_c` variational formula** on a locally compact regular normal Borel space. -/
theorem klDiv_eq_iSup_hasCompactSupport_integral_sub_integral_exp_sub_one (ν μ : Measure α)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] [(ν + μ).Regular] :
    klDiv ν μ =
      ⨆ (f : α → ℝ) (_ : Continuous f) (_ : HasCompactSupport f),
        ENNReal.ofReal (∫ x, f x ∂ν - ∫ x, (exp (f x) - 1) ∂μ) := by
  let ι := {g : α → ℝ // Continuous g ∧ HasCompactSupport g}
  have heq : klDiv ν μ =
      ⨆ g : ι, ENNReal.ofReal (∫ x, g.val x ∂ν - ∫ x, (exp (g.val x) - 1) ∂μ) := by
    refine klDiv_le_iSup_of_approx (ι := ι) ν μ (fun g ↦ g.val) (fun g ↦ g.property.1.measurable)
      (fun g ↦ hasCompactSupport_bound g.property.1 g.property.2) fun f hf C hC ε hε ↦ ?_
    let B : ℝ := |C|; have hB0 : 0 ≤ B := abs_nonneg C; have hden : 0 < 1 + exp B := by positivity
    have hf_int := (integrable_and_integrable_exp_of_bound (ν + μ) hf hC).1
    obtain ⟨g₀, hg₀_supp, hg₀_int, hg₀_cont, hg₀_mem⟩ :=
      hf_int.exists_hasCompactSupport_integral_sub_le (div_pos hε hden)
    let g : α → ℝ := fun x ↦ max (-B) (min (g₀ x) B)
    have hg_cont : Continuous g := continuous_const.max (hg₀_cont.min continuous_const)
    have hg_supp : HasCompactSupport g := hg₀_supp.mono fun x hx ↦ by
      contrapose hx; rw [Function.mem_support, not_not] at hx ⊢
      simp [g, hx, min_eq_left hB0, max_eq_right (neg_nonpos.mpr hB0)]
    have hg_bdd : ∀ x, |g x| ≤ B := fun x ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hB0) (min_le_right _ _)⟩
    have hfg_dist : ∀ x, |f x - g x| ≤ |f x - g₀ x| := fun x ↦ by
      have hfx := abs_le.mp ((hC x).trans (le_abs_self C))
      have hclamp : max (-B) (min (f x) B) = f x := by rw [min_eq_left hfx.2, max_eq_right hfx.1]
      calc |f x - g x| = |max (-B) (min (f x) B) - max (-B) (min (g₀ x) B)| := by rw [hclamp]
        _ ≤ max |-B - -B| |min (f x) B - min (g₀ x) B| := abs_max_sub_max_le_max _ _ _ _
        _ ≤ max |f x - g₀ x| |B - B| := by simpa using abs_min_sub_min_le_max (f x) B (g₀ x) B
        _ = |f x - g₀ x| := by simp
    have hvar := variational_obj_sub_le_of_l1 (ν := ν) (μ := μ) hf hg_cont.measurable (B := B)
      (fun x ↦ le_of_abs_le (hg_bdd x)) ⟨C, hC⟩ ⟨B, hg_bdd⟩
    have hint_le : ∫ x, |f x - g x| ∂(ν + μ) ≤ ε / (1 + exp B) :=
      (integral_mono ((hf_int.sub (integrable_and_integrable_exp_of_bound (ν + μ)
        hg_cont.measurable hg_bdd).1).abs) (hf_int.sub hg₀_mem).norm hfg_dist).trans
        (by simpa [Real.norm_eq_abs] using hg₀_int)
    have hstep : (1 + exp B) * ∫ x, |f x - g x| ∂(ν + μ) ≤ ε :=
      (mul_le_mul_of_nonneg_left hint_le hden.le).trans_eq (mul_div_cancel₀ _ hden.ne')
    exact ⟨⟨g, hg_cont, hg_supp⟩, by linarith⟩
  rw [heq]
  exact le_antisymm (iSup_le fun ⟨g, hg1, hg2⟩ ↦ le_iSup₂_of_le g hg1 (le_iSup_of_le hg2 le_rfl))
    (iSup₂_le fun g hg1 ↦ iSup_le fun hg2 ↦
      le_iSup (fun h : ι ↦ ENNReal.ofReal (∫ x, h.val x ∂ν - ∫ x, (exp (h.val x) - 1) ∂μ))
        ⟨g, hg1, hg2⟩)

/-- **Donsker–Varadhan `C_c` variational formula** on a locally compact regular normal Borel
space. -/
theorem klDiv_eq_iSup_hasCompactSupport_integral_sub_log_integral_exp (ν μ : Measure α)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [(ν + μ).Regular] :
    klDiv ν μ =
      ⨆ (f : α → ℝ) (_ : Continuous f) (_ : HasCompactSupport f),
        ENNReal.ofReal (∫ x, f x ∂ν - log (∫ x, exp (f x) ∂μ)) := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ iSup_le fun hcomp ↦ ?_)
  · rw [klDiv_eq_iSup_hasCompactSupport_integral_sub_integral_exp_sub_one]
    exact iSup₂_mono fun f hf ↦ iSup_mono fun hcomp ↦ ENNReal.ofReal_le_ofReal <|
      integral_sub_integral_exp_sub_one_le_dv (integrable_and_integrable_exp_of_bound μ
        hf.measurable (hasCompactSupport_bound hf hcomp).choose_spec).2
  · obtain ⟨C, hC⟩ := hasCompactSupport_bound hf hcomp
    exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (integrable_and_integrable_exp_of_bound ν hf.measurable hC).1
      (integrable_and_integrable_exp_of_bound μ hf.measurable hC).2

end CompactSupport

end FullVariational

private lemma klDiv_trim_eq_iSup_simpleFunc {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (ν μ : @Measure α m₀) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    klDiv (ν.trim hm) (μ.trim hm) =
      ⨆ s : @SimpleFunc α m ℝ, ENNReal.ofReal (∫ x, s x ∂ν - ∫ x, (exp (s x) - 1) ∂μ) := by
  have hν := isFiniteMeasure_trim (μ := ν) hm; have hμ := isFiniteMeasure_trim (μ := μ) hm
  rw [@klDiv_eq_iSup_simpleFunc_integral_sub_integral_exp_sub_one α m (ν.trim hm) (μ.trim hm) hν hμ]
  refine iSup_congr fun s ↦ ?_
  have hs := (@SimpleFunc.measurable α ℝ m _ s).stronglyMeasurable
  have he : @StronglyMeasurable α ℝ _ m (fun x ↦ exp (s x) - 1) :=
    ((measurable_exp.comp (@SimpleFunc.measurable α ℝ m _ s)).sub
      measurable_const).stronglyMeasurable
  rw [integral_trim (μ := ν) hm hs, integral_trim (μ := μ) hm he]

/-! ### Conditional measure relative entropy bound -/

section ConditionalMeasure

variable {α : Type*} [MeasurableSpace α]

private lemma llr_cond_ae_eq {ν μ : Measure α} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {A : Set α} (hA : MeasurableSet A) (hνA : ν A ≠ 0) (hνμ : ν ≪ μ) :
    llr (ν[|A]) μ =ᵐ[ν[|A]] fun x ↦ -log (ν.real A) + llr ν μ x := by
  have hac : ν[|A] ≪ μ := cond_absolutelyContinuous.trans hνμ
  have hsmul : (ν[|A]).rnDeriv μ =ᵐ[μ] (ν A)⁻¹ • (ν.restrict A).rnDeriv μ := by
    simpa [ProbabilityTheory.cond] using
      Measure.rnDeriv_smul_left_of_ne_top (ν.restrict A) μ (ENNReal.inv_ne_top.mpr hνA)
  filter_upwards [ae_cond_mem hA, hac.ae_le hsmul, hac.ae_le (Measure.rnDeriv_restrict ν μ hA),
    cond_absolutelyContinuous.ae_le (Measure.rnDeriv_pos hνμ),
    hac.ae_le (Measure.rnDeriv_lt_top ν μ)] with x hxA hx_smul hx_rest hx_pos hx_top
  have hrn_eq : ((ν[|A]).rnDeriv μ x).toReal = (ν.real A)⁻¹ * (ν.rnDeriv μ x).toReal := by
    rw [hx_smul, Pi.smul_apply, smul_eq_mul, hx_rest, Set.indicator_of_mem hxA,
      ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
  change log ((ν[|A]).rnDeriv μ x).toReal = -log (ν.real A) + log (ν.rnDeriv μ x).toReal
  have hνA_ne : (ν.real A)⁻¹ ≠ 0 := inv_ne_zero (ENNReal.toReal_pos hνA (measure_ne_top ν A)).ne'
  rw [hrn_eq, log_mul hνA_ne (ENNReal.toReal_pos hx_pos.ne' hx_top.ne).ne', log_inv]

/-- Conditioning `ν` on a measurable event `A` with `ν A ≠ 0` preserves `klDiv · μ ≠ ∞`. -/
theorem klDiv_cond_ne_top {ν μ : Measure α} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {A : Set α} (hA : MeasurableSet A) (hνA : ν A ≠ 0) (hfin : klDiv ν μ ≠ ∞) :
    klDiv (ν[|A]) μ ≠ ∞ := by
  obtain ⟨hνμ, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hprob := cond_isProbabilityMeasure (μ := ν) hνA
  refine klDiv_ne_top_iff.mpr ⟨cond_absolutelyContinuous.trans hνμ, ?_⟩
  rw [integrable_congr (llr_cond_ae_eq hA hνA hνμ)]
  exact (integrable_const _).add ((hllr.integrableOn (s := A)).smul_measure
    (ENNReal.inv_ne_top.mpr hνA))

/-- **Exact conditional relative entropy identity**:
`(klDiv (ν[|A]) μ).toReal = -log (ν.real A) + (ν.real A)⁻¹ * ∫ x in A, llr ν μ x ∂ν`. -/
theorem toReal_klDiv_cond {ν μ : Measure α} [IsFiniteMeasure ν] [IsProbabilityMeasure μ]
    {A : Set α} (hA : MeasurableSet A) (hνA : ν A ≠ 0) (hfin : klDiv ν μ ≠ ∞) :
    (klDiv (ν[|A]) μ).toReal = -log (ν.real A) + (ν.real A)⁻¹ * ∫ x in A, llr ν μ x ∂ν := by
  obtain ⟨hνμ, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hprob := cond_isProbabilityMeasure (μ := ν) hνA
  have h_on : Integrable (llr ν μ) (ν[|A]) :=
    (hllr.integrableOn (s := A)).smul_measure (ENNReal.inv_ne_top.mpr hνA)
  rw [toReal_klDiv_of_measure_eq (cond_absolutelyContinuous.trans hνμ) (by simp),
    integral_congr_ae (llr_cond_ae_eq hA hνA hνμ), integral_add (integrable_const _) h_on,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  congr 1; simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]; rfl

/-- **Conditional relative entropy upper bound** `(3.3)`. -/
theorem toReal_klDiv_cond_le {ν μ : Measure α} [IsFiniteMeasure ν] [IsProbabilityMeasure μ]
    {A : Set α} (hA : MeasurableSet A) (hνA : ν A ≠ 0) (hfin : klDiv ν μ ≠ ∞) :
    (klDiv (ν[|A]) μ).toReal ≤
      -log (ν.real A) + (ν.real A)⁻¹ * (klDiv ν μ).toReal + 1 - μ.real A / ν.real A := by
  obtain ⟨hνμ, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hsplit : (klDiv ν μ).toReal =
      ∫ x in A, klFun (ν.rnDeriv μ x).toReal ∂μ + ∫ x in Aᶜ, klFun (ν.rnDeriv μ x).toReal ∂μ := by
    rw [toReal_klDiv_eq_integral_klFun hνμ,
      integral_add_compl hA ((integrable_klFun_rnDeriv_iff hνμ).mpr hllr)]
  have hcompl_nonneg : 0 ≤ ∫ x in Aᶜ, klFun (ν.rnDeriv μ x).toReal ∂μ :=
    setIntegral_nonneg hA.compl fun _ _ ↦ klFun_nonneg ENNReal.toReal_nonneg
  have hset_eq : ∫ x in A, klFun (ν.rnDeriv μ x).toReal ∂μ =
      (∫ x in A, llr ν μ x ∂ν) + μ.real A - ν.real A := by
    have hfun : (fun x ↦ klFun (ν.rnDeriv μ x).toReal) =
        fun x ↦ (ν.rnDeriv μ x).toReal * log (ν.rnDeriv μ x).toReal +
          (1 - (ν.rnDeriv μ x).toReal) := by ext x; rw [klFun_apply]; ring
    have h1r : IntegrableOn (fun x ↦ (1 : ℝ) - (ν.rnDeriv μ x).toReal) A μ :=
      ((integrable_const (1 : ℝ)).sub Measure.integrable_toReal_rnDeriv).integrableOn
    rw [hfun, integral_add (((integrable_rnDeriv_mul_log_iff hνμ).mpr hllr).integrableOn) h1r,
      integral_sub (integrable_const 1).integrableOn Measure.integrable_toReal_rnDeriv.integrableOn,
      setIntegral_toReal_rnDeriv_mul hνμ hA, Measure.setIntegral_toReal_rnDeriv hνμ A,
      integral_const]
    simp only [llr_def, Measure.real, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
      smul_eq_mul, mul_one]; ring
  have hset_le : ∫ x in A, llr ν μ x ∂ν ≤ (klDiv ν μ).toReal + ν.real A - μ.real A := by linarith
  have hνA_pos : 0 < ν.real A := ENNReal.toReal_pos hνA (measure_ne_top ν A)
  have hmul := mul_le_mul_of_nonneg_left hset_le (inv_nonneg.mpr hνA_pos.le)
  rw [toReal_klDiv_cond hA hνA hfin]
  have hcalc : (ν.real A)⁻¹ * ((klDiv ν μ).toReal + ν.real A - μ.real A) =
      (ν.real A)⁻¹ * (klDiv ν μ).toReal + 1 - μ.real A / ν.real A := by field_simp [hνA_pos.ne']
  linarith

end ConditionalMeasure

/-! ### Fiber projection and conditional expectation density -/

section FiberProjection

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Fiber projection identity**: `klDiv (ν.map θ) (μ.map θ) = klDiv (ν.trim hθ.comap_le)
(μ.trim hθ.comap_le)` for finite measures `ν, μ` and measurable `θ : α → β`. -/
theorem klDiv_map_eq_klDiv_trim_comap (ν μ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {θ : α → β} (hθ : Measurable θ) :
    klDiv (ν.map θ) (μ.map θ) = klDiv (ν.trim hθ.comap_le) (μ.trim hθ.comap_le) := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one,
      klDiv_trim_eq_iSup_bounded_measurable hθ.comap_le]
    refine iSup₂_le fun g hg ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
    have hgθ_m : @Measurable α ℝ (‹MeasurableSpace β›.comap θ) _ (g ∘ θ) :=
      hg.comp (@Measurable.of_comap_le α β _ ‹MeasurableSpace β› θ le_rfl)
    rw [integral_map hθ.aemeasurable hg.aestronglyMeasurable,
      integral_map hθ.aemeasurable (hg.exp.sub_const 1).aestronglyMeasurable]
    exact le_iSup₂_of_le (g ∘ θ) hgθ_m (le_iSup_of_le ⟨C, fun x ↦ hC (θ x)⟩ le_rfl)
  · rw [klDiv_trim_eq_iSup_simpleFunc hθ.comap_le]
    refine iSup_le fun s ↦ ?_
    classical
    let rg : Finset ℝ := @SimpleFunc.range α ℝ (‹MeasurableSpace β›.comap θ) s
    let n : ℕ := rg.card
    let e := rg.equivFin
    let v : Fin n → ℝ := fun i ↦ (e.symm i : ℝ)
    choose t ht_meas ht_pre using fun i : Fin n ↦
      @SimpleFunc.measurableSet_fiber α ℝ (‹MeasurableSpace β›.comap θ) s (v i)
    let u : Fin n → Set β := disjointed t
    have hu_meas : ∀ i : Fin n, MeasurableSet (u i) := fun i ↦
      disjointedRec (p := MeasurableSet) (fun _ j ht' ↦ ht'.diff (ht_meas j)) (ht_meas i)
    have hu_pre : ∀ i : Fin n, θ ⁻¹' (u i) = s ⁻¹' {v i} := fun i ↦ by
      ext x
      have hx_iff : ∀ k : Fin n, θ x ∈ t k ↔ s x = v k := fun k ↦ by
        simpa [mem_preimage, mem_singleton_iff] using Set.ext_iff.mp (ht_pre k) x
      simp only [mem_preimage, u, disjointed_eq_inter_compl, mem_inter_iff, mem_iInter,
        mem_compl_iff, hx_iff, mem_singleton_iff]
      refine ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, fun j hj hxj ↦
        hj.ne (e.symm.injective (Subtype.ext (hxj.symm.trans hx)))⟩⟩
    let g : β → ℝ := fun y ↦ ∑ i : Fin n, (u i).indicator (fun _ ↦ v i) y
    have hg_meas : Measurable g :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hu_meas i)
    have hg_comp : ∀ x, g (θ x) = s x := fun x ↦ by
      have hx_mem : s x ∈ rg := @SimpleFunc.mem_range_self α ℝ (‹MeasurableSpace β›.comap θ) s x
      let i : Fin n := e ⟨s x, hx_mem⟩
      have hvi : v i = s x := congrArg Subtype.val (e.symm_apply_apply ⟨s x, hx_mem⟩)
      have hxu : θ x ∈ u i := by
        rw [← mem_preimage, hu_pre i, mem_preimage, mem_singleton_iff, hvi]
      dsimp only [g]
      rw [Finset.sum_eq_single i]
      · simp [hxu, hvi]
      · intro j _ hji
        simp [show θ x ∉ u j from fun hxj ↦ (disjoint_disjointed t hji).le_bot ⟨hxj, hxu⟩]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    obtain ⟨Cg, hCg⟩ : ∃ C : ℝ, ∀ y, |g y| ≤ C :=
      ⟨∑ i : Fin n, |v i|, fun y ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ by by_cases hy : y ∈ u i <;> simp [hy]⟩
    have h_int_ν : ∫ x, s x ∂ν = ∫ y, g y ∂(ν.map θ) := by
      rw [integral_map hθ.aemeasurable hg_meas.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (hg_comp x).symm)
    have h_int_μ : ∫ x, (exp (s x) - 1) ∂μ = ∫ y, (exp (g y) - 1) ∂(μ.map θ) := by
      rw [integral_map hθ.aemeasurable (hg_meas.exp.sub_const 1).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hg_comp x])
    rw [h_int_ν, h_int_μ]
    exact TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv
      (integrable_and_integrable_exp_of_bound (ν.map θ) hg_meas hCg).1
      (integrable_and_integrable_exp_of_bound (μ.map θ) hg_meas hCg).2

/-- **Variational fiber-projection identity** for finite measures when `lam ≪ μ.map θ`. -/
theorem klDiv_map_eq_iInf_fitLaw {μ : Measure α} {lam : Measure β} [IsFiniteMeasure μ]
    [IsFiniteMeasure lam] {θ : α → β} (hθ : Measurable θ) (hlam : lam ≪ μ.map θ) :
    klDiv lam (μ.map θ) = ⨅ ν : {ν : Measure α // ν.map θ = lam}, klDiv ν.val μ := by
  refine le_antisymm (le_iInf fun ⟨ν, hν⟩ ↦ ?_) ?_
  · have hfin : IsFiniteMeasure ν := ⟨by
      rw [← Set.preimage_univ (f := θ), ← Measure.map_apply hθ .univ, hν]
      exact measure_lt_top lam _⟩
    exact (congrArg (klDiv · (μ.map θ)) hν).symm.trans_le (klDiv_map_le ν μ hθ)
  · exact iInf_le_of_le ⟨μ.fitLaw θ lam, Measure.map_fitLaw_of_absolutelyContinuous hθ hlam⟩
      (TauCeti.klDiv_fitLaw hθ hlam).le

/-- **Variational fiber-projection identity for probability measures** when `lam ≪ μ.map θ`. -/
theorem klDiv_map_eq_iInf_probabilityMeasure_fitLaw {μ : Measure α} {lam : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure lam] {θ : α → β} (hθ : Measurable θ)
    (hlam : lam ≪ μ.map θ) :
    klDiv lam (μ.map θ) =
      ⨅ ν : {ν : ProbabilityMeasure α // (ν : Measure α).map θ = lam},
        klDiv (ν : Measure α) μ := by
  have hfit_map : (μ.fitLaw θ lam).map θ = lam :=
    Measure.map_fitLaw_of_absolutelyContinuous hθ hlam
  have hfit_prob : IsProbabilityMeasure (μ.fitLaw θ lam) :=
    ⟨by rw [← Set.preimage_univ (f := θ), ← Measure.map_apply hθ .univ, hfit_map, measure_univ]⟩
  refine le_antisymm (le_iInf fun ⟨ν, hν⟩ ↦ ?_)
    (iInf_le_of_le ⟨⟨μ.fitLaw θ lam, hfit_prob⟩, hfit_map⟩ (TauCeti.klDiv_fitLaw hθ hlam).le)
  exact (congrArg (klDiv · (μ.map θ)) hν).symm.trans_le (klDiv_map_le (ν : Measure α) μ hθ)

/-- **Conditional Lebesgue expectation representation of `Measure.fitLaw`**. -/
theorem fitLaw_eq_withDensity_condLExp_of_ac {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {θ : α → β} (hθ : Measurable θ) (hνμ : ν ≪ μ)
    {lam : Measure β} (hν : ν.map θ = lam) :
    μ.fitLaw θ lam = μ.withDensity (μ⁻[ν.rnDeriv μ | ‹MeasurableSpace β›.comap θ]) := by
  rw [Measure.fitLaw_def, ← hν]; exact withDensity_congr_ae (MeasureTheory.rnDeriv_map hνμ hθ)

/-- **Conditional expectation representation of `Measure.fitLaw`**. -/
theorem fitLaw_eq_withDensity_condExp_of_ac {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {θ : α → β} (hθ : Measurable θ) (hνμ : ν ≪ μ)
    {lam : Measure β} (hν : ν.map θ = lam) :
    μ.fitLaw θ lam =
      μ.withDensity (fun x ↦ ENNReal.ofReal
        (μ[fun a ↦ (ν.rnDeriv μ a).toReal | ‹MeasurableSpace β›.comap θ] x)) := by
  rw [Measure.fitLaw_def, ← hν]
  refine withDensity_congr_ae ?_
  filter_upwards [toReal_rnDeriv_map hνμ hθ,
    ae_of_ae_map hθ.aemeasurable (Measure.rnDeriv_lt_top (ν.map θ) (μ.map θ))] with a ha htop
  rw [← ha, ENNReal.ofReal_toReal htop.ne]

/-- **Non-attainment witness without absolute continuity** on `Bool`. -/
theorem exists_bool_map_not_attained_of_not_ac :
    ∃ (θ : Bool → Bool) (μ lam : Measure Bool),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure lam ∧ ¬ (lam ≪ μ.map θ) ∧
        klDiv lam (μ.map θ) = ∞ ∧ (μ.fitLaw θ lam).map θ ≠ lam ∧
        ¬ ∃ ν : Measure Bool, ν.map θ = lam := by
  let θ : Bool → Bool := fun _ ↦ false
  let μ : Measure Bool := Measure.dirac false
  let lam : Measure Bool := Measure.dirac true
  have hθ : Measurable θ := fun _ _ ↦ trivial
  have hnot_ac : ¬ (lam ≪ μ.map θ) := fun hac ↦ by
    have h1 : lam {true} = 0 := hac (by rw [Measure.map_dirac' hθ false]; simp)
    simp [lam] at h1
  have hno_pre : ∀ κ : Measure Bool, κ.map θ ≠ lam := fun κ heq ↦ by
    have h0 : κ.map θ {true} = 0 := by
      rw [Measure.map_apply hθ (measurableSet_singleton true)]
      simp [show θ ⁻¹' {true} = ∅ by ext b; simp [θ]]
    rw [heq] at h0; simp [lam] at h0
  exact ⟨θ, μ, lam, Measure.dirac.isProbabilityMeasure, Measure.dirac.isProbabilityMeasure,
    hnot_ac, klDiv_of_not_ac hnot_ac, hno_pre (μ.fitLaw θ lam), fun ⟨ν, hν⟩ ↦ hno_pre ν hν⟩

/-- **Source erratum witness for `(3.5)`** on `Bool`: conditioning `dν/dμ`
under `ν` rather than `μ` gives mass `5 / 4 ≠ 1` and differs from `μ.fitLaw θ (ν.map θ)`. -/
theorem exists_bool_condExp_left_ne_fitLaw :
    ∃ (θ : Bool → Bool) (μ ν : Measure Bool),
      Measurable θ ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ ν ≪ μ ∧
        μ.withDensity (fun x ↦ ENNReal.ofReal
          (ν[fun a ↦ (ν.rnDeriv μ a).toReal | MeasurableSpace.comap θ inferInstance] x)) ≠
          μ.fitLaw θ (ν.map θ) := by
  let θ : Bool → Bool := fun _ ↦ false
  let μ : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true
  let ν : Measure Bool := (4⁻¹ : ℝ≥0) • Measure.dirac false + (3 / 4 : ℝ≥0) • Measure.dirac true
  have hθ : Measurable θ := fun _ _ ↦ trivial
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, ← add_smul]
    rw [show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num, one_smul]⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, measure_univ, ← add_smul]
    rw [show (4⁻¹ : ℝ≥0) + 3 / 4 = 1 by ext; norm_num, one_smul]⟩
  have hμ_sing : ∀ b : Bool, μ {b} = (2⁻¹ : ℝ≥0∞) := fun b ↦ by
    cases b <;> simp [μ, ENNReal.smul_def]
  have hν_f : ν {false} = (4⁻¹ : ℝ≥0∞) := by simp [ν, ENNReal.smul_def]
  have hν_t : ν {true} = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by simp [ν, ENNReal.smul_def]
  have hνμ : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have : s = ∅ := Set.eq_empty_of_forall_notMem fun b hb ↦ by
      have h0 : μ {b} = 0 :=
        le_antisymm (hs ▸ measure_mono (Set.singleton_subset_iff.mpr hb)) bot_le
      rw [hμ_sing b] at h0; simp at h0
    simp [this]
  let ce : Bool → ℝ := ν[fun a ↦ (ν.rnDeriv μ a).toReal | MeasurableSpace.comap θ inferInstance]
  have hce_const : ce false = ce true := by
    have hpre : @MeasurableSet Bool (MeasurableSpace.comap θ inferInstance) (ce ⁻¹' {ce false}) :=
      stronglyMeasurable_condExp.measurable (measurableSet_singleton (ce false))
    rcases hpre with ⟨t, -, ht⟩
    by_cases hf : false ∈ t
    · exact (show true ∈ ce ⁻¹' {ce false} from ht ▸ hf).symm
    · exact (hf (show false ∈ θ ⁻¹' t by rw [ht]; rfl)).elim
  have hce_int : ∫ a, ce a ∂ν = ∫ a, (ν.rnDeriv μ a).toReal ∂ν := integral_condExp hθ.comap_le
  have hrn_f : (ν.rnDeriv μ false).toReal = 1 / 2 := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hμ_sing]; simp) (measure_ne_top μ _),
      hν_f, hμ_sing, ENNReal.toReal_div]; norm_num
  have hrn_t : (ν.rnDeriv μ true).toReal = 3 / 2 := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hμ_sing]; simp) (measure_ne_top μ _),
      hν_t, hμ_sing, ENNReal.toReal_div]; norm_num
  have hce_val : ce false = 5 / 4 := by
    have hν_rf : ν.real {false} = 1 / 4 := by
      simp only [Measure.real, hν_f, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    have hν_rt : ν.real {true} = 3 / 4 := by
      simp only [Measure.real, hν_t, ENNReal.coe_toReal]; norm_num
    have h1 : ∫ a, ce a ∂ν = ce false := by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
        ← hce_const, hν_rt, hν_rf]; ring
    have h2 : ∫ a, (ν.rnDeriv μ a).toReal ∂ν = 5 / 4 := by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
        hrn_f, hrn_t, hν_rt, hν_rf]; norm_num
    linarith
  have hne : μ.withDensity (fun x ↦ ENNReal.ofReal (ce x)) ≠ μ.fitLaw θ (ν.map θ) := fun heq ↦ by
    have huniv := congrArg (fun m : Measure Bool ↦ m Set.univ) heq
    have hfit_univ : (μ.fitLaw θ (ν.map θ)) Set.univ = 1 := by
      rw [← Set.preimage_univ (f := θ), ← Measure.map_apply hθ .univ,
        Measure.map_fitLaw_of_absolutelyContinuous hθ (hνμ.map hθ), measure_univ]
    have hwd_univ : (μ.withDensity (fun x ↦ ENNReal.ofReal (ce x))) Set.univ =
        ENNReal.ofReal (5 / 4) := by
      rw [withDensity_apply _ .univ, setLIntegral_univ, lintegral_fintype]
      simp only [Fintype.sum_bool, ← hce_const, hce_val, hμ_sing]
      rw [← mul_add, show (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 by rw [← ENNReal.inv_two_add_inv_two], mul_one]
    rw [hwd_univ, hfit_univ] at huniv
    have hreal := congrArg ENNReal.toReal huniv; norm_num at hreal
  exact ⟨θ, μ, ν, hθ, hμ_prob, hν_prob, hνμ, hne⟩

end FiberProjection

/-! ### Finite measurable partitions and event probability bounds -/

section FinitePartitionAndEvent

private noncomputable def cellIndex {α ι : Type*} (E : ι → Set α) (hEu : (⋃ i, E i) = Set.univ)
    (x : α) : ι := by
  classical exact Classical.choose (Set.mem_iUnion.mp (hEu ▸ Set.mem_univ x))

private lemma cellIndex_preimage_singleton {α ι : Type*} (E : ι → Set α)
    (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ i, E i) = Set.univ) (i : ι) :
    cellIndex E hEu ⁻¹' {i} = E i := by
  ext x
  have hx : x ∈ E (cellIndex E hEu x) := by
    classical exact Classical.choose_spec (Set.mem_iUnion.mp (hEu ▸ Set.mem_univ x))
  refine ⟨fun h ↦ (show cellIndex E hEu x = i from h) ▸ hx, fun h ↦ ?_⟩
  by_contra hne; exact (hEd hne).le_bot ⟨hx, h⟩

private lemma generateFrom_partition_eq_comap_cellIndex {α ι : Type*} [Finite ι] (E : ι → Set α)
    (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ i, E i) = Set.univ) :
    MeasurableSpace.generateFrom (Set.range E) =
      (⊤ : MeasurableSpace ι).comap (cellIndex E hEu) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact ⟨{i}, trivial, cellIndex_preimage_singleton E hEd hEu i⟩
  · rintro _ ⟨s, -, rfl⟩
    rw [show cellIndex E hEu ⁻¹' s = ⋃ i ∈ s, E i by
      ext x; simp [← cellIndex_preimage_singleton E hEd hEu]]
    exact MeasurableSet.biUnion (Set.toFinite s).countable fun i _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩

private lemma klDiv_trim_eq_of_eq {α : Type*} {m₁ m₂ m₀ : MeasurableSpace α} (h : m₁ = m₂)
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (ν μ : @Measure α m₀) :
    klDiv (ν.trim hm₁) (μ.trim hm₁) = klDiv (ν.trim hm₂) (μ.trim hm₂) := by
  subst h; rfl

variable {α : Type*} [MeasurableSpace α]

private lemma measurable_cellIndex {ι : Type*} [Finite ι] (E : ι → Set α)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ) :
    @Measurable α ι _ ⊤ (cellIndex E hEu) := fun s _ ↦ by
  rw [show cellIndex E hEu ⁻¹' s = ⋃ i ∈ s, E i by
    ext x; simp [← cellIndex_preimage_singleton E hEd hEu]]
  exact MeasurableSet.biUnion (Set.toFinite s).countable fun i _ ↦ hEm i

private lemma klDiv_discrete_eq_sum_klFun {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (P Q : Measure ι) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hac : ∀ i : ι, Q {i} = 0 → P {i} = 0) :
    klDiv P Q = ∑ i : ι, ENNReal.ofReal (klFun ((P {i}).toReal / (Q {i}).toReal)) * Q {i} := by
  have hPQ : P ≪ Q := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun i hi ↦ hac i
      (measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hi)) hs)
  rw [klDiv_eq_lintegral_klFun_of_ac hPQ, lintegral_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hQi : Q {i} = 0
  · rw [hQi, mul_zero, mul_zero]
  · rw [Measure.rnDeriv_eq_measure_singleton_div hQi (measure_ne_top Q {i}), ENNReal.toReal_div]

private lemma map_cellIndex_singleton {ι : Type*} [Finite ι] (E : ι → Set α)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ) (μ : Measure α) (i : ι) :
    (@Measure.map α ι _ ⊤ (cellIndex E hEu) μ) {i} = μ (E i) := by
  rw [Measure.map_apply (mβ := ⊤) (μ := μ) (measurable_cellIndex E hEm hEd hEu) (s := {i}) trivial,
    cellIndex_preimage_singleton E hEd hEu i]

/-- **Finite measurable partition KL formula (generator form)** under
`∀ i, μ (E i) = 0 → ν (E i) = 0`. -/
theorem klDiv_trim_generateFrom_partition_eq_sum_klFun {ι : Type*} [Fintype ι] (E : ι → Set α)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ)
    (hmE : MeasurableSpace.generateFrom (Set.range E) ≤ ‹MeasurableSpace α›)
    (ν μ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hac : ∀ i, μ (E i) = 0 → ν (E i) = 0) :
    klDiv (ν.trim hmE) (μ.trim hmE) =
      ∑ i : ι, ENNReal.ofReal (klFun (ν.real (E i) / μ.real (E i))) * μ (E i) := by
  have hc : @Measurable α ι _ ⊤ (cellIndex E hEu) := measurable_cellIndex E hEm hEd hEu
  rw [klDiv_trim_eq_of_eq (generateFrom_partition_eq_comap_cellIndex E hEd hEu) hmE hc.comap_le ν μ,
    ← @klDiv_map_eq_klDiv_trim_comap α ι _ ⊤ ν μ _ _ (cellIndex E hEu) hc]
  have hPfin : @IsFiniteMeasure ι ⊤ (@Measure.map α ι _ ⊤ (cellIndex E hEu) ν) :=
    ⟨by rw [Measure.map_apply (mβ := ⊤) (μ := ν) hc .univ]; exact measure_lt_top ν _⟩
  have hQfin : @IsFiniteMeasure ι ⊤ (@Measure.map α ι _ ⊤ (cellIndex E hEu) μ) :=
    ⟨by rw [Measure.map_apply (mβ := ⊤) (μ := μ) hc .univ]; exact measure_lt_top μ _⟩
  rw [@klDiv_discrete_eq_sum_klFun ι _ ⊤ (@DiscreteMeasurableSpace.mk ι ⊤ fun _ ↦ trivial)
    _ _ hPfin hQfin fun i hi ↦ by
      rw [map_cellIndex_singleton E hEm hEd hEu μ i] at hi
      rw [map_cellIndex_singleton E hEm hEd hEu ν i]
      exact hac i hi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_cellIndex_singleton E hEm hEd hEu ν i, map_cellIndex_singleton E hEm hEd hEu μ i]; rfl

/-- **Finite measurable partition KL formula (log-ratio sum form)** under
`∀ i, μ (E i) = 0 → ν (E i) = 0`. -/
theorem klDiv_trim_generateFrom_partition_eq_ofReal_sum_log {ι : Type*} [Fintype ι] (E : ι → Set α)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ)
    (hmE : MeasurableSpace.generateFrom (Set.range E) ≤ ‹MeasurableSpace α›)
    (ν μ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hac : ∀ i, μ (E i) = 0 → ν (E i) = 0) :
    klDiv (ν.trim hmE) (μ.trim hmE) = ENNReal.ofReal
      ((∑ i : ι, ν.real (E i) * log (ν.real (E i) / μ.real (E i))) +
        μ.real Set.univ - ν.real Set.univ) := by
  rw [klDiv_trim_generateFrom_partition_eq_sum_klFun E hEm hEd hEu hmE ν μ hac]
  let f : ι → ℝ := fun i ↦
    ν.real (E i) * log (ν.real (E i) / μ.real (E i)) + μ.real (E i) - ν.real (E i)
  have hf_eq : ∀ i : ι, ENNReal.ofReal (klFun (ν.real (E i) / μ.real (E i))) * μ (E i) =
      ENNReal.ofReal (f i) := fun i ↦ by
    by_cases hμi : μ (E i) = 0
    · have hνi : ν (E i) = 0 := hac i hμi; simp [f, hμi, Measure.real, hνi]
    · have hμ_pos : 0 < μ.real (E i) := ENNReal.toReal_pos hμi (measure_ne_top μ _)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E i)),
        ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg))]
      congr 1; dsimp [f]; rw [klFun_apply, show (μ (E i)).toReal = μ.real (E i) from rfl]
      field_simp [hμ_pos.ne']
  have hf_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ f i := fun i _ ↦ by
    by_cases hμi : μ (E i) = 0
    · have hνi : ν (E i) = 0 := hac i hμi; simp [f, hμi, Measure.real, hνi]
    · have hμ_pos : 0 < μ.real (E i) := ENNReal.toReal_pos hμi (measure_ne_top μ _)
      have hkl : 0 ≤ klFun (ν.real (E i) / μ.real (E i)) * μ.real (E i) :=
        mul_nonneg (klFun_nonneg (div_nonneg measureReal_nonneg hμ_pos.le)) hμ_pos.le
      rw [klFun_apply] at hkl
      have heq : f i = ((ν.real (E i) / μ.real (E i)) * log (ν.real (E i) / μ.real (E i)) + 1 -
          ν.real (E i) / μ.real (E i)) * μ.real (E i) := by dsimp [f]; field_simp [hμ_pos.ne']
      linarith
  have hsum_part : ∀ (ρ : Measure α) [IsFiniteMeasure ρ], ∑ i : ι, ρ.real (E i) = ρ.real Set.univ :=
    fun ρ _ ↦ by
      have hm := measure_iUnion (μ := ρ) hEd hEm
      rw [hEu, tsum_fintype] at hm
      simp only [Measure.real]; rw [hm, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ρ _)]
  calc ∑ i : ι, ENNReal.ofReal (klFun (ν.real (E i) / μ.real (E i))) * μ (E i)
      = ∑ i : ι, ENNReal.ofReal (f i) := Finset.sum_congr rfl fun i _ ↦ hf_eq i
    _ = ENNReal.ofReal (∑ i : ι, f i) := (ENNReal.ofReal_sum_of_nonneg hf_nn).symm
    _ = ENNReal.ofReal ((∑ i : ι, ν.real (E i) * log (ν.real (E i) / μ.real (E i))) +
          μ.real Set.univ - ν.real Set.univ) := by
        congr 1; simp only [f, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_part]

/-- **Unconditional finite measurable partition KL formula**: finite log-ratio sum with mass
correction when `∀ i, μ (E i) = 0 → ν (E i) = 0`, and `∞` otherwise. -/
theorem klDiv_trim_generateFrom_partition {ι : Type*} [Fintype ι] (E : ι → Set α)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (Disjoint on E))
    (hEu : (⋃ i, E i) = Set.univ)
    (hmE : MeasurableSpace.generateFrom (Set.range E) ≤ ‹MeasurableSpace α›)
    (ν μ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    klDiv (ν.trim hmE) (μ.trim hmE) = by
      classical
      exact if ∀ i, μ (E i) = 0 → ν (E i) = 0 then ENNReal.ofReal
        ((∑ i : ι, ν.real (E i) * log (ν.real (E i) / μ.real (E i))) +
          μ.real Set.univ - ν.real Set.univ) else ∞ := by
  classical
  split_ifs with hac
  · exact klDiv_trim_generateFrom_partition_eq_ofReal_sum_log E hEm hEd hEu hmE ν μ hac
  · push Not at hac; obtain ⟨i, hμi, hνi⟩ := hac
    refine klDiv_of_not_ac fun h_trim ↦ hνi ?_
    have hm_i : @MeasurableSet α (MeasurableSpace.generateFrom (Set.range E)) (E i) :=
      MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩
    rw [← trim_measurableSet_eq hmE hm_i]; exact h_trim (by rwa [trim_measurableSet_eq hmE hm_i])

/-- **Event probability bound from relative entropy** (`(3.6)`): for probability measures `ν, μ`,
measurable `A` with `μ A ≠ 0`, and `klDiv ν μ ≠ ∞`,
`ν.real A ≤ (log 2 + (klDiv ν μ).toReal) / log (1 + (μ.real A)⁻¹)`. -/
theorem measureReal_le_log_two_add_klDiv_div_log {ν μ : Measure α} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A) (hfin : klDiv ν μ ≠ ∞)
    (hμA : μ A ≠ 0) :
    ν.real A ≤ (log 2 + (klDiv ν μ).toReal) / log (1 + (μ.real A)⁻¹) := by
  have hμ_pos : 0 < μ.real A := ENNReal.toReal_pos hμA (measure_ne_top μ A)
  have hgt1 : 1 < 1 + (μ.real A)⁻¹ := by linarith [inv_pos.mpr hμ_pos]
  let t : ℝ := log (1 + (μ.real A)⁻¹)
  let f : α → ℝ := A.indicator fun _ ↦ t
  have hf_meas : Measurable f := measurable_const.indicator hA
  have hf_bdd : ∀ x, |f x| ≤ |t| := fun x ↦ by by_cases hx : x ∈ A <;> simp [f, hx]
  have hdv := (ENNReal.ofReal_le_iff_le_toReal hfin).mp <|
    TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (integrable_and_integrable_exp_of_bound ν hf_meas hf_bdd).1
      (integrable_and_integrable_exp_of_bound μ hf_meas hf_bdd).2
  have hint_ν : ∫ x, f x ∂ν = t * ν.real A := by
    simp [f, integral_indicator_const _ hA, smul_eq_mul, mul_comm]
  have hexp_eq : (fun x ↦ exp (f x)) = fun x ↦ 1 + A.indicator (fun _ ↦ (μ.real A)⁻¹) x := by
    ext x; by_cases hx : x ∈ A <;> simp [f, hx, t, exp_log (zero_lt_one.trans hgt1)]
  have hint_μ : ∫ x, exp (f x) ∂μ = 2 := by
    rw [hexp_eq, integral_add (integrable_const 1) ((integrable_const _).indicator hA),
      integral_const, probReal_univ, integral_indicator_const _ hA, smul_eq_mul, smul_eq_mul,
      one_mul, mul_comm, inv_mul_cancel₀ hμ_pos.ne']
    norm_num
  rw [hint_ν, hint_μ] at hdv
  exact (le_div_iff₀ (log_pos hgt1)).mpr (by rw [mul_comm]; linarith)

end FinitePartitionAndEvent

/-! ### Product marginal averaging bound -/

section ProductMarginal

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

/-- The **averaged one-dimensional marginal** of `γ : Measure (ι → α)`. -/
noncomputable def avgMarginal (γ : Measure (ι → α)) : Measure α :=
  (Fintype.card ι : ℝ≥0)⁻¹ • ∑ i : ι, γ.map (Function.eval i)

/-- Definitional unfolding of `avgMarginal`. -/
theorem avgMarginal_def (γ : Measure (ι → α)) :
    avgMarginal γ = (Fintype.card ι : ℝ≥0)⁻¹ • ∑ i : ι, γ.map (Function.eval i) := by
  rfl

/-- Evaluation of `avgMarginal γ` on a set `s : Set α` when `ι` is nonempty. -/
@[simp, grind =]
theorem avgMarginal_apply [Nonempty ι] (γ : Measure (ι → α)) (s : Set α) :
    avgMarginal γ s = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i : ι, γ.map (Function.eval i) s := by
  classical
  have hcard : (Fintype.card ι : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∀ t : Finset ι, (∑ i ∈ t, γ.map (Function.eval i)) s =
      ∑ i ∈ t, γ.map (Function.eval i) s := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => simp [hi, add_apply, ih]
  rw [avgMarginal_def, smul_apply, hsum]; simp [ENNReal.smul_def, ENNReal.coe_inv hcard]

/-- The averaged marginal of a finite measure is finite. -/
theorem isFiniteMeasure_avgMarginal (γ : Measure (ι → α)) [IsFiniteMeasure γ] :
    IsFiniteMeasure (avgMarginal γ) := by rw [avgMarginal_def]; infer_instance

/-- The averaged marginal of a probability measure over a nonempty finite index type is a
probability measure. -/
theorem isProbabilityMeasure_avgMarginal [Nonempty ι] (γ : Measure (ι → α))
    [IsProbabilityMeasure γ] : IsProbabilityMeasure (avgMarginal γ) :=
  ⟨by
    have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [avgMarginal_apply]
    have hev : ∀ i : ι, γ.map (Function.eval i) Set.univ = 1 := fun i ↦ by
      rw [Measure.map_apply (measurable_pi_apply i) .univ, Set.preimage_univ, measure_univ]
    simp [hev, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _)]⟩

private lemma klDiv_finset_sum_le_aux {β : Type*} (s : Finset β) (w : β → ℝ≥0)
    (μ ν : β → Measure α) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    klDiv (∑ i ∈ s, w i • μ i) (∑ i ∈ s, w i • ν i) ≤
      ∑ i ∈ s, (w i : ℝ≥0∞) * klDiv (μ i) (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (TauCeti.klDiv_add_le).trans <| by
      rw [klDiv_smul_same]
      exact add_le_add_right ih _

private lemma finset_sum_iSup_le {β : Type*} {γ : Type*} [Nonempty γ]
    (s : Finset β) (g : β → γ → ℝ≥0∞) (B : ℝ≥0∞)
    (hB : ∀ f : β → γ, ∑ i ∈ s, g i (f i) ≤ B) :
    ∑ i ∈ s, ⨆ x, g i x ≤ B := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, ENNReal.iSup_add]
    refine iSup_le fun x ↦ ?_
    have hrest : ∑ i ∈ t, ⨆ y, g i y ≤ ⨆ (f : β → γ), ∑ i ∈ t, g i (f i) :=
      ih _ fun f ↦ le_iSup (fun f : β → γ ↦ ∑ i ∈ t, g i (f i)) f
    calc g a x + ∑ i ∈ t, ⨆ y, g i y
        ≤ g a x + ⨆ (f : β → γ), ∑ i ∈ t, g i (f i) := add_le_add_right hrest _
      _ = ⨆ (f : β → γ), (g a x + ∑ i ∈ t, g i (f i)) := ENNReal.add_iSup _
      _ ≤ B := iSup_le fun f ↦ by
          have h := hB (Function.update f a x)
          rw [Finset.sum_insert ha, Function.update_self] at h
          have heq : ∑ i ∈ t, g i (Function.update f a x i) = ∑ i ∈ t, g i (f i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
          rwa [heq] at h

private lemma sum_klDiv_eval_le_klDiv_pi_aux (γ : Measure (ι → α)) (μ : ι → Measure α)
    [IsProbabilityMeasure γ] [∀ i, IsProbabilityMeasure (μ i)] :
    ∑ i : ι, klDiv (γ.map (Function.eval i)) (μ i) ≤ klDiv γ (Measure.pi μ) := by
  classical
  let Bdd := {f : α → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C}
  let zeroBdd : Bdd := ⟨0, measurable_const, 0, fun _ ↦ by simp⟩
  have : Nonempty Bdd := ⟨zeroBdd⟩
  let Φ : ι → Bdd → ℝ := fun i f ↦
    ∫ y, f.val y ∂(γ.map (Function.eval i)) - log (∫ y, exp (f.val y) ∂(μ i))
  have hΦ_zero : ∀ i, Φ i zeroBdd = 0 := fun i ↦ by simp [Φ, zeroBdd]
  have hkl_eq : ∀ i : ι, klDiv (γ.map (Function.eval i)) (μ i) =
      ⨆ f : Bdd, ENNReal.ofReal (Φ i f) := fun i ↦ by
    have : IsProbabilityMeasure (γ.map (Function.eval i)) :=
      ⟨by rw [Measure.map_apply (measurable_pi_apply i) .univ, Set.preimage_univ, measure_univ]⟩
    rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
    apply le_antisymm
    · exact iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hC ↦
        le_iSup (fun g : Bdd ↦ ENNReal.ofReal (Φ i g)) ⟨f, hf, hC⟩
    · exact iSup_le fun f ↦
        le_iSup₂_of_le f.val f.property.1 (le_iSup_of_le f.property.2 le_rfl)
  simp_rw [hkl_eq]
  refine finset_sum_iSup_le Finset.univ (fun i f ↦ ENNReal.ofReal (Φ i f)) _ fun f ↦ ?_
  let f' : ι → Bdd := fun i ↦ if 0 ≤ Φ i (f i) then f i else zeroBdd
  have hnn : ∀ i, 0 ≤ Φ i (f' i) := fun i ↦ by
    dsimp [f']; split_ifs with h
    · exact h
    · rw [hΦ_zero]
  have hle_f' : ∑ i : ι, ENNReal.ofReal (Φ i (f i)) ≤ ∑ i : ι, ENNReal.ofReal (Φ i (f' i)) :=
    Finset.sum_le_sum fun i _ ↦ by
      dsimp [f']; split_ifs with h
      · exact le_rfl
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h), hΦ_zero, ENNReal.ofReal_zero]
  refine hle_f'.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i]
  let F : (ι → α) → ℝ := fun x ↦ ∑ i : ι, (f' i).val (x i)
  have hF_meas : Measurable F :=
    Finset.measurable_sum _ fun i _ ↦ (f' i).property.1.comp (measurable_pi_apply i)
  have hF_bdd : ∃ C, ∀ x, |F x| ≤ C := by
    choose C hC using fun i ↦ (f' i).property.2
    refine ⟨∑ i : ι, C i, fun x ↦ ?_⟩
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i (x i))
  obtain ⟨CF, hCF⟩ := hF_bdd
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (integrable_and_integrable_exp_of_bound γ hF_meas hCF).1
    (integrable_and_integrable_exp_of_bound (Measure.pi μ) hF_meas hCF).2
  have hint_γ : ∫ x, F x ∂γ = ∑ i : ι, ∫ y, (f' i).val y ∂(γ.map (Function.eval i)) := by
    have hint_i : ∀ i : ι, Integrable (fun x : ι → α ↦ (f' i).val (x i)) γ := fun i ↦ by
      obtain ⟨C, hC⟩ := (f' i).property.2
      exact (integrable_and_integrable_exp_of_bound γ
        ((f' i).property.1.comp (measurable_pi_apply i)) fun x ↦ hC (x i)).1
    rw [integral_finsetSum _ fun i _ ↦ hint_i i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_map (measurable_pi_apply i).aemeasurable (f' i).property.1.aestronglyMeasurable]
  have hint_exp : ∫ x, exp (F x) ∂(Measure.pi μ) = ∏ i : ι, ∫ y, exp ((f' i).val y) ∂(μ i) := by
    have hfun : (fun x : ι → α ↦ exp (F x)) = fun x ↦ ∏ i : ι, exp ((f' i).val (x i)) := by
      ext x; simp [F, Real.exp_sum]
    rw [hfun]
    exact MeasureTheory.integral_fintype_prod_eq_prod (fun i y ↦ exp ((f' i).val y))
  have hpos_i : ∀ i : ι, 0 < ∫ y, exp ((f' i).val y) ∂(μ i) := fun i ↦ by
    obtain ⟨C, hC⟩ := (f' i).property.2
    have hle : ∫ _ : α, exp (-C) ∂(μ i) ≤ ∫ y, exp ((f' i).val y) ∂(μ i) :=
      integral_mono (integrable_const _)
        (integrable_and_integrable_exp_of_bound (μ i) (f' i).property.1 hC).2
        fun y ↦ exp_le_exp.mpr (neg_le_of_abs_le (hC y))
    have hpos : 0 < ∫ _ : α, exp (-C) ∂(μ i) := by simpa using exp_pos (-C)
    exact hpos.trans_le hle
  have hsum_eq : ∑ i : ι, Φ i (f' i) = ∫ x, F x ∂γ - log (∫ x, exp (F x) ∂(Measure.pi μ)) := by
    rw [hint_γ, hint_exp, Real.log_prod fun i _ ↦ (hpos_i i).ne', ← Finset.sum_sub_distrib]
  rwa [hsum_eq]

/-- **Product marginal averaging bound**:
`(Fintype.card ι : ℝ≥0∞) * klDiv (avgMarginal γ) μ ≤ klDiv γ (Measure.pi fun _ ↦ μ)`. -/
theorem card_mul_klDiv_avgMarginal_le_klDiv_pi [Nonempty ι] (γ : Measure (ι → α)) (μ : Measure α)
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] :
    (Fintype.card ι : ℝ≥0∞) * klDiv (avgMarginal γ) μ ≤ klDiv γ (Measure.pi fun _ ↦ μ) := by
  let w : ι → ℝ≥0 := fun _ ↦ (Fintype.card ι : ℝ≥0)⁻¹
  have hcard : (Fintype.card ι : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : ∑ _i : ι, w _i = 1 := by simp [w, hcard]
  have hconv := klDiv_finset_sum_le_aux (s := Finset.univ) (w := w)
    (μ := fun i : ι ↦ γ.map (Function.eval i)) (ν := fun _ : ι ↦ μ)
  rw [show ∑ i : ι, w i • γ.map (Function.eval i) = avgMarginal γ by
      rw [avgMarginal_def, Finset.smul_sum],
    show ∑ _i : ι, w _i • μ = μ by rw [← Finset.sum_smul, hw, one_smul]] at hconv
  have hcard_enn : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul : (Fintype.card ι : ℝ≥0∞) * klDiv (avgMarginal γ) μ ≤
      ∑ i : ι, klDiv (γ.map (Function.eval i)) μ := by
    calc (Fintype.card ι : ℝ≥0∞) * klDiv (avgMarginal γ) μ
        ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i : ι, (w i : ℝ≥0∞) * klDiv (γ.map (Function.eval i)) μ :=
          mul_le_mul_right hconv _
      _ = ∑ i : ι, (Fintype.card ι : ℝ≥0∞) * ((w i : ℝ≥0∞) * klDiv (γ.map (Function.eval i)) μ) :=
          Finset.mul_sum _ _ _
      _ = ∑ i : ι, klDiv (γ.map (Function.eval i)) μ :=
          Finset.sum_congr rfl fun i _ ↦ by
            dsimp [w]
            rw [ENNReal.coe_inv hcard, ENNReal.coe_natCast, ← mul_assoc,
              ENNReal.mul_inv_cancel hcard_enn (ENNReal.natCast_ne_top _), one_mul]
  exact hmul.trans (sum_klDiv_eval_le_klDiv_pi_aux γ fun _ ↦ μ)

end ProductMarginal

end InformationTheory
