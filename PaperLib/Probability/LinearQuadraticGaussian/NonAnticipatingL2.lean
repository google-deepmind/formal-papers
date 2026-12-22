module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
public import TauCeti.Probability.Process.Filtration.Progressive
public import TauCeti.Probability.Process.Predictable.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Process.TimeAverage
import TauCeti.Probability.Process.TimeIntegral

/-!
# Half-Line Non-Anticipating $L^2_w$ Spaces, Steklov Predictable Isometry, and Control Drift Bounds

Reusable Layer 3 foundations for continuous-time stochastic optimal control on $\mathbb{R}_{\ge 0}$:
trimmed predictable and progressive $L^2_w$ Banach/Hilbert spaces, Banach-space Steklov predictable
modification, the surjective linear isometric equivalence
`PredictableL2 ℱ P E ≃ₗᵢ[ℝ] ProgressiveL2 ℱ P E` without filtration completeness or right-continuity
assumptions, and Euclidean Brownian-integrability and $L^2(P)$ control-drift bounds.

## Main declarations
- `MeasureTheory.Filtration.predictableHalfLineMeasure`, `progressiveHalfLineMeasure`,
  `stronglyMeasurable_progressive_iff`, and trimming dictionary lemmas.
- `ProbabilityTheory.PredictableL2`, `ProbabilityTheory.ProgressiveL2`,
  `predictableL2IsoProgressiveL2`, `ProgressiveL2.predictableRep`, `ProgressiveL2.ofProg`.
- `ProbabilityTheory.ProgressiveL2.ofDeterministic`, `ProgressiveL2.shortPulse`,
  `ProgressiveL2.truncateIoc`.
- `MeasureTheory.IsStronglyProgressive.exists_isStronglyPredictable_ae_eq`,
  `exists_isStronglyPredictable_ae_eq_prod`.
- `ProbabilityTheory.ProgressiveL2.brownianIntegrable_predictableRep_coord`,
  `ae_integrableOn_mulVec_predictableRep`, `isStronglyProgressive_integral_mulVec_predictableRep`,
  `memLp_integral_mulVec_predictableRep_coord`, `integral_sq_integral_mulVec_predictableRep_le`,
  `ae_integral_mulVec_predictableRep_ofProg_eq`.
- `ProbabilityTheory.exists_progressiveL2_filteredBrownian_nontrivial_fin_two`,
  `not_isStronglyProgressive_const_eval_of_pos`.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Probability TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

/-! ### Section 1: Half-line predictable and progressive time-product measures and $L^2$ spaces -/

namespace MeasureTheory.Filtration

variable {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 m) (P : Measure Ω)

/-- Half-line time-product measure `TauCeti.nnvolume.prod P` trimmed to `ℱ.predictable`. -/
def predictableHalfLineMeasure : @Measure (ℝ≥0 × Ω) ℱ.predictable :=
  (nnvolume.prod P).trim ℱ.predictable_le_prod

/-- Definitional trimming formula for `MeasureTheory.Filtration.predictableHalfLineMeasure`. -/
theorem predictableHalfLineMeasure_def :
    ℱ.predictableHalfLineMeasure P = (nnvolume.prod P).trim ℱ.predictable_le_prod := (rfl)

/-- On predictable sets, `predictableHalfLineMeasure` agrees with `nnvolume.prod P`. -/
theorem predictableHalfLineMeasure_apply {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[ℱ.predictable] A) :
    ℱ.predictableHalfLineMeasure P A = (nnvolume.prod P) A := by
  rw [predictableHalfLineMeasure_def, trim_measurableSet_eq _ hA]

/-- Predictable rectangles `(s, t] × A` (`A` measurable at `s`) have mass `(t - s) * P A`. -/
@[simp, grind =]
theorem predictableHalfLineMeasure_Ioc_prod [SFinite P] (s t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) :
    ℱ.predictableHalfLineMeasure P (Ioc s t ×ˢ A) = ((t - s : ℝ≥0) : ℝ≥0∞) * P A := by
  rw [predictableHalfLineMeasure_apply _ _ (measurableSet_predictable_Ioc_prod _ _ hA),
    Measure.prod_prod, nnvolume_Ioc]

/-- Initial-time slices `{0} × A` (`A` measurable at `0`) have zero `predictableHalfLineMeasure`. -/
@[simp, grind =]
theorem predictableHalfLineMeasure_singleton_zero_prod [SFinite P] {A : Set Ω}
    (hA : MeasurableSet[ℱ 0] A) : ℱ.predictableHalfLineMeasure P ({0} ×ˢ A) = 0 := by
  have h0 : MeasurableSet[ℱ.predictable] ({0} ×ˢ A) := by
    simpa only [NNReal.bot_eq_zero] using measurableSet_predictable_singleton_bot_prod hA
  rw [predictableHalfLineMeasure_apply _ _ h0, Measure.prod_prod, measure_singleton, zero_mul]

/-- When `P` is a finite measure, `predictableHalfLineMeasure` is $\sigma$-finite. -/
instance sigmaFinite_predictableHalfLineMeasure [IsFiniteMeasure P] :
    SigmaFinite (ℱ.predictableHalfLineMeasure P) := by
  refine ⟨⟨{
    set n := ({0} ×ˢ univ) ∪ (Ioc 0 (n : ℝ≥0) ×ˢ univ)
    set_mem _ := trivial
    finite n := by
      have huniv0 : MeasurableSet[ℱ 0] (univ : Set Ω) := MeasurableSet.univ
      have h0 : MeasurableSet[ℱ.predictable] ({0} ×ˢ (univ : Set Ω)) := by
        simpa only [NNReal.bot_eq_zero] using measurableSet_predictable_singleton_bot_prod huniv0
      have hI := measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 (n : ℝ≥0) MeasurableSet.univ
      rw [predictableHalfLineMeasure_apply _ _ (h0.union hI)]
      refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · rw [Measure.prod_prod, measure_singleton, zero_mul]; exact ENNReal.zero_lt_top
      · rw [Measure.prod_prod, nnvolume_Ioc, tsub_zero]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top P univ)
    spanning := by
      ext ⟨t, _⟩; simp only [mem_iUnion, mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true,
        mem_Ioc, iff_true]
      exact (eq_zero_or_pos t).elim (fun h ↦ ⟨0, Or.inl h⟩)
        (fun ht ↦ let ⟨n, hn⟩ := exists_nat_ge t; ⟨n, Or.inr ⟨ht, hn⟩⟩) }⟩⟩

/-- Half-line time-product measure `TauCeti.nnvolume.prod P` trimmed to `ℱ.progressive`. -/
def progressiveHalfLineMeasure : @Measure (ℝ≥0 × Ω) ℱ.progressive :=
  (nnvolume.prod P).trim ℱ.progressive_le_prod

/-- Definitional trimming formula for `MeasureTheory.Filtration.progressiveHalfLineMeasure`. -/
theorem progressiveHalfLineMeasure_def :
    ℱ.progressiveHalfLineMeasure P = (nnvolume.prod P).trim ℱ.progressive_le_prod := (rfl)

/-- On progressive sets, `progressiveHalfLineMeasure` agrees with `nnvolume.prod P`. -/
theorem progressiveHalfLineMeasure_apply {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[ℱ.progressive] A) :
    ℱ.progressiveHalfLineMeasure P A = (nnvolume.prod P) A := by
  rw [progressiveHalfLineMeasure_def, trim_measurableSet_eq _ hA]

/-- Trimming `progressiveHalfLineMeasure` to `ℱ.predictable` gives `predictableHalfLineMeasure`. -/
@[simp, grind =]
theorem trim_progressiveHalfLineMeasure :
    (ℱ.progressiveHalfLineMeasure P).trim ℱ.predictable_le_progressive =
      ℱ.predictableHalfLineMeasure P := by
  rw [progressiveHalfLineMeasure_def, predictableHalfLineMeasure_def, trim_trim]

/-- When `P` is a finite measure, `progressiveHalfLineMeasure` is $\sigma$-finite. -/
instance sigmaFinite_progressiveHalfLineMeasure [IsFiniteMeasure P] :
    SigmaFinite (ℱ.progressiveHalfLineMeasure P) := by
  rw [progressiveHalfLineMeasure_def]
  have : SigmaFinite ((nnvolume.prod P).trim
      (ℱ.predictable_le_progressive.trans ℱ.progressive_le_prod)) :=
    inferInstanceAs (SigmaFinite (ℱ.predictableHalfLineMeasure P))
  exact sigmaFiniteTrim_mono ℱ.progressive_le_prod ℱ.predictable_le_progressive

/-- A process `u : ℝ≥0 → Ω → E` into any pseudometrizable space is strongly progressively
measurable if and only if `Function.uncurry u` is `StronglyMeasurable[ℱ.progressive]`. -/
theorem stronglyMeasurable_progressive_iff {E : Type*} [TopologicalSpace E]
    [PseudoMetrizableSpace E] {u : ℝ≥0 → Ω → E} :
    StronglyMeasurable[ℱ.progressive] (Function.uncurry u) ↔ IsStronglyProgressive ℱ u := by
  refine ⟨fun hu t ↦ hu.comp_measurable (ℱ.measurable_inclusion_progressive t), fun hu ↦ ?_⟩
  borelize E
  refine stronglyMeasurable_iff_measurable_separable.mpr
    ⟨(ℱ.measurable_progressive_iff).mpr fun t ↦ (hu t).measurable,
      (IsSeparable.iUnion fun n : ℕ ↦ (hu n).isSeparable_range).mono ?_⟩
  rintro _ ⟨⟨t, ω⟩, rfl⟩
  exact let ⟨n, hn⟩ := exists_nat_ge t; mem_iUnion.mpr ⟨n, (⟨t, hn⟩, ω), rfl⟩

/-- Bochner integral of a strongly predictable function against `predictableHalfLineMeasure`. -/
theorem integral_predictableHalfLineMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ≥0 × Ω → E} (hf : StronglyMeasurable[ℱ.predictable] f) :
    ∫ p, f p ∂ℱ.predictableHalfLineMeasure P = ∫ p, f p ∂(nnvolume.prod P) :=
  (integral_trim ℱ.predictable_le_prod hf).symm

/-- Iterated lower Lebesgue integral under `predictableHalfLineMeasure`. -/
theorem lintegral_predictableHalfLineMeasure [SFinite P] {f : ℝ≥0 × Ω → ℝ≥0∞}
    (hf : Measurable[ℱ.predictable] f) :
    ∫⁻ p, f p ∂ℱ.predictableHalfLineMeasure P = ∫⁻ t, ∫⁻ ω, f (t, ω) ∂P ∂nnvolume := by
  rw [predictableHalfLineMeasure_def, lintegral_trim ℱ.predictable_le_prod hf]
  exact lintegral_prod _ (hf.mono ℱ.predictable_le_prod le_rfl).aemeasurable

/-- Almost-everywhere equality of strongly predictable functions under `predictableHalfLineMeasure`
coincides with almost-everywhere equality under `nnvolume.prod P`. -/
theorem ae_eq_predictableHalfLineMeasure_iff {E : Type*} [TopologicalSpace E] [MetrizableSpace E]
    {f g : ℝ≥0 × Ω → E} (hf : StronglyMeasurable[ℱ.predictable] f)
    (hg : StronglyMeasurable[ℱ.predictable] g) :
    f =ᵐ[ℱ.predictableHalfLineMeasure P] g ↔ f =ᵐ[nnvolume.prod P] g := by
  rw [predictableHalfLineMeasure_def]; exact hf.ae_eq_trim_iff ℱ.predictable_le_prod hg

private lemma ae_eq_of_ae_eq_predictable {E : Type*} {f g : ℝ≥0 × Ω → E}
    (h : f =ᵐ[ℱ.predictableHalfLineMeasure P] g) : f =ᵐ[nnvolume.prod P] g := by
  rw [predictableHalfLineMeasure_def] at h; exact ae_eq_of_ae_eq_trim h

/-- `MemLp` equivalence between `predictableHalfLineMeasure` and `nnvolume.prod P`. -/
theorem memLp_predictableHalfLineMeasure_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 × Ω → E}
    (hf : StronglyMeasurable[ℱ.predictable] f) (p : ℝ≥0∞) :
    MemLp f p (ℱ.predictableHalfLineMeasure P) ↔ MemLp f p (nnvolume.prod P) := by
  rw [MemLp, MemLp, predictableHalfLineMeasure_def, inhmgELpNorm_trim ℱ.predictable_le_prod hf]

/-- Bochner integral of a strongly progressive function against `progressiveHalfLineMeasure`. -/
theorem integral_progressiveHalfLineMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ≥0 × Ω → E} (hf : StronglyMeasurable[ℱ.progressive] f) :
    ∫ p, f p ∂ℱ.progressiveHalfLineMeasure P = ∫ p, f p ∂(nnvolume.prod P) :=
  (integral_trim ℱ.progressive_le_prod hf).symm

/-- Iterated lower Lebesgue integral under `progressiveHalfLineMeasure`. -/
theorem lintegral_progressiveHalfLineMeasure [SFinite P] {f : ℝ≥0 × Ω → ℝ≥0∞}
    (hf : Measurable[ℱ.progressive] f) :
    ∫⁻ p, f p ∂ℱ.progressiveHalfLineMeasure P = ∫⁻ t, ∫⁻ ω, f (t, ω) ∂P ∂nnvolume := by
  rw [progressiveHalfLineMeasure_def, lintegral_trim ℱ.progressive_le_prod hf]
  exact lintegral_prod _ (hf.mono ℱ.progressive_le_prod le_rfl).aemeasurable

/-- Almost-everywhere equality of strongly progressive functions under `progressiveHalfLineMeasure`
coincides with almost-everywhere equality under `nnvolume.prod P`. -/
theorem ae_eq_progressiveHalfLineMeasure_iff {E : Type*} [TopologicalSpace E] [MetrizableSpace E]
    {f g : ℝ≥0 × Ω → E} (hf : StronglyMeasurable[ℱ.progressive] f)
    (hg : StronglyMeasurable[ℱ.progressive] g) :
    f =ᵐ[ℱ.progressiveHalfLineMeasure P] g ↔ f =ᵐ[nnvolume.prod P] g := by
  rw [progressiveHalfLineMeasure_def]; exact hf.ae_eq_trim_iff ℱ.progressive_le_prod hg

private lemma ae_eq_of_ae_eq_progressive {E : Type*} {f g : ℝ≥0 × Ω → E}
    (h : f =ᵐ[ℱ.progressiveHalfLineMeasure P] g) : f =ᵐ[nnvolume.prod P] g := by
  rw [progressiveHalfLineMeasure_def] at h; exact ae_eq_of_ae_eq_trim h

/-- `MemLp` equivalence between `progressiveHalfLineMeasure` and `nnvolume.prod P`. -/
theorem memLp_progressiveHalfLineMeasure_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 × Ω → E}
    (hf : StronglyMeasurable[ℱ.progressive] f) (p : ℝ≥0∞) :
    MemLp f p (ℱ.progressiveHalfLineMeasure P) ↔ MemLp f p (nnvolume.prod P) := by
  rw [MemLp, MemLp, progressiveHalfLineMeasure_def, inhmgELpNorm_trim ℱ.progressive_le_prod hf]

end MeasureTheory.Filtration

namespace ProbabilityTheory

/-- Half-line predictable $L^2_w$ space `MeasureTheory.Lp E 2 (ℱ.predictableHalfLineMeasure P)`. -/
abbrev PredictableL2 {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 m)
    (P : Measure Ω) (E : Type*) [NormedAddCommGroup E] : Type _ :=
  @MeasureTheory.Lp (ℝ≥0 × Ω) E ℱ.predictable _ 2 (ℱ.predictableHalfLineMeasure P)

/-- Half-line progressive $L^2_w$ space `MeasureTheory.Lp E 2 (ℱ.progressiveHalfLineMeasure P)`. -/
abbrev ProgressiveL2 {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 m)
    (P : Measure Ω) (E : Type*) [NormedAddCommGroup E] : Type _ :=
  @MeasureTheory.Lp (ℝ≥0 × Ω) E ℱ.progressive _ 2 (ℱ.progressiveHalfLineMeasure P)

end ProbabilityTheory

/-! ### Section 2: Steklov predictable modification and surjective Banach-space isometry -/

namespace MeasureTheory.IsStronglyProgressive

variable {Ω E : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {u : ℝ≥0 → Ω → E}

private lemma ae_nnvolume_of_ae_restrict_Ioi {P_pred : ℝ≥0 → Prop}
    (h : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P_pred x.toNNReal) : ∀ᵐ t ∂nnvolume, P_pred t := by
  have h0 : volume ({x : ℝ | ¬ P_pred x.toNNReal} ∩ Ioi 0) = 0 := by
    simpa only [Measure.restrict_apply' measurableSet_Ioi] using ae_iff.mp h
  rw [ae_iff]
  have hsub : {t : ℝ≥0 | ¬ P_pred t} ⊆ {t : ℝ≥0 | ¬ P_pred t ∧ 0 < t} ∪ {0} := fun t ht ↦
    (eq_zero_or_pos t).elim Or.inr (fun hpos ↦ Or.inl ⟨ht, hpos⟩)
  refine measure_mono_null hsub (measure_union_null ?_ (measure_singleton 0))
  rw [nnvolume_apply]; refine measure_mono_null ?_ h0; rintro _ ⟨t, ⟨ht, hpos⟩, rfl⟩
  exact ⟨show ¬ P_pred (t : ℝ).toNNReal by rwa [Real.toNNReal_coe], NNReal.coe_pos.mpr hpos⟩

/-- **Banach-space Steklov predictable modification**: every strongly progressive process
`u : ℝ≥0 → Ω → E` into a Banach space `E` admits a strongly predictable process `v` agreeing with
`u` `TauCeti.nnvolume`-a.e. along every path `ω`, without filtration completeness or
right-continuity hypotheses. -/
theorem exists_isStronglyPredictable_ae_eq (hu : IsStronglyProgressive ℱ u) :
    ∃ v : ℝ≥0 → Ω → E, IsStronglyPredictable ℱ v ∧
      ∀ ω : Ω, (fun t ↦ v t ω) =ᵐ[nnvolume] (fun t ↦ u t ω) := by
  let uTrunc (k : ℕ) (t : ℝ≥0) (ω : Ω) : E := {y : E | ‖y‖ ≤ (k : ℝ)}.indicator id (u t ω)
  have huTrunc_prog (k : ℕ) : IsStronglyProgressive ℱ (uTrunc k) := by
    intro T; let : MeasurableSpace Ω := ℱ T
    have hset : MeasurableSet {p : Iic T × Ω | ‖u p.1 p.2‖ ≤ (k : ℝ)} :=
      measurableSet_le (hu T).norm.measurable measurable_const
    convert (hu T).indicator hset using 1; ext ⟨t, ω⟩; simp only [uTrunc, indicator_apply]; rfl
  have huTrunc_loc (k : ℕ) (ω : Ω) :
      LocallyIntegrable (fun s : ℝ ↦ uTrunc k s.toNNReal ω) volume := by
    intro x; let T : ℝ≥0 := (x + 1).toNNReal
    have hm : StronglyMeasurable (fun s : ℝ ↦ uTrunc k (min s.toNNReal T) ω) :=
      (huTrunc_prog k T).comp_measurable (((measurable_real_toNNReal.min
        measurable_const).subtype_mk (h := fun _ ↦ min_le_right _ _)).prodMk measurable_const)
    refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    have hint : IntegrableOn (fun s : ℝ ↦ uTrunc k (min s.toNNReal T) ω)
        (Icc (x - 1) (x + 1)) volume :=
      (integrableOn_const (C := (k : ℝ)) isCompact_Icc.measure_ne_top).mono'
        hm.aestronglyMeasurable (Eventually.of_forall fun s ↦ by
          simp only [uTrunc, indicator_apply]; split_ifs with hle
          · exact hle
          · simp)
    exact hint.congr_fun (fun s hs ↦ by
      dsimp only; rw [min_eq_left (Real.toNNReal_le_toNNReal hs.2)]) measurableSet_Icc
  have hex (k : ℕ) :=
    (huTrunc_prog k).exists_isStronglyPredictable_ae_time_of_locallyIntegrable (huTrunc_loc k)
  let G (k : ℕ) : ℝ≥0 → Ω → E := (hex k).choose
  have hG_ae (k : ℕ) (ω : Ω) : ∀ᵐ t ∂nnvolume, G k t ω = uTrunc k t ω :=
    ae_nnvolume_of_ae_restrict_Ioi (P_pred := fun t ↦ G k t ω = uTrunc k t ω)
      ((hex k).choose_spec.2 ω)
  refine ⟨fun t ω ↦ limUnder atTop (fun k ↦ G k t ω), ?_, fun ω ↦ ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun k ↦ (hex k).choose_spec.1
  · filter_upwards [ae_all_iff.mpr fun k ↦ hG_ae k ω] with t ht
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop ⌈‖u t ω‖⌉₊] with k hk
    have hnorm : u t ω ∈ {y : E | ‖y‖ ≤ (k : ℝ)} :=
      (Nat.le_ceil ‖u t ω‖).trans (by exact_mod_cast hk)
    rw [ht k]; exact (indicator_of_mem hnorm id).symm

/-- **Product-measure Steklov predictable modification**: for `[SFinite P]`, every strongly
progressive Banach-valued process `u` admits a strongly predictable `v` agreeing with `u` both
pathwise `TauCeti.nnvolume`-a.e. and `(TauCeti.nnvolume.prod P)`-a.e. -/
theorem exists_isStronglyPredictable_ae_eq_prod (hu : IsStronglyProgressive ℱ u) (P : Measure Ω)
    [SFinite P] : ∃ v : ℝ≥0 → Ω → E, IsStronglyPredictable ℱ v ∧
      (∀ ω : Ω, (fun t ↦ v t ω) =ᵐ[nnvolume] (fun t ↦ u t ω)) ∧
      Function.uncurry v =ᵐ[nnvolume.prod P] Function.uncurry u := by
  obtain ⟨v, hv, hpath⟩ := hu.exists_isStronglyPredictable_ae_eq
  have hm : MeasurableSet {p : ℝ≥0 × Ω | v p.1 p.2 = u p.1 p.2} :=
    (hv.mono ℱ.predictable_le_prod).measurableSet_eq_fun
      ((ℱ.stronglyMeasurable_progressive_iff.mpr hu).mono ℱ.progressive_le_prod)
  refine ⟨v, hv, hpath, ?_⟩; change ∀ᵐ p ∂nnvolume.prod P, v p.1 p.2 = u p.1 p.2
  rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]; exact Eventually.of_forall hpath

end MeasureTheory.IsStronglyProgressive

namespace ProbabilityTheory

section Isometry

variable {Ω : Type*} {m : MeasurableSpace Ω}

private lemma eLpNorm_progressive_eq_predictable {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] (V : PredictableL2 ℱ P E) :
    eLpNorm (V : ℝ≥0 × Ω → E) 2 (ℱ.progressiveHalfLineMeasure P) =
      eLpNorm (V : ℝ≥0 × Ω → E) 2 (ℱ.predictableHalfLineMeasure P) := by
  let f : ℝ≥0 × Ω → E := V
  change eLpNorm f 2 (ℱ.progressiveHalfLineMeasure P) = eLpNorm f 2 (ℱ.predictableHalfLineMeasure P)
  rw [← ℱ.trim_progressiveHalfLineMeasure P,
    eLpNorm_trim ℱ.predictable_le_progressive (Lp.stronglyMeasurable V)]

private lemma memLp_progressive_of_predictableL2 {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] (V : PredictableL2 ℱ P E) :
    MemLp V 2 (ℱ.progressiveHalfLineMeasure P) :=
  memLp_of_memLp_trim ℱ.predictable_le_progressive <| by
    rw [ℱ.trim_progressiveHalfLineMeasure P]; exact Lp.memLp V

private lemma ext_progressive_of_prod {ℱ : Filtration ℝ≥0 m} {P : Measure Ω} {E : Type*}
    [NormedAddCommGroup E] {U₁ U₂ : ProgressiveL2 ℱ P E}
    (h : (U₁ : ℝ≥0 × Ω → E) =ᵐ[nnvolume.prod P] U₂) : U₁ = U₂ :=
  Lp.ext_iff.mpr ((ℱ.ae_eq_progressiveHalfLineMeasure_iff P
    (Lp.stronglyMeasurable _) (Lp.stronglyMeasurable _)).mpr h)

private lemma coeFn_toProg {ℱ : Filtration ℝ≥0 m} {P : Measure Ω} {E : Type*}
    [NormedAddCommGroup E] (V : PredictableL2 ℱ P E) :
    ((memLp_progressive_of_predictableL2 V).toLp V : ℝ≥0 × Ω → E) =ᵐ[nnvolume.prod P] V :=
  ℱ.ae_eq_of_ae_eq_progressive P (memLp_progressive_of_predictableL2 V).coeFn_toLp

/-- Canonical linear isometric embedding `PredictableL2 ℱ P E →ₗᵢ[ℝ] ProgressiveL2 ℱ P E`. -/
def predictableToProgressiveL2 (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : PredictableL2 ℱ P E →ₗᵢ[ℝ] ProgressiveL2 ℱ P E where
  toFun V := (memLp_progressive_of_predictableL2 V).toLp V
  map_add' V₁ V₂ := ext_progressive_of_prod <|
    (coeFn_toProg (V₁ + V₂)).trans ((ℱ.ae_eq_of_ae_eq_predictable P (Lp.coeFn_add V₁ V₂)).trans
      (((coeFn_toProg V₁).add (coeFn_toProg V₂)).symm.trans
        (ℱ.ae_eq_of_ae_eq_progressive P (Lp.coeFn_add _ _)).symm))
  map_smul' c V := ext_progressive_of_prod <|
    (coeFn_toProg (c • V)).trans ((ℱ.ae_eq_of_ae_eq_predictable P (Lp.coeFn_smul c V)).trans
      (((coeFn_toProg V).const_smul c).symm.trans
        (ℱ.ae_eq_of_ae_eq_progressive P (Lp.coeFn_smul c _)).symm))
  norm_map' V := by
    change ‖(memLp_progressive_of_predictableL2 V).toLp (V : ℝ≥0 × Ω → E)‖ = ‖V‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_progressive_eq_predictable V]

/-- Almost-everywhere agreement of `predictableToProgressiveL2` under `nnvolume.prod P`. -/
theorem predictableToProgressiveL2_ae_eq {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : PredictableL2 ℱ P E) :
    (predictableToProgressiveL2 ℱ P E V : ℝ≥0 × Ω → E) =ᵐ[nnvolume.prod P] V := coeFn_toProg V

/-- **Surjectivity of `predictableToProgressiveL2`** via Banach-space Steklov modification. -/
theorem surjective_predictableToProgressiveL2 (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) [SFinite P]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (predictableToProgressiveL2 ℱ P E) := by
  intro U; let u : ℝ≥0 → Ω → E := Function.curry (U : ℝ≥0 × Ω → E)
  have hU_sm : StronglyMeasurable[ℱ.progressive] (Function.uncurry u) := Lp.stronglyMeasurable U
  have hu_prog := (ℱ.stronglyMeasurable_progressive_iff (u := u)).mp hU_sm
  obtain ⟨v, hv, -, hv_ae⟩ := hu_prog.exists_isStronglyPredictable_ae_eq_prod P
  have hU_prod := (ℱ.memLp_progressiveHalfLineMeasure_iff P hU_sm 2).mp (Lp.memLp U)
  have hv_pred := (ℱ.memLp_predictableHalfLineMeasure_iff P hv 2).mpr (hU_prod.ae_eq hv_ae.symm)
  exact ⟨hv_pred.toLp (Function.uncurry v), ext_progressive_of_prod <|
    (predictableToProgressiveL2_ae_eq _).trans
      ((ℱ.ae_eq_of_ae_eq_predictable P hv_pred.coeFn_toLp).trans hv_ae)⟩

/-- **Surjective linear isometric equivalence** `PredictableL2 ℱ P E ≃ₗᵢ[ℝ] ProgressiveL2 ℱ P E`
for any Banach space `E` and `[SFinite P]`, without completeness or right-continuity on `ℱ`. -/
def predictableL2IsoProgressiveL2 (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) [SFinite P]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    PredictableL2 ℱ P E ≃ₗᵢ[ℝ] ProgressiveL2 ℱ P E :=
  LinearIsometryEquiv.ofSurjective (predictableToProgressiveL2 ℱ P E)
    (surjective_predictableToProgressiveL2 ℱ P E)

/-- Definitional formula for `ProbabilityTheory.predictableL2IsoProgressiveL2`. -/
theorem predictableL2IsoProgressiveL2_def (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) [SFinite P]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    predictableL2IsoProgressiveL2 ℱ P E =
      LinearIsometryEquiv.ofSurjective (predictableToProgressiveL2 ℱ P E)
        (surjective_predictableToProgressiveL2 ℱ P E) := (rfl)

/-- Applying `predictableL2IsoProgressiveL2` evaluates `predictableToProgressiveL2`. -/
@[simp, grind =]
theorem predictableL2IsoProgressiveL2_apply {ℱ : Filtration ℝ≥0 m} {P : Measure Ω} [SFinite P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (V : PredictableL2 ℱ P E) :
    predictableL2IsoProgressiveL2 ℱ P E V = predictableToProgressiveL2 ℱ P E V := (rfl)

/-- `predictableL2IsoProgressiveL2.symm U` agrees `(nnvolume.prod P)`-a.e. with `U`. -/
theorem predictableL2IsoProgressiveL2_symm_ae_eq {ℱ : Filtration ℝ≥0 m} {P : Measure Ω} [SFinite P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (U : ProgressiveL2 ℱ P E) :
    ((predictableL2IsoProgressiveL2 ℱ P E).symm U : ℝ≥0 × Ω → E) =ᵐ[nnvolume.prod P] U := by
  have h := predictableToProgressiveL2_ae_eq ((predictableL2IsoProgressiveL2 ℱ P E).symm U)
  have happ : predictableToProgressiveL2 ℱ P E ((predictableL2IsoProgressiveL2 ℱ P E).symm U) = U :=
    (predictableL2IsoProgressiveL2 ℱ P E).apply_symm_apply U
  rw [happ] at h; exact h.symm

end Isometry

namespace ProgressiveL2

section Banach

variable {Ω E : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
  [SFinite P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Canonical strongly predictable process representative `U.predictableRep : ℝ≥0 → Ω → E`
associated to `U : ProgressiveL2 ℱ P E` via `predictableL2IsoProgressiveL2.symm`. -/
def predictableRep (U : ProgressiveL2 ℱ P E) (t : ℝ≥0) (ω : Ω) : E :=
  (predictableL2IsoProgressiveL2 ℱ P E).symm U (t, ω)

/-- Definitional formula for `ProbabilityTheory.ProgressiveL2.predictableRep`. -/
theorem predictableRep_def (U : ProgressiveL2 ℱ P E) :
    U.predictableRep = fun t ω ↦ (predictableL2IsoProgressiveL2 ℱ P E).symm U (t, ω) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.ProgressiveL2.predictableRep`. -/
@[grind =]
theorem predictableRep_apply (U : ProgressiveL2 ℱ P E) (t : ℝ≥0) (ω : Ω) :
    U.predictableRep t ω = (predictableL2IsoProgressiveL2 ℱ P E).symm U (t, ω) := (rfl)

/-- `U.predictableRep` is literally `IsStronglyPredictable ℱ`. -/
theorem isStronglyPredictable_predictableRep (U : ProgressiveL2 ℱ P E) :
    IsStronglyPredictable ℱ U.predictableRep :=
  Lp.stronglyMeasurable ((predictableL2IsoProgressiveL2 ℱ P E).symm U)

/-- `U.predictableRep` is strongly progressively measurable. -/
theorem isStronglyProgressive_predictableRep (U : ProgressiveL2 ℱ P E) :
    IsStronglyProgressive ℱ U.predictableRep :=
  U.isStronglyPredictable_predictableRep.isStronglyProgressive

/-- `Function.uncurry U.predictableRep` agrees `(nnvolume.prod P)`-a.e. with `U`. -/
theorem predictableRep_ae_eq (U : ProgressiveL2 ℱ P E) :
    Function.uncurry U.predictableRep =ᵐ[nnvolume.prod P] U :=
  predictableL2IsoProgressiveL2_symm_ae_eq U

/-- `Function.uncurry U.predictableRep` belongs to `MemLp · 2 (nnvolume.prod P)`. -/
theorem memLp_predictableRep (U : ProgressiveL2 ℱ P E) :
    MemLp (Function.uncurry U.predictableRep) 2 (nnvolume.prod P) :=
  (ℱ.memLp_predictableHalfLineMeasure_iff P U.isStronglyPredictable_predictableRep 2).mp
    (Lp.memLp ((predictableL2IsoProgressiveL2 ℱ P E).symm U))

/-- Almost-everywhere vanishing of `(0 : ProgressiveL2 ℱ P E).predictableRep`. -/
theorem predictableRep_zero_ae_eq :
    Function.uncurry (0 : ProgressiveL2 ℱ P E).predictableRep =ᵐ[nnvolume.prod P] 0 := by
  change ((predictableL2IsoProgressiveL2 ℱ P E).symm 0 : ℝ≥0 × Ω → E) =ᵐ[nnvolume.prod P] 0
  rw [map_zero]; exact ℱ.ae_eq_of_ae_eq_predictable P (Lp.coeFn_zero E 2 _)

/-- Almost-everywhere additivity of `predictableRep`. -/
theorem predictableRep_add_ae_eq (U₁ U₂ : ProgressiveL2 ℱ P E) :
    Function.uncurry (U₁ + U₂).predictableRep =ᵐ[nnvolume.prod P]
      Function.uncurry U₁.predictableRep + Function.uncurry U₂.predictableRep := by
  let iso := (predictableL2IsoProgressiveL2 ℱ P E).symm
  change (iso (U₁ + U₂) : ℝ≥0 × Ω → E) =ᵐ[nnvolume.prod P] _
  rw [map_add]; exact ℱ.ae_eq_of_ae_eq_predictable P (Lp.coeFn_add _ _)

/-- Almost-everywhere scalar-multiplication compatibility of `predictableRep`. -/
theorem predictableRep_smul_ae_eq (c : ℝ) (U : ProgressiveL2 ℱ P E) :
    Function.uncurry (c • U).predictableRep =ᵐ[nnvolume.prod P]
      c • Function.uncurry U.predictableRep := by
  let iso := (predictableL2IsoProgressiveL2 ℱ P E).symm
  change (iso (c • U) : ℝ≥0 × Ω → E) =ᵐ[nnvolume.prod P] _
  rw [map_smul]; exact ℱ.ae_eq_of_ae_eq_predictable P (Lp.coeFn_smul c _)

/-- Almost-everywhere subtraction compatibility of `predictableRep`. -/
theorem predictableRep_sub_ae_eq (U₁ U₂ : ProgressiveL2 ℱ P E) :
    Function.uncurry (U₁ - U₂).predictableRep =ᵐ[nnvolume.prod P]
      Function.uncurry U₁.predictableRep - Function.uncurry U₂.predictableRep := by
  let iso := (predictableL2IsoProgressiveL2 ℱ P E).symm
  change (iso (U₁ - U₂) : ℝ≥0 × Ω → E) =ᵐ[nnvolume.prod P] _
  rw [map_sub]; exact ℱ.ae_eq_of_ae_eq_predictable P (Lp.coeFn_sub _ _)

private lemma eLpNorm_two_toReal_sq {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {g : α → F} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  let gNorm : Lp ℝ 2 μ := hg.norm.toLp (fun x ↦ ‖g x‖)
  have hnorm : ‖gNorm‖ = (eLpNorm g 2 μ).toReal := by
    rw [Lp.norm_toLp, eLpNorm_norm g hg.aestronglyMeasurable]
  rw [← hnorm, ← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hg.norm.coeFn_toLp] with x hx; simp [gNorm, hx, sq]

/-- Squared $L^2_w$ norm of `U` as the product Bochner integral of `‖U.predictableRep‖ ^ 2`. -/
theorem norm_sq_eq_integral_prod (U : ProgressiveL2 ℱ P E) :
    ‖U‖ ^ 2 = ∫ p, ‖U.predictableRep p.1 p.2‖ ^ 2 ∂(nnvolume.prod P) := by
  have hiso := ((predictableL2IsoProgressiveL2 ℱ P E).symm.norm_map U).symm
  have heq : eLpNorm (((predictableL2IsoProgressiveL2 ℱ P E).symm U : PredictableL2 ℱ P E) :
      ℝ≥0 × Ω → E) 2 (ℱ.predictableHalfLineMeasure P) =
        eLpNorm (Function.uncurry U.predictableRep) 2 (nnvolume.prod P) := by
    change eLpNorm (Function.uncurry U.predictableRep) 2 (ℱ.predictableHalfLineMeasure P) = _
    rw [ℱ.predictableHalfLineMeasure_def P,
      eLpNorm_trim ℱ.predictable_le_prod U.isStronglyPredictable_predictableRep]
  rw [hiso, Lp.norm_def, heq]; exact eLpNorm_two_toReal_sq U.memLp_predictableRep

/-- Squared $L^2_w$ norm of `U` as the iterated time-sample Bochner integral. -/
theorem norm_sq_eq_integral_iterated (U : ProgressiveL2 ℱ P E) :
    ‖U‖ ^ 2 = ∫ t, (∫ ω, ‖U.predictableRep t ω‖ ^ 2 ∂P) ∂nnvolume := by
  rw [U.norm_sq_eq_integral_prod]
  exact integral_prod _ ((memLp_two_iff_integrable_sq_norm
    U.memLp_predictableRep.aestronglyMeasurable).mp U.memLp_predictableRep)

end Banach

section Constructor

variable {Ω E : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
  [NormedAddCommGroup E]

/-- Construct an element of `ProgressiveL2 ℱ P E` from a raw strongly progressive process `u`. -/
def ofProg {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u)
    (hLp : MemLp (Function.uncurry u) 2 (nnvolume.prod P)) : ProgressiveL2 ℱ P E :=
  ((ℱ.memLp_progressiveHalfLineMeasure_iff P
    (ℱ.stronglyMeasurable_progressive_iff.mpr hu) 2).mpr hLp).toLp (Function.uncurry u)

/-- Definitional formula for `ProbabilityTheory.ProgressiveL2.ofProg`. -/
theorem ofProg_def {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u)
    (hLp : MemLp (Function.uncurry u) 2 (nnvolume.prod P)) :
    ofProg hu hLp = ((ℱ.memLp_progressiveHalfLineMeasure_iff P
      (ℱ.stronglyMeasurable_progressive_iff.mpr hu) 2).mpr hLp).toLp (Function.uncurry u) := (rfl)

/-- `ofProg hu hLp` agrees `(nnvolume.prod P)`-a.e. with `Function.uncurry u`. -/
theorem ofProg_ae_eq {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u)
    (hLp : MemLp (Function.uncurry u) 2 (nnvolume.prod P)) :
    (ofProg hu hLp : ℝ≥0 × Ω → E) =ᵐ[nnvolume.prod P] Function.uncurry u :=
  ℱ.ae_eq_of_ae_eq_progressive P ((ℱ.memLp_progressiveHalfLineMeasure_iff P
    (ℱ.stronglyMeasurable_progressive_iff.mpr hu) 2).mpr hLp).coeFn_toLp

/-- The zero process embeds to `0 : ProgressiveL2 ℱ P E`. -/
@[simp, grind =]
theorem ofProg_zero (hu : IsStronglyProgressive ℱ (0 : ℝ≥0 → Ω → E))
    (hLp : MemLp (Function.uncurry (0 : ℝ≥0 → Ω → E)) 2 (nnvolume.prod P)) :
    ofProg hu hLp = 0 := by rw [ofProg_def]; exact MemLp.toLp_zero _

/-- Addition compatibility of `ofProg`. -/
theorem ofProg_add {u₁ u₂ : ℝ≥0 → Ω → E} (hu₁ : IsStronglyProgressive ℱ u₁)
    (hu₂ : IsStronglyProgressive ℱ u₂) (hLp₁ : MemLp (Function.uncurry u₁) 2 (nnvolume.prod P))
    (hLp₂ : MemLp (Function.uncurry u₂) 2 (nnvolume.prod P)) :
    ofProg (hu₁.add hu₂)
      (show MemLp (Function.uncurry (u₁ + u₂)) 2 (nnvolume.prod P) from hLp₁.add hLp₂) =
      ofProg hu₁ hLp₁ + ofProg hu₂ hLp₂ := by
  rw [ofProg_def, ofProg_def, ofProg_def, ← MemLp.toLp_add]; rfl

/-- Scalar-multiplication compatibility of `ofProg`. -/
theorem ofProg_smul [NormedSpace ℝ E] (c : ℝ) {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u)
    (hu_smul : IsStronglyProgressive ℱ (c • u))
    (hLp : MemLp (Function.uncurry u) 2 (nnvolume.prod P)) :
    ofProg hu_smul (show MemLp (Function.uncurry (c • u)) 2 (nnvolume.prod P) from hLp.const_smul c)
      = c • ofProg hu hLp := by
  rw [ofProg_def, ofProg_def, ← MemLp.toLp_const_smul]; rfl

/-- Subtraction compatibility of `ofProg`. -/
theorem ofProg_sub {u₁ u₂ : ℝ≥0 → Ω → E} (hu₁ : IsStronglyProgressive ℱ u₁)
    (hu₂ : IsStronglyProgressive ℱ u₂) (hLp₁ : MemLp (Function.uncurry u₁) 2 (nnvolume.prod P))
    (hLp₂ : MemLp (Function.uncurry u₂) 2 (nnvolume.prod P)) :
    ofProg (hu₁.sub hu₂)
      (show MemLp (Function.uncurry (u₁ - u₂)) 2 (nnvolume.prod P) from hLp₁.sub hLp₂) =
      ofProg hu₁ hLp₁ - ofProg hu₂ hLp₂ := by
  rw [ofProg_def, ofProg_def, ofProg_def, ← MemLp.toLp_sub]; rfl

/-- `(ofProg hu hLp).predictableRep` agrees `(nnvolume.prod P)`-a.e. with `u`. -/
theorem predictableRep_ofProg_ae_eq [SFinite P] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u)
    (hLp : MemLp (Function.uncurry u) 2 (nnvolume.prod P)) :
    Function.uncurry (ofProg hu hLp).predictableRep =ᵐ[nnvolume.prod P] Function.uncurry u :=
  (ofProg hu hLp).predictableRep_ae_eq.trans (ofProg_ae_eq hu hLp)

/-- Squared norm of `ofProg hu hLp` as the product Bochner integral of `‖u‖ ^ 2`. -/
theorem norm_sq_ofProg {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u)
    (hLp : MemLp (Function.uncurry u) 2 (nnvolume.prod P)) :
    ‖ofProg hu hLp‖ ^ 2 = ∫ p, ‖u p.1 p.2‖ ^ 2 ∂(nnvolume.prod P) := by
  rw [ofProg_def, Lp.norm_toLp, ℱ.progressiveHalfLineMeasure_def P,
    eLpNorm_trim ℱ.progressive_le_prod (ℱ.stronglyMeasurable_progressive_iff.mpr hu)]
  exact eLpNorm_two_toReal_sq hLp

end Constructor

/-! ### Section 2b: Deterministic embedding, short-pulse inputs, and horizon truncations -/

section DeterministicAndTruncation

private lemma measurePreserving_fst_progressiveHalfLineMeasure {Ω : Type*} {m : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 m) (P : Measure Ω) [IsProbabilityMeasure P] :
    @MeasurePreserving (ℝ≥0 × Ω) ℝ≥0 ℱ.progressive _ Prod.fst
      (ℱ.progressiveHalfLineMeasure P) nnvolume := by
  have hprod (s : Set ℝ≥0) (hs : MeasurableSet s) :
      (nnvolume.prod P) (Prod.fst ⁻¹' s) = nnvolume s := by
    rw [← Measure.map_apply measurable_fst hs,
      (measurePreserving_fst (μ := nnvolume) (ν := P)).map_eq]
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.progressive
  have hfst : Measurable Prod.fst :=
    ℱ.measurable_fst_predictable.mono ℱ.predictable_le_progressive le_rfl
  refine ⟨hfst, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hfst hs, ℱ.progressiveHalfLineMeasure_apply P (hs.preimage hfst),
    hprod s hs]

/-- Linear isometric embedding of deterministic half-line signals `Lp E 2 nnvolume` into
`ProgressiveL2 ℱ P E` via pullback along `Prod.fst : ℝ≥0 × Ω → ℝ≥0`. -/
def ofDeterministic {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 m) (P : Measure Ω)
    [IsProbabilityMeasure P] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E 2 nnvolume →ₗᵢ[ℝ] ProgressiveL2 ℱ P E :=
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.progressive
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_progressiveHalfLineMeasure ℱ P)

/-- `ofDeterministic ℱ P E f` agrees `(nnvolume.prod P)`-a.e. with `(t, ω) ↦ f t`. -/
theorem ofDeterministic_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Lp E 2 nnvolume) :
    (ofDeterministic ℱ P E f : ℝ≥0 × Ω → E) =ᵐ[nnvolume.prod P] fun p ↦ f p.1 := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.progressive
  exact ℱ.ae_eq_of_ae_eq_progressive P
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_fst_progressiveHalfLineMeasure ℱ P))

/-- Strong progressive measurability of the deterministic short-pulse process
`(t, ω) ↦ 1_{(0, δ]}(t) • √(δ⁻¹) • v`. -/
theorem isStronglyProgressive_shortPulse {Ω : Type*} {m : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ≥0) (v : E) :
    IsStronglyProgressive ℱ
      (fun t (_ : Ω) ↦ (Ioc 0 δ).indicator (fun _ ↦ ((δ : ℝ)⁻¹).sqrt • v) t) := by
  have hpred : IsStronglyPredictable ℱ
      (fun t (_ : Ω) ↦ (Ioc 0 δ).indicator (fun _ ↦ ((δ : ℝ)⁻¹).sqrt • v) t) := by
    have heq : Function.uncurry
        (fun t (_ : Ω) ↦ (Ioc 0 δ).indicator (fun _ ↦ ((δ : ℝ)⁻¹).sqrt • v) t) =
        {p : ℝ≥0 × Ω | p.1 ∈ Ioc (0 : ℝ≥0) δ}.indicator (fun _ ↦ ((δ : ℝ)⁻¹).sqrt • v) := by
      ext ⟨t, _⟩; simp [indicator_apply]
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [IsStronglyPredictable, heq]
    exact stronglyMeasurable_const.indicator
      (measurableSet_Ioc.preimage ℱ.measurable_fst_predictable)
  exact hpred.isStronglyProgressive

/-- Square-integrability on `nnvolume.prod P` of the deterministic short-pulse process. -/
theorem memLp_shortPulse {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ≥0) (v : E) : MemLp (Function.uncurry
      (fun t (_ : Ω) ↦ (Ioc 0 δ).indicator (fun _ ↦ ((δ : ℝ)⁻¹).sqrt • v) t))
      2 (nnvolume.prod P) := by
  have heq : Function.uncurry
      (fun t (_ : Ω) ↦ (Ioc 0 δ).indicator (fun _ ↦ ((δ : ℝ)⁻¹).sqrt • v) t) =
      (Ioc (0 : ℝ≥0) δ ×ˢ (univ : Set Ω)).indicator (fun _ ↦ ((δ : ℝ)⁻¹).sqrt • v) := by
    ext ⟨t, _⟩; simp [indicator_apply]
  rw [heq]
  refine memLp_indicator_const 2 (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet _
    (Or.inr ?_)
  rw [Measure.prod_prod, nnvolume_Ioc, measure_univ, mul_one]; exact ENNReal.coe_ne_top

/-- Deterministic short-pulse test input `(t, ω) ↦ 1_{(0, δ]}(t) • √(δ⁻¹) • v` in
`ProgressiveL2 ℱ P E`. -/
def shortPulse {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 m) (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ≥0) (v : E) : ProgressiveL2 ℱ P E :=
  ofProg (isStronglyProgressive_shortPulse ℱ δ v) (memLp_shortPulse P δ v)

/-- Definitional formula for `ProbabilityTheory.ProgressiveL2.shortPulse`. -/
theorem shortPulse_def {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 m) (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ≥0) (v : E) : shortPulse ℱ P δ v =
      ofProg (isStronglyProgressive_shortPulse ℱ δ v) (memLp_shortPulse P δ v) := (rfl)

/-- For every `δ > 0` and `v : E`, `shortPulse ℱ P δ v` has exact $L^2_w$ norm `‖v‖`. -/
@[simp, grind =]
theorem norm_shortPulse {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ≥0} (hδ : 0 < δ) (v : E) : ‖shortPulse ℱ P δ v‖ = ‖v‖ := by
  have hδr : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [shortPulse_def, norm_sq_ofProg]
  have hfn : (fun p : ℝ≥0 × Ω ↦
      ‖(Ioc (0 : ℝ≥0) δ).indicator (fun _ ↦ ((δ : ℝ)⁻¹).sqrt • v) p.1‖ ^ 2) =
      (Ioc (0 : ℝ≥0) δ ×ˢ (univ : Set Ω)).indicator (fun _ ↦ (δ : ℝ)⁻¹ * ‖v‖ ^ 2) := by
    ext ⟨t, _⟩; by_cases ht : t ∈ Ioc (0 : ℝ≥0) δ
    · simp [ht, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    · simp [ht]
  rw [hfn, integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), setIntegral_const,
    smul_eq_mul, Measure.real, Measure.prod_prod, nnvolume_Ioc, tsub_zero, measure_univ, mul_one,
    ENNReal.coe_toReal]
  field_simp [hδr.ne']

/-- `(shortPulse ℱ P δ v).predictableRep` agrees `(nnvolume.prod P)`-a.e. with the explicit
short-pulse indicator formula. -/
theorem ae_shortPulse_predictableRep {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (δ : ℝ≥0) (v : E) :
    Function.uncurry (shortPulse ℱ P δ v).predictableRep =ᵐ[nnvolume.prod P]
      fun p ↦ (Ioc 0 δ).indicator (fun _ ↦ ((δ : ℝ)⁻¹).sqrt • v) p.1 :=
  predictableRep_ofProg_ae_eq (isStronglyProgressive_shortPulse ℱ δ v) (memLp_shortPulse P δ v)

section Truncate

variable {Ω E : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma measurableSet_prog_Ioc_univ (T : ℝ≥0) :
    MeasurableSet[ℱ.progressive] (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)) :=
  ℱ.predictable_le_progressive _ (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

private def truncateIocLinear (T : ℝ≥0) : ProgressiveL2 ℱ P E →ₗ[ℝ] ProgressiveL2 ℱ P E :=
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.progressive
  let S : Set (ℝ≥0 × Ω) := Ioc 0 T ×ˢ univ
  let hS := (measurableSet_prog_Ioc_univ (ℱ := ℱ) T).nullMeasurableSet
  { toFun U := ((Lp.memLp U).indicator hS).toLp (S.indicator (U : ℝ≥0 × Ω → E))
    map_add' U₁ U₂ := by
      have hmid : S.indicator ((U₁ + U₂ : ProgressiveL2 ℱ P E) : ℝ≥0 × Ω → E)
          =ᵐ[ℱ.progressiveHalfLineMeasure P] S.indicator U₁ + S.indicator U₂ := by
        rw [← indicator_add']; exact (Lp.coeFn_add U₁ U₂).indicator
      exact Lp.ext_iff.mpr <| (MemLp.coeFn_toLp ((Lp.memLp (U₁ + U₂)).indicator hS)).trans <|
        hmid.trans (((MemLp.coeFn_toLp ((Lp.memLp U₁).indicator hS)).add
          (MemLp.coeFn_toLp ((Lp.memLp U₂).indicator hS))).symm.trans (Lp.coeFn_add _ _).symm)
    map_smul' c U := by
      dsimp only [RingHom.id_apply]
      have hmid : S.indicator ((c • U : ProgressiveL2 ℱ P E) : ℝ≥0 × Ω → E)
          =ᵐ[ℱ.progressiveHalfLineMeasure P] c • S.indicator U := by
        rw [Pi.smul_def, ← indicator_const_smul]; exact (Lp.coeFn_smul c U).indicator
      exact Lp.ext_iff.mpr <| (MemLp.coeFn_toLp ((Lp.memLp (c • U)).indicator hS)).trans <|
        hmid.trans (((MemLp.coeFn_toLp ((Lp.memLp U).indicator hS)).const_smul c).symm.trans
          (Lp.coeFn_smul c _).symm) }

/-- Continuous $\mathbb{R}$-linear horizon-truncation operator multiplying `U : ProgressiveL2 ℱ P E`
by $\mathbf{1}_{(0, T]}(t)$. -/
def truncateIoc (T : ℝ≥0) : ProgressiveL2 ℱ P E →L[ℝ] ProgressiveL2 ℱ P E :=
  (truncateIocLinear (ℱ := ℱ) (P := P) (E := E) T).mkContinuous 1 fun U ↦ by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.progressive
    have hS := (measurableSet_prog_Ioc_univ (ℱ := ℱ) T).nullMeasurableSet (μ :=
      ℱ.progressiveHalfLineMeasure P)
    change ‖((Lp.memLp U).indicator hS).toLp ((Ioc 0 T ×ˢ univ).indicator (U : ℝ≥0 × Ω → E))‖ ≤
      1 * ‖U‖
    rw [Lp.norm_toLp, one_mul, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp U).eLpNorm_lt_top.ne (eLpNorm_indicator_le _ hS)

/-- `truncateIoc T U` agrees `(nnvolume.prod P)`-a.e. with `(t, ω) ↦ 1_{(0, T]}(t) • U (t, ω)`. -/
theorem truncateIoc_ae_eq (T : ℝ≥0) (U : ProgressiveL2 ℱ P E) :
    (truncateIoc T U : ℝ≥0 × Ω → E) =ᵐ[nnvolume.prod P]
      fun p ↦ (Ioc 0 T).indicator (fun t ↦ U (t, p.2)) p.1 := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.progressive
  have hS := (measurableSet_prog_Ioc_univ (ℱ := ℱ) T).nullMeasurableSet (μ :=
    ℱ.progressiveHalfLineMeasure P)
  filter_upwards [ℱ.ae_eq_of_ae_eq_progressive P (MemLp.coeFn_toLp ((Lp.memLp U).indicator hS))]
    with ⟨t, ω⟩ h
  simpa only [truncateIoc, LinearMap.mkContinuous_apply, truncateIocLinear, LinearMap.coe_mk,
    AddHom.coe_mk, mem_prod, mem_univ, and_true, indicator_apply] using h

/-- Horizon truncation `truncateIoc T` is idempotent. -/
@[simp, grind =]
theorem truncateIoc_idem (T : ℝ≥0) (U : ProgressiveL2 ℱ P E) :
    truncateIoc T (truncateIoc T U) = truncateIoc T U := by
  refine ext_progressive_of_prod ?_
  filter_upwards [truncateIoc_ae_eq T (truncateIoc T U), truncateIoc_ae_eq T U] with ⟨t, ω⟩ h1 h2
  by_cases ht : t ∈ Ioc (0 : ℝ≥0) T <;> simp [h1, h2, ht]

/-- Operator-norm contractivity `‖truncateIoc T‖ ≤ 1`. -/
theorem opNorm_truncateIoc_le (T : ℝ≥0) :
    ‖(truncateIoc T : ProgressiveL2 ℱ P E →L[ℝ] ProgressiveL2 ℱ P E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Squared norm of `truncateIoc T U` as the restricted iterated integral over `Ioc 0 T`. -/
theorem norm_sq_truncateIoc [SFinite P] [CompleteSpace E] (T : ℝ≥0) (U : ProgressiveL2 ℱ P E) :
    ‖truncateIoc T U‖ ^ 2 = ∫ s in Ioc 0 T, (∫ ω, ‖U.predictableRep s ω‖ ^ 2 ∂P) ∂nnvolume := by
  rw [(truncateIoc T U).norm_sq_eq_integral_prod]
  have hae : (fun p : ℝ≥0 × Ω ↦ ‖(truncateIoc T U).predictableRep p.1 p.2‖ ^ 2) =ᵐ[nnvolume.prod P]
      (Ioc 0 T ×ˢ (univ : Set Ω)).indicator (fun p ↦ ‖U.predictableRep p.1 p.2‖ ^ 2) := by
    filter_upwards [(truncateIoc T U).predictableRep_ae_eq, truncateIoc_ae_eq T U,
      U.predictableRep_ae_eq] with ⟨t, ω⟩ h1 h2 h3
    change ‖(truncateIoc T U).predictableRep t ω‖ ^ 2 = _
    have h1' : (truncateIoc T U).predictableRep t ω = truncateIoc T U (t, ω) := h1
    have h3' : U.predictableRep t ω = U (t, ω) := h3
    by_cases ht : t ∈ Ioc (0 : ℝ≥0) T <;> simp [h1', h2, h3', ht]
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦ ‖U.predictableRep p.1 p.2‖ ^ 2)
      ((nnvolume.restrict (Ioc 0 T)).prod P) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ((memLp_two_iff_integrable_sq_norm U.memLp_predictableRep.aestronglyMeasurable).mp
      U.memLp_predictableRep).restrict
  rw [integral_congr_ae hae, integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ, integral_prod _ hint]

/-- Monotone/dominated horizon convergence `‖truncateIoc T U‖ ^ 2 → ‖U‖ ^ 2` as `T → ∞`. -/
theorem tendsto_norm_sq_truncateIoc [SFinite P] [CompleteSpace E] (U : ProgressiveL2 ℱ P E) :
    Tendsto (fun T : ℝ≥0 ↦ ‖truncateIoc T U‖ ^ 2) atTop (𝓝 (‖U‖ ^ 2)) := by
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω, ‖U.predictableRep s ω‖ ^ 2 ∂P
  have hg_nn (s : ℝ≥0) : 0 ≤ g s := integral_nonneg fun _ ↦ sq_nonneg _
  have hint_full := (memLp_two_iff_integrable_sq_norm
    U.memLp_predictableRep.aestronglyMeasurable).mp U.memLp_predictableRep
  have hg_int : Integrable g nnvolume :=
    hint_full.integral_norm_prod_left.congr (Eventually.of_forall fun _ ↦
      integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_of_nonneg (sq_nonneg _)]))
  simp_rw [norm_sq_truncateIoc, U.norm_sq_eq_integral_iterated,
    ← integral_indicator (μ := nnvolume) measurableSet_Ioc]
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun T ↦ Eventually.of_forall fun s ↦ ?_) hg_int ?_
  · rw [norm_indicator_eq_indicator_norm]
    by_cases hs : s ∈ Ioc (0 : ℝ≥0) T
    · rw [indicator_of_mem hs, Real.norm_of_nonneg (hg_nn s)]
    · rw [indicator_of_notMem hs]; exact hg_nn s
  · have h0 : {s : ℝ≥0 | ¬ (0 : ℝ≥0) < s} = {0} := by ext s; simp
    have hpos : ∀ᵐ s ∂nnvolume, (0 : ℝ≥0) < s := by rw [ae_iff, h0]; exact measure_singleton 0
    filter_upwards [hpos] with s hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop s] with T hT
    have hmem : s ∈ Ioc (0 : ℝ≥0) T := ⟨hs, hT⟩
    exact (indicator_of_mem hmem g).symm

end Truncate
end DeterministicAndTruncation

/-! ### Section 3: Euclidean specialization, Brownian integrability, and $L^2(P)$ drift bounds -/

section Euclidean

variable {Ω q n : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
  [SFinite P] [Fintype q] [Fintype n]

/-- Every coordinate `(U.predictableRep t ω).ofLp i` belongs to `TauCeti.BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_predictableRep_coord (U : ProgressiveL2 ℱ P (EuclideanSpace ℝ q))
    (i : q) : BrownianIntegrable ℱ P (fun t ω ↦ (U.predictableRep t ω).ofLp i) where
  isStronglyPredictable :=
    (PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable U.isStronglyPredictable_predictableRep
  memLp T := by
    have hcoord := (EuclideanSpace.proj i : EuclideanSpace ℝ q →L[ℝ] ℝ).comp_memLp'
      U.memLp_predictableRep
    have hrest := hcoord.restrict (Ioc 0 T ×ˢ (univ : Set Ω))
    rw [← Measure.restrict_prod_eq_prod_univ] at hrest
    rwa [show (0 : ℝ) = ((0 : ℝ≥0) : ℝ) from rfl,
      Measure.comap_coe_nnreal_restrict_Ioc volume 0 T, ← nnvolume_def]

/-- Every coordinate `(U.predictableRep t ω).ofLp i` satisfies `LocallyBrownianIntegrable ℱ P`. -/
theorem locallyBrownianIntegrable_predictableRep_coord
    (U : ProgressiveL2 ℱ P (EuclideanSpace ℝ q)) (i : q) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ (U.predictableRep t ω).ofLp i) :=
  (U.brownianIntegrable_predictableRep_coord i).locallyBrownianIntegrable

private lemma ae_memLp_coord_Ioc (U : ProgressiveL2 ℱ P (EuclideanSpace ℝ q)) :
    ∀ᵐ ω ∂P, ∀ (i : q) (T : ℝ≥0),
      MemLp (fun s ↦ (U.predictableRep s ω).ofLp i) 2 (nnvolume.restrict (Ioc 0 T)) := by
  rw [ae_all_iff]; intro i
  filter_upwards [(U.locallyBrownianIntegrable_predictableRep_coord i).ae_memLp] with ω hω T
  have h := hω T
  rwa [show (0 : ℝ) = ((0 : ℝ≥0) : ℝ) from rfl,
    Measure.comap_coe_nnreal_restrict_Ioc volume 0 T, ← nnvolume_def] at h

/-- Outside a single `P`-null set, `s ↦ B *ᵥ (U.predictableRep s ω).ofLp` is Bochner integrable on
`(0, T]` with respect to `TauCeti.nnvolume` simultaneously for all `T : ℝ≥0`. -/
theorem ae_integrableOn_mulVec_predictableRep (U : ProgressiveL2 ℱ P (EuclideanSpace ℝ q))
    (B : Matrix n q ℝ) : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ B *ᵥ (U.predictableRep s ω).ofLp) (Ioc 0 T) nnvolume := by
  filter_upwards [U.ae_memLp_coord_Ioc] with ω hω T
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  rw [IntegrableOn, integrable_pi_iff]; intro j; simp only [Matrix.mulVec, dotProduct]
  exact integrable_finsetSum _ fun i _ ↦ ((hω i T).integrable one_le_two).const_mul (B j i)

/-- The running linear control-drift integral is strongly progressively measurable on `ℱ`. -/
theorem isStronglyProgressive_integral_mulVec_predictableRep
    (U : ProgressiveL2 ℱ P (EuclideanSpace ℝ q)) (B : Matrix n q ℝ) :
    IsStronglyProgressive ℱ
      (fun t ω ↦ ∫ s in Ioc 0 t, B *ᵥ (U.predictableRep s ω).ofLp ∂nnvolume) := by
  have hcont : Continuous (fun v : EuclideanSpace ℝ q ↦ B *ᵥ v.ofLp) :=
    continuous_pi fun j ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i)
  have hprog : IsStronglyProgressive ℱ (fun s ω ↦ B *ᵥ (U.predictableRep s ω).ofLp) :=
    fun T ↦ hcont.comp_stronglyMeasurable (U.isStronglyProgressive_predictableRep T)
  exact hprog.integral_Ioc nnvolume 0

private lemma sq_setIntegral_Ioc_le_mul_setIntegral_sq {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : MemLp f 2 (nnvolume.restrict (Ioc 0 t))) :
    (∫ s in Ioc 0 t, f s ∂nnvolume) ^ 2 ≤ (t : ℝ) * ∫ s in Ioc 0 t, (f s) ^ 2 ∂nnvolume := by
  rcases eq_zero_or_pos t with rfl | ht; · simp
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hvol : nnvolume.real (Ioc 0 t) = (t : ℝ) := by
    rw [Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
  let c : ℝ := (∫ s in Ioc 0 t, f s ∂nnvolume) / (t : ℝ)
  have hf2 : IntegrableOn (fun s ↦ (f s) ^ 2) (Ioc 0 t) nnvolume := hf.integrable_sq
  have hf2c : IntegrableOn (fun s ↦ (2 * c) * f s) (Ioc 0 t) nnvolume :=
    (hf.integrable one_le_two).const_mul (2 * c)
  have hsub : IntegrableOn (fun s ↦ (f s) ^ 2 - (2 * c) * f s) (Ioc 0 t) nnvolume := hf2.sub hf2c
  have hc : IntegrableOn (fun _ ↦ c ^ 2) (Ioc 0 t) nnvolume :=
    integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have hnonneg : 0 ≤ ∫ s in Ioc 0 t, (f s - c) ^ 2 ∂nnvolume := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ s in Ioc 0 t, (f s - c) ^ 2 ∂nnvolume =
      (∫ s in Ioc 0 t, (f s) ^ 2 ∂nnvolume) - (∫ s in Ioc 0 t, f s ∂nnvolume) ^ 2 / (t : ℝ) := by
    simp_rw [show ∀ s, (f s - c) ^ 2 = ((f s) ^ 2 - (2 * c) * f s) + c ^ 2 by intro s; ring]
    rw [integral_add hsub hc, integral_sub hf2 hf2c, integral_const_mul, setIntegral_const,
      smul_eq_mul, hvol]; dsimp only [c]; field_simp [ht_pos.ne']; ring
  rw [hexp, sub_nonneg, div_le_iff₀ ht_pos] at hnonneg; linarith

omit [Fintype n] in
private lemma mulVec_coord_sq_le_row_mul_norm_sq (B : Matrix n q ℝ) (v : EuclideanSpace ℝ q)
    (j : n) : ((B *ᵥ v.ofLp) j) ^ 2 ≤ (∑ i : q, B j i ^ 2) * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ B j i) (fun i ↦ v i)

private lemma integrable_norm_sq_Ioc_prod (U : ProgressiveL2 ℱ P (EuclideanSpace ℝ q)) (t : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ‖U.predictableRep p.1 p.2‖ ^ 2)
      ((nnvolume.restrict (Ioc 0 t)).prod P) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact ((memLp_two_iff_integrable_sq_norm U.memLp_predictableRep.aestronglyMeasurable).mp
    U.memLp_predictableRep).restrict

private lemma integrable_setIntegral_norm_sq (U : ProgressiveL2 ℱ P (EuclideanSpace ℝ q))
    (t : ℝ≥0) : Integrable (fun ω ↦ ∫ s in Ioc 0 t, ‖U.predictableRep s ω‖ ^ 2 ∂nnvolume) P := by
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  exact (U.integrable_norm_sq_Ioc_prod t).integral_norm_prod_right.congr (Eventually.of_forall
    fun _ ↦ integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp [Real.norm_of_nonneg (sq_nonneg _)]))

private lemma ae_coord_sq_integral_le (U : ProgressiveL2 ℱ P (EuclideanSpace ℝ q))
    (B : Matrix n q ℝ) (t : ℝ≥0) : ∀ᵐ ω ∂P, ∀ j : n,
      ((∫ s in Ioc 0 t, B *ᵥ (U.predictableRep s ω).ofLp ∂nnvolume) j) ^ 2 ≤
        (t : ℝ) * (∑ i : q, B j i ^ 2) * ∫ s in Ioc 0 t, ‖U.predictableRep s ω‖ ^ 2 ∂nnvolume := by
  filter_upwards [U.ae_memLp_coord_Ioc, U.ae_integrableOn_mulVec_predictableRep B]
    with ω hω hintω j
  have hmem_j : MemLp (fun s ↦ (B *ᵥ (U.predictableRep s ω).ofLp) j) 2
      (nnvolume.restrict (Ioc 0 t)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun i _ ↦ (hω i t).const_mul (B j i)
  have hint_norm : IntegrableOn (fun s ↦ ‖U.predictableRep s ω‖ ^ 2) (Ioc 0 t) nnvolume := by
    rw [show (fun s ↦ ‖U.predictableRep s ω‖ ^ 2) =
      fun s ↦ ∑ i : q, ((U.predictableRep s ω).ofLp i) ^ 2 by ext s; simp [PiLp.norm_sq_eq_of_L2],
      IntegrableOn]
    exact integrable_finsetSum _ fun i _ ↦ (hω i t).integrable_sq
  have heval :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).integral_comp_comm (hintω t)).symm
  change (∫ s in Ioc 0 t, B *ᵥ (U.predictableRep s ω).ofLp ∂nnvolume) j =
    ∫ s in Ioc 0 t, (B *ᵥ (U.predictableRep s ω).ofLp) j ∂nnvolume at heval
  rw [heval]; refine (sq_setIntegral_Ioc_le_mul_setIntegral_sq hmem_j).trans ?_
  refine (mul_le_mul_of_nonneg_left (integral_mono hmem_j.integrable_sq (hint_norm.const_mul _)
    fun s ↦ mulVec_coord_sq_le_row_mul_norm_sq B _ j) t.coe_nonneg).trans_eq ?_
  rw [integral_const_mul, mul_assoc]

/-- Every coordinate `j : n` of the running linear control-drift integral at `t` is in `L^2(P)`. -/
theorem memLp_integral_mulVec_predictableRep_coord
    (U : ProgressiveL2 ℱ P (EuclideanSpace ℝ q)) (B : Matrix n q ℝ) (j : n) (t : ℝ≥0) :
    MemLp (fun ω ↦ (∫ s in Ioc 0 t, B *ᵥ (U.predictableRep s ω).ofLp ∂nnvolume) j) 2 P := by
  have hm := (continuous_apply j).comp_stronglyMeasurable
    (((U.isStronglyProgressive_integral_mulVec_predictableRep B).stronglyAdapted t).mono (ℱ.le t))
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ((U.integrable_setIntegral_norm_sq t).const_mul ((t : ℝ) * ∑ i : q, B j i ^ 2)).mono'
    (hm.pow 2).aestronglyMeasurable ?_
  filter_upwards [U.ae_coord_sq_integral_le B t] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω j

/-- **Cauchy--Schwarz second-moment bound for linear control drift**: for every horizon `t : ℝ≥0`,
$\mathbb{E}_P\bigl[\sum_j (\int_0^t (B u^{\mathrm{pred}}_s)_j\,ds)^2\bigr]
\le t \|B\|_F^2 \int_0^t \mathbb{E}_P[\|u^{\mathrm{pred}}_s\|^2]\,ds$. -/
theorem integral_sq_integral_mulVec_predictableRep_le
    (U : ProgressiveL2 ℱ P (EuclideanSpace ℝ q)) (B : Matrix n q ℝ) (t : ℝ≥0) :
    ∫ ω, ∑ j : n, ((∫ s in Ioc 0 t, B *ᵥ (U.predictableRep s ω).ofLp ∂nnvolume) j) ^ 2 ∂P ≤
      (t : ℝ) * (∑ j : n, ∑ i : q, B j i ^ 2) *
        ∫ s in Ioc 0 t, (∫ ω, ‖U.predictableRep s ω‖ ^ 2 ∂P) ∂nnvolume := by
  have hint_lhs := integrable_finsetSum Finset.univ fun j _ ↦
    (U.memLp_integral_mulVec_predictableRep_coord B j t).integrable_sq
  have hint_prod := U.integrable_norm_sq_Ioc_prod t
  have hpt : ∀ᵐ ω ∂P, ∑ j : n,
        ((∫ s in Ioc 0 t, B *ᵥ (U.predictableRep s ω).ofLp ∂nnvolume) j) ^ 2 ≤
      (t : ℝ) * (∑ j : n, ∑ i : q, B j i ^ 2) *
        ∫ s in Ioc 0 t, ‖U.predictableRep s ω‖ ^ 2 ∂nnvolume := by
    filter_upwards [U.ae_coord_sq_integral_le B t] with ω hω
    refine (Finset.sum_le_sum fun j _ ↦ hω j).trans_eq ?_; rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine (integral_mono_ae hint_lhs ((U.integrable_setIntegral_norm_sq t).const_mul _) hpt).trans_eq
    ?_
  rw [integral_const_mul, ← integral_prod_symm _ hint_prod, integral_prod _ hint_prod]

/-- Global $L^2_w$-norm corollary of `integral_sq_integral_mulVec_predictableRep_le`. -/
theorem integral_sq_integral_mulVec_predictableRep_le_norm_sq
    (U : ProgressiveL2 ℱ P (EuclideanSpace ℝ q)) (B : Matrix n q ℝ) (t : ℝ≥0) :
    ∫ ω, ∑ j : n, ((∫ s in Ioc 0 t, B *ᵥ (U.predictableRep s ω).ofLp ∂nnvolume) j) ^ 2 ∂P ≤
      (t : ℝ) * (∑ j : n, ∑ i : q, B j i ^ 2) * ‖U‖ ^ 2 := by
  refine (U.integral_sq_integral_mulVec_predictableRep_le B t).trans ?_
  rw [U.norm_sq_eq_integral_iterated]
  have hint_full := (memLp_two_iff_integrable_sq_norm
    U.memLp_predictableRep.aestronglyMeasurable).mp U.memLp_predictableRep
  have hint_t : Integrable (fun s ↦ ∫ ω, ‖U.predictableRep s ω‖ ^ 2 ∂P) nnvolume :=
    hint_full.integral_norm_prod_left.congr (Eventually.of_forall fun _ ↦
      integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_of_nonneg (sq_nonneg _)]))
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hint_t (Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg t.coe_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Representative invariance of the linear control-drift integral**: outside a single `P`-null
set, the running drift integral of `(ofProg hu hLp).predictableRep` agrees with that of `u` for all
`t : ℝ≥0`. -/
theorem ae_integral_mulVec_predictableRep_ofProg_eq {u : ℝ≥0 → Ω → EuclideanSpace ℝ q}
    (hu : IsStronglyProgressive ℱ u) (hLp : MemLp (Function.uncurry u) 2 (nnvolume.prod P))
    (B : Matrix n q ℝ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫ s in Ioc 0 t, B *ᵥ ((ofProg hu hLp).predictableRep s ω).ofLp ∂nnvolume =
        ∫ s in Ioc 0 t, B *ᵥ (u s ω).ofLp ∂nnvolume := by
  have hswap := (Measure.measurePreserving_swap (μ := P)
    (ν := nnvolume)).quasiMeasurePreserving.ae_eq_comp (predictableRep_ofProg_ae_eq hu hLp)
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with ω hω t
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [hω] with s hs _
  have hs' : (ofProg hu hLp).predictableRep s ω = u s ω := hs; rw [hs']

end Euclidean
end ProgressiveL2

/-! ### Section 4: Standard Lean axioms non-vacuity and sharpness witnesses -/

section Witnesses

private lemma memLp_two_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) : MemLp X 2 P := by
  have hid : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  exact (memLp_map_measure_iff (f := X) (g := id)
    (by rw [hX.map_eq]; exact hid.aestronglyMeasurable) hX.aemeasurable).mp
    (by rw [hX.map_eq]; exact hid)

/-- **Genuine Brownian non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (under standard Lean
  axioms)**:
there exist a probability space `(Ω, mΩ, P)`, a filtration `ℱ`, a standard filtered pre-Brownian
motion `W`, and a strongly progressive control process `u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)` in
$L^2_w$ whose `ProgressiveL2` class has squared norm `5 / 6 > 0` and varies nontrivially across both
time `t` and sample paths `ω`. -/
theorem exists_progressiveL2_filteredBrownian_nontrivial_fin_two :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : ℝ≥0 → Ω → ℝ)
      (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (hu : IsStronglyProgressive ℱ u)
      (hLp : MemLp (Function.uncurry u) 2 (nnvolume.prod P)),
      IsFilteredPreBrownianReal ℱ W P ∧ ‖ProgressiveL2.ofProg hu hLp‖ ^ 2 = 5 / 6 ∧
      0 < ‖ProgressiveL2.ofProg hu hLp‖ ∧ (∃ t₁ t₂ : ℝ≥0, u t₁ ≠ u t₂) ∧
      (∃ (t : ℝ≥0) (ω₁ ω₂ : Ω), u t ω₁ ≠ u t ω₂) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hW_meas (t : ℝ≥0) : StronglyMeasurable (W t) :=
    (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) := Filtration.natural W hW_meas
  have hW_filt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hW_meas
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u₀ (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin 2) := W t ω • e₀ + (t : ℝ) • e₁
  let u (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin 2) := (Ioc (0 : ℝ≥0) 1).indicator (u₀ · ω) t
  have hu₀_ad : StronglyAdapted ℱ u₀ := fun t ↦
    ((Filtration.stronglyAdapted_natural hW_meas t).smul_const e₀).add stronglyMeasurable_const
  have hu₀_cont (ω : Ω) : Continuous (fun t ↦ u₀ t ω) :=
    ((continuous_gluedWienerProcess ω).smul continuous_const).add
      (NNReal.continuous_coe.smul continuous_const)
  have hu₀_prog := (hu₀_ad.isStronglyPredictable_of_continuous hu₀_cont).isStronglyProgressive
  have hu : IsStronglyProgressive ℱ u := by
    intro T; let : MeasurableSpace Ω := ℱ T
    have hset : MeasurableSet {p : Iic T × Ω | (p.1 : ℝ≥0) ∈ Ioc (0 : ℝ≥0) 1} :=
      (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ≥0) 1)).preimage
        (measurable_subtypeVal.comp measurable_fst)
    convert (hu₀_prog T).indicator hset using 1; ext ⟨t, ω⟩; simp only [u, indicator_apply]; rfl
  have hnorm_sq (t : ℝ≥0) (ω : Ω) :
      ‖u t ω‖ ^ 2 = (Ioc (0 : ℝ≥0) 1).indicator (fun s ↦ (W s ω) ^ 2 + (s : ℝ) ^ 2) t := by
    by_cases ht : t ∈ Ioc (0 : ℝ≥0) 1
    · rw [show u t ω = u₀ t ω from indicator_of_mem ht _, indicator_of_mem ht,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [u₀, e₀, e₁]
    · simp [u, indicator_of_notMem ht]
  have hW_law (s : ℝ≥0) : HasLaw (W s) (gaussianReal 0 s) P := by
    have hsub := isPreBrownianReal_gluedWienerProcess.hasLaw_sub_of_le (zero_le : (0 : ℝ≥0) ≤ s)
    have heq : W s - W 0 = W s := by ext ω; simp [W, gluedWienerProcess_zero]
    rwa [heq, tsub_zero] at hsub
  have hW_sq_int (s : ℝ≥0) := (memLp_two_of_hasLaw_gaussianReal (hW_law s)).integrable_sq
  have hW_sq_val (s : ℝ≥0) : ∫ ω, (W s ω) ^ 2 ∂P = (s : ℝ) := by
    have h := (hW_law s).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable
    dsimp only [Function.comp_apply] at h; rw [h, integral_sq_gaussianReal]; ring
  have hslice : (fun s : ℝ≥0 ↦ ∫ ω, ‖u s ω‖ ^ 2 ∂P) =
      (Ioc (0 : ℝ≥0) 1).indicator (fun s ↦ (s : ℝ) + (s : ℝ) ^ 2) := by
    ext s; simp_rw [hnorm_sq]
    by_cases hs : s ∈ Ioc (0 : ℝ≥0) 1
    · simp only [indicator_of_mem hs]
      rw [integral_add (hW_sq_int s) (integrable_const _), hW_sq_val s, integral_const,
        probReal_univ, one_smul]
    · simp [indicator_of_notMem hs]
  have hIoc_real : IntegrableOn (fun s : ℝ≥0 ↦ (s : ℝ) + (s : ℝ) ^ 2) (Ioc 0 1) nnvolume ∧
      ∫ s in Ioc (0 : ℝ≥0) 1, ((s : ℝ) + (s : ℝ) ^ 2) ∂nnvolume = ∫ r in (0 : ℝ)..1, (r + r ^ 2) :=
    by
    have hg : Continuous (fun r : ℝ ↦ r + r ^ 2) := continuous_id.add (continuous_id.pow 2)
    refine ⟨((hg.comp NNReal.continuous_coe).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self, ?_⟩
    have h1 : ∫ r in (0 : ℝ)..1, (r + r ^ 2) =
        ∫ r in Ioc (0 : ℝ) 1, (r + r ^ 2) ∂(volume.restrict (Ici 0)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)]
    rw [h1, ← map_coe_nnvolume, setIntegral_map measurableSet_Ioc hg.aestronglyMeasurable
      NNReal.continuous_coe.measurable.aemeasurable,
      show NNReal.toReal ⁻¹' Ioc (0 : ℝ) 1 = Ioc (0 : ℝ≥0) 1 by ext x; simp]
  have hu_sm : StronglyMeasurable (Function.uncurry u) :=
    (ℱ.stronglyMeasurable_progressive_iff.mpr hu).mono ℱ.progressive_le_prod
  have hLp : MemLp (Function.uncurry u) 2 (nnvolume.prod P) := by
    rw [memLp_two_iff_integrable_sq_norm hu_sm.aestronglyMeasurable,
      integrable_prod_iff (show StronglyMeasurable (fun x ↦ ‖Function.uncurry u x‖ ^ 2)
        from hu_sm.norm.pow 2).aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
    · simp_rw [Function.uncurry_apply_pair, hnorm_sq]
      by_cases hs : s ∈ Ioc (0 : ℝ≥0) 1
      · simp only [indicator_of_mem hs]; exact (hW_sq_int s).add (integrable_const _)
      · simp [indicator_of_notMem hs]
    · simp_rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (sq_nonneg _)]
      rw [hslice, integrable_indicator_iff measurableSet_Ioc]; exact hIoc_real.1
  have hnorm_val : ‖ProgressiveL2.ofProg hu hLp‖ ^ 2 = 5 / 6 := by
    rw [ProgressiveL2.norm_sq_ofProg hu hLp, integral_prod (fun p ↦ ‖u p.1 p.2‖ ^ 2)
      ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp), hslice,
      integral_indicator measurableSet_Ioc, hIoc_real.2,
      show (fun r : ℝ ↦ r + r ^ 2) = fun r : ℝ ↦ id r + r ^ 2 from rfl,
      intervalIntegral.integral_add (continuous_id.intervalIntegrable 0 1)
        ((continuous_pow 2).intervalIntegrable 0 1)]
    dsimp only [id]; rw [integral_id, integral_pow]; norm_num
  have hpos : 0 < ‖ProgressiveL2.ofProg hu hLp‖ := by
    nlinarith [norm_nonneg (ProgressiveL2.ofProg hu hLp), hnorm_val]
  let ω₀ : Ω := fun _ ↦ ContinuousMap.const unitInterval 0
  let ω₁ : Ω := fun _ : ℕ ↦ ⟨fun x : unitInterval ↦ (x : ℝ), continuous_subtypeVal⟩
  have hmem1 : (1 : ℝ≥0) ∈ Ioc (0 : ℝ≥0) 1 := ⟨zero_lt_one, le_rfl⟩
  have ht_ne : u 0 ≠ u 1 := fun h ↦ by
    have h1 := congrArg (fun f : Ω → EuclideanSpace ℝ (Fin 2) ↦ (f ω₀) 1) h
    simp [u, u₀, e₀, e₁, hmem1] at h1
  have hω_ne : u 1 ω₀ ≠ u 1 ω₁ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hW0 : W 1 ω₀ = 0 := by simp [W, ω₀, gluedWienerProcess_def]
    have hW1 : W 1 ω₁ = 1 := by simpa [W, ω₁] using gluedWienerProcess_const_coe 1
    simp [u, u₀, e₀, e₁, hmem1, hW0, hW1] at h0
  exact ⟨Ω, inferInstance, ℱ, P, inferInstance, W, u, hu, hLp, hW_filt, hnorm_val, hpos,
    ⟨0, 1, ht_ne⟩, ⟨1, ω₀, ω₁, hω_ne⟩⟩

/-- **Anticipating exclusion for filtered pre-Brownian motion**: for any filtered pre-Brownian
motion `IsFilteredPreBrownianReal ℱ W P` and `0 < t₀`, `(t, ω) ↦ W t₀ ω` fails
`IsStronglyProgressive ℱ`. -/
theorem not_isStronglyProgressive_const_eval_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    ¬ IsStronglyProgressive ℱ (fun _ ω ↦ W t₀ ω) := by
  intro hprog
  have hind := hW.indepFun_eval_of_measurable_zero (hprog.stronglyAdapted 0).measurable t₀
  have hlaw : HasLaw (W t₀) (gaussianReal 0 t₀) P := by
    refine (tsub_zero t₀ ▸ hW.hasLaw_sub_of_le (zero_le : (0 : ℝ≥0) ≤ t₀)).congr ?_
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω; simp [hω]
  have : IsProbabilityMeasure P := hlaw.isProbabilityMeasure
  have hmem : MemLp (W t₀) 2 P := memLp_two_of_hasLaw_gaussianReal hlaw
  have hcov0 : cov[W t₀, W t₀; P] = 0 := hind.covariance_eq_zero hmem hmem
  have hvar : cov[W t₀, W t₀; P] = (t₀ : ℝ) := by
    rw [covariance_self hmem.aemeasurable, ← variance_id_map hlaw.aemeasurable, hlaw.map_eq,
      variance_id_gaussianReal]
  linarith [NNReal.coe_pos.mpr ht₀]

/-- Specialization of `not_isStronglyProgressive_const_eval_of_pos` at `t₀ = 1`. -/
theorem not_isStronglyProgressive_const_eval_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) : ¬ IsStronglyProgressive ℱ (fun _ ω ↦ W 1 ω) :=
  not_isStronglyProgressive_const_eval_of_pos hW zero_lt_one

/-- **Concrete negative anticipating witness (under standard Lean axioms)**: on the natural
  filtration `ℱ` of standard
glued Brownian motion `W`, `IsFilteredPreBrownianReal ℱ W P` holds while `(t, ω) ↦ W 1 ω` fails
`IsStronglyProgressive ℱ`. -/
theorem exists_filteredBrownian_not_isStronglyProgressive_const_eval_one :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : ℝ≥0 → Ω → ℝ) (hW_meas : ∀ t, StronglyMeasurable (W t)),
      ℱ = Filtration.natural W hW_meas ∧ IsFilteredPreBrownianReal ℱ W P ∧
      ¬ IsStronglyProgressive ℱ (fun _ ω ↦ W 1 ω) := by
  have hW_meas (t : ℝ≥0) : StronglyMeasurable (gluedWienerProcess t) :=
    (measurable_gluedWienerProcess t).stronglyMeasurable
  have hW_filt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hW_meas
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, Filtration.natural gluedWienerProcess hW_meas,
    stdWienerInfinitePi, inferInstance, gluedWienerProcess, hW_meas, rfl, hW_filt,
    not_isStronglyProgressive_const_eval_one hW_filt⟩

end Witnesses
end ProbabilityTheory
