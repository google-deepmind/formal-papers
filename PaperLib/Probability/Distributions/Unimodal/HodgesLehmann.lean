module

public import PaperLib.Probability.Distributions.Unimodal.Basic
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Hodges–Lehmann Difference Unimodality Theorem and Half-Squared Difference Laws

This module develops the convolution-difference and half-squared-difference theory for independent
draws from a unimodal probability distribution on `ℝ`:

1. **Difference convolution density (`diffConvDensity`)**: for `f : ℝ → ℝ`,
   `diffConvDensity f z = ∫ x, f x * f (x - z)`, its reflection symmetry
   `diffConvDensity f (-z) = diffConvDensity f z`, and the measure identification of
   `(μ.prod μ).map (fun p ↦ p.1 - p.2)` for `μ = volume.withDensity (ENNReal.ofReal ∘ f)`.
2. **Hodges–Lehmann (1954) Difference Unimodality Theorem**: if `IsUnimodalPDF f m`, then
   `diffConvDensity f` is a symmetric unimodal probability density (`IsSymmUnimodalPDF`),
   nonnegative, integrable with integral `1`, monotone on `(-∞, 0]`, antitone on `[0, ∞)`, and
   globally maximized at `0`, proved via Tonelli's theorem and order-connected superlevel-set
   overlaps.
3. **Order-conditioned difference law**: for any atomless probability measure `μ` on `ℝ`,
   `(μ.prod μ) {p | p.1 < p.2} = 1 / 2`; when `μ` has unimodal density `f`, the conditional
   pushforward `((μ.prod μ)[|{p | p.1 < p.2}]).map (fun p ↦ p.1 - p.2)` has Lebesgue density
   `fun z ↦ if z < 0 then 2 * diffConvDensity f z else 0`, which is monotone on `(-∞, 0)`.
4. **Half-squared difference density (`halfSqDiffDensity`) and quantile density ordering**: for any
   symmetric unimodal density `g`, `halfSqDiffDensity g` is a probability density supported on
   `(0, ∞)` and antitone on `(0, ∞)`; both the unconditional and `{p | p.1 < p.2}`-conditioned
   laws of `(p.1 - p.2) ^ 2 / 2` under `μ.prod μ` have density
   `halfSqDiffDensity (diffConvDensity f)`; and `t ↦ halfSqDiffDensity g (ν.quantile t)` is
   antitone on `(0, 1)`.

## Main declarations

- `PaperLib.ProbabilityTheory.diffConvDensity`, `diffConvDensity_def`, `diffConvDensity_neg`,
  `diffConvDensity_zero`, `IsUnimodalPDF.map_sub_prod_eq_withDensity`.
- `PaperLib.ProbabilityTheory.IsUnimodalPDF.isSymmUnimodalPDF_diffConvDensity`,
  `IsUnimodalPDF.monotoneOn_diffConvDensity`, `IsUnimodalPDF.antitoneOn_diffConvDensity`,
  `IsUnimodalPDF.isMaxOn_diffConvDensity`, `IsUnimodalMeasure.map_sub_prod`.
- `PaperLib.ProbabilityTheory.measure_prod_lt_eq_one_half`,
  `IsUnimodalPDF.measure_prod_lt_eq_one_half`,
  `IsUnimodalPDF.map_sub_cond_lt_eq_withDensity`,
  `IsUnimodalPDF.monotoneOn_condDiffDensity`.
- `PaperLib.ProbabilityTheory.halfSqDiffDensity`, `halfSqDiffDensity_def`,
  `halfSqDiffDensity_of_pos`, `halfSqDiffDensity_of_nonpos`,
  `IsSymmUnimodalPDF.halfSqDiffDensity_nonneg`,
  `IsSymmUnimodalPDF.integrable_halfSqDiffDensity`,
  `IsSymmUnimodalPDF.integral_halfSqDiffDensity_eq_one`,
  `IsSymmUnimodalPDF.halfSqDiffDensity_antitoneOn`,
  `IsUnimodalPDF.map_halfSqDiff_prod_eq_withDensity`,
  `IsUnimodalPDF.map_halfSqDiff_cond_lt_eq_withDensity`.
- `PaperLib.ProbabilityTheory.antitoneOn_comp_quantile`,
  `IsSymmUnimodalPDF.quantile_withDensity_halfSqDiffDensity_pos`,
  `IsSymmUnimodalPDF.antitoneOn_halfSqDiffDensity_quantile`,
  `IsSymmUnimodalPDF.halfSqDiffDensity_quantile_le`,
  `IsSymmUnimodalPDF.halfSqDiffDensity_quantile_ordering`,
  `IsSymmUnimodalPDF.halfSqDiffDensity_quantile_ordering_of_pos`.

## References

* Li Tuobang, *Robust estimations from distribution structures: II. Central Moments*,
  arXiv:2403.14570 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Difference convolution density and product difference law -/

section DiffConv

/-- The **difference convolution density** (auto-correlation) `(f ⋆ f̃)(z) = ∫ x, f x * f (x - z)`
associated with a real-valued function `f : ℝ → ℝ`. -/
def diffConvDensity (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ x, f x * f (x - z)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.diffConvDensity`. -/
theorem diffConvDensity_def (f : ℝ → ℝ) :
    diffConvDensity f = fun z ↦ ∫ x, f x * f (x - z) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.diffConvDensity`. -/
theorem diffConvDensity_apply (f : ℝ → ℝ) (z : ℝ) :
    diffConvDensity f z = ∫ x, f x * f (x - z) := by
  rfl

/-- Even symmetry `diffConvDensity f (-z) = diffConvDensity f z` via the translation substitution
`x ↦ x - z`. -/
@[simp, grind =]
theorem diffConvDensity_neg (f : ℝ → ℝ) (z : ℝ) :
    diffConvDensity f (-z) = diffConvDensity f z := by
  simp only [diffConvDensity_apply, sub_neg_eq_add]
  rw [← integral_sub_right_eq_self (fun x ↦ f x * f (x + z)) z]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [sub_add_cancel, mul_comm]

/-- At `z = 0`, `diffConvDensity f 0` equals the `L²` norm squared `∫ x, f x ^ 2`. -/
theorem diffConvDensity_zero (f : ℝ → ℝ) :
    diffConvDensity f 0 = ∫ x, f x ^ 2 := by
  simp only [diffConvDensity_apply, sub_zero, sq]

/-- Pointwise nonnegativity of `diffConvDensity f` for a unimodal density `f`. -/
theorem IsUnimodalPDF.diffConvDensity_nonneg {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) (z : ℝ) :
    0 ≤ diffConvDensity f z :=
  integral_nonneg fun x ↦ mul_nonneg (hf.nonneg x) (hf.nonneg (x - z))

/-- For every unimodal density `f` and shift `z : ℝ`, `x ↦ f x * f (x - z)` is Lebesgue
integrable. -/
theorem IsUnimodalPDF.integrable_mul_sub {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) (z : ℝ) :
    Integrable (fun x ↦ f x * f (x - z)) := by
  have hmeas : Measurable (fun x ↦ f x * f (x - z)) :=
    hf.measurable.mul (hf.measurable.comp (measurable_id.sub_const z))
  refine (hf.integrable.const_mul (f m)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.nonneg x) (hf.nonneg (x - z))), mul_comm]
  exact mul_le_mul_of_nonneg_right (hf.le_mode (x - z)) (hf.nonneg x)

private lemma ofReal_diffConvDensity_eq_lintegral {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) (z : ℝ) :
    ENNReal.ofReal (diffConvDensity f z) =
      ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (f (x - z)) := by
  rw [diffConvDensity_apply,
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_mul_sub z)
      (Eventually.of_forall fun x ↦ mul_nonneg (hf.nonneg x) (hf.nonneg (x - z)))]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_mul (hf.nonneg x)]

/-- If `μ` has unimodal Lebesgue density `f`, then the difference law
`(μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)` has Lebesgue density `diffConvDensity f`. -/
theorem IsUnimodalPDF.map_sub_prod_eq_withDensity {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    (μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (diffConvDensity f z)) := by
  subst hμ
  set ρ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hρ_meas : Measurable ρ := hf.measurable.ennreal_ofReal
  have hsub_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  have : IsProbabilityMeasure (volume.withDensity ρ) := hf.isProbabilityMeasure_withDensity
  ext s hs
  rw [Measure.map_apply hsub_meas hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator_one (hsub_meas hs),
    lintegral_prod _ (measurable_one.indicator (hsub_meas hs)).aemeasurable]
  have hinner : ∀ x : ℝ,
      (∫⁻ y, ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s).indicator 1 (x, y) ∂volume.withDensity ρ) =
        ∫⁻ z, s.indicator 1 z * ρ (x - z) := by
    intro x
    have hm_y : Measurable (fun y : ℝ ↦
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) :=
      (measurable_one.indicator (hsub_meas hs)).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul₀ hρ_meas.aemeasurable hm_y.aemeasurable]
    simp only [Pi.mul_apply]
    have hpre : (∫⁻ y, ρ y *
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) =
          ∫⁻ y, s.indicator 1 (x - y) * ρ y := by
      refine lintegral_congr fun y ↦ ?_
      by_cases hxy : x - y ∈ s <;> simp [hxy, mul_comm]
    rw [hpre]
    have hshift := lintegral_sub_left_eq_self (μ := volume)
      (fun y : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) y * ρ (x - y)) x
    simpa only [sub_sub_cancel] using hshift
  simp_rw [hinner]
  have hm_x : Measurable (fun x : ℝ ↦ ∫⁻ z, s.indicator 1 z * ρ (x - z)) := by
    have hjoint : Measurable (Function.uncurry fun x z : ℝ ↦ s.indicator 1 z * ρ (x - z)) :=
      ((measurable_one.indicator hs).comp measurable_snd).mul
        (hρ_meas.comp (measurable_fst.sub measurable_snd))
    exact hjoint.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul₀ hρ_meas.aemeasurable hm_x.aemeasurable]
  simp only [Pi.mul_apply]
  have hpush_mul : ∀ x : ℝ, ρ x * (∫⁻ z, s.indicator 1 z * ρ (x - z)) =
      ∫⁻ z, s.indicator 1 z * (ρ x * ρ (x - z)) := by
    intro x
    have hm_z : Measurable (fun z : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) z * ρ (x - z)) :=
      (measurable_one.indicator hs).mul (hρ_meas.comp (measurable_const.sub measurable_id))
    rw [← lintegral_const_mul (ρ x) hm_z]
    refine lintegral_congr fun z ↦ ?_
    ring
  simp_rw [hpush_mul]
  have hjoint2 : Measurable (Function.uncurry fun x z : ℝ ↦
      s.indicator 1 z * (ρ x * ρ (x - z))) :=
    ((measurable_one.indicator hs).comp measurable_snd).mul
      ((hρ_meas.comp measurable_fst).mul (hρ_meas.comp (measurable_fst.sub measurable_snd)))
  rw [lintegral_lintegral_swap hjoint2.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  by_cases hzs : z ∈ s
  · simp only [hzs, indicator_of_mem, Pi.one_apply, one_mul]
    exact (ofReal_diffConvDensity_eq_lintegral hf z).symm
  · simp [hzs]

/-! ### Hodges–Lehmann (1954) Difference Unimodality Theorem -/

/-- Overlap monotonicity for nested order-connected sets in `ℝ`: if `A` and `B` are order-connected
with `A ⊆ B` or `B ⊆ A`, then `z ↦ volume (A ∩ (· - z) ⁻¹' B)` is antitone on `[0, ∞)`. -/
private lemma volume_inter_preimage_sub_antitone_of_ordConnected {A B : Set ℝ}
    (hA : A.OrdConnected) (hB : B.OrdConnected) (hsub : A ⊆ B ∨ B ⊆ A)
    {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) :
    volume (A ∩ (· - z₂) ⁻¹' B) ≤ volume (A ∩ (· - z₁) ⁻¹' B) := by
  rcases hsub with hAB | hBA
  · refine measure_mono fun x hx ↦ ⟨hx.1, ?_⟩
    exact hB.out hx.2 (hAB hx.1) ⟨by linarith, by linarith⟩
  · rw [← measure_preimage_add_right volume (z₂ - z₁) (A ∩ (· - z₂) ⁻¹' B)]
    refine measure_mono fun y hy ↦ ?_
    have hyB : y - z₁ ∈ B := by
      have hEq : y + (z₂ - z₁) - z₂ = y - z₁ := by ring
      exact hEq ▸ hy.2
    exact ⟨hA.out (hBA hyB) hy.1 ⟨by linarith, by linarith⟩, hyB⟩

private lemma ofReal_eq_lintegral_Ioi_indicator_Iic (a : ℝ) :
    ENNReal.ofReal a = ∫⁻ r in Set.Ioi (0 : ℝ), {r : ℝ | r ≤ a}.indicator 1 r := by
  have hmeas : MeasurableSet {r : ℝ | r ≤ a} := measurableSet_Iic
  rw [lintegral_indicator_one hmeas, Measure.restrict_apply hmeas]
  have hinter : {r : ℝ | r ≤ a} ∩ Set.Ioi 0 = Set.Ioc 0 a := by
    ext r
    simp [Set.mem_Ioc, and_comm]
  rw [hinter, Real.volume_Ioc, sub_zero]

private lemma ofReal_diffConvDensity_eq_superlevel_lintegral {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) (z : ℝ) :
    ENNReal.ofReal (diffConvDensity f z) =
      ∫⁻ r₁ in Set.Ioi (0 : ℝ), ∫⁻ r₂ in Set.Ioi (0 : ℝ),
        volume ({x : ℝ | r₁ ≤ f x} ∩ (· - z) ⁻¹' {y : ℝ | r₂ ≤ f y}) := by
  rw [ofReal_diffConvDensity_eq_lintegral hf z]
  let μpos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let I : ℝ → ℝ → ℝ≥0∞ := fun x r ↦ {u : ℝ | r ≤ f u}.indicator 1 x
  have hI_meas : Measurable (Function.uncurry I) := by
    have hS : MeasurableSet {p : ℝ × ℝ | p.2 ≤ f p.1} :=
      measurableSet_le measurable_snd (hf.measurable.comp measurable_fst)
    have heq : Function.uncurry I = {p : ℝ × ℝ | p.2 ≤ f p.1}.indicator 1 := by
      funext ⟨x, r⟩
      by_cases h : r ≤ f x <;> simp [I, h]
    rw [heq]
    exact measurable_one.indicator hS
  have hfactor : ∀ x : ℝ,
      ENNReal.ofReal (f x) * ENNReal.ofReal (f (x - z)) =
        ∫⁻ r₁, ∫⁻ r₂, I x r₁ * I (x - z) r₂ ∂μpos ∂μpos := by
    intro x
    have h1 : ENNReal.ofReal (f x) = ∫⁻ r₁, I x r₁ ∂μpos := by
      rw [ofReal_eq_lintegral_Ioi_indicator_Iic (f x)]
      refine lintegral_congr fun r₁ ↦ ?_
      by_cases h : r₁ ≤ f x <;> simp [I, h]
    have h2 : ENNReal.ofReal (f (x - z)) = ∫⁻ r₂, I (x - z) r₂ ∂μpos := by
      rw [ofReal_eq_lintegral_Ioi_indicator_Iic (f (x - z))]
      refine lintegral_congr fun r₂ ↦ ?_
      by_cases h : r₂ ≤ f (x - z) <;> simp [I, h]
    rw [h1, h2]
    have hm1 : Measurable (fun r₁ : ℝ ↦ I x r₁) :=
      hI_meas.comp (measurable_const.prodMk measurable_id)
    have hm2 : Measurable (fun r₂ : ℝ ↦ I (x - z) r₂) :=
      hI_meas.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_mul_const _ hm1]
    refine lintegral_congr fun r₁ ↦ ?_
    rw [← lintegral_const_mul _ hm2]
  simp_rw [hfactor]
  have hprod_meas : Measurable (Function.uncurry fun x : ℝ ↦ fun r₁ : ℝ ↦
      ∫⁻ r₂, I x r₁ * I (x - z) r₂ ∂μpos) := by
    have h3 : Measurable (Function.uncurry fun p : ℝ × ℝ ↦ fun r₂ : ℝ ↦
        I p.1 p.2 * I (p.1 - z) r₂) :=
      (hI_meas.comp measurable_fst).mul
        (hI_meas.comp ((measurable_fst.fst.sub_const z).prodMk measurable_snd))
    exact h3.lintegral_prod_right'
  rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
  refine lintegral_congr fun r₁ ↦ ?_
  have hinner_meas : Measurable (Function.uncurry fun x r₂ : ℝ ↦ I x r₁ * I (x - z) r₂) :=
    (hI_meas.comp (measurable_fst.prodMk measurable_const)).mul
      (hI_meas.comp ((measurable_fst.sub_const z).prodMk measurable_snd))
  rw [lintegral_lintegral_swap hinner_meas.aemeasurable]
  refine lintegral_congr fun r₂ ↦ ?_
  have hS1 : MeasurableSet {x : ℝ | r₁ ≤ f x} := (hf.ordConnected_superlevel r₁).measurableSet
  have hS2 : MeasurableSet ((· - z) ⁻¹' {y : ℝ | r₂ ≤ f y}) :=
    (measurable_id.sub_const z) (hf.ordConnected_superlevel r₂).measurableSet
  rw [← lintegral_indicator_one (hS1.inter hS2)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx1 : r₁ ≤ f x <;> by_cases hx2 : r₂ ≤ f (x - z) <;>
    simp [I, hx1, hx2, Set.mem_inter_iff]

/-- Antitonicity of `diffConvDensity f` on `[0, ∞)` for any unimodal probability density `f`. -/
theorem IsUnimodalPDF.antitoneOn_diffConvDensity {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) :
    AntitoneOn (diffConvDensity f) (Set.Ici 0) := by
  intro z₁ hz₁ z₂ _ hz₁₂
  refine (ENNReal.ofReal_le_ofReal_iff (hf.diffConvDensity_nonneg z₁)).mp ?_
  rw [ofReal_diffConvDensity_eq_superlevel_lintegral hf z₂,
    ofReal_diffConvDensity_eq_superlevel_lintegral hf z₁]
  refine lintegral_mono fun r₁ ↦ lintegral_mono fun r₂ ↦ ?_
  have hsub : {x : ℝ | r₁ ≤ f x} ⊆ {y : ℝ | r₂ ≤ f y} ∨
      {y : ℝ | r₂ ≤ f y} ⊆ {x : ℝ | r₁ ≤ f x} := by
    rcases le_total r₁ r₂ with hr | hr
    · exact Or.inr fun x hx ↦ hr.trans hx
    · exact Or.inl fun x hx ↦ hr.trans hx
  exact volume_inter_preimage_sub_antitone_of_ordConnected
    (hf.ordConnected_superlevel r₁) (hf.ordConnected_superlevel r₂) hsub hz₁ hz₁₂

/-- Monotonicity of `diffConvDensity f` on `(-∞, 0]` for any unimodal probability density `f`. -/
theorem IsUnimodalPDF.monotoneOn_diffConvDensity {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) :
    MonotoneOn (diffConvDensity f) (Set.Iic 0) := by
  intro z₁ hz₁ z₂ hz₂ hz₁₂
  rw [← diffConvDensity_neg f z₁, ← diffConvDensity_neg f z₂]
  exact hf.antitoneOn_diffConvDensity (neg_nonneg.mpr hz₂) (neg_nonneg.mpr hz₁) (neg_le_neg hz₁₂)

/-- **Hodges–Lehmann (1954) Difference Unimodality Theorem**: if `f : ℝ → ℝ` is a unimodal
probability density with mode `m`, then `diffConvDensity f` is a symmetric unimodal probability
density (`IsSymmUnimodalPDF (diffConvDensity f)`). -/
theorem IsUnimodalPDF.isSymmUnimodalPDF_diffConvDensity {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) :
    IsSymmUnimodalPDF (diffConvDensity f) := by
  have hmono := hf.monotoneOn_diffConvDensity
  have hanti := hf.antitoneOn_diffConvDensity
  have hmeas : Measurable (diffConvDensity f) :=
    measurable_of_monotoneOn_Iic_antitoneOn_Ici hmono hanti
  have hnn : ∀ z, 0 ≤ diffConvDensity f z := hf.diffConvDensity_nonneg
  let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have : IsProbabilityMeasure μ := hf.isProbabilityMeasure_withDensity
  have hmap := hf.map_sub_prod_eq_withDensity (μ := μ) rfl
  have hlint : ∫⁻ z, ENNReal.ofReal (diffConvDensity f z) = 1 := by
    rw [← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ, ← hmap,
      Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2) MeasurableSet.univ,
      preimage_univ, measure_univ]
  have hint : Integrable (diffConvDensity f) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), hlint]
    exact ENNReal.one_lt_top
  have hint_eq : ∫ z, diffConvDensity f z = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas.aestronglyMeasurable,
      hlint, ENNReal.toReal_one]
  exact isSymmUnimodalPDF_iff.mpr
    ⟨isUnimodalPDF_iff.mpr ⟨hnn, hint, hint_eq, hmono, hanti⟩, diffConvDensity_neg f⟩

/-- Lebesgue integrability of `diffConvDensity f` for a unimodal density `f`. -/
theorem IsUnimodalPDF.integrable_diffConvDensity {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) :
    Integrable (diffConvDensity f) :=
  hf.isSymmUnimodalPDF_diffConvDensity.integrable

/-- Unit integral `∫ z, diffConvDensity f z = 1` for a unimodal density `f`. -/
theorem IsUnimodalPDF.integral_diffConvDensity_eq_one {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) :
    ∫ z, diffConvDensity f z = 1 :=
  hf.isSymmUnimodalPDF_diffConvDensity.integral_eq_one

/-- Global maximization `IsMaxOn (diffConvDensity f) Set.univ 0` for a unimodal density `f`. -/
theorem IsUnimodalPDF.isMaxOn_diffConvDensity {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) :
    IsMaxOn (diffConvDensity f) Set.univ 0 :=
  hf.isSymmUnimodalPDF_diffConvDensity.isMaxOn_univ

/-- For any unimodal measure `μ` with mode `m`, the difference pushforward
`(μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)` is a unimodal measure with mode `0`. -/
theorem IsUnimodalMeasure.map_sub_prod {μ : Measure ℝ} {m : ℝ} (hμ : IsUnimodalMeasure μ m) :
    IsUnimodalMeasure ((μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)) 0 := by
  rcases isUnimodalMeasure_iff.mp hμ with ⟨f, hf, hμ_eq⟩
  exact isUnimodalMeasure_iff.mpr
    ⟨diffConvDensity f, hf.isSymmUnimodalPDF_diffConvDensity.isUnimodalPDF,
      hf.map_sub_prod_eq_withDensity hμ_eq⟩

end DiffConv

/-! ### Conditioning on `{p : ℝ × ℝ | p.1 < p.2}` -/

section CondLt

/-- For any atomless probability measure `μ` on `ℝ`, the strict order event
`{p : ℝ × ℝ | p.1 < p.2}` has product probability `1 / 2`. -/
theorem measure_prod_lt_eq_one_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    (μ.prod μ) {p : ℝ × ℝ | p.1 < p.2} = 1 / 2 := by
  let L : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  let G : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hL_meas : MeasurableSet L := measurableSet_lt measurable_fst measurable_snd
  have hD_meas : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hG_meas : MeasurableSet G := measurableSet_lt measurable_snd measurable_fst
  have hD_zero : (μ.prod μ) D = 0 := by
    rw [Measure.prod_apply hD_meas]
    have hsing : ∀ x : ℝ, μ (Prod.mk x ⁻¹' D) = 0 := by
      intro x
      have hset : Prod.mk x ⁻¹' D = {y : ℝ | x = y} := rfl
      have hset' : {y : ℝ | x = y} = ({x} : Set ℝ) := by ext y; simp [eq_comm]
      rw [hset, hset', measure_singleton]
    simp_rw [hsing, lintegral_zero]
  have hG_eq : (μ.prod μ) G = (μ.prod μ) L := by
    have hpre : Prod.swap ⁻¹' L = G := rfl
    rw [← hpre, ← Measure.map_apply measurable_swap hL_meas, Measure.prod_swap]
  have hunion : L ∪ (D ∪ G) = Set.univ := by
    ext ⟨x, y⟩
    simp only [mem_union, mem_univ, iff_true, L, D, G, Set.mem_ofPred_eq]
    exact lt_trichotomy x y
  have hdisj_DG : Disjoint D G := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ (hxy : x = y) (hyx : y < x)
    exact hyx.ne hxy.symm
  have hdisj_L : Disjoint L (D ∪ G) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ (hxy : x < y) (h : x = y ∨ y < x)
    rcases h with rfl | hyx
    · exact hxy.ne rfl
    · exact (hxy.trans hyx).false
  have hsum : (1 : ℝ≥0∞) = 2 * (μ.prod μ) L := by
    calc (1 : ℝ≥0∞)
        = (μ.prod μ) Set.univ := measure_univ.symm
      _ = (μ.prod μ) (L ∪ (D ∪ G)) := by rw [hunion]
      _ = (μ.prod μ) L + (μ.prod μ) (D ∪ G) := measure_union hdisj_L (hD_meas.union hG_meas)
      _ = (μ.prod μ) L + ((μ.prod μ) D + (μ.prod μ) G) := by
          rw [measure_union hdisj_DG hG_meas]
      _ = 2 * (μ.prod μ) L := by rw [hD_zero, zero_add, hG_eq, two_mul]
  have hhalf : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
  exact (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp
    (hsum.symm.trans hhalf.symm)

/-- Specialization of `measure_prod_lt_eq_one_half` to `μ = volume.withDensity (ENNReal.ofReal ∘ f)`
for a unimodal density `f`. -/
theorem IsUnimodalPDF.measure_prod_lt_eq_one_half {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    (μ.prod μ) {p : ℝ × ℝ | p.1 < p.2} = 1 / 2 := by
  subst hμ
  have : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
    hf.isProbabilityMeasure_withDensity
  exact PaperLib.ProbabilityTheory.measure_prod_lt_eq_one_half _

/-- Conditional on `{p : ℝ × ℝ | p.1 < p.2}`, the difference `p.1 - p.2` under `μ.prod μ` (where
`μ` has unimodal density `f`) has Lebesgue density
`fun z ↦ if z < 0 then 2 * diffConvDensity f z else 0`. -/
theorem IsUnimodalPDF.map_sub_cond_lt_eq_withDensity {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ((μ.prod μ)[|{p : ℝ × ℝ | p.1 < p.2}]).map (fun p : ℝ × ℝ ↦ p.1 - p.2) =
      volume.withDensity
        (fun z ↦ ENNReal.ofReal (if z < 0 then 2 * diffConvDensity f z else 0)) := by
  let L : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let δ : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
  have hδ_meas : Measurable δ := measurable_fst.sub measurable_snd
  have hL_meas : MeasurableSet L := measurableSet_lt measurable_fst measurable_snd
  have hL_pre : L = δ ⁻¹' Set.Iio 0 := by
    ext ⟨x, y⟩
    simp [L, δ, sub_neg]
  have hprob_L : (μ.prod μ) L = 1 / 2 := hf.measure_prod_lt_eq_one_half hμ
  have hinv_L : ((μ.prod μ) L)⁻¹ = 2 := by
    rw [hprob_L, one_div, inv_inv]
  ext s hs
  change (Measure.map δ ((μ.prod μ)[|L])) s = _
  rw [Measure.map_apply hδ_meas hs, ProbabilityTheory.cond, _root_.smul_apply, smul_eq_mul,
    hinv_L, Measure.restrict_apply (hδ_meas hs), hL_pre,
    ← preimage_inter, ← Measure.map_apply hδ_meas (hs.inter measurableSet_Iio),
    hf.map_sub_prod_eq_withDensity hμ, withDensity_apply _ (hs.inter measurableSet_Iio),
    withDensity_apply _ hs]
  rw [← lintegral_indicator (hs.inter measurableSet_Iio), ← lintegral_indicator hs]
  have h_ind_meas : Measurable (fun z : ℝ ↦
      (s ∩ Set.Iio 0).indicator (fun w ↦ ENNReal.ofReal (diffConvDensity f w)) z) :=
    hf.isSymmUnimodalPDF_diffConvDensity.measurable.ennreal_ofReal.indicator
      (hs.inter measurableSet_Iio)
  rw [← lintegral_const_mul 2 h_ind_meas]
  refine lintegral_congr fun z ↦ ?_
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  by_cases hzs : z ∈ s <;> by_cases hz0 : z < 0
  · have hmem : z ∈ s ∩ Set.Iio 0 := ⟨hzs, hz0⟩
    simp only [hmem, hzs, hz0, indicator_of_mem, ↓reduceIte]
    rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  · have hnot : z ∉ s ∩ Set.Iio 0 := fun h ↦ hz0 h.2
    simp [hnot, hzs, hz0]
  · have hnot : z ∉ s ∩ Set.Iio 0 := fun h ↦ hzs h.1
    simp [hnot, hzs]
  · have hnot : z ∉ s ∩ Set.Iio 0 := fun h ↦ hzs h.1
    simp [hnot, hzs]

/-- The `{p | p.1 < p.2}`-conditioned difference density
`fun z ↦ if z < 0 then 2 * diffConvDensity f z else 0` is monotone nondecreasing on `(-∞, 0)`. -/
theorem IsUnimodalPDF.monotoneOn_condDiffDensity {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) :
    MonotoneOn (fun z ↦ if z < 0 then 2 * diffConvDensity f z else 0) (Set.Iio 0) := by
  intro z₁ hz₁ z₂ hz₂ hz₁₂
  simp only [show z₁ < 0 from hz₁, show z₂ < 0 from hz₂, ↓reduceIte]
  exact mul_le_mul_of_nonneg_left
    (hf.monotoneOn_diffConvDensity hz₁.le hz₂.le hz₁₂) (by norm_num)

end CondLt

/-! ### Half-squared difference density and quantile density ordering -/

section HalfSqDiff

/-- The **half-squared transformation density** on `ℝ` induced from a symmetric function
`g : ℝ → ℝ` under `z ↦ z ^ 2 / 2`, equal to `(2 * g (Real.sqrt (2 * w))) / Real.sqrt (2 * w)` for
`0 < w` and `0` for `w ≤ 0`. -/
def halfSqDiffDensity (g : ℝ → ℝ) (w : ℝ) : ℝ :=
  if 0 < w then (2 * g (Real.sqrt (2 * w))) / Real.sqrt (2 * w) else 0

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.halfSqDiffDensity`. -/
theorem halfSqDiffDensity_def (g : ℝ → ℝ) :
    halfSqDiffDensity g =
      fun w ↦ if 0 < w then (2 * g (Real.sqrt (2 * w))) / Real.sqrt (2 * w) else 0 := by
  rfl

@[simp, grind =]
theorem halfSqDiffDensity_of_pos (g : ℝ → ℝ) {w : ℝ} (hw : 0 < w) :
    halfSqDiffDensity g w = (2 * g (Real.sqrt (2 * w))) / Real.sqrt (2 * w) := by
  rw [halfSqDiffDensity_def]
  exact ite_eq_left hw

@[simp, grind =]
theorem halfSqDiffDensity_of_nonpos (g : ℝ → ℝ) {w : ℝ} (hw : w ≤ 0) :
    halfSqDiffDensity g w = 0 := by
  rw [halfSqDiffDensity_def]
  exact ite_eq_right hw.not_gt

private lemma sqrt_two_mul_image_Ioi :
    (fun w : ℝ ↦ Real.sqrt (2 * w)) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext z
  simp only [mem_image, mem_Ioi]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    positivity
  · intro hz
    refine ⟨z ^ 2 / 2, by positivity, ?_⟩
    have hsq : 2 * (z ^ 2 / 2) = z ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hz.le]

private lemma sqrt_two_mul_injOn_Ioi : InjOn (fun w : ℝ ↦ Real.sqrt (2 * w)) (Set.Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ h
  have h1 : 0 ≤ 2 * w₁ := by linarith [mem_Ioi.mp hw₁]
  have h2 : 0 ≤ 2 * w₂ := by linarith [mem_Ioi.mp hw₂]
  have hsq : 2 * w₁ = 2 * w₂ := by
    dsimp only at h
    rw [← Real.sq_sqrt h1, h, Real.sq_sqrt h2]
  linarith

private lemma hasDerivWithinAt_sqrt_two_mul {w : ℝ} (hw : w ∈ Set.Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun u : ℝ ↦ Real.sqrt (2 * u)) ((Real.sqrt (2 * w))⁻¹) (Set.Ioi 0) w := by
  have hw_pos : 0 < w := hw
  have hd : HasDerivAt (fun u : ℝ ↦ Real.sqrt (2 * u)) (2 / (2 * Real.sqrt (2 * w))) w := by
    simpa only [mul_one, id_eq] using
      ((hasDerivAt_id w).const_mul 2).sqrt (by simp only [id_eq]; positivity)
  have hsimp : 2 / (2 * Real.sqrt (2 * w)) = (Real.sqrt (2 * w))⁻¹ := by
    have hne : Real.sqrt (2 * w) ≠ 0 := by positivity
    field
  rw [hsimp] at hd
  exact hd.hasDerivWithinAt

/-- Pointwise nonnegativity of `halfSqDiffDensity g` for a symmetric unimodal density `g`. -/
theorem IsSymmUnimodalPDF.halfSqDiffDensity_nonneg {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) (w : ℝ) :
    0 ≤ halfSqDiffDensity g w := by
  rcases lt_or_ge 0 w with hw | hw
  · rw [halfSqDiffDensity_of_pos g hw]
    exact div_nonneg (mul_nonneg (by norm_num) (hg.nonneg _)) (Real.sqrt_nonneg _)
  · rw [halfSqDiffDensity_of_nonpos g hw]

/-- `halfSqDiffDensity g` vanishes on `(-∞, 0]`. -/
theorem IsSymmUnimodalPDF.halfSqDiffDensity_eq_zero_on_Iic {g : ℝ → ℝ}
    (_hg : IsSymmUnimodalPDF g) {w : ℝ} (hw : w ≤ 0) :
    halfSqDiffDensity g w = 0 :=
  halfSqDiffDensity_of_nonpos g hw

/-- Borel measurability of `halfSqDiffDensity g` for a symmetric unimodal density `g`. -/
theorem IsSymmUnimodalPDF.measurable_halfSqDiffDensity {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) :
    Measurable (halfSqDiffDensity g) := by
  rw [halfSqDiffDensity_def]
  have hm_sqrt : Measurable (fun w : ℝ ↦ Real.sqrt (2 * w)) := by fun_prop
  exact Measurable.ite measurableSet_Ioi
    (((hg.measurable.comp hm_sqrt).const_mul 2).div hm_sqrt) measurable_const

/-- Antitonicity of `halfSqDiffDensity g` on `(0, ∞)` for a symmetric unimodal density `g`. -/
theorem IsSymmUnimodalPDF.halfSqDiffDensity_antitoneOn {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) :
    AntitoneOn (halfSqDiffDensity g) (Set.Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ hw₁₂
  rw [halfSqDiffDensity_of_pos g hw₁, halfSqDiffDensity_of_pos g hw₂]
  have hs₁_pos : 0 < Real.sqrt (2 * w₁) := Real.sqrt_pos.mpr (by linarith [mem_Ioi.mp hw₁])
  have hs₁₂ : Real.sqrt (2 * w₁) ≤ Real.sqrt (2 * w₂) :=
    Real.sqrt_le_sqrt (by linarith)
  have hg_le : 2 * g (Real.sqrt (2 * w₂)) ≤ 2 * g (Real.sqrt (2 * w₁)) :=
    mul_le_mul_of_nonneg_left
      (hg.antitoneOn hs₁_pos.le (hs₁_pos.le.trans hs₁₂) hs₁₂) (by norm_num)
  have hnn₂ : 0 ≤ 2 * g (Real.sqrt (2 * w₂)) := mul_nonneg (by norm_num) (hg.nonneg _)
  calc (2 * g (Real.sqrt (2 * w₂))) / Real.sqrt (2 * w₂)
      ≤ (2 * g (Real.sqrt (2 * w₂))) / Real.sqrt (2 * w₁) :=
        div_le_div_of_nonneg_left hnn₂ hs₁_pos hs₁₂
    _ ≤ (2 * g (Real.sqrt (2 * w₁))) / Real.sqrt (2 * w₁) :=
        div_le_div_of_nonneg_right hg_le hs₁_pos.le

/-- Lebesgue integrability of `halfSqDiffDensity g` for a symmetric unimodal density `g`. -/
theorem IsSymmUnimodalPDF.integrable_halfSqDiffDensity {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) :
    Integrable (halfSqDiffDensity g) := by
  have hint_Ioi : IntegrableOn (fun z : ℝ ↦ 2 * g z) (Set.Ioi 0) :=
    (hg.integrable.const_mul 2).integrableOn
  rw [← sqrt_two_mul_image_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun w hw ↦ hasDerivWithinAt_sqrt_two_mul hw) sqrt_two_mul_injOn_Ioi] at hint_Ioi
  have hcongr : IntegrableOn (halfSqDiffDensity g) (Set.Ioi 0) := by
    refine hint_Ioi.congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
    have hw_pos : 0 < w := hw
    dsimp only
    rw [halfSqDiffDensity_of_pos g hw_pos, smul_eq_mul,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))), div_eq_mul_inv, mul_comm]
  have heq_ind : halfSqDiffDensity g = (Set.Ioi 0).indicator (halfSqDiffDensity g) := by
    funext w
    by_cases hw : 0 < w
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw, halfSqDiffDensity_of_nonpos g (not_lt.mp hw)]
  rw [heq_ind, integrable_indicator_iff measurableSet_Ioi]
  exact hcongr

/-- Unit integral `∫ w, halfSqDiffDensity g w = 1` for a symmetric unimodal density `g`. -/
theorem IsSymmUnimodalPDF.integral_halfSqDiffDensity_eq_one {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) :
    ∫ w, halfSqDiffDensity g w = 1 := by
  have heq_ind : halfSqDiffDensity g = (Set.Ioi 0).indicator (halfSqDiffDensity g) := by
    funext w
    by_cases hw : 0 < w
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw, halfSqDiffDensity_of_nonpos g (not_lt.mp hw)]
  rw [heq_ind, integral_indicator measurableSet_Ioi]
  have hcov : ∫ w in Set.Ioi (0 : ℝ), halfSqDiffDensity g w =
      ∫ z in Set.Ioi (0 : ℝ), 2 * g z := by
    conv_rhs => rw [← sqrt_two_mul_image_Ioi]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun w hw ↦ hasDerivWithinAt_sqrt_two_mul hw) sqrt_two_mul_injOn_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hw_pos : 0 < w := hw
    rw [halfSqDiffDensity_of_pos g hw_pos, smul_eq_mul,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))), div_eq_mul_inv, mul_comm]
  rw [hcov, integral_const_mul]
  have hneg_img : (Neg.neg : ℝ → ℝ) '' Set.Ioi 0 = Set.Iio 0 := by
    ext z
    simp only [mem_image, mem_Ioi, mem_Iio]
    exact ⟨by rintro ⟨u, hu, rfl⟩; linarith, fun hz ↦ ⟨-z, by linarith, neg_neg z⟩⟩
  have hneg_inj : InjOn (Neg.neg : ℝ → ℝ) (Set.Ioi 0) := neg_injective.injOn
  have hneg_deriv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt Neg.neg (-1) (Set.Ioi 0) z :=
    fun z _ ↦ (hasDerivAt_neg z).hasDerivWithinAt
  have hIio : ∫ z in Set.Iio (0 : ℝ), g z = ∫ z in Set.Ioi (0 : ℝ), g z := by
    rw [← hneg_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hneg_deriv hneg_inj]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    simp [hg.even z]
  have hsplit : ∫ z, g z = (∫ z in Set.Iic (0 : ℝ), g z) + ∫ z in Set.Ioi (0 : ℝ), g z := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg.integrable.integrableOn hg.integrable.integrableOn, Iic_union_Ioi,
      Measure.restrict_univ]
  have hIic : ∫ z in Set.Iic (0 : ℝ), g z = ∫ z in Set.Iio (0 : ℝ), g z :=
    integral_Iic_eq_integral_Iio
  have hone := hg.integral_eq_one
  linarith

/-- The measure `volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w))` is a
probability measure whenever `g` is a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.isProbabilityMeasure_withDensity_halfSqDiffDensity {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) :
    IsProbabilityMeasure (volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg.integrable_halfSqDiffDensity
      (Eventually.of_forall hg.halfSqDiffDensity_nonneg),
    hg.integral_halfSqDiffDensity_eq_one, ENNReal.ofReal_one]

private lemma lintegral_Iio_neg_eq_Ioi (u : ℝ → ℝ≥0∞) :
    ∫⁻ z in Set.Iio (0 : ℝ), u z = ∫⁻ z in Set.Ioi (0 : ℝ), u (-z) := by
  have hneg_img : (Neg.neg : ℝ → ℝ) '' Set.Ioi 0 = Set.Iio 0 := by
    ext z
    simp only [mem_image, mem_Ioi, mem_Iio]
    exact ⟨by rintro ⟨x, hx, rfl⟩; linarith, fun hz ↦ ⟨-z, by linarith, neg_neg z⟩⟩
  rw [← hneg_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun z _ ↦ (hasDerivAt_neg z).hasDerivWithinAt) neg_injective.injOn]
  simp

private lemma lintegral_Ioi_two_mul_eq_halfSqDiffDensity {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ z in Set.Ioi (0 : ℝ),
        s.indicator 1 (z ^ 2 / 2) * ENNReal.ofReal (2 * g z) =
      (volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w))) s := by
  conv_lhs => rw [← sqrt_two_mul_image_Ioi]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun w hw ↦ hasDerivWithinAt_sqrt_two_mul hw) sqrt_two_mul_injOn_Ioi,
    withDensity_apply _ hs, ← lintegral_indicator hs]
  have hsplit : (∫⁻ w, s.indicator (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w)) w) =
      ∫⁻ w in Set.Ioi (0 : ℝ),
        s.indicator (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w)) w := by
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := volume), ← Iic_union_Ioi (a := (0 : ℝ)),
        lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
    have hIic_zero : ∫⁻ w in Set.Iic (0 : ℝ),
        s.indicator (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w)) w = 0 := by
      refine (lintegral_eq_zero_iff
        (hg.measurable_halfSqDiffDensity.ennreal_ofReal.indicator hs)).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
      by_cases hws : w ∈ s <;> simp [hws, halfSqDiffDensity_of_nonpos g hw]
    rw [hIic_zero, zero_add]
  rw [hsplit]
  refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw_pos : 0 < w := hw
  have hsq : (Real.sqrt (2 * w)) ^ 2 / 2 = w := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [hsq, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
  by_cases hws : w ∈ s
  · simp only [hws, indicator_of_mem, Pi.one_apply, one_mul, halfSqDiffDensity_of_pos g hw_pos]
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  · simp [hws]

/-- Pushing `volume.withDensity (ENNReal.ofReal ∘ g)` forward along `z ↦ z ^ 2 / 2` yields the
measure with density `halfSqDiffDensity g` whenever `g` is a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.map_half_sq_withDensity {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) :
    (volume.withDensity (fun z ↦ ENNReal.ofReal (g z))).map (fun z : ℝ ↦ z ^ 2 / 2) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w)) := by
  have hψ : Measurable (fun z : ℝ ↦ z ^ 2 / 2) := by fun_prop
  ext s hs
  rw [Measure.map_apply hψ hs, withDensity_apply _ (hψ hs),
    ← lintegral_indicator (hψ hs), ← lintegral_Ioi_two_mul_eq_halfSqDiffDensity hg hs]
  have hind : ∀ z : ℝ, ((fun u : ℝ ↦ u ^ 2 / 2) ⁻¹' s).indicator
      (fun u ↦ ENNReal.ofReal (g u)) z = s.indicator 1 (z ^ 2 / 2) * ENNReal.ofReal (g z) := by
    intro z
    by_cases hz : z ^ 2 / 2 ∈ s <;> simp [hz]
  simp_rw [hind]
  conv_lhs =>
    rw [← Measure.restrict_univ (μ := volume), ← Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
  have hIic : ∫⁻ z in Set.Iic (0 : ℝ), s.indicator 1 (z ^ 2 / 2) * ENNReal.ofReal (g z) =
      ∫⁻ z in Set.Ioi (0 : ℝ), s.indicator 1 (z ^ 2 / 2) * ENNReal.ofReal (g z) := by
    have hsingleton : Set.Iic (0 : ℝ) =ᵐ[volume] Set.Iio (0 : ℝ) := Iio_ae_eq_Iic.symm
    rw [setLIntegral_congr hsingleton, lintegral_Iio_neg_eq_Ioi]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [neg_sq, hg.even z]
  have hm_pos : Measurable (fun z : ℝ ↦
      s.indicator (1 : ℝ → ℝ≥0∞) (z ^ 2 / 2) * ENNReal.ofReal (g z)) :=
    ((measurable_one.indicator hs).comp hψ).mul hg.measurable.ennreal_ofReal
  rw [hIic, ← two_mul, ← lintegral_const_mul 2 hm_pos]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc, h2, ← ENNReal.ofReal_mul (by norm_num)]

/-- Pushing `volume.withDensity (fun z ↦ ENNReal.ofReal (if z < 0 then 2 * g z else 0))` forward
along `z ↦ z ^ 2 / 2` yields the exact same half-squared measure with density `halfSqDiffDensity g`
whenever `g` is a symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.map_half_sq_cond_neg_withDensity {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) :
    (volume.withDensity (fun z ↦ ENNReal.ofReal (if z < 0 then 2 * g z else 0))).map
        (fun z : ℝ ↦ z ^ 2 / 2) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w)) := by
  have hψ : Measurable (fun z : ℝ ↦ z ^ 2 / 2) := by fun_prop
  ext s hs
  rw [Measure.map_apply hψ hs, withDensity_apply _ (hψ hs),
    ← lintegral_indicator (hψ hs), ← lintegral_Ioi_two_mul_eq_halfSqDiffDensity hg hs]
  conv_lhs =>
    rw [← Measure.restrict_univ (μ := volume), ← Iio_union_Ici (a := (0 : ℝ)),
      lintegral_union measurableSet_Ici (Iio_disjoint_Ici le_rfl)]
  have hIci_zero : ∫⁻ z in Set.Ici (0 : ℝ),
      ((fun u : ℝ ↦ u ^ 2 / 2) ⁻¹' s).indicator
        (fun u ↦ ENNReal.ofReal (if u < 0 then 2 * g u else 0)) z = 0 := by
    have hm : Measurable (fun z : ℝ ↦
        ((fun u : ℝ ↦ u ^ 2 / 2) ⁻¹' s).indicator
          (fun u ↦ ENNReal.ofReal (if u < 0 then 2 * g u else 0)) z) :=
      (Measurable.ite measurableSet_Iio (hg.measurable.const_mul 2) measurable_const
        |>.ennreal_ofReal).indicator (hψ hs)
    rw [lintegral_eq_zero_iff hm]
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    have hnot : ¬ z < 0 := not_lt.mpr hz
    by_cases hzs : z ^ 2 / 2 ∈ s <;> simp [hzs, hnot]
  rw [hIci_zero, add_zero]
  have hIio : ∫⁻ z in Set.Iio (0 : ℝ),
      ((fun u : ℝ ↦ u ^ 2 / 2) ⁻¹' s).indicator
        (fun u ↦ ENNReal.ofReal (if u < 0 then 2 * g u else 0)) z =
      ∫⁻ z in Set.Iio (0 : ℝ), s.indicator 1 (z ^ 2 / 2) * ENNReal.ofReal (2 * g z) := by
    refine setLIntegral_congr_fun measurableSet_Iio fun z hz ↦ ?_
    have hz_lt : z < 0 := hz
    by_cases hzs : z ^ 2 / 2 ∈ s <;> simp [hzs, hz_lt]
  rw [hIio, lintegral_Iio_neg_eq_Ioi]
  refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun z _ ↦ ?_
  rw [neg_sq, hg.even z]

/-- If `μ` has unimodal Lebesgue density `f`, then the unconditional half-squared difference
pushforward `(μ.prod μ).map (fun p ↦ (p.1 - p.2) ^ 2 / 2)` has Lebesgue density
`halfSqDiffDensity (diffConvDensity f)`. -/
theorem IsUnimodalPDF.map_halfSqDiff_prod_eq_withDensity {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    (μ.prod μ).map (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity (diffConvDensity f) w)) := by
  have hcomp : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) =
      (fun z : ℝ ↦ z ^ 2 / 2) ∘ (fun p : ℝ × ℝ ↦ p.1 - p.2) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2),
    hf.map_sub_prod_eq_withDensity hμ,
    hf.isSymmUnimodalPDF_diffConvDensity.map_half_sq_withDensity]

/-- If `μ` has unimodal Lebesgue density `f`, then the `{p | p.1 < p.2}`-conditioned half-squared
difference pushforward `((μ.prod μ)[|{p | p.1 < p.2}]).map (fun p ↦ (p.1 - p.2) ^ 2 / 2)` coincides
with the unconditional half-squared difference law and has Lebesgue density
`halfSqDiffDensity (diffConvDensity f)`. -/
theorem IsUnimodalPDF.map_halfSqDiff_cond_lt_eq_withDensity {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ((μ.prod μ)[|{p : ℝ × ℝ | p.1 < p.2}]).map (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity (diffConvDensity f) w)) := by
  have hcomp : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) =
      (fun z : ℝ ↦ z ^ 2 / 2) ∘ (fun p : ℝ × ℝ ↦ p.1 - p.2) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2),
    hf.map_sub_cond_lt_eq_withDensity hμ,
    hf.isSymmUnimodalPDF_diffConvDensity.map_half_sq_cond_neg_withDensity]

/-! ### Quantile positivity and density ordering -/

/-- The cumulative distribution function of
`volume.withDensity (ENNReal.ofReal ∘ halfSqDiffDensity g)` vanishes on `(-∞, 0]`. -/
theorem IsSymmUnimodalPDF.cdf_withDensity_halfSqDiffDensity_of_nonpos {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) {ν : Measure ℝ}
    (hν : ν = volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w)))
    {w : ℝ} (hw : w ≤ 0) :
    cdf ν w = 0 := by
  subst hν
  have : IsProbabilityMeasure
      (volume.withDensity (fun u ↦ ENNReal.ofReal (halfSqDiffDensity g u))) :=
    hg.isProbabilityMeasure_withDensity_halfSqDiffDensity
  rw [cdf_eq_real, Measure.real, withDensity_apply _ measurableSet_Iic]
  have hzero : ∫⁻ u in Set.Iic w, ENNReal.ofReal (halfSqDiffDensity g u) = 0 := by
    rw [lintegral_eq_zero_iff hg.measurable_halfSqDiffDensity.ennreal_ofReal]
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    simp [halfSqDiffDensity_of_nonpos g (hu.trans hw)]
  rw [hzero, ENNReal.toReal_zero]

/-- Every interior quantile `ν.quantile t` (`t ∈ (0, 1)`) of the half-squared measure `ν` associated
with a symmetric unimodal density `g` is strictly positive. -/
theorem IsSymmUnimodalPDF.quantile_withDensity_halfSqDiffDensity_pos {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) {ν : Measure ℝ}
    (hν : ν = volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w)))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 < ν.quantile t := by
  by_contra! hle
  have hcdf_le : cdf ν (ν.quantile t) ≤ cdf ν 0 := monotone_cdf ν hle
  rw [hg.cdf_withDensity_halfSqDiffDensity_of_nonpos hν le_rfl] at hcdf_le
  exact (ht.1.trans_le (Measure.le_cdf_quantile ν ht.2)).not_ge hcdf_le

/-- If `h : ℝ → ℝ` is antitone on `(0, ∞)` and every interior quantile of `ν` is strictly positive,
then `t ↦ h (ν.quantile t)` is antitone on `(0, 1)`. -/
theorem antitoneOn_comp_quantile {h : ℝ → ℝ} {ν : Measure ℝ}
    (hh : AntitoneOn h (Set.Ioi 0)) (hq : ∀ t ∈ Set.Ioo 0 1, 0 < ν.quantile t) :
    AntitoneOn (fun t ↦ h (ν.quantile t)) (Set.Ioo 0 1) := by
  intro p hp q hq' hpq
  exact hh (hq p hp) (hq q hq') (Measure.monotoneOn_quantile ν hp hq' hpq)

/-- For any symmetric unimodal density `g` and
`ν = volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w))`, the composition
`t ↦ halfSqDiffDensity g (ν.quantile t)` is antitone on `(0, 1)`. -/
theorem IsSymmUnimodalPDF.antitoneOn_halfSqDiffDensity_quantile {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) {ν : Measure ℝ}
    (hν : ν = volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w))) :
    AntitoneOn (fun t ↦ halfSqDiffDensity g (ν.quantile t)) (Set.Ioo 0 1) :=
  antitoneOn_comp_quantile hg.halfSqDiffDensity_antitoneOn
    (fun _ ht ↦ hg.quantile_withDensity_halfSqDiffDensity_pos hν ht)

/-- **General Quantile Density Ordering for Half-Squared Unimodal Laws**: for `0 < p ≤ q < 1`,
`halfSqDiffDensity g (ν.quantile q) ≤ halfSqDiffDensity g (ν.quantile p)`. -/
theorem IsSymmUnimodalPDF.halfSqDiffDensity_quantile_le {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) {ν : Measure ℝ}
    (hν : ν = volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w)))
    {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hpq : p ≤ q) :
    halfSqDiffDensity g (ν.quantile q) ≤ halfSqDiffDensity g (ν.quantile p) :=
  hg.antitoneOn_halfSqDiffDensity_quantile hν hp hq hpq

/-- Parameterized specialization of `IsSymmUnimodalPDF.antitoneOn_halfSqDiffDensity_quantile`:
for `ν = volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w))`, every `γ ≥ 0`, and
`ε ∈ (0, 1 / (1 + γ))` with `0 < ν.quantile (γ * ε)`, we have `γ * ε ≤ 1 - ε`,
`ν.quantile (γ * ε) ≤ ν.quantile (1 - ε)`, and
`halfSqDiffDensity g (ν.quantile (1 - ε)) ≤ halfSqDiffDensity g (ν.quantile (γ * ε))`. -/
theorem IsSymmUnimodalPDF.halfSqDiffDensity_quantile_ordering {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) {ν : Measure ℝ}
    (hν : ν = volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w)))
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : ε ∈ Set.Ioo 0 (1 / (1 + γ)))
    (hq : 0 < ν.quantile (γ * ε)) :
    γ * ε ≤ 1 - ε ∧ ν.quantile (γ * ε) ≤ ν.quantile (1 - ε) ∧
      halfSqDiffDensity g (ν.quantile (1 - ε)) ≤ halfSqDiffDensity g (ν.quantile (γ * ε)) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hsum_lt : (1 + γ) * ε < 1 := by
    calc (1 + γ) * ε < (1 + γ) * (1 / (1 + γ)) := mul_lt_mul_of_pos_left hε.2 h1γ
      _ = 1 := mul_one_div_cancel h1γ.ne'
  have hγε_lt : γ * ε < 1 - ε := by linarith
  have hγε_le : γ * ε ≤ 1 - ε := hγε_lt.le
  have h1ε_mem : 1 - ε ∈ Set.Ioo 0 1 := ⟨by nlinarith [hε.1], by linarith [hε.1]⟩
  have hq_le : ν.quantile (γ * ε) ≤ ν.quantile (1 - ε) := by
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · rw [zero_mul, Measure.quantile_of_nonpos ν le_rfl]
      exact (hg.quantile_withDensity_halfSqDiffDensity_pos hν h1ε_mem).le
    · have hγε_mem : γ * ε ∈ Set.Ioo 0 1 :=
        ⟨mul_pos hγ_pos hε.1, hγε_lt.trans h1ε_mem.2⟩
      exact Measure.monotoneOn_quantile ν hγε_mem h1ε_mem hγε_le
  have hq2_pos : 0 < ν.quantile (1 - ε) := hq.trans_le hq_le
  exact ⟨hγε_le, hq_le, hg.halfSqDiffDensity_antitoneOn hq hq2_pos hq_le⟩

/-- Unconditional specialization of `IsSymmUnimodalPDF.halfSqDiffDensity_quantile_ordering` for
`0 < γ`: since `γ * ε ∈ (0, 1)`, `0 < ν.quantile (γ * ε)` holds automatically without an extra
hypothesis. -/
theorem IsSymmUnimodalPDF.halfSqDiffDensity_quantile_ordering_of_pos {g : ℝ → ℝ}
    (hg : IsSymmUnimodalPDF g) {ν : Measure ℝ}
    (hν : ν = volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity g w)))
    {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 (1 / (1 + γ))) :
    γ * ε ≤ 1 - ε ∧ ν.quantile (γ * ε) ≤ ν.quantile (1 - ε) ∧
      halfSqDiffDensity g (ν.quantile (1 - ε)) ≤ halfSqDiffDensity g (ν.quantile (γ * ε)) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hsum_lt : (1 + γ) * ε < 1 := by
    calc (1 + γ) * ε < (1 + γ) * (1 / (1 + γ)) := mul_lt_mul_of_pos_left hε.2 h1γ
      _ = 1 := mul_one_div_cancel h1γ.ne'
  have hγε_mem : γ * ε ∈ Set.Ioo 0 1 := ⟨mul_pos hγ hε.1, by linarith [hε.1]⟩
  exact hg.halfSqDiffDensity_quantile_ordering hν hγ.le hε
    (hg.quantile_withDensity_halfSqDiffDensity_pos hν hγε_mem)

end HalfSqDiff

end PaperLib.ProbabilityTheory
