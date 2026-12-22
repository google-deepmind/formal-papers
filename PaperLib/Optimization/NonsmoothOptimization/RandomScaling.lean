/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random Scaling Taylor Identities for Nonsmooth Optimization

Line-segment fundamental theorem of calculus representations and randomized path-integration
identities on real inner product and Hilbert spaces:

1. **Line-segment gradient predicate (`NonsmoothOptimization.IsLineIntegralGradient`)**:
   `t ↦ ⟪g (a + t • (b - a)), b - a⟫_ℝ` is interval-integrable on `0..1` and
   `f b - f a = ∫ t in (0 : ℝ)..1, ⟪g (a + t • (b - a)), b - a⟫_ℝ` for all `a, b : E`,
   established from Fréchet derivatives (`lineSegment_ftc_of_hasFDerivAt`), gradients
   (`lineSegment_ftc_of_hasGradientAt`, `lineSegment_ftc_of_hasGradientAt_of_continuousOn`),
   and continuous real derivatives (`isLineIntegralGradient_real_of_hasDerivAt_of_continuous`).
2. **Exponential-measure interval restriction**: `integrableOn_Ioc_of_integrable_expMeasure`
   and `intervalIntegrable_of_integrable_expMeasure` deduce local Lebesgue integrability on
   `[0, s]` from global integrability against `ProbabilityTheory.expMeasure lam` (`0 < lam`).
3. **Exponential random scaling Taylor identity** (Zhang–Cutkosky, 2024): for `0 < lam`,
   if `f (x + s • Δ) - f x = ∫ t in (0 : ℝ)..1, ⟪g (x + t • (s • Δ)), s • Δ⟫_ℝ` for `s ≥ 0`
   and `s ↦ ⟪g (x + s • Δ), Δ⟫_ℝ` is `expMeasure lam`-integrable, then
   `s ↦ f (x + s • Δ) - f x` is `expMeasure lam`-integrable (`integrable_sub_expMeasure`) and
   `∫ s, (f (x + s • Δ) - f x) ∂(expMeasure lam) =`
   `lam⁻¹ * ∫ s, ⟪g (x + s • Δ), Δ⟫_ℝ ∂(expMeasure lam)` (`integral_sub_expMeasure_eq`).
4. **Uniform line-segment identity** (Cutkosky–Mehta–Orabona, 2023): on a real Hilbert space
   `E`, `f (x + Δ) - f x = ⟪∫ s, g (x + s • Δ) ∂(TauCeti.Probability.uniformMeasure 0 1), Δ⟫_ℝ`
   (`integral_lineSegment_uniformMeasure_eq`).

## References

* Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou, Tong Zhang, *StoSignSGD: Unbiased Structural
  Stochasticity Fixes SignSGD for Training Large Language Models*, arXiv:2604.15416 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal InnerProductSpace

namespace NonsmoothOptimization

/-! ### 1. Line-Segment Fundamental Theorem of Calculus -/

section LineSegmentFTC

/-- A vector field `g : E → E` is a *line-integral gradient* of `f : E → ℝ` if for every
pair `a, b : E`, `t ↦ ⟪g (a + t • (b - a)), b - a⟫_ℝ` is interval-integrable on `0..1` and
`f b - f a = ∫ t in (0 : ℝ)..1, ⟪g (a + t • (b - a)), b - a⟫_ℝ`. -/
def IsLineIntegralGradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) : Prop :=
  ∀ a b : E,
    IntervalIntegrable (fun t : ℝ ↦ ⟪g (a + t • (b - a)), b - a⟫_ℝ) volume 0 1 ∧
    f b - f a = ∫ t in (0 : ℝ)..1, ⟪g (a + t • (b - a)), b - a⟫_ℝ

/-- Definitional expansion of `NonsmoothOptimization.IsLineIntegralGradient`. -/
theorem isLineIntegralGradient_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) :
    IsLineIntegralGradient f g =
      (∀ a b : E,
        IntervalIntegrable (fun t : ℝ ↦ ⟪g (a + t • (b - a)), b - a⟫_ℝ) volume 0 1 ∧
        f b - f a = ∫ t in (0 : ℝ)..1, ⟪g (a + t • (b - a)), b - a⟫_ℝ) := by rfl

/-- Logical characterization of `NonsmoothOptimization.IsLineIntegralGradient`. -/
theorem isLineIntegralGradient_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} :
    IsLineIntegralGradient f g ↔
      ∀ a b : E,
        IntervalIntegrable (fun t : ℝ ↦ ⟪g (a + t • (b - a)), b - a⟫_ℝ) volume 0 1 ∧
        f b - f a = ∫ t in (0 : ℝ)..1, ⟪g (a + t • (b - a)), b - a⟫_ℝ := by rfl

/-- Interval integrability of the directional derivative along `[a, b]` from
`IsLineIntegralGradient`. -/
theorem IsLineIntegralGradient.intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (h : IsLineIntegralGradient f g)
    (a b : E) :
    IntervalIntegrable (fun t : ℝ ↦ ⟪g (a + t • (b - a)), b - a⟫_ℝ) volume 0 1 :=
  ((isLineIntegralGradient_iff.1 h) a b).1

/-- Applying `IsLineIntegralGradient` to endpoints `a` and `b`. -/
theorem IsLineIntegralGradient.apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (h : IsLineIntegralGradient f g) (a b : E) :
    f b - f a = ∫ t in (0 : ℝ)..1, ⟪g (a + t • (b - a)), b - a⟫_ℝ :=
  ((isLineIntegralGradient_iff.1 h) a b).2

/-- Specialization of `IsLineIntegralGradient` along a ray `s ↦ x + s • Δ`. -/
theorem IsLineIntegralGradient.ray_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E}
    (h : IsLineIntegralGradient f g) (x Δ : E) (s : ℝ) :
    f (x + s • Δ) - f x = ∫ t in (0 : ℝ)..1, ⟪g (x + t • (s • Δ)), s • Δ⟫_ℝ := by
  simpa using h.apply x (x + s • Δ)

/-- Fundamental theorem of calculus along a line segment from Fréchet differentiability on
`(0, 1)` and continuity on `[0, 1]`. -/
theorem lineSegment_ftc_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {a b : E}
    (hcont : ContinuousOn (fun t : ℝ ↦ f (a + t • (b - a))) (Set.Icc 0 1))
    (hf' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasFDerivAt f (f' (a + t • (b - a))) (a + t • (b - a)))
    (hint : IntervalIntegrable (fun t : ℝ ↦ f' (a + t • (b - a)) (b - a)) volume 0 1) :
    f b - f a = ∫ t in (0 : ℝ)..1, f' (a + t • (b - a)) (b - a) := by
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (a + s • (b - a))) (f' (a + t • (b - a)) (b - a)) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ a + s • (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a
    exact (hf' t ht).comp_hasDerivAt t hline
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  simpa using hftc.symm

/-- Fundamental theorem of calculus along a line segment from gradient differentiability on
`(0, 1)` and continuity on `[0, 1]`. -/
theorem lineSegment_ftc_of_hasGradientAt_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E} {a b : E}
    (hcont : ContinuousOn (fun t : ℝ ↦ f (a + t • (b - a))) (Set.Icc 0 1))
    (hg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasGradientAt f (g (a + t • (b - a))) (a + t • (b - a)))
    (hint : IntervalIntegrable (fun t : ℝ ↦ ⟪g (a + t • (b - a)), b - a⟫_ℝ) volume 0 1) :
    f b - f a = ∫ t in (0 : ℝ)..1, ⟪g (a + t • (b - a)), b - a⟫_ℝ := by
  let f' : E → E →L[ℝ] ℝ := fun y ↦ InnerProductSpace.toDual ℝ E (g y)
  have hf' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasFDerivAt f (f' (a + t • (b - a))) (a + t • (b - a)) :=
    fun t ht ↦ (hg t ht).hasFDerivAt
  have hint' : IntervalIntegrable (fun t : ℝ ↦ f' (a + t • (b - a)) (b - a)) volume 0 1 := by
    simpa only [f', InnerProductSpace.toDual_apply_apply] using hint
  simpa only [f', InnerProductSpace.toDual_apply_apply] using
    lineSegment_ftc_of_hasFDerivAt hcont hf' hint'

/-- Fundamental theorem of calculus along a line segment from gradient differentiability on
`[0, 1]`. -/
theorem lineSegment_ftc_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E} {a b : E}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasGradientAt f (g (a + t • (b - a))) (a + t • (b - a)))
    (hint : IntervalIntegrable (fun t : ℝ ↦ ⟪g (a + t • (b - a)), b - a⟫_ℝ) volume 0 1) :
    f b - f a = ∫ t in (0 : ℝ)..1, ⟪g (a + t • (b - a)), b - a⟫_ℝ := by
  have hline_cont : Continuous (fun t : ℝ ↦ a + t • (b - a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : ContinuousOn (fun t : ℝ ↦ f (a + t • (b - a))) (Set.Icc 0 1) := by
    intro t ht
    have hline_at : ContinuousAt (fun s : ℝ ↦ a + s • (b - a)) t := hline_cont.continuousAt
    have hf_at : ContinuousAt (fun s : ℝ ↦ f (a + s • (b - a))) t :=
      ContinuousAt.comp (g := f) (f := fun s : ℝ ↦ a + s • (b - a))
        (hg t ht).continuousAt hline_at
    exact hf_at.continuousWithinAt
  exact lineSegment_ftc_of_hasGradientAt_of_continuousOn hcont
    (fun t ht ↦ hg t ⟨ht.1.le, ht.2.le⟩) hint

/-- Every everywhere gradient-differentiable function with continuous gradient satisfies
`IsLineIntegralGradient`. -/
theorem isLineIntegralGradient_of_hasGradientAt_of_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hg : ∀ y : E, HasGradientAt f (g y) y) (hg_cont : Continuous g) :
    IsLineIntegralGradient f g := by
  rw [isLineIntegralGradient_iff]
  intro a b
  have hline_cont : Continuous (fun t : ℝ ↦ a + t • (b - a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hint_cont : Continuous (fun t : ℝ ↦ ⟪g (a + t • (b - a)), b - a⟫_ℝ) :=
    (hg_cont.comp hline_cont).inner continuous_const
  have hint : IntervalIntegrable (fun t : ℝ ↦ ⟪g (a + t • (b - a)), b - a⟫_ℝ) volume 0 1 :=
    hint_cont.intervalIntegrable 0 1
  exact ⟨hint, lineSegment_ftc_of_hasGradientAt (fun t _ ↦ hg _) hint⟩

/-- One-dimensional specialization of `isLineIntegralGradient_of_hasGradientAt_of_continuous`. -/
theorem isLineIntegralGradient_real_of_hasDerivAt_of_continuous {f g : ℝ → ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (g y) y) (hg_cont : Continuous g) :
    IsLineIntegralGradient f g :=
  isLineIntegralGradient_of_hasGradientAt_of_continuous (fun y ↦ (hf y).hasGradientAt') hg_cont

end LineSegmentFTC

/-! ### 2. Interval Integrability from Exponential Integrability -/

section ExponentialIntervalIntegrable

/-- Exponential integrability at rate `lam > 0` implies `AEStronglyMeasurable` with respect to
Lebesgue measure restricted to `(0, ∞)`. -/
theorem aestronglyMeasurable_Ioi_of_integrable_expMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {lam : ℝ} (hlam : 0 < lam) {h : ℝ → F}
    (hh : Integrable h (expMeasure lam)) :
    AEStronglyMeasurable h (volume.restrict (Set.Ioi 0)) := by
  have hw : IntegrableOn (fun u ↦ (lam * Real.exp (-(lam * u))) • h u) (Set.Ioi 0) volume :=
    (integrable_expMeasure_iff_integrableOn_Ioi hlam h).1 hh
  have hinv : Continuous (fun u : ℝ ↦ (lam * Real.exp (-(lam * u)))⁻¹) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).inv₀
      fun u ↦ mul_ne_zero hlam.ne' (Real.exp_ne_zero _)
  have hsmul : AEStronglyMeasurable
      (fun u ↦ (lam * Real.exp (-(lam * u)))⁻¹ • ((lam * Real.exp (-(lam * u))) • h u))
      (volume.restrict (Set.Ioi 0)) :=
    hinv.aestronglyMeasurable.smul hw.aestronglyMeasurable
  refine hsmul.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hlam.ne' (Real.exp_ne_zero _)), one_smul]

/-- Any `expMeasure lam`-integrable function (`lam > 0`) is Lebesgue integrable on `(0, s]` for
every `s : ℝ`. -/
theorem integrableOn_Ioc_of_integrable_expMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {lam : ℝ} (hlam : 0 < lam) (s : ℝ) {h : ℝ → F}
    (hh : Integrable h (expMeasure lam)) :
    IntegrableOn h (Set.Ioc 0 s) volume := by
  rcases le_or_gt s 0 with hs | hs
  · rw [Set.Ioc_eq_empty (not_lt.mpr hs)]
    exact integrableOn_empty
  · have hw : IntegrableOn (fun u ↦ (lam * Real.exp (-(lam * u))) • h u) (Set.Ioc 0 s) volume :=
      ((integrable_expMeasure_iff_integrableOn_Ioi hlam h).1 hh).mono_set Set.Ioc_subset_Ioi_self
    have haesm : AEStronglyMeasurable h (volume.restrict (Set.Ioc 0 s)) :=
      (aestronglyMeasurable_Ioi_of_integrable_expMeasure hlam hh).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
    have hpos : 0 < lam * Real.exp (-(lam * s)) := mul_pos hlam (Real.exp_pos _)
    refine (hw.smul (lam * Real.exp (-(lam * s)))⁻¹).mono haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hle : lam * Real.exp (-(lam * s)) ≤ lam * Real.exp (-(lam * u)) := by
      gcongr
      exact hu.2
    have hpos_u : 0 < lam * Real.exp (-(lam * u)) := mul_pos hlam (Real.exp_pos _)
    change ‖h u‖ ≤ ‖(lam * Real.exp (-(lam * s)))⁻¹ •
      ((lam * Real.exp (-(lam * u))) • h u)‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      norm_smul, Real.norm_of_nonneg hpos_u.le]
    calc ‖h u‖
        = (lam * Real.exp (-(lam * u)))⁻¹ * (lam * Real.exp (-(lam * u)) * ‖h u‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos_u.ne', one_mul]
      _ ≤ (lam * Real.exp (-(lam * s)))⁻¹ * (lam * Real.exp (-(lam * u)) * ‖h u‖) := by
            gcongr

/-- Any `expMeasure lam`-integrable function (`lam > 0`) is `IntervalIntegrable` on `0..s` for
every `s ≥ 0`. -/
theorem intervalIntegrable_of_integrable_expMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) {h : ℝ → F}
    (hh : Integrable h (expMeasure lam)) :
    IntervalIntegrable h volume 0 s :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2
    (integrableOn_Ioc_of_integrable_expMeasure hlam s hh)

end ExponentialIntervalIntegrable

/-! ### 3. Exponential Random Scaling Taylor Identity (Zhang–Cutkosky) -/

section ExponentialRandomScaling

private lemma ray_intervalIntegral_rescale {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → E} {x Δ : E} {s : ℝ} (hs : 0 < s) :
    (∫ t in (0 : ℝ)..1, ⟪g (x + t • (s • Δ)), s • Δ⟫_ℝ) =
      ∫ u in Set.Ioc 0 s, ⟪g (x + u • Δ), Δ⟫_ℝ := by
  have hrewrite :
      (fun t : ℝ ↦ ⟪g (x + t • (s • Δ)), s • Δ⟫_ℝ) =
        fun t : ℝ ↦ s * ⟪g (x + (s * t) • Δ), Δ⟫_ℝ := by
    ext t
    rw [real_inner_smul_right, smul_smul, mul_comm t s]
  rw [hrewrite, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun u : ℝ ↦ ⟪g (x + u • Δ), Δ⟫_ℝ) hs.ne',
    smul_eq_mul, mul_zero, mul_one, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul,
    intervalIntegral.integral_of_le hs.le]

private def expScalingKernel (lam : ℝ) (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ (lam * Real.exp (-(lam * q.1))) * φ q.2) p

private lemma expScalingKernel_fst_eq {lam : ℝ} {φ : ℝ → ℝ} (s u : ℝ) :
    expScalingKernel lam φ (s, u) =
      (lam * Real.exp (-(lam * s))) * (Set.Iic s).indicator φ u := by
  simp only [expScalingKernel, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iic]
  split_ifs <;> ring

private lemma expScalingKernel_snd_eq {lam : ℝ} {φ : ℝ → ℝ} (s u : ℝ) :
    expScalingKernel lam φ (s, u) =
      (Set.Ici u).indicator (fun r ↦ lam * Real.exp (-(lam * r))) s * φ u := by
  simp only [expScalingKernel, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ici]
  split_ifs <;> ring

private lemma integrable_expScalingKernel {lam : ℝ} (hlam : 0 < lam) {φ : ℝ → ℝ}
    (hφ : Integrable φ (expMeasure lam)) :
    Integrable (expScalingKernel lam φ)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hφ_meas : AEStronglyMeasurable φ μ :=
    aestronglyMeasurable_Ioi_of_integrable_expMeasure hlam hφ
  have hfst_cont : Continuous (fun q : ℝ × ℝ ↦ lam * Real.exp (-(lam * q.1))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg)
  have hsnd_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ φ q.2) (μ.prod μ) :=
    hφ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hK_meas : AEStronglyMeasurable (expScalingKernel lam φ) (μ.prod μ) :=
    (hfst_cont.aestronglyMeasurable.mul hsnd_meas).indicator hS
  refine ⟨hK_meas, ?_⟩
  change ∫⁻ p, ‖expScalingKernel lam φ p‖ₑ ∂(μ.prod μ) < ⊤
  rw [lintegral_prod_symm _ hK_meas.eNorm]
  have hinner : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∫⁻ s, ‖expScalingKernel lam φ (s, u)‖ₑ ∂μ) =
        ENNReal.ofReal lam⁻¹ * ‖(lam * Real.exp (-(lam * u))) * φ u‖ₑ := by
    intro u hu
    have hnorm : (fun s : ℝ ↦ ‖expScalingKernel lam φ (s, u)‖ₑ) =
        fun s ↦ (Set.Ici u).indicator
          (fun r ↦ ENNReal.ofReal (lam * Real.exp (-(lam * r)))) s * ‖φ u‖ₑ := by
      ext s
      rw [expScalingKernel_snd_eq, eNorm_mul]
      by_cases hsu : s ∈ Set.Ici u
      · have hpos : 0 ≤ lam * Real.exp (-(lam * s)) :=
          mul_nonneg hlam.le (Real.exp_nonneg _)
        rw [Set.indicator_of_mem hsu, Set.indicator_of_mem hsu, Real.eNorm_of_nonneg hpos]
      · rw [Set.indicator_of_notMem hsu, Set.indicator_of_notMem hsu, eNorm_zero, zero_mul]
    rw [hnorm, lintegral_mul_const' _ _ eNorm_ne_top]
    have hIci_sub : Set.Ici u ⊆ Set.Ioi 0 := Set.Ici_subset_Ioi.mpr hu
    have htail : (∫⁻ s, (Set.Ici u).indicator
        (fun r ↦ ENNReal.ofReal (lam * Real.exp (-(lam * r)))) s ∂μ) =
        ENNReal.ofReal (Real.exp (-(lam * u))) := by
      rw [lintegral_indicator measurableSet_Ici]
      simp only [μ, Measure.restrict_restrict measurableSet_Ici,
        Set.inter_eq_left.mpr hIci_sub]
      have hdens : ∫⁻ s in Set.Ici u,
          ENNReal.ofReal (lam * Real.exp (-(lam * s))) ∂volume =
          expMeasure lam (Set.Ici u) := by
        rw [expMeasure_eq_withDensity_restrict_Ioi,
          withDensity_apply _ measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici,
          Set.inter_eq_left.mpr hIci_sub]
        refine setLIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_
        have hs_pos : 0 < s := hIci_sub hs
        rw [exponentialPDF_eq]
        simp [hs_pos.le]
      have hdiff : Set.Ici u \ {u} = Set.Ioi u := by
        ext s
        simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
        exact ⟨fun h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2), fun h ↦ ⟨h.le, h.ne'⟩⟩
      have heq : expMeasure lam (Set.Ici u) = expMeasure lam (Set.Ioi u) := by
        rw [← hdiff, measure_sdiff (s₁ := Set.Ici u) (s₂ := {u})
          (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))
          (measurableSet_singleton u).nullMeasurableSet (by simp)]
        simp
      rw [hdens, heq, measure_Ioi_expMeasure hlam u, ite_eq_left_iff.mpr (fun h ↦ absurd hu.le h)]
    rw [htail, eNorm_mul, Real.eNorm_of_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _)),
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le), ← mul_assoc,
      inv_mul_cancel₀ hlam.ne', one_mul]
  have hcongr :
      (∫⁻ u, (∫⁻ s, ‖expScalingKernel lam φ (s, u)‖ₑ ∂μ) ∂μ) =
        ∫⁻ u, ENNReal.ofReal lam⁻¹ * ‖(lam * Real.exp (-(lam * u))) * φ u‖ₑ ∂μ :=
    lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hinner u hu)
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hw : IntegrableOn (fun u ↦ (lam * Real.exp (-(lam * u))) * φ u) (Set.Ioi 0) volume := by
    simpa [smul_eq_mul] using (integrable_expMeasure_iff_integrableOn_Ioi hlam φ).1 hφ
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.hasFiniteIntegral

private lemma setIntegral_expScalingKernel_fst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam : ℝ} {x Δ : E} {f : E → ℝ} {g : E → E}
    (hftc : ∀ s : ℝ, 0 ≤ s →
      f (x + s • Δ) - f x = ∫ t in (0 : ℝ)..1, ⟪g (x + t • (s • Δ)), s • Δ⟫_ℝ) :
    ∀ s ∈ Set.Ioi (0 : ℝ),
      (∫ u, expScalingKernel lam (fun u ↦ ⟪g (x + u • Δ), Δ⟫_ℝ) (s, u)
          ∂(volume.restrict (Set.Ioi 0))) =
        (lam * Real.exp (-(lam * s))) * (f (x + s • Δ) - f x) := by
  intro s hs
  have hs_pos : 0 < s := hs
  simp_rw [expScalingKernel_fst_eq]
  rw [integral_const_mul, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi,
    ← ray_intervalIntegral_rescale hs_pos, ← hftc s hs_pos.le]

private lemma setIntegral_expScalingKernel_snd {lam : ℝ} (hlam : 0 < lam) {φ : ℝ → ℝ} :
    ∀ u ∈ Set.Ioi (0 : ℝ),
      (∫ s, expScalingKernel lam φ (s, u) ∂(volume.restrict (Set.Ioi 0))) =
        lam⁻¹ * ((lam * Real.exp (-(lam * u))) * φ u) := by
  intro u hu
  have hu_pos : 0 < u := hu
  simp_rw [expScalingKernel_snd_eq]
  rw [integral_mul_const]
  have hIci_sub : Set.Ici u ⊆ Set.Ioi 0 := Set.Ici_subset_Ioi.mpr hu_pos
  have htail : (∫ s, (Set.Ici u).indicator (fun r ↦ lam * Real.exp (-(lam * r))) s
      ∂(volume.restrict (Set.Ioi 0))) = Real.exp (-(lam * u)) := by
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_left.mpr hIci_sub, ← Set.inter_eq_left.mpr hIci_sub,
      ← Measure.restrict_restrict measurableSet_Ici, ← integral_indicator measurableSet_Ici]
    have hmul : (fun s : ℝ ↦ (Set.Ici u).indicator (fun r ↦ lam * Real.exp (-(lam * r))) s) =
        fun s : ℝ ↦ (lam * Real.exp (-(lam * s))) • (Set.Ici u).indicator (1 : ℝ → ℝ) s := by
      ext s
      by_cases hs : s ∈ Set.Ici u <;> simp [hs]
    rw [hmul, ← integral_expMeasure_eq_integral_Ioi hlam,
      integral_indicator_one measurableSet_Ici]
    have hdiff : Set.Ici u \ {u} = Set.Ioi u := by
      ext s
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2), fun h ↦ ⟨h.le, h.ne'⟩⟩
    have hIci_fin : (expMeasure lam) (Set.Ici u) ≠ ⊤ :=
      ((measure_mono hIci_sub).trans_lt
        (by rw [measure_Ioi_expMeasure hlam 0]; simp)).ne
    have hreal : (expMeasure lam).real (Set.Ici u) = (expMeasure lam).real (Set.Ioi u) := by
      rw [← hdiff, measureReal_sdiff (Set.singleton_subset_iff.mpr le_rfl)
        (measurableSet_singleton u) hIci_fin]
      simp [measureReal_def]
    rw [hreal, measureReal_Ioi_expMeasure hlam u,
      ite_eq_left_iff.mpr (fun h ↦ absurd hu_pos.le h)]
  rw [htail, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]

/-- **Exponential random scaling integrability** (Zhang–Cutkosky, 2024): if `0 < lam`,
`f` satisfies the line-segment FTC along the ray `s ↦ x + s • Δ` for `s ≥ 0`, and
`s ↦ ⟪g (x + s • Δ), Δ⟫_ℝ` is `expMeasure lam`-integrable, then `s ↦ f (x + s • Δ) - f x`
is also `expMeasure lam`-integrable. -/
theorem integrable_sub_expMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam : ℝ} (hlam : 0 < lam) {x Δ : E} {f : E → ℝ} {g : E → E}
    (hftc : ∀ s : ℝ, 0 ≤ s →
      f (x + s • Δ) - f x = ∫ t in (0 : ℝ)..1, ⟪g (x + t • (s • Δ)), s • Δ⟫_ℝ)
    (hint : Integrable (fun s ↦ ⟪g (x + s • Δ), Δ⟫_ℝ) (expMeasure lam)) :
    Integrable (fun s ↦ f (x + s • Δ) - f x) (expMeasure lam) := by
  let φ : ℝ → ℝ := fun u ↦ ⟪g (x + u • Δ), Δ⟫_ℝ
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hK : Integrable (expScalingKernel lam φ) (μ.prod μ) :=
    integrable_expScalingKernel hlam hint
  have hleft : Integrable (fun s ↦ ∫ u, expScalingKernel lam φ (s, u) ∂μ) μ :=
    hK.integral_prod_left
  have hw : IntegrableOn (fun s ↦ (lam * Real.exp (-(lam * s))) • (f (x + s • Δ) - f x))
      (Set.Ioi 0) volume := by
    refine hleft.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa [smul_eq_mul] using setIntegral_expScalingKernel_fst hftc s hs
  exact (integrable_expMeasure_iff_integrableOn_Ioi hlam _).2 hw

/-- **Exponential random scaling Taylor identity** (Zhang–Cutkosky, 2024, Lemma 3.2):
under `0 < lam`, the ray FTC identity for `s ≥ 0`, and `expMeasure lam`-integrability of
`s ↦ ⟪g (x + s • Δ), Δ⟫_ℝ`,
`∫ s, (f (x + s • Δ) - f x) ∂(expMeasure lam) =`
`lam⁻¹ * ∫ s, ⟪g (x + s • Δ), Δ⟫_ℝ ∂(expMeasure lam)`. -/
theorem integral_sub_expMeasure_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam : ℝ} (hlam : 0 < lam) {x Δ : E} {f : E → ℝ} {g : E → E}
    (hftc : ∀ s : ℝ, 0 ≤ s →
      f (x + s • Δ) - f x = ∫ t in (0 : ℝ)..1, ⟪g (x + t • (s • Δ)), s • Δ⟫_ℝ)
    (hint : Integrable (fun s ↦ ⟪g (x + s • Δ), Δ⟫_ℝ) (expMeasure lam)) :
    ∫ s, (f (x + s • Δ) - f x) ∂(expMeasure lam) =
      lam⁻¹ * ∫ s, ⟪g (x + s • Δ), Δ⟫_ℝ ∂(expMeasure lam) := by
  let φ : ℝ → ℝ := fun u ↦ ⟪g (x + u • Δ), Δ⟫_ℝ
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hK : Integrable (expScalingKernel lam φ) (μ.prod μ) :=
    integrable_expScalingKernel hlam hint
  have hlhs : ∫ s, (f (x + s • Δ) - f x) ∂(expMeasure lam) =
      ∫ s, (∫ u, expScalingKernel lam φ (s, u) ∂μ) ∂μ := by
    rw [integral_expMeasure_eq_integral_Ioi hlam]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa [smul_eq_mul] using (setIntegral_expScalingKernel_fst hftc s hs).symm
  have hrhs : ∫ u, (∫ s, expScalingKernel lam φ (s, u) ∂μ) ∂μ =
      lam⁻¹ * ∫ s, φ s ∂(expMeasure lam) := by
    have hcongr : (∫ u, (∫ s, expScalingKernel lam φ (s, u) ∂μ) ∂μ) =
        ∫ u, lam⁻¹ * ((lam * Real.exp (-(lam * u))) * φ u) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact setIntegral_expScalingKernel_snd hlam u hu
    rw [hcongr, integral_const_mul]
    congr 1
    rw [integral_expMeasure_eq_integral_Ioi hlam]
    simp [μ, smul_eq_mul]
  calc ∫ s, (f (x + s • Δ) - f x) ∂(expMeasure lam)
      = ∫ s, (∫ u, expScalingKernel lam φ (s, u) ∂μ) ∂μ := hlhs
    _ = ∫ p, expScalingKernel lam φ p ∂(μ.prod μ) := (integral_prod _ hK).symm
    _ = ∫ u, (∫ s, expScalingKernel lam φ (s, u) ∂μ) ∂μ := integral_prod_symm _ hK
    _ = lam⁻¹ * ∫ s, φ s ∂(expMeasure lam) := hrhs

/-- Convenience specialization of `integrable_sub_expMeasure` for `IsLineIntegralGradient`. -/
theorem IsLineIntegralGradient.integrable_sub_expMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (h : IsLineIntegralGradient f g)
    {lam : ℝ} (hlam : 0 < lam) {x Δ : E}
    (hint : Integrable (fun s ↦ ⟪g (x + s • Δ), Δ⟫_ℝ) (expMeasure lam)) :
    Integrable (fun s ↦ f (x + s • Δ) - f x) (expMeasure lam) :=
  NonsmoothOptimization.integrable_sub_expMeasure hlam (fun s _ ↦ h.ray_apply x Δ s) hint

/-- Convenience specialization of `integral_sub_expMeasure_eq` for `IsLineIntegralGradient`. -/
theorem IsLineIntegralGradient.integral_sub_expMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (h : IsLineIntegralGradient f g)
    {lam : ℝ} (hlam : 0 < lam) {x Δ : E}
    (hint : Integrable (fun s ↦ ⟪g (x + s • Δ), Δ⟫_ℝ) (expMeasure lam)) :
    ∫ s, (f (x + s • Δ) - f x) ∂(expMeasure lam) =
      lam⁻¹ * ∫ s, ⟪g (x + s • Δ), Δ⟫_ℝ ∂(expMeasure lam) :=
  NonsmoothOptimization.integral_sub_expMeasure_eq hlam (fun s _ ↦ h.ray_apply x Δ s) hint

end ExponentialRandomScaling

/-! ### 4. Uniform Line-Segment Identity (Cutkosky–Mehta–Orabona) -/

section UniformLineSegment

/-- **Uniform line-segment identity** (Cutkosky–Mehta–Orabona, 2023, Theorem 7): on a real
Hilbert space `E`, if `f (x + Δ) - f x = ∫ t in (0 : ℝ)..1, ⟪g (x + t • Δ), Δ⟫_ℝ` and
`t ↦ g (x + t • Δ)` is `IntervalIntegrable` on `0..1`, then
`f (x + Δ) - f x = ⟪∫ s, g (x + s • Δ) ∂(uniformMeasure 0 1), Δ⟫_ℝ`. -/
theorem integral_lineSegment_uniformMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E} {x Δ : E}
    (hftc : f (x + Δ) - f x = ∫ t in (0 : ℝ)..1, ⟪g (x + t • Δ), Δ⟫_ℝ)
    (hg : IntervalIntegrable (fun t : ℝ ↦ g (x + t • Δ)) volume 0 1) :
    f (x + Δ) - f x =
      ⟪∫ s, g (x + s • Δ) ∂(uniformMeasure 0 1), Δ⟫_ℝ := by
  let L : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E Δ
  have hcomm : (∫ t in (0 : ℝ)..1, ⟪g (x + t • Δ), Δ⟫_ℝ) =
      ⟪∫ t in (0 : ℝ)..1, g (x + t • Δ), Δ⟫_ℝ := by
    calc (∫ t in (0 : ℝ)..1, ⟪g (x + t • Δ), Δ⟫_ℝ)
        = ∫ t in (0 : ℝ)..1, L (g (x + t • Δ)) := by
            simp [L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      _ = L (∫ t in (0 : ℝ)..1, g (x + t • Δ)) := L.intervalIntegral_comp_comm hg
      _ = ⟪∫ t in (0 : ℝ)..1, g (x + t • Δ), Δ⟫_ℝ := by
            simp [L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hftc, hcomm, integral_uniformMeasure (zero_le_one : (0 : ℝ) ≤ 1)]
  simp

/-- Convenience specialization of `integral_lineSegment_uniformMeasure_eq` for
`IsLineIntegralGradient`. -/
theorem IsLineIntegralGradient.integral_lineSegment_uniformMeasure_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g : E → E} (h : IsLineIntegralGradient f g) {x Δ : E}
    (hg : IntervalIntegrable (fun t : ℝ ↦ g (x + t • Δ)) volume 0 1) :
    f (x + Δ) - f x =
      ⟪∫ s, g (x + s • Δ) ∂(uniformMeasure 0 1), Δ⟫_ℝ :=
  NonsmoothOptimization.integral_lineSegment_uniformMeasure_eq
    (by simpa using h.apply x (x + Δ)) hg

/-- Uniform line-segment identity from everywhere gradient differentiability and continuity. -/
theorem integral_lineSegment_uniformMeasure_eq_of_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hg : ∀ y : E, HasGradientAt f (g y) y) (hg_cont : Continuous g) (x Δ : E) :
    f (x + Δ) - f x =
      ⟪∫ s, g (x + s • Δ) ∂(uniformMeasure 0 1), Δ⟫_ℝ := by
  have hline : IsLineIntegralGradient f g :=
    isLineIntegralGradient_of_hasGradientAt_of_continuous hg hg_cont
  have hcont : Continuous (fun t : ℝ ↦ g (x + t • Δ)) :=
    hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact hline.integral_lineSegment_uniformMeasure_eq (hcont.intervalIntegrable 0 1)

end UniformLineSegment

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity quadratic witness**: for `f x = x ^ 2`, `g x = 2 * x`, `lam = 1`, `x = 1`, and
`Δ = 1`, every hypothesis of both the exponential and uniform random scaling identities holds
jointly, with exponential expectation equal to `4` and uniform line-segment expectation equal to
`3`. -/
theorem exists_randomScaling_quadratic_witness :
    ∃ (f g : ℝ → ℝ) (lam x Δ : ℝ),
      0 < lam ∧
      IsLineIntegralGradient f g ∧
      Integrable (fun s ↦ ⟪g (x + s • Δ), Δ⟫_ℝ) (expMeasure lam) ∧
      Integrable (fun s ↦ f (x + s • Δ) - f x) (expMeasure lam) ∧
      (∫ s, (f (x + s • Δ) - f x) ∂(expMeasure lam) = 4) ∧
      (lam⁻¹ * ∫ s, ⟪g (x + s • Δ), Δ⟫_ℝ ∂(expMeasure lam) = 4) ∧
      (f (x + Δ) - f x = ⟪∫ s, g (x + s • Δ) ∂(uniformMeasure 0 1), Δ⟫_ℝ) ∧
      (f (x + Δ) - f x = 3) := by
  refine ⟨fun y ↦ y ^ 2, fun y ↦ 2 * y, 1, 1, 1, one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isLineIntegralGradient_real_of_hasDerivAt_of_continuous (fun y ↦ ?_)
      (continuous_const.mul continuous_id)
    simpa using (hasDerivAt_pow 2 y)
  · have hlin : (fun s : ℝ ↦ ⟪2 * (1 + s • (1 : ℝ)), (1 : ℝ)⟫_ℝ) = fun s ↦ 2 + 2 * s := by
      ext s
      simp
      ring
    have hint0 : Integrable (fun _ : ℝ ↦ (2 : ℝ)) (expMeasure 1) :=
      (integrable_pow_expMeasure one_pos 0).const_mul 2 |>.congr (ae_of_all _ fun s ↦ by simp)
    have hint1 : Integrable (fun s : ℝ ↦ 2 * s) (expMeasure 1) :=
      (integrable_pow_expMeasure one_pos 1).const_mul 2 |>.congr (ae_of_all _ fun s ↦ by simp)
    rw [hlin]
    exact hint0.add hint1
  · have hquad : (fun s : ℝ ↦ (1 + s • (1 : ℝ)) ^ 2 - (1 : ℝ) ^ 2) =
        fun s ↦ 2 * s + s ^ 2 := by
      ext s
      simp
      ring
    have hint1 : Integrable (fun s : ℝ ↦ 2 * s) (expMeasure 1) :=
      (integrable_pow_expMeasure one_pos 1).const_mul 2 |>.congr (ae_of_all _ fun s ↦ by simp)
    rw [hquad]
    exact hint1.add (integrable_pow_expMeasure one_pos 2)
  · have hquad : (fun s : ℝ ↦ (1 + s • (1 : ℝ)) ^ 2 - (1 : ℝ) ^ 2) =
        fun s ↦ 2 * s + s ^ 2 := by
      ext s
      simp
      ring
    have hint1 : Integrable (fun s : ℝ ↦ 2 * s) (expMeasure 1) :=
      (integrable_pow_expMeasure one_pos 1).const_mul 2 |>.congr (ae_of_all _ fun s ↦ by simp)
    have hint2 : Integrable (fun s : ℝ ↦ s ^ 2) (expMeasure 1) :=
      integrable_pow_expMeasure one_pos 2
    rw [hquad, integral_add hint1 hint2, integral_const_mul, integral_id_expMeasure one_pos,
      integral_sq_expMeasure one_pos]
    norm_num
  · have hlin : (fun s : ℝ ↦ ⟪2 * (1 + s • (1 : ℝ)), (1 : ℝ)⟫_ℝ) = fun s ↦ 2 + 2 * s := by
      ext s
      simp
      ring
    have hint0 : Integrable (fun _ : ℝ ↦ (2 : ℝ)) (expMeasure 1) :=
      (integrable_pow_expMeasure one_pos 0).const_mul 2 |>.congr (ae_of_all _ fun s ↦ by simp)
    have hint1 : Integrable (fun s : ℝ ↦ 2 * s) (expMeasure 1) :=
      (integrable_pow_expMeasure one_pos 1).const_mul 2 |>.congr (ae_of_all _ fun s ↦ by simp)
    have hint0_val : ∫ _ : ℝ, (2 : ℝ) ∂expMeasure 1 = 2 := by
      have h2 := integral_const_mul (2 : ℝ) (fun _ : ℝ ↦ (1 : ℝ)) (μ := expMeasure 1)
      have h1 : ∫ _ : ℝ, (1 : ℝ) ∂expMeasure 1 = 1 := by
        simpa using integral_pow_expMeasure one_pos 0
      simpa [h1] using h2
    rw [hlin, integral_add hint0 hint1, hint0_val, integral_const_mul,
      integral_id_expMeasure one_pos]
    norm_num
  · have hline : IsLineIntegralGradient (fun y : ℝ ↦ y ^ 2) (fun y : ℝ ↦ 2 * y) := by
      refine isLineIntegralGradient_real_of_hasDerivAt_of_continuous (fun y ↦ ?_)
        (continuous_const.mul continuous_id)
      simpa using (hasDerivAt_pow 2 y)
    exact hline.integral_lineSegment_uniformMeasure_eq
      ((continuous_const.mul (continuous_const.add
        (continuous_id.smul continuous_const))).intervalIntegrable 0 1)
  · norm_num

/-- **Sharpness counterexample**: for `f x = Real.exp (2 * x)`, `g x = 2 * Real.exp (2 * x)`,
`lam = 1`, `x = 0`, and `Δ = 1`, `IsLineIntegralGradient f g` holds and `u ↦ ⟪g (x + u • Δ), Δ⟫_ℝ`
is `IntervalIntegrable` on `0..s` for every `s ≥ 0`, yet both `s ↦ ⟪g (x + s • Δ), Δ⟫_ℝ` and
`s ↦ f (x + s • Δ) - f x` fail to be `expMeasure 1`-integrable. -/
theorem exists_randomScaling_exp_counterexample :
    ∃ (f g : ℝ → ℝ) (lam x Δ : ℝ),
      0 < lam ∧
      IsLineIntegralGradient f g ∧
      (∀ s : ℝ, 0 ≤ s →
        IntervalIntegrable (fun u ↦ ⟪g (x + u • Δ), Δ⟫_ℝ) volume 0 s) ∧
      ¬ Integrable (fun s ↦ ⟪g (x + s • Δ), Δ⟫_ℝ) (expMeasure lam) ∧
      ¬ Integrable (fun s ↦ f (x + s • Δ) - f x) (expMeasure lam) := by
  refine ⟨fun y ↦ Real.exp (2 * y), fun y ↦ 2 * Real.exp (2 * y), 1, 0, 1, one_pos,
    ?_, ?_, ?_, ?_⟩
  · refine isLineIntegralGradient_real_of_hasDerivAt_of_continuous (fun y ↦ ?_)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hmul : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by
      simpa using (hasDerivAt_id y).const_mul 2
    have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (2 * z)) (Real.exp (2 * y) * 2) y :=
      (Real.hasDerivAt_exp (2 * y)).comp y hmul
    simpa [mul_comm (Real.exp (2 * y)) 2] using hexp
  · intro s _
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add
        (continuous_id.smul continuous_const))))).inner continuous_const).intervalIntegrable 0 s
  · intro hint
    have h2 : Integrable (fun s : ℝ ↦ Real.exp (2 * s)) (expMeasure 1) := by
      have h' := hint.const_mul (2 : ℝ)⁻¹
      refine h'.congr (ae_of_all _ fun s ↦ ?_)
      simp
    have hlt : (2 : ℝ) < 1 := (integrable_exp_mul_expMeasure_iff one_pos).1 h2
    linarith
  · intro hint
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (expMeasure 1) :=
      (integrable_pow_expMeasure one_pos 0).congr (ae_of_all _ fun s ↦ by simp)
    have h2 : Integrable (fun s : ℝ ↦ Real.exp (2 * s)) (expMeasure 1) := by
      have h' := hint.add h1
      refine h'.congr (ae_of_all _ fun s ↦ ?_)
      simp
    have hlt : (2 : ℝ) < 1 := (integrable_exp_mul_expMeasure_iff one_pos).1 h2
    linarith

end Witnesses

end NonsmoothOptimization

end
