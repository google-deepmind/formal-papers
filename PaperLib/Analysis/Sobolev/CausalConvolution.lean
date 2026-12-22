/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Causal Exponential Convolution and Damped First-Order ODEs on `ℝ`

Theory of the causal exponential convolution operator
`(Kf)(s) = ∫ u in (-∞, s], exp (u - s) * f u` solving the damped first-order ODE
`ρ' + ρ = f` on `ℝ`:

1. **Definition and kernel bounds**: `realLineDampedIntegral`, half-line representation
   `realLineDampedIntegral_eq_integral_Ici`, uniform sup-norm contraction
   `abs_realLineDampedIntegral_le`, and `L¹` bound `abs_realLineDampedIntegral_le_integral_abs`.
2. **Differentiation and higher regularity**: `hasDerivAt_realLineDampedIntegral` and
   `contDiff_realLineDampedIntegral` for continuous bounded `f`, together with the integrable
   counterparts `hasDerivAt_realLineDampedIntegral_of_integrable` and
   `contDiff_realLineDampedIntegral_of_integrable` for continuous `f ∈ L¹(ℝ)`.
3. **Integration by parts and monotonicity**:
   `realLineDampedIntegral_eq_sub_realLineDampedIntegral_deriv`,
   `deriv_realLineDampedIntegral_eq_realLineDampedIntegral_deriv`, and bounded monotone/antitone
   `C¹` corollaries.
4. **Global uniqueness and witnesses**: homogeneous form `ρ s = ρ₀ exp (-s)`, vanishing under
   decay or boundedness on `(-∞, 0]`, uniqueness of bounded global solutions to `ρ' + ρ = f`,
   and sharpness witnesses (`s ↦ exp (-s)` and Gaussian forcing).

## Main declarations

* `MeasureTheory.realLineDampedIntegral`, `MeasureTheory.realLineDampedIntegral_eq_integral_Ici`,
  `MeasureTheory.realLineDampedIntegral_const`
* `MeasureTheory.integrableOn_realLineDampedIntegral`,
  `MeasureTheory.abs_realLineDampedIntegral_le`,
  `MeasureTheory.integrableOn_realLineDampedIntegral_of_integrable`,
  `MeasureTheory.abs_realLineDampedIntegral_le_integral_abs`
* `MeasureTheory.realLineDampedIntegral_mono`, `MeasureTheory.monotone_realLineDampedIntegral`,
  `MeasureTheory.antitone_realLineDampedIntegral`
* `MeasureTheory.hasDerivAt_realLineDampedIntegral`, `MeasureTheory.deriv_realLineDampedIntegral`,
  `MeasureTheory.contDiff_realLineDampedIntegral`,
  `MeasureTheory.hasDerivAt_realLineDampedIntegral_of_integrable`,
  `MeasureTheory.deriv_realLineDampedIntegral_of_integrable`,
  `MeasureTheory.contDiff_realLineDampedIntegral_of_integrable`
* `MeasureTheory.realLineDampedIntegral_eq_sub_realLineDampedIntegral_deriv`,
  `MeasureTheory.deriv_realLineDampedIntegral_eq_realLineDampedIntegral_deriv`,
  `MeasureTheory.deriv_realLineDampedIntegral_nonneg_of_monotone`,
  `MeasureTheory.deriv_realLineDampedIntegral_nonpos_of_antitone`
* `MeasureTheory.exists_const_mul_exp_neg_of_hasDerivAt_add_eq_zero`,
  `MeasureTheory.eq_zero_of_hasDerivAt_add_eq_zero_of_tendsto_atBot`,
  `MeasureTheory.eq_zero_of_hasDerivAt_add_eq_zero_of_bdd_Iic`,
  `MeasureTheory.eq_realLineDampedIntegral_of_hasDerivAt_add_eq`,
  `MeasureTheory.eq_realLineDampedIntegral_of_hasDerivAt_add_eq_of_integrable`,
  `MeasureTheory.realLineDampedIntegral_gaussian_forcing`,
  `MeasureTheory.hasDerivAt_exp_neg_add_eq_zero`, `MeasureTheory.not_bdd_Iic_exp_neg`,
  `MeasureTheory.not_tendsto_exp_mul_exp_neg_atBot`

## References

* Urs Frauenfelder, *V-shaped action functional with delay*, arXiv:2206.06735 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace MeasureTheory

/-- Causal exponential convolution operator `(f, s) ↦ ∫ u in (-∞, s], exp (u - s) * f u`,
giving the unique bounded causal solution of `ρ' + ρ = f`. -/
def realLineDampedIntegral (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in Set.Iic s, Real.exp (u - s) * f u

/-- Definitional formula for `realLineDampedIntegral`. -/
theorem realLineDampedIntegral_def (f : ℝ → ℝ) (s : ℝ) :
    realLineDampedIntegral f s = ∫ u in Set.Iic s, Real.exp (u - s) * f u := (rfl)

@[simp, grind =] theorem realLineDampedIntegral_zero (s : ℝ) :
    realLineDampedIntegral 0 s = 0 := by
  simp [realLineDampedIntegral_def]

theorem realLineDampedIntegral_const_mul (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    realLineDampedIntegral (fun u ↦ c * f u) s = c * realLineDampedIntegral f s := by
  simp only [realLineDampedIntegral_def, ← MeasureTheory.integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by ring)

private lemma image_subLeft_Ici (s : ℝ) :
    (fun t : ℝ ↦ s - t) '' Set.Ici (0 : ℝ) = Set.Iic s := by
  ext u; simp only [mem_image, mem_Ici, mem_Iic]
  exact ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ sub_le_self s ht,
    fun hu ↦ ⟨s - u, sub_nonneg.mpr hu, sub_sub_cancel s u⟩⟩

/-- Half-line change of variables `u = s - t` expressing `realLineDampedIntegral f s` as
`∫ t in [0, ∞), exp (-t) * f (s - t)`. -/
theorem realLineDampedIntegral_eq_integral_Ici (f : ℝ → ℝ) (s : ℝ) :
    realLineDampedIntegral f s = ∫ t in Set.Ici (0 : ℝ), Real.exp (-t) * f (s - t) := by
  rw [realLineDampedIntegral_def]
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) s
  have hemb := (MeasurableEquiv.subLeft s).measurableEmbedding
  rw [← image_subLeft_Ici s, hmp.setIntegral_image_emb hemb _ (Set.Ici 0)]
  congr 1; ext t; ring_nf

private lemma integrableOn_exp_sub_Iic (s : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (u - s)) (Set.Iic s) (volume : Measure ℝ) := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) s
  have hemb := (MeasurableEquiv.subLeft s).measurableEmbedding
  rw [← image_subLeft_Ici s, hmp.integrableOn_image hemb]
  have hi := (integrableOn_exp_neg_Ioi (0 : ℝ)).congr_set_ae
    (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := (0 : ℝ))).symm
  exact hi.congr_fun (fun t _ ↦ by simp) measurableSet_Ici

private lemma integral_exp_sub_Iic (s : ℝ) :
    ∫ u in Set.Iic s, Real.exp (u - s) = 1 := by
  have h := realLineDampedIntegral_eq_integral_Ici (fun _ ↦ (1 : ℝ)) s
  simp only [realLineDampedIntegral_def, mul_one] at h
  rw [h, integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero]

/-- Concrete constant witness: `realLineDampedIntegral (fun _ ↦ c) s = c`. -/
theorem realLineDampedIntegral_const (c s : ℝ) :
    realLineDampedIntegral (fun _ ↦ c) s = c := by
  rw [realLineDampedIntegral_def, MeasureTheory.integral_mul_const,
    integral_exp_sub_Iic s, one_mul]

/-- Kernel integrability for continuous bounded `f` on `Set.Iic s`. -/
theorem integrableOn_realLineDampedIntegral {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (s : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (u - s) * f u) (Set.Iic s) (volume : Measure ℝ) := by
  refine ((integrableOn_exp_sub_Iic s).const_mul M).mono'
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul hf).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hbd u) (Real.exp_pos _).le

/-- Kernel integrability on `Set.Iic s` for any `f ∈ L¹(ℝ)`. -/
theorem integrableOn_realLineDampedIntegral_of_integrable {f : ℝ → ℝ}
    (hf : Integrable f (volume : Measure ℝ)) (s : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (u - s) * f u) (Set.Iic s) (volume : Measure ℝ) := by
  refine hf.abs.integrableOn.mono'
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u (hu : u ≤ s)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu))

/-- Uniform sup-norm contraction bound: if `f` is continuous and `∀ u, |f u| ≤ M`, then
`|realLineDampedIntegral f s| ≤ M`. -/
theorem abs_realLineDampedIntegral_le {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (s : ℝ) :
    |realLineDampedIntegral f s| ≤ M := by
  rw [realLineDampedIntegral_def, ← Real.norm_eq_abs]
  calc ‖∫ u in Set.Iic s, Real.exp (u - s) * f u‖
      ≤ ∫ u in Set.Iic s, ‖Real.exp (u - s) * f u‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Iic s, M * Real.exp (u - s) := by
        refine setIntegral_mono_on (integrableOn_realLineDampedIntegral hf hbd s).norm
          ((integrableOn_exp_sub_Iic s).const_mul M) measurableSet_Iic fun u _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hbd u) (Real.exp_pos _).le
    _ = M * ∫ u in Set.Iic s, Real.exp (u - s) := MeasureTheory.integral_const_mul _ _
    _ = M := by rw [integral_exp_sub_Iic s, mul_one]

/-- Uniform `L¹` sup-norm bound: if `f ∈ L¹(ℝ)`, then `|realLineDampedIntegral f s| ≤ ∫ |f|`. -/
theorem abs_realLineDampedIntegral_le_integral_abs {f : ℝ → ℝ}
    (hf : Integrable f (volume : Measure ℝ)) (s : ℝ) :
    |realLineDampedIntegral f s| ≤ ∫ u, |f u| := by
  rw [realLineDampedIntegral_def, ← Real.norm_eq_abs]
  calc ‖∫ u in Set.Iic s, Real.exp (u - s) * f u‖
      ≤ ∫ u in Set.Iic s, ‖Real.exp (u - s) * f u‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Iic s, |f u| := by
        refine setIntegral_mono_on (integrableOn_realLineDampedIntegral_of_integrable hf s).norm
          hf.abs.integrableOn measurableSet_Iic fun u hu ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (Set.mem_Iic.mp hu)))
    _ ≤ ∫ u, |f u| :=
        setIntegral_le_integral hf.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)

/-- Pointwise monotonicity of `realLineDampedIntegral` for continuous bounded functions. -/
theorem realLineDampedIntegral_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Mf Mg : ℝ} (hbf : ∀ u, |f u| ≤ Mf) (hbg : ∀ u, |g u| ≤ Mg)
    (hfg : ∀ u, f u ≤ g u) (s : ℝ) :
    realLineDampedIntegral f s ≤ realLineDampedIntegral g s := by
  rw [realLineDampedIntegral_def, realLineDampedIntegral_def]
  refine setIntegral_mono_on (integrableOn_realLineDampedIntegral hf hbf s)
    (integrableOn_realLineDampedIntegral hg hbg s) measurableSet_Iic fun u _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hfg u) (Real.exp_pos _).le

/-- Monotonicity preservation under `realLineDampedIntegral` for bounded monotone continuous
functions. -/
theorem monotone_realLineDampedIntegral {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (hmono : Monotone f) :
    Monotone (realLineDampedIntegral f) := by
  intro s₁ s₂ hs
  rw [realLineDampedIntegral_eq_integral_Ici, realLineDampedIntegral_eq_integral_Ici]
  have hint (s : ℝ) :
      IntegrableOn (fun t ↦ Real.exp (-t) * f (s - t)) (Set.Ici 0) (volume : Measure ℝ) := by
    have hhi := (integrableOn_exp_neg_Ioi (0 : ℝ)).congr_set_ae
      (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := (0 : ℝ))).symm
    refine (hhi.const_mul M).mono'
      (((Real.continuous_exp.comp continuous_neg).mul
        (hf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd _) (Real.exp_pos _).le
  refine setIntegral_mono_on (hint s₁) (hint s₂) measurableSet_Ici fun t _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hmono (sub_le_sub_right hs t)) (Real.exp_pos _).le

/-- Antitonicity preservation under `realLineDampedIntegral` for bounded antitone continuous
functions. -/
theorem antitone_realLineDampedIntegral {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (hant : Antitone f) :
    Antitone (realLineDampedIntegral f) := by
  intro s₁ s₂ hs
  have hm := monotone_realLineDampedIntegral hf.neg
    (M := M) (fun u ↦ by simpa only [Pi.neg_apply, abs_neg] using hbd u) hant.neg hs
  have hneg : (-f : ℝ → ℝ) = fun u ↦ (-1 : ℝ) * f u := by ext u; simp
  have heq (s : ℝ) : realLineDampedIntegral (-f) s = -realLineDampedIntegral f s := by
    rw [hneg, realLineDampedIntegral_const_mul, neg_one_mul]
  rw [heq, heq] at hm; linarith

private lemma hasDerivAt_realLineDampedIntegral_aux {f : ℝ → ℝ} (hf : Continuous f)
    (hint : ∀ s, IntegrableOn (fun u ↦ Real.exp (u - s) * f u) (Set.Iic s) (volume : Measure ℝ))
    (s₀ : ℝ) :
    HasDerivAt (realLineDampedIntegral f) (f s₀ - realLineDampedIntegral f s₀) s₀ := by
  let G : ℝ → ℝ := fun s ↦ ∫ u in Set.Iic s, Real.exp u * f u
  have hG_int (s : ℝ) :
      IntegrableOn (fun u ↦ Real.exp u * f u) (Set.Iic s) (volume : Measure ℝ) :=
    IntegrableOn.congr_fun ((hint s).const_mul (Real.exp s))
      (fun u _ ↦ by rw [← mul_assoc, ← Real.exp_add, add_sub_cancel]) measurableSet_Iic
  have hprod (s : ℝ) : realLineDampedIntegral f s = Real.exp (-s) * G s := by
    rw [realLineDampedIntegral_def, ← MeasureTheory.integral_const_mul]
    congr 1; ext u; rw [← mul_assoc, Real.exp_sub, div_eq_mul_inv, mul_comm (Real.exp u),
      ← Real.exp_neg]
  have hG_eq (s : ℝ) : G s = G s₀ + ∫ u in s₀..s, Real.exp u * f u := by
    rcases le_total s₀ s with hs | hs
    · have hunion : Set.Iic s = Set.Iic s₀ ∪ Set.Ioc s₀ s := (Iic_union_Ioc_eq_Iic hs).symm
      dsimp only [G]
      rw [hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (hG_int s₀)
        ((Real.continuous_exp.mul hf).integrableOn_Ioc), intervalIntegral.integral_of_le hs]
    · have hunion : Set.Iic s₀ = Set.Iic s ∪ Set.Ioc s s₀ := (Iic_union_Ioc_eq_Iic hs).symm
      have hG₀ : G s₀ = G s + ∫ u in Set.Ioc s s₀, Real.exp u * f u := by
        dsimp only [G]
        rw [hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (hG_int s)
          ((Real.continuous_exp.mul hf).integrableOn_Ioc)]
      rw [intervalIntegral.integral_of_ge hs, hG₀]; ring
  have hG_deriv : HasDerivAt G (Real.exp s₀ * f s₀) s₀ := by
    have h0 := intervalIntegral.integral_hasDerivAt_right
      ((Real.continuous_exp.mul hf).intervalIntegrable s₀ s₀)
      ((Real.continuous_exp.mul hf).stronglyMeasurableAtFilter _ _)
      ((Real.continuous_exp.mul hf).continuousAt)
    have hconst := (hasDerivAt_const s₀ (G s₀)).add h0
    simp only [zero_add] at hconst
    exact hconst.congr_of_eventuallyEq (Eventually.of_forall hG_eq)
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-s₀)) s₀ := by
    simpa only [mul_neg, mul_one] using (hasDerivAt_neg s₀).exp
  have hmul := (hexp_deriv.mul hG_deriv).congr_of_eventuallyEq (Eventually.of_forall hprod)
  convert hmul using 1
  rw [hprod s₀]
  have hcancel : Real.exp (-s₀) * Real.exp s₀ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc f s₀ - Real.exp (-s₀) * G s₀
      = -Real.exp (-s₀) * G s₀ + (Real.exp (-s₀) * Real.exp s₀) * f s₀ := by rw [hcancel]; ring
    _ = -Real.exp (-s₀) * G s₀ + Real.exp (-s₀) * (Real.exp s₀ * f s₀) := by ring

/-- Fundamental differentiation formula for the causal exponential convolution: if `f` is
continuous and bounded, then `ρ = realLineDampedIntegral f` satisfies `ρ'(s) = f(s) - ρ(s)`
at every `s ∈ ℝ`. -/
theorem hasDerivAt_realLineDampedIntegral {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (s₀ : ℝ) :
    HasDerivAt (realLineDampedIntegral f) (f s₀ - realLineDampedIntegral f s₀) s₀ :=
  hasDerivAt_realLineDampedIntegral_aux hf (integrableOn_realLineDampedIntegral hf hbd) s₀

/-- Fundamental differentiation formula for the causal exponential convolution of a continuous
integrable function `f ∈ L¹(ℝ)`. -/
theorem hasDerivAt_realLineDampedIntegral_of_integrable {f : ℝ → ℝ} (hf : Continuous f)
    (hfint : Integrable f (volume : Measure ℝ)) (s₀ : ℝ) :
    HasDerivAt (realLineDampedIntegral f) (f s₀ - realLineDampedIntegral f s₀) s₀ :=
  hasDerivAt_realLineDampedIntegral_aux hf
    (integrableOn_realLineDampedIntegral_of_integrable hfint) s₀

/-- Pointwise derivative formula for `realLineDampedIntegral f` when `f` is continuous and
bounded. -/
theorem deriv_realLineDampedIntegral {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (s : ℝ) :
    deriv (realLineDampedIntegral f) s = f s - realLineDampedIntegral f s :=
  (hasDerivAt_realLineDampedIntegral hf hbd s).deriv

/-- Pointwise derivative formula for `realLineDampedIntegral f` when `f` is continuous and
integrable. -/
theorem deriv_realLineDampedIntegral_of_integrable {f : ℝ → ℝ} (hf : Continuous f)
    (hfint : Integrable f (volume : Measure ℝ)) (s : ℝ) :
    deriv (realLineDampedIntegral f) s = f s - realLineDampedIntegral f s :=
  (hasDerivAt_realLineDampedIntegral_of_integrable hf hfint s).deriv

private lemma contDiff_nat_realLineDampedIntegral_aux {f : ℝ → ℝ}
    (hint : ∀ s, IntegrableOn (fun u ↦ Real.exp (u - s) * f u) (Set.Iic s) (volume : Measure ℝ)) :
    ∀ k : ℕ, ContDiff ℝ k f → ContDiff ℝ (k + 1 : ℕ) (realLineDampedIntegral f)
  | 0, hf => by
      have hd : Differentiable ℝ (realLineDampedIntegral f) := fun s ↦
        (hasDerivAt_realLineDampedIntegral_aux hf.continuous hint s).differentiableAt
      have hderiv : deriv (realLineDampedIntegral f) = fun s ↦ f s - realLineDampedIntegral f s :=
        funext fun s ↦ (hasDerivAt_realLineDampedIntegral_aux hf.continuous hint s).deriv
      rw [Nat.zero_add, Nat.cast_one, contDiff_one_iff_deriv]
      exact ⟨hd, by rw [hderiv]; exact hf.continuous.sub hd.continuous⟩
  | k + 1, hf => by
      have hle : (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ k
      have ih := contDiff_nat_realLineDampedIntegral_aux hint k (hf.of_le hle)
      have hd : Differentiable ℝ (realLineDampedIntegral f) := fun s ↦
        (hasDerivAt_realLineDampedIntegral_aux hf.continuous hint s).differentiableAt
      have hderiv : deriv (realLineDampedIntegral f) = fun s ↦ f s - realLineDampedIntegral f s :=
        funext fun s ↦ (hasDerivAt_realLineDampedIntegral_aux hf.continuous hint s).deriv
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hd, by simp, ?_⟩
      rw [hderiv]; exact hf.sub (ih.of_le (by exact_mod_cast le_rfl))

/-- Higher regularity preservation: if `f` is `C^n` (`n : ℕ∞`) and bounded, then
`realLineDampedIntegral f` is `C^n` (in fact `C^(n+1)` for finite `n`). -/
theorem contDiff_realLineDampedIntegral {n : ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    {M : ℝ} (hbd : ∀ u, |f u| ≤ M) :
    ContDiff ℝ n (realLineDampedIntegral f) := by
  induction n using ENat.recTopCoe with
  | top =>
      rw [contDiff_infty]
      intro m
      exact (contDiff_nat_realLineDampedIntegral_aux
        (integrableOn_realLineDampedIntegral hf.continuous hbd) m
        (hf.of_le (mod_cast le_top))).of_le (by exact_mod_cast Nat.le_succ m)
  | coe k =>
      exact (contDiff_nat_realLineDampedIntegral_aux
        (integrableOn_realLineDampedIntegral hf.continuous hbd) k hf).of_le
        (by exact_mod_cast Nat.le_succ k)

/-- Higher regularity preservation for continuous integrable functions: if `f ∈ C^n(ℝ) ∩ L¹(ℝ)`
(`n : ℕ∞`), then `realLineDampedIntegral f` is `C^n`. -/
theorem contDiff_realLineDampedIntegral_of_integrable {n : ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hfint : Integrable f (volume : Measure ℝ)) :
    ContDiff ℝ n (realLineDampedIntegral f) := by
  induction n using ENat.recTopCoe with
  | top =>
      rw [contDiff_infty]
      intro m
      exact (contDiff_nat_realLineDampedIntegral_aux
        (integrableOn_realLineDampedIntegral_of_integrable hfint) m
        (hf.of_le (mod_cast le_top))).of_le (by exact_mod_cast Nat.le_succ m)
  | coe k =>
      exact (contDiff_nat_realLineDampedIntegral_aux
        (integrableOn_realLineDampedIntegral_of_integrable hfint) k hf).of_le
        (by exact_mod_cast Nat.le_succ k)

/-- Integration by parts for `realLineDampedIntegral`: when `f` is bounded `C¹` with
`Integrable (deriv f) volume`,
`realLineDampedIntegral f s = f s - realLineDampedIntegral (deriv f) s`. -/
theorem realLineDampedIntegral_eq_sub_realLineDampedIntegral_deriv {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hbd : ∀ u, |f u| ≤ M)
    (hf' : Integrable (deriv f) (volume : Measure ℝ)) (s : ℝ) :
    realLineDampedIntegral f s = f s - realLineDampedIntegral (deriv f) s := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (u - s) * f u
  have hg_deriv (u : ℝ) :
      HasDerivAt g (Real.exp (u - s) * f u + Real.exp (u - s) * deriv f u) u := by
    have h1 : HasDerivAt (fun t ↦ Real.exp (t - s)) (Real.exp (u - s)) u := by
      simpa only [sub_zero, mul_one] using ((hasDerivAt_id' u).sub_const s).exp
    have h2 : HasDerivAt f (deriv f u) u := (hf.differentiable one_ne_zero u).hasDerivAt
    convert h1.mul h2 using 1
  have hint_df : IntegrableOn (fun u ↦ Real.exp (u - s) * deriv f u) (Set.Iic s)
      (volume : Measure ℝ) :=
    integrableOn_realLineDampedIntegral_of_integrable hf' s
  have hint_sum : IntegrableOn (fun u ↦ Real.exp (u - s) * f u + Real.exp (u - s) * deriv f u)
      (Set.Iic s) (volume : Measure ℝ) :=
    (integrableOn_realLineDampedIntegral hf.continuous hbd s).add hint_df
  have hbot : Tendsto g atBot (𝓝 0) := by
    refine squeeze_zero_norm (a := fun u ↦ Real.exp (u - s) * M) (fun u ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hbd u) (Real.exp_pos _).le
    · have ht : Tendsto (fun u : ℝ ↦ Real.exp (u - s)) atBot (𝓝 0) := by
        have ht0 : Tendsto (fun u : ℝ ↦ u - s) atBot atBot := by
          simpa only [id_eq, sub_eq_add_neg] using
            tendsto_id.atBot_add (tendsto_const_nhds (x := -s))
        exact Real.tendsto_exp_atBot.comp ht0
      simpa only [zero_mul] using ht.mul_const M
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (fun u _ ↦ hg_deriv u) hint_sum hbot
  rw [integral_add (integrableOn_realLineDampedIntegral hf.continuous hbd s) hint_df] at hftc
  have hgs : g s = f s := by simp [g]
  rw [hgs, sub_zero] at hftc
  linarith [show realLineDampedIntegral f s + realLineDampedIntegral (deriv f) s = f s from hftc]

/-- Derivative commutation under integration by parts: when `f` is bounded `C¹` with
`Integrable (deriv f) volume`,
`deriv (realLineDampedIntegral f) s = realLineDampedIntegral (deriv f) s`. -/
theorem deriv_realLineDampedIntegral_eq_realLineDampedIntegral_deriv {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hbd : ∀ u, |f u| ≤ M)
    (hf' : Integrable (deriv f) (volume : Measure ℝ)) (s : ℝ) :
    deriv (realLineDampedIntegral f) s = realLineDampedIntegral (deriv f) s := by
  rw [deriv_realLineDampedIntegral hf.continuous hbd s,
    realLineDampedIntegral_eq_sub_realLineDampedIntegral_deriv hf hbd hf' s]
  ring

private lemma integrable_deriv_of_contDiff_one_bounded_monotone {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (hmono : Monotone f) :
    Integrable (deriv f) (volume : Measure ℝ) := by
  refine integrable_of_intervalIntegral_norm_bounded (ι := ℕ) (l := atTop)
    (a := fun n ↦ -(n : ℝ)) (b := fun n ↦ (n : ℝ)) (2 * M)
    (fun _ ↦ hf.continuous_deriv_one.integrableOn_Ioc)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
  have heq : ∫ x in (-(n : ℝ))..(n : ℝ), ‖deriv f x‖ =
      ∫ x in (-(n : ℝ))..(n : ℝ), deriv f x :=
    intervalIntegral.integral_congr fun x _ ↦ Real.norm_of_nonneg hmono.deriv_nonneg
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
    (hf.continuous_deriv_one.intervalIntegrable _ _)]
  linarith [(abs_le.mp (hbd (n : ℝ))).2, (abs_le.mp (hbd (-(n : ℝ)))).1]

/-- Integration-by-parts corollary for bounded monotone `C¹` functions. -/
theorem realLineDampedIntegral_eq_sub_realLineDampedIntegral_deriv_of_monotone {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (hmono : Monotone f) (s : ℝ) :
    realLineDampedIntegral f s = f s - realLineDampedIntegral (deriv f) s :=
  realLineDampedIntegral_eq_sub_realLineDampedIntegral_deriv hf hbd
    (integrable_deriv_of_contDiff_one_bounded_monotone hf hbd hmono) s

/-- Derivative identity for bounded monotone `C¹` functions:
`deriv (realLineDampedIntegral f) s = realLineDampedIntegral (deriv f) s ≥ 0`. -/
theorem deriv_realLineDampedIntegral_eq_of_monotone {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (hmono : Monotone f) (s : ℝ) :
    deriv (realLineDampedIntegral f) s = realLineDampedIntegral (deriv f) s :=
  deriv_realLineDampedIntegral_eq_realLineDampedIntegral_deriv hf hbd
    (integrable_deriv_of_contDiff_one_bounded_monotone hf hbd hmono) s

private lemma integrable_deriv_of_contDiff_one_bounded_antitone {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (hant : Antitone f) :
    Integrable (deriv f) (volume : Measure ℝ) := by
  have hint := integrable_deriv_of_contDiff_one_bounded_monotone hf.neg
    (fun u ↦ by simpa only [Pi.neg_apply, abs_neg] using hbd u) hant.neg
  have heq : deriv f = -deriv (-f) := by ext x; simp
  rw [heq]; exact hint.neg

/-- Integration-by-parts corollary for bounded antitone `C¹` functions. -/
theorem realLineDampedIntegral_eq_sub_realLineDampedIntegral_deriv_of_antitone {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (hant : Antitone f) (s : ℝ) :
    realLineDampedIntegral f s = f s - realLineDampedIntegral (deriv f) s :=
  realLineDampedIntegral_eq_sub_realLineDampedIntegral_deriv hf hbd
    (integrable_deriv_of_contDiff_one_bounded_antitone hf hbd hant) s

/-- Derivative identity for bounded antitone `C¹` functions:
`deriv (realLineDampedIntegral f) s = realLineDampedIntegral (deriv f) s ≤ 0`. -/
theorem deriv_realLineDampedIntegral_eq_of_antitone {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (hant : Antitone f) (s : ℝ) :
    deriv (realLineDampedIntegral f) s = realLineDampedIntegral (deriv f) s :=
  deriv_realLineDampedIntegral_eq_realLineDampedIntegral_deriv hf hbd
    (integrable_deriv_of_contDiff_one_bounded_antitone hf hbd hant) s

/-- Sign preservation for derivatives of bounded monotone `C¹` functions under
`realLineDampedIntegral`. -/
theorem deriv_realLineDampedIntegral_nonneg_of_monotone {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (hmono : Monotone f) (s : ℝ) :
    0 ≤ deriv (realLineDampedIntegral f) s :=
  (monotone_realLineDampedIntegral hf.continuous hbd hmono).deriv_nonneg

/-- Sign preservation for derivatives of bounded antitone `C¹` functions under
`realLineDampedIntegral`. -/
theorem deriv_realLineDampedIntegral_nonpos_of_antitone {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hbd : ∀ u, |f u| ≤ M) (hant : Antitone f) (s : ℝ) :
    deriv (realLineDampedIntegral f) s ≤ 0 :=
  (antitone_realLineDampedIntegral hf.continuous hbd hant).deriv_nonpos

/-- Every global differentiable solution of `ρ' + ρ = 0` on `ℝ` has the form
`ρ s = ρ₀ * exp (-s)`. -/
theorem exists_const_mul_exp_neg_of_hasDerivAt_add_eq_zero {ρ ρ' : ℝ → ℝ}
    (hderiv : ∀ s, HasDerivAt ρ (ρ' s) s) (heq : ∀ s, ρ' s + ρ s = 0) :
    ∃ ρ₀ : ℝ, ∀ s, ρ s = ρ₀ * Real.exp (-s) := by
  refine ⟨ρ 0, fun s ↦ ?_⟩
  have hprod : ∀ x, HasDerivAt (fun t ↦ Real.exp t * ρ t) 0 x := fun x ↦ by
    have h := (Real.hasDerivAt_exp x).mul (hderiv x)
    convert h using 1
    rw [← mul_add, add_comm (ρ x) (ρ' x), heq x, mul_zero]
  have hconst : Real.exp s * ρ s = Real.exp 0 * ρ 0 :=
    is_const_of_deriv_eq_zero (fun x ↦ (hprod x).differentiableAt) (fun x ↦ (hprod x).deriv) s 0
  rw [Real.exp_zero, one_mul] at hconst
  calc ρ s = Real.exp (-s) * (Real.exp s * ρ s) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = ρ 0 * Real.exp (-s) := by rw [hconst, mul_comm]

/-- Vanishing of solutions to `ρ' + ρ = 0` satisfying `exp s * ρ s → 0` as `s → -∞`. -/
theorem eq_zero_of_hasDerivAt_add_eq_zero_of_tendsto_atBot {ρ ρ' : ℝ → ℝ}
    (hderiv : ∀ s, HasDerivAt ρ (ρ' s) s) (heq : ∀ s, ρ' s + ρ s = 0)
    (htend : Tendsto (fun s ↦ Real.exp s * ρ s) atBot (𝓝 0)) (s : ℝ) :
    ρ s = 0 := by
  obtain ⟨ρ₀, hρ⟩ := exists_const_mul_exp_neg_of_hasDerivAt_add_eq_zero hderiv heq
  have hconst : (fun t ↦ Real.exp t * ρ t) = fun _ ↦ ρ₀ := by
    ext t; rw [hρ t, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hconst] at htend
  have hzero : ρ₀ = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  rw [hρ s, hzero, zero_mul]

/-- Vanishing of solutions to `ρ' + ρ = 0` that are bounded on `(-∞, 0]`. -/
theorem eq_zero_of_hasDerivAt_add_eq_zero_of_bdd_Iic {ρ ρ' : ℝ → ℝ}
    (hderiv : ∀ s, HasDerivAt ρ (ρ' s) s) (heq : ∀ s, ρ' s + ρ s = 0)
    {M : ℝ} (hbd : ∀ s ≤ 0, |ρ s| ≤ M) (s : ℝ) :
    ρ s = 0 := by
  refine eq_zero_of_hasDerivAt_add_eq_zero_of_tendsto_atBot hderiv heq ?_ s
  refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using Real.tendsto_exp_atBot.mul_const M)
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos t)]
  exact mul_le_mul_of_nonneg_left (hbd t ht) (Real.exp_pos t).le

/-- Uniqueness of bounded solutions to the inhomogeneous ODE `ρ' + ρ = f`: for continuous
bounded `f`, any solution `ρ` bounded on `(-∞, 0]` coincides everywhere with
`realLineDampedIntegral f`. -/
theorem eq_realLineDampedIntegral_of_hasDerivAt_add_eq {f ρ ρ' : ℝ → ℝ}
    (hf : Continuous f) {Mf Mρ : ℝ} (hbf : ∀ u, |f u| ≤ Mf)
    (hderiv : ∀ s, HasDerivAt ρ (ρ' s) s) (heq : ∀ s, ρ' s + ρ s = f s)
    (hbd : ∀ s ≤ 0, |ρ s| ≤ Mρ) (s : ℝ) :
    ρ s = realLineDampedIntegral f s := by
  have hdiff : ∀ t, HasDerivAt (fun x ↦ ρ x - realLineDampedIntegral f x)
      (ρ' t - (f t - realLineDampedIntegral f t)) t :=
    fun t ↦ (hderiv t).sub (hasDerivAt_realLineDampedIntegral hf hbf t)
  have hode : ∀ t, (ρ' t - (f t - realLineDampedIntegral f t)) +
      (ρ t - realLineDampedIntegral f t) = 0 := fun t ↦ by linarith [heq t]
  have hbdd : ∀ t ≤ 0, |ρ t - realLineDampedIntegral f t| ≤ Mρ + Mf := fun t ht ↦
    (abs_sub _ _).trans (add_le_add (hbd t ht) (abs_realLineDampedIntegral_le hf hbf t))
  exact sub_eq_zero.mp (eq_zero_of_hasDerivAt_add_eq_zero_of_bdd_Iic hdiff hode hbdd s)

/-- Uniqueness of bounded solutions to `ρ' + ρ = f` for continuous integrable `f ∈ L¹(ℝ)`. -/
theorem eq_realLineDampedIntegral_of_hasDerivAt_add_eq_of_integrable {f ρ ρ' : ℝ → ℝ}
    (hf : Continuous f) (hfint : Integrable f (volume : Measure ℝ))
    (hderiv : ∀ s, HasDerivAt ρ (ρ' s) s) (heq : ∀ s, ρ' s + ρ s = f s)
    {Mρ : ℝ} (hbd : ∀ s ≤ 0, |ρ s| ≤ Mρ) (s : ℝ) :
    ρ s = realLineDampedIntegral f s := by
  have hdiff : ∀ t, HasDerivAt (fun x ↦ ρ x - realLineDampedIntegral f x)
      (ρ' t - (f t - realLineDampedIntegral f t)) t :=
    fun t ↦ (hderiv t).sub (hasDerivAt_realLineDampedIntegral_of_integrable hf hfint t)
  have hode : ∀ t, (ρ' t - (f t - realLineDampedIntegral f t)) +
      (ρ t - realLineDampedIntegral f t) = 0 := fun t ↦ by linarith [heq t]
  have hbdd : ∀ t ≤ 0, |ρ t - realLineDampedIntegral f t| ≤ Mρ + ∫ u, |f u| := fun t ht ↦
    (abs_sub _ _).trans
      (add_le_add (hbd t ht) (abs_realLineDampedIntegral_le_integral_abs hfint t))
  exact sub_eq_zero.mp (eq_zero_of_hasDerivAt_add_eq_zero_of_bdd_Iic hdiff hode hbdd s)

/-- Pointwise causal inversion on the Gaussian forcing:
`realLineDampedIntegral (fun x ↦ (1 - 2x) exp (-x²)) s = exp (-s²)`. -/
theorem realLineDampedIntegral_gaussian_forcing (s : ℝ) :
    realLineDampedIntegral (fun x ↦ (1 - 2 * x) * Real.exp (-x ^ 2)) s = Real.exp (-s ^ 2) := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
    have h := ((hasDerivAt_pow 2 t).neg).exp
    convert h using 1
    simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hbf (u : ℝ) : |(1 - 2 * u) * Real.exp (-u ^ 2)| ≤ 3 := by
    have hexp : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg u))
    have hlin : |1 - 2 * u| * Real.exp (-u ^ 2) ≤ (1 + 2 * |u|) * Real.exp (-u ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact (abs_sub _ _).trans (by simp [abs_mul])
    have huexp : |u| * Real.exp (-u ^ 2) ≤ 1 := by
      have hsq : |u| ≤ Real.exp (u ^ 2) := by
        have h1 : |u| ≤ 1 + u ^ 2 := by
          rcases le_total |u| 1 with h | h
          · linarith [sq_nonneg u]
          · have hsq2 : |u| ≤ |u| ^ 2 := by nlinarith
            rw [sq_abs] at hsq2; linarith
        linarith [Real.add_one_le_exp (u ^ 2)]
      have hpos : 0 < Real.exp (u ^ 2) := Real.exp_pos _
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
      exact hsq
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    linarith [hlin, mul_le_mul_of_nonneg_left hexp zero_le_one]
  symm
  refine eq_realLineDampedIntegral_of_hasDerivAt_add_eq (by fun_prop) hbf hderiv
    (fun t ↦ by ring) (Mρ := 1) (fun t _ ↦ ?_) s
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))

/-- Explicit homogeneous witness: `s ↦ exp (-s)` solves `ρ' + ρ = 0` everywhere on `ℝ`. -/
theorem hasDerivAt_exp_neg_add_eq_zero (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s ∧
      (-Real.exp (-s) + Real.exp (-s) = 0) :=
  ⟨by simpa only [mul_neg, mul_one] using (hasDerivAt_neg s).exp, neg_add_cancel _⟩

/-- Sharpness witness for homogeneous uniqueness: `s ↦ exp (-s)` is unbounded on `(-∞, 0]`. -/
theorem not_bdd_Iic_exp_neg : ¬ ∃ M : ℝ, ∀ s ≤ (0 : ℝ), |Real.exp (-s)| ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0)
  have hle : -(Real.log (k + 1)) ≤ 0 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact neg_nonpos.mpr (Real.log_nonneg hk1)
  have hbound := hM (-(Real.log (k + 1))) hle
  rw [neg_neg, abs_of_pos (Real.exp_pos _), Real.exp_log (by positivity)] at hbound
  linarith [le_max_left M 0]

/-- Sharpness witness: `s ↦ exp (-s)` fails the decay hypothesis `exp s * ρ s → 0` as
`s → -∞`. -/
theorem not_tendsto_exp_mul_exp_neg_atBot :
    ¬ Tendsto (fun s : ℝ ↦ Real.exp s * Real.exp (-s)) atBot (𝓝 0) := by
  intro h
  have hconst : (fun s : ℝ ↦ Real.exp s * Real.exp (-s)) = fun _ ↦ (1 : ℝ) := by
    ext s; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hconst] at h
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h10

end MeasureTheory
