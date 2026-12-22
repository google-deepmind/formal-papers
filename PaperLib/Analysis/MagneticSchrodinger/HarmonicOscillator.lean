/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MagneticSchrodinger.Diamagnetic
public import PaperLib.Analysis.MagneticSchrodinger.FormOperator

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quantum Harmonic Oscillator Form, Factorization Identity, and Ground-State Uniqueness

Develops the confined sesquilinear and quadratic forms of the quantum harmonic oscillator
`-\Delta + \frac{1}{16} ‖y‖^2` on `ConfinedW12 (EuclideanSpace ℝ (Fin 2))` (together with
general finite-dimensional building blocks on `ConfinedW12 E`), proves the exact completion-of-the-
square (Bogomol'nyi / creation-annihilation) factorization identity, deduces the sharp spectral
lower bound `≥ 1/2` and its diamagnetic extension to bounded magnetic potentials, constructs the
Gaussian ground state `y ↦ exp (-‖y‖^2 / 8)`, characterizes equality `= 1/2` uniquely up to a
complex (or positive real) scalar, and connects the form to its self-adjoint Kato `formOperator`.

## Main declarations

- `MagneticSchrodinger.inner_complexW12_sub_toLp`,
  `MagneticSchrodinger.norm_complexW12_sq_eq_toLp_add_magneticEnergy_zero`: `ComplexW12` inner
  product and squared-norm decomposition into `L²` and `magneticEnergy 0`.
- `MagneticSchrodinger.absConfinedW12`: confined modulus `v ↦ |v|` on `ConfinedW12 E`.
- `MagneticSchrodinger.harmonicOscillatorForm`, `MagneticSchrodinger.harmonicOscillatorEnergy`,
  `MagneticSchrodinger.harmonicOscillatorEnergy_sub_half_eq_integral`: planar harmonic oscillator
  form, energy, and completion-of-the-square factorization identity.
- `MagneticSchrodinger.half_mul_norm_sq_le_harmonicOscillatorEnergy`,
  `MagneticSchrodinger.half_mul_norm_sq_le_magneticEnergy_add_potential`: sharp `≥ 1/2` lower bound
  and diamagnetic extension to bounded measurable magnetic potentials.
- `MagneticSchrodinger.harmonicOscillatorGroundState`,
  `MagneticSchrodinger.harmonicOscillatorEnergy_eq_half_iff`,
  `MagneticSchrodinger.exists_pos_eq_smul_groundState_of_energy_eq_half`: Gaussian ground state and
  minimizer uniqueness.
- `MagneticSchrodinger.harmonicOscillatorOperator`,
  `MagneticSchrodinger.isSelfAdjoint_harmonicOscillatorOperator`,
  `MagneticSchrodinger.hasCompactResolvent_harmonicOscillatorOperator`,
  `MagneticSchrodinger.formGroundState_harmonicOscillatorForm`: Kato form operator and ground-state
  energy `1/2`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions ENNReal Gradient InnerProductSpace
  LinearPMap Topology

namespace MagneticSchrodinger

private theorem ae_of_ae_restrict_top {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {p : E → Prop} (h : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), p x) : ∀ᵐ x ∂μ, p x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem aeEq_of_aeEq_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {f g : E → F} (h : f =ᵐ[μ.restrict (⊤ : Opens E)] g) : f =ᵐ[μ] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem memLp_of_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {g : E → F}
    (h : MemLp g 2 (μ.restrict (⊤ : Opens E))) : MemLp g 2 μ := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem setIntegral_top_eq {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {f : E → F} :
    ∫ x in ((⊤ : Opens E) : Set E), f x ∂μ = ∫ x, f x ∂μ := by
  rw [Opens.coe_top, setIntegral_univ]

private theorem w1p_value_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} :
    TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) = 0 :=
  map_zero _

private theorem w1p_gradient_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} :
    TauCeti.W1p.gradient (0 : TauCeti.W1p μ Ω 2) = 0 :=
  map_zero _

/-! ### Section 1: Inner-Product Decomposition and Confined Modulus -/

section ComplexW12Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

private theorem inner_w1p_eq_add_inner (u v : TauCeti.W1p μ Ω 2) :
    ⟪u, v⟫_ℝ = ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ +
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ := by
  have hpol := real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v
  have h1 := real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (TauCeti.W1p.value u) (TauCeti.W1p.value v)
  have h2 := real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)
  simp only [← sq] at hpol h1 h2
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u + v),
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v,
    map_add, map_add] at hpol
  linarith

/-- Decomposition of the `ComplexW12` inner product into the `L²` inner product and the free
magnetic form `magneticForm 0`. -/
theorem inner_complexW12_sub_toLp (u v : ComplexW12 μ Ω) :
    ⟪u, v⟫_ℂ - ⟪ComplexW12.toLp u, ComplexW12.toLp v⟫_ℂ = magneticForm 0 u v := by
  let ur := TauCeti.W1p.value u.re
  let ui := TauCeti.W1p.value u.im
  let vr := TauCeti.W1p.value v.re
  let vi := TauCeti.W1p.value v.im
  let gur := TauCeti.W1p.gradient u.re
  let gui := TauCeti.W1p.gradient u.im
  let gvr := TauCeti.W1p.gradient v.re
  let gvi := TauCeti.W1p.gradient v.im
  have hmul : ∀ f g : Lp ℝ 2 (μ.restrict Ω), Integrable (fun x ↦ f x * g x) (μ.restrict Ω) :=
    fun f g ↦ (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hint_inner := L2.integrable_inner (𝕜 := ℂ) (ComplexW12.toLp u) (ComplexW12.toLp v)
  have hre_val : (⟪ComplexW12.toLp u, ComplexW12.toLp v⟫_ℂ).re = ⟪ur, vr⟫_ℝ + ⟪ui, vi⟫_ℝ := by
    rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_inner,
      TauCeti.W1p.inner_value_eq_setIntegral, TauCeti.W1p.inner_value_eq_setIntegral,
      ← integral_add (hmul ur vr) (hmul ui vi)]
    refine integral_congr_ae ((ComplexW12.toLp_apply_ae u).and (ComplexW12.toLp_apply_ae v) |>.mono
      fun x ⟨hu, hv⟩ ↦ ?_)
    simp only [Complex.reCLM_apply, hu, hv, ComplexW12.rePart_apply, ComplexW12.imPart_apply,
      RCLike.inner_apply]
    simp [ur, ui, vr, vi]; ring
  have him_val : (⟪ComplexW12.toLp u, ComplexW12.toLp v⟫_ℂ).im = ⟪ur, vi⟫_ℝ - ⟪ui, vr⟫_ℝ := by
    rw [L2.inner_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_inner,
      TauCeti.W1p.inner_value_eq_setIntegral, TauCeti.W1p.inner_value_eq_setIntegral,
      ← integral_sub (hmul ur vi) (hmul ui vr)]
    refine integral_congr_ae ((ComplexW12.toLp_apply_ae u).and (ComplexW12.toLp_apply_ae v) |>.mono
      fun x ⟨hu, hv⟩ ↦ ?_)
    simp only [Complex.imCLM_apply, hu, hv, ComplexW12.rePart_apply, ComplexW12.imPart_apply,
      RCLike.inner_apply]
    simp [ur, ui, vr, vi]; ring
  have hint_mag : Integrable (magneticGradInner 0 u v) (μ.restrict Ω) :=
    integrable_magneticGradInner (A := 0) (M := 0) aestronglyMeasurable_zero (fun _ ↦ by simp) u v
  have hre_mag : (magneticForm 0 u v).re = ⟪gur, gvr⟫_ℝ + ⟪gui, gvi⟫_ℝ := by
    rw [magneticForm_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_mag,
      L2.inner_def, L2.inner_def,
      ← integral_add (L2.integrable_inner (𝕜 := ℝ) gur gvr)
        (L2.integrable_inner (𝕜 := ℝ) gui gvi)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp [magneticGradInner_def, magGradRe_def, magGradIm_def, gur, gui, gvr, gvi])
  have him_mag : (magneticForm 0 u v).im = ⟪gur, gvi⟫_ℝ - ⟪gui, gvr⟫_ℝ := by
    rw [magneticForm_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_mag,
      L2.inner_def, L2.inner_def,
      ← integral_sub (L2.integrable_inner (𝕜 := ℝ) gur gvi)
        (L2.integrable_inner (𝕜 := ℝ) gui gvr)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp [magneticGradInner_def, magGradRe_def, magGradIm_def, gur, gui, gvr, gvi])
  apply Complex.ext
  · rw [Complex.sub_re, ComplexW12.re_inner, hre_val, hre_mag,
      inner_w1p_eq_add_inner u.re v.re, inner_w1p_eq_add_inner u.im v.im]; ring
  · rw [Complex.sub_im, ComplexW12.im_inner, him_val, him_mag,
      inner_w1p_eq_add_inner u.re v.im, inner_w1p_eq_add_inner u.im v.re]; ring

/-- Free kinetic energy identity: `‖u‖² = ‖ComplexW12.toLp u‖² + magneticEnergy 0 u`. -/
theorem norm_complexW12_sq_eq_toLp_add_magneticEnergy_zero (u : ComplexW12 μ Ω) :
    ‖u‖ ^ 2 = ‖ComplexW12.toLp u‖ ^ 2 + magneticEnergy 0 u := by
  have h := congrArg Complex.re (inner_complexW12_sub_toLp u u)
  rw [Complex.sub_re, magneticForm_self, Complex.ofReal_re] at h
  have h1 : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  have h2 : (⟪ComplexW12.toLp u, ComplexW12.toLp u⟫_ℂ).re = ‖ComplexW12.toLp u‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ComplexW12.toLp u)).symm
  linarith

private theorem magneticEnergy_zero_ofRealW1p (w : TauCeti.W1p μ Ω 2) :
    magneticEnergy 0 (ComplexW12.ofRealW1p w) =
      ∫ y : E, ‖TauCeti.W1p.gradient w y‖ ^ 2 ∂(μ.restrict Ω) := by
  rw [magneticEnergy_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_zero E 2 (μ.restrict Ω)] with y hgz
  rw [magneticGradNormSq_def, magGradRe_def, magGradIm_def]
  simp only [Pi.zero_apply, ComplexW12.reGrad_apply, ComplexW12.imGrad_apply,
    ComplexW12.re_ofRealW1p, ComplexW12.im_ofRealW1p, w1p_gradient_zero,
    smul_zero, add_zero, sub_zero]
  rw [hgz, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, add_zero]

end ComplexW12Inner

section GeneralConfinedOscillator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem toLp_confined_eq_re_add_im_ae (v : ConfinedW12 E) :
    ∀ᵐ y : E ∂volume, ConfinedW12.toLp v y =
      (TauCeti.W1p.value (ConfinedW12.toComplexW12 v).re y : ℂ) +
        Complex.I * (TauCeti.W1p.value (ConfinedW12.toComplexW12 v).im y : ℂ) := by
  filter_upwards [ConfinedW12.toLp_apply_ae v,
    ae_of_ae_restrict_top (ComplexW12.toLp_apply_ae (ConfinedW12.toComplexW12 v))] with y h1 h2
  rw [h1, h2, ComplexW12.rePart_apply, ComplexW12.imPart_apply]

private theorem toLp_ofRealW1p_ae (w : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    (ComplexW12.toLp (ComplexW12.ofRealW1p w) : E → ℂ) =ᵐ[volume]
      fun x ↦ (TauCeti.W1p.value w x : ℂ) := by
  filter_upwards [ae_of_ae_restrict_top (ComplexW12.toLp_apply_ae (ComplexW12.ofRealW1p w)),
    aeEq_of_aeEq_restrict_top
      (Lp.coeFn_zero ℝ 2 ((volume : Measure E).restrict (⊤ : Opens E)))] with x htl hz
  rw [htl, ComplexW12.rePart_apply, ComplexW12.imPart_apply, ComplexW12.re_ofRealW1p,
    ComplexW12.im_ofRealW1p, w1p_value_zero, hz, Pi.zero_apply, Complex.ofReal_zero,
    mul_zero, add_zero]

private theorem eq_smul_of_re_im_ae_eq {v g : ConfinedW12 E} {f : E → ℝ} {a b : ℝ}
    (hg : (ConfinedW12.toLp g : E → ℂ) =ᵐ[volume] fun y ↦ (f y : ℂ))
    (ha : ∀ᵐ y : E ∂volume, TauCeti.W1p.value (ConfinedW12.toComplexW12 v).re y = a * f y)
    (hb : ∀ᵐ y : E ∂volume, TauCeti.W1p.value (ConfinedW12.toComplexW12 v).im y = b * f y) :
    v = ((a : ℂ) + (b : ℂ) * Complex.I) • g := by
  let c₀ : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  refine ConfinedW12.toLp_injective (Lp.ext ?_)
  rw [ContinuousLinearMap.map_smul]
  filter_upwards [toLp_confined_eq_re_add_im_ae v, Lp.coeFn_smul c₀ (ConfinedW12.toLp g),
    hg, ha, hb] with y h1 h3 h4 h5 h6
  rw [h1, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6]
  simp only [c₀, Complex.ofReal_mul]; ring

private theorem norm_toLp_smul_sq (c : ℂ) (u : ConfinedW12 E) :
    ‖ConfinedW12.toLp (c • u)‖ ^ 2 = ‖c‖ ^ 2 * ‖ConfinedW12.toLp u‖ ^ 2 := by
  rw [(ConfinedW12.toLp (E := E)).map_smul c u, norm_smul, mul_pow]

/-- The confined modulus map `v ↦ |v|` sending `v : ConfinedW12 E` to the real-valued nonnegative
confined Sobolev element wrapping `absW12 (ConfinedW12.toComplexW12 v)`. -/
def absConfinedW12 (v : ConfinedW12 E) : ConfinedW12 E :=
  have hw : MemLp (fun x ↦ ((‖x‖ * ‖ConfinedW12.toLp v x‖ : ℝ) : ℂ))
      2 (volume : Measure E) := by
    refine MemLp.of_le (Lp.memLp (ConfinedW12.weightMul v)).norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (continuous_norm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _).norm)) ?_
    filter_upwards [ConfinedW12.weightMul_ae v] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hx, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x), Real.norm_of_nonneg (by positivity)]
  ⟨WithLp.toLp 2 (ComplexW12.ofRealW1p (absW12 (ConfinedW12.toComplexW12 v)), hw.toLp _), by
    rw [mem_confinedW12Submodule_iff]
    filter_upwards [hw.coeFn_toLp, ConfinedW12.toLp_apply_ae v,
      toLp_ofRealW1p_ae (absW12 (ConfinedW12.toComplexW12 v)),
      aeEq_of_aeEq_restrict_top (W1p_value_absW12_ae (ConfinedW12.toComplexW12 v))]
      with x hwx hv htl habs
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hwx, htl, habs, hv, Complex.ofReal_mul]⟩

@[simp] theorem toComplexW12_absConfinedW12 (v : ConfinedW12 E) :
    ConfinedW12.toComplexW12 (absConfinedW12 v) =
      ComplexW12.ofRealW1p (absW12 (ConfinedW12.toComplexW12 v)) := by
  rw [ConfinedW12.toComplexW12_apply, absConfinedW12, WithLp.toLp_fst]

/-- Pointwise almost-everywhere evaluation of `ConfinedW12.toLp (absConfinedW12 v)`. -/
theorem coeFn_toLp_absConfinedW12 (v : ConfinedW12 E) :
    (ConfinedW12.toLp (absConfinedW12 v) : E → ℂ) =ᵐ[volume]
      fun x ↦ (‖ConfinedW12.toLp v x‖ : ℂ) := by
  filter_upwards [ConfinedW12.toLp_apply_ae (absConfinedW12 v), ConfinedW12.toLp_apply_ae v,
    toLp_ofRealW1p_ae (absW12 (ConfinedW12.toComplexW12 v)),
    aeEq_of_aeEq_restrict_top (W1p_value_absW12_ae (ConfinedW12.toComplexW12 v))]
    with x h1 hv h2 habs
  rw [h1, toComplexW12_absConfinedW12, h2, habs, hv]

@[simp] theorem absConfinedW12_zero : absConfinedW12 (0 : ConfinedW12 E) = 0 := by
  refine ConfinedW12.toLp_injective (Lp.ext ?_)
  have hmap0 : ConfinedW12.toLp (0 : ConfinedW12 E) = 0 :=
    ContinuousLinearMap.map_zero (ConfinedW12.toLp (E := E))
  filter_upwards [coeFn_toLp_absConfinedW12 (0 : ConfinedW12 E),
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x h1 hz
  rw [h1, hmap0, hz, Pi.zero_apply, norm_zero, Complex.ofReal_zero]

@[simp] theorem norm_toLp_absConfinedW12 (v : ConfinedW12 E) :
    ‖ConfinedW12.toLp (absConfinedW12 v)‖ = ‖ConfinedW12.toLp v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((coeFn_toLp_absConfinedW12 v).mono fun x hx ↦ by
    dsimp only at hx ⊢; rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])

@[simp] theorem norm_weightMul_absConfinedW12 (v : ConfinedW12 E) :
    ‖ConfinedW12.weightMul (absConfinedW12 v)‖ = ‖ConfinedW12.weightMul v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [ConfinedW12.weightMul_ae (absConfinedW12 v), ConfinedW12.weightMul_ae v,
    coeFn_toLp_absConfinedW12 v] with x h1 h2 habs
  rw [h1, h2, habs, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg x), Real.norm_of_nonneg (norm_nonneg _)]

/-- Almost-everywhere evaluation of `ConfinedW12.toLp` on an embedded real test function. -/
theorem toLp_ofTestFunction_ae (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (ConfinedW12.toLp (ConfinedW12.ofTestFunction φ) : E → ℂ) =ᵐ[volume]
      fun x ↦ (φ x : ℂ) := by
  filter_upwards [ConfinedW12.toLp_apply_ae (ConfinedW12.ofTestFunction φ),
    ComplexW12.toLp_ofTestFunction_top_ae (μ := volume) φ] with x h1 h2
  rw [h1, ConfinedW12.toComplexW12_ofTestFunction, h2]

variable (E) in
/-- The bounded sesquilinear form of the harmonic oscillator `-\Delta + (1/16)‖y‖²` on
`ConfinedW12 E`:
`q_HO(u, v) = magneticForm 0 (toComplexW12 u) (toComplexW12 v) +
  (1/16) ⟪weightMul u, weightMul v⟫`. -/
@[expose] def harmonicOscillatorFormE : ConfinedW12 E →L⋆[ℂ] ConfinedW12 E →L[ℂ] ℂ :=
  ((ContinuousLinearMap.toSesqForm (ConfinedW12.toComplexW12 (E := E))).comp
      (ConfinedW12.toComplexW12 (E := E)) -
    (ContinuousLinearMap.toSesqForm (ConfinedW12.toLp (E := E))).comp
      (ConfinedW12.toLp (E := E))) +
    ((1 / 16 : ℝ) : ℂ) •
      ((ContinuousLinearMap.toSesqForm (ConfinedW12.weightMul (E := E))).comp
        (ConfinedW12.weightMul (E := E)))

private theorem inner_toLp_confined_eq_complexW12 (u v : ConfinedW12 E) :
    ⟪ConfinedW12.toLp u, ConfinedW12.toLp v⟫_ℂ =
      ⟪ComplexW12.toLp (ConfinedW12.toComplexW12 u),
        ComplexW12.toLp (ConfinedW12.toComplexW12 v)⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, setIntegral_top_eq]
  exact integral_congr_ae ((ConfinedW12.toLp_apply_ae u).and (ConfinedW12.toLp_apply_ae v) |>.mono
    fun x ⟨hu, hv⟩ ↦ by dsimp only; rw [hu, hv])

/-- Exact evaluation formula for `harmonicOscillatorFormE`. -/
theorem harmonicOscillatorFormE_apply (u v : ConfinedW12 E) :
    harmonicOscillatorFormE E u v =
      magneticForm 0 (ConfinedW12.toComplexW12 u) (ConfinedW12.toComplexW12 v) +
        (1 / 16 : ℂ) * ⟪ConfinedW12.weightMul u, ConfinedW12.weightMul v⟫_ℂ := by
  simp only [harmonicOscillatorFormE, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSesqForm_apply_coe,
    innerSL_apply_apply, smul_eq_mul]
  rw [inner_toLp_confined_eq_complexW12 u v, inner_complexW12_sub_toLp]
  norm_num

/-- Hermiticity of `harmonicOscillatorFormE`. -/
theorem harmonicOscillatorFormE_herm (u v : ConfinedW12 E) :
    conj (harmonicOscillatorFormE E u v) = harmonicOscillatorFormE E v u := by
  simp only [harmonicOscillatorFormE, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSesqForm_apply_coe,
    innerSL_apply_apply, smul_eq_mul, map_add, map_sub, map_mul, Complex.conj_ofReal,
    inner_conj_symm]

/-- Quadratic energy `harmonicOscillatorEnergyE u = Re (harmonicOscillatorFormE E u u)`. -/
@[expose] def harmonicOscillatorEnergyE (u : ConfinedW12 E) : ℝ :=
  (harmonicOscillatorFormE E u u).re

private theorem harmonicOscillatorFormE_self (u : ConfinedW12 E) :
    harmonicOscillatorFormE E u u = (harmonicOscillatorEnergyE u : ℂ) := by
  have h := congrArg Complex.im (harmonicOscillatorFormE_herm u u)
  exact Complex.ext rfl (by simp only [Complex.conj_im, Complex.ofReal_im] at h ⊢; linarith)

private theorem harmonicOscillatorEnergyE_smul (c : ℂ) (u : ConfinedW12 E) :
    harmonicOscillatorEnergyE (c • u) = ‖c‖ ^ 2 * harmonicOscillatorEnergyE u := by
  rw [harmonicOscillatorEnergyE, (harmonicOscillatorFormE E).map_smulₛₗ c u, smul_apply,
    ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.conj_mul',
    harmonicOscillatorFormE_self, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Exact formula expressing `harmonicOscillatorEnergyE` via `magneticEnergy 0` and `weightMul`. -/
theorem harmonicOscillatorEnergyE_eq (v : ConfinedW12 E) :
    harmonicOscillatorEnergyE v =
      magneticEnergy 0 (ConfinedW12.toComplexW12 v) +
        (1 / 16 : ℝ) * ‖ConfinedW12.weightMul v‖ ^ 2 := by
  rw [harmonicOscillatorEnergyE, harmonicOscillatorFormE_apply, magneticForm_self,
    show (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) by norm_num,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hn : (⟪ConfinedW12.weightMul v, ConfinedW12.weightMul v⟫_ℂ).re =
      ‖ConfinedW12.weightMul v‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ConfinedW12.weightMul v)).symm
  rw [hn]

/-- Nonnegativity of `harmonicOscillatorEnergyE`. -/
theorem harmonicOscillatorEnergyE_nonneg (v : ConfinedW12 E) :
    0 ≤ harmonicOscillatorEnergyE v := by
  rw [harmonicOscillatorEnergyE_eq, magneticEnergy_def]
  have h1 : 0 ≤ ∫ x, magneticGradNormSq 0 (ConfinedW12.toComplexW12 v) x
      ∂((volume : Measure E).restrict (⊤ : Opens E)) :=
    integral_nonneg (magneticGradNormSq_nonneg 0 (ConfinedW12.toComplexW12 v))
  positivity

/-- Integral formula for `harmonicOscillatorEnergyE` in terms of real/imaginary parts. -/
theorem harmonicOscillatorEnergyE_eq_integral (v : ConfinedW12 E) :
    harmonicOscillatorEnergyE v =
      ∫ y : E, (‖ComplexW12.reGrad (ConfinedW12.toComplexW12 v) y‖ ^ 2 +
        ‖ComplexW12.imGrad (ConfinedW12.toComplexW12 v) y‖ ^ 2 +
        (1 / 16 : ℝ) * (‖y‖ ^ 2 * (TauCeti.W1p.value (ConfinedW12.toComplexW12 v).re y ^ 2 +
          TauCeti.W1p.value (ConfinedW12.toComplexW12 v).im y ^ 2))) ∂volume := by
  rw [harmonicOscillatorEnergyE_eq, magneticEnergy_def, setIntegral_top_eq,
    ← Lp.integral_norm_sq_eq_norm_sq (ConfinedW12.weightMul v), ← integral_const_mul]
  have h1 : Integrable (fun y : E ↦
      ‖ComplexW12.reGrad (ConfinedW12.toComplexW12 v) y‖ ^ 2 +
        ‖ComplexW12.imGrad (ConfinedW12.toComplexW12 v) y‖ ^ 2) volume :=
    (memLp_of_restrict_top (Lp.memLp _)).norm.integrable_sq.add
      (memLp_of_restrict_top (Lp.memLp _)).norm.integrable_sq
  have h2 : Integrable (fun y : E ↦ (1 / 16 : ℝ) *
      ‖ConfinedW12.weightMul v y‖ ^ 2) volume :=
    (Lp.memLp (ConfinedW12.weightMul v)).norm.integrable_sq.const_mul _
  have hm_eq : ∫ y : E, magneticGradNormSq 0 (ConfinedW12.toComplexW12 v) y ∂volume =
      ∫ y : E, (‖ComplexW12.reGrad (ConfinedW12.toComplexW12 v) y‖ ^ 2 +
        ‖ComplexW12.imGrad (ConfinedW12.toComplexW12 v) y‖ ^ 2) ∂volume :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      simp [magneticGradNormSq_def, magGradRe_def, magGradIm_def])
  rw [hm_eq, ← integral_add h1 h2]
  refine integral_congr_ae ?_
  filter_upwards [ConfinedW12.weightMul_ae v, ConfinedW12.toLp_apply_ae v,
    ae_of_ae_restrict_top (ComplexW12.toLp_apply_ae (ConfinedW12.toComplexW12 v))]
    with y hw htl htl2
  rw [hw, htl, htl2, ComplexW12.rePart_apply, ComplexW12.imPart_apply, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y), Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

/-! ### Section 2: Square-Completion Factorization Identity on `ConfinedW12 E` -/

private theorem integrable_weight_sq_mul_part_sq (v : ConfinedW12 E)
    {w : TauCeti.W1p (volume : Measure E) ⊤ 2}
    (hle : ∀ y : E, |TauCeti.W1p.value w y| ≤
      ‖(TauCeti.W1p.value (ConfinedW12.toComplexW12 v).re y : ℂ) +
        Complex.I * (TauCeti.W1p.value (ConfinedW12.toComplexW12 v).im y : ℂ)‖) :
    Integrable (fun y : E ↦ ‖y‖ ^ 2 * TauCeti.W1p.value w y ^ 2) volume := by
  have hm : MemLp (fun y : E ↦ TauCeti.W1p.value w y • y) 2 (volume : Measure E) := by
    refine MemLp.of_le (Lp.memLp (ConfinedW12.weightMul v)).norm
      ((memLp_of_restrict_top (Lp.memLp _)).aestronglyMeasurable.smul
        continuous_id.aestronglyMeasurable) ?_
    filter_upwards [ConfinedW12.weightMul_ae v, ConfinedW12.toLp_apply_ae v,
      ae_of_ae_restrict_top (ComplexW12.toLp_apply_ae (ConfinedW12.toComplexW12 v))]
      with y hw htl htl2
    rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _), hw, htl, htl2,
      ComplexW12.rePart_apply, ComplexW12.imPart_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg y), mul_comm ‖y‖]
    exact mul_le_mul_of_nonneg_right (hle y) (norm_nonneg y)
  exact hm.norm.integrable_sq.congr (ae_of_all _ fun y ↦ by
    dsimp only; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm])

private theorem integrable_weight_sq_mul_re_sq (v : ConfinedW12 E) :
    Integrable (fun y : E ↦ ‖y‖ ^ 2 * TauCeti.W1p.value (ConfinedW12.toComplexW12 v).re y ^ 2)
      volume :=
  integrable_weight_sq_mul_part_sq v fun y ↦ by
    simpa using Complex.abs_re_le_norm
      ((TauCeti.W1p.value (ConfinedW12.toComplexW12 v).re y : ℂ) +
        Complex.I * (TauCeti.W1p.value (ConfinedW12.toComplexW12 v).im y : ℂ))

private theorem integrable_weight_sq_mul_im_sq (v : ConfinedW12 E) :
    Integrable (fun y : E ↦ ‖y‖ ^ 2 * TauCeti.W1p.value (ConfinedW12.toComplexW12 v).im y ^ 2)
      volume :=
  integrable_weight_sq_mul_part_sq v fun y ↦ by
    simpa using Complex.abs_im_le_norm
      ((TauCeti.W1p.value (ConfinedW12.toComplexW12 v).re y : ℂ) +
        Complex.I * (TauCeti.W1p.value (ConfinedW12.toComplexW12 v).im y : ℂ))

private theorem memLp_value_smul_id_of_confined (u : TauCeti.W1p (volume : Measure E) ⊤ 2)
    (hu : MemLp (fun y : E ↦ ‖y‖ * |TauCeti.W1p.value u y|) 2 (volume : Measure E)) :
    MemLp (fun y : E ↦ TauCeti.W1p.value u y • y) 2 (volume : Measure E) := by
  refine MemLp.of_le hu ((memLp_of_restrict_top (Lp.memLp _)).aestronglyMeasurable.smul
    continuous_id.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_comm]

/-- Integration by parts for a real test function `φ` against the radial vector field `y ↦ y`:
`∫ ⟪∇φ(y), φ(y) • y⟫ = -(finrank ℝ E / 2) ∫ φ(y)²`. -/
private theorem integral_inner_gradient_smul_id_testFunction (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ y : E, ⟪∇ (φ : E → ℝ) y, (φ : E → ℝ) y • y⟫_ℝ ∂volume =
      -((Module.finrank ℝ E : ℝ) / 2) * ∫ y : E, (φ : E → ℝ) y ^ 2 ∂volume := by
  let ψ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun y ↦ (φ : E → ℝ) y ^ 2, φ.contDiff.pow 2,
      φ.hasCompactSupport.comp_left (zero_pow two_ne_zero), subset_univ _⟩
  have hwid : TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤ (fun y : E ↦ y)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) := by
    have hfd : fderiv ℝ (fun y : E ↦ y) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
      funext fun _ ↦ fderiv_id
    have h := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := (volume : Measure E))
      (Ω := (⊤ : Opens E)) (u := fun y : E ↦ y)
      (by rw [hfd]; exact continuous_const.locallyIntegrable.locallyIntegrableOn _)
      (fun y _ ↦ differentiableAt_id)
    exact h.congr_ae_deriv (ae_of_all _ fun _ ↦ fderiv_id)
  have hibp := hwid.integral_inner_gradient_eq_neg_integral_smul_trace ψ
  have htr : LinearMap.trace ℝ E
      ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (Module.finrank ℝ E : ℝ) := by simp
  have hgradψ : ∀ y : E,
      ∇ (ψ : E → ℝ) y = (2 * (φ : E → ℝ) y) • ∇ (φ : E → ℝ) y := fun y ↦ by
    have hφd : HasFDerivAt (φ : E → ℝ) (innerSL ℝ (∇ (φ : E → ℝ) y)) y := by
      have hd := (φ.contDiff.differentiable (by simp) y).hasFDerivAt
      rwa [show fderiv ℝ (φ : E → ℝ) y = innerSL ℝ (∇ (φ : E → ℝ) y) from by
        ext v; simp [innerSL_apply_apply]] at hd
    have hψd : HasFDerivAt (ψ : E → ℝ)
        ((2 * (φ : E → ℝ) y) • innerSL ℝ (∇ (φ : E → ℝ) y)) y := by
      simpa [ψ, two_mul, add_smul] using hφd.pow 2
    have hfg : innerSL ℝ (∇ (ψ : E → ℝ) y) =
        innerSL ℝ ((2 * (φ : E → ℝ) y) • ∇ (φ : E → ℝ) y) := by
      rw [map_smul, ← hψd.fderiv]; ext v; simp [innerSL_apply_apply]
    exact innerSL_inj.1 hfg
  have hLHS : ∫ y : E, ⟪∇ (ψ : E → ℝ) y, y⟫_ℝ ∂volume =
      2 * ∫ y : E, ⟪∇ (φ : E → ℝ) y, (φ : E → ℝ) y • y⟫_ℝ ∂volume := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [hgradψ y, real_inner_smul_left, real_inner_smul_right]; ring)
  have hRHS : -(∫ y : E, (ψ : E → ℝ) y • LinearMap.trace ℝ E
      ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) ∂volume) =
      -(Module.finrank ℝ E : ℝ) * ∫ y : E, (φ : E → ℝ) y ^ 2 ∂volume := by
    simp only [htr, ψ, TestFunction.coe_mk, smul_eq_mul]; rw [integral_mul_const]; ring
  rw [hLHS, hRHS] at hibp; linarith

/-- Radial integration by parts for `u ∈ W^{1,2}(E)` with `‖y‖ u ∈ L²(E)`:
`∫ ⟪∇u(y), u(y) • y⟫ = -(finrank ℝ E / 2) ∫ u(y)²`. -/
private theorem integral_inner_gradient_smul_id_w1p (u : TauCeti.W1p (volume : Measure E) ⊤ 2)
    (hu : MemLp (fun y : E ↦ ‖y‖ * |TauCeti.W1p.value u y|) 2 (volume : Measure E)) :
    ∫ y : E, ⟪TauCeti.W1p.gradient u y, TauCeti.W1p.value u y • y⟫_ℝ ∂volume =
      -((Module.finrank ℝ E : ℝ) / 2) * ‖TauCeti.W1p.value u‖ ^ 2 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : E, ‖fderiv ℝ (b : E → ℝ) x‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
      |>.bddAbove_range_of_hasCompactSupport (b.hasCompactSupport.fderiv ℝ).norm
    exact ⟨C, fun x ↦ hC ⟨x, rfl⟩⟩
  let χ : ℕ → E → ℝ := fun n x ↦ b (((n : ℝ) + 1)⁻¹ • x)
  have hχ_smooth (n : ℕ) : ContDiff ℝ ∞ (χ n) := b.contDiff.comp (contDiff_const_smul _)
  have hχ_nn (n : ℕ) (x : E) : 0 ≤ χ n x := b.nonneg
  have hχ_le1 (n : ℕ) (x : E) : χ n x ≤ 1 := b.le_one
  have hχ_grad (n : ℕ) (x : E) : ‖∇ (χ n) x‖ ≤ C := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    change ‖fderiv ℝ (fun y ↦ b (((n : ℝ) + 1)⁻¹ • y)) x‖ ≤ C
    rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) (hC _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hχ_val_bdd (n : ℕ) (x : E) (_ : x ∈ (⊤ : Opens E)) : |χ n x| ≤ 1 + C := by
    rw [abs_of_nonneg (hχ_nn n x)]; linarith [hχ_le1 n x]
  have hχ_grad_bdd (n : ℕ) (x : E) (_ : x ∈ (⊤ : Opens E)) :
      ‖∇ (χ n) x‖ ≤ 1 + C := by linarith [hχ_grad n x]
  have hχ_zero (n : ℕ) (x : E) (hgt : 2 * ((n : ℝ) + 1) ≤ ‖x‖) : χ n x = 0 := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
    change (2 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ * ‖x‖; rw [le_inv_mul_iff₀ hn]; linarith
  have hχ_cpt (n : ℕ) : HasCompactSupport (χ n) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (2 * ((n : ℝ) + 1))) fun x hx ↦ by
        rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
        exact hx (hχ_zero n x hgt.le)
  obtain ⟨wk, hwk_mem, hwk_lim⟩ := mem_closure_iff_seq_limit.1
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E)) (p := 2)
      ENNReal.ofNat_ne_top u)
  choose φk hφk using hwk_mem
  let u_n : ℕ → TauCeti.W1p (volume : Measure E) ⊤ 2 := fun n ↦
    TauCeti.W1p.contDiffSMul (χ n) (hχ_smooth n) (by linarith) (hχ_val_bdd n) (hχ_grad_bdd n) u
  have htrunc_id (n : ℕ) :
      ∫ y : E,
        ⟪TauCeti.W1p.gradient (u_n n) y, TauCeti.W1p.value (u_n n) y • y⟫_ℝ ∂volume =
        -((Module.finrank ℝ E : ℝ) / 2) * ‖TauCeti.W1p.value (u_n n)‖ ^ 2 := by
    set R : ℝ := 2 * ((n : ℝ) + 1)
    have hR : 0 < R := by positivity
    let mulχ := TauCeti.W1p.contDiffSMulL (mu := (volume : Measure E)) (Omega := ⊤) (p := 2)
      (χ n) (hχ_smooth n) (by linarith) (hχ_val_bdd n) (hχ_grad_bdd n)
    let ψk : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun k ↦
      ⟨fun x ↦ χ n x * φk k x, (hχ_smooth n).mul (φk k).contDiff, (hχ_cpt n).mul_right,
        subset_univ _⟩
    let uk : ℕ → TauCeti.W1p (volume : Measure E) ⊤ 2 := fun k ↦
      TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) ⊤ 2 (ψk k)
    have hψk_eq (k : ℕ) : uk k = mulχ (wk k) := by
      rw [TauCeti.W1p.contDiffSMulL_apply, ← hφk k]
      exact (TauCeti.W1p.contDiffSMul_ofTestFunctionₗ (hχ_smooth n) (by linarith)
        (hχ_val_bdd n) (hχ_grad_bdd n) (φk k) (ψk k) rfl).symm
    have hψk_lim : Tendsto uk atTop (𝓝 (u_n n)) := by
      have hm := (mulχ.continuous.tendsto u).comp hwk_lim
      rw [show mulχ u = u_n n from TauCeti.W1p.contDiffSMulL_apply _ _ _ _ _] at hm
      exact hm.congr fun k ↦ (hψk_eq k).symm
    have hval_lim : Tendsto (fun k ↦ TauCeti.W1p.value (uk k)) atTop
        (𝓝 (TauCeti.W1p.value (u_n n))) :=
      (TauCeti.W1p.value.continuous.tendsto (u_n n)).comp hψk_lim
    have hgrad_lim : Tendsto (fun k ↦ TauCeti.W1p.gradient (uk k)) atTop
        (𝓝 (TauCeti.W1p.gradient (u_n n))) :=
      (TauCeti.W1p.gradient.continuous.tendsto (u_n n)).comp hψk_lim
    let indId : E → E := (closedBall (0 : E) R).indicator id
    have hind_bdd (x : E) : ‖indId x‖ ≤ R := by
      dsimp only [indId]; by_cases hx : x ∈ closedBall (0 : E) R
      · rw [indicator_of_mem hx, id_eq]; exact mem_closedBall_zero_iff.1 hx
      · rw [indicator_of_notMem hx, norm_zero]; positivity
    have hmem_ind (f : Lp ℝ 2 ((volume : Measure E).restrict (⊤ : Opens E))) :
        MemLp (fun x ↦ f x • indId x) 2 ((volume : Measure E).restrict (⊤ : Opens E)) :=
      MemLp.of_le ((Lp.memLp f).norm.const_mul R)
        ((Lp.aestronglyMeasurable f).smul
          (continuous_id.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet))
        (ae_of_all _ fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs,
            Real.norm_of_nonneg (mul_nonneg hR.le (abs_nonneg _)), mul_comm R]
          exact mul_le_mul_of_nonneg_left (hind_bdd x) (abs_nonneg _))
    let T : Lp ℝ 2 ((volume : Measure E).restrict (⊤ : Opens E)) →
        Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)) := fun f ↦ (hmem_ind f).toLp _
    have htoLp_lim : Tendsto (fun k ↦ T (TauCeti.W1p.value (uk k)))
        atTop (𝓝 (T (TauCeti.W1p.value (u_n n)))) := by
      have hd0 : Tendsto (fun k ↦ R * dist (TauCeti.W1p.value (uk k))
          (TauCeti.W1p.value (u_n n))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.1 hval_lim).const_mul R
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hd0
      rw [dist_eq_norm, dist_eq_norm]
      set fk := TauCeti.W1p.value (uk k)
      set f0 := TauCeti.W1p.value (u_n n)
      have hle : ‖T fk - T f0‖ ≤ ‖R • (fk - f0)‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [Lp.coeFn_sub (T fk) (T f0), (hmem_ind fk).coeFn_toLp,
          (hmem_ind f0).coeFn_toLp, Lp.coeFn_smul R (fk - f0), Lp.coeFn_sub fk f0]
          with x h1 h2 h3 h4 h5
        rw [h1, Pi.sub_apply, h2, h3, ← sub_smul, norm_smul, h4, Pi.smul_apply, h5, Pi.sub_apply,
          norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hR.le, mul_comm R]
        exact mul_le_mul_of_nonneg_left (hind_bdd x) (abs_nonneg _)
      exact hle.trans_eq (by rw [norm_smul, Real.norm_of_nonneg hR.le])
    have hinner_k (k : ℕ) :
        ⟪TauCeti.W1p.gradient (uk k), T (TauCeti.W1p.value (uk k))⟫_ℝ =
        -((Module.finrank ℝ E : ℝ) / 2) * ‖TauCeti.W1p.value (uk k)‖ ^ 2 := by
      rw [L2.inner_def, setIntegral_top_eq, TauCeti.W1p.norm_value_ofTestFunctionₗ_top_sq (ψk k),
        ← integral_inner_gradient_smul_id_testFunction (ψk k)]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure E))
          (p := 2) (ψk k),
        TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) (ψk k),
        aeEq_of_aeEq_restrict_top (hmem_ind (TauCeti.W1p.value (uk k))).coeFn_toLp]
        with x hg hv hm
      rw [hg, hm, hv]; dsimp only [indId]
      by_cases hx : x ∈ closedBall (0 : E) R
      · rw [indicator_of_mem hx, id_eq]
      · have hgt : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
        have hψ0 : (ψk k : E → ℝ) x = 0 := by simp [ψk, hχ_zero n x hgt.le]
        rw [indicator_of_notMem hx, hψ0, smul_zero, zero_smul]
    have hinner_un : ⟪TauCeti.W1p.gradient (u_n n), T (TauCeti.W1p.value (u_n n))⟫_ℝ =
        ∫ y : E, ⟪TauCeti.W1p.gradient (u_n n) y,
          TauCeti.W1p.value (u_n n) y • y⟫_ℝ ∂volume := by
      rw [L2.inner_def, setIntegral_top_eq]
      refine integral_congr_ae ?_
      filter_upwards [aeEq_of_aeEq_restrict_top (hmem_ind (TauCeti.W1p.value (u_n n))).coeFn_toLp,
        ae_of_ae_restrict_top (TauCeti.W1p.value_contDiffSMul_ae (hχ_smooth n) (by linarith)
          (hχ_val_bdd n) (hχ_grad_bdd n) u)] with x hm hs
      rw [hm]; dsimp only [indId]
      by_cases hx : x ∈ closedBall (0 : E) R
      · rw [indicator_of_mem hx, id_eq]
      · have hgt : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
        rw [indicator_of_notMem hx, hs, hχ_zero n x hgt.le, zero_smul, smul_zero, zero_smul]
    rw [← hinner_un]
    exact tendsto_nhds_unique (hgrad_lim.inner htoLp_lim)
      (((hval_lim.norm.pow 2).const_mul _).congr fun k ↦ (hinner_k k).symm)
  have hv_dom : Integrable (fun y : E ↦ TauCeti.W1p.value u y ^ 2) volume :=
    (memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.value u))).norm.integrable_sq.congr
      (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hχ_lim (y : E) : Tendsto (fun n ↦ χ n y) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖y‖] with n hn
    symm; apply b.one_of_mem_closedBall
    have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn')]
    exact (inv_mul_le_iff₀ hn').2 (by linarith)
  have hgradχ_lim (y : E) : Tendsto (fun n ↦ ∇ (χ n) y) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖y‖] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hev : χ n =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (by linarith : ‖y‖ < (n : ℝ) + 1))] with z hz
      apply b.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn')]
      exact (inv_mul_le_iff₀ hn').2 (by linarith [mem_ball_zero_iff.1 hz])
    exact (hev.gradient_eq.trans (gradient_fun_const _ _)).symm
  have hRHS_lim : Tendsto (fun n ↦ -((Module.finrank ℝ E : ℝ) / 2) *
      ‖TauCeti.W1p.value (u_n n)‖ ^ 2) atTop
      (𝓝 (-((Module.finrank ℝ E : ℝ) / 2) * ‖TauCeti.W1p.value u‖ ^ 2)) := by
    have hsq_lim : Tendsto (fun n ↦ ∫ y : E, (χ n y * TauCeti.W1p.value u y) ^ 2 ∂volume)
        atTop (𝓝 (∫ y : E, TauCeti.W1p.value u y ^ 2 ∂volume)) :=
      tendsto_integral_of_dominated_convergence (fun y ↦ TauCeti.W1p.value u y ^ 2)
        (fun n ↦ (((hχ_smooth n).continuous.aestronglyMeasurable.mul
          (memLp_of_restrict_top (Lp.memLp _)).aestronglyMeasurable).pow 2))
        hv_dom
        (fun n ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
          have h1 : χ n y ^ 2 ≤ 1 := by nlinarith [hχ_nn n y, hχ_le1 n y]
          nlinarith [sq_nonneg (TauCeti.W1p.value u y)])
        (ae_of_all _ fun y ↦ by simpa using ((hχ_lim y).mul_const (TauCeti.W1p.value u y)).pow 2)
    have hnorm_eq (n : ℕ) : ‖TauCeti.W1p.value (u_n n)‖ ^ 2 =
        ∫ y : E, (χ n y * TauCeti.W1p.value u y) ^ 2 ∂volume := by
      rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, setIntegral_top_eq]
      exact integral_congr_ae ((ae_of_ae_restrict_top (TauCeti.W1p.value_contDiffSMul_ae
        (hχ_smooth n) (by linarith) (hχ_val_bdd n) (hχ_grad_bdd n) u)).mono
        fun y hy ↦ by dsimp only; rw [hy, smul_eq_mul])
    have hnorm_u : ‖TauCeti.W1p.value u‖ ^ 2 = ∫ y : E, TauCeti.W1p.value u y ^ 2 ∂volume := by
      rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, setIntegral_top_eq]
    simp_rw [hnorm_eq, hnorm_u]; exact hsq_lim.const_mul _
  have hχ_grad_mul_norm (n : ℕ) (y : E) : ‖∇ (χ n) y‖ * ‖y‖ ≤ 2 * C := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    by_cases hgt : 2 * ((n : ℝ) + 1) < ‖y‖
    · have hev : χ n =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z hz
        exact hχ_zero n z hz.le
      rw [hev.gradient_eq, gradient_fun_const, norm_zero, zero_mul]; linarith
    · push Not at hgt
      have hgn : ‖∇ (χ n) y‖ ≤ ((n : ℝ) + 1)⁻¹ * C := by
        rw [TauCeti.norm_gradient_eq_norm_fderiv]
        change ‖fderiv ℝ (fun z ↦ b (((n : ℝ) + 1)⁻¹ • z)) y‖ ≤ _
        rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
        exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.2 hn.le)
      exact (mul_le_mul hgn hgt (norm_nonneg y) (by positivity)).trans_eq (by field_simp [hn.ne'])
  have hg_dom : Integrable (fun y : E ↦
      ‖TauCeti.W1p.gradient u y‖ * (‖y‖ * |TauCeti.W1p.value u y|) +
        2 * C * TauCeti.W1p.value u y ^ 2) volume :=
    ((memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.gradient u))).norm.integrable_mul hu).add
      (hv_dom.const_mul (2 * C))
  have hLHS_lim : Tendsto (fun n ↦ ∫ y : E,
      ⟪TauCeti.W1p.gradient (u_n n) y, TauCeti.W1p.value (u_n n) y • y⟫_ℝ ∂volume) atTop
      (𝓝 (∫ y : E, ⟪TauCeti.W1p.gradient u y, TauCeti.W1p.value u y • y⟫_ℝ ∂volume)) := by
    have heq (n : ℕ) : ∫ y : E,
        ⟪TauCeti.W1p.gradient (u_n n) y, TauCeti.W1p.value (u_n n) y • y⟫_ℝ ∂volume =
        ∫ y : E, ⟪χ n y • TauCeti.W1p.gradient u y + TauCeti.W1p.value u y • ∇ (χ n) y,
          (χ n y * TauCeti.W1p.value u y) • y⟫_ℝ ∂volume :=
      integral_congr_ae (by
        filter_upwards [ae_of_ae_restrict_top (TauCeti.W1p.value_contDiffSMul_ae
            (hχ_smooth n) (by linarith) (hχ_val_bdd n) (hχ_grad_bdd n) u),
          ae_of_ae_restrict_top (TauCeti.W1p.gradient_contDiffSMul_ae
            (hχ_smooth n) (by linarith) (hχ_val_bdd n) (hχ_grad_bdd n) u)] with y hv hg
        rw [hv, hg, smul_eq_mul])
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hg_dom
      (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · exact (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        ((((hχ_smooth n).continuous.aestronglyMeasurable.smul
          (memLp_of_restrict_top (Lp.memLp _)).aestronglyMeasurable).add
          ((memLp_of_restrict_top (Lp.memLp _)).aestronglyMeasurable.smul
            (ContDiff.continuous_gradient (hχ_smooth n) (by simp)).aestronglyMeasurable)).prodMk
        ((((hχ_smooth n).continuous.aestronglyMeasurable.mul
          (memLp_of_restrict_top (Lp.memLp _)).aestronglyMeasurable)).smul
          continuous_id.aestronglyMeasurable))
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hχ_nn n y)]
        have h1 : χ n y * (χ n y * |TauCeti.W1p.value u y|) ≤ |TauCeti.W1p.value u y| := by
          have : χ n y * χ n y ≤ 1 := by nlinarith [hχ_nn n y, hχ_le1 n y]
          nlinarith [abs_nonneg (TauCeti.W1p.value u y)]
        have hcs := abs_real_inner_le_norm (TauCeti.W1p.gradient u y) y
        have hm := mul_le_mul h1 hcs (abs_nonneg _) (abs_nonneg _)
        linarith
      · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hχ_nn n y)]
        have hcs := (abs_real_inner_le_norm (∇ (χ n) y) y).trans (hχ_grad_mul_norm n y)
        have hsq : |TauCeti.W1p.value u y| * (χ n y * |TauCeti.W1p.value u y|) ≤
            TauCeti.W1p.value u y ^ 2 := by
          rw [← sq_abs]; nlinarith [hχ_nn n y, hχ_le1 n y, sq_nonneg |TauCeti.W1p.value u y|]
        have hm := mul_le_mul hsq hcs (abs_nonneg _) (sq_nonneg _)
        linarith
    · have h1 : Tendsto (fun n ↦ χ n y • TauCeti.W1p.gradient u y +
          TauCeti.W1p.value u y • ∇ (χ n) y) atTop (𝓝 (TauCeti.W1p.gradient u y)) := by
        simpa using ((hχ_lim y).smul_const (TauCeti.W1p.gradient u y)).add
          ((hgradχ_lim y).const_smul (TauCeti.W1p.value u y))
      exact h1.inner (by simpa using ((hχ_lim y).mul_const (TauCeti.W1p.value u y)).smul_const y)
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun n ↦ (htrunc_id n).symm)

private theorem memLp_norm_mul_abs_of_sq {w : TauCeti.W1p (volume : Measure E) ⊤ 2}
    (h : Integrable (fun y : E ↦ ‖y‖ ^ 2 * TauCeti.W1p.value w y ^ 2) volume) :
    MemLp (fun y : E ↦ ‖y‖ * |TauCeti.W1p.value w y|) 2 (volume : Measure E) :=
  (memLp_two_iff_integrable_sq
    (continuous_norm.aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable
        (memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.value w))).aestronglyMeasurable))).2
    (h.congr (ae_of_all _ fun y ↦ by dsimp only [Pi.mul_apply]; rw [mul_pow, sq_abs]))

private theorem memLp_norm_mul_abs_re (v : ConfinedW12 E) :
    MemLp (fun y : E ↦ ‖y‖ * |TauCeti.W1p.value (ConfinedW12.toComplexW12 v).re y|)
      2 (volume : Measure E) :=
  memLp_norm_mul_abs_of_sq (integrable_weight_sq_mul_re_sq v)

private theorem memLp_norm_mul_abs_im (v : ConfinedW12 E) :
    MemLp (fun y : E ↦ ‖y‖ * |TauCeti.W1p.value (ConfinedW12.toComplexW12 v).im y|)
      2 (volume : Measure E) :=
  memLp_norm_mul_abs_of_sq (integrable_weight_sq_mul_im_sq v)

/-- **General-dimension square-completion (factorization) identity**: for any finite-dimensional
real inner product space `E` and any `v : ConfinedW12 E`,
`harmonicOscillatorEnergyE v - (finrank ℝ E / 4) * ‖toLp v‖² =
  ∫ (‖∇(Re v) + (1/4)(Re v) y‖² + ‖∇(Im v) + (1/4)(Im v) y‖²) dy`. -/
theorem harmonicOscillatorEnergyE_sub_eq_integral (v : ConfinedW12 E) :
    harmonicOscillatorEnergyE v -
        ((Module.finrank ℝ E : ℝ) / 4) * ‖ConfinedW12.toLp v‖ ^ 2 =
      ∫ y : E,
        (‖ComplexW12.reGrad (ConfinedW12.toComplexW12 v) y +
            ((1 / 4 : ℝ) * TauCeti.W1p.value (ConfinedW12.toComplexW12 v).re y) • y‖ ^ 2 +
          ‖ComplexW12.imGrad (ConfinedW12.toComplexW12 v) y +
            ((1 / 4 : ℝ) * TauCeti.W1p.value (ConfinedW12.toComplexW12 v).im y) • y‖ ^ 2)
        ∂volume := by
  set u := ConfinedW12.toComplexW12 v
  have hcr : ∀ (w : TauCeti.W1p (volume : Measure E) ⊤ 2),
      MemLp (fun y : E ↦ ‖y‖ * |TauCeti.W1p.value w y|) 2 (volume : Measure E) →
      Integrable (fun y : E ↦ ⟪TauCeti.W1p.gradient w y, TauCeti.W1p.value w y • y⟫_ℝ) volume :=
    fun w hw ↦ by
      have hg : MemLp (TauCeti.W1p.gradient w : E → E) 2 (volume : Measure E) :=
        memLp_of_restrict_top (Lp.memLp _)
      have hws := memLp_value_smul_id_of_confined w hw
      exact (hg.norm.integrable_mul hws.norm).mono'
        ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          (hg.aestronglyMeasurable.prodMk hws.aestronglyMeasurable))
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
  have hcr1 := hcr u.re (memLp_norm_mul_abs_re v)
  have hcr2 := hcr u.im (memLp_norm_mul_abs_im v)
  have hibp1 := integral_inner_gradient_smul_id_w1p u.re (memLp_norm_mul_abs_re v)
  have hibp2 := integral_inner_gradient_smul_id_w1p u.im (memLp_norm_mul_abs_im v)
  have hnorm_toLp : ‖ConfinedW12.toLp v‖ ^ 2 =
      ‖TauCeti.W1p.value u.re‖ ^ 2 + ‖TauCeti.W1p.value u.im‖ ^ 2 := by
    rw [← ComplexW12.norm_toLp_sq u, ← Lp.integral_norm_sq_eq_norm_sq,
      ← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq]
    exact integral_congr_ae ((ConfinedW12.toLp_apply_ae v).mono fun x hx ↦ by
      dsimp only; rw [hx])
  have hmain_int : Integrable (fun y : E ↦
      ‖ComplexW12.reGrad u y‖ ^ 2 + ‖ComplexW12.imGrad u y‖ ^ 2 +
        (1 / 16 : ℝ) * (‖y‖ ^ 2 * (TauCeti.W1p.value u.re y ^ 2 +
          TauCeti.W1p.value u.im y ^ 2))) volume := by
    have hgrad_int : Integrable (fun y : E ↦
        ‖ComplexW12.reGrad u y‖ ^ 2 + ‖ComplexW12.imGrad u y‖ ^ 2) volume :=
      (memLp_of_restrict_top (Lp.memLp _)).norm.integrable_sq.add
        (memLp_of_restrict_top (Lp.memLp _)).norm.integrable_sq
    have hpot_int : Integrable (fun y : E ↦ (1 / 16 : ℝ) *
        (‖y‖ ^ 2 * (TauCeti.W1p.value u.re y ^ 2 + TauCeti.W1p.value u.im y ^ 2))) volume :=
      (((integrable_weight_sq_mul_re_sq v).add (integrable_weight_sq_mul_im_sq v)).const_mul
        (1 / 16 : ℝ)).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring)
    exact hgrad_int.add hpot_int
  have hcross_int : Integrable (fun y : E ↦
      (1 / 2 : ℝ) * (⟪TauCeti.W1p.gradient u.re y, TauCeti.W1p.value u.re y • y⟫_ℝ +
        ⟪TauCeti.W1p.gradient u.im y, TauCeti.W1p.value u.im y • y⟫_ℝ)) volume :=
    (hcr1.add hcr2).const_mul (1 / 2 : ℝ)
  have hpoint : ∀ y : E,
      ‖ComplexW12.reGrad u y + ((1 / 4 : ℝ) * TauCeti.W1p.value u.re y) • y‖ ^ 2 +
        ‖ComplexW12.imGrad u y + ((1 / 4 : ℝ) * TauCeti.W1p.value u.im y) • y‖ ^ 2 =
      (‖ComplexW12.reGrad u y‖ ^ 2 + ‖ComplexW12.imGrad u y‖ ^ 2 +
        (1 / 16 : ℝ) * (‖y‖ ^ 2 * (TauCeti.W1p.value u.re y ^ 2 +
          TauCeti.W1p.value u.im y ^ 2))) +
        (1 / 2 : ℝ) * (⟪TauCeti.W1p.gradient u.re y, TauCeti.W1p.value u.re y • y⟫_ℝ +
          ⟪TauCeti.W1p.gradient u.im y, TauCeti.W1p.value u.im y • y⟫_ℝ) := fun y ↦ by
    rw [norm_add_sq_real, norm_add_sq_real, ComplexW12.reGrad_apply, ComplexW12.imGrad_apply]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  simp_rw [hpoint]
  rw [integral_add hmain_int hcross_int, ← harmonicOscillatorEnergyE_eq_integral v,
    integral_const_mul, integral_add hcr1 hcr2, hibp1, hibp2, hnorm_toLp]
  ring

end GeneralConfinedOscillator

/-! ### Section 3: Planar Harmonic Oscillator Form and Diamagnetic Lower Bounds -/

section PlanarHarmonicOscillator

/-- The confined harmonic oscillator sesquilinear form
`q_HO(u, v) = ∫ (⟪∇ u, ∇ v⟫ + (1 / 16) ‖y‖² conj(u(y)) v(y)) dy` on
`ConfinedW12 (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] def harmonicOscillatorForm :
    ConfinedW12 (EuclideanSpace ℝ (Fin 2)) →L⋆[ℂ]
      ConfinedW12 (EuclideanSpace ℝ (Fin 2)) →L[ℂ] ℂ :=
  harmonicOscillatorFormE (EuclideanSpace ℝ (Fin 2))

/-- The harmonic oscillator quadratic energy
`E_HO(v) = ∫ (‖∇ v‖² + (1 / 16) ‖y‖² |v|²) dy` on
`ConfinedW12 (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] def harmonicOscillatorEnergy (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (harmonicOscillatorForm v v).re

theorem harmonicOscillatorForm_def :
    harmonicOscillatorForm = harmonicOscillatorFormE (EuclideanSpace ℝ (Fin 2)) := rfl

theorem harmonicOscillatorEnergy_def (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    harmonicOscillatorEnergy v = (harmonicOscillatorForm v v).re := rfl

theorem harmonicOscillatorForm_apply (u v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    harmonicOscillatorForm u v =
      magneticForm 0 (ConfinedW12.toComplexW12 u) (ConfinedW12.toComplexW12 v) +
        (1 / 16 : ℂ) * ⟪ConfinedW12.weightMul u, ConfinedW12.weightMul v⟫_ℂ :=
  harmonicOscillatorFormE_apply u v

theorem harmonicOscillatorForm_herm (u v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    conj (harmonicOscillatorForm u v) = harmonicOscillatorForm v u :=
  harmonicOscillatorFormE_herm u v

theorem harmonicOscillatorEnergy_eq (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    harmonicOscillatorEnergy v = magneticEnergy 0 (ConfinedW12.toComplexW12 v) +
      (1 / 16 : ℝ) * ‖ConfinedW12.weightMul v‖ ^ 2 := harmonicOscillatorEnergyE_eq v

@[simp] theorem harmonicOscillatorEnergy_nonneg (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ harmonicOscillatorEnergy v := harmonicOscillatorEnergyE_nonneg v

@[simp] theorem harmonicOscillatorForm_self (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    harmonicOscillatorForm v v = (harmonicOscillatorEnergy v : ℂ) := harmonicOscillatorFormE_self v

theorem harmonicOscillatorEnergy_eq_integral (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    harmonicOscillatorEnergy v = ∫ y : EuclideanSpace ℝ (Fin 2),
      (‖ComplexW12.reGrad (ConfinedW12.toComplexW12 v) y‖ ^ 2 +
        ‖ComplexW12.imGrad (ConfinedW12.toComplexW12 v) y‖ ^ 2 +
        (1 / 16 : ℝ) * (‖y‖ ^ 2 * (TauCeti.W1p.value (ConfinedW12.toComplexW12 v).re y ^ 2 +
          TauCeti.W1p.value (ConfinedW12.toComplexW12 v).im y ^ 2))) ∂volume :=
  harmonicOscillatorEnergyE_eq_integral v

/-- **Planar square-completion factorization identity**: for every `v : ConfinedW12 ℝ²`,
`E_HO(v) - (1 / 2) ‖v‖_{L²}²` equals
`∫ (‖∇(Re v) + (1/4)(Re v) y‖² + ‖∇(Im v) + (1/4)(Im v) y‖²) dy`. -/
theorem harmonicOscillatorEnergy_sub_half_eq_integral
    (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    harmonicOscillatorEnergy v - (1 / 2 : ℝ) * ‖ConfinedW12.toLp v‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        (‖ComplexW12.reGrad (ConfinedW12.toComplexW12 v) y +
            ((1 / 4 : ℝ) * TauCeti.W1p.value (ConfinedW12.toComplexW12 v).re y) • y‖ ^ 2 +
          ‖ComplexW12.imGrad (ConfinedW12.toComplexW12 v) y +
            ((1 / 4 : ℝ) * TauCeti.W1p.value (ConfinedW12.toComplexW12 v).im y) • y‖ ^ 2)
        ∂volume := by
  have h1 : harmonicOscillatorEnergy v - (1 / 2 : ℝ) * ‖ConfinedW12.toLp v‖ ^ 2 =
      harmonicOscillatorEnergyE v -
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 4) * ‖ConfinedW12.toLp v‖ ^ 2 := by
    rw [finrank_euclideanSpace_fin]; change harmonicOscillatorEnergyE v - _ = _; ring
  exact h1.trans (harmonicOscillatorEnergyE_sub_eq_integral v)

/-- **Sharp spectral lower bound** for the planar harmonic oscillator:
`(1 / 2) ‖v‖_{L²}² ≤ E_HO(v)` for all `v : ConfinedW12 ℝ²`. -/
theorem half_mul_norm_sq_le_harmonicOscillatorEnergy
    (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    (1 / 2 : ℝ) * ‖ConfinedW12.toLp v‖ ^ 2 ≤ harmonicOscillatorEnergy v := by
  have hnn : 0 ≤ harmonicOscillatorEnergy v - (1 / 2 : ℝ) * ‖ConfinedW12.toLp v‖ ^ 2 := by
    rw [harmonicOscillatorEnergy_sub_half_eq_integral v]
    exact integral_nonneg fun y ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Explicit coercivity estimate `(1 / 32) ‖v‖² ≤ E_HO(v)` on `ConfinedW12 ℝ²`. -/
theorem norm_sq_div_32_le_harmonicOscillatorEnergy (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    (1 / 32 : ℝ) * ‖v‖ ^ 2 ≤ harmonicOscillatorEnergy v := by
  have h1 := harmonicOscillatorEnergy_eq v
  have h2 := half_mul_norm_sq_le_harmonicOscillatorEnergy v
  have h3 := ConfinedW12.norm_sq_eq v
  have h4 := norm_complexW12_sq_eq_toLp_add_magneticEnergy_zero (ConfinedW12.toComplexW12 v)
  have h5 : ‖ConfinedW12.toLp v‖ ^ 2 = ‖ComplexW12.toLp (ConfinedW12.toComplexW12 v)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq]
    exact integral_congr_ae ((ConfinedW12.toLp_apply_ae v).mono fun x hx ↦ by dsimp only; rw [hx])
  have hm0 : 0 ≤ magneticEnergy 0 (ConfinedW12.toComplexW12 v) := by
    rw [magneticEnergy_def]; exact integral_nonneg fun y ↦ magneticGradNormSq_nonneg _ _ _
  nlinarith [sq_nonneg ‖ConfinedW12.weightMul v‖, sq_nonneg ‖ConfinedW12.toLp v‖]

/-- `harmonicOscillatorForm` is coercive on `ConfinedW12 (EuclideanSpace ℝ (Fin 2))`. -/
theorem isSesqCoercive_harmonicOscillatorForm : harmonicOscillatorForm.IsSesqCoercive :=
  ⟨1 / 32, by positivity, fun v ↦ by
    simpa only [RCLike.re_to_complex, ← harmonicOscillatorEnergy_def] using
      norm_sq_div_32_le_harmonicOscillatorEnergy v⟩

private theorem harmonicOscillatorEnergyE_absConfinedW12_le_magneticEnergy_add_potential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A : E → E} {M : ℝ}
    (hAm : AEStronglyMeasurable A ((volume : Measure E).restrict (⊤ : Opens E)))
    (hAb : ∀ x, ‖A x‖ ≤ M) (v : ConfinedW12 E) :
    harmonicOscillatorEnergyE (absConfinedW12 v) ≤
      magneticEnergy A (ConfinedW12.toComplexW12 v) +
        (1 / 16 : ℝ) * ‖ConfinedW12.weightMul v‖ ^ 2 := by
  rw [harmonicOscillatorEnergyE_eq, norm_weightMul_absConfinedW12, toComplexW12_absConfinedW12,
    magneticEnergy_zero_ofRealW1p (μ := (volume : Measure E)) (Ω := (⊤ : Opens E))]
  have hdiam := diamagnetic_integral A (ConfinedW12.toComplexW12 v)
    (integrable_magneticGradNormSq hAm hAb (ConfinedW12.toComplexW12 v))
  linarith

/-- **Diamagnetic harmonic-oscillator comparison**: for any bounded measurable magnetic potential
`A : ℝ² → ℝ²` and `v : ConfinedW12 ℝ²`,
`E_HO(|v|) ≤ ∫ ‖(∇ - i A) v‖² + (1 / 16) ‖y v‖²`. -/
theorem harmonicOscillatorEnergy_absConfinedW12_le_magneticEnergy_add_potential
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hAm : AEStronglyMeasurable A
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict ⊤))
    (hAb : ∀ x, ‖A x‖ ≤ M) (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    harmonicOscillatorEnergy (absConfinedW12 v) ≤
      magneticEnergy A (ConfinedW12.toComplexW12 v) +
        (1 / 16 : ℝ) * ‖ConfinedW12.weightMul v‖ ^ 2 :=
  harmonicOscillatorEnergyE_absConfinedW12_le_magneticEnergy_add_potential hAm hAb v

/-- **Magnetic diamagnetic lower bound `≥ 1 / 2`**: for any bounded measurable magnetic potential
`A : ℝ² → ℝ²` and `v : ConfinedW12 ℝ²`,
`(1 / 2) ‖v‖_{L²}² ≤ E_HO(|v|) ≤ ∫ ‖(∇ - i A) v‖² + (1 / 16) ‖y v‖²`. -/
theorem half_mul_norm_sq_le_magneticEnergy_add_potential
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hAm : AEStronglyMeasurable A
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict ⊤))
    (hAb : ∀ x, ‖A x‖ ≤ M) (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    (1 / 2 : ℝ) * ‖ConfinedW12.toLp v‖ ^ 2 ≤ harmonicOscillatorEnergy (absConfinedW12 v) ∧
      harmonicOscillatorEnergy (absConfinedW12 v) ≤
        magneticEnergy A (ConfinedW12.toComplexW12 v) +
          (1 / 16 : ℝ) * ‖ConfinedW12.weightMul v‖ ^ 2 := by
  refine ⟨?_, harmonicOscillatorEnergy_absConfinedW12_le_magneticEnergy_add_potential hAm hAb v⟩
  simpa [norm_toLp_absConfinedW12] using
    half_mul_norm_sq_le_harmonicOscillatorEnergy (absConfinedW12 v)

/-! ### Section 4: Gaussian Ground State and Exact Minimizer Uniqueness -/

private def gsFun (y : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (-‖y‖ ^ 2 / 8)

private theorem contDiff_gsFun : ContDiff ℝ ∞ gsFun :=
  (((contDiff_norm_sq ℝ).neg.div_const 8).exp)

private theorem gradient_exp_mul_norm_sq (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (a * ‖x‖ ^ 2)) y =
      ((2 * a) * Real.exp (a * ‖y‖ ^ 2)) • y := by
  have hns : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) (2 • innerSL ℝ y) y := by
    simpa [fderiv_norm_sq_apply] using
      ((contDiff_norm_sq (n := 1) ℝ).differentiable one_ne_zero y).hasFDerivAt
  have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (a * ‖x‖ ^ 2))
      (innerSL ℝ (((2 * a) * Real.exp (a * ‖y‖ ^ 2)) • y)) y := by
    refine ((hns.const_mul a).exp).congr_fderiv ?_
    ext z; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring
  rw [gradient, hfd.fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_apply _

private theorem gradient_gsFun (y : EuclideanSpace ℝ (Fin 2)) :
    ∇ gsFun y = (-(1 / 4 : ℝ) * gsFun y) • y := by
  have hfun : gsFun = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2) :=
    funext fun x ↦ by simp only [gsFun]; congr 1; ring
  rw [hfun, gradient_exp_mul_norm_sq]; congr 1; ring

private theorem integrable_rexp_neg_mul_sq_norm_plane {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-b * ‖y‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin 2)) (b := (b : ℂ)) (by simpa using hb) 0 0
  refine hc.norm.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [Complex.norm_exp]; congr 1
  have hexp : -(b : ℂ) * (‖y‖ : ℂ) ^ 2 +
      0 * (⟪(0 : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ : ℂ) =
      ((-b * ‖y‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.ofReal_re]

private theorem integrable_gsFun_sq :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ gsFun y ^ 2) volume :=
  (integrable_rexp_neg_mul_sq_norm_plane (b := 1 / 4) (by positivity)).congr
    (ae_of_all _ fun y ↦ by dsimp only; simp only [gsFun, sq, ← Real.exp_add]; congr 1; ring)

private theorem integrable_norm_sq_mul_gsFun_sq :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 * gsFun y ^ 2) volume := by
  refine ((integrable_rexp_neg_mul_sq_norm_plane (b := 1 / 8) (by positivity)).const_mul 8).mono'
    ((continuous_norm.pow 2).mul (contDiff_gsFun.continuous.pow 2)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hlin : (1 / 8 : ℝ) * ‖y‖ ^ 2 ≤ Real.exp ((1 / 8 : ℝ) * ‖y‖ ^ 2) := by
    linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * ‖y‖ ^ 2)]
  have hsq : gsFun y ^ 2 = Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
    simp only [gsFun, sq, ← Real.exp_add]; congr 1; ring
  have hprod : Real.exp ((1 / 8 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) =
      Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-(1 / 4 : ℝ) * ‖y‖ ^ 2)).le
  rw [hsq]; rw [hprod] at hmul; linarith

private theorem memLp_gsFun :
    MemLp gsFun 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) := by
  rw [Opens.coe_top, Measure.restrict_univ]
  exact (memLp_two_iff_integrable_sq contDiff_gsFun.continuous.aestronglyMeasurable).2
    integrable_gsFun_sq

private theorem memLp_gradient_gsFun :
    MemLp (∇ gsFun) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) := by
  rw [Opens.coe_top, Measure.restrict_univ]
  have hcont : Continuous (∇ gsFun) := by
    rw [show (∇ gsFun) = fun y ↦ (-(1 / 4 : ℝ) * gsFun y) • y from funext gradient_gsFun]
    exact (continuous_const.mul contDiff_gsFun.continuous).smul continuous_id
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
  refine (integrable_norm_sq_mul_gsFun_sq.const_mul (1 / 16 : ℝ)).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [gradient_gsFun, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

private def gsW1p : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 :=
  TauCeti.W1p.mk (memLp_gsFun.toLp gsFun) (memLp_gradient_gsFun.toLp (∇ gsFun)) <| by
    have hcl : TauCeti.HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ gsFun
        (fun y ↦ innerSL ℝ (∇ gsFun y)) :=
      TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (contDiff_gsFun.of_le (by simp)).contDiffOn
    exact (hcl.congr_ae memLp_gsFun.coeFn_toLp.symm).congr_ae_deriv
      (memLp_gradient_gsFun.coeFn_toLp.symm.mono fun y hy ↦ by dsimp only; rw [hy])

private theorem gsW1p_value_ae :
    (TauCeti.W1p.value gsW1p : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] gsFun :=
  aeEq_of_aeEq_restrict_top (by rw [gsW1p, TauCeti.W1p.value_mk]; exact memLp_gsFun.coeFn_toLp)

private theorem gsW1p_gradient_ae :
    (TauCeti.W1p.gradient gsW1p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume] ∇ gsFun :=
  aeEq_of_aeEq_restrict_top (by
    rw [gsW1p, TauCeti.W1p.gradient_mk]; exact memLp_gradient_gsFun.coeFn_toLp)

private theorem memLp_gsWeight :
    MemLp (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ : ℂ) * ((gsFun y : ℝ) : ℂ)) 2 volume := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (‖y‖ : ℂ) * ((gsFun y : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_norm).mul
      (Complex.continuous_ofReal.comp contDiff_gsFun.continuous)
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
    (integrable_norm_sq_mul_gsFun_sq.congr (ae_of_all _ fun y ↦ by
      dsimp only; simp [Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]))

/-- The canonical Gaussian ground state `y ↦ exp (-‖y‖² / 8)` of the planar harmonic
oscillator in `ConfinedW12 (EuclideanSpace ℝ (Fin 2))`. -/
def harmonicOscillatorGroundState : ConfinedW12 (EuclideanSpace ℝ (Fin 2)) :=
  ⟨WithLp.toLp 2 (ComplexW12.ofRealW1p gsW1p, memLp_gsWeight.toLp _), by
    rw [mem_confinedW12Submodule_iff]
    filter_upwards [memLp_gsWeight.coeFn_toLp, toLp_ofRealW1p_ae gsW1p, gsW1p_value_ae]
      with y h1 h2 h3
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]; rw [h1, h2, h3]⟩

private theorem toComplexW12_harmonicOscillatorGroundState :
    ConfinedW12.toComplexW12 harmonicOscillatorGroundState = ComplexW12.ofRealW1p gsW1p := by
  rw [ConfinedW12.toComplexW12_apply, harmonicOscillatorGroundState, WithLp.toLp_fst]

/-- Pointwise almost-everywhere evaluation of `ConfinedW12.toLp harmonicOscillatorGroundState`. -/
theorem coeFn_toLp_harmonicOscillatorGroundState :
    (ConfinedW12.toLp harmonicOscillatorGroundState :
      EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun y ↦ ((Real.exp (-‖y‖ ^ 2 / 8) : ℝ) : ℂ) := by
  filter_upwards [ConfinedW12.toLp_apply_ae harmonicOscillatorGroundState,
    toLp_ofRealW1p_ae gsW1p, gsW1p_value_ae] with y h1 h2 h3
  rw [h1, toComplexW12_harmonicOscillatorGroundState, h2, h3, gsFun]

/-- The squared `L²` norm of `harmonicOscillatorGroundState` is `4 π`. -/
theorem norm_toLp_harmonicOscillatorGroundState_sq :
    ‖ConfinedW12.toLp harmonicOscillatorGroundState‖ ^ 2 = 4 * Real.pi := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hcongr : ∫ y : EuclideanSpace ℝ (Fin 2),
        ‖ConfinedW12.toLp harmonicOscillatorGroundState y‖ ^ 2 ∂volume =
      ∫ y : EuclideanSpace ℝ (Fin 2), Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) ∂volume :=
    integral_congr_ae (coeFn_toLp_harmonicOscillatorGroundState.mono fun y hy ↦ by
      dsimp only
      rw [hy, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
      congr 1; ring)
  rw [hcongr, GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin 2)) (by positivity : (0 : ℝ) < 1 / 4), finrank_euclideanSpace_fin]
  norm_num; ring

theorem toLp_harmonicOscillatorGroundState_ne_zero :
    ConfinedW12.toLp harmonicOscillatorGroundState ≠ 0 := fun h0 ↦ by
  have hsq := norm_toLp_harmonicOscillatorGroundState_sq
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; linarith [Real.pi_pos]

theorem harmonicOscillatorGroundState_ne_zero : harmonicOscillatorGroundState ≠ 0 := fun h0 ↦
  toLp_harmonicOscillatorGroundState_ne_zero (by rw [h0, ContinuousLinearMap.map_zero])

/-- The Gaussian ground state achieves the sharp lower bound
`E_HO(φ₀) = (1 / 2) ‖φ₀‖_{L²}²`. -/
theorem harmonicOscillatorEnergy_groundState :
    harmonicOscillatorEnergy harmonicOscillatorGroundState =
      (1 / 2 : ℝ) * ‖ConfinedW12.toLp harmonicOscillatorGroundState‖ ^ 2 := by
  suffices h0 : harmonicOscillatorEnergy harmonicOscillatorGroundState -
      (1 / 2 : ℝ) * ‖ConfinedW12.toLp harmonicOscillatorGroundState‖ ^ 2 = 0 by linarith
  rw [harmonicOscillatorEnergy_sub_half_eq_integral]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [gsW1p_gradient_ae, gsW1p_value_ae,
    aeEq_of_aeEq_restrict_top (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict ⊤)),
    aeEq_of_aeEq_restrict_top (Lp.coeFn_zero ℝ 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict ⊤))] with y hg hv hgz hvz
  change ‖ComplexW12.reGrad (ConfinedW12.toComplexW12 harmonicOscillatorGroundState) y +
      ((1 / 4 : ℝ) *
        TauCeti.W1p.value (ConfinedW12.toComplexW12 harmonicOscillatorGroundState).re y) • y‖ ^ 2 +
    ‖ComplexW12.imGrad (ConfinedW12.toComplexW12 harmonicOscillatorGroundState) y +
      ((1 / 4 : ℝ) *
        TauCeti.W1p.value (ConfinedW12.toComplexW12 harmonicOscillatorGroundState).im y) • y‖ ^ 2 =
    0
  rw [toComplexW12_harmonicOscillatorGroundState]
  simp only [ComplexW12.reGrad_apply, ComplexW12.imGrad_apply, ComplexW12.re_ofRealW1p,
    ComplexW12.im_ofRealW1p]
  rw [w1p_gradient_zero, w1p_value_zero, hg, hv, hgz, hvz, Pi.zero_apply, Pi.zero_apply,
    gradient_gsFun]
  have hsum : (-(1 / 4 : ℝ) * gsFun y) • y + ((1 / 4 : ℝ) * gsFun y) • y = 0 := by
    rw [← add_smul]; simp
  rw [hsum]; simp

/-- Auxiliary constancy lemma: a real Sobolev function `w ∈ W^{1,2}(ℝ²)` satisfying
`∇ w(y) + (1 / 4) w(y) y = 0` almost everywhere is a real scalar multiple of `gsFun`. -/
private theorem exists_real_eq_mul_gsFun_of_gradient_add_quarter_smul_eq_zero
    (w : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2)
    (hw : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume,
      TauCeti.W1p.gradient w y + ((1 / 4 : ℝ) * TauCeti.W1p.value w y) • y = 0) :
    ∃ c : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume,
      TauCeti.W1p.value w y = c * gsFun y := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.exp ((1 / 8 : ℝ) * ‖y‖ ^ 2)
  have hψ_smooth : ContDiff ℝ ∞ ψ := (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
  have hψ_grad (y : EuclideanSpace ℝ (Fin 2)) : ∇ ψ y = ((1 / 4 : ℝ) * ψ y) • y := by
    rw [show ψ = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp ((1 / 8 : ℝ) * ‖x‖ ^ 2) from rfl,
      gradient_exp_mul_norm_sq]; congr 1; ring
  have hball_const (n : ℕ) :
      ∃ c : ℝ, ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (ball (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1)),
        TauCeti.W1p.value w y = c * gsFun y := by
    let R : ℝ := (n : ℝ) + 1
    have hR0 : 0 ≤ R := by dsimp only [R]; positivity
    let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 R, isOpen_ball⟩
    let M : ℝ := (1 + R) * Real.exp ((1 / 8 : ℝ) * R ^ 2)
    have hM0 : 0 ≤ M := by positivity
    have hψ_le : ∀ y ∈ (B : Set (EuclideanSpace ℝ (Fin 2))),
        ψ y ≤ Real.exp ((1 / 8 : ℝ) * R ^ 2) := fun y hy ↦ by
      have hyR : ‖y‖ ≤ R := (mem_ball_zero_iff.1 hy).le
      exact Real.exp_le_exp.2 (by nlinarith [norm_nonneg y])
    have hval_bdd : ∀ y ∈ (B : Set (EuclideanSpace ℝ (Fin 2))), |ψ y| ≤ M := fun y hy ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact (hψ_le y hy).trans (by dsimp only [M]; nlinarith [Real.exp_pos ((1 / 8 : ℝ) * R ^ 2)])
    have hgrad_bdd : ∀ y ∈ (B : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ ψ y‖ ≤ M := fun y hy ↦ by
      have hyR : ‖y‖ ≤ R := (mem_ball_zero_iff.1 hy).le
      rw [hψ_grad, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 / 4 : ℝ) * ψ y)]
      dsimp only [M]; nlinarith [hψ_le y hy, Real.exp_pos ((1 / 8 : ℝ) * R ^ 2), norm_nonneg y]
    let wB := TauCeti.W1p.restrictL (le_top : B ≤ ⊤) w
    let gB := TauCeti.W1p.contDiffSMul ψ hψ_smooth hM0 hval_bdd hgrad_bdd wB
    have hgrad_zero : TauCeti.W1p.gradient gB = 0 := Lp.ext (by
      filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae hψ_smooth hM0 hval_bdd hgrad_bdd wB,
        TauCeti.W1p.gradient_restrictL_ae (le_top : B ≤ ⊤) w,
        TauCeti.W1p.value_restrictL_ae (le_top : B ≤ ⊤) w,
        Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict B),
        ae_restrict_of_ae hw] with y h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, Pi.zero_apply, hψ_grad, eq_neg_of_add_eq_zero_left h5, smul_neg,
        smul_smul, smul_smul, show ψ y * ((1 / 4 : ℝ) * TauCeti.W1p.value w y) =
          TauCeti.W1p.value w y * ((1 / 4 : ℝ) * ψ y) by ring, neg_add_cancel])
    obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) R).isPreconnected hgrad_zero
    refine ⟨c, ?_⟩
    filter_upwards [hc, TauCeti.W1p.value_contDiffSMul_ae hψ_smooth hM0 hval_bdd hgrad_bdd wB,
      TauCeti.W1p.value_restrictL_ae (le_top : B ≤ ⊤) w] with y h1 h2 h3
    have hprod : ψ y * TauCeti.W1p.value w y = c := by
      simpa [smul_eq_mul] using (by rw [← h3, ← h2, h1] : ψ y • TauCeti.W1p.value w y = c)
    have hinv : gsFun y * ψ y = 1 := by
      simp only [gsFun, ψ, ← Real.exp_add]
      rw [show -‖y‖ ^ 2 / 8 + (1 / 8 : ℝ) * ‖y‖ ^ 2 = 0 by ring, Real.exp_zero]
    calc TauCeti.W1p.value w y = (gsFun y * ψ y) * TauCeti.W1p.value w y := by rw [hinv, one_mul]
      _ = gsFun y * (ψ y * TauCeti.W1p.value w y) := by ring
      _ = c * gsFun y := by rw [hprod]; ring
  choose cn hcn using hball_const
  have hcn_eq (n : ℕ) : cn n = cn 0 := by
    have h0 : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (ball 0 1),
        TauCeti.W1p.value w y = cn 0 * gsFun y := by simpa using hcn 0
    have hn : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (ball 0 1),
        TauCeti.W1p.value w y = cn n * gsFun y :=
      ae_restrict_of_ae_restrict_of_subset
        (Metric.ball_subset_ball (by linarith [Nat.cast_nonneg (α := ℝ) n])) (hcn n)
    have : (ae ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))).NeBot :=
      ae_neBot.2 fun h0m ↦
        (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
          (by simpa [Measure.restrict_apply_univ] using congrArg (fun ν ↦ ν univ) h0m)
    obtain ⟨y, hy0, hyn⟩ := (h0.and hn).exists
    exact mul_right_cancel₀ (Real.exp_pos _).ne' (hyn.symm.trans hy0)
  refine ⟨cn 0, ?_⟩
  have hall : ∀ n : ℕ, ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume,
      y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1) →
        TauCeti.W1p.value w y = cn 0 * gsFun y := fun n ↦
    ((ae_restrict_iff' measurableSet_ball).1 (hcn n)).mono fun y hy hmem ↦
      (hy hmem).trans (by rw [hcn_eq n])
  filter_upwards [ae_all_iff.2 hall] with y hy
  obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
  exact hy n (mem_ball_zero_iff.2 (by linarith))

/-- **Exact uniqueness of minimizers for the planar harmonic oscillator**:
`E_HO(v) = (1 / 2) ‖v‖_{L²}²` if and only if `v` is a complex scalar multiple of the Gaussian
ground state `harmonicOscillatorGroundState`. -/
theorem harmonicOscillatorEnergy_eq_half_iff
    (v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :
    harmonicOscillatorEnergy v = (1 / 2 : ℝ) * ‖ConfinedW12.toLp v‖ ^ 2 ↔
      ∃ c : ℂ, v = c • harmonicOscillatorGroundState := by
  constructor
  · intro heq
    set u := ConfinedW12.toComplexW12 v
    let rVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ ComplexW12.reGrad u y + ((1 / 4 : ℝ) * TauCeti.W1p.value u.re y) • y
    let iVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ ComplexW12.imGrad u y + ((1 / 4 : ℝ) * TauCeti.W1p.value u.im y) • y
    have hint_zero : ∫ y, (‖rVec y‖ ^ 2 + ‖iVec y‖ ^ 2) ∂volume = 0 := by
      rw [← harmonicOscillatorEnergy_sub_half_eq_integral v, heq, sub_self]
    have hre : MemLp rVec 2 volume := (memLp_of_restrict_top (Lp.memLp _)).add
      (((memLp_value_smul_id_of_confined u.re (memLp_norm_mul_abs_re v)).const_smul
        (1 / 4 : ℝ)).ae_eq (ae_of_all _ fun y ↦ by dsimp only [Pi.smul_apply]; rw [smul_smul]))
    have him : MemLp iVec 2 volume := (memLp_of_restrict_top (Lp.memLp _)).add
      (((memLp_value_smul_id_of_confined u.im (memLp_norm_mul_abs_im v)).const_smul
        (1 / 4 : ℝ)).ae_eq (ae_of_all _ fun y ↦ by dsimp only [Pi.smul_apply]; rw [smul_smul]))
    have hint_int : Integrable (fun y ↦ ‖rVec y‖ ^ 2 + ‖iVec y‖ ^ 2) volume :=
      hre.norm.integrable_sq.add him.norm.integrable_sq
    have hae_zero := (integral_eq_zero_iff_of_nonneg
      (fun y ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hint_int).1 hint_zero
    have hre_zero : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume,
        TauCeti.W1p.gradient u.re y + ((1 / 4 : ℝ) * TauCeti.W1p.value u.re y) • y = 0 :=
      hae_zero.mono fun y hy ↦ by
        rw [Pi.zero_apply] at hy
        have hr0 : rVec y = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by
          nlinarith [sq_nonneg ‖rVec y‖, sq_nonneg ‖iVec y‖]))
        dsimp only [rVec] at hr0; rwa [ComplexW12.reGrad_apply] at hr0
    have him_zero : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume,
        TauCeti.W1p.gradient u.im y + ((1 / 4 : ℝ) * TauCeti.W1p.value u.im y) • y = 0 :=
      hae_zero.mono fun y hy ↦ by
        rw [Pi.zero_apply] at hy
        have hi0 : iVec y = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by
          nlinarith [sq_nonneg ‖rVec y‖, sq_nonneg ‖iVec y‖]))
        dsimp only [iVec] at hi0; rwa [ComplexW12.imGrad_apply] at hi0
    obtain ⟨a, ha⟩ :=
      exists_real_eq_mul_gsFun_of_gradient_add_quarter_smul_eq_zero u.re hre_zero
    obtain ⟨b, hb⟩ :=
      exists_real_eq_mul_gsFun_of_gradient_add_quarter_smul_eq_zero u.im him_zero
    exact ⟨(a : ℂ) + (b : ℂ) * Complex.I,
      eq_smul_of_re_im_ae_eq (f := gsFun) coeFn_toLp_harmonicOscillatorGroundState ha hb⟩
  · rintro ⟨c, rfl⟩
    have h1 : harmonicOscillatorEnergy (c • harmonicOscillatorGroundState) =
        ‖c‖ ^ 2 * harmonicOscillatorEnergy harmonicOscillatorGroundState :=
      harmonicOscillatorEnergyE_smul c harmonicOscillatorGroundState
    have h2 := norm_toLp_smul_sq c harmonicOscillatorGroundState
    rw [h1, h2, harmonicOscillatorEnergy_groundState]; ring

/-- **Positive real ground-state rigidity**: if a nonzero `v : ConfinedW12 ℝ²` has a.e.
nonnegative real `L²` representative and achieves `E_HO(v) = (1 / 2) ‖v‖_{L²}²`, then
`v = (c : ℂ) • harmonicOscillatorGroundState` for a strictly positive real constant `c > 0`. -/
theorem exists_pos_eq_smul_groundState_of_energy_eq_half
    {v : ConfinedW12 (EuclideanSpace ℝ (Fin 2))} (hv : v ≠ 0)
    (heq : harmonicOscillatorEnergy v = (1 / 2 : ℝ) * ‖ConfinedW12.toLp v‖ ^ 2)
    (hreal : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume,
      0 ≤ (ConfinedW12.toLp v y).re ∧ (ConfinedW12.toLp v y).im = 0) :
    ∃ c : ℝ, 0 < c ∧ v = (c : ℂ) • harmonicOscillatorGroundState ∧
      (ConfinedW12.toLp v : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
        fun y ↦ ((c * Real.exp (-‖y‖ ^ 2 / 8) : ℝ) : ℂ) := by
  obtain ⟨z, rfl⟩ := (harmonicOscillatorEnergy_eq_half_iff v).1 heq
  have hz_ne : z ≠ 0 := fun h0 ↦ hv (by rw [h0, zero_smul])
  have : (ae (volume : Measure (EuclideanSpace ℝ (Fin 2)))).NeBot :=
    ae_neBot.2 fun h0 ↦
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne' (by simp [h0])
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume,
      0 ≤ (z * ((Real.exp (-‖y‖ ^ 2 / 8) : ℝ) : ℂ)).re ∧
        (z * ((Real.exp (-‖y‖ ^ 2 / 8) : ℝ) : ℂ)).im = 0 := by
    filter_upwards [hreal,
      Lp.coeFn_smul z (ConfinedW12.toLp harmonicOscillatorGroundState),
      coeFn_toLp_harmonicOscillatorGroundState] with y h1 h2 h3
    rw [ContinuousLinearMap.map_smul] at h1
    rwa [h2, Pi.smul_apply, smul_eq_mul, h3] at h1
  obtain ⟨y, hre, him⟩ := hae.exists
  have hexp : 0 < Real.exp (-‖y‖ ^ 2 / 8) := Real.exp_pos _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.mul_im, zero_add] at hre him
  have hzim : z.im = 0 := (mul_eq_zero.1 him).resolve_right hexp.ne'
  let r : ℝ := z.re
  have hr_pos : 0 < r := lt_of_le_of_ne (nonneg_of_mul_nonneg_left hre hexp) fun h0 ↦
    hz_ne (Complex.ext h0.symm hzim)
  have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [hzim])
  refine ⟨r, hr_pos, by rw [hz_eq], ?_⟩
  rw [ContinuousLinearMap.map_smul, hz_eq]
  filter_upwards [Lp.coeFn_smul (r : ℂ) (ConfinedW12.toLp harmonicOscillatorGroundState),
    coeFn_toLp_harmonicOscillatorGroundState] with x h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Complex.ofReal_mul]

/-- Specialization of `exists_pos_eq_smul_groundState_of_energy_eq_half` to `absConfinedW12 u`. -/
theorem exists_pos_eq_smul_groundState_of_absConfinedW12_energy_eq_half
    {u : ConfinedW12 (EuclideanSpace ℝ (Fin 2))} (hu : u ≠ 0)
    (heq : harmonicOscillatorEnergy (absConfinedW12 u) =
      (1 / 2 : ℝ) * ‖ConfinedW12.toLp u‖ ^ 2) :
    ∃ c : ℝ, 0 < c ∧ absConfinedW12 u = (c : ℂ) • harmonicOscillatorGroundState ∧
      (ConfinedW12.toLp (absConfinedW12 u) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
        fun y ↦ ((c * Real.exp (-‖y‖ ^ 2 / 8) : ℝ) : ℂ) := by
  have habs_ne : absConfinedW12 u ≠ 0 := fun h0 ↦
    hu (ConfinedW12.toLp_injective (by
      have hnorm : ‖ConfinedW12.toLp u‖ = 0 := by
        rw [← norm_toLp_absConfinedW12 u, h0, ContinuousLinearMap.map_zero, norm_zero]
      rw [norm_eq_zero.1 hnorm, ContinuousLinearMap.map_zero]))
  refine exists_pos_eq_smul_groundState_of_energy_eq_half habs_ne
    (by simpa [norm_toLp_absConfinedW12] using heq) ?_
  filter_upwards [coeFn_toLp_absConfinedW12 u] with y hy
  rw [hy]; exact ⟨norm_nonneg _, Complex.ofReal_im _⟩

/-! ### Section 5: Connection to the Kato Form Operator -/

/-- The self-adjoint Kato operator associated with `harmonicOscillatorForm` on `L²(ℝ², ℂ)`. -/
@[expose] def harmonicOscillatorOperator :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  formOperator (ConfinedW12.toLp (E := EuclideanSpace ℝ (Fin 2))) harmonicOscillatorForm
    ConfinedW12.toLp_injective ConfinedW12.denseRange_toLp

theorem harmonicOscillatorOperator_def :
    harmonicOscillatorOperator = formOperator (ConfinedW12.toLp (E := EuclideanSpace ℝ (Fin 2)))
      harmonicOscillatorForm ConfinedW12.toLp_injective ConfinedW12.denseRange_toLp := rfl

private theorem harmonicOscillatorForm_shift_coercive :
    ∃ α > 0, ∀ v : ConfinedW12 (EuclideanSpace ℝ (Fin 2)),
      α * ‖v‖ ^ 2 ≤ (harmonicOscillatorForm v v).re + ‖ConfinedW12.toLp v‖ ^ 2 :=
  ⟨1 / 32, by positivity, fun v ↦
    (norm_sq_div_32_le_harmonicOscillatorEnergy v).trans (le_add_of_nonneg_right (sq_nonneg _))⟩

/-- `harmonicOscillatorOperator` is self-adjoint on `L²(ℝ², ℂ)`. -/
theorem isSelfAdjoint_harmonicOscillatorOperator : IsSelfAdjoint harmonicOscillatorOperator :=
  isSelfAdjoint_formOperator (ι := ConfinedW12.toLp (E := EuclideanSpace ℝ (Fin 2)))
    (q := harmonicOscillatorForm) ConfinedW12.toLp_injective ConfinedW12.denseRange_toLp
    harmonicOscillatorForm_herm harmonicOscillatorEnergy_nonneg
    harmonicOscillatorForm_shift_coercive

/-- `harmonicOscillatorOperator` has compact resolvent on `L²(ℝ², ℂ)`. -/
theorem hasCompactResolvent_harmonicOscillatorOperator :
    harmonicOscillatorOperator.HasCompactResolvent :=
  hasCompactResolvent_formOperator (ι := ConfinedW12.toLp (E := EuclideanSpace ℝ (Fin 2)))
    (q := harmonicOscillatorForm) ConfinedW12.toLp_injective ConfinedW12.denseRange_toLp
    ConfinedW12.isCompactOperator_toLp harmonicOscillatorForm_herm
    harmonicOscillatorEnergy_nonneg harmonicOscillatorForm_shift_coercive

/-- The variational ground-state energy of `harmonicOscillatorForm` equals `1 / 2`. -/
theorem formGroundState_harmonicOscillatorForm :
    formGroundState (ConfinedW12.toLp (E := EuclideanSpace ℝ (Fin 2)))
      harmonicOscillatorForm = 1 / 2 := by
  let ι := ConfinedW12.toLp (E := EuclideanSpace ℝ (Fin 2))
  refine le_antisymm ?_ (le_formGroundState_of_forall_mul_le (ι := ι) (q := harmonicOscillatorForm)
    ⟨harmonicOscillatorGroundState, toLp_harmonicOscillatorGroundState_ne_zero⟩
    half_mul_norm_sq_le_harmonicOscillatorEnergy)
  have hle := formGroundState_le_rayleigh (ι := ι) (q := harmonicOscillatorForm)
    harmonicOscillatorEnergy_nonneg toLp_harmonicOscillatorGroundState_ne_zero
  have hpos : 0 < ‖ι harmonicOscillatorGroundState‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 toLp_harmonicOscillatorGroundState_ne_zero)
  rw [← harmonicOscillatorEnergy_def, harmonicOscillatorEnergy_groundState] at hle
  change formGroundState ι harmonicOscillatorForm ≤
    (1 / 2 : ℝ) * ‖ι harmonicOscillatorGroundState‖ ^ 2 / ‖ι harmonicOscillatorGroundState‖ ^ 2
    at hle
  rwa [mul_div_cancel_right₀ _ hpos.ne'] at hle

/-- The bounded inverse `formInv` of `harmonicOscillatorForm` has exact operator norm `2`. -/
theorem norm_formInv_harmonicOscillatorForm :
    ‖formInv (ConfinedW12.toLp (E := EuclideanSpace ℝ (Fin 2))) harmonicOscillatorForm
      harmonicOscillatorForm_herm isSesqCoercive_harmonicOscillatorForm‖ = 2 := by
  rw [norm_formInv_eq_inv_formGroundState (ι := ConfinedW12.toLp (E := EuclideanSpace ℝ (Fin 2)))
      (q := harmonicOscillatorForm)
      ⟨harmonicOscillatorGroundState, toLp_harmonicOscillatorGroundState_ne_zero⟩
      harmonicOscillatorForm_herm isSesqCoercive_harmonicOscillatorForm
      (by positivity : (0 : ℝ) < 1 / 2) half_mul_norm_sq_le_harmonicOscillatorEnergy,
    formGroundState_harmonicOscillatorForm]
  norm_num

end PlanarHarmonicOscillator

end MagneticSchrodinger

end

end
