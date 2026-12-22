/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.Complex.DiskSpace.Bergman
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Weighted Bergman Spaces $\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$ on the Right Half-Plane

This module constructs the weighted Bergman Hilbert space $\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$
for $\alpha > -1$ on the open right half-plane
$\mathbb{C}_+ = \{z \in \mathbb{C} : 0 < \mathrm{Re}\, z\}$ (`Complex.openRightHalfPlane`),
consisting of holomorphic functions $f : \mathbb{C}_+ \to \mathbb{C}$ satisfying
$$
\|f\|_{\mathcal{A}^2_{\alpha}(\mathbb{C}_+)}^2
= \frac{1}{\pi} \int_{-\infty}^{\infty} \int_{0}^{\infty}
  |f(x + i y)|^2 x^{\alpha} \, \mathrm{d}x \, \mathrm{d}y < \infty.
$$

## Main declarations

* `Complex.weightedHalfPlaneAreaMeasure`: the weighted area measure
  $\pi^{-1} (\mathrm{Re}\, z)^{\alpha} \, \mathrm{d}A(z)$ on `openRightHalfPlane`.
* `Complex.HalfPlaneWeightedBergmanSpace`: the Hilbert space $\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$
  with `FunLike`, `AddCommGroup`, `Module ℂ`, `InnerProductSpace ℂ`, `CompleteSpace`, and the
  isometric embedding `toLp`.
* `Complex.HalfPlaneWeightedBergmanSpace.norm_apply_sq_le` and
  `Complex.HalfPlaneWeightedBergmanSpace.integrable_and_integral_norm_sq_vertical_slice_le`:
  area mean-value pointwise and vertical-line $L^2$ bounds.
* `Complex.HalfPlaneWeightedBergmanSpace.IsCompositionOp`,
  `Complex.HalfPlaneWeightedBergmanSpace.HasBoundedCompOp`,
  `Complex.HalfPlaneWeightedBergmanSpace.compOp`: bounded composition operators on
  $\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$.

## References

* Artur Blois, Osmar R. Severiano, *Dynamics for affine composition operators on weighted
  Bergman space of a half plane*, arXiv:2506.15822 (2025) (source licensed under CC BY 4.0).
-/

open scoped ComplexConjugate InnerProductSpace ENNReal
open Complex MeasureTheory Filter Set Metric Topology

namespace Complex

noncomputable section

public section

/-! ### Weighted Area Measure on the Open Right Half-Plane -/

section WeightedMeasure

/-- The weighted area measure $\pi^{-1} (\mathrm{Re}\, z)^{\alpha} \, \mathrm{d}x \, \mathrm{d}y$
restricted to `openRightHalfPlane`. -/
def weightedHalfPlaneAreaMeasure (α : ℝ) : Measure ℂ :=
  (volume.restrict openRightHalfPlane).withDensity
    (fun z : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * z.re ^ α))

/-- Definitional expansion of `weightedHalfPlaneAreaMeasure`. -/
theorem weightedHalfPlaneAreaMeasure_def (α : ℝ) :
    weightedHalfPlaneAreaMeasure α =
      (volume.restrict openRightHalfPlane).withDensity
        (fun z : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * z.re ^ α)) := by rfl

private lemma measurable_weightedHalfPlaneDensity (α : ℝ) :
    Measurable (fun z : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * z.re ^ α)) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Complex.continuous_re.measurable.pow_const α))

/-- Almost every point with respect to `weightedHalfPlaneAreaMeasure α` lies in
`openRightHalfPlane`. -/
theorem ae_mem_openRightHalfPlane_weightedHalfPlaneAreaMeasure (α : ℝ) :
    ∀ᵐ z ∂weightedHalfPlaneAreaMeasure α, z ∈ openRightHalfPlane := by
  rw [weightedHalfPlaneAreaMeasure_def,
    ae_withDensity_iff (measurable_weightedHalfPlaneDensity α)]
  filter_upwards [ae_restrict_mem isOpen_openRightHalfPlane.measurableSet] with z hz _
  exact hz

/-- Continuous functions on `openRightHalfPlane` are a.e. strongly measurable for
`weightedHalfPlaneAreaMeasure α`. -/
theorem aestronglyMeasurable_weightedHalfPlaneAreaMeasure_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] {α : ℝ} {g : ℂ → E}
    (hg : ContinuousOn g openRightHalfPlane) :
    AEStronglyMeasurable g (weightedHalfPlaneAreaMeasure α) :=
  (hg.aestronglyMeasurable isOpen_openRightHalfPlane.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- A function vanishes a.e. for `weightedHalfPlaneAreaMeasure α` iff it vanishes a.e. on
`openRightHalfPlane` with respect to Lebesgue measure. -/
theorem ae_eq_weightedHalfPlaneAreaMeasure_iff {E : Type*} {α : ℝ} {f g : ℂ → E} :
    f =ᵐ[weightedHalfPlaneAreaMeasure α] g ↔
      f =ᵐ[volume.restrict openRightHalfPlane] g := by
  change (∀ᵐ z ∂weightedHalfPlaneAreaMeasure α, f z = g z) ↔
    ∀ᵐ z ∂volume.restrict openRightHalfPlane, f z = g z
  rw [weightedHalfPlaneAreaMeasure_def,
    ae_withDensity_iff (measurable_weightedHalfPlaneDensity α)]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem isOpen_openRightHalfPlane.measurableSet] with z hz hzmem
    refine hz (ENNReal.ofReal_pos.mpr ?_).ne'
    exact mul_pos (inv_pos.mpr Real.pi_pos)
      (Real.rpow_pos_of_pos (mem_openRightHalfPlane_iff.mp hzmem) α)
  · intro h
    filter_upwards [h] with z hz _
    exact hz

/-- Integral formula with respect to `weightedHalfPlaneAreaMeasure α`. -/
theorem integral_weightedHalfPlaneAreaMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) (g : ℂ → E) :
    ∫ z, g z ∂weightedHalfPlaneAreaMeasure α =
      ∫ z in openRightHalfPlane, (Real.pi⁻¹ * z.re ^ α) • g z := by
  rw [weightedHalfPlaneAreaMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_weightedHalfPlaneDensity α)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun isOpen_openRightHalfPlane.measurableSet fun z hz ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (Real.rpow_nonneg (mem_openRightHalfPlane_iff.mp hz).le α))]

/-- Integrability criterion with respect to `weightedHalfPlaneAreaMeasure α`. -/
theorem integrable_weightedHalfPlaneAreaMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} {g : ℂ → E} :
    Integrable g (weightedHalfPlaneAreaMeasure α) ↔
      IntegrableOn (fun z : ℂ ↦ (Real.pi⁻¹ * z.re ^ α) • g z) openRightHalfPlane volume := by
  rw [weightedHalfPlaneAreaMeasure_def,
    integrable_withDensity_iff_integrable_smul₀'
      (measurable_weightedHalfPlaneDensity α).aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem isOpen_openRightHalfPlane.measurableSet] with z hz
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (Real.rpow_nonneg (mem_openRightHalfPlane_iff.mp hz).le α))]

private lemma measurePreserving_equivRealProd_symm :
    MeasurePreserving Complex.measurableEquivRealProd.symm volume volume := by
  simpa [Complex.measurableEquivRealProd] using Complex.volume_preserving_equiv_real_prod.symm

/-- Tonelli/Fubini `lintegral` identity expressing `∫⁻ z, g z ∂weightedHalfPlaneAreaMeasure α` as
the iterated integral over `x ∈ (0, ∞)` and `y ∈ ℝ`. -/
theorem lintegral_weightedHalfPlaneAreaMeasure_eq (α : ℝ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂weightedHalfPlaneAreaMeasure α =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ α) *
          ∫⁻ y : ℝ, g ((x : ℂ) + I * (y : ℂ)) := by
  rw [weightedHalfPlaneAreaMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_weightedHalfPlaneDensity α) hg]
  have hmp_symm := measurePreserving_equivRealProd_symm
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' openRightHalfPlane =
      Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext ⟨x, y⟩; simp [mem_openRightHalfPlane_iff]
  have h1 : ∫⁻ z in openRightHalfPlane,
        ((fun z : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * z.re ^ α)) * g) z =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        ENNReal.ofReal (Real.pi⁻¹ * p.1 ^ α) * g ((p.1 : ℂ) + I * (p.2 : ℂ)) := by
    rw [← lintegral_indicator isOpen_openRightHalfPlane.measurableSet,
      ← hmp_symm.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding,
      ← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
    refine lintegral_congr fun p ↦ ?_
    have hpt : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + I * (p.2 : ℂ) := by
      apply Complex.ext <;> simp
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
    · have hp' : Complex.measurableEquivRealProd.symm p ∈ openRightHalfPlane := by
        simpa [← hpre] using hp
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp, Pi.mul_apply, hpt]
      simp
    · have hp' : Complex.measurableEquivRealProd.symm p ∉ openRightHalfPlane := by
        simpa [← hpre] using hp
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
  have hmg : Measurable (fun p : ℝ × ℝ ↦ g ((p.1 : ℂ) + I * (p.2 : ℂ))) :=
    hg.comp ((Complex.continuous_ofReal.measurable.comp measurable_fst).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd)))
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.pi⁻¹ * p.1 ^ α) * g ((p.1 : ℂ) + I * (p.2 : ℂ))) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_fst.pow_const α))).mul hmg
  rw [h1, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod _ hmeas_prod.aemeasurable]
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), mul_assoc]

/-- Tonelli `lintegral` identity with the `y`-integral outside and the `x`-integral inside. -/
theorem lintegral_weightedHalfPlaneAreaMeasure_eq_swap (α : ℝ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂weightedHalfPlaneAreaMeasure α =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ y : ℝ, ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ α) * g ((x : ℂ) + I * (y : ℂ)) := by
  rw [lintegral_weightedHalfPlaneAreaMeasure_eq α hg]
  congr 1
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.1 ^ α) * g ((p.1 : ℂ) + I * (p.2 : ℂ))) :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const α)).mul
      (hg.comp ((Complex.continuous_ofReal.measurable.comp measurable_fst).add
        (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp measurable_snd))))
  calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ α) *
          ∫⁻ y : ℝ, g ((x : ℂ) + I * (y : ℂ))
      = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y : ℝ,
          ENNReal.ofReal (x ^ α) * g ((x : ℂ) + I * (y : ℂ)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        have hg_y : Measurable (fun y : ℝ ↦ g ((x : ℂ) + I * (y : ℂ))) :=
          hg.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).measurable
        exact (lintegral_const_mul _ hg_y).symm
    _ = ∫⁻ y : ℝ, ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ α) * g ((x : ℂ) + I * (y : ℂ)) :=
        lintegral_lintegral_swap hmeas.aemeasurable

/-- `weightedHalfPlaneAreaMeasure α` is `SigmaFinite`. -/
instance instSigmaFiniteWeightedHalfPlaneAreaMeasure (α : ℝ) :
    SigmaFinite (weightedHalfPlaneAreaMeasure α) := by
  rw [weightedHalfPlaneAreaMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

end WeightedMeasure

/-! ### The Weighted Bergman Space $\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$ -/

/-- The weighted Bergman space $\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$ of holomorphic functions on
`openRightHalfPlane` square-integrable with respect to `weightedHalfPlaneAreaMeasure α`,
normalized to vanish outside `openRightHalfPlane`. -/
structure HalfPlaneWeightedBergmanSpace (α : ℝ) where
  /-- The underlying function `ℂ → ℂ` (vanishing outside `openRightHalfPlane`). -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on `openRightHalfPlane`. -/
  differentiableOn' : DifferentiableOn ℂ toFun openRightHalfPlane
  /-- Square-integrability with respect to `weightedHalfPlaneAreaMeasure α`. -/
  memLp' : MemLp toFun 2 (weightedHalfPlaneAreaMeasure α)
  /-- Normalization outside `openRightHalfPlane`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ openRightHalfPlane → toFun z = 0

namespace HalfPlaneWeightedBergmanSpace

section BasicAPI

variable {α : ℝ}

instance instFunLike : FunLike (HalfPlaneWeightedBergmanSpace α) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every element of `HalfPlaneWeightedBergmanSpace α` is holomorphic on `openRightHalfPlane`. -/
theorem differentiableOn (f : HalfPlaneWeightedBergmanSpace α) :
    DifferentiableOn ℂ f openRightHalfPlane := f.differentiableOn'

/-- Every element of `HalfPlaneWeightedBergmanSpace α` is analytic on `openRightHalfPlane`. -/
theorem analyticOnNhd (f : HalfPlaneWeightedBergmanSpace α) :
    AnalyticOnNhd ℂ f openRightHalfPlane :=
  f.differentiableOn.analyticOnNhd isOpen_openRightHalfPlane

/-- Every element of `HalfPlaneWeightedBergmanSpace α` is continuous on `openRightHalfPlane`. -/
theorem continuousOn (f : HalfPlaneWeightedBergmanSpace α) :
    ContinuousOn f openRightHalfPlane := f.differentiableOn.continuousOn

/-- Every element of `HalfPlaneWeightedBergmanSpace α` belongs to `L²` of
`weightedHalfPlaneAreaMeasure α`. -/
theorem memLp (f : HalfPlaneWeightedBergmanSpace α) :
    MemLp f 2 (weightedHalfPlaneAreaMeasure α) := f.memLp'

/-- Every element of `HalfPlaneWeightedBergmanSpace α` vanishes outside `openRightHalfPlane`. -/
@[simp] theorem apply_of_notMem (f : HalfPlaneWeightedBergmanSpace α) {z : ℂ}
    (hz : z ∉ openRightHalfPlane) : f z = 0 := f.eq_zero_of_notMem' hz

/-- Two elements of `HalfPlaneWeightedBergmanSpace α` agreeing on `openRightHalfPlane` are
equal. -/
@[ext] theorem ext {f g : HalfPlaneWeightedBergmanSpace α}
    (h : ∀ z ∈ openRightHalfPlane, f z = g z) : f = g := by
  apply DFunLike.ext; intro z
  by_cases hz : z ∈ openRightHalfPlane
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Construct an element of `HalfPlaneWeightedBergmanSpace α` from any holomorphic `L²` function
on `openRightHalfPlane`, zeroing it outside `openRightHalfPlane`. -/
def mkOfDifferentiableOn (α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f openRightHalfPlane)
    (hm : MemLp f 2 (weightedHalfPlaneAreaMeasure α)) :
    HalfPlaneWeightedBergmanSpace α where
  toFun := openRightHalfPlane.indicator f
  differentiableOn' := hf.congr fun _ hz ↦ Set.indicator_of_mem hz f
  memLp' := hm.ae_eq <|
    (ae_mem_openRightHalfPlane_weightedHalfPlaneAreaMeasure α).mono fun _ hz ↦
      (Set.indicator_of_mem hz f).symm
  eq_zero_of_notMem' _ hz := Set.indicator_of_notMem hz f

/-- Definitional expansion of `mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f openRightHalfPlane)
    (hm : MemLp f 2 (weightedHalfPlaneAreaMeasure α)) (z : ℂ) :
    mkOfDifferentiableOn α f hf hm z = openRightHalfPlane.indicator f z := by rfl

@[simp] theorem mkOfDifferentiableOn_apply_of_mem (α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f openRightHalfPlane)
    (hm : MemLp f 2 (weightedHalfPlaneAreaMeasure α))
    {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    mkOfDifferentiableOn α f hf hm z = f z := by
  rw [mkOfDifferentiableOn_def, Set.indicator_of_mem hz]

theorem mkOfDifferentiableOn_apply_of_notMem (α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f openRightHalfPlane)
    (hm : MemLp f 2 (weightedHalfPlaneAreaMeasure α))
    {z : ℂ} (hz : z ∉ openRightHalfPlane) :
    mkOfDifferentiableOn α f hf hm z = 0 := by
  rw [mkOfDifferentiableOn_def, Set.indicator_of_notMem hz]

instance instZero : Zero (HalfPlaneWeightedBergmanSpace α) where
  zero := ⟨0, differentiableOn_const 0, MemLp.zero, fun _ _ ↦ rfl⟩

instance instAdd : Add (HalfPlaneWeightedBergmanSpace α) where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn, f.memLp.add g.memLp,
    fun z hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

instance instNeg : Neg (HalfPlaneWeightedBergmanSpace α) where
  neg f := ⟨-f, f.differentiableOn.neg, f.memLp.neg,
    fun z hz ↦ by simp [f.apply_of_notMem hz]⟩

instance instSub : Sub (HalfPlaneWeightedBergmanSpace α) where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn, f.memLp.sub g.memLp,
    fun z hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

instance instSMulComplex : SMul ℂ (HalfPlaneWeightedBergmanSpace α) where
  smul c f := ⟨c • f, f.differentiableOn.const_smul c, f.memLp.const_smul c,
    fun z hz ↦ by simp [f.apply_of_notMem hz]⟩

instance instSMulReal : SMul ℝ (HalfPlaneWeightedBergmanSpace α) where
  smul c f := ⟨(c : ℂ) • f, f.differentiableOn.const_smul (c : ℂ),
    f.memLp.const_smul (c : ℂ), fun z hz ↦ by simp [f.apply_of_notMem hz]⟩

@[simp] theorem zero_apply (z : ℂ) : (0 : HalfPlaneWeightedBergmanSpace α) z = 0 := by rfl

@[simp] theorem add_apply (f g : HalfPlaneWeightedBergmanSpace α) (z : ℂ) :
    (f + g) z = f z + g z := by rfl

@[simp] theorem neg_apply (f : HalfPlaneWeightedBergmanSpace α) (z : ℂ) :
    (-f) z = -f z := by rfl

@[simp] theorem sub_apply (f g : HalfPlaneWeightedBergmanSpace α) (z : ℂ) :
    (f - g) z = f z - g z := by rfl

@[simp] theorem smul_apply (c : ℂ) (f : HalfPlaneWeightedBergmanSpace α) (z : ℂ) :
    (c • f) z = c * f z := by rfl

@[simp] theorem real_smul_apply (c : ℝ) (f : HalfPlaneWeightedBergmanSpace α) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := by rfl

instance instAddCommGroup : AddCommGroup (HalfPlaneWeightedBergmanSpace α) where
  add_assoc f g h := by ext z _; simp [add_assoc]
  zero_add f := by ext z _; simp
  add_zero f := by ext z _; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext z _; simp
  add_comm f g := by ext z _; simp [add_comm]
  sub_eq_add_neg f g := by ext z _; simp [sub_eq_add_neg]

instance instModuleComplex : Module ℂ (HalfPlaneWeightedBergmanSpace α) where
  one_smul f := by ext z _; simp
  mul_smul a b f := by ext z _; simp [mul_assoc]
  smul_zero a := by ext z _; simp
  smul_add a f g := by ext z _; simp [mul_add]
  add_smul a b f := by ext z _; simp [add_mul]
  zero_smul f := by ext z _; simp

instance instModuleReal : Module ℝ (HalfPlaneWeightedBergmanSpace α) where
  one_smul f := by ext z _; simp
  mul_smul a b f := by ext z _; simp [mul_assoc]
  smul_zero a := by ext z _; simp
  smul_add a f g := by ext z _; simp
  add_smul a b f := by ext z _; simp [add_mul]
  zero_smul f := by ext z _; simp

instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (HalfPlaneWeightedBergmanSpace α) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

/-- The canonical linear map into `Lp ℂ 2 (weightedHalfPlaneAreaMeasure α)`. -/
def toLpLinearMap (α : ℝ) :
    HalfPlaneWeightedBergmanSpace α →ₗ[ℂ] Lp ℂ 2 (weightedHalfPlaneAreaMeasure α) where
  toFun f := f.memLp.toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (f + g).memLp,
      Lp.coeFn_add (f.memLp.toLp f) (g.memLp.toLp g),
      MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]; rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (c • f).memLp,
      Lp.coeFn_smul c (f.memLp.toLp f), MemLp.coeFn_toLp f.memLp] with z hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]; rfl

/-- The canonical map `toLpLinearMap α` is injective. -/
theorem toLpLinearMap_injective (α : ℝ) : Function.Injective (toLpLinearMap α) := by
  intro f g hfg
  have hcoe : ((f.memLp.toLp f : Lp ℂ 2 (weightedHalfPlaneAreaMeasure α)) : ℂ → ℂ) =
      ((g.memLp.toLp g : Lp ℂ 2 (weightedHalfPlaneAreaMeasure α)) : ℂ → ℂ) := by
    change ((toLpLinearMap α f : Lp ℂ 2 (weightedHalfPlaneAreaMeasure α)) : ℂ → ℂ) =
      ((toLpLinearMap α g : Lp ℂ 2 (weightedHalfPlaneAreaMeasure α)) : ℂ → ℂ)
    rw [hfg]
  have hae : (f : ℂ → ℂ) =ᵐ[weightedHalfPlaneAreaMeasure α] (g : ℂ → ℂ) := by
    filter_upwards [MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hf hg
    rw [← hf, ← hg, hcoe]
  exact ext (Measure.eqOn_open_of_ae_eq (ae_eq_weightedHalfPlaneAreaMeasure_iff.mp hae)
    isOpen_openRightHalfPlane f.continuousOn g.continuousOn)

end BasicAPI

/-! ### Inner Product Space Structure -/

section HilbertStructure

variable {α : ℝ}

instance instInner : Inner ℂ (HalfPlaneWeightedBergmanSpace α) where
  inner f g := ⟪toLpLinearMap α f, toLpLinearMap α g⟫_ℂ

instance instNormedAddCommGroup : NormedAddCommGroup (HalfPlaneWeightedBergmanSpace α) :=
  NormedAddCommGroup.induced (HalfPlaneWeightedBergmanSpace α)
    (Lp ℂ 2 (weightedHalfPlaneAreaMeasure α))
    (toLpLinearMap α).toAddMonoidHom (toLpLinearMap_injective α)

instance instNormedSpaceComplex : NormedSpace ℂ (HalfPlaneWeightedBergmanSpace α) :=
  NormedSpace.induced ℂ (HalfPlaneWeightedBergmanSpace α)
    (Lp ℂ 2 (weightedHalfPlaneAreaMeasure α)) (toLpLinearMap α)

instance instNormedSpaceReal : NormedSpace ℝ (HalfPlaneWeightedBergmanSpace α) :=
  NormedSpace.restrictScalars ℝ ℂ (HalfPlaneWeightedBergmanSpace α)

instance instInnerProductSpace : InnerProductSpace ℂ (HalfPlaneWeightedBergmanSpace α) where
  norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner (toLpLinearMap α f)
  conj_inner_symm f g := InnerProductSpace.conj_inner_symm (toLpLinearMap α f) (toLpLinearMap α g)
  add_left f g h := by
    change ⟪toLpLinearMap α (f + g), toLpLinearMap α h⟫_ℂ =
      ⟪toLpLinearMap α f, toLpLinearMap α h⟫_ℂ + ⟪toLpLinearMap α g, toLpLinearMap α h⟫_ℂ
    rw [map_add, inner_add_left]
  smul_left f g c := by
    change ⟪toLpLinearMap α (c • f), toLpLinearMap α g⟫_ℂ =
      starRingEnd ℂ c * ⟪toLpLinearMap α f, toLpLinearMap α g⟫_ℂ
    rw [map_smul, inner_smul_left]

/-- The canonical linear isometry into `Lp ℂ 2 (weightedHalfPlaneAreaMeasure α)`. -/
def toLp (α : ℝ) :
    HalfPlaneWeightedBergmanSpace α →ₗᵢ[ℂ] Lp ℂ 2 (weightedHalfPlaneAreaMeasure α) where
  toLinearMap := toLpLinearMap α
  norm_map' _ := rfl

/-- Definitional expansion of `toLp`. -/
theorem toLp_def (f : HalfPlaneWeightedBergmanSpace α) :
    toLp α f = f.memLp.toLp f := by rfl

/-- Almost-everywhere evaluation of `toLp α f`. -/
theorem toLp_coeFn_ae (f : HalfPlaneWeightedBergmanSpace α) :
    (toLp α f : ℂ → ℂ) =ᵐ[weightedHalfPlaneAreaMeasure α] (f : ℂ → ℂ) :=
  MemLp.coeFn_toLp f.memLp

/-- Inner product as an integral over `weightedHalfPlaneAreaMeasure α`. -/
theorem inner_eq_integral (f g : HalfPlaneWeightedBergmanSpace α) :
    ⟪f, g⟫_ℂ = ∫ z, star (f z) * g z ∂weightedHalfPlaneAreaMeasure α := by
  change ⟪toLp α f, toLp α g⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.toLp_coeFn_ae, g.toLp_coeFn_ae] with z hf hg
  rw [hf, hg, RCLike.inner_apply', Complex.star_def, mul_comm]

/-- Integrability of `z ↦ ‖f z‖ ^ 2` against `weightedHalfPlaneAreaMeasure α`. -/
theorem integrable_norm_sq (f : HalfPlaneWeightedBergmanSpace α) :
    Integrable (fun z : ℂ ↦ ‖f z‖ ^ 2) (weightedHalfPlaneAreaMeasure α) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    f.memLp.integrable_norm_rpow (by norm_num) (by norm_num)

/-- Squared norm formula as an integral over `weightedHalfPlaneAreaMeasure α`. -/
theorem norm_sq_eq_integral (f : HalfPlaneWeightedBergmanSpace α) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂weightedHalfPlaneAreaMeasure α := by
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := InnerProductSpace.norm_sq_eq_re_inner f
  rw [hre, inner_eq_integral]
  have hint : Integrable (fun z : ℂ ↦ star (f z) * f z) (weightedHalfPlaneAreaMeasure α) := by
    refine (integrable_norm_sq f).mono'
      (f.memLp.aestronglyMeasurable.star.mul f.memLp.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul, norm_star, sq]
  rw [show RCLike.re (∫ z, star (f z) * f z ∂weightedHalfPlaneAreaMeasure α) =
      Complex.reCLM (∫ z, star (f z) * f z ∂weightedHalfPlaneAreaMeasure α) from rfl,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  change (star (f z) * f z).re = ‖f z‖ ^ 2
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

/-- Squared norm as an extended Lebesgue integral over `weightedHalfPlaneAreaMeasure α`. -/
theorem ofReal_norm_sq_eq_lintegral (f : HalfPlaneWeightedBergmanSpace α) :
    ENNReal.ofReal (‖f‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂weightedHalfPlaneAreaMeasure α := by
  rw [norm_sq_eq_integral, ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq f)
    (ae_of_all _ fun _ ↦ sq_nonneg _)]

private lemma measurable_ofReal_norm_sq (f : HalfPlaneWeightedBergmanSpace α) :
    Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2)) := by
  classical
  have hcont : ContinuousOn (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2)) openRightHalfPlane :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((continuous_norm.comp_continuousOn f.continuousOn).pow 2)
  intro s hs
  have h1 : (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2)) ⁻¹' s =
      ((fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2)) ⁻¹' s ∩ openRightHalfPlane) ∪
        (if (0 : ℝ≥0∞) ∈ s then openRightHalfPlaneᶜ else ∅) := by
    ext z
    by_cases hz : z ∈ openRightHalfPlane
    · simp [hz]
    · simp [hz, f.apply_of_notMem hz]
  rw [h1]
  refine MeasurableSet.union ?_ (by
    split_ifs
    · exact isOpen_openRightHalfPlane.measurableSet.compl
    · exact MeasurableSet.empty)
  have hsub : MeasurableSet (((↑) : openRightHalfPlane → ℂ) ⁻¹'
      ((fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2)) ⁻¹' s)) :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).measurable hs
  have himg :=
    (MeasurableEmbedding.subtypeVal
      isOpen_openRightHalfPlane.measurableSet).measurableSet_image.mpr hsub
  convert himg using 1
  ext z; simp [and_comm]

/-- Iterated `lintegral` norm formula:
$\|f\|^2 = \frac{1}{\pi} \int_0^{\infty} x^{\alpha}
\left(\int_{-\infty}^{\infty} |f(x+iy)|^2 \, \mathrm{d}y\right) \mathrm{d}x$. -/
theorem ofReal_norm_sq_eq_iterated_lintegral (f : HalfPlaneWeightedBergmanSpace α) :
    ENNReal.ofReal (‖f‖ ^ 2) =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ α) *
          ∫⁻ y : ℝ, ENNReal.ofReal (‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2) := by
  rw [ofReal_norm_sq_eq_lintegral,
    lintegral_weightedHalfPlaneAreaMeasure_eq α (measurable_ofReal_norm_sq f)]

end HilbertStructure

/-! ### Area Mean-Value Pointwise Bounds, Vertical Slice Bounds, and Completeness -/

section PointEvaluationAndCompleteness

private lemma one_le_weight_ratio {α x u : ℝ} (hx : 0 < x)
    (hlo : x / 2 ≤ u) (hhi : u ≤ 3 / 2 * x) :
    1 ≤ max ((1 / 2 : ℝ) ^ (-α)) ((3 / 2 : ℝ) ^ (-α)) * x ^ (-α) * u ^ α := by
  set K : ℝ := max ((1 / 2 : ℝ) ^ (-α)) ((3 / 2 : ℝ) ^ (-α))
  have hu : 0 < u := by linarith
  by_cases hα : 0 ≤ α
  · have h1 : (1 / 2 * x) ^ α ≤ u ^ α := by
      refine Real.rpow_le_rpow (by positivity) (by linarith) hα
    rw [Real.mul_rpow (by norm_num) hx.le] at h1
    have h2 : 1 ≤ (1 / 2 : ℝ) ^ (-α) * x ^ (-α) * u ^ α := by
      have hm := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (-α))
          (Real.rpow_nonneg hx.le (-α)))
      have hc : (1 / 2 : ℝ) ^ (-α) * x ^ (-α) * ((1 / 2 : ℝ) ^ α * x ^ α) = 1 := by
        rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero,
          ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one]
      linarith
    have hK : (1 / 2 : ℝ) ^ (-α) ≤ K := le_max_left _ _
    have hnonneg : 0 ≤ x ^ (-α) * u ^ α :=
      mul_nonneg (Real.rpow_nonneg hx.le (-α)) (Real.rpow_nonneg hu.le α)
    nlinarith
  · push Not at hα
    have h1 : (3 / 2 * x) ^ α ≤ u ^ α :=
      Real.rpow_le_rpow_of_nonpos hu hhi hα.le
    rw [Real.mul_rpow (by norm_num) hx.le] at h1
    have h2 : 1 ≤ (3 / 2 : ℝ) ^ (-α) * x ^ (-α) * u ^ α := by
      have hm := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (-α))
          (Real.rpow_nonneg hx.le (-α)))
      have hc : (3 / 2 : ℝ) ^ (-α) * x ^ (-α) * ((3 / 2 : ℝ) ^ α * x ^ α) = 1 := by
        rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero,
          ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one]
      linarith
    have hK : (3 / 2 : ℝ) ^ (-α) ≤ K := le_max_right _ _
    have hnonneg : 0 ≤ x ^ (-α) * u ^ α :=
      mul_nonneg (Real.rpow_nonneg hx.le (-α)) (Real.rpow_nonneg hu.le α)
    nlinarith

private lemma norm_sq_le_area_avg_ball {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ f (closedBall z r)) :
    ‖f z‖ ^ 2 ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in ball z r, ‖f w‖ ^ 2 := by
  let g : ℂ → ℂ := fun u ↦ f (z + u)
  have hg_diff : DifferentiableOn ℂ g (closedBall 0 r) :=
    hdiff.comp (differentiableOn_const z |>.add differentiableOn_id) fun u hu ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hu
  have hg_cont : ContinuousOn g (closedBall 0 r) := hg_diff.continuousOn
  have hg_int : IntegrableOn g (ball 0 r) volume :=
    (hg_cont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hgnorm_int : IntegrableOn (fun u ↦ ‖g u‖) (ball 0 r) volume := hg_int.norm
  have hgsq_int : IntegrableOn (fun u ↦ ‖g u‖ ^ 2) (ball 0 r) volume :=
    ((continuous_norm.comp_continuousOn hg_cont).pow 2).integrableOn_compact
      (isCompact_closedBall 0 r) |>.mono_set ball_subset_closedBall
  have hmean : ∫ u in ball (0 : ℂ) r, g u = (Real.pi * r ^ 2 : ℝ) • f z := by
    rw [setIntegral_ball_eq_integral_circleAverage hg_int]
    have hcongr : ∀ ρ ∈ Ioo (0 : ℝ) r,
        (2 * Real.pi * ρ) • Real.circleAverage g 0 ρ = (2 * Real.pi * ρ) • f z := fun ρ hρ ↦ by
      have hdρ : DiffContOnCl ℂ g (ball (0 : ℂ) |ρ|) := by
        rw [abs_of_pos hρ.1]
        exact ⟨hg_diff.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.2.le)),
          hg_cont.mono
            (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.2.le))⟩
      simpa [g] using congrArg ((2 * Real.pi * ρ) • ·) hdρ.circleAverage
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_const_mul, integral_id]
    congr 1; ring
  have hnorm_le : Real.pi * r ^ 2 * ‖f z‖ ≤ ∫ u in ball (0 : ℂ) r, ‖g u‖ := by
    have h1 := norm_integral_le_integral_norm (f := g) (μ := volume.restrict (ball (0 : ℂ) r))
    rw [hmean, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    exact h1
  have hvol_lt : volume (ball (0 : ℂ) r) < ∞ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
  have hvol : (volume (ball (0 : ℂ) r)).toReal = Real.pi * r ^ 2 := by
    simp [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, hr.le, mul_comm]
  have hcs : (∫ u in ball (0 : ℂ) r, ‖g u‖) ^ 2 ≤
      (Real.pi * r ^ 2) * ∫ u in ball (0 : ℂ) r, ‖g u‖ ^ 2 := by
    have hpr : 0 < Real.pi * r ^ 2 := by positivity
    set c : ℝ := (∫ u in ball (0 : ℂ) r, ‖g u‖) / (Real.pi * r ^ 2)
    have hnonneg : 0 ≤ ∫ u in ball (0 : ℂ) r, (‖g u‖ - c) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : ∫ u in ball (0 : ℂ) r, (‖g u‖ - c) ^ 2 =
        (∫ u in ball (0 : ℂ) r, ‖g u‖ ^ 2) - 2 * c * (∫ u in ball (0 : ℂ) r, ‖g u‖) +
          c ^ 2 * (Real.pi * r ^ 2) := by
      have h1 : (fun u ↦ (‖g u‖ - c) ^ 2) =
          fun u ↦ (‖g u‖ ^ 2 - (2 * c) * ‖g u‖) + c ^ 2 := by ext u; ring
      have hsub_int : IntegrableOn (fun u ↦ ‖g u‖ ^ 2 - 2 * c * ‖g u‖) (ball 0 r) volume :=
        hgsq_int.sub (hgnorm_int.const_mul (2 * c))
      rw [h1, integral_add hsub_int (integrableOn_const hvol_lt.ne),
        integral_sub hgsq_int (hgnorm_int.const_mul (2 * c)),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, hvol,
        mul_comm (Real.pi * r ^ 2)]
    rw [hexpand] at hnonneg
    have hmul := mul_nonneg hnonneg hpr.le
    have hsimp : ((∫ u in ball (0 : ℂ) r, ‖g u‖ ^ 2) -
        2 * c * (∫ u in ball (0 : ℂ) r, ‖g u‖) + c ^ 2 * (Real.pi * r ^ 2)) *
        (Real.pi * r ^ 2) =
        (Real.pi * r ^ 2) * (∫ u in ball (0 : ℂ) r, ‖g u‖ ^ 2) -
          (∫ u in ball (0 : ℂ) r, ‖g u‖) ^ 2 := by
      dsimp only [c]; field_simp [hpr.ne']; ring
    linarith
  have hshift : ∫ u in ball (0 : ℂ) r, ‖g u‖ ^ 2 = ∫ w in ball z r, ‖f w‖ ^ 2 := by
    have h := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (f := (ball z r).indicator (fun w ↦ ‖f w‖ ^ 2)) z
    rw [← integral_indicator isOpen_ball.measurableSet,
      ← integral_indicator isOpen_ball.measurableSet, ← h]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    by_cases hu : u ∈ ball (0 : ℂ) r
    · have hu' : z + u ∈ ball z r := by simpa [mem_ball, dist_eq_norm] using hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
    · have hu' : z + u ∉ ball z r := by simpa [mem_ball, dist_eq_norm] using hu
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
  have hpr : 0 < Real.pi * r ^ 2 := by positivity
  have hsq1 : (Real.pi * r ^ 2 * ‖f z‖) ^ 2 ≤ (∫ u in ball (0 : ℂ) r, ‖g u‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnorm_le 2
  have hsq2 : (Real.pi * r ^ 2) ^ 2 * ‖f z‖ ^ 2 ≤
      (Real.pi * r ^ 2) * ∫ w in ball z r, ‖f w‖ ^ 2 := by
    rw [← hshift]; nlinarith [hsq1, hcs]
  rw [inv_mul_eq_div, le_div_iff₀' hpr]
  nlinarith [sq_pos_of_pos hpr]

/-- Pointwise evaluation bound on `openRightHalfPlane`:
`‖f z‖ ^ 2 ≤ (4 * max ((1/2) ^ (-α)) ((3/2) ^ (-α))) * z.re ^ (-(α + 2)) * ‖f‖ ^ 2`. -/
theorem norm_apply_sq_le {α : ℝ} (f : HalfPlaneWeightedBergmanSpace α)
    {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    ‖f z‖ ^ 2 ≤
      (4 * max ((1 / 2 : ℝ) ^ (-α)) ((3 / 2 : ℝ) ^ (-α))) * z.re ^ (-(α + 2)) * ‖f‖ ^ 2 := by
  have hzre : 0 < z.re := mem_openRightHalfPlane_iff.mp hz
  set r : ℝ := z.re / 2 with hr_def
  have hr : 0 < r := half_pos hzre
  have hsub : closedBall z r ⊆ openRightHalfPlane := by
    intro w hw
    rw [mem_closedBall, Complex.dist_eq] at hw
    have hre := (Complex.abs_re_le_norm (w - z)).trans hw
    simp only [sub_re] at hre
    rw [mem_openRightHalfPlane_iff]
    linarith [(abs_le.mp hre).1]
  have hball := norm_sq_le_area_avg_ball hr (f.differentiableOn.mono hsub)
  set K : ℝ := max ((1 / 2 : ℝ) ^ (-α)) ((3 / 2 : ℝ) ^ (-α))
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) (-α)) (le_max_left _ _)
  have hw_bound : ∀ w ∈ ball z r,
      ‖f w‖ ^ 2 ≤ Real.pi * K * z.re ^ (-α) * ((Real.pi⁻¹ * w.re ^ α) * ‖f w‖ ^ 2) := by
    intro w hw
    rw [mem_ball, Complex.dist_eq] at hw
    have hre := (Complex.abs_re_le_norm (w - z)).trans hw.le
    simp only [sub_re] at hre
    have hpow := one_le_weight_ratio (α := α) (u := w.re) hzre
      (by linarith [(abs_le.mp hre).1]) (by linarith [(abs_le.mp hre).2])
    have hsimp : Real.pi * K * z.re ^ (-α) * (Real.pi⁻¹ * w.re ^ α * ‖f w‖ ^ 2) =
        (K * z.re ^ (-α) * w.re ^ α) * ‖f w‖ ^ 2 := by
      field_simp [Real.pi_pos.ne']
    rw [hsimp]
    exact le_mul_of_one_le_left (sq_nonneg _) hpow
  have hint_ball : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (ball z r) volume :=
    ((continuous_norm.comp_continuousOn (f.continuousOn.mono hsub)).pow 2).integrableOn_compact
      (isCompact_closedBall z r) |>.mono_set ball_subset_closedBall
  have hint_full : IntegrableOn (fun w ↦ (Real.pi⁻¹ * w.re ^ α) * ‖f w‖ ^ 2)
      openRightHalfPlane volume := by
    simpa [smul_eq_mul] using integrable_weightedHalfPlaneAreaMeasure_iff.mp (integrable_norm_sq f)
  have hint_wball : IntegrableOn (fun w ↦ (Real.pi⁻¹ * w.re ^ α) * ‖f w‖ ^ 2)
      (ball z r) volume :=
    hint_full.mono_set (ball_subset_closedBall.trans hsub)
  have hstep1 : ∫ w in ball z r, ‖f w‖ ^ 2 ≤
      Real.pi * K * z.re ^ (-α) * ∫ w in ball z r, (Real.pi⁻¹ * w.re ^ α) * ‖f w‖ ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_ball (hint_wball.const_mul _) isOpen_ball.measurableSet hw_bound
  have hstep2 : ∫ w in ball z r, (Real.pi⁻¹ * w.re ^ α) * ‖f w‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_eq_integral, integral_weightedHalfPlaneAreaMeasure_eq]
    simpa [smul_eq_mul] using setIntegral_mono_set hint_full
      (ae_restrict_of_forall_mem isOpen_openRightHalfPlane.measurableSet fun w hw ↦
        mul_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
          (Real.rpow_nonneg (mem_openRightHalfPlane_iff.mp hw).le α)) (sq_nonneg _))
      (Eventually.of_forall (ball_subset_closedBall.trans hsub))
  have hstep3 : ∫ w in ball z r, ‖f w‖ ^ 2 ≤ Real.pi * K * z.re ^ (-α) * ‖f‖ ^ 2 :=
    hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
  have hfinal := hball.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity))
  have hpow_split : z.re ^ (-(α + 2)) = z.re ^ (-α) * (z.re ^ (2 : ℕ))⁻¹ := by
    rw [show -(α + 2) = -α + -(2 : ℝ) by ring, Real.rpow_add hzre,
      Real.rpow_neg hzre.le (2 : ℝ), Real.rpow_two]
  have hcalc : (Real.pi * r ^ 2)⁻¹ * (Real.pi * K * z.re ^ (-α) * ‖f‖ ^ 2) =
      (4 * K) * z.re ^ (-(α + 2)) * ‖f‖ ^ 2 := by
    rw [hr_def, hpow_split]; field_simp [Real.pi_pos.ne', hzre.ne']; ring
  linarith

/-- Uniform pointwise evaluation bound on any compact subset `K ⊆ openRightHalfPlane`. -/
theorem exists_norm_eval_le_on_compact {α : ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ openRightHalfPlane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : HalfPlaneWeightedBergmanSpace α, ∀ z ∈ K, ‖f z‖ ≤ C * ‖f‖ := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
    have hre0 : 0 < z₀.re := mem_openRightHalfPlane_iff.mp (hKsub hz₀)
    set M : ℝ := 4 * max ((1 / 2 : ℝ) ^ (-α)) ((3 / 2 : ℝ) ^ (-α))
    have hM : 0 ≤ M := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) (-α)
      linarith [le_max_left ((1 / 2 : ℝ) ^ (-α)) ((3 / 2 : ℝ) ^ (-α))]
    by_cases hα2 : 0 ≤ α + 2
    · refine ⟨Real.sqrt (M * z₀.re ^ (-(α + 2))), Real.sqrt_nonneg _, fun f z hz ↦ ?_⟩
      have hpow : z.re ^ (-(α + 2)) ≤ z₀.re ^ (-(α + 2)) :=
        Real.rpow_le_rpow_of_nonpos hre0 (hmin hz) (neg_nonpos.mpr hα2)
      have hsq : ‖f z‖ ^ 2 ≤ (Real.sqrt (M * z₀.re ^ (-(α + 2))) * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hM (Real.rpow_nonneg hre0.le _))]
        exact (f.norm_apply_sq_le (hKsub hz)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM) (sq_nonneg _))
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))
    · push Not at hα2
      obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.continuousOn
      have hre1 : 0 < z₁.re := mem_openRightHalfPlane_iff.mp (hKsub hz₁)
      refine ⟨Real.sqrt (M * z₁.re ^ (-(α + 2))), Real.sqrt_nonneg _, fun f z hz ↦ ?_⟩
      have hre_z : 0 < z.re := mem_openRightHalfPlane_iff.mp (hKsub hz)
      have hpow : z.re ^ (-(α + 2)) ≤ z₁.re ^ (-(α + 2)) :=
        Real.rpow_le_rpow hre_z.le (hmax hz) (by linarith)
      have hsq : ‖f z‖ ^ 2 ≤ (Real.sqrt (M * z₁.re ^ (-(α + 2))) * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hM (Real.rpow_nonneg hre1.le _))]
        exact (f.norm_apply_sq_le (hKsub hz)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM) (sq_nonneg _))
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun _ _ hz ↦ (hne ▸ hz).elim⟩

private lemma lintegral_ball_le_rect {α : ℝ} (f : HalfPlaneWeightedBergmanSpace α)
    {x y r : ℝ} :
    ∫⁻ w in ball ((x : ℂ) + I * (y : ℂ)) r, ENNReal.ofReal (‖f w‖ ^ 2) ≤
      ∫⁻ u in Ioo (x - r) (x + r),
        ∫⁻ v in Ioo (y - r) (y + r),
          ENNReal.ofReal (‖f ((u : ℂ) + I * (v : ℂ))‖ ^ 2) := by
  set z : ℂ := (x : ℂ) + I * (y : ℂ)
  have hsub_rect : ball z r ⊆ Complex.measurableEquivRealProd.symm ''
      (Ioo (x - r) (x + r) ×ˢ Ioo (y - r) (y + r)) := by
    intro w hw
    refine ⟨(w.re, w.im), ?_, by apply Complex.ext <;> simp⟩
    rw [mem_ball, Complex.dist_eq] at hw
    have hre := (Complex.abs_re_le_norm (w - z)).trans_lt hw
    have him := (Complex.abs_im_le_norm (w - z)).trans_lt hw
    simp only [sub_re, sub_im, z, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] at hre him
    exact ⟨⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩,
      ⟨by linarith [(abs_lt.mp him).1], by linarith [(abs_lt.mp him).2]⟩⟩
  have hmeas_g : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (‖f ((p.1 : ℂ) + I * (p.2 : ℂ))‖ ^ 2)) :=
    (measurable_ofReal_norm_sq f).comp
      ((Complex.continuous_ofReal.measurable.comp measurable_fst).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd)))
  calc ∫⁻ w in ball z r, ENNReal.ofReal (‖f w‖ ^ 2)
      ≤ ∫⁻ w in Complex.measurableEquivRealProd.symm ''
          (Ioo (x - r) (x + r) ×ˢ Ioo (y - r) (y + r)),
          ENNReal.ofReal (‖f w‖ ^ 2) := lintegral_mono_set hsub_rect
    _ = ∫⁻ p in Ioo (x - r) (x + r) ×ˢ Ioo (y - r) (y + r),
          ENNReal.ofReal (‖f ((p.1 : ℂ) + I * (p.2 : ℂ))‖ ^ 2) := by
        rw [← lintegral_indicator
          (Complex.measurableEquivRealProd.symm.measurableEmbedding.measurableSet_image.mpr
            (measurableSet_Ioo.prod measurableSet_Ioo)),
          ← measurePreserving_equivRealProd_symm.lintegral_comp_emb
            Complex.measurableEquivRealProd.symm.measurableEmbedding,
          ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
        refine lintegral_congr fun p ↦ ?_
        have hpt' : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + I * (p.2 : ℂ) := by
          apply Complex.ext <;> simp
        by_cases hp : p ∈ Ioo (x - r) (x + r) ×ˢ Ioo (y - r) (y + r)
        · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hp), Set.indicator_of_mem hp, hpt']
        · have hnot : Complex.measurableEquivRealProd.symm p ∉
              Complex.measurableEquivRealProd.symm ''
                (Ioo (x - r) (x + r) ×ˢ Ioo (y - r) (y + r)) := by
            rintro ⟨q, hq, heq⟩
            exact hp (Complex.measurableEquivRealProd.symm.injective heq ▸ hq)
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp]
    _ = ∫⁻ u in Ioo (x - r) (x + r),
          ∫⁻ v in Ioo (y - r) (y + r),
            ENNReal.ofReal (‖f ((u : ℂ) + I * (v : ℂ))‖ ^ 2) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas_g.aemeasurable]

private lemma lintegral_sliding_window (g : ℝ → ℝ≥0∞) (hg : Measurable g) {r : ℝ} :
    ∫⁻ y : ℝ, ∫⁻ v in Ioo (y - r) (y + r), g v =
      ENNReal.ofReal (2 * r) * ∫⁻ v : ℝ, g v := by
  have hset_meas : MeasurableSet {p : ℝ × ℝ | p.1 - r < p.2 ∧ p.2 < p.1 + r} :=
    (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))
  have hF : Measurable (fun p : ℝ × ℝ ↦
      if p.1 - r < p.2 ∧ p.2 < p.1 + r then g p.2 else 0) :=
    Measurable.ite hset_meas (hg.comp measurable_snd) measurable_const
  calc ∫⁻ y : ℝ, ∫⁻ v in Ioo (y - r) (y + r), g v
      = ∫⁻ y : ℝ, ∫⁻ v : ℝ, if y - r < v ∧ v < y + r then g v else 0 := by
        refine lintegral_congr fun y ↦ ?_
        rw [← lintegral_indicator measurableSet_Ioo]
        exact lintegral_congr fun v ↦ by simp [Set.indicator, mem_Ioo]
    _ = ∫⁻ v : ℝ, ∫⁻ y : ℝ, if y - r < v ∧ v < y + r then g v else 0 :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ENNReal.ofReal (2 * r) * ∫⁻ v : ℝ, g v := by
        rw [← lintegral_const_mul _ hg]
        refine lintegral_congr fun v ↦ ?_
        have hcongr : (fun y : ℝ ↦ if y - r < v ∧ v < y + r then g v else 0) =
            (Ioo (v - r) (v + r)).indicator (fun _ ↦ g v) := by
          ext y; simp only [Set.indicator, mem_Ioo]
          by_cases h : v - r < y ∧ y < v + r
          · have h' : y - r < v ∧ v < y + r := ⟨by linarith, by linarith⟩
            simp [h, h']
          · have h' : ¬(y - r < v ∧ v < y + r) := fun ⟨h1, h2⟩ ↦ h ⟨by linarith, by linarith⟩
            simp [h, h']
        rw [hcongr, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
          show v + r - (v - r) = 2 * r by ring, mul_comm]

private lemma measurable_window_lintegral (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) (r : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ ∫⁻ v in Ioo (p.1 - r) (p.1 + r), F (p.2, v)) := by
  have h1 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 - r) :=
    (measurable_fst.comp measurable_fst).sub measurable_const
  have h2 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 + r) :=
    (measurable_fst.comp measurable_fst).add measurable_const
  have h3 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2, q.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hinner : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      if q.1.1 - r < q.2 ∧ q.2 < q.1.1 + r then F (q.1.2, q.2) else 0) :=
    Measurable.ite
      ((measurableSet_lt h1 measurable_snd).inter (measurableSet_lt measurable_snd h2))
      (hF.comp h3) measurable_const
  have h_eq : (fun p : ℝ × ℝ ↦ ∫⁻ v in Ioo (p.1 - r) (p.1 + r), F (p.2, v)) =
      (fun p : ℝ × ℝ ↦ ∫⁻ v : ℝ,
        if p.1 - r < v ∧ v < p.1 + r then F (p.2, v) else 0) := by
    ext ⟨y, u⟩
    rw [← lintegral_indicator measurableSet_Ioo]
    exact lintegral_congr fun v ↦ by simp [Set.indicator, mem_Ioo]
  rw [h_eq]
  exact Measurable.lintegral_prod_right' hinner

/-- Vertical-line $L^2$ bound for `f : HalfPlaneWeightedBergmanSpace α` at any `x > 0`:
for every `x > 0`, `y ↦ ‖f (x + i y)‖ ^ 2` is integrable on `ℝ` with integral bounded by
`4 * max ((1/2)^(-α)) ((3/2)^(-α)) * x ^ (-(α + 1)) * ‖f‖ ^ 2`. -/
theorem integrable_and_integral_norm_sq_vertical_slice_le {α : ℝ}
    (f : HalfPlaneWeightedBergmanSpace α) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ ↦ ‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤
        (4 * max ((1 / 2 : ℝ) ^ (-α)) ((3 / 2 : ℝ) ^ (-α))) * x ^ (-(α + 1)) * ‖f‖ ^ 2 := by
  set r : ℝ := x / 2 with hr_def
  have hr : 0 < r := half_pos hx
  set K : ℝ := max ((1 / 2 : ℝ) ^ (-α)) ((3 / 2 : ℝ) ^ (-α))
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) (-α)) (le_max_left _ _)
  have hcont_slice : Continuous (fun y : ℝ ↦ ‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2) := by
    have hcont_f : Continuous (fun y : ℝ ↦ f ((x : ℂ) + I * (y : ℂ))) :=
      f.continuousOn.comp_continuous (continuous_const.add (continuous_const.mul continuous_ofReal))
        fun y ↦ by simp [mem_openRightHalfPlane_iff, hx]
    exact (continuous_norm.comp hcont_f).pow 2
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖f ((p.1 : ℂ) + I * (p.2 : ℂ))‖ ^ 2)
  have hmeas_F : Measurable F :=
    (measurable_ofReal_norm_sq f).comp
      ((Complex.continuous_ofReal.measurable.comp measurable_fst).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd)))
  have hpt : ∀ y : ℝ, ENNReal.ofReal (‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2) ≤
      ENNReal.ofReal (Real.pi * r ^ 2)⁻¹ *
        ∫⁻ u in Ioo (x - r) (x + r), ∫⁻ v in Ioo (y - r) (y + r), F (u, v) := by
    intro y
    set z : ℂ := (x : ℂ) + I * (y : ℂ)
    have hsub : closedBall z r ⊆ openRightHalfPlane := by
      intro w hw
      rw [mem_closedBall, Complex.dist_eq] at hw
      have hre := (Complex.abs_re_le_norm (w - z)).trans hw
      simp only [sub_re, z, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
        mul_zero, sub_zero, add_zero] at hre
      rw [mem_openRightHalfPlane_iff]; linarith [(abs_le.mp hre).1]
    have hball := norm_sq_le_area_avg_ball hr (f.differentiableOn.mono hsub)
    have hball_int : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (ball z r) volume :=
      ((continuous_norm.comp_continuousOn (f.continuousOn.mono hsub)).pow 2).integrableOn_compact
        (isCompact_closedBall z r) |>.mono_set ball_subset_closedBall
    have h1 : ENNReal.ofReal (‖f z‖ ^ 2) ≤
        ENNReal.ofReal (Real.pi * r ^ 2)⁻¹ *
          ∫⁻ w in ball z r, ENNReal.ofReal (‖f w‖ ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hball_int (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hball
    exact h1.trans (mul_le_mul_right (lintegral_ball_le_rect f) _)
  have hswap : ∫⁻ y : ℝ,
        ∫⁻ u in Ioo (x - r) (x + r), ∫⁻ v in Ioo (y - r) (y + r), F (u, v) =
      ENNReal.ofReal (2 * r) *
        ∫⁻ u in Ioo (x - r) (x + r), ∫⁻ v : ℝ, F (u, v) := by
    have hmeas_yu := measurable_window_lintegral F hmeas_F r
    rw [lintegral_lintegral_swap hmeas_yu.aemeasurable,
      ← lintegral_const_mul _ (Measurable.lintegral_prod_right' hmeas_F)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    exact lintegral_sliding_window (fun v : ℝ ↦ F (u, v))
      (hmeas_F.comp (measurable_const.prodMk measurable_id))
  have hu_bound : ∫⁻ u in Ioo (x - r) (x + r),
        ∫⁻ v : ℝ, ENNReal.ofReal (‖f ((u : ℂ) + I * (v : ℂ))‖ ^ 2) ≤
      ENNReal.ofReal (Real.pi * K * x ^ (-α)) * ENNReal.ofReal (‖f‖ ^ 2) := by
    have hsub : Ioo (x - r) (x + r) ⊆ Ioi (0 : ℝ) := fun u hu ↦ by
      rw [mem_Ioo, hr_def] at hu; rw [mem_Ioi]; linarith
    have hpw : ∀ u ∈ Ioo (x - r) (x + r),
        ∫⁻ v : ℝ, ENNReal.ofReal (‖f ((u : ℂ) + I * (v : ℂ))‖ ^ 2) ≤
          ENNReal.ofReal (K * x ^ (-α)) *
            (ENNReal.ofReal (u ^ α) *
              ∫⁻ v : ℝ, ENNReal.ofReal (‖f ((u : ℂ) + I * (v : ℂ))‖ ^ 2)) := by
      intro u hu
      have hpow := one_le_weight_ratio (α := α) (x := x) (u := u) hx
        (by rw [mem_Ioo, hr_def] at hu; linarith) (by rw [mem_Ioo, hr_def] at hu; linarith)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      exact le_mul_of_one_le_left'
        (by simpa [K, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpow)
    calc ∫⁻ u in Ioo (x - r) (x + r),
            ∫⁻ v : ℝ, ENNReal.ofReal (‖f ((u : ℂ) + I * (v : ℂ))‖ ^ 2)
        ≤ ∫⁻ u in Ioo (x - r) (x + r),
            ENNReal.ofReal (K * x ^ (-α)) *
              (ENNReal.ofReal (u ^ α) *
                ∫⁻ v : ℝ, ENNReal.ofReal (‖f ((u : ℂ) + I * (v : ℂ))‖ ^ 2)) :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpw)
      _ ≤ ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (K * x ^ (-α)) *
              (ENNReal.ofReal (u ^ α) *
                ∫⁻ v : ℝ, ENNReal.ofReal (‖f ((u : ℂ) + I * (v : ℂ))‖ ^ 2)) :=
          lintegral_mono_set hsub
      _ = ENNReal.ofReal (K * x ^ (-α)) *
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ α) *
              ∫⁻ v : ℝ, ENNReal.ofReal (‖f ((u : ℂ) + I * (v : ℂ))‖ ^ 2) :=
          lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const α)).mul
            (Measurable.lintegral_prod_right' hmeas_F))
      _ = ENNReal.ofReal (Real.pi * K * x ^ (-α)) * ENNReal.ofReal (‖f‖ ^ 2) := by
          rw [ofReal_norm_sq_eq_iterated_lintegral, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [Real.pi_pos.ne']
  have hlint : ∫⁻ y : ℝ, ENNReal.ofReal (‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2) ≤
      ENNReal.ofReal ((4 * K) * x ^ (-(α + 1)) * ‖f‖ ^ 2) := by
    calc ∫⁻ y : ℝ, ENNReal.ofReal (‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2)
        ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.pi * r ^ 2)⁻¹ *
            ∫⁻ u in Ioo (x - r) (x + r),
              ∫⁻ v in Ioo (y - r) (y + r),
                ENNReal.ofReal (‖f ((u : ℂ) + I * (v : ℂ))‖ ^ 2) := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.pi * r ^ 2)⁻¹ *
            (ENNReal.ofReal (2 * r) *
              ∫⁻ u in Ioo (x - r) (x + r),
                ∫⁻ v : ℝ, ENNReal.ofReal (‖f ((u : ℂ) + I * (v : ℂ))‖ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
      _ ≤ ENNReal.ofReal (Real.pi * r ^ 2)⁻¹ *
            (ENNReal.ofReal (2 * r) *
              (ENNReal.ofReal (Real.pi * K * x ^ (-α)) * ENNReal.ofReal (‖f‖ ^ 2))) :=
          mul_le_mul_right (mul_le_mul_right hu_bound _) _
      _ = ENNReal.ofReal ((4 * K) * x ^ (-(α + 1)) * ‖f‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hx_split : x ^ (-(α + 1)) = x ^ (-α) * x⁻¹ := by
            rw [show -(α + 1) = -α + -(1 : ℝ) by ring, Real.rpow_add hx, Real.rpow_neg_one]
          rw [hr_def, hx_split]; field_simp [Real.pi_pos.ne', hx.ne']; ring
  have hint : Integrable (fun y : ℝ ↦ ‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume := by
    refine ⟨hcont_slice.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ y : ℝ, ‖‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2‖ₑ =
        ∫⁻ y : ℝ, ENNReal.ofReal (‖f ((x : ℂ) + I * (y : ℂ))‖ ^ 2) :=
      lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
    rw [hcongr]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact hlint

/-- `HalfPlaneWeightedBergmanSpace α` is a complete complex Hilbert space. -/
instance instCompleteSpace (α : ℝ) : CompleteSpace (HalfPlaneWeightedBergmanSpace α) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    ((toLp α).isometry.uniformContinuous.comp_cauchySeq hf)
  have hunif : ∀ K : Set ℂ, K ⊆ openRightHalfPlane → IsCompact K →
      UniformCauchySeqOn (fun n z ↦ f n z) atTop K := fun K hKsub hK ↦ by
    obtain ⟨C, _, hC⟩ := exists_norm_eval_le_on_compact (α := α) hK hKsub
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hbound := hC (f m - f n) z hz; rw [sub_apply, ← dist_eq_norm] at hbound
    calc dist (f m z) (f n z) ≤ C * ‖f m - f n‖ := hbound
      _ ≤ (C + 1) * dist (f m) (f n) := by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hpoint : ∀ z ∈ openRightHalfPlane, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z hz ↦
    ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
      (mem_singleton z)).tendsto_limUnder
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ f n z) g atTop openRightHalfPlane :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_openRightHalfPlane).mpr
      fun K hKsub hK ↦
        (hunif K hKsub hK).tendstoUniformlyOn_of_tendsto fun z hz ↦ hpoint z (hKsub hz)
  have hg_diff : DifferentiableOn ℂ g openRightHalfPlane :=
    hloc.differentiableOn (Eventually.of_forall fun n ↦ (f n).differentiableOn)
      isOpen_openRightHalfPlane
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hu_ae : (u : ℂ → ℂ) =ᵐ[weightedHalfPlaneAreaMeasure α] g := by
    filter_upwards [hns_lim, ae_all_iff.mpr fun n ↦ (f n).toLp_coeFn_ae,
      ae_mem_openRightHalfPlane_weightedHalfPlaneAreaMeasure α] with z hz hzf hzH
    exact tendsto_nhds_unique hz
      (((hpoint z hzH).comp hns.tendsto_atTop).congr fun n ↦ (hzf (ns n)).symm)
  let F : HalfPlaneWeightedBergmanSpace α :=
    mkOfDifferentiableOn α g hg_diff ((Lp.memLp u).ae_eq hu_ae)
  have hF_toLp : toLp α F = u := by
    apply Lp.ext
    filter_upwards [F.toLp_coeFn_ae, hu_ae,
      ae_mem_openRightHalfPlane_weightedHalfPlaneAreaMeasure α] with z h1 h2 hzH
    rw [h1, mkOfDifferentiableOn_apply_of_mem α _ _ _ hzH, ← h2]
  refine ⟨F, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn
  rw [← (toLp α).isometry.dist_eq, hF_toLp]; exact hn

end PointEvaluationAndCompleteness

/-! ### Bounded Composition Operators -/

section CompositionOperators

variable {α : ℝ}

/-- Predicate stating that `T` acts as the composition operator `f ↦ f ∘ φ` on
`HalfPlaneWeightedBergmanSpace α`. -/
def IsCompositionOp (φ : ℂ → ℂ)
    (T : HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α) : Prop :=
  ∀ (f : HalfPlaneWeightedBergmanSpace α) (w : ℂ), w ∈ openRightHalfPlane → T f w = f (φ w)

/-- Definitional expansion of `IsCompositionOp`. -/
theorem isCompositionOp_def (φ : ℂ → ℂ)
    (T : HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α) :
    IsCompositionOp φ T ↔
      ∀ (f : HalfPlaneWeightedBergmanSpace α) (w : ℂ),
        w ∈ openRightHalfPlane → T f w = f (φ w) := Iff.rfl

@[simp] theorem isCompositionOp_iff {φ : ℂ → ℂ}
    {T : HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α} :
    IsCompositionOp φ T ↔
      ∀ (f : HalfPlaneWeightedBergmanSpace α) (w : ℂ),
        w ∈ openRightHalfPlane → T f w = f (φ w) := Iff.rfl

/-- Predicate stating that `φ` induces a bounded composition operator on
`HalfPlaneWeightedBergmanSpace α`. -/
def HasBoundedCompOp (α : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ T : HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α,
    IsCompositionOp φ T

/-- Definitional expansion of `HasBoundedCompOp`. -/
theorem hasBoundedCompOp_def (α : ℝ) (φ : ℂ → ℂ) :
    HasBoundedCompOp α φ ↔
      ∃ T : HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α,
        IsCompositionOp φ T := Iff.rfl

@[simp] theorem hasBoundedCompOp_iff {α : ℝ} {φ : ℂ → ℂ} :
    HasBoundedCompOp α φ ↔
      ∃ T : HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α,
        IsCompositionOp φ T := Iff.rfl

/-- Uniqueness of the bounded composition operator associated with a symbol `φ`. -/
theorem eq_of_isCompositionOp {φ : ℂ → ℂ}
    {T₁ T₂ : HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α}
    (h₁ : IsCompositionOp φ T₁) (h₂ : IsCompositionOp φ T₂) : T₁ = T₂ := by
  ext f w hw
  rw [h₁ f w hw, h₂ f w hw]

/-- The unique bounded composition operator `C_φ` induced by `φ`. -/
def compOp {φ : ℂ → ℂ} (hφ : HasBoundedCompOp α φ) :
    HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α :=
  Classical.choose hφ

/-- `compOp hφ` satisfies `IsCompositionOp φ`. -/
theorem isCompositionOp_compOp {φ : ℂ → ℂ} (hφ : HasBoundedCompOp α φ) :
    IsCompositionOp φ (compOp hφ) :=
  Classical.choose_spec hφ

/-- Pointwise evaluation of `compOp hφ`. -/
@[simp] theorem compOp_apply {φ : ℂ → ℂ} (hφ : HasBoundedCompOp α φ)
    (f : HalfPlaneWeightedBergmanSpace α) {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    compOp hφ f w = f (φ w) :=
  isCompositionOp_compOp hφ f w hw

/-- Any operator satisfying `IsCompositionOp φ` equals `compOp hφ`. -/
theorem compOp_eq_of_isCompositionOp {φ : ℂ → ℂ} (hφ : HasBoundedCompOp α φ)
    {T : HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α}
    (hT : IsCompositionOp φ T) : compOp hφ = T :=
  eq_of_isCompositionOp (isCompositionOp_compOp hφ) hT

/-- The identity map induces the identity operator. -/
theorem isCompositionOp_id :
    IsCompositionOp (α := α) id (1 : HalfPlaneWeightedBergmanSpace α →L[ℂ]
      HalfPlaneWeightedBergmanSpace α) :=
  fun _ _ _ ↦ rfl

/-- Composition of symbols corresponds to reversed composition of composition operators. -/
theorem isCompositionOp_comp {φ₁ φ₂ : ℂ → ℂ}
    {T₁ T₂ : HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α}
    (hmaps : MapsTo φ₁ openRightHalfPlane openRightHalfPlane)
    (h₁ : IsCompositionOp φ₁ T₁) (h₂ : IsCompositionOp φ₂ T₂) :
    IsCompositionOp (φ₂ ∘ φ₁) (T₁.comp T₂) := fun f w hw ↦ by
  rw [ContinuousLinearMap.comp_apply, h₁ (T₂ f) w hw, h₂ f (φ₁ w) (hmaps hw), Function.comp_apply]

/-- Iterates of a composition operator correspond to iterates of the symbol. -/
theorem isCompositionOp_pow {φ : ℂ → ℂ}
    {T : HalfPlaneWeightedBergmanSpace α →L[ℂ] HalfPlaneWeightedBergmanSpace α}
    (hmaps : MapsTo φ openRightHalfPlane openRightHalfPlane)
    (hT : IsCompositionOp φ T) (n : ℕ) :
    IsCompositionOp (φ^[n]) (T ^ n) := by
  induction n with
  | zero => exact isCompositionOp_id
  | succ k ih =>
    rw [pow_succ, Function.iterate_succ']
    exact isCompositionOp_comp (hmaps.iterate k) ih hT

end CompositionOperators

end HalfPlaneWeightedBergmanSpace

end

end

end Complex
